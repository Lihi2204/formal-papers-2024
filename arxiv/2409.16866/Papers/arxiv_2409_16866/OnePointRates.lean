module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Wang, Zifan Wang, Karl Henrik
   Johansson, Sandra Hirche, "Risk-averse learning with delayed feedback", arXiv:2409.16866
   (v3), https://arxiv.org/abs/2409.16866. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.16866/README.md.
-/

public import Papers.arxiv_2409_16866.OnePointRegret

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Point Large-Sampling Rates, Remarks 1–2, and Polynomial Sampling

This module derives tuned high-probability dynamic regret bounds for Algorithm 1 in the
large-sampling regime `1 ≤ a` (Theorem 1, part 2), the concise bound, parameter-monotonicity, and
delay-free specializations of Remarks 1 and 2, and explicit polynomial-sampling specializations
`m_t = ⌈b (T - t)^a⌉` in S. Wang, Z. Wang, S. Hirche, and K. H. Johansson,
*Risk-Averse Learning with Delayed Feedback* (`arXiv:2409.16866v3`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.16866».theorem_onePoint_ge_one`: Theorem 1(2) high-probability dynamic regret
  bound in the `1 ≤ a` sampling regime with `δ = T^(-1 / 4) √(1 + dBar * P_T)` and
  `η = (T + D_T)^(-3 / 4) √(1 + dBar * P_T)` using cumulative virtual delay `cumulativeDelay delays`
  (`D_T`).
- `Papers.«arxiv-2409.16866».remark_clean_bound_domination`,
  `Papers.«arxiv-2409.16866».onePoint_clean_bound_lt_one`,
  `Papers.«arxiv-2409.16866».remark_clean_bound_antitone_sampling`,
  `Papers.«arxiv-2409.16866».remark_clean_bound_monotone_delay_pathLength`,
  `Papers.«arxiv-2409.16866».remark_delay_free_ge_one`: Remark 1 unified
  `(T + D_T)^(1 - min 1 a / 4) √(1 + dBar * P_T) + dBar` domination and parameter monotonicity, and
  Remark 2 delay-free `T^(3 / 4) √(1 + P_T) + 1` specialization.
- `Papers.«arxiv-2409.16866».theorem_onePoint_poly_lt_one`,
  `Papers.«arxiv-2409.16866».theorem_onePoint_poly_ge_one`: specializations of Theorem 1 to the
  polynomial batch-sampling schedule `m_t = ⌈b (T - t)^a⌉` for `0 < a < 1` and `1 ≤ a < 2`.

## Source correspondence

Corresponds to `3one-point.tex` in `arXiv:2409.16866v3`:
- `3one-point.tex` (`\label{eq:sampling example}`): polynomial batch-sampling schedule.
- `3one-point.tex` (`\label{theorem:one-point}`): Theorem 1, part 2 (`a ≥ 1`).
- `3one-point.tex` (`\label{remark:clean bound}`, `\label{remark:compare zhao}`): Remarks 1 and 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16866

open MeasureTheory Filter Set
open scoped Pointwise ENNReal NNReal ProbabilityTheory Topology RealInnerProductSpace

/-! ### 1. Tuned High-Probability Dynamic Regret Rates (Theorem 1, `1 ≤ a`) -/

section TunedRatesTheorem1GeOne

private lemma onePoint_ge_one_algebra {d T dBar : ℕ} (hT1 : 1 ≤ T)
    {r α U D_x γ a c D P_T S : ℝ} {L₀ : ℝ≥0}
    (ha1 : 1 ≤ a) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U) (hD_x_nn : 0 ≤ D_x)
    (hr : 0 < r) (hγ : γ ∈ Set.Ioc 0 1) (hc : 0 ≤ c) (hD_nn : 0 ≤ D)
    (hS_ge1 : 1 ≤ S)
    (hP_le_S : (max 1 (2 * dBar) : ℝ) * P_T ≤ 2 * S ^ 2) :
    let δ : ℝ := (T : ℝ) ^ (-1 / 4 : ℝ) * S
    let η : ℝ := ((T : ℝ) + D) ^ (-3 / 4 : ℝ) * S
    (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) + 2 * U * (dBar : ℝ) +
      (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * D + (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (T : ℝ) +
      (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T) / (2 * η) +
      (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
        Real.sqrt (Real.log (4 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) +
      ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) ≤
      onePointRegretConst d r α U L₀ D_x c *
        (1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ))) *
        (((T : ℝ) + D) ^ (3 / 4 : ℝ) * S + (dBar : ℝ)) := by
  intro δ η
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hTD_ge1 : (1 : ℝ) ≤ (T : ℝ) + D := by linarith
  have hTD_pos : 0 < (T : ℝ) + D := by linarith
  have hS_pos : 0 < S := by linarith
  set M : ℝ := ((T : ℝ) + D) ^ (3 / 4 : ℝ) * S + (dBar : ℝ)
  set Lf : ℝ := 1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ))
  have ⟨_, hsqrt4_le, hsqrt2_le⟩ := sqrt_log_four_le hT1 hγ
  have hLf_ge1 : 1 ≤ Lf := by
    dsimp only [Lf]; linarith [Real.sqrt_nonneg (Real.log (4 * (T : ℝ) / γ))]
  have hLf_nn : 0 ≤ Lf := by linarith
  have hdBar_nn : (0 : ℝ) ≤ (dBar : ℝ) := Nat.cast_nonneg dBar
  have hTD34_nn : 0 ≤ ((T : ℝ) + D) ^ (3 / 4 : ℝ) * S := by positivity
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hTD34_le_M : ((T : ℝ) + D) ^ (3 / 4 : ℝ) * S ≤ M := by
    dsimp only [M]; linarith [hdBar_nn]
  have hT34_le_M : (T : ℝ) ^ (3 / 4 : ℝ) * S ≤ M :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hT_pos.le (by linarith) (by norm_num))
      hS_pos.le).trans hTD34_le_M
  have hterm1 : (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ) ≤
      ((3 + D_x / r) * (L₀ : ℝ)) * Lf * M := by
    have hδT : δ * (T : ℝ) = (T : ℝ) ^ (3 / 4 : ℝ) * S := by
      dsimp only [δ]
      rw [mul_assoc, mul_comm S (T : ℝ), ← mul_assoc]
      nth_rw 2 [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos]; norm_num
    calc (3 + D_x / r) * δ * (L₀ : ℝ) * (T : ℝ)
        = ((3 + D_x / r) * (L₀ : ℝ)) * (δ * (T : ℝ)) := by ring
      _ = ((3 + D_x / r) * (L₀ : ℝ)) * ((T : ℝ) ^ (3 / 4 : ℝ) * S) := by rw [hδT]
      _ ≤ ((3 + D_x / r) * (L₀ : ℝ)) * (Lf * M) :=
          mul_le_mul_of_nonneg_left (hT34_le_M.trans (le_mul_of_one_le_left hM_nn hLf_ge1))
            (by positivity)
      _ = _ := by ring
  have hterm2 : 2 * U * (dBar : ℝ) ≤ (2 * U) * Lf * M := by
    have hd_le_M : (dBar : ℝ) ≤ M := by dsimp only [M]; linarith [hTD34_nn]
    calc 2 * U * (dBar : ℝ) ≤ (2 * U) * M := mul_le_mul_of_nonneg_left hd_le_M (by positivity)
      _ ≤ (2 * U) * (Lf * M) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM_nn hLf_ge1) (by positivity)
      _ = _ := by ring
  have hterm3 : (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * D ≤
      ((L₀ : ℝ) * (d : ℝ) * U) * Lf * M := by
    have h1 : (T : ℝ) ^ (1 / 4 : ℝ) * D ≤ ((T : ℝ) + D) ^ (1 / 4 : ℝ) * ((T : ℝ) + D) :=
      mul_le_mul (Real.rpow_le_rpow hT_pos.le (by linarith) (by norm_num)) (by linarith)
        hD_nn (Real.rpow_nonneg hTD_pos.le _)
    have hprod : ((T : ℝ) + D) ^ (-3 / 4 : ℝ) * ((T : ℝ) ^ (1 / 4 : ℝ) * D) ≤
        ((T : ℝ) + D) ^ (3 / 4 : ℝ) := by
      calc ((T : ℝ) + D) ^ (-3 / 4 : ℝ) * ((T : ℝ) ^ (1 / 4 : ℝ) * D)
          ≤ ((T : ℝ) + D) ^ (-3 / 4 : ℝ) * (((T : ℝ) + D) ^ (1 / 4 : ℝ) * ((T : ℝ) + D)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hTD_pos.le _)
        _ = ((T : ℝ) + D) ^ (1 / 2 : ℝ) := by
            nth_rw 3 [← Real.rpow_one ((T : ℝ) + D)]
            rw [← mul_assoc, ← Real.rpow_add hTD_pos, ← Real.rpow_add hTD_pos]; norm_num
        _ ≤ ((T : ℝ) + D) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hTD_ge1 (by norm_num)
    have hreq : (η / δ) * D = ((T : ℝ) + D) ^ (-3 / 4 : ℝ) * ((T : ℝ) ^ (1 / 4 : ℝ) * D) := by
      dsimp only [η, δ]
      rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hT_pos.le]
      field_simp [hS_pos.ne']
    calc (η * (L₀ : ℝ) * (d : ℝ) * U / δ) * D
        = ((L₀ : ℝ) * (d : ℝ) * U) * ((η / δ) * D) := by ring
      _ ≤ ((L₀ : ℝ) * (d : ℝ) * U) * (Lf * M) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hreq]
          exact ((hprod.trans (le_mul_of_one_le_right (Real.rpow_nonneg hTD_pos.le _) hS_ge1)).trans
            hTD34_le_M).trans (le_mul_of_one_le_left hM_nn hLf_ge1)
      _ = _ := by ring
  have hterm4 : (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (T : ℝ) ≤
      ((d : ℝ) ^ 2 * U ^ 2 / 2) * Lf * M := by
    have hTD_neg_le : ((T : ℝ) + D) ^ (-3 / 4 : ℝ) ≤ (T : ℝ) ^ (-3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hT_pos (by linarith) (by norm_num)
    have hrp : (T : ℝ) ^ (-3 / 4 : ℝ) * (T : ℝ) / ((T : ℝ) ^ (-1 / 4 : ℝ)) ^ 2 =
        (T : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hT_pos.le,
        show (-1 / 4 : ℝ) * (2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hT_pos.le,
        div_inv_eq_mul]
      nth_rw 2 [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; norm_num
    have h1_le_S : 1 / S ≤ S :=
      (one_div_le_one_div_of_le zero_lt_one hS_ge1).trans (by simpa using hS_ge1)
    have hcoeff : η * (T : ℝ) / δ ^ 2 ≤ M := by
      calc η * (T : ℝ) / δ ^ 2
          = (((T : ℝ) + D) ^ (-3 / 4 : ℝ) * (T : ℝ) / ((T : ℝ) ^ (-1 / 4 : ℝ)) ^ 2) * (1 / S) := by
            dsimp only [η, δ]; field_simp [hS_pos.ne']
        _ ≤ ((T : ℝ) ^ (-3 / 4 : ℝ) * (T : ℝ) / ((T : ℝ) ^ (-1 / 4 : ℝ)) ^ 2) * S :=
            mul_le_mul (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hTD_neg_le hT_pos.le) (by positivity))
              h1_le_S (by positivity) (by positivity)
        _ ≤ M := by rw [hrp]; exact hT34_le_M
    calc (η * (d : ℝ) ^ 2 * U ^ 2 / (2 * δ ^ 2)) * (T : ℝ)
        = ((d : ℝ) ^ 2 * U ^ 2 / 2) * (η * (T : ℝ) / δ ^ 2) := by ring
      _ ≤ ((d : ℝ) ^ 2 * U ^ 2 / 2) * (Lf * M) :=
          mul_le_mul_of_nonneg_left (hcoeff.trans (le_mul_of_one_le_left hM_nn hLf_ge1))
            (by positivity)
      _ = _ := by ring
  have hterm5 : (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T) / (2 * η) ≤
      ((3 * D_x ^ 2 + 4 * D_x) / 2) * Lf * M := by
    have hnum : 3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T ≤
        (3 * D_x ^ 2 + 4 * D_x) * S ^ 2 := by
      have h1S2 : 1 ≤ S ^ 2 := by nlinarith only [hS_ge1]
      have hmul := mul_le_mul_of_nonneg_left hP_le_S (by positivity : 0 ≤ 2 * D_x)
      have h1 := mul_le_mul_of_nonneg_left h1S2 (by positivity : 0 ≤ 3 * D_x ^ 2)
      linarith only [hmul, h1]
    have hη_inv : S ^ 2 / η = ((T : ℝ) + D) ^ (3 / 4 : ℝ) * S := by
      dsimp only [η]
      rw [show (-3 / 4 : ℝ) = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg hTD_pos.le]
      field_simp [hS_pos.ne']
    calc (3 * D_x ^ 2 + 2 * D_x * (max 1 (2 * dBar) : ℝ) * P_T) / (2 * η)
        ≤ ((3 * D_x ^ 2 + 4 * D_x) * S ^ 2) / (2 * η) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = ((3 * D_x ^ 2 + 4 * D_x) / 2) * (S ^ 2 / η) := by ring
      _ ≤ ((3 * D_x ^ 2 + 4 * D_x) / 2) * (Lf * M) := by
          rw [hη_inv]
          exact mul_le_mul_of_nonneg_left
            (hTD34_le_M.trans (le_mul_of_one_le_left hM_nn hLf_ge1)) (by positivity)
      _ = _ := by ring
  have hterm6 : (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
      Real.sqrt (Real.log (4 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2) ≤
      (18 * c * (d : ℝ) * U * D_x / α) * Lf * M := by
    have h1 : (T : ℝ) ^ (1 - a / 2) ≤ (T : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
    have hdiv : (T : ℝ) ^ (1 - a / 2) / δ ≤ (T : ℝ) ^ (3 / 4 : ℝ) * S := by
      have hrp : (T : ℝ) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (-1 / 4 : ℝ) = (T : ℝ) ^ (3 / 4 : ℝ) := by
        rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hT_pos.le, div_inv_eq_mul,
          ← Real.rpow_add hT_pos]; norm_num
      have h1S : 1 / S ≤ S :=
        (one_div_le_one_div_of_le zero_lt_one hS_ge1).trans (by simpa using hS_ge1)
      calc (T : ℝ) ^ (1 - a / 2) / δ
          = ((T : ℝ) ^ (1 - a / 2) / (T : ℝ) ^ (-1 / 4 : ℝ)) * (1 / S) := by
            dsimp only [δ]; ring
        _ ≤ ((T : ℝ) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (-1 / 4 : ℝ)) * (1 / S) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right h1 (Real.rpow_nonneg hT_pos.le _)) (by positivity)
        _ ≤ (T : ℝ) ^ (3 / 4 : ℝ) * S := by
            rw [hrp]; exact mul_le_mul_of_nonneg_left h1S (Real.rpow_nonneg hT_pos.le _)
    have hα_nn : 0 ≤ 18 * c * (d : ℝ) * U * D_x / α := div_nonneg (by positivity) hα.1.le
    calc (18 * c * (d : ℝ) * U * D_x / (α * δ)) *
          Real.sqrt (Real.log (4 * (T : ℝ) / γ) / 2) * (T : ℝ) ^ (1 - a / 2)
        = (18 * c * (d : ℝ) * U * D_x / α) * Real.sqrt (Real.log (4 * (T : ℝ) / γ) / 2) *
            ((T : ℝ) ^ (1 - a / 2) / δ) := by ring
      _ ≤ (18 * c * (d : ℝ) * U * D_x / α) * Lf * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt4_le hα_nn)
            (hdiv.trans hT34_le_M) (by positivity) (mul_nonneg hα_nn hLf_nn)
      _ = _ := by ring
  have hterm7 : ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) ≤
      (2 * ((L₀ : ℝ) + (d : ℝ) * U) * D_x) * Lf * M := by
    have hsqrt_split : Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ)) =
        Real.sqrt (T : ℝ) * Real.sqrt (2 * Real.log (2 / γ)) := by
      rw [show 2 * (T : ℝ) * Real.log (2 / γ) = (T : ℝ) * (2 * Real.log (2 / γ)) by ring,
        Real.sqrt_mul hT_pos.le]
    have hT_half_le : Real.sqrt (T : ℝ) ≤ M := by
      rw [Real.sqrt_eq_rpow]
      exact ((Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)).trans
        (le_mul_of_one_le_right (Real.rpow_nonneg hT_pos.le _) hS_ge1)).trans hT34_le_M
    have hT_half_div_le : Real.sqrt (T : ℝ) / δ ≤ M := by
      rw [Real.sqrt_eq_rpow]
      have h1S : 1 / S ≤ S :=
        (one_div_le_one_div_of_le zero_lt_one hS_ge1).trans (by simpa using hS_ge1)
      have h1 : (T : ℝ) ^ (1 / 2 : ℝ) / δ ≤ (T : ℝ) ^ (3 / 4 : ℝ) * S := by
        calc (T : ℝ) ^ (1 / 2 : ℝ) / δ
            = ((T : ℝ) ^ (1 / 2 : ℝ) / (T : ℝ) ^ (-1 / 4 : ℝ)) * (1 / S) := by
              dsimp only [δ]; ring
          _ = (T : ℝ) ^ (3 / 4 : ℝ) * (1 / S) := by
              rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hT_pos.le,
                div_inv_eq_mul, ← Real.rpow_add hT_pos]; norm_num
          _ ≤ (T : ℝ) ^ (3 / 4 : ℝ) * S :=
              mul_le_mul_of_nonneg_left h1S (Real.rpow_nonneg hT_pos.le _)
      exact h1.trans hT34_le_M
    calc ((L₀ : ℝ) + (d : ℝ) * U / δ) * D_x * Real.sqrt (2 * (T : ℝ) * Real.log (2 / γ))
        = (((L₀ : ℝ) * D_x) * Real.sqrt (T : ℝ) +
            ((d : ℝ) * U * D_x) * (Real.sqrt (T : ℝ) / δ)) *
            Real.sqrt (2 * Real.log (2 / γ)) := by rw [hsqrt_split]; ring
      _ ≤ (((L₀ : ℝ) * D_x) * M + ((d : ℝ) * U * D_x) * M) * (2 * Lf) :=
          mul_le_mul
            (add_le_add (mul_le_mul_of_nonneg_left hT_half_le (by positivity))
              (mul_le_mul_of_nonneg_left hT_half_div_le (by positivity)))
            hsqrt2_le (Real.sqrt_nonneg _) (by positivity)
      _ = (2 * ((L₀ : ℝ) + (d : ℝ) * U) * D_x) * Lf * M := by ring
  calc _ ≤ ((3 + D_x / r) * (L₀ : ℝ)) * Lf * M + (2 * U) * Lf * M +
        ((L₀ : ℝ) * (d : ℝ) * U) * Lf * M + ((d : ℝ) ^ 2 * U ^ 2 / 2) * Lf * M +
        ((3 * D_x ^ 2 + 4 * D_x) / 2) * Lf * M + (18 * c * (d : ℝ) * U * D_x / α) * Lf * M +
        (2 * ((L₀ : ℝ) + (d : ℝ) * U) * D_x) * Lf * M := by
          linarith only [hterm1, hterm2, hterm3, hterm4, hterm5, hterm6, hterm7]
    _ = onePointRegretConst d r α U L₀ D_x c * Lf * M := by
        rw [onePointRegretConst_def]; ring

/-- **Theorem 1 (part 2, `1 ≤ a`)**: under `1 ≤ dBar` and `1 ≤ a`, choosing
`δ = T^(-1 / 4) √(1 + dBar * P_T)` and `η = (T + D_T)^(-3 / 4) √(1 + dBar * P_T)` yields
high-probability dynamic regret
`≤ C · (1 + √(log(4 T / γ))) · ((T + D_T)^(3 / 4) √(1 + dBar * P_T) + dBar)` with probability
at least `1 - γ`. -/
theorem theorem_onePoint_ge_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r α U D_x γ a c : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Fin T → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ : ∀ t : Fin T, Fin (m t) → Ω → Ξ}
    (hd : 1 ≤ d) (hT1 : 1 ≤ T) (hdBar : 1 ≤ dBar) (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (ha1 : 1 ≤ a)
    (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hγ : γ ∈ Set.Ioc 0 1)
    (hδ_lt : (T : ℝ) ^ (-1 / 4 : ℝ) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar) < r)
    (hx₀ : x₀ ∈ shrunkenSet X r ((T : ℝ) ^ (-1 / 4 : ℝ) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)))
    (hxStar : ∀ t < T, xStar t ∈ X) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hsamp : ∑ t : Fin T, 1 / Real.sqrt (m t : ℝ) ≤ c * (T : ℝ) ^ (1 - a / 2))
    (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ (t : Fin T) (ξ₀ : Ξ), ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (hu_meas : ∀ t, Measurable (u t)) (hξ_meas : ∀ t i, Measurable (ξ t i))
    (hu_law : ∀ t, μ.map (u t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ_law : ∀ t i, μ.map (ξ t i) = P)
    (hslot_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ (u t ω, fun i ↦ ξ t i ω)) μ)
    (huξ_indep : ∀ t, ProbabilityTheory.IndepFun (u t) (fun ω i ↦ ξ t i ω) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.iIndepFun (ξ t) μ) :
    let D : ℝ := cumulativeDelay delays
    let S : ℝ := Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)
    let δ : ℝ := (T : ℝ) ^ (-1 / 4 : ℝ) * S
    let η : ℝ := ((T : ℝ) + D) ^ (-3 / 4 : ℝ) * S
    1 - γ ≤ μ.real {ω | onePointDynamicRegret P X r δ α η x₀ m delays J xStar (fun t ↦ u t ω)
      (fun t i ↦ ξ t i ω) ≤ onePointRegretConst d r α U L₀ D_x c *
      (1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ))) *
      (((T : ℝ) + D) ^ (3 / 4 : ℝ) * S + (dBar : ℝ))} := by
  intro D S δ η
  have hc : 0 ≤ c := nonneg_of_sum_inv_sqrt_le hT1 hsamp
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hD_nn : 0 ≤ D := cumulativeDelay_nonneg delays
  have hTD_pos : 0 < (T : ℝ) + D := by linarith [horizon_add_cumulativeDelay_ge_one delays hT1]
  have hPT_nn := comparatorPathLength_nonneg T xStar
  have hS_ge1 : 1 ≤ S :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg dBar) hPT_nn))
  have hS_pos : 0 < S := by linarith
  have hδ0 : 0 < δ := mul_pos (Real.rpow_pos_of_pos hT_pos _) hS_pos
  have hη0 : 0 < η := mul_pos (Real.rpow_pos_of_pos hTD_pos _) hS_pos
  have hD_x_nn := diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hD_x
  have hP_le_S : (max 1 (2 * dBar) : ℝ) * comparatorPathLength T xStar ≤ 2 * S ^ 2 := by
    have hmax := max_one_two_dBar_mul_le_two_one_add (dBar := dBar) hPT_nn
    rwa [max_eq_right (Nat.one_le_cast.mpr hdBar)] at hmax
  have hhp := onePoint_dynamicRegret_highProb_le (P := P) hd hX_conv hX_cl hball hr hδ0 hδ_lt
    hη0 hα hU hD_x hγ hc hx₀ hxStar hm_pos hsamp hd_le hJ_meas hJ_bound hJ_conv hJ_lip
    hu_meas hξ_meas hu_law hξ_law hslot_indep huξ_indep hbatch_indep (a := a)
  exact hhp.trans (measureReal_mono fun ω (hω : _ ≤ _) ↦ hω.trans
    (onePoint_ge_one_algebra hT1 ha1 hα hU hD_x_nn hr hγ hc hD_nn hS_ge1 hP_le_S))

end TunedRatesTheorem1GeOne

/-! ### 2. Concise Bound, Parameter Monotonicity, and Delay-Free Specialization (Remarks 1–2) -/

section Remarks

/-- **Remark 1 (concise bound domination)**: for `0 < a < 1`, `1 ≤ T`, `0 ≤ D`, `1 ≤ S`, and
`dBar : ℕ`, each term of Theorem 1(1) is dominated by `3 * ((T + D)^(1 - a / 4) * S + dBar)`. -/
theorem remark_clean_bound_domination {T dBar : ℕ} (hT1 : 1 ≤ T) {D a S : ℝ} (hD : 0 ≤ D)
    (ha0 : 0 < a) (ha1 : a < 1) (hS : 1 ≤ S) :
    ((T : ℝ) ^ (1 - a / 4) + ((T : ℝ) + D) ^ (3 * a / 4)) * S +
      ((T : ℝ) + D) ^ (-3 * a / 4) * (T : ℝ) ^ (a / 4) * D + (dBar : ℝ) ≤
      3 * (((T : ℝ) + D) ^ (1 - a / 4) * S + (dBar : ℝ)) := by
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hTD_ge1 : (1 : ℝ) ≤ (T : ℝ) + D := by linarith
  have hTD_pos : 0 < (T : ℝ) + D := by linarith
  have h1 : (T : ℝ) ^ (1 - a / 4) ≤ ((T : ℝ) + D) ^ (1 - a / 4) :=
    Real.rpow_le_rpow hT_pos.le (by linarith) (by linarith)
  have h2 : ((T : ℝ) + D) ^ (3 * a / 4) ≤ ((T : ℝ) + D) ^ (1 - a / 4) :=
    Real.rpow_le_rpow_of_exponent_le hTD_ge1 (by linarith)
  have h3 : ((T : ℝ) + D) ^ (-3 * a / 4) * (T : ℝ) ^ (a / 4) * D ≤
      ((T : ℝ) + D) ^ (1 - a / 4) * S := by
    have hTa : (T : ℝ) ^ (a / 4) ≤ ((T : ℝ) + D) ^ (a / 4) :=
      Real.rpow_le_rpow hT_pos.le (by linarith) (by linarith)
    have hprod : ((T : ℝ) + D) ^ (-3 * a / 4) * (T : ℝ) ^ (a / 4) * D ≤
        ((T : ℝ) + D) ^ (1 - a / 2) := by
      calc ((T : ℝ) + D) ^ (-3 * a / 4) * (T : ℝ) ^ (a / 4) * D
          ≤ ((T : ℝ) + D) ^ (-3 * a / 4) * (((T : ℝ) + D) ^ (a / 4) * ((T : ℝ) + D)) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hTa (by linarith) hD (Real.rpow_nonneg hTD_pos.le _))
              (Real.rpow_nonneg hTD_pos.le _)
        _ = ((T : ℝ) + D) ^ (1 - a / 2) := by
            nth_rw 3 [← Real.rpow_one ((T : ℝ) + D)]
            rw [← mul_assoc, ← Real.rpow_add hTD_pos, ← Real.rpow_add hTD_pos]
            congr 1; ring
    have h12 : ((T : ℝ) + D) ^ (1 - a / 2) ≤ ((T : ℝ) + D) ^ (1 - a / 4) :=
      Real.rpow_le_rpow_of_exponent_le hTD_ge1 (by linarith)
    exact (hprod.trans h12).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg hTD_pos.le _) hS)
  nlinarith

/-- **Remark 1 (concise high-probability bound for `0 < a < 1`)**: under Theorem 1(1) tuning
with `1 ≤ dBar`, Algorithm 1 achieves
`DR_1(T) ≤ 3 C (1 + √(log(4 T / γ))) ((T + D_T)^(1 - a / 4) √(1 + dBar * P_T) + dBar)` with
probability at least `1 - γ`. -/
theorem onePoint_clean_bound_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r α U D_x γ a c : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {m delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Fin T → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ : ∀ t : Fin T, Fin (m t) → Ω → Ξ}
    (hd : 1 ≤ d) (hT1 : 1 ≤ T) (hdBar : 1 ≤ dBar) (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (ha0 : 0 < a)
    (ha1 : a < 1) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hγ : γ ∈ Set.Ioc 0 1)
    (hδ_lt : (T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar) < r)
    (hx₀ : x₀ ∈ shrunkenSet X r ((T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)))
    (hxStar : ∀ t < T, xStar t ∈ X) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hsamp : ∑ t : Fin T, 1 / Real.sqrt (m t : ℝ) ≤ c * (T : ℝ) ^ (1 - a / 2))
    (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ (t : Fin T) (ξ₀ : Ξ), ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (hu_meas : ∀ t, Measurable (u t)) (hξ_meas : ∀ t i, Measurable (ξ t i))
    (hu_law : ∀ t, μ.map (u t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ_law : ∀ t i, μ.map (ξ t i) = P)
    (hslot_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ (u t ω, fun i ↦ ξ t i ω)) μ)
    (huξ_indep : ∀ t, ProbabilityTheory.IndepFun (u t) (fun ω i ↦ ξ t i ω) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.iIndepFun (ξ t) μ) :
    let D : ℝ := cumulativeDelay delays
    let S : ℝ := Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)
    let δ : ℝ := (T : ℝ) ^ (-a / 4) * S
    let η : ℝ := ((T : ℝ) + D) ^ (-3 * a / 4) * S
    1 - γ ≤ μ.real {ω |
      onePointDynamicRegret P X r δ α η x₀ m delays J xStar
          (fun t ↦ u t ω) (fun t i ↦ ξ t i ω) ≤
        3 * onePointRegretConst d r α U L₀ D_x c *
          (1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ))) *
          (((T : ℝ) + D) ^ (1 - a / 4) * S + (dBar : ℝ))} := by
  intro D S δ η
  have hc : 0 ≤ c := nonneg_of_sum_inv_sqrt_le hT1 hsamp
  have hD_nn : 0 ≤ D := cumulativeDelay_nonneg delays
  have hPT_nn := comparatorPathLength_nonneg T xStar
  have hS_ge1 : 1 ≤ S :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg dBar) hPT_nn))
  have hD_x_nn := diam_nonneg_of_nonempty ⟨0, hball (Metric.mem_closedBall_self hr.le)⟩ hD_x
  have hC_nn : 0 ≤ onePointRegretConst d r α U L₀ D_x c := by
    rw [onePointRegretConst_def]
    have hα_pos := hα.1
    positivity
  have hLf_nn : 0 ≤ 1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ)) := by positivity
  have hdom := remark_clean_bound_domination (dBar := dBar) hT1 hD_nn ha0 ha1 hS_ge1
  have hthm := theorem_onePoint_lt_one hd hT1 hdBar hX_conv hX_cl hball hr ha0 ha1 hα hU
    hD_x hγ hδ_lt hx₀ hxStar hm_pos hsamp hd_le hJ_meas hJ_bound hJ_conv hJ_lip hu_meas
    hξ_meas hu_law hξ_law hslot_indep huξ_indep hbatch_indep
  refine hthm.trans (measureReal_mono fun ω (hω : _ ≤ _) ↦ hω.trans ?_)
  exact (mul_le_mul_of_nonneg_left hdom (mul_nonneg hC_nn hLf_nn)).trans_eq (by ring)

/-- **Remark 1 (sampling monotonicity)**: the unified regret envelope
`(T + D_T)^(1 - min 1 a / 4) * S + dBar` decreases monotonically as the sampling exponent `a`
increases. -/
theorem remark_clean_bound_antitone_sampling {T dBar : ℕ} (hT1 : 1 ≤ T) {D a₁ a₂ S : ℝ}
    (hD : 0 ≤ D) (ha : a₁ ≤ a₂) (hS : 0 ≤ S) :
    ((T : ℝ) + D) ^ (1 - min 1 a₂ / 4) * S + (dBar : ℝ) ≤
      ((T : ℝ) + D) ^ (1 - min 1 a₁ / 4) * S + (dBar : ℝ) := by
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  have hTD_ge1 : (1 : ℝ) ≤ (T : ℝ) + D := by linarith
  have hexp : 1 - min 1 a₂ / 4 ≤ 1 - min 1 a₁ / 4 := by
    linarith [min_le_min_left (1 : ℝ) ha]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hTD_ge1 hexp) hS) le_rfl

/-- **Remark 1 (delay and path-length monotonicity)**: the unified regret envelope
`(T + D_T)^(1 - min 1 a / 4) * √(1 + dBar * P) + dBar` increases monotonically in `D`, `dBar`,
and `P`. -/
theorem remark_clean_bound_monotone_delay_pathLength {T dBar₁ dBar₂ : ℕ} (hT1 : 1 ≤ T)
    {D₁ D₂ a P₁ P₂ : ℝ} (hD1 : 0 ≤ D₁) (hD12 : D₁ ≤ D₂) (hd : dBar₁ ≤ dBar₂)
    (hP1 : 0 ≤ P₁) (hP12 : P₁ ≤ P₂) :
    ((T : ℝ) + D₁) ^ (1 - min 1 a / 4) * Real.sqrt (1 + (dBar₁ : ℝ) * P₁) + (dBar₁ : ℝ) ≤
      ((T : ℝ) + D₂) ^ (1 - min 1 a / 4) * Real.sqrt (1 + (dBar₂ : ℝ) * P₂) + (dBar₂ : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hexp : 0 ≤ 1 - min 1 a / 4 := by linarith [min_le_left (1 : ℝ) a]
  have hTD : ((T : ℝ) + D₁) ^ (1 - min 1 a / 4) ≤ ((T : ℝ) + D₂) ^ (1 - min 1 a / 4) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hexp
  have hd_r : (dBar₁ : ℝ) ≤ (dBar₂ : ℝ) := Nat.cast_le.mpr hd
  have hS : Real.sqrt (1 + (dBar₁ : ℝ) * P₁) ≤ Real.sqrt (1 + (dBar₂ : ℝ) * P₂) :=
    Real.sqrt_le_sqrt (by linarith [mul_le_mul hd_r hP12 hP1 (Nat.cast_nonneg dBar₂)])
  exact add_le_add (mul_le_mul hTD hS (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)) hd_r

/-- **Remark 2 (delay-free specialization)**: when all delays vanish (`delays = 0`, `D_T = 0`)
and `1 ≤ a`, taking the admissible delay bound `dBar = 1` with `δ = T^(-1 / 4) √(1 + P_T)` and
`η = T^(-3 / 4) √(1 + P_T)` yields high-probability dynamic regret
`≤ C · (1 + √(log(4 T / γ))) · (T^(3 / 4) √(1 + P_T) + 1)`. -/
theorem remark_delay_free_ge_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r α U D_x γ a c : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {m : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Fin T → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ : ∀ t : Fin T, Fin (m t) → Ω → Ξ}
    (hd : 1 ≤ d) (hT1 : 1 ≤ T) (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (ha1 : 1 ≤ a)
    (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hγ : γ ∈ Set.Ioc 0 1)
    (hδ_lt : (T : ℝ) ^ (-1 / 4 : ℝ) * Real.sqrt (1 + comparatorPathLength T xStar) < r)
    (hx₀ : x₀ ∈ shrunkenSet X r
      ((T : ℝ) ^ (-1 / 4 : ℝ) * Real.sqrt (1 + comparatorPathLength T xStar)))
    (hxStar : ∀ t < T, xStar t ∈ X) (hm_pos : ∀ t : Fin T, 0 < m t)
    (hsamp : ∑ t : Fin T, 1 / Real.sqrt (m t : ℝ) ≤ c * (T : ℝ) ^ (1 - a / 2))
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ (t : Fin T) (ξ₀ : Ξ), ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (hu_meas : ∀ t, Measurable (u t)) (hξ_meas : ∀ t i, Measurable (ξ t i))
    (hu_law : ∀ t, μ.map (u t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ_law : ∀ t i, μ.map (ξ t i) = P)
    (hslot_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ (u t ω, fun i ↦ ξ t i ω)) μ)
    (huξ_indep : ∀ t, ProbabilityTheory.IndepFun (u t) (fun ω i ↦ ξ t i ω) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.iIndepFun (ξ t) μ) :
    let S : ℝ := Real.sqrt (1 + comparatorPathLength T xStar)
    let δ : ℝ := (T : ℝ) ^ (-1 / 4 : ℝ) * S
    let η : ℝ := (T : ℝ) ^ (-3 / 4 : ℝ) * S
    1 - γ ≤ μ.real {ω |
      onePointDynamicRegret P X r δ α η x₀ m (fun _ ↦ 0) J xStar
          (fun t ↦ u t ω) (fun t i ↦ ξ t i ω) ≤
        onePointRegretConst d r α U L₀ D_x c *
          (1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ))) *
          ((T : ℝ) ^ (3 / 4 : ℝ) * S + 1)} := by
  have hthm := theorem_onePoint_ge_one (dBar := 1) (delays := fun _ ↦ 0) hd hT1 le_rfl
    hX_conv hX_cl hball hr ha1 hα hU hD_x hγ
    (by simpa using hδ_lt) (by simpa using hx₀) hxStar hm_pos hsamp (fun _ ↦ Nat.zero_le 1)
    hJ_meas hJ_bound hJ_conv hJ_lip hu_meas hξ_meas hu_law hξ_law hslot_indep huξ_indep
    hbatch_indep
  simpa [cumulativeDelay_eq_zero_of_delays_eq_zero] using hthm

end Remarks

/-! ### 3. Polynomial Batch-Sampling Specializations (`\label{eq:sampling example}`) -/

section PolynomialSampling

/-- **Theorem 1 (part 1, polynomial sampling schedule)**: when `1 ≤ dBar`, `0 < b`, and
`0 < a < 1`, instantiating Algorithm 1 with the polynomial batch schedule `m_t = ⌈b (T - t)^a⌉`
(`polySamplingSchedule b a T`) yields high-probability dynamic regret
`≤ C(b, a) · (1 + √(log(4 T / γ))) · ((T^(1 - a / 4) + (T + D_T)^(3 a / 4)) √(1 + dBar * P_T) +
(T + D_T)^(-3 a / 4) T^(a / 4) D_T + dBar)` with `c = 1 / (√b * (1 - a / 2))`. -/
theorem theorem_onePoint_poly_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r α U D_x γ b a : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Fin T → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ : ∀ t : Fin T, Fin (polySamplingSchedule b a T t) → Ω → Ξ}
    (hd : 1 ≤ d) (hT1 : 1 ≤ T) (hdBar : 1 ≤ dBar) (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hb : 0 < b)
    (ha0 : 0 < a) (ha1 : a < 1) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hγ : γ ∈ Set.Ioc 0 1)
    (hδ_lt : (T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar) < r)
    (hx₀ : x₀ ∈ shrunkenSet X r ((T : ℝ) ^ (-a / 4) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)))
    (hxStar : ∀ t < T, xStar t ∈ X)
    (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ (t : Fin T) (ξ₀ : Ξ), ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (hu_meas : ∀ t, Measurable (u t)) (hξ_meas : ∀ t i, Measurable (ξ t i))
    (hu_law : ∀ t, μ.map (u t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ_law : ∀ t i, μ.map (ξ t i) = P)
    (hslot_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ (u t ω, fun i ↦ ξ t i ω)) μ)
    (huξ_indep : ∀ t, ProbabilityTheory.IndepFun (u t) (fun ω i ↦ ξ t i ω) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.iIndepFun (ξ t) μ) :
    let D : ℝ := cumulativeDelay delays
    let S : ℝ := Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)
    let δ : ℝ := (T : ℝ) ^ (-a / 4) * S
    let η : ℝ := ((T : ℝ) + D) ^ (-3 * a / 4) * S
    let c : ℝ := 1 / (Real.sqrt b * (1 - a / 2))
    1 - γ ≤ μ.real {ω | onePointDynamicRegret P X r δ α η x₀
      (polySamplingSchedule b a T) delays J xStar (fun t ↦ u t ω) (fun t i ↦ ξ t i ω) ≤
      onePointRegretConst d r α U L₀ D_x c *
        (1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ))) * (((T : ℝ) ^ (1 - a / 4) +
        ((T : ℝ) + D) ^ (3 * a / 4)) * S + ((T : ℝ) + D) ^ (-3 * a / 4) *
        (T : ℝ) ^ (a / 4) * D + (dBar : ℝ))} :=
  theorem_onePoint_lt_one hd hT1 hdBar hX_conv hX_cl hball hr ha0 ha1 hα hU hD_x hγ
    hδ_lt hx₀ hxStar (polySamplingSchedule_pos hb a)
    (sum_inv_sqrt_polySamplingSchedule_le hb ha0.le (by linarith) T)
    hd_le hJ_meas hJ_bound hJ_conv hJ_lip hu_meas hξ_meas hu_law hξ_law hslot_indep huξ_indep
    hbatch_indep

/-- **Theorem 1 (part 2, polynomial sampling schedule)**: when `1 ≤ dBar`, `0 < b`, and
`1 ≤ a < 2`, instantiating Algorithm 1 with the polynomial batch schedule `m_t = ⌈b (T - t)^a⌉`
(`polySamplingSchedule b a T`) yields high-probability dynamic regret
`≤ C(b, a) · (1 + √(log(4 T / γ))) · ((T + D_T)^(3 / 4) √(1 + dBar * P_T) + dBar)` with
`c = 1 / (√b * (1 - a / 2))`. -/
theorem theorem_onePoint_poly_ge_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d T dBar : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {X : Set (EuclideanSpace ℝ (Fin d))} {r α U D_x γ b a : ℝ}
    {L₀ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin d)} {delays : Fin T → ℕ}
    {J : Fin T → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    {u : Fin T → Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {ξ : ∀ t : Fin T, Fin (polySamplingSchedule b a T t) → Ω → Ξ}
    (hd : 1 ≤ d) (hT1 : 1 ≤ T) (hdBar : 1 ≤ dBar) (hX_conv : Convex ℝ X) (hX_cl : IsClosed X)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ X) (hr : 0 < r) (hb : 0 < b)
    (ha1 : 1 ≤ a) (ha2 : a < 2) (hα : α ∈ Set.Ioc 0 1) (hU : 0 ≤ U)
    (hD_x : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D_x) (hγ : γ ∈ Set.Ioc 0 1)
    (hδ_lt : (T : ℝ) ^ (-1 / 4 : ℝ) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar) < r)
    (hx₀ : x₀ ∈ shrunkenSet X r ((T : ℝ) ^ (-1 / 4 : ℝ) *
      Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)))
    (hxStar : ∀ t < T, xStar t ∈ X)
    (hd_le : ∀ t : Fin T, delays t ≤ dBar)
    (hJ_meas : ∀ t : Fin T, ∀ x ∈ X, Measurable (J t x))
    (hJ_bound : ∀ t : Fin T, ∀ x ∈ X, ∀ ξ₀ : Ξ, |J t x ξ₀| ≤ U)
    (hJ_conv : ∀ (t : Fin T) (ξ₀ : Ξ), ConvexOn ℝ X (fun x ↦ J t x ξ₀))
    (hJ_lip : ∀ (t : Fin T) (ξ₀ : Ξ), LipschitzOnWith L₀ (fun x ↦ J t x ξ₀) X)
    (hu_meas : ∀ t, Measurable (u t)) (hξ_meas : ∀ t i, Measurable (ξ t i))
    (hu_law : ∀ t, μ.map (u t) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (hξ_law : ∀ t i, μ.map (ξ t i) = P)
    (hslot_indep : ProbabilityTheory.iIndepFun (fun t ω ↦ (u t ω, fun i ↦ ξ t i ω)) μ)
    (huξ_indep : ∀ t, ProbabilityTheory.IndepFun (u t) (fun ω i ↦ ξ t i ω) μ)
    (hbatch_indep : ∀ t, ProbabilityTheory.iIndepFun (ξ t) μ) :
    let D : ℝ := cumulativeDelay delays
    let S : ℝ := Real.sqrt (1 + (dBar : ℝ) * comparatorPathLength T xStar)
    let δ : ℝ := (T : ℝ) ^ (-1 / 4 : ℝ) * S
    let η : ℝ := ((T : ℝ) + D) ^ (-3 / 4 : ℝ) * S
    let c : ℝ := 1 / (Real.sqrt b * (1 - a / 2))
    1 - γ ≤ μ.real {ω | onePointDynamicRegret P X r δ α η x₀
      (polySamplingSchedule b a T) delays J xStar (fun t ↦ u t ω) (fun t i ↦ ξ t i ω) ≤
      onePointRegretConst d r α U L₀ D_x c *
        (1 + Real.sqrt (Real.log (4 * (T : ℝ) / γ))) *
        (((T : ℝ) + D) ^ (3 / 4 : ℝ) * S + (dBar : ℝ))} :=
  theorem_onePoint_ge_one hd hT1 hdBar hX_conv hX_cl hball hr ha1 hα hU hD_x hγ
    hδ_lt hx₀ hxStar (polySamplingSchedule_pos hb a)
    (sum_inv_sqrt_polySamplingSchedule_le hb (by linarith) ha2 T)
    hd_le hJ_meas hJ_bound hJ_conv hJ_lip hu_meas hξ_meas hu_law hξ_law hslot_indep huξ_indep
    hbatch_indep

end PolynomialSampling

end Papers.arxiv_2409_16866
