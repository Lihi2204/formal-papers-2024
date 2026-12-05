module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Arab, Milto Hadjikyriakou, Paulo
   Eduardo Oliveira, "Stochastic orders and shape properties for a new distorted proportional
   odds model", arXiv:2411.03828, https://arxiv.org/abs/2411.03828. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03828.DomoAging

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Probability.Cdf.Density

/-!
# Stochastic Comparisons Between the d-oMO Model and the Baseline Distribution

Formalization of Section 4.2 (*Stochastic comparisons between $\nG$ and $F$*) of *Stochastic
orders and shape properties for a new distorted proportional odds model* (`arXiv:2411.03828`,
preprint `ModPropOddsREV1_v5.tex`, lines 547–602) under standard Lean axioms, including exponential
counterexamples and repaired statements for the unnumbered hazard-rate comparison theorem and a
formal refutation of the unnumbered likelihood-ratio comparison theorem.

## Main declarations

- `Papers.arxiv_2411_03828.stochOrderLe_dOmoMeasure_self`,
  `Papers.arxiv_2411_03828.self_stochOrderLe_dOmoMeasure`: Theorem 4.6 (`thm:GLLst`) on
  first-order stochastic dominance between $\nG$ and $F$.
- `Papers.arxiv_2411_03828.not_hazardRateLe_dOmoMeasure_counterexample_one`,
  `Papers.arxiv_2411_03828.not_hazardRateLe_dOmoMeasure_counterexample_two`,
  `Papers.arxiv_2411_03828.hazardRateLe_dOmoMeasure_self`,
  `Papers.arxiv_2411_03828.self_hazardRateLe_dOmoMeasure`: exponential counterexamples and
  repaired statements for the unnumbered hazard-rate order theorem (`ModPropOddsREV1_v5.tex`, line
  574) incorporating the missing $\beta \theta$ factor at $x = 0$.
- `Papers.arxiv_2411_03828.dOmoMeasure_stdExp_one_one_two_witness`,
  `Papers.arxiv_2411_03828.dOmoMeasure_stdExp_one_one_half_witness`,
  `Papers.arxiv_2411_03828.dOmoOrders_standing_nonvacuous_witness`,
  `Papers.arxiv_2411_03828.not_hazardRateLe_self_dOmoMeasure_of_one_lt`,
  `Papers.arxiv_2411_03828.not_hazardRateLe_dOmoMeasure_self_of_lt_one`,
  `Papers.arxiv_2411_03828.not_isLikelihoodRatioDominated_dOmoDensity_swapped_hr_of_one_lt`,
  `Papers.arxiv_2411_03828.not_isLikelihoodRatioDominated_dOmoDensity_swapped_hr_of_lt_one`:
  PHR witnesses, standing-hypothesis non-vacuity witness, impossibility of the unnumbered
  likelihood-ratio theorem's HR premises on continuous nonnegative laws (`ModPropOddsREV1_v5.tex`,
  line 587), and non-vacuous exponential counterexamples under the swapped satisfiable HR premises.

## Source correspondence

Formalizes Section 4.2 (`ModPropOddsREV1_v5.tex`, lines 547–602) of `arXiv:2411.03828`:
- `thm:GLLst`: `stochOrderLe_dOmoMeasure_self`, `self_stochOrderLe_dOmoMeasure`.
- Unnumbered Theorem at line 574: `not_hazardRateLe_dOmoMeasure_counterexample_one`,
  `not_hazardRateLe_dOmoMeasure_counterexample_two`, `hazardRateLe_dOmoMeasure_self`,
  `self_hazardRateLe_dOmoMeasure`.
- Unnumbered Theorem at line 587 (formally refuted): `dOmoOrders_standing_nonvacuous_witness`,
  `not_hazardRateLe_self_dOmoMeasure_of_one_lt`, `not_hazardRateLe_dOmoMeasure_self_of_lt_one`,
  `not_isLikelihoodRatioDominated_dOmoDensity_swapped_hr_of_one_lt`,
  `not_isLikelihoodRatioDominated_dOmoDensity_swapped_hr_of_lt_one`, plus PHR witnesses
  `dOmoMeasure_stdExp_one_one_two_witness` and `dOmoMeasure_stdExp_one_one_half_witness`.

## Formalization Notes

1. In the unnumbered hazard-rate theorem (`ModPropOddsREV1_v5.tex`, line 574), the text states
   $H^*(0) = \alpha^{\theta - 1}$ instead of $H^*(0) = \beta \theta \alpha^{\theta - 1}$;
   `not_hazardRateLe_dOmoMeasure_counterexample_one` and
   `not_hazardRateLe_dOmoMeasure_counterexample_two` refute the unscaled conditions on the unit
   exponential baseline, and `hazardRateLe_dOmoMeasure_self` / `self_hazardRateLe_dOmoMeasure`
   prove the repaired bounds $1 \le \beta \theta \alpha^{\theta - 1}$ and
   $\beta \theta \alpha^{\theta - 1} \le 1$.
2. The unnumbered likelihood-ratio theorem (`ModPropOddsREV1_v5.tex`, lines 587–601) is
   irreparably refuted: for every continuous probability law on $[0, \infty)$, the premise
   $F \le_{hr} \nG$ is universally impossible when $\theta > 1$
   (`not_hazardRateLe_self_dOmoMeasure_of_one_lt`), and the premise $\nG \le_{hr} F$ is universally
   impossible when $0 < \theta < 1$ (`not_hazardRateLe_dOmoMeasure_self_of_lt_one`). Moreover,
   even when the HR premise is swapped to the satisfiable orientation, the density-ratio factors
   $(\alpha + \Lambda_F(x))^{\theta - 1}$ and $(\overline{G}(x)/\overline{F}(x))^2$ vary in
   opposite directions, so neither $F \le_{lr} \nG$ nor $\nG \le_{lr} F$ holds in general
   (`not_isLikelihoodRatioDominated_dOmoDensity_swapped_hr_of_one_lt` and
   `not_isLikelihoodRatioDominated_dOmoDensity_swapped_hr_of_lt_one`). No subsequent claims in
   Section 5 depend on this theorem.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2411_03828

/-! ### Usual stochastic order comparisons -/

section UsualStochasticOrder

/-- First-order stochastic dominance `StochOrderLe (dOmoMeasure μ α β θ) μ` when `1 < θ` and
`1 < α ^ (θ - 1) * β * θ`. -/
theorem stochOrderLe_dOmoMeasure_self (μ : Measure ℝ)
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 1 < θ)
    (hcond : 1 < α ^ (θ - 1) * β * θ) :
    StochOrderLe (dOmoMeasure μ α β θ hα hβ (zero_lt_one.trans hθ)) μ := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hα_pos : 0 < α := lt_of_le_of_ne hα fun h0 ↦ by
    rw [← h0, Real.zero_rpow (sub_pos.mpr hθ).ne', zero_mul, zero_mul] at hcond; linarith
  rw [stochOrderLe_iff]
  intro x
  rcases (survivalFun_nonneg μ x).eq_or_lt with hx0 | hx_pos
  · have hG0 : survivalFun (dOmoMeasure μ α β θ hα hβ hθ0) x = 0 := by
      rw [survivalFun_dOmoMeasure, ← hx0, Real.zero_rpow hθ0.ne', zero_div]
    rw [hG0, ← hx0]
  · have hGx := (survivalFun_dOmoMeasure_pos_iff μ α β θ hα hβ hθ0 x).mpr hx_pos
    rw [survivalFun_le_iff_oddsFun_ge hGx hx_pos, oddsFun_dOmoMeasure μ α β θ hα hβ hθ0 x]
    set y := oddsFun μ x
    have hy := oddsFun_nonneg μ x
    have hmul := mul_le_mul_of_nonneg_left
      (one_add_mul_le_rpow_of_nonneg (div_nonneg hy hα_pos.le) hθ.le)
      (Real.rpow_pos_of_pos hα_pos θ).le
    have hpow1 : α ^ θ * (1 + y / α) ^ θ = (α + y) ^ θ := by
      rw [← Real.mul_rpow hα_pos.le (by positivity)]; congr 1; field_simp
    have hpow2 : α ^ θ * (θ * (y / α)) = α ^ (θ - 1) * θ * y := by
      have hself : α ^ θ = α * α ^ (θ - 1) := by
        conv_lhs => rw [show θ = 1 + (θ - 1) by ring]
        rw [Real.rpow_add hα_pos, Real.rpow_one]
      rw [hself]; field_simp
    rw [mul_add, mul_one, hpow1, hpow2] at hmul
    have hdiff : α ^ (θ - 1) * β * θ * y ≤ β * ((α + y) ^ θ - α ^ θ) := by
      linarith [mul_le_mul_of_nonneg_left (show α ^ (θ - 1) * θ * y ≤ (α + y) ^ θ - α ^ θ by
        linarith) hβ.le]
    exact (calc y = 1 * y := (one_mul y).symm
      _ ≤ α ^ (θ - 1) * β * θ * y := mul_le_mul_of_nonneg_right hcond.le hy).trans hdiff

/-- First-order stochastic dominance `StochOrderLe μ (dOmoMeasure μ α β θ)` when `0 < θ < 1`,
`0 < α`, and `α ^ (θ - 1) * β * θ < 1`. -/
theorem self_stochOrderLe_dOmoMeasure (μ : Measure ℝ)
    (α β θ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hcond : α ^ (θ - 1) * β * θ < 1) :
    StochOrderLe μ (dOmoMeasure μ α β θ hα.le hβ hθ0) := by
  rw [stochOrderLe_iff]
  intro x
  rcases (survivalFun_nonneg μ x).eq_or_lt with hx0 | hx_pos
  · have hG0 : survivalFun (dOmoMeasure μ α β θ hα.le hβ hθ0) x = 0 := by
      rw [survivalFun_dOmoMeasure, ← hx0, Real.zero_rpow hθ0.ne', zero_div]
    rw [hG0, ← hx0]
  · have hGx := (survivalFun_dOmoMeasure_pos_iff μ α β θ hα.le hβ hθ0 x).mpr hx_pos
    rw [survivalFun_le_iff_oddsFun_ge hx_pos hGx, oddsFun_dOmoMeasure μ α β θ hα.le hβ hθ0 x]
    set y := oddsFun μ x
    have hy := oddsFun_nonneg μ x
    have hbern := one_add_mul_le_rpow_of_nonneg (mul_nonneg hθ0.le (div_nonneg hy hα.le))
      ((one_le_inv₀ hθ0).mpr hθ1.le)
    rw [show θ⁻¹ * (θ * (y / α)) = y / α by field_simp [hθ0.ne']] at hbern
    have hrpow_le : (1 + y / α) ^ θ ≤ ((1 + θ * (y / α)) ^ θ⁻¹) ^ θ :=
      Real.rpow_le_rpow (by positivity) hbern hθ0.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ0.ne', Real.rpow_one] at hrpow_le
    have hmul := mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_pos_of_pos hα θ).le
    have hpow1 : α ^ θ * (1 + y / α) ^ θ = (α + y) ^ θ := by
      rw [← Real.mul_rpow hα.le (by positivity)]; congr 1; field_simp
    have hpow2 : α ^ θ * (θ * (y / α)) = α ^ (θ - 1) * θ * y := by
      have hself : α ^ θ = α * α ^ (θ - 1) := by
        conv_lhs => rw [show θ = 1 + (θ - 1) by ring]
        rw [Real.rpow_add hα, Real.rpow_one]
      rw [hself]; field_simp
    rw [mul_add, mul_one, hpow1, hpow2] at hmul
    have hdiff : β * ((α + y) ^ θ - α ^ θ) ≤ α ^ (θ - 1) * β * θ * y := by
      linarith [mul_le_mul_of_nonneg_left (show (α + y) ^ θ - α ^ θ ≤ α ^ (θ - 1) * θ * y by
        linarith) hβ.le]
    exact hdiff.trans (calc α ^ (θ - 1) * β * θ * y ≤ 1 * y :=
      mul_le_mul_of_nonneg_right hcond.le hy
      _ = y := one_mul y)

end UsualStochasticOrder

/-! ### Hazard-rate order: exponential counterexamples and repaired theorems -/

section HazardRateOrderAndErratum

private lemma stdExp_dOmo_one_odds_eq {α β θ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ) :
    survivalFun stdExpMeasure 0 = 1 ∧
      survivalFun (dOmoMeasure stdExpMeasure α β θ hα hβ hθ) 0 = 1 ∧
      0 < survivalFun stdExpMeasure 1 ∧
      0 < survivalFun (dOmoMeasure stdExpMeasure α β θ hα hβ hθ) 1 ∧
      oddsFun stdExpMeasure 1 = Real.exp 1 - 1 ∧
      oddsFun (dOmoMeasure stdExpMeasure α β θ hα hβ hθ) 1 =
        β * ((α + (Real.exp 1 - 1)) ^ θ - α ^ θ) := by
  have hS0 : survivalFun stdExpMeasure 0 = 1 := by simp
  have hG0 : survivalFun (dOmoMeasure stdExpMeasure α β θ hα hβ hθ) 0 = 1 := by
    rw [survivalFun_dOmoMeasure_eq_inv _ α β θ hα hβ hθ (survivalFun_stdExpMeasure_pos 0),
      oddsFun_apply, cdf_stdExpMeasure_of_nonneg le_rfl,
      survivalFun_stdExpMeasure_of_nonneg le_rfl]
    simp
  have hS1 := survivalFun_stdExpMeasure_pos 1
  have hG1 := (survivalFun_dOmoMeasure_pos_iff stdExpMeasure α β θ hα hβ hθ 1).mpr hS1
  have hO1 : oddsFun stdExpMeasure 1 = Real.exp 1 - 1 := by
    rw [stdExpMeasure_def, oddsFun_expMeasure one_pos zero_le_one, one_mul]
  have hOG1 : oddsFun (dOmoMeasure stdExpMeasure α β θ hα hβ hθ) 1 =
      β * ((α + (Real.exp 1 - 1)) ^ θ - α ^ θ) := by
    rw [oddsFun_dOmoMeasure stdExpMeasure α β θ hα hβ hθ 1, hO1]
  exact ⟨hS0, hG0, hS1, hG1, hO1, hOG1⟩

/-- Exponential counterexample to the first part of the unnumbered hazard-rate order theorem: for
`α = 2`, `θ = 2`, `β = 1/10`, and `μ = stdExpMeasure`, one has `α ^ (θ - 1) > 1` and `dOmoT α β θ`
monotone increasing on `[0, ∞)`, yet
`¬ HazardRateLe (dOmoMeasure stdExpMeasure 2 (1/10) 2 ...) stdExpMeasure`. -/
theorem not_hazardRateLe_dOmoMeasure_counterexample_one :
    (1 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) - 1) ∧
      MonotoneOn (dOmoT 2 (1 / 10) 2) (Set.Ici 0) ∧
      ¬ HazardRateLe
        (dOmoMeasure stdExpMeasure 2 (1 / 10) 2 (by norm_num) (by norm_num) (by norm_num))
        stdExpMeasure := by
  have hT : MonotoneOn (dOmoT 2 (1 / 10) 2) (Set.Ici 0) := by
    refine dOmoT_monotoneOn_of_dOmoD_nonpos (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ ?_
    rw [dOmoD_apply]; norm_num; nlinarith
  refine ⟨by norm_num, hT, fun hhr ↦ ?_⟩
  obtain ⟨hS0, hG0, hS1, hG1, hO1, hOG1⟩ :=
    stdExp_dOmo_one_odds_eq (α := 2) (β := 1 / 10) (θ := 2)
      (by norm_num) (by norm_num) (by norm_num)
  rw [hazardRateLe_iff] at hhr
  have hineq := hhr le_rfl zero_le_one
  rw [hS0, hG0, mul_one, one_mul] at hineq
  have hodds := (survivalFun_le_iff_oddsFun_ge hG1 hS1).mp hineq
  rw [hO1, hOG1] at hodds
  set y : ℝ := Real.exp 1 - 1
  have hy_pos : 0 < y := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
  have hy_lt : y < 2 := by have := Real.exp_one_lt_d9; linarith
  have hpow : ((2 : ℝ) + y) ^ (2 : ℝ) - (2 : ℝ) ^ (2 : ℝ) = 4 * y + y ^ 2 := by norm_num; ring
  rw [hpow] at hodds
  nlinarith

/-- Exponential counterexample to the second part of the unnumbered hazard-rate order theorem: for
`α = 2`, `θ = 1/2`, `β = 10`, and `μ = stdExpMeasure`, one has `α ^ (θ - 1) < 1` and `dOmoT α β θ`
antitone on `[0, ∞)`, yet
`¬ HazardRateLe stdExpMeasure (dOmoMeasure stdExpMeasure 2 10 (1/2) ...)`. -/
theorem not_hazardRateLe_dOmoMeasure_counterexample_two :
    (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) < 1 ∧
      AntitoneOn (dOmoT 2 10 (1 / 2)) (Set.Ici 0) ∧
      ¬ HazardRateLe stdExpMeasure
        (dOmoMeasure stdExpMeasure 2 10 (1 / 2) (by norm_num) (by norm_num) (by norm_num)) := by
  have hT : AntitoneOn (dOmoT 2 10 (1 / 2)) (Set.Ici 0) := by
    refine dOmoT_antitoneOn_of_dOmoD_nonneg (by norm_num) (by norm_num) (by norm_num) fun x hx ↦ ?_
    obtain ⟨_, hD⟩ := dOmoD_pos_on_Ici (α := 2) (β := 10) (θ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by
        rw [dOmoD_zero]
        have hsqrt : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
        linarith) (by norm_num)
    exact hD x hx
  refine ⟨Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num), hT, fun hhr ↦ ?_⟩
  obtain ⟨hS0, hG0, hS1, hG1, hO1, hOG1⟩ :=
    stdExp_dOmo_one_odds_eq (α := 2) (β := 10) (θ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  rw [hazardRateLe_iff] at hhr
  have hineq := hhr le_rfl zero_le_one
  rw [hS0, hG0, mul_one, one_mul] at hineq
  have hodds := (survivalFun_le_iff_oddsFun_ge hS1 hG1).mp hineq
  rw [hO1, hOG1] at hodds
  set y : ℝ := Real.exp 1 - 1
  have hy_pos : 0 < y := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
  have hy_lt : y < 2 := by have := Real.exp_one_lt_d9; linarith
  set r1 : ℝ := (2 + y) ^ (1 / 2 : ℝ)
  set r2 : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ)
  have hr1_sq : r1 ^ 2 = 2 + y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hr2_sq : r2 ^ 2 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hr1_lt : r1 < 2 := h4 ▸ Real.rpow_lt_rpow (by linarith) (by linarith) (by norm_num)
  have hr2_lt : r2 < 2 := h4 ▸ Real.rpow_lt_rpow zero_le_two (by norm_num) (by norm_num)
  have hr_sum_pos : 0 < r1 + r2 :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg (by linarith) _) (Real.rpow_pos_of_pos zero_lt_two _)
  have hdiff_sq : (r1 - r2) * (r1 + r2) = y := by
    calc _ = r1 ^ 2 - r2 ^ 2 := by ring
      _ = (2 + y) - 2 := by rw [hr1_sq, hr2_sq]
      _ = y := by ring
  have hmul_ineq : 10 * y ≤ y * (r1 + r2) := by
    calc 10 * y = (10 * (r1 - r2)) * (r1 + r2) := by rw [← hdiff_sq]; ring
      _ ≤ y * (r1 + r2) := mul_le_mul_of_nonneg_right hodds hr_sum_pos.le
  nlinarith

private lemma hazardRateLe_of_antitoneOn_log_ratio {μ ν : Measure ℝ}
    (hpos_iff : ∀ x : ℝ, 0 < survivalFun ν x ↔ 0 < survivalFun μ x)
    (hlog : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → 0 < survivalFun μ t →
      Real.log (survivalFun ν t) - Real.log (survivalFun μ t) ≤
        Real.log (survivalFun ν s) - Real.log (survivalFun μ s)) :
    HazardRateLe ν μ := by
  rw [hazardRateLe_iff]
  intro s t hs hst
  rcases (survivalFun_nonneg μ t).eq_or_lt with ht0 | ht_pos
  · have hνt0 : survivalFun ν t = 0 := by
      by_contra hne
      have hpos : 0 < survivalFun ν t := lt_of_le_of_ne (survivalFun_nonneg ν t) (Ne.symm hne)
      rw [hpos_iff] at hpos; linarith
    rw [hνt0, zero_mul]
    exact mul_nonneg (survivalFun_nonneg ν s) (survivalFun_nonneg μ t)
  · have hs_pos : 0 < survivalFun μ s := ht_pos.trans_le (antitone_survivalFun μ hst)
    have hνt_pos := (hpos_iff t).mpr ht_pos
    have hνs_pos := (hpos_iff s).mpr hs_pos
    rw [← Real.log_le_log_iff (mul_pos hνt_pos hs_pos) (mul_pos hνs_pos ht_pos),
      Real.log_mul hνt_pos.ne' hs_pos.ne', Real.log_mul hνs_pos.ne' ht_pos.ne']
    linarith [hlog hs hst ht_pos]

private lemma hasDerivAt_id_sub_dOmoPsi {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun v ↦ v - dOmoPsi α β θ v)
      (1 - β * θ * dOmoT α β θ (Real.exp u - 1)) u :=
  (hasDerivAt_id u).sub (hasDerivAt_dOmoPsi hα hβ hθ hu)

private lemma hazardRateLe_dOmoMeasure_of_pos_alpha_aux {μ ν : Measure ℝ}
    (hpos_iff : ∀ x : ℝ, 0 < survivalFun ν x ↔ 0 < survivalFun μ x)
    (hlog : ∀ x : ℝ, 0 < survivalFun μ x →
      Real.log (survivalFun ν x) - Real.log (survivalFun μ x) =
        cumHazardFun μ x - cumHazardFun ν x)
    (hmono : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → 0 < survivalFun μ t →
      cumHazardFun μ t - cumHazardFun ν t ≤ cumHazardFun μ s - cumHazardFun ν s) :
    HazardRateLe ν μ :=
  hazardRateLe_of_antitoneOn_log_ratio hpos_iff fun s t hs hst ht_pos ↦ by
    rw [hlog t ht_pos, hlog s (ht_pos.trans_le (antitone_survivalFun μ hst))]
    exact hmono hs hst ht_pos

/-- Repaired hazard-rate order theorem (first part): if `dOmoT α β θ` is monotone increasing on
`[0, ∞)` and $1 \le \beta \theta \alpha^{\theta - 1}$, then `HazardRateLe (dOmoMeasure μ α β θ) μ`.
-/
theorem hazardRateLe_dOmoMeasure_self (μ : Measure ℝ)
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 0 < θ)
    (hT : MonotoneOn (dOmoT α β θ) (Set.Ici 0))
    (h0 : 1 ≤ β * θ * α ^ (θ - 1)) :
    HazardRateLe (dOmoMeasure μ α β θ hα hβ hθ) μ := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hθ1 : θ = 1 := by
      by_contra hne
      rw [Real.zero_rpow (sub_ne_zero.mpr hne), mul_zero] at h0; linarith
    subst hθ1
    simp only [sub_self, Real.rpow_zero, mul_one] at h0
    refine hazardRateLe_of_antitoneOn_log_ratio
      (survivalFun_dOmoMeasure_pos_iff μ 0 β 1 le_rfl hβ one_pos) fun s t _ hst ht_pos ↦ ?_
    have hs_pos : 0 < survivalFun μ s := ht_pos.trans_le (antitone_survivalFun μ hst)
    have hνt_pos := (survivalFun_dOmoMeasure_pos_iff μ 0 β 1 le_rfl hβ one_pos t).mpr ht_pos
    have hνs_pos := (survivalFun_dOmoMeasure_pos_iff μ 0 β 1 le_rfl hβ one_pos s).mpr hs_pos
    rw [← Real.log_div hνt_pos.ne' ht_pos.ne', ← Real.log_div hνs_pos.ne' hs_pos.ne',
      Real.log_le_log_iff (div_pos hνt_pos ht_pos) (div_pos hνs_pos hs_pos),
      survivalFun_dOmoMeasure_theta_one μ le_rfl hβ t,
      survivalFun_dOmoMeasure_theta_one μ le_rfl hβ s,
      div_div, div_mul_cancel_right₀ ht_pos.ne',
      div_div, div_mul_cancel_right₀ hs_pos.ne']
    have hdt : 0 < survivalFun μ t + β * (1 - survivalFun μ t) := by
      have := survivalFun_le_one μ t; positivity
    have hds : 0 < survivalFun μ s + β * (1 - survivalFun μ s) := by
      have := survivalFun_le_one μ s; positivity
    rw [inv_le_inv₀ hdt hds]
    have := antitone_survivalFun μ hst
    nlinarith
  · set φ : ℝ → ℝ := fun u ↦ u - dOmoPsi α β θ u
    have hcont : ContinuousOn φ (Set.Ici 0) := fun u (hu : 0 ≤ u) ↦
      (hasDerivAt_id_sub_dOmoPsi hα_pos hβ hθ hu).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (interior (Set.Ici (0 : ℝ))) := fun u hu ↦
      (hasDerivAt_id_sub_dOmoPsi hα_pos hβ hθ
        (interior_subset hu)).differentiableAt.differentiableWithinAt
    have hanti : AntitoneOn φ (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff fun u hu ↦ ?_
      rw [(hasDerivAt_id_sub_dOmoPsi hα_pos hβ hθ (interior_subset hu)).deriv]
      rw [interior_Ici] at hu
      have hu1 : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu.le)
      have hTu : α ^ (θ - 1) ≤ dOmoT α β θ (Real.exp u - 1) := by
        simpa only [dOmoT_zero] using hT le_rfl hu1 hu1
      linarith [mul_le_mul_of_nonneg_left hTu (mul_pos hβ hθ).le]
    refine hazardRateLe_dOmoMeasure_of_pos_alpha_aux
      (survivalFun_dOmoMeasure_pos_iff μ α β θ hα_pos.le hβ hθ) (fun x hx ↦ ?_)
      fun s t _ hst ht_pos ↦ ?_
    · rw [cumHazardFun_def, cumHazardFun_def]; ring
    · have hs_pos : 0 < survivalFun μ s := ht_pos.trans_le (antitone_survivalFun μ hst)
      rw [cumHazardFun_dOmoMeasure_eq_dOmoPsi μ hα_pos.le hβ hθ ht_pos,
        cumHazardFun_dOmoMeasure_eq_dOmoPsi μ hα_pos.le hβ hθ hs_pos]
      exact hanti (cumHazardFun_nonneg μ s) (cumHazardFun_nonneg μ t)
        (monotoneOn_cumHazardFun μ hs_pos ht_pos hst)

/-- Repaired hazard-rate order theorem (second part): if `0 < α`, `dOmoT α β θ` is antitone on
`[0, ∞)`, and $\beta \theta \alpha^{\theta - 1} \le 1$, then
`HazardRateLe μ (dOmoMeasure μ α β θ)`. -/
theorem self_hazardRateLe_dOmoMeasure (μ : Measure ℝ)
    (α β θ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ)
    (hT : AntitoneOn (dOmoT α β θ) (Set.Ici 0))
    (h0 : β * θ * α ^ (θ - 1) ≤ 1) :
    HazardRateLe μ (dOmoMeasure μ α β θ hα.le hβ hθ) := by
  set φ : ℝ → ℝ := fun u ↦ u - dOmoPsi α β θ u
  have hcont : ContinuousOn φ (Set.Ici 0) := fun u (hu : 0 ≤ u) ↦
    (hasDerivAt_id_sub_dOmoPsi hα hβ hθ hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Ici (0 : ℝ))) := fun u hu ↦
    (hasDerivAt_id_sub_dOmoPsi hα hβ hθ
      (interior_subset hu)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff fun u hu ↦ ?_
    rw [(hasDerivAt_id_sub_dOmoPsi hα hβ hθ (interior_subset hu)).deriv]
    rw [interior_Ici] at hu
    have hu1 : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu.le)
    have hTu : dOmoT α β θ (Real.exp u - 1) ≤ α ^ (θ - 1) := by
      simpa only [dOmoT_zero] using hT le_rfl hu1 hu1
    linarith [mul_le_mul_of_nonneg_left hTu (mul_pos hβ hθ).le]
  refine hazardRateLe_dOmoMeasure_of_pos_alpha_aux
    (fun x ↦ (survivalFun_dOmoMeasure_pos_iff μ α β θ hα.le hβ hθ x).symm)
    (fun x _ ↦ by rw [cumHazardFun_def, cumHazardFun_def]; ring)
    fun s t _ hst ht_pos ↦ ?_
  have hμt_pos := (survivalFun_dOmoMeasure_pos_iff μ α β θ hα.le hβ hθ t).mp ht_pos
  have hμs_pos : 0 < survivalFun μ s := hμt_pos.trans_le (antitone_survivalFun μ hst)
  rw [cumHazardFun_dOmoMeasure_eq_dOmoPsi μ hα.le hβ hθ hμt_pos,
    cumHazardFun_dOmoMeasure_eq_dOmoPsi μ hα.le hβ hθ hμs_pos]
  have hle := hmono (cumHazardFun_nonneg μ s) (cumHazardFun_nonneg μ t)
    (monotoneOn_cumHazardFun μ hμs_pos hμt_pos hst)
  simp only [φ] at hle
  linarith

end HazardRateOrderAndErratum

/-! ### Likelihood-ratio order: counterexamples and repaired theorems -/

section LikelihoodRatioOrderAndErratum

private lemma dOmoMeasure_stdExp_one_one_eq_expMeasure (θ : ℝ) (hθ : 0 < θ) :
    dOmoMeasure stdExpMeasure 1 1 θ zero_le_one one_pos hθ = expMeasure θ := by
  let _ : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  refine (survivalFun_eq_iff _ _).mp fun x ↦ ?_
  rcases le_or_gt 0 x with hx | hx
  · rw [survivalFun_dOmoMeasure, survivalFun_expMeasure_of_nonneg hθ hx,
      cdf_stdExpMeasure_of_nonneg hx, survivalFun_stdExpMeasure_of_nonneg hx]
    have hpow : (Real.exp (-x)) ^ θ = Real.exp (-θ * x) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [show 1 * Real.exp (-x) + (1 - Real.exp (-x)) = 1 by ring, Real.one_rpow, one_mul,
      one_mul, hpow]
    ring
  · have hcdf0 : cdf stdExpMeasure x = 0 := cdf_stdExpMeasure_of_nonpos hx.le
    have hS1 : survivalFun stdExpMeasure x = 1 := by rw [survivalFun_def, hcdf0, sub_zero]
    rw [survivalFun_dOmoMeasure, survivalFun_expMeasure_of_neg hθ hx, hS1, hcdf0]
    simp

private lemma dOmoDensity_stdExp_one_one_eq_exponentialPDFReal (θ : ℝ) :
    dOmoDensity stdExpMeasure (exponentialPDFReal 1) 1 1 θ = exponentialPDFReal θ := by
  ext x
  rcases le_or_gt 0 x with hx | hx
  · rw [dOmoDensity_apply, oddsFun_apply, cdf_stdExpMeasure_of_nonneg hx,
      survivalFun_stdExpMeasure_of_nonneg hx]
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have h1 : 1 + (1 - Real.exp (-x)) / Real.exp (-x) = (Real.exp (-x))⁻¹ := by
      field_simp; ring
    have hpow1 : ((Real.exp (-x))⁻¹) ^ (θ - 1) = Real.exp ((θ - 1) * x) := by
      rw [← Real.exp_neg, neg_neg, ← Real.exp_mul]; congr 1; ring
    have hpow2 : ((Real.exp (-x))⁻¹) ^ θ = Real.exp (θ * x) := by
      rw [← Real.exp_neg, neg_neg, ← Real.exp_mul]; congr 1; ring
    have hinv : (1 + (Real.exp (θ * x) - 1))⁻¹ = Real.exp (-θ * x) := by
      rw [add_sub_cancel, ← Real.exp_neg]; congr 1; ring
    have hf1 : exponentialPDFReal 1 x = Real.exp (-x) := by
      rw [exponentialPDFReal, gammaPDFReal]; simp [ite_eq_left hx]
    have hfθ : exponentialPDFReal θ x = θ * Real.exp (-(θ * x)) := by
      rw [exponentialPDFReal, gammaPDFReal]; simp [ite_eq_left hx]
    have hdiv : Real.exp (-θ * x) / Real.exp (-x) = Real.exp ((1 - θ) * x) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [h1, Real.one_rpow, hpow2, one_mul, one_mul, hinv, hpow1, hf1, hfθ, hdiv]
    calc θ * Real.exp ((θ - 1) * x) * (Real.exp ((1 - θ) * x)) ^ 2 * Real.exp (-x)
        = θ * (Real.exp ((θ - 1) * x) * (Real.exp ((1 - θ) * x) * Real.exp ((1 - θ) * x)) *
            Real.exp (-x)) := by ring
      _ = θ * Real.exp (-(θ * x)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  · have hf1 : exponentialPDFReal 1 x = 0 := by
      rw [exponentialPDFReal, gammaPDFReal]; simp [ite_eq_right (not_le.mpr hx)]
    have hfθ : exponentialPDFReal θ x = 0 := by
      rw [exponentialPDFReal, gammaPDFReal]; simp [ite_eq_right (not_le.mpr hx)]
    rw [dOmoDensity_apply, hf1, hfθ, mul_zero]

/-- Exponential witness for `α = 1`, `β = 1`, `θ = 2` (`1 < θ`) on `stdExpMeasure`: the
transformed law is `expMeasure 2`, so `HazardRateLe G stdExpMeasure` and
`IsLikelihoodRatioDominated g f` (`G ≤_lr F`) hold, whereas `¬ IsLikelihoodRatioDominated f g`. -/
theorem dOmoMeasure_stdExp_one_one_two_witness :
    let G := dOmoMeasure stdExpMeasure 1 1 2 zero_le_one one_pos two_pos
    let f := exponentialPDFReal 1
    let g := dOmoDensity stdExpMeasure f 1 1 2
    HazardRateLe G stdExpMeasure ∧
      IsLikelihoodRatioDominated g f ∧
      ¬ IsLikelihoodRatioDominated f g := by
  dsimp only
  rw [dOmoMeasure_stdExp_one_one_eq_expMeasure 2 two_pos,
    dOmoDensity_stdExp_one_one_eq_exponentialPDFReal 2, stdExpMeasure_def]
  exact ⟨hazardRateLe_expMeasure_two_one,
    isLikelihoodRatioDominated_exponentialPDFReal_two_one,
    not_isLikelihoodRatioDominated_exponentialPDFReal_one_two⟩

/-- Exponential witness for `α = 1`, `β = 1`, `θ = 1/2` (`0 < θ < 1`) on `stdExpMeasure`: the
transformed law is `expMeasure (1/2)`, so `HazardRateLe stdExpMeasure G` and
`IsLikelihoodRatioDominated f g` (`F ≤_lr G`) hold, whereas `¬ IsLikelihoodRatioDominated g f`. -/
theorem dOmoMeasure_stdExp_one_one_half_witness :
    let G := dOmoMeasure stdExpMeasure 1 1 (1 / 2) zero_le_one one_pos (by norm_num)
    let f := exponentialPDFReal 1
    let g := dOmoDensity stdExpMeasure f 1 1 (1 / 2)
    HazardRateLe stdExpMeasure G ∧
      IsLikelihoodRatioDominated f g ∧
      ¬ IsLikelihoodRatioDominated g f := by
  dsimp only
  rw [dOmoMeasure_stdExp_one_one_eq_expMeasure (1 / 2) (by norm_num),
    dOmoDensity_stdExp_one_one_eq_exponentialPDFReal (1 / 2), stdExpMeasure_def]
  refine ⟨(hazardRateLe_expMeasure_iff one_pos (by norm_num)).mpr (by norm_num),
    (isLikelihoodRatioDominated_exponentialPDFReal_iff one_pos (by norm_num)).mpr (by norm_num), ?_⟩
  rw [isLikelihoodRatioDominated_exponentialPDFReal_iff (by norm_num) one_pos]
  norm_num

/-- Standing-hypothesis non-vacuity witness for Section 4.2: `stdExpMeasure` is a continuous
probability law on `[0, ∞)` with density `exponentialPDFReal 1`, jointly satisfying all standing
hypotheses of `not_hazardRateLe_self_dOmoMeasure_of_one_lt` and
`not_hazardRateLe_dOmoMeasure_self_of_lt_one`, together with valid parameter triples for `1 < θ`
(`α = 2, β = 1/4, θ = 2`) and `0 < θ < 1` (`α = 4, β = 4, θ = 1/2`). -/
theorem dOmoOrders_standing_nonvacuous_witness :
    IsProbabilityMeasure stdExpMeasure ∧
      stdExpMeasure (Set.Iio 0) = 0 ∧
      Continuous (cdf stdExpMeasure) ∧
      (stdExpMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal 1 x)) ∧
      ContinuousOn (exponentialPDFReal 1) (Set.Ioi 0) ∧
      ((0 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 / 4 ∧ (1 : ℝ) < 2) ∧
      ((0 : ℝ) ≤ 4 ∧ (0 : ℝ) < 4 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) := by
  have hIio : stdExpMeasure (Set.Iio 0) = 0 := by
    rw [stdExpMeasure_def, show expMeasure 1 =
      volume.withDensity fun x ↦ ENNReal.ofReal (exponentialPDFReal 1 x) from rfl,
      withDensity_apply _ measurableSet_Iio]
    exact setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ by
      rw [exponentialPDFReal, gammaPDFReal]
      simp [ite_eq_right (not_le.mpr hx)]
  have hcont_f : ContinuousOn (exponentialPDFReal 1) (Set.Ioi 0) :=
    (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x))).congr
      fun x (hx : 0 < x) ↦ by
        rw [exponentialPDFReal, gammaPDFReal]
        simp [ite_eq_left hx.le]
  let _ : NullSingletonClass stdExpMeasure := by rw [stdExpMeasure_def]; infer_instance
  refine ⟨inferInstance, hIio, Measure.continuous_cdf_of_noAtoms stdExpMeasure, rfl, hcont_f,
    by norm_num, by norm_num⟩

private lemma dOmoOrders_cdf_zero_of_continuous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ)) :
    cdf μ 0 = 0 := by
  have _ : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  exact Measure.cdf_eq_zero_of_measure_Iio_eq_zero μ h0

private lemma exists_nonneg_oddsFun_eq_of_continuous {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ)) {M : ℝ} (hM : 0 < M) :
    ∃ t ≥ 0, 0 < survivalFun μ t ∧ oddsFun μ t = M := by
  have hcdf0 := dOmoOrders_cdf_zero_of_continuous h0 hcont
  set p : ℝ := M / (M + 1)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨T₀, hT₀⟩ :=
    eventually_atTop.mp ((tendsto_cdf_atTop μ).eventually (eventually_gt_nhds hp1))
  set T : ℝ := max 1 T₀
  have hT_pos : 0 ≤ T := (zero_le_one.trans (le_max_left 1 T₀))
  have hp_le : p ≤ cdf μ T := (hT₀ T (le_max_right 1 T₀)).le
  obtain ⟨t, ht_mem, ht_eq⟩ :=
    intermediate_value_Icc hT_pos hcont.continuousOn ⟨by linarith, hp_le⟩
  have hSt : 0 < survivalFun μ t := by
    rw [survivalFun_def, ht_eq]
    exact sub_pos.mpr hp1
  have hOt : oddsFun μ t = M := by
    rw [oddsFun_apply, ht_eq, survivalFun_def, ht_eq]
    dsimp only [p]
    field_simp
    ring
  exact ⟨t, ht_mem.1, hSt, hOt⟩

/-- Formal refutation of part 1 of the unnumbered likelihood-ratio theorem
(`ModPropOddsREV1_v5.tex`, line 590): for any continuous baseline probability measure `μ`
supported on `[0, ∞)` and all parameters `0 ≤ α`, `0 < β`, `1 < θ`, the hypothesis
`HazardRateLe μ (dOmoMeasure μ α β θ)` is universally impossible (`¬ HazardRateLe μ G`). -/
theorem not_hazardRateLe_self_dOmoMeasure_of_one_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ))
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ : 1 < θ) :
    ¬ HazardRateLe μ (dOmoMeasure μ α β θ hα hβ (zero_lt_one.trans hθ)) := by
  intro hhr
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hcdf0 := dOmoOrders_cdf_zero_of_continuous h0 hcont
  have hSμ0 : survivalFun μ 0 = 1 := by rw [survivalFun_def, hcdf0, sub_zero]
  have hSG0 : survivalFun (dOmoMeasure μ α β θ hα hβ hθ0) 0 = 1 := by
    rw [survivalFun_dOmoMeasure, hcdf0, hSμ0]
    simp [Real.one_rpow]
  set M : ℝ := max 1 (max (β * α ^ θ) ((2 / β) ^ (1 / (θ - 1)))) + 1
  have hM1 : 1 < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hM_pos : 0 < M := zero_lt_one.trans hM1
  have hM_α : β * α ^ θ < M :=
    (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))
  have hM_rpow : (2 / β) ^ (1 / (θ - 1)) < M :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))
  obtain ⟨t, ht0, hSt, hOt⟩ := exists_nonneg_oddsFun_eq_of_continuous h0 hcont hM_pos
  have hGt := (survivalFun_dOmoMeasure_pos_iff μ α β θ hα hβ hθ0 t).mpr hSt
  have hsurv_le : survivalFun μ t ≤ survivalFun (dOmoMeasure μ α β θ hα hβ hθ0) t := by
    have hineq := hazardRateLe_iff.mp hhr le_rfl ht0
    rwa [hSμ0, hSG0, mul_one, one_mul] at hineq
  have hodds_le := (survivalFun_le_iff_oddsFun_ge hSt hGt).mp hsurv_le
  rw [oddsFun_dOmoMeasure μ α β θ hα hβ hθ0 t, hOt] at hodds_le
  have hpow_lt : ((2 / β) ^ (1 / (θ - 1))) ^ (θ - 1) < M ^ (θ - 1) :=
    Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hM_rpow (sub_pos.mpr hθ)
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_pos.mpr hθ).ne',
    Real.rpow_one] at hpow_lt
  have hmul1 : 2 / β * M < M ^ (θ - 1) * M := mul_lt_mul_of_pos_right hpow_lt hM_pos
  rw [Real.rpow_sub_one hM_pos.ne' θ, div_mul_cancel₀ _ hM_pos.ne'] at hmul1
  have hmul2 : 2 * M < β * M ^ θ := by
    calc 2 * M = β * (2 / β * M) := by field_simp [hβ.ne']
      _ < β * M ^ θ := mul_lt_mul_of_pos_left hmul1 hβ
  have hpow_αM : M ^ θ ≤ (α + M) ^ θ :=
    Real.rpow_le_rpow hM_pos.le (le_add_of_nonneg_left hα) hθ0.le
  linarith [mul_le_mul_of_nonneg_left hpow_αM hβ.le]

/-- Formal refutation of part 2 of the unnumbered likelihood-ratio theorem
(`ModPropOddsREV1_v5.tex`, line 592): for any continuous baseline probability measure `μ`
supported on `[0, ∞)` and all parameters `0 ≤ α`, `0 < β`, `0 < θ < 1`, the hypothesis
`HazardRateLe (dOmoMeasure μ α β θ) μ` is universally impossible (`¬ HazardRateLe G μ`). -/
theorem not_hazardRateLe_dOmoMeasure_self_of_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hcont : Continuous (cdf μ))
    (α β θ : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ¬ HazardRateLe (dOmoMeasure μ α β θ hα hβ hθ0) μ := by
  intro hhr
  have hcdf0 := dOmoOrders_cdf_zero_of_continuous h0 hcont
  have hSμ0 : survivalFun μ 0 = 1 := by rw [survivalFun_def, hcdf0, sub_zero]
  have hSG0 : survivalFun (dOmoMeasure μ α β θ hα hβ hθ0) 0 = 1 := by
    rw [survivalFun_dOmoMeasure, hcdf0, hSμ0]
    simp [Real.one_rpow]
  set M : ℝ := max 1 (max α ((4 * β) ^ (1 / (1 - θ)))) + 1
  have hM1 : 1 < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hM_pos : 0 < M := zero_lt_one.trans hM1
  have hα_lt_M : α < M := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))
  have hM_rpow : (4 * β) ^ (1 / (1 - θ)) < M :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))
  obtain ⟨t, ht0, hSt, hOt⟩ := exists_nonneg_oddsFun_eq_of_continuous h0 hcont hM_pos
  have hGt := (survivalFun_dOmoMeasure_pos_iff μ α β θ hα hβ hθ0 t).mpr hSt
  have hsurv_le : survivalFun (dOmoMeasure μ α β θ hα hβ hθ0) t ≤ survivalFun μ t := by
    have hineq := hazardRateLe_iff.mp hhr le_rfl ht0
    rwa [hSμ0, hSG0, mul_one, one_mul] at hineq
  have hodds_le := (survivalFun_le_iff_oddsFun_ge hGt hSt).mp hsurv_le
  rw [oddsFun_dOmoMeasure μ α β θ hα hβ hθ0 t, hOt] at hodds_le
  have hpow_lt : ((4 * β) ^ (1 / (1 - θ))) ^ (1 - θ) < M ^ (1 - θ) :=
    Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hM_rpow (sub_pos.mpr hθ1)
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (sub_pos.mpr hθ1).ne',
    Real.rpow_one] at hpow_lt
  have hM_eq : M ^ (1 - θ) * M ^ θ = M := by
    rw [← Real.rpow_add hM_pos, sub_add_cancel, Real.rpow_one]
  have h4β_lt : 4 * β * M ^ θ < M := by
    nlinarith [Real.rpow_pos_of_pos hM_pos θ]
  have hαM_le : (α + M) ^ θ ≤ (2 * M) ^ θ :=
    Real.rpow_le_rpow (add_nonneg hα hM_pos.le) (by linarith) hθ0.le
  have h2_le : (2 : ℝ) ^ θ ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hθ1.le
  have h2M_eq : (2 * M) ^ θ = (2 : ℝ) ^ θ * M ^ θ :=
    Real.mul_rpow zero_le_two hM_pos.le
  have hupper : β * ((α + M) ^ θ - α ^ θ) ≤ 2 * β * M ^ θ := by
    have h1 : (α + M) ^ θ - α ^ θ ≤ (α + M) ^ θ :=
      sub_le_self _ (Real.rpow_nonneg hα θ)
    have h2 : (α + M) ^ θ ≤ 2 * M ^ θ :=
      hαM_le.trans (h2M_eq ▸ mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hM_pos.le θ))
    nlinarith [h1.trans h2]
  linarith

private lemma exp_pdf_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal 1 x = Real.exp (-x) := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp [ite_eq_left hx]

/-- Even when the hazard-rate hypothesis in part 1 of the unnumbered likelihood-ratio theorem is
reversed to the satisfiable orientation `HazardRateLe G stdExpMeasure` (`1 < θ`), neither
likelihood-ratio ordering holds in general: for `(α, β, θ) = (2, 1/4, 2)` on `stdExpMeasure`,
`HazardRateLe G stdExpMeasure` holds while both `¬ IsLikelihoodRatioDominated f g` and
`¬ IsLikelihoodRatioDominated g f`. -/
theorem not_isLikelihoodRatioDominated_dOmoDensity_swapped_hr_of_one_lt :
    let G := dOmoMeasure stdExpMeasure 2 (1 / 4) 2 (by norm_num) (by norm_num) two_pos
    let f := exponentialPDFReal 1
    let g := dOmoDensity stdExpMeasure f 2 (1 / 4) 2
    HazardRateLe G stdExpMeasure ∧
      ¬ IsLikelihoodRatioDominated f g ∧
      ¬ IsLikelihoodRatioDominated g f := by
  dsimp only
  set G := dOmoMeasure stdExpMeasure 2 (1 / 4) 2 (by norm_num) (by norm_num) two_pos
  set f := exponentialPDFReal 1
  set g := dOmoDensity stdExpMeasure f 2 (1 / 4) 2
  have hT : MonotoneOn (dOmoT 2 (1 / 4) 2) (Set.Ici 0) := by
    refine dOmoT_monotoneOn_of_dOmoD_nonpos (by norm_num) (by norm_num) two_pos fun x hx ↦ ?_
    rw [dOmoD_apply]
    norm_num
    nlinarith
  have hhr : HazardRateLe G stdExpMeasure :=
    hazardRateLe_dOmoMeasure_self stdExpMeasure 2 (1 / 4) 2 (by norm_num) (by norm_num) two_pos hT
      (by norm_num)
  have hf0 : f 0 = 1 := by simp [f, exp_pdf_one_of_nonneg le_rfl]
  have hf2 : f (Real.log 2) = 1 / 2 := by
    rw [show f (Real.log 2) = Real.exp (-Real.log 2) from
      exp_pdf_one_of_nonneg (Real.log_nonneg one_le_two), Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have hf5 : f (Real.log 5) = 1 / 5 := by
    rw [show f (Real.log 5) = Real.exp (-Real.log 5) from
      exp_pdf_one_of_nonneg (Real.log_nonneg (by norm_num)), Real.exp_neg,
      Real.exp_log (by norm_num)]
    norm_num
  have hg_eval : ∀ {x : ℝ}, 0 ≤ x →
      g x = 8 * (Real.exp x) ^ 2 * Real.exp (-x) / (Real.exp x + 1) ^ 3 := by
    intro x hx
    rw [show g x = dOmoDensity stdExpMeasure f 2 (1 / 4) 2 x from rfl,
      dOmoDensity_apply, stdExpMeasure_def, oddsFun_expMeasure one_pos hx, one_mul,
      survivalFun_expMeasure_of_nonneg one_pos hx, neg_one_mul,
      (show f x = Real.exp (-x) from exp_pdf_one_of_nonneg hx)]
    have hexp_pos : 0 < Real.exp x := Real.exp_pos x
    have hmul_exp : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hS : (Real.exp (-x))⁻¹ = Real.exp x := by rw [← Real.exp_neg, neg_neg]
    have hrpow1 : (2 + (Real.exp x - 1)) ^ ((2 : ℝ) - 1) = Real.exp x + 1 := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; ring
    have hrpow2 : (2 + (Real.exp x - 1)) ^ (2 : ℝ) = (Real.exp x + 1) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hden_ne : Real.exp x + 1 ≠ 0 := by positivity
    have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have h2pow : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [hrpow1, hrpow2, h2pow,
      show 1 + 1 / 4 * ((Real.exp x + 1) ^ 2 - 4) = (Real.exp x + 1) ^ 2 / 4 by ring,
      Real.exp_neg]
    field_simp
    ring
  have hg0 : g 0 = 1 := by
    rw [hg_eval le_rfl, Real.exp_zero, neg_zero, Real.exp_zero]; norm_num
  have hg2 : g (Real.log 2) = 16 / 27 := by
    rw [hg_eval (Real.log_nonneg one_le_two), Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have hg5 : g (Real.log 5) = 5 / 27 := by
    rw [hg_eval (Real.log_nonneg (by norm_num)), Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨hhr, fun hfg ↦ ?_, fun hgf ↦ ?_⟩
  · have hle := hfg.mul_le_mul (Real.log_le_log two_pos (by norm_num : (2 : ℝ) ≤ 5))
    rw [hf2, hf5, hg2, hg5] at hle
    norm_num at hle
  · have hle := hgf.mul_le_mul (Real.log_nonneg one_le_two)
    rw [hf0, hf2, hg0, hg2] at hle
    norm_num at hle

/-- Even when the hazard-rate hypothesis in part 2 of the unnumbered likelihood-ratio theorem is
reversed to the satisfiable orientation `HazardRateLe stdExpMeasure G` (`0 < θ < 1`), neither
likelihood-ratio ordering holds in general: for `(α, β, θ) = (4, 4, 1/2)` on `stdExpMeasure`,
`HazardRateLe stdExpMeasure G` holds while both `¬ IsLikelihoodRatioDominated f g` and
`¬ IsLikelihoodRatioDominated g f`. -/
theorem not_isLikelihoodRatioDominated_dOmoDensity_swapped_hr_of_lt_one :
    let G := dOmoMeasure stdExpMeasure 4 4 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    let f := exponentialPDFReal 1
    let g := dOmoDensity stdExpMeasure f 4 4 (1 / 2)
    HazardRateLe stdExpMeasure G ∧
      ¬ IsLikelihoodRatioDominated f g ∧
      ¬ IsLikelihoodRatioDominated g f := by
  dsimp only
  set G := dOmoMeasure stdExpMeasure 4 4 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  set f := exponentialPDFReal 1
  set g := dOmoDensity stdExpMeasure f 4 4 (1 / 2)
  have hD0 : 0 < dOmoD 4 4 (1 / 2) 0 := by
    rw [dOmoD_zero]
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [h4]; norm_num
  obtain ⟨_, hD_pos⟩ :=
    dOmoD_pos_on_Ici (α := 4) (β := 4) (θ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hD0
      (by norm_num)
  have hT : AntitoneOn (dOmoT 4 4 (1 / 2)) (Set.Ici 0) :=
    dOmoT_antitoneOn_of_dOmoD_nonneg (by norm_num) (by norm_num) (by norm_num) hD_pos
  have h4_neg_half : (4 : ℝ) ^ ((1 / 2 : ℝ) - 1) = 1 / 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    norm_num
  have hhr : HazardRateLe stdExpMeasure G :=
    self_hazardRateLe_dOmoMeasure stdExpMeasure 4 4 (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) hT (by rw [h4_neg_half]; norm_num)
  have hf0 : f 0 = 1 := by simp [f, exp_pdf_one_of_nonneg le_rfl]
  have hf6 : f (Real.log 6) = 1 / 6 := by
    rw [show f (Real.log 6) = Real.exp (-Real.log 6) from
      exp_pdf_one_of_nonneg (Real.log_nonneg (by norm_num)), Real.exp_neg,
      Real.exp_log (by norm_num)]
    norm_num
  have hf22 : f (Real.log 22) = 1 / 22 := by
    rw [show f (Real.log 22) = Real.exp (-Real.log 22) from
      exp_pdf_one_of_nonneg (Real.log_nonneg (by norm_num)), Real.exp_neg,
      Real.exp_log (by norm_num)]
    norm_num
  have hg_eval : ∀ {x w : ℝ}, 0 ≤ x → 0 < w → w ^ 2 = Real.exp x + 3 →
      g x = 2 * w⁻¹ * (Real.exp x) ^ 2 * Real.exp (-x) / (4 * w - 7) ^ 2 := by
    intro x w hx hw hw2
    rw [show g x = dOmoDensity stdExpMeasure f 4 4 (1 / 2) x from rfl,
      dOmoDensity_apply, stdExpMeasure_def, oddsFun_expMeasure one_pos hx, one_mul,
      survivalFun_expMeasure_of_nonneg one_pos hx, neg_one_mul,
      (show f x = Real.exp (-x) from exp_pdf_one_of_nonneg hx)]
    have h4w : 4 + (Real.exp x - 1) = w ^ 2 := by linarith
    have hw_rpow : (w ^ 2) ^ (1 / 2 : ℝ) = w := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num
    have hw_neg_rpow : (w ^ 2) ^ ((1 / 2 : ℝ) - 1) = w⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le,
        show ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) - 1) = -1 by norm_num, Real.rpow_neg_one]
    have h4_rpow : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num
    have hden_ne : 4 * w - 7 ≠ 0 := by nlinarith [show 1 ≤ Real.exp x from Real.one_le_exp hx]
    have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    rw [h4w, hw_neg_rpow, hw_rpow, h4_rpow, show 1 + 4 * (w - 2) = 4 * w - 7 by ring, Real.exp_neg]
    field_simp
    ring
  have hg0 : g 0 = 1 := by
    rw [hg_eval le_rfl (w := 2) two_pos (by rw [Real.exp_zero]; norm_num),
      Real.exp_zero, neg_zero, Real.exp_zero]
    norm_num
  have hg6 : g (Real.log 6) = 4 / 25 := by
    rw [hg_eval (Real.log_nonneg (by norm_num)) (w := 3) (by norm_num)
      (by rw [Real.exp_log (by norm_num)]; norm_num),
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hg22 : g (Real.log 22) = 44 / 845 := by
    rw [hg_eval (Real.log_nonneg (by norm_num)) (w := 5) (by norm_num)
      (by rw [Real.exp_log (by norm_num)]; norm_num),
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨hhr, fun hfg ↦ ?_, fun hgf ↦ ?_⟩
  · have hle := hfg.mul_le_mul (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 6))
    rw [hf0, hf6, hg0, hg6] at hle
    norm_num at hle
  · have hle := hgf.mul_le_mul (Real.log_le_log (by norm_num) (by norm_num : (6 : ℝ) ≤ 22))
    rw [hf6, hf22, hg6, hg22] at hle
    norm_num at hle

end LikelihoodRatioOrderAndErratum

end Papers.arxiv_2411_03828
