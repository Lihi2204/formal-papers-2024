module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengchuan Chen, Yi Qu, Nikolaos Pappas,
   Chaowei Tang, Min Wang, Tony Q. S. Quek, "Analysis of Age of Information for A Discrete-Time
   hybrid Dual-Queue System", arXiv:2412.08277 (v1), https://arxiv.org/abs/2412.08277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2412_08277.ContinuousConnection
public import Papers.arxiv_2412_08277.SystemModel

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equal-Rate Reduction Ratios, Table I Boundary Limits, and the Deterministic `D-D` System

Formalizes Section III-E (`Discussions`), Section V Table I, and the
Section V deterministic `D-D` dual-queue baseline of Chen, Qu, Pappas, Tang, Wang, and Quek
(`arXiv:2412.08277v1`), under standard Lean axioms.

## Main declarations

* Equal-rate baselines (`zwGeoAvgAoIRateExpr`, `zwDAvgAoIRateExpr`, `zwSingleAvgPAoIRateExpr`),
  `geoDAoIRateExpr_equalRate`, AoI reduction ratios (`geoD_equalRate_aoiReduction_zwGeo`,
  `geoD_equalRate_aoiReduction_zwD`), and `μ → 0+` limits
  (`tendsto_geoD_equalRate_aoiReduction_zwGeo`, `tendsto_geoD_equalRate_aoiReduction_zwD`).
* Equal-rate PAoI reduction ratios (`geoDStatedPAoIRateExpr_equalRate_reduction`,
  `geoDExactPAoIRateExpr_equalRate_reduction`), their common `μ → 0+` limit
  (`tendsto_geoDStatedPAoI_equalRate_reduction`, `tendsto_geoDExactPAoI_equalRate_reduction`),
  and counterexamples refuting the misprinted intermediate expressions
  (`geoDStatedEqualRatePAoIBugExpr_ne_exact_and_stated`,
  `statedEqualRatePAoIReductionExpr_ne_exact_and_stated`,
  `statedEqualRatePAoIReduction_limit_neg_and_ne`).
* Table I boundary cases and limits for `geoDAoIRateExpr`, and Section III-E
  (`main.tex:751`) / Section II-B (`main.tex:254–257`) boundary cases and limits for
  `geoDExactPAoIRateExpr`.
* Offset-1 deterministic `D-D` dual-queue system (`zwDOffsetStep`, `zwDOffsetState`,
  `zwDOffsetAoI`, `ddAoI`) and exact period-averaged AoI (`ddAoI_period_avg`,
  `ddAoI_period_avg_rate`).

## Source correspondence

* Section III-E (`Discussions`, `\eqref{reductionGeo}`, `\eqref{reductionD}`, `\eqref{0Geo}`,
  `\eqref{0D}`, `main.tex` lines 751, 759–760, 792–793, 796) and Section II-B (`main.tex` lines
  254–257): equal-rate reduction ratios, low-rate limits, disproofs of misprinted equal-rate PAoI
  expressions, and boundary evaluations and asymptotic limits for `geoDExactPAoIRateExpr`.
* Section V (`Table I`, `main.tex` lines 1153–1171): boundary evaluations and
  asymptotic limits for `geoDAoIRateExpr`.
* Section V (`main.tex` line 1212): offset-1 deterministic `D-D` dual-queue AoI.

## Formalization Notes

* The displayed equal-rate PAoI formula and equal-rate PAoI reduction ratio in Section III-E
  contain algebraic/sign misprints, refuted here at `μ = 1/2` and as `μ → 0+`, while both the
  stated and exact repaired PAoI formulas still converge to `(3 e - 2) / (2 (e^2 + e + 1))`.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2412_08277

/-! ### 1. Equal-Rate Single-Queue Baselines and `Geo-D` AoI Reduction Ratios -/

/-- Rate-parametrized single-queue `ZW/Geo/1` average AoI `2 / μ`. -/
noncomputable def zwGeoAvgAoIRateExpr (μ : ℝ) : ℝ := 2 / μ

lemma zwGeoAvgAoIRateExpr_def (μ : ℝ) : zwGeoAvgAoIRateExpr μ = 2 / μ := (rfl)

/-- Rate-parametrized single-queue `ZW/D/1` average AoI `3 / (2 * μ) + 1 / 2`. -/
noncomputable def zwDAvgAoIRateExpr (μ : ℝ) : ℝ := 3 / (2 * μ) + 1 / 2

lemma zwDAvgAoIRateExpr_def (μ : ℝ) : zwDAvgAoIRateExpr μ = 3 / (2 * μ) + 1 / 2 := (rfl)

/-- Rate-parametrized single-queue `ZW/Geo/1` and `ZW/D/1` average PAoI `2 / μ`. -/
noncomputable def zwSingleAvgPAoIRateExpr (μ : ℝ) : ℝ := 2 / μ

lemma zwSingleAvgPAoIRateExpr_def (μ : ℝ) : zwSingleAvgPAoIRateExpr μ = 2 / μ := (rfl)

/-- At `μ = 1 / T`, `zwDAvgAoIRateExpr μ` matches the period-averaged `ZW/D/1` AoI. -/
theorem zwDAvgAoIRateExpr_inv {T : ℝ} (_hT : T ≠ 0) :
    zwDAvgAoIRateExpr (1 / T) = (3 * T + 1) / 2 := by
  rw [zwDAvgAoIRateExpr_def]; field_simp

/-- Equal-rate (`p = μ`, `T = 1 / μ`) closed form for `geoDAoIRateExpr μ (1 / μ)` (`0 < μ < 1`). -/
theorem geoDAoIRateExpr_equalRate {μ : ℝ} (hμ0 : 0 < μ) (_hμ1 : μ < 1) :
    geoDAoIRateExpr μ (1 / μ) =
      (1 / μ) *
        (2 + (5 - 2 * μ) * (1 - μ) ^ (2 / μ) + 2 * (1 - μ) ^ (1 / μ) * (μ - 2)) := by
  have hμ : μ ≠ 0 := hμ0.ne'
  rw [geoDAoIRateExpr_def, show 2 * (1 / μ) = 2 / μ by ring]
  field_simp; ring

/-- Equal-rate AoI reduction ratio of `Geo-D` relative to `ZW/Geo/1` for `0 < μ < 1`. -/
theorem geoD_equalRate_aoiReduction_zwGeo {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (zwGeoAvgAoIRateExpr μ - geoDAoIRateExpr μ (1 / μ)) / zwGeoAvgAoIRateExpr μ =
      (2 - μ) * (1 - μ) ^ (1 / μ) + (μ - 5 / 2) * (1 - μ) ^ (2 / μ) := by
  have hμ : μ ≠ 0 := hμ0.ne'
  rw [zwGeoAvgAoIRateExpr_def, geoDAoIRateExpr_equalRate hμ0 hμ1]
  field_simp; ring

/-- Equal-rate AoI reduction ratio of `Geo-D` relative to `ZW/D/1` for `0 < μ < 1`. -/
theorem geoD_equalRate_aoiReduction_zwD {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (zwDAvgAoIRateExpr μ - geoDAoIRateExpr μ (1 / μ)) / zwDAvgAoIRateExpr μ =
      (μ - 1 + 4 * (2 - μ) * (1 - μ) ^ (1 / μ) + 2 * (2 * μ - 5) * (1 - μ) ^ (2 / μ)) /
        (μ + 3) := by
  have hμ : μ ≠ 0 := hμ0.ne'
  have hμ3 : μ + 3 ≠ 0 := by linarith
  rw [zwDAvgAoIRateExpr_def, geoDAoIRateExpr_equalRate hμ0 hμ1]
  field_simp; ring

private lemma tendsto_one_sub_rpow_div_nhdsGT_zero (c b : ℝ) :
    Tendsto (fun μ : ℝ ↦ (1 - μ) ^ (c / μ + b))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-c))) := by
  have hlog : Tendsto (fun μ : ℝ ↦ μ⁻¹ * Real.log (1 + (-1 : ℝ) / μ⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) :=
    (Real.tendsto_mul_log_one_add_div_atTop (-1)).comp tendsto_inv_nhdsGT_zero
  have hlin : Tendsto (fun μ : ℝ ↦ c + b * μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
    have hid : Tendsto (fun μ : ℝ ↦ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := c)).add (hid.const_mul b)
  have hprod : Tendsto (fun μ : ℝ ↦ Real.log (1 - μ) * (c / μ + b))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-c)) := by
    have hm := hlin.mul hlog
    rw [mul_neg_one] at hm
    refine hm.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with μ hμ
    rw [show (1 : ℝ) + (-1 : ℝ) / μ⁻¹ = 1 - μ by rw [div_inv_eq_mul]; ring]
    field_simp [hμ.1.ne']
  refine (Real.continuous_exp.continuousAt.tendsto.comp hprod).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with μ hμ
  exact (Real.rpow_def_of_pos (sub_pos.mpr hμ.2) _).symm

private lemma tendsto_q1 :
    Tendsto (fun μ : ℝ ↦ (1 - μ) ^ (1 / μ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-1))) := by
  simpa only [add_zero] using tendsto_one_sub_rpow_div_nhdsGT_zero 1 0

private lemma tendsto_q2 :
    Tendsto (fun μ : ℝ ↦ (1 - μ) ^ (2 / μ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-2))) := by
  simpa only [add_zero] using tendsto_one_sub_rpow_div_nhdsGT_zero 2 0

private lemma tendsto_q1_sub :
    Tendsto (fun μ : ℝ ↦ (1 - μ) ^ (1 / μ - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-1))) := by
  simpa only [sub_eq_add_neg] using tendsto_one_sub_rpow_div_nhdsGT_zero 1 (-1)

private lemma tendsto_q2_sub :
    Tendsto (fun μ : ℝ ↦ (1 - μ) ^ (2 / μ - 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-2))) := by
  simpa only [sub_eq_add_neg] using tendsto_one_sub_rpow_div_nhdsGT_zero 2 (-1)

private lemma tendsto_q1_add :
    Tendsto (fun μ : ℝ ↦ (1 - μ) ^ (1 / μ + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-1))) :=
  tendsto_one_sub_rpow_div_nhdsGT_zero 1 1

/-- Low-rate (`μ → 0+`) limit of the `Geo-D` vs `ZW/Geo/1` AoI reduction ratio. -/
theorem tendsto_geoD_equalRate_aoiReduction_zwGeo :
    Tendsto (fun μ : ℝ ↦
        (zwGeoAvgAoIRateExpr μ - geoDAoIRateExpr μ (1 / μ)) / zwGeoAvgAoIRateExpr μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / Real.exp 1 - 5 / (2 * Real.exp 2))) := by
  have hid : Tendsto (fun μ : ℝ ↦ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun μ : ℝ ↦ (2 - μ) * (1 - μ) ^ (1 / μ) + (μ - 5 / 2) * (1 - μ) ^ (2 / μ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / Real.exp 1 - 5 / (2 * Real.exp 2))) := by
    convert (((tendsto_const_nhds (x := (2 : ℝ))).sub hid).mul tendsto_q1).add
      ((hid.sub (tendsto_const_nhds (x := (5 / 2 : ℝ)))).mul tendsto_q2) using 2
    rw [Real.exp_neg, Real.exp_neg]
    have he1 := (Real.exp_pos 1).ne'; have he2 := (Real.exp_pos 2).ne'; field_simp; ring
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with μ hμ
  exact (geoD_equalRate_aoiReduction_zwGeo hμ.1 hμ.2).symm

/-- Low-rate (`μ → 0+`) limit of the `Geo-D` vs `ZW/D/1` AoI reduction ratio. -/
theorem tendsto_geoD_equalRate_aoiReduction_zwD :
    Tendsto (fun μ : ℝ ↦
        (zwDAvgAoIRateExpr μ - geoDAoIRateExpr μ (1 / μ)) / zwDAvgAoIRateExpr μ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (8 / (3 * Real.exp 1) - 10 / (3 * Real.exp 2) - 1 / 3)) := by
  have hid : Tendsto (fun μ : ℝ ↦ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hnum : Tendsto (fun μ : ℝ ↦
      μ - 1 + 4 * (2 - μ) * (1 - μ) ^ (1 / μ) + 2 * (2 * μ - 5) * (1 - μ) ^ (2 / μ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 + 8 * Real.exp (-1) - 10 * Real.exp (-2))) := by
    have ha := hid.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hb := (((tendsto_const_nhds (x := (2 : ℝ))).sub hid).const_mul 4).mul tendsto_q1
    have hc := (((hid.const_mul 2).sub (tendsto_const_nhds (x := (5 : ℝ)))).const_mul 2).mul
      tendsto_q2
    convert (ha.add hb).add hc using 2; ring
  have hden : Tendsto (fun μ : ℝ ↦ μ + 3) (nhdsWithin 0 (Set.Ioi 0)) (nhds 3) := by
    simpa using hid.add (tendsto_const_nhds (x := (3 : ℝ)))
  have hlim : Tendsto (fun μ : ℝ ↦
      (μ - 1 + 4 * (2 - μ) * (1 - μ) ^ (1 / μ) + 2 * (2 * μ - 5) * (1 - μ) ^ (2 / μ)) / (μ + 3))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (8 / (3 * Real.exp 1) - 10 / (3 * Real.exp 2) - 1 / 3)) := by
    convert hnum.div hden (by norm_num : (3 : ℝ) ≠ 0) using 2
    rw [Real.exp_neg, Real.exp_neg]
    have he1 := (Real.exp_pos 1).ne'; have he2 := (Real.exp_pos 2).ne'; field_simp; ring
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with μ hμ
  exact (geoD_equalRate_aoiReduction_zwD hμ.1 hμ.2).symm

/-! ### 2. Equal-Rate PAoI Reduction Ratios and Errata Counterexamples -/

private lemma rpow_equalRate_powers {μ : ℝ} (hμ1 : μ < 1) :
    let a := (1 - μ) ^ (1 / μ - 1)
    (1 - μ) ^ (1 / μ) = a * (1 - μ) ∧
      (1 - μ) ^ (1 / μ + 1) = a * (1 - μ) ^ 2 ∧
      (1 - μ) ^ (2 / μ - 1) = a ^ 2 * (1 - μ) ∧
      (1 - μ) ^ (2 / μ) = a ^ 2 * (1 - μ) ^ 2 := by
  have hq : 0 < 1 - μ := sub_pos.mpr hμ1
  have h1 : (1 - μ) ^ (1 / μ) = (1 - μ) ^ (1 / μ - 1) * (1 - μ) := by
    rw [← Real.rpow_add_one hq.ne', sub_add_cancel]
  have h2 : (1 - μ) ^ (1 / μ + 1) = (1 - μ) ^ (1 / μ - 1) * (1 - μ) ^ 2 := by
    rw [Real.rpow_add_one hq.ne', h1]; ring
  have h3 : (1 - μ) ^ (2 / μ - 1) = ((1 - μ) ^ (1 / μ - 1)) ^ 2 * (1 - μ) := by
    rw [show 2 / μ - 1 = (1 / μ - 1) + 1 / μ by ring, Real.rpow_add hq, h1]; ring
  have h4 : (1 - μ) ^ (2 / μ) = ((1 - μ) ^ (1 / μ - 1)) ^ 2 * (1 - μ) ^ 2 := by
    rw [show 2 / μ = (2 / μ - 1) + 1 by ring, Real.rpow_add_one hq.ne', h3]; ring
  exact ⟨h1, h2, h3, h4⟩

/-- Exact closed form for the equal-rate PAoI reduction ratio using `geoDStatedPAoIRateExpr`. -/
theorem geoDStatedPAoIRateExpr_equalRate_reduction {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (zwSingleAvgPAoIRateExpr μ - geoDStatedPAoIRateExpr μ (1 / μ)) /
        zwSingleAvgPAoIRateExpr μ =
      ((6 - μ) * (1 - μ) ^ (1 / μ) - (4 - μ) * (1 - μ) ^ (2 / μ)) /
        (4 * ((1 - μ) ^ (2 / μ - 1) + (1 - μ) ^ (1 / μ) + 1)) := by
  have hμ : μ ≠ 0 := hμ0.ne'
  have hq : 0 < 1 - μ := sub_pos.mpr hμ1
  obtain ⟨h1, _, h3, h4⟩ := rpow_equalRate_powers hμ1
  rw [zwSingleAvgPAoIRateExpr_def, geoDStatedPAoIRateExpr_def,
    show 2 * (1 / μ) - 1 = 2 / μ - 1 by ring, h1, h3, h4]
  set a := (1 - μ) ^ (1 / μ - 1)
  have ha : 0 < a := Real.rpow_pos_of_pos hq _
  have hd : a ^ 2 * (1 - μ) + a * (1 - μ) + 1 ≠ 0 := by positivity
  have hden_eq : a ^ 2 * (1 - μ) + a * (1 / μ - 1) * μ + 1 / μ * μ =
      a ^ 2 * (1 - μ) + a * (1 - μ) + 1 := by
    field_simp [hμ]
  rw [hden_eq]
  field_simp [hμ, hd]; ring

/-- Exact closed form for the equal-rate PAoI reduction ratio using `geoDExactPAoIRateExpr`. -/
theorem geoDExactPAoIRateExpr_equalRate_reduction {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    (zwSingleAvgPAoIRateExpr μ - geoDExactPAoIRateExpr μ (1 / μ)) /
        zwSingleAvgPAoIRateExpr μ =
      ((3 - μ) * (1 - μ) ^ (1 / μ) - 2 * (1 - μ) ^ (2 / μ)) /
        (2 * ((1 - μ) ^ (2 / μ - 1) + (1 - μ) ^ (1 / μ + 1) + 1)) := by
  have hμ : μ ≠ 0 := hμ0.ne'
  have hq : 0 < 1 - μ := sub_pos.mpr hμ1
  obtain ⟨h1, h2, h3, h4⟩ := rpow_equalRate_powers hμ1
  rw [zwSingleAvgPAoIRateExpr_def, geoDExactPAoIRateExpr_def,
    show 2 * (1 / μ) - 1 = 2 / μ - 1 by ring, h1, h2, h3, h4]
  set a := (1 - μ) ^ (1 / μ - 1)
  have ha : 0 < a := Real.rpow_pos_of_pos hq _
  have hd : a ^ 2 * (1 - μ) + a * (1 - μ) ^ 2 + 1 ≠ 0 := by positivity
  have hden_eq : a ^ 2 * (1 - μ) + a * (1 / μ - 1) * μ + 1 / μ * μ - (1 / μ - 1) * μ ^ 2 * a =
      a ^ 2 * (1 - μ) + a * (1 - μ) ^ 2 + 1 := by
    field_simp [hμ]; ring
  rw [hden_eq]
  field_simp [hμ, hd]; ring

private lemma eq_exp_paoi_limit :
    (3 * Real.exp (-1) - 2 * Real.exp (-2)) / (2 * (Real.exp (-2) + Real.exp (-1) + 1)) =
      (3 * Real.exp 1 - 2) / (2 * (Real.exp 2 + Real.exp 1 + 1)) := by
  have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  have hd1 : Real.exp (-2) + Real.exp (-1) + 1 ≠ 0 := by positivity
  have hd2 : Real.exp 2 + Real.exp 1 + 1 ≠ 0 := by positivity
  rw [Real.exp_neg, Real.exp_neg, hsq]; field_simp [he1, hd1, hd2]; ring

/-- Low-rate (`μ → 0+`) limit of the equal-rate PAoI reduction ratio using
`geoDStatedPAoIRateExpr`. -/
theorem tendsto_geoDStatedPAoI_equalRate_reduction :
    Tendsto (fun μ : ℝ ↦
        (zwSingleAvgPAoIRateExpr μ - geoDStatedPAoIRateExpr μ (1 / μ)) /
          zwSingleAvgPAoIRateExpr μ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((3 * Real.exp 1 - 2) / (2 * (Real.exp 2 + Real.exp 1 + 1)))) := by
  have hid : Tendsto (fun μ : ℝ ↦ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hnum : Tendsto (fun μ : ℝ ↦ (6 - μ) * (1 - μ) ^ (1 / μ) - (4 - μ) * (1 - μ) ^ (2 / μ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (6 * Real.exp (-1) - 4 * Real.exp (-2))) := by
    convert (((tendsto_const_nhds (x := (6 : ℝ))).sub hid).mul tendsto_q1).sub
      (((tendsto_const_nhds (x := (4 : ℝ))).sub hid).mul tendsto_q2) using 2; ring
  have hden : Tendsto (fun μ : ℝ ↦ 4 * ((1 - μ) ^ (2 / μ - 1) + (1 - μ) ^ (1 / μ) + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * (Real.exp (-2) + Real.exp (-1) + 1))) :=
    ((tendsto_q2_sub.add tendsto_q1).add tendsto_const_nhds).const_mul 4
  have hlim : Tendsto (fun μ : ℝ ↦
      ((6 - μ) * (1 - μ) ^ (1 / μ) - (4 - μ) * (1 - μ) ^ (2 / μ)) /
        (4 * ((1 - μ) ^ (2 / μ - 1) + (1 - μ) ^ (1 / μ) + 1)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((3 * Real.exp 1 - 2) / (2 * (Real.exp 2 + Real.exp 1 + 1)))) := by
    rw [← eq_exp_paoi_limit]
    convert hnum.div hden (by positivity) using 2
    have hd : Real.exp (-2) + Real.exp (-1) + 1 ≠ 0 := by positivity
    field_simp [hd]; ring
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with μ hμ
  exact (geoDStatedPAoIRateExpr_equalRate_reduction hμ.1 hμ.2).symm

/-- Low-rate (`μ → 0+`) limit of the equal-rate PAoI reduction ratio using
`geoDExactPAoIRateExpr`. -/
theorem tendsto_geoDExactPAoI_equalRate_reduction :
    Tendsto (fun μ : ℝ ↦
        (zwSingleAvgPAoIRateExpr μ - geoDExactPAoIRateExpr μ (1 / μ)) /
          zwSingleAvgPAoIRateExpr μ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((3 * Real.exp 1 - 2) / (2 * (Real.exp 2 + Real.exp 1 + 1)))) := by
  have hid : Tendsto (fun μ : ℝ ↦ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hnum : Tendsto (fun μ : ℝ ↦ (3 - μ) * (1 - μ) ^ (1 / μ) - 2 * (1 - μ) ^ (2 / μ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 * Real.exp (-1) - 2 * Real.exp (-2))) := by
    convert (((tendsto_const_nhds (x := (3 : ℝ))).sub hid).mul tendsto_q1).sub
      (tendsto_q2.const_mul 2) using 2; ring
  have hden : Tendsto (fun μ : ℝ ↦ 2 * ((1 - μ) ^ (2 / μ - 1) + (1 - μ) ^ (1 / μ + 1) + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (Real.exp (-2) + Real.exp (-1) + 1))) :=
    ((tendsto_q2_sub.add tendsto_q1_add).add tendsto_const_nhds).const_mul 2
  have hlim : Tendsto (fun μ : ℝ ↦
      ((3 - μ) * (1 - μ) ^ (1 / μ) - 2 * (1 - μ) ^ (2 / μ)) /
        (2 * ((1 - μ) ^ (2 / μ - 1) + (1 - μ) ^ (1 / μ + 1) + 1)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((3 * Real.exp 1 - 2) / (2 * (Real.exp 2 + Real.exp 1 + 1)))) := by
    rw [← eq_exp_paoi_limit]; exact hnum.div hden (by positivity)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with μ hμ
  exact (geoDExactPAoIRateExpr_equalRate_reduction hμ.1 hμ.2).symm

/-- Candidate equal-rate PAoI algebraic expression with mismatched signs and powers. -/
noncomputable def geoDStatedEqualRatePAoIBugExpr (μ : ℝ) : ℝ :=
  (1 / μ) * (1 - μ) ^ (1 / μ - 1) *
    ((4 - μ) * (1 - μ) ^ (1 / μ + 1) -
      2 * (1 - μ) ^ (1 / μ) * (μ - 1) ^ (1 - 2 / μ) + 3 * μ - μ ^ 2 - 1)

lemma geoDStatedEqualRatePAoIBugExpr_def (μ : ℝ) :
    geoDStatedEqualRatePAoIBugExpr μ =
      (1 / μ) * (1 - μ) ^ (1 / μ - 1) *
        ((4 - μ) * (1 - μ) ^ (1 / μ + 1) -
          2 * (1 - μ) ^ (1 / μ) * (μ - 1) ^ (1 - 2 / μ) + 3 * μ - μ ^ 2 - 1) := (rfl)

/-- At `μ = 1 / 2`, `geoDStatedEqualRatePAoIBugExpr (1 / 2) = 75 / 16`. -/
theorem geoDStatedEqualRatePAoIBugExpr_at_half :
    geoDStatedEqualRatePAoIBugExpr (1 / 2) = 75 / 16 := by
  rw [geoDStatedEqualRatePAoIBugExpr_def,
    show (1 / (1 / 2 : ℝ) - 1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    show (1 / (1 / 2 : ℝ) + 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    show (1 / (1 / 2 : ℝ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    show (1 - 2 / (1 / 2 : ℝ) : ℝ) = ((-3 : ℤ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_intCast]
  norm_num

/-- At `(p, T) = (1 / 2, 2)`, `geoDExactPAoIRateExpr (1 / 2) 2 = 16 / 5`. -/
theorem geoDExactPAoIRateExpr_at_half_two : geoDExactPAoIRateExpr (1 / 2) 2 = 16 / 5 := by
  have h := geoDExactPAoIRateExpr_natCast (1 / 2 : ℝ) (T := 2) (by decide)
  norm_num at h; exact h

/-- At `(p, T) = (1 / 2, 2)`, `geoDStatedPAoIRateExpr (1 / 2) 2 = 139 / 44`. -/
theorem geoDStatedPAoIRateExpr_at_half_two : geoDStatedPAoIRateExpr (1 / 2) 2 = 139 / 44 := by
  have h := geoDStatedPAoIRateExpr_natCast (1 / 2 : ℝ) (T := 2) (by decide)
  norm_num at h; exact h

/-- Counterexample at `μ = 1 / 2`: `geoDStatedEqualRatePAoIBugExpr (1 / 2) = 75 / 16` disagrees
with `geoDExactPAoIRateExpr` (`16 / 5`) and `geoDStatedPAoIRateExpr` (`139 / 44`). -/
theorem geoDStatedEqualRatePAoIBugExpr_ne_exact_and_stated :
    geoDStatedEqualRatePAoIBugExpr (1 / 2) ≠ geoDExactPAoIRateExpr (1 / 2) (1 / (1 / 2)) ∧
      geoDStatedEqualRatePAoIBugExpr (1 / 2) ≠ geoDStatedPAoIRateExpr (1 / 2) (1 / (1 / 2)) := by
  rw [show (1 / (1 / 2 : ℝ) : ℝ) = 2 by norm_num, geoDStatedEqualRatePAoIBugExpr_at_half,
    geoDExactPAoIRateExpr_at_half_two, geoDStatedPAoIRateExpr_at_half_two]
  norm_num

/-- Candidate equal-rate PAoI reduction ratio algebraic expression. -/
noncomputable def statedEqualRatePAoIReductionExpr (μ : ℝ) : ℝ :=
  ((μ - 2) * (1 - μ) ^ (2 / μ) + (1 - μ) ^ (1 / μ - 1) * (3 * μ - 1 - μ ^ 2)) /
    (2 * (1 - μ) ^ (2 / μ) + (1 - μ) ^ (1 / μ - 1) + 1)

lemma statedEqualRatePAoIReductionExpr_def (μ : ℝ) :
    statedEqualRatePAoIReductionExpr μ =
      ((μ - 2) * (1 - μ) ^ (2 / μ) + (1 - μ) ^ (1 / μ - 1) * (3 * μ - 1 - μ ^ 2)) /
        (2 * (1 - μ) ^ (2 / μ) + (1 - μ) ^ (1 / μ - 1) + 1) := (rfl)

/-- At `μ = 1 / 2`, `statedEqualRatePAoIReductionExpr (1 / 2) = 1 / 52`. -/
theorem statedEqualRatePAoIReductionExpr_at_half :
    statedEqualRatePAoIReductionExpr (1 / 2) = 1 / 52 := by
  rw [statedEqualRatePAoIReductionExpr_def,
    show (2 / (1 / 2 : ℝ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    show (1 / (1 / 2 : ℝ) - 1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  norm_num

/-- Counterexample at `μ = 1 / 2`: `statedEqualRatePAoIReductionExpr (1 / 2) = 1 / 52` disagrees
with both the exact reduction (`1 / 5`) and the stated PAoI reduction (`37 / 176`). -/
theorem statedEqualRatePAoIReductionExpr_ne_exact_and_stated :
    statedEqualRatePAoIReductionExpr (1 / 2) ≠
        (zwSingleAvgPAoIRateExpr (1 / 2) - geoDExactPAoIRateExpr (1 / 2) (1 / (1 / 2))) /
          zwSingleAvgPAoIRateExpr (1 / 2) ∧
      statedEqualRatePAoIReductionExpr (1 / 2) ≠
        (zwSingleAvgPAoIRateExpr (1 / 2) - geoDStatedPAoIRateExpr (1 / 2) (1 / (1 / 2))) /
          zwSingleAvgPAoIRateExpr (1 / 2) ∧
      (zwSingleAvgPAoIRateExpr (1 / 2) - geoDExactPAoIRateExpr (1 / 2) (1 / (1 / 2))) /
          zwSingleAvgPAoIRateExpr (1 / 2) = 1 / 5 ∧
      (zwSingleAvgPAoIRateExpr (1 / 2) - geoDStatedPAoIRateExpr (1 / 2) (1 / (1 / 2))) /
          zwSingleAvgPAoIRateExpr (1 / 2) = 37 / 176 := by
  rw [show (1 / (1 / 2 : ℝ) : ℝ) = 2 by norm_num, zwSingleAvgPAoIRateExpr_def,
    statedEqualRatePAoIReductionExpr_at_half, geoDExactPAoIRateExpr_at_half_two,
    geoDStatedPAoIRateExpr_at_half_two]
  norm_num

/-- As `μ → 0+`, `statedEqualRatePAoIReductionExpr μ → -(e + 2) / (e ^ 2 + e + 2)`. -/
theorem tendsto_statedEqualRatePAoIReductionExpr :
    Tendsto statedEqualRatePAoIReductionExpr (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(Real.exp 1 + 2) / (Real.exp 2 + Real.exp 1 + 2))) := by
  have hid : Tendsto (fun μ : ℝ ↦ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hnum : Tendsto (fun μ : ℝ ↦
      (μ - 2) * (1 - μ) ^ (2 / μ) + (1 - μ) ^ (1 / μ - 1) * (3 * μ - 1 - μ ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-2 * Real.exp (-2) - Real.exp (-1))) := by
    convert ((hid.sub (tendsto_const_nhds (x := (2 : ℝ)))).mul tendsto_q2).add
      (tendsto_q1_sub.mul (((hid.const_mul 3).sub tendsto_const_nhds).sub (hid.pow 2))) using 2
    ring
  have hden : Tendsto (fun μ : ℝ ↦ 2 * (1 - μ) ^ (2 / μ) + (1 - μ) ^ (1 / μ - 1) + 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.exp (-2) + Real.exp (-1) + 1)) :=
    ((tendsto_q2.const_mul 2).add tendsto_q1_sub).add tendsto_const_nhds
  have hlim : Tendsto (fun μ : ℝ ↦
      ((μ - 2) * (1 - μ) ^ (2 / μ) + (1 - μ) ^ (1 / μ - 1) * (3 * μ - 1 - μ ^ 2)) /
        (2 * (1 - μ) ^ (2 / μ) + (1 - μ) ^ (1 / μ - 1) + 1))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(Real.exp 1 + 2) / (Real.exp 2 + Real.exp 1 + 2))) := by
    convert hnum.div hden (by positivity) using 2
    have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have hd1 : 2 * Real.exp (-2) + Real.exp (-1) + 1 ≠ 0 := by positivity
    have hd2 : Real.exp 2 + Real.exp 1 + 2 ≠ 0 := by positivity
    rw [Real.exp_neg, Real.exp_neg, hsq]; field_simp [he1, hd1, hd2]; ring
  exact hlim.congr fun μ ↦ (statedEqualRatePAoIReductionExpr_def μ).symm

/-- The `μ → 0+` limit of `statedEqualRatePAoIReductionExpr` is strictly negative and distinct
from `(3 * e - 2) / (2 * (e ^ 2 + e + 1))`. -/
theorem statedEqualRatePAoIReduction_limit_neg_and_ne :
    -(Real.exp 1 + 2) / (Real.exp 2 + Real.exp 1 + 2) < 0 ∧
      -(Real.exp 1 + 2) / (Real.exp 2 + Real.exp 1 + 2) ≠
        (3 * Real.exp 1 - 2) / (2 * (Real.exp 2 + Real.exp 1 + 1)) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hneg : -(Real.exp 1 + 2) / (Real.exp 2 + Real.exp 1 + 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hpos : 0 < (3 * Real.exp 1 - 2) / (2 * (Real.exp 2 + Real.exp 1 + 1)) :=
    div_pos (by linarith) (by positivity)
  exact ⟨hneg, ne_of_lt (lt_trans hneg hpos)⟩

/-! ### 3. Boundary Cases and Asymptotic Limits -/

/-- Boundary evaluation (`T = 1`): `geoDAoIRateExpr p 1 = 2` for `0 < p ≤ 1`. -/
theorem geoDAoIRateExpr_T_one {p : ℝ} (hp0 : 0 < p) (_hp1 : p ≤ 1) :
    geoDAoIRateExpr p 1 = 2 := by
  have hp : p ≠ 0 := hp0.ne'
  rw [geoDAoIRateExpr_def, Real.rpow_one,
    show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [hp]; ring

/-- Boundary evaluation (`p = 1`): `geoDAoIRateExpr 1 T = 2` for `T ≠ 0`. -/
theorem geoDAoIRateExpr_p_one {T : ℝ} (hT : T ≠ 0) : geoDAoIRateExpr 1 T = 2 := by
  rw [geoDAoIRateExpr_def, sub_self, Real.zero_rpow hT,
    Real.zero_rpow (mul_ne_zero two_ne_zero hT)]
  norm_num

private lemma tendsto_one_sub_rpow_nhdsLT_one {α : ℝ} (hα : 0 < α) :
    Tendsto (fun p : ℝ ↦ (1 - p) ^ α) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have h1p : Tendsto (fun p : ℝ ↦ 1 - p) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hid : Tendsto (fun p : ℝ ↦ p) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
  have hcomp := (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp h1p
  simpa only [Function.comp_def, Real.zero_rpow hα.ne'] using hcomp

/-- Boundary limit (`p → 1-`): `geoDAoIRateExpr p T → 2` for `0 < T`. -/
theorem tendsto_geoDAoIRateExpr_p_one {T : ℝ} (hT : 0 < T) :
    Tendsto (fun p : ℝ ↦ geoDAoIRateExpr p T) (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
  have hp : Tendsto (fun p : ℝ ↦ p) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hq1 := tendsto_one_sub_rpow_nhdsLT_one hT
  have hq2 := tendsto_one_sub_rpow_nhdsLT_one (by positivity : 0 < 2 * T)
  have hinvT : Tendsto (fun p : ℝ ↦ 3 / (p * T)) (nhdsWithin 1 (Set.Iio 1)) (nhds (3 / T)) := by
    have h := (tendsto_const_nhds (x := (3 : ℝ))).div (hp.mul_const T) (by simp [hT.ne'])
    simpa only [Pi.div_def, one_mul] using h
  have h2p : Tendsto (fun p : ℝ ↦ 2 / p) (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
    simpa only [Pi.div_def, div_one] using (tendsto_const_nhds (x := (2 : ℝ))).div hp one_ne_zero
  have ht1 : Tendsto (fun p : ℝ ↦ ((1 - p) ^ T / p) * (-1 + 2 / T - 3 / (p * T)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa only [Pi.div_def, div_one, zero_mul] using
      (hq1.div hp one_ne_zero).mul ((tendsto_const_nhds (x := -1 + 2 / T)).sub hinvT)
  have ht2 : Tendsto (fun p : ℝ ↦ ((1 - p) ^ (2 * T) / p) * (2 - 2 / T + 3 / (p * T)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    simpa only [Pi.div_def, div_one, zero_mul] using
      (hq2.div hp one_ne_zero).mul ((tendsto_const_nhds (x := 2 - 2 / T)).add hinvT)
  have hsum : Tendsto (fun p : ℝ ↦
      2 / p + ((1 - p) ^ T / p) * (-1 + 2 / T - 3 / (p * T)) +
        ((1 - p) ^ (2 * T) / p) * (2 - 2 / T + 3 / (p * T)))
      (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
    simpa only [add_zero] using (h2p.add ht1).add ht2
  exact hsum.congr fun p ↦ (geoDAoIRateExpr_def p T).symm

private lemma tendsto_pow_mul_rpow_atTop {p c b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hc : 0 < c) (k : ℕ) :
    Tendsto (fun T : ℝ ↦ T ^ k * (1 - p) ^ (c * T + b)) atTop (nhds 0) := by
  have hq0 : 0 < 1 - p := sub_pos.mpr hp1
  have hlam : 0 < -(c * Real.log (1 - p)) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg hc (Real.log_neg hq0 (sub_lt_self 1 hp0)))
  let r : ℝ := -(c * Real.log (1 - p))
  have hbase : Tendsto (fun T : ℝ ↦ (r * T) ^ k * Real.exp (-(r * T))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (Filter.Tendsto.const_mul_atTop hlam tendsto_id)
  have hscaled := hbase.const_mul (Real.exp (b * Real.log (1 - p)) / r ^ k)
  rw [mul_zero] at hscaled
  refine hscaled.congr fun T ↦ ?_
  rw [Real.rpow_def_of_pos hq0, mul_add, Real.exp_add, mul_pow,
    show Real.log (1 - p) * (c * T) = -(r * T) by dsimp only [r]; ring,
    mul_comm (Real.log (1 - p)) b]
  have hrk : r ^ k ≠ 0 := pow_ne_zero k hlam.ne'
  field_simp [hrk]

/-- Asymptotic limit (`T → ∞`, `0 < p < 1`): `geoDAoIRateExpr p T → 2 / p`. -/
theorem tendsto_geoDAoIRateExpr_T_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun T : ℝ ↦ geoDAoIRateExpr p T) atTop (nhds (2 / p)) := by
  have hq1 : Tendsto (fun T : ℝ ↦ (1 - p) ^ T) atTop (nhds 0) := by
    simpa using tendsto_pow_mul_rpow_atTop hp0 hp1 one_pos 0 (b := 0)
  have hq2 : Tendsto (fun T : ℝ ↦ (1 - p) ^ (2 * T)) atTop (nhds 0) := by
    simpa using tendsto_pow_mul_rpow_atTop hp0 hp1 two_pos 0 (b := 0)
  have h2T : Tendsto (fun T : ℝ ↦ 2 / T) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  have h3pT : Tendsto (fun T : ℝ ↦ 3 / (p * T)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      tendsto_inv_atTop_zero.const_mul (3 / p)
  have ht1 : Tendsto (fun T : ℝ ↦ ((1 - p) ^ T / p) * (-1 + 2 / T - 3 / (p * T)))
      atTop (nhds 0) := by
    simpa using (hq1.div_const p).mul (((tendsto_const_nhds (x := (-1 : ℝ))).add h2T).sub h3pT)
  have ht2 : Tendsto (fun T : ℝ ↦ ((1 - p) ^ (2 * T) / p) * (2 - 2 / T + 3 / (p * T)))
      atTop (nhds 0) := by
    simpa using (hq2.div_const p).mul (((tendsto_const_nhds (x := (2 : ℝ))).sub h2T).add h3pT)
  have hsum : Tendsto (fun T : ℝ ↦
      2 / p + ((1 - p) ^ T / p) * (-1 + 2 / T - 3 / (p * T)) +
        ((1 - p) ^ (2 * T) / p) * (2 - 2 / T + 3 / (p * T)))
      atTop (nhds (2 / p)) := by
    simpa using ((tendsto_const_nhds (x := 2 / p)).add ht1).add ht2
  exact hsum.congr fun T ↦ (geoDAoIRateExpr_def p T).symm

/-- Asymptotic boundary limit (`p = 1`, `T → ∞`): `geoDAoIRateExpr 1 T → 2`. -/
theorem tendsto_geoDAoIRateExpr_p_one_T_atTop :
    Tendsto (fun T : ℝ ↦ geoDAoIRateExpr 1 T) atTop (nhds 2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (geoDAoIRateExpr_p_one hT.ne').symm

private lemma one_sub_pow_taylor2 (n : ℕ) :
    ∃ Q : ℝ → ℝ, Continuous Q ∧
      ∀ p : ℝ, (1 - p) ^ n =
        1 - (n : ℝ) * p + ((n : ℝ) * ((n : ℝ) - 1) / 2) * p ^ 2 + p ^ 3 * Q p := by
  induction n with
  | zero => exact ⟨fun _ ↦ 0, continuous_const, fun p ↦ by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ, hEq⟩ := ih
    refine ⟨fun p ↦ -((n : ℝ) * ((n : ℝ) - 1) / 2) + (1 - p) * Q p,
      continuous_const.add ((continuous_const.sub continuous_id).mul hQ), fun p ↦ ?_⟩
    rw [pow_succ', hEq p]; push_cast; ring

/-- Low-rate limit (`p → 0+`, integer `T ≥ 1`): `geoDAoIRateExpr p T → (3 * T + 1) / 2`. -/
theorem tendsto_geoDAoIRateExpr_p_zero {T : ℕ} (hT : 1 ≤ T) :
    Tendsto (fun p : ℝ ↦ geoDAoIRateExpr p (T : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((3 * (T : ℝ) + 1) / 2)) := by
  obtain ⟨Q₁, hQ₁, hE₁⟩ := one_sub_pow_taylor2 T
  obtain ⟨Q₂, hQ₂, hE₂⟩ := one_sub_pow_taylor2 (2 * T)
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let R : ℝ → ℝ := fun p ↦
    (3 * (T : ℝ) + 1) / 2 +
      p * ((((T : ℝ) * ((T : ℝ) - 1) / 2) * (-(T : ℝ) + 2) +
            ((2 * (T : ℝ)) * (2 * (T : ℝ) - 1) / 2) * (2 * (T : ℝ) - 2) +
            Q₁ p * (-(T : ℝ) * p + 2 * p - 3) +
            Q₂ p * (2 * (T : ℝ) * p - 2 * p + 3)) / (T : ℝ))
  have hcont : Continuous R := by dsimp only [R]; fun_prop
  have hlim : Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds ((3 * (T : ℝ) + 1) / 2)) := by
    simpa [R] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hpne : p ≠ 0 := (Set.mem_Ioi.mp hp).ne'
  rw [geoDAoIRateExpr_natCast, hE₁ p, hE₂ p]
  dsimp only [R]; push_cast; field_simp [hpne, hTne]; ring

/-- Asymptotic limit (`T → ∞`): `(3 * T + 1) / 2 → ∞`. -/
theorem tendsto_zwDAvgAoI_atTop :
    Tendsto (fun T : ℕ ↦ (3 * (T : ℝ) + 1) / 2) atTop atTop :=
  ((Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 2)
      tendsto_natCast_atTop_atTop).atTop_add (tendsto_const_nhds (x := (1 / 2 : ℝ)))).congr
    fun _ ↦ by ring

/-- Boundary evaluation (`T = 1`) for exact `Geo-D` PAoI: `geoDExactPAoIRateExpr p 1 = 2`. -/
theorem geoDExactPAoIRateExpr_T_one {p : ℝ} (hp0 : 0 < p) (_hp1 : p ≤ 1) :
    geoDExactPAoIRateExpr p 1 = 2 := by
  have hp : p ≠ 0 := hp0.ne'
  rw [geoDExactPAoIRateExpr_def, sub_self, Real.rpow_zero,
    show 2 * (1 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  field_simp [hp]; ring

/-- Boundary evaluation (`p = 1`) for exact `Geo-D` PAoI:
`geoDExactPAoIRateExpr 1 T = 2` (`1 ≤ T`). -/
theorem geoDExactPAoIRateExpr_p_one {T : ℝ} (hT : 1 ≤ T) : geoDExactPAoIRateExpr 1 T = 2 := by
  rcases eq_or_lt_of_le hT with rfl | hT1
  · exact geoDExactPAoIRateExpr_T_one one_pos le_rfl
  · have hTne : T ≠ 0 := (lt_trans zero_lt_one hT1).ne'
    rw [geoDExactPAoIRateExpr_def, sub_self,
      Real.zero_rpow (by linarith : 2 * T - 1 ≠ 0),
      Real.zero_rpow (sub_pos.mpr hT1).ne', Real.zero_rpow hTne]
    field_simp [hTne]; ring

/-- Boundary limit (`p → 1-`) for exact `Geo-D` PAoI: `geoDExactPAoIRateExpr p T → 2` (`1 ≤ T`). -/
theorem tendsto_geoDExactPAoIRateExpr_p_one {T : ℝ} (hT : 1 ≤ T) :
    Tendsto (fun p : ℝ ↦ geoDExactPAoIRateExpr p T) (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
  rcases eq_or_lt_of_le hT with rfl | hT1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with p hp
    exact (geoDExactPAoIRateExpr_T_one hp.1 hp.2.le).symm
  · have hTpos : 0 < T := lt_trans zero_lt_one hT1
    have hp : Tendsto (fun p : ℝ ↦ p) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hq0 := tendsto_one_sub_rpow_nhdsLT_one hTpos
    have hq1 := tendsto_one_sub_rpow_nhdsLT_one (sub_pos.mpr hT1)
    have hq2 := tendsto_one_sub_rpow_nhdsLT_one (by linarith : 0 < 2 * T - 1)
    have h2div : Tendsto (fun p : ℝ ↦ 2 / p) (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
      simpa only [Pi.div_def, div_one] using (tendsto_const_nhds (x := (2 : ℝ))).div hp one_ne_zero
    have hnum : Tendsto (fun p : ℝ ↦
        2 * T + (1 - p) ^ (2 * T - 1) * (2 / p - (p / 2 - 2) * (T - 1)) +
          (1 - p) ^ (T - 1) * (2 - 2 / p - p / 2 - T * p / 2 + T ^ 2 * p) -
          (T - 1) * p * (1 - p) ^ (T - 1) * ((1 - (1 - p) ^ T) / 2 + T * p))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (2 * T)) := by
      have ha := hq2.mul
        (h2div.sub
          (((hp.div_const 2).sub (tendsto_const_nhds (x := (2 : ℝ)))).mul_const (T - 1)))
      have hb := hq1.mul (((((tendsto_const_nhds (x := (2 : ℝ))).sub h2div).sub
        (hp.div_const 2)).sub ((hp.const_mul T).div_const 2)).add (hp.const_mul (T ^ 2)))
      have hc := ((hp.const_mul (T - 1)).mul hq1).mul
        ((((tendsto_const_nhds (x := (1 : ℝ))).sub hq0).div_const 2).add (hp.const_mul T))
      simpa using (((tendsto_const_nhds (x := 2 * T)).add ha).add hb).sub hc
    have hden : Tendsto (fun p : ℝ ↦
        (1 - p) ^ (2 * T - 1) + (1 - p) ^ (T - 1) * (T - 1) * p + T * p -
          (T - 1) * p ^ 2 * (1 - p) ^ (T - 1))
        (nhdsWithin 1 (Set.Iio 1)) (nhds T) := by
      simpa using ((hq2.add ((hq1.mul_const (T - 1)).mul hp)).add (hp.const_mul T)).sub
        (((hp.pow 2).const_mul (T - 1)).mul hq1)
    have hdiv := (hnum.div hden hTpos.ne').congr fun p ↦ (geoDExactPAoIRateExpr_def p T).symm
    simpa [mul_div_cancel_right₀ _ hTpos.ne'] using hdiv

/-- Asymptotic limit (`T → ∞`, `0 < p < 1`) for exact `Geo-D` PAoI:
`geoDExactPAoIRateExpr p T → 2 / p`. -/
theorem tendsto_geoDExactPAoIRateExpr_T_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun T : ℝ ↦ geoDExactPAoIRateExpr p T) atTop (nhds (2 / p)) := by
  have ht10 : Tendsto (fun T : ℝ ↦ (1 - p) ^ (T - 1)) atTop (nhds 0) := by
    simpa [sub_eq_add_neg] using tendsto_pow_mul_rpow_atTop hp0 hp1 one_pos 0 (b := -1)
  have ht11 : Tendsto (fun T : ℝ ↦ T * (1 - p) ^ (T - 1)) atTop (nhds 0) := by
    simpa [sub_eq_add_neg] using tendsto_pow_mul_rpow_atTop hp0 hp1 one_pos 1 (b := -1)
  have ht20 : Tendsto (fun T : ℝ ↦ (1 - p) ^ (2 * T - 1)) atTop (nhds 0) := by
    simpa [sub_eq_add_neg] using tendsto_pow_mul_rpow_atTop hp0 hp1 two_pos 0 (b := -1)
  have ht0 : Tendsto (fun T : ℝ ↦ (1 - p) ^ T) atTop (nhds 0) := by
    simpa using tendsto_pow_mul_rpow_atTop hp0 hp1 one_pos 0 (b := 0)
  have hinv : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun T : ℝ ↦
      2 + (1 - p) ^ (2 * T - 1) * ((2 / p + p / 2 - 2) * T⁻¹ - (p / 2 - 2)) +
        (1 - p) ^ (T - 1) * ((2 - 2 / p - p / 2) * T⁻¹ - p / 2) +
        T * (1 - p) ^ (T - 1) * p -
        (T * (1 - p) ^ (T - 1) - (1 - p) ^ (T - 1)) * p *
          ((1 - (1 - p) ^ T) / 2 * T⁻¹ + p))
      atTop (nhds 2) := by
    have ha := ht20.mul
      ((hinv.const_mul (2 / p + p / 2 - 2)).sub (tendsto_const_nhds (x := p / 2 - 2)))
    have hb := ht10.mul
      ((hinv.const_mul (2 - 2 / p - p / 2)).sub (tendsto_const_nhds (x := p / 2)))
    have hc := ht11.mul_const p
    have hd := ((ht11.sub ht10).mul_const p).mul
      (((((tendsto_const_nhds (x := (1 : ℝ))).sub ht0).div_const 2).mul hinv).add
        (tendsto_const_nhds (x := p)))
    simpa using ((((tendsto_const_nhds (x := (2 : ℝ))).add ha).add hb).add hc).sub hd
  have hden : Tendsto (fun T : ℝ ↦
      (1 - p) ^ (2 * T - 1) * T⁻¹ + (1 - p) ^ (T - 1) * (1 - T⁻¹) * p + p -
        (1 - T⁻¹) * p ^ 2 * (1 - p) ^ (T - 1))
      atTop (nhds p) := by
    have ha := ht20.mul hinv
    have hb := (ht10.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)).mul_const p
    have hc := (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const (p ^ 2)).mul ht10
    simpa using ((ha.add hb).add (tendsto_const_nhds (x := p))).sub hc
  refine (hnum.div hden hp0.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hTne : T ≠ 0 := hT.ne'
  dsimp only [Pi.div_apply]
  rw [geoDExactPAoIRateExpr_def]
  symm
  rw [← div_div_div_cancel_right₀ hTne]
  congr 1
  · field_simp [hTne, hp0.ne']; ring
  · field_simp [hTne]

/-- Asymptotic boundary limit (`p = 1`, `T → ∞`) for exact `Geo-D` PAoI:
`geoDExactPAoIRateExpr 1 T → 2`. -/
theorem tendsto_geoDExactPAoIRateExpr_p_one_T_atTop :
    Tendsto (fun T : ℝ ↦ geoDExactPAoIRateExpr 1 T) atTop (nhds 2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact (geoDExactPAoIRateExpr_p_one hT).symm

/-- Low-rate boundary limit (`p → 0+`, integer `T ≥ 1`) for exact `Geo-D` PAoI:
`geoDExactPAoIRateExpr p T → 2 * T` (Section III-E, `main.tex:751`). -/
theorem tendsto_geoDExactPAoIRateExpr_p_zero {T : ℕ} (hT : 1 ≤ T) :
    Tendsto (fun p : ℝ ↦ geoDExactPAoIRateExpr p (T : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (T : ℝ))) := by
  obtain ⟨Q₁, hQ₁, hE₁⟩ := one_sub_pow_taylor2 (T - 1)
  obtain ⟨Q₂, hQ₂, hE₂⟩ := one_sub_pow_taylor2 (2 * T - 1)
  have hT1 : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by
    rw [Nat.cast_sub hT, Nat.cast_one]
  have h2T1 : ((2 * T - 1 : ℕ) : ℝ) = 2 * (T : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  let N : ℝ → ℝ := fun p ↦
    2 * (T : ℝ) +
      2 * (-(T : ℝ) +
        (((2 * (T : ℝ) - 1) * (2 * (T : ℝ) - 2) - ((T : ℝ) - 1) * ((T : ℝ) - 2)) / 2) * p +
        p ^ 2 * (Q₂ p - Q₁ p)) -
      (1 - p) ^ (2 * T - 1) * ((p / 2 - 2) * ((T : ℝ) - 1)) +
      (1 - p) ^ (T - 1) * (2 - p / 2 - (T : ℝ) * p / 2 + (T : ℝ) ^ 2 * p) -
      ((T : ℝ) - 1) * p * (1 - p) ^ (T - 1) * ((1 - (1 - p) ^ T) / 2 + (T : ℝ) * p)
  let D : ℝ → ℝ := fun p ↦
    (1 - p) ^ (2 * T - 1) + (1 - p) ^ (T - 1) * ((T : ℝ) - 1) * p + (T : ℝ) * p -
      ((T : ℝ) - 1) * p ^ 2 * (1 - p) ^ (T - 1)
  have hNcont : Continuous N := by dsimp only [N]; fun_prop
  have hDcont : Continuous D := by dsimp only [D]; fun_prop
  have hN0 : N 0 = 2 * (T : ℝ) := by dsimp only [N]; ring
  have hD0 : D 0 = 1 := by dsimp only [D]; ring
  have hlim : Tendsto (fun p ↦ N p / D p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (T : ℝ))) := by
    have hdiv := (hNcont.tendsto 0).div (hDcont.tendsto 0) (by rw [hD0]; exact one_ne_zero)
    simpa only [Pi.div_def, hN0, hD0, div_one] using tendsto_nhdsWithin_of_tendsto_nhds hdiv
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hpne : p ≠ 0 := (Set.mem_Ioi.mp hp).ne'
  rw [geoDExactPAoIRateExpr_def, ← h2T1, ← hT1,
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, hT1]
  have hdiff : ((1 - p) ^ (2 * T - 1) - (1 - p) ^ (T - 1)) * (2 / p) =
      2 * (-(T : ℝ) +
        (((2 * (T : ℝ) - 1) * (2 * (T : ℝ) - 2) - ((T : ℝ) - 1) * ((T : ℝ) - 2)) / 2) * p +
        p ^ 2 * (Q₂ p - Q₁ p)) := by
    rw [hE₂ p, hE₁ p, h2T1, hT1]
    field_simp [hpne]; ring
  dsimp only [N, D]
  congr 1
  rw [← hdiff]
  ring

/-! ### 4. Deterministic `D-D` Dual-Queue System -/

/-- One-slot timestamp transition for an offset-1 `ZW/D/1` queue resetting when `t % T = 0`. -/
def zwDOffsetStep (T : ℕ) (t : ℕ) (u : ℤ) : ℤ :=
  if t % T = 0 then max u ((t + 1 : ℤ) - T) else u

lemma zwDOffsetStep_def (T : ℕ) (t : ℕ) (u : ℤ) :
    zwDOffsetStep T t u = if t % T = 0 then max u ((t + 1 : ℤ) - T) else u := (rfl)

lemma zwDOffsetStep_of_mod_eq_zero {T t : ℕ} (h : t % T = 0) (u : ℤ) :
    zwDOffsetStep T t u = max u ((t + 1 : ℤ) - T) := by
  rw [zwDOffsetStep_def, ite_eq_left_iff.mpr fun h' ↦ absurd h h']

lemma zwDOffsetStep_of_mod_ne_zero {T t : ℕ} (h : t % T ≠ 0) (u : ℤ) :
    zwDOffsetStep T t u = u := by
  rw [zwDOffsetStep_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- Timestamp trajectory `u(n)` of an offset-1 `ZW/D/1` queue with period `T`. -/
def zwDOffsetState (T : ℕ) (u₀ : ℤ) : ℕ → ℤ
  | 0 => u₀
  | n + 1 => zwDOffsetStep T n (zwDOffsetState T u₀ n)

@[simp] lemma zwDOffsetState_zero (T : ℕ) (u₀ : ℤ) : zwDOffsetState T u₀ 0 = u₀ := (rfl)

@[simp] lemma zwDOffsetState_succ (T : ℕ) (u₀ : ℤ) (n : ℕ) :
    zwDOffsetState T u₀ (n + 1) = zwDOffsetStep T n (zwDOffsetState T u₀ n) := (rfl)

/-- Instantaneous AoI at slot `n` of the offset-1 `ZW/D/1` queue with period `T`. -/
def zwDOffsetAoI (T : ℕ) (u₀ : ℤ) (n : ℕ) : ℤ :=
  (n + 1 : ℤ) - zwDOffsetState T u₀ n

lemma zwDOffsetAoI_def (T : ℕ) (u₀ : ℤ) (n : ℕ) :
    zwDOffsetAoI T u₀ n = (n + 1 : ℤ) - zwDOffsetState T u₀ n := (rfl)

/-- Instantaneous AoI at slot `n` of the deterministic `D-D` dual-queue system with one-slot
service offset between the two `ZW/D/1` queues. -/
def ddAoI (T : ℕ) (u₁ u₂ : ℤ) (n : ℕ) : ℤ :=
  min (zwDAoI T u₁ n) (zwDOffsetAoI T u₂ n)

lemma ddAoI_def (T : ℕ) (u₁ u₂ : ℤ) (n : ℕ) :
    ddAoI T u₁ u₂ n = min (zwDAoI T u₁ n) (zwDOffsetAoI T u₂ n) := (rfl)

/-- Shift identity linking `zwDOffsetState` at `k + 1` to `zwDState` at `k`. -/
theorem zwDOffsetState_succ_eq (T : ℕ) (u₀ : ℤ) (k : ℕ) :
    zwDOffsetState T u₀ (k + 1) = zwDState T (max u₀ (1 - (T : ℤ)) - 1) k + 1 := by
  induction k with
  | zero =>
    rw [zwDOffsetState_succ, zwDOffsetState_zero, zwDOffsetStep_of_mod_eq_zero (Nat.zero_mod T),
      zwDState_zero]
    push_cast; ring
  | succ k ih =>
    rw [zwDOffsetState_succ, ih, zwDState_succ, zwDOffsetStep_def, zwDStep_def]
    by_cases hmod : (k + 1) % T = 0
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hmod h',
        ite_eq_left_iff.mpr fun h' ↦ absurd hmod h']
      push_cast; omega
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hmod,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' hmod]

/-- Shift identity linking `zwDOffsetAoI` at `k + 1` to `zwDAoI` at `k`. -/
theorem zwDOffsetAoI_succ_eq (T : ℕ) (u₀ : ℤ) (k : ℕ) :
    zwDOffsetAoI T u₀ (k + 1) = zwDAoI T (max u₀ (1 - (T : ℤ)) - 1) k := by
  rw [zwDOffsetAoI_def, zwDAoI_def, zwDOffsetState_succ_eq]; push_cast; ring

private lemma zwDState_lt_T_eq {T : ℕ} (u₀ : ℤ) {k : ℕ} (hk : k < T) :
    zwDState T u₀ k = u₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmod : (k + 1) % T ≠ 0 := by rw [Nat.mod_eq_of_lt hk]; omega
    rw [zwDState_succ, zwDStep_of_mod_ne_zero hmod, ih (by omega)]

/-- Exact slot-by-slot AoI of the offset-1 `D-D` system in every period `m ≥ 1`:
`T + 1` at `s = 0` and `T + s` for `1 ≤ s < T`. -/
theorem ddAoI_period_eq {T : ℕ} (hT : 1 ≤ T) {u₁ u₂ : ℤ} (hu₁ : u₁ ≤ 0) (hu₂ : u₂ ≤ 0)
    {m : ℕ} (hm : 1 ≤ m) (s : Fin T) :
    ddAoI T u₁ u₂ (m * T + s.1) = if s.1 = 0 then (T : ℤ) + 1 else (T : ℤ) + s.1 := by
  have hTpos : 0 < T := by omega
  have hv₀ : max u₂ (1 - (T : ℤ)) - 1 ≤ 0 := by omega
  rw [ddAoI_def, zwDAoI_period_eq hTpos hu₁ hm s]
  rcases eq_or_ne s.1 0 with hs0 | hsne
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hs0 h', hs0, add_zero]
    have hmT : 1 ≤ m * T := by nlinarith
    rw [show m * T = (m * T - 1) + 1 from (Nat.sub_add_cancel hmT).symm, zwDOffsetAoI_succ_eq]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · rw [zwDAoI_def, zwDState_lt_T_eq _ (by omega : 1 * T - 1 < T)]
      have hsub : ((1 * T - 1 : ℕ) : ℤ) + 1 = (T : ℤ) := by omega
      rw [hsub]; omega
    · let s' : Fin T := ⟨T - 1, Nat.sub_lt hTpos one_pos⟩
      have hidx : m * T - 1 = (m - 1) * T + s'.1 := by
        dsimp only [s']; zify [hmT, show 1 ≤ m by omega, hT]; ring
      rw [hidx, zwDAoI_period_eq hTpos hv₀ (by omega : 1 ≤ m - 1) s']
      dsimp only [s']; have hsub : ((T - 1 : ℕ) : ℤ) = (T : ℤ) - 1 := by omega
      rw [hsub]; omega
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hsne]
    let s' : Fin T := ⟨s.1 - 1, by omega⟩
    rw [show m * T + s.1 = (m * T + s'.1) + 1 by dsimp only [s']; omega,
      zwDOffsetAoI_succ_eq, zwDAoI_period_eq hTpos hv₀ hm s']
    dsimp only [s']; have hsub : ((s.1 - 1 : ℕ) : ℤ) = (s.1 : ℤ) - 1 := by omega
    rw [hsub]; omega

/-- Period-averaged AoI of the offset-1 deterministic `D-D` system (`T ≥ 1`, `m ≥ 1`). -/
theorem ddAoI_period_avg {T : ℕ} (hT : 1 ≤ T) {m : ℕ} (hm : 1 ≤ m) :
    (∑ s : Fin T, (ddAoI T 0 0 (m * T + s.1) : ℝ)) / T =
      (3 * (T : ℝ) ^ 2 - (T : ℝ) + 2) / (2 * (T : ℝ)) := by
  have hTpos : 0 < T := by omega
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTpos.ne'
  let z0 : Fin T := ⟨0, hTpos⟩
  have hsum : ∑ s : Fin T, (ddAoI T 0 0 (m * T + s.1) : ℝ) =
      (∑ s ∈ Finset.range T, ((T : ℝ) + (s : ℝ))) + 1 := by
    have hpt : ∑ s : Fin T, (ddAoI T 0 0 (m * T + s.1) : ℝ) =
        (∑ s : Fin T, ((T : ℝ) + (s.1 : ℝ))) +
          ∑ s : Fin T, if s = z0 then (1 : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ddAoI_period_eq hT le_rfl le_rfl hm s]
      by_cases hs : s.1 = 0
      · have hseq : s = z0 := Fin.ext hs
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd hs h',
          ite_eq_left_iff.mpr fun h' ↦ absurd hseq h', hs]
        push_cast; ring
      · have hsne : s ≠ z0 := fun h ↦ hs (congrArg Fin.val h)
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hs,
          ite_eq_right_iff.mpr fun h' ↦ absurd h' hsne]
        push_cast; ring
    rw [hpt, Fin.sum_univ_eq_sum_range (fun k ↦ (T : ℝ) + (k : ℝ)),
      Finset.sum_ite_eq' Finset.univ z0,
      ite_eq_left_iff.mpr fun h' ↦ absurd (Finset.mem_univ z0) h']
  have hid : (∑ s ∈ Finset.range T, (s : ℝ)) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
    have hnat : (2 * ∑ s ∈ Finset.range T, s : ℕ) = T * (T - 1) := by
      rw [mul_comm, Finset.sum_range_id_mul_two]
    have h2 : (2 : ℝ) * ∑ s ∈ Finset.range T, (s : ℝ) = (T : ℝ) * ((T : ℝ) - 1) := by
      exact_mod_cast (by simpa [Nat.cast_sub hTpos] using congrArg (Nat.cast : ℕ → ℝ) hnat)
    linarith
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hid]
  field_simp [hTne]; ring

/-- Rate-parametrized `D-D` average AoI: when `μ = 1 / T`, the period-averaged AoI equals
`μ + 3 / (2 * μ) - 1 / 2`. -/
theorem ddAoI_period_avg_rate {T : ℕ} (hT : 1 ≤ T) {m : ℕ} (hm : 1 ≤ m)
    {μ : ℝ} (hμ : μ = 1 / (T : ℝ)) :
    (∑ s : Fin T, (ddAoI T 0 0 (m * T + s.1) : ℝ)) / T = μ + 3 / (2 * μ) - 1 / 2 := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ddAoI_period_avg hT hm, hμ]; field_simp [hTne]; ring

end Papers.arxiv_2412_08277
