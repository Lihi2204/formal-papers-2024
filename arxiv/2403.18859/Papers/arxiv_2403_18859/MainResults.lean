module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maddalena Donà, Pieter Trapman, "Possible
   counter-intuitive impact of local vaccine mandates for vaccine-preventable infectious
   diseases", arXiv:2403.18859 (v1), https://arxiv.org/abs/2403.18859v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2403_18859.Branching
public import Papers.arxiv_2403_18859.Model

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counter-Intuitive Impact of Local Vaccine Mandates and Regime Analysis

Formalizes Section 3 (`Results`) and Appendix C (`Less infectious diseases`) of Maddalena Donà and
Pieter Trapman, *Possible counter-intuitive impact of local vaccine mandates for
vaccine-preventable infectious diseases* (`arXiv:2403.18859v1`), under standard Lean axioms:

1. **Monotonicity in the mandate fraction `π` (`Paper.tex:278–286`, `Fig. 4`, `Fig. 11`)**:
   strict decrease of `gwPGF`, `barQ`, and `pMe` as `π ∈ [0, v]` increases in the supercritical
   regime, together with `pWm(v) < pMe(v, 0)` at `π = 0`.
2. **Counter-intuitive herd-immunity regime (`Paper.tex:53, 270–286`)**:
   for every `v ∈ [v_{cr}(0), v_{cr}(π))` with `0 < π`, local vaccine mandates strictly reduce the
   escape probability of a medically exempt child (`pMe(v, π) < 1 = pWm(v)`), and by continuity
   this reversal persists below `v_{cr}(0)` where major outbreaks still occur without mandates.
3. **Protective low-vaccination regime and switching threshold `v_s` (`Paper.tex:270, 279, 436`)**:
   sufficient criterion `(v + (1 - v) q_0 e^{λ_G(1 - v) q_0})^{n_c - 1} e^{λ_G(1 - v) q_0} ≤ 1`
   (`q_0 = e^{-λ_G(1 - v)}`) guaranteeing `pWm(v) < pMe(v, π)` for all `0 ≤ π ≤ v`, continuity of
   `barQ`, `pMe`, `pWm` in `v`, and existence of a switching coverage `v_s` with
   `pMe(v_s, π) = pWm(v_s)`.
4. **Converted parents (`Paper.tex:288–299`, `Fig. 5`)**:
   total coverage `v = v_i + v_c` (`v_c ≤ 1 - v_i`), strict decrease of `R_{*,e}(v_i + v_c, π)` in
   `v_c`, and the critical conversion threshold `v_c^* = v_{cr}(π) - v_i`.
5. **Quantitative benchmarks for `R_0 = 15` (measles) and `R_0 = 6` (`Paper.tex:274, 441`)**:
   exact critical coverages `v_{cr}(0) = 14 / 15` (`R_0 = 15`) and `v_{cr}(0) = 5 / 6` (`R_0 = 6`),
   bounds on `v_{cr}(1 / 2)`, and verified counter-intuitive and protective regimes at
   `v = 0.93, 0.90` (`R_0 = 15`) and `v = 0.83, 0.80` (`R_0 = 6`).

## Main declarations

* `Papers.arxiv_2403_18859.householdR0_self`,
  `Papers.arxiv_2403_18859.gwPGF_strictAnti_pi`,
  `Papers.arxiv_2403_18859.barQ_anti_pi`,
  `Papers.arxiv_2403_18859.barQ_strictAnti_pi`,
  `Papers.arxiv_2403_18859.pMe_anti_pi`,
  `Papers.arxiv_2403_18859.pMe_strictAnti_pi`,
  `Papers.arxiv_2403_18859.pWm_lt_pMe_zero`.
* `Papers.arxiv_2403_18859.pMe_lt_pWm_of_mem_Ico_criticalVaccination`,
  `Papers.arxiv_2403_18859.exp_neg_le_pMe`,
  `Papers.arxiv_2403_18859.exp_neg_lt_pMe`,
  `Papers.arxiv_2403_18859.pWm_le_exp_neg_of_subfixed`,
  `Papers.arxiv_2403_18859.pWm_lt_pMe_of_subfixed`.
* `Papers.arxiv_2403_18859.continuousOn_barQ_v`,
  `Papers.arxiv_2403_18859.continuousOn_pMe_v`,
  `Papers.arxiv_2403_18859.continuousOn_pWm_v`,
  `Papers.arxiv_2403_18859.exists_switching_vaccination`.
* `Papers.arxiv_2403_18859.convertedVaccination`,
  `Papers.arxiv_2403_18859.convertedHouseholdR0`,
  `Papers.arxiv_2403_18859.convertedPMe`,
  `Papers.arxiv_2403_18859.convertedPWm`,
  `Papers.arxiv_2403_18859.criticalConversion`,
  `Papers.arxiv_2403_18859.convertedHouseholdR0_strictAnti_vc`,
  `Papers.arxiv_2403_18859.convertedHouseholdR0_criticalConversion`,
  `Papers.arxiv_2403_18859.convertedHouseholdR0_le_one_iff_ge_criticalConversion`.
* `Papers.arxiv_2403_18859.criticalVaccination_measles_zero`,
  `Papers.arxiv_2403_18859.criticalVaccination_measles_half_bounds`,
  `Papers.arxiv_2403_18859.measles_counterintuitive_at_ninetyThree`,
  `Papers.arxiv_2403_18859.measles_protective_at_ninety`,
  `Papers.arxiv_2403_18859.exists_switching_vaccination_measles`,
  `Papers.arxiv_2403_18859.lambdaGOfR0_lowerR0_baseline`,
  `Papers.arxiv_2403_18859.criticalVaccination_lowerR0_zero`,
  `Papers.arxiv_2403_18859.criticalVaccination_lowerR0_half_bounds`,
  `Papers.arxiv_2403_18859.lowerR0_counterintuitive_at_eightyThree`,
  `Papers.arxiv_2403_18859.lowerR0_protective_at_eighty`,
  `Papers.arxiv_2403_18859.exists_switching_vaccination_lowerR0`.

## Source correspondence

* `Paper.tex` (`arXiv:2403.18859v1`), Section 3 (`Results`, lines 260–300, Figure 3) and
  Appendix C (`Less infectious diseases`, lines 430–451, Figure 10).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_18859

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Monotonicity in the mandate fraction `π` (`Paper.tex:278–286`, `Fig. 4`, `Fig. 11`) -/

/-- At the consistency boundary `π = v < 1`, `u(v, v) = 1` and `R_{*,e}(v, v) = n_c (1 - v) λ_G`
(`Paper.tex:278`, right endpoint of curves in `Fig. 4`). -/
theorem householdR0_self (n_c : ℕ) (lamG : ℝ) {v : ℝ} (hv : v < 1) :
    householdR0 n_c lamG v v = (n_c : ℝ) * (1 - v) * lamG := by
  rw [householdR0_def, unvaccClassProb_self hv]
  ring

/-- For fixed `n_c ≥ 2`, `λ_G > 0`, `v < 1`, and `s ∈ [0, 1)`, the generating function
`gwPGF n_c lamG v pi s` is strictly decreasing in `π ∈ [0, v]` (`Paper.tex:278`). -/
theorem gwPGF_strictAnti_pi {n_c : ℕ} (hn : 2 ≤ n_c) {lamG v pi₁ pi₂ s : ℝ} (hlam : 0 < lamG)
    (hv : v < 1) (hlt : pi₁ < pi₂) (hpiv₂ : pi₂ ≤ v) (hs1 : s < 1) :
    gwPGF n_c lamG v pi₂ s < gwPGF n_c lamG v pi₁ s := by
  have hpi₂ : pi₂ < 1 := lt_of_le_of_lt hpiv₂ hv
  have h1v : 0 < 1 - v := sub_pos.mpr hv
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have harg : -lamG * (1 - v) * (1 - s) < 0 := by
    have hpos : 0 < lamG * (1 - v) * (1 - s) := by positivity
    linarith
  set e : ℝ := Real.exp (-lamG * (1 - v) * (1 - s))
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e < 1 := Real.exp_lt_one_iff.mpr harg
  have hu_lt : unvaccClassProb v pi₁ < unvaccClassProb v pi₂ :=
    unvaccClassProb_strictMono_pi hv hpi₂ hlt
  have hu₂_pos : 0 < unvaccClassProb v pi₂ := unvaccClassProb_pos hv hpi₂
  have hu₂_le : unvaccClassProb v pi₂ ≤ 1 := unvaccClassProb_le_one hpi₂ hpiv₂
  have hbase_pos : 0 < 1 - unvaccClassProb v pi₂ + unvaccClassProb v pi₂ * e := by
    nlinarith
  have hbase_lt : 1 - unvaccClassProb v pi₂ + unvaccClassProb v pi₂ * e <
      1 - unvaccClassProb v pi₁ + unvaccClassProb v pi₁ * e := by
    nlinarith
  have hpow_ne : n_c - 1 ≠ 0 := by omega
  rw [gwPGF_def, gwPGF_def]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hbase_lt (le_of_lt hbase_pos) hpow_ne) he0

/-- For `n_c ≥ 2`, `λ_G > 0`, and `π₁ < π₂ ≤ v < 1`, the extinction probability
`barQ n_c lamG v pi` is non-increasing in `π` (`Paper.tex:278`). -/
theorem barQ_anti_pi {n_c : ℕ} (hn : 2 ≤ n_c) {lamG v pi₁ pi₂ : ℝ} (hlam : 0 < lamG)
    (hv : v < 1) (hlt : pi₁ < pi₂) (hpiv₂ : pi₂ ≤ v) :
    barQ n_c lamG v pi₂ ≤ barQ n_c lamG v pi₁ := by
  have hn1 : 1 ≤ n_c := by omega
  have hpi₂ : pi₂ < 1 := lt_of_le_of_lt hpiv₂ hv
  have hpi₁_lt : pi₁ < 1 := lt_trans hlt hpi₂
  have hpiv₁ : pi₁ ≤ v := le_of_lt (lt_of_lt_of_le hlt hpiv₂)
  set q₁ : ℝ := barQ n_c lamG v pi₁
  have hq₁_mem : q₁ ∈ Set.Icc (0 : ℝ) 1 := barQ_mem_Icc (lamG := lamG) hn1 hv hpi₁_lt hpiv₁
  rcases eq_or_lt_of_le hq₁_mem.2 with hq₁_eq | hq₁_lt
  · rw [hq₁_eq]
    exact (barQ_mem_Icc (lamG := lamG) hn1 hv hpi₂ hpiv₂).2
  · have hpgf_le : gwPGF n_c lamG v pi₂ q₁ ≤ q₁ := by
      have h1 := gwPGF_strictAnti_pi hn hlam hv hlt hpiv₂ hq₁_lt
      have h2 : gwPGF n_c lamG v pi₁ q₁ = q₁ := gwPGF_barQ hn1 (le_of_lt hlam) hv hpi₁_lt hpiv₁
      linarith
    have : IsProbabilityMeasure (gwOffspringMeasure n_c lamG v pi₂) :=
      isProbabilityMeasure_gwOffspringMeasure hn1 hv hpi₂ hpiv₂
    have hq₁_mem' : q₁ ∈ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc (by norm_num) le_rfl hq₁_mem
    have hpgf_le' : TauCeti.Probability.pgf id (gwOffspringMeasure n_c lamG v pi₂) q₁ ≤ q₁ := by
      rwa [pgf_gwOffspringMeasure hn1 (le_of_lt hlam) hv hpi₂ hpiv₂ hq₁_mem']
    exact ProbabilityTheory.gwExtinctionProb_le_of_pgf_le _ hq₁_mem hpgf_le'

/-- In the supercritical regime `1 < R_{*,e}(v, π₁)`, `barQ n_c lamG v pi` strictly decreases as
`π ≤ v` increases (`Paper.tex:278`). -/
theorem barQ_strictAnti_pi {n_c : ℕ} (hn : 2 ≤ n_c) {lamG v pi₁ pi₂ : ℝ} (hlam : 0 < lamG)
    (hv : v < 1) (hlt : pi₁ < pi₂) (hpiv₂ : pi₂ ≤ v)
    (hsup : 1 < householdR0 n_c lamG v pi₁) :
    barQ n_c lamG v pi₂ < barQ n_c lamG v pi₁ := by
  have hn1 : 1 ≤ n_c := by omega
  have hpi₂ : pi₂ < 1 := lt_of_le_of_lt hpiv₂ hv
  have hpi₁_lt : pi₁ < 1 := lt_trans hlt hpi₂
  have hpiv₁ : pi₁ ≤ v := le_of_lt (lt_of_lt_of_le hlt hpiv₂)
  have hle : barQ n_c lamG v pi₂ ≤ barQ n_c lamG v pi₁ :=
    barQ_anti_pi hn hlam hv hlt hpiv₂
  have hlt1 : barQ n_c lamG v pi₁ < 1 :=
    (barQ_lt_one_iff hn1 hlam hv hpi₁_lt hpiv₁).mpr hsup
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hfix₁ : gwPGF n_c lamG v pi₁ (barQ n_c lamG v pi₁) = barQ n_c lamG v pi₁ :=
    gwPGF_barQ hn1 (le_of_lt hlam) hv hpi₁_lt hpiv₁
  have hfix₂ : gwPGF n_c lamG v pi₂ (barQ n_c lamG v pi₂) = barQ n_c lamG v pi₂ :=
    gwPGF_barQ hn1 (le_of_lt hlam) hv hpi₂ hpiv₂
  have hstrict := gwPGF_strictAnti_pi hn hlam hv hlt hpiv₂ hlt1
  rw [heq] at hfix₂
  linarith

/-- For `n_c ≥ 2`, `λ_G > 0`, and `π₁ < π₂ ≤ v < 1`, the medically-exempt escape probability
`p_{me}(v, π)` is non-increasing in `π` (`Paper.tex:278`, `Fig. 4`, `Fig. 11`). -/
theorem pMe_anti_pi {n_c : ℕ} (hn : 2 ≤ n_c) {lamG v pi₁ pi₂ : ℝ} (hlam : 0 < lamG)
    (hv : v < 1) (hlt : pi₁ < pi₂) (hpiv₂ : pi₂ ≤ v) :
    pMe n_c lamG v pi₂ ≤ pMe n_c lamG v pi₁ := by
  have hq : barQ n_c lamG v pi₂ ≤ barQ n_c lamG v pi₁ :=
    barQ_anti_pi hn hlam hv hlt hpiv₂
  have hprod : 0 ≤ lamG * (1 - v) := mul_nonneg (le_of_lt hlam) (sub_nonneg.mpr hv.le)
  rw [pMe_def, pMe_def, Real.exp_le_exp]
  nlinarith

/-- In the supercritical regime `1 < R_{*,e}(v, π₁)`, increasing the mandate fraction `π` strictly
reduces the probability `p_{me}(v, π)` that a medically exempt child avoids infection
(`Paper.tex:278`, `Fig. 4`, `Fig. 11`). -/
theorem pMe_strictAnti_pi {n_c : ℕ} (hn : 2 ≤ n_c) {lamG v pi₁ pi₂ : ℝ} (hlam : 0 < lamG)
    (hv : v < 1) (hlt : pi₁ < pi₂) (hpiv₂ : pi₂ ≤ v)
    (hsup : 1 < householdR0 n_c lamG v pi₁) :
    pMe n_c lamG v pi₂ < pMe n_c lamG v pi₁ := by
  have hq : barQ n_c lamG v pi₂ < barQ n_c lamG v pi₁ :=
    barQ_strictAnti_pi hn hlam hv hlt hpiv₂ hsup
  have hprod : 0 < lamG * (1 - v) := mul_pos hlam (sub_pos.mpr hv)
  rw [pMe_def, pMe_def, Real.exp_lt_exp]
  nlinarith

/-- At `π = 0` in the supercritical regime `1 < R_{*,e}(v, 0)` (with `n_c ≥ 2` and `0 < v < 1`),
`p_{wm}(v) < p_{me}(v, 0)` because without mandates a medically exempt child faces within-class
transmission (`Paper.tex:278`, left boundary `π = 0` in `Fig. 4` and `Fig. 11`). -/
theorem pWm_lt_pMe_zero {n_c : ℕ} (hn : 2 ≤ n_c) {lamG v : ℝ} (hlam : 0 < lamG)
    (hv0 : 0 < v) (hv1 : v < 1) (hsup : 1 < householdR0 n_c lamG v 0) :
    pWm n_c lamG v < pMe n_c lamG v 0 := by
  have hn1 : 1 ≤ n_c := by omega
  have hp_pos : 0 < pMe n_c lamG v 0 :=
    (pMe_mem_Ioc hn1 (le_of_lt hlam) hv1 zero_lt_one hv0.le).1
  have hp_lt : pMe n_c lamG v 0 < 1 :=
    (pMe_lt_one_iff hn1 hlam hv1 zero_lt_one hv0.le).mpr hsup
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  have hbase_pos : 0 < v + (1 - v) * pMe n_c lamG v 0 := by positivity
  have hbase_lt : v + (1 - v) * pMe n_c lamG v 0 < 1 := by nlinarith
  have hpow_lt : (v + (1 - v) * pMe n_c lamG v 0) ^ (n_c - 1) < 1 :=
    pow_lt_one₀ (le_of_lt hbase_pos) hbase_lt (by omega)
  rw [pWm_eq_poly_pMe_zero hn1 (le_of_lt hlam) hv0.le hv1]
  nlinarith

/-! ### 2. Counter-intuitive and protective regimes (`Paper.tex:53, 270–286`) -/

/-- Counter-intuitive mandate effect (`Paper.tex:53, 270–286`, `Fig. 3`, `Fig. 4A`): whenever
`v_{cr}(0) ≤ v < v_{cr}(π)` with `0 < π ≤ v`, the disease goes extinct without mandates
(`p_{wm}(v) = 1`) whereas mandates push `R_{*,e}(v, π) > 1` and strictly lower the medically
exempt child's escape probability (`p_{me}(v, π) < p_{wm}(v)`). -/
theorem pMe_lt_pWm_of_mem_Ico_criticalVaccination {n_c : ℕ} (hn : 2 ≤ n_c) {lamG pi v : ℝ}
    (hlam : 0 < lamG) (hpi0 : 0 < pi) (hpi1 : pi < 1) (hpiv : pi ≤ v)
    (hv_low : criticalVaccination n_c lamG 0 ≤ v)
    (hv_high : v < criticalVaccination n_c lamG pi) :
    pMe n_c lamG v pi < pWm n_c lamG v := by
  have hn1 : 1 ≤ n_c := by omega
  have hv1 : v < 1 := lt_of_lt_of_le hv_high (le_of_lt (criticalVaccination_lt_one hn hlam hpi1))
  have hv0 : 0 ≤ v := le_of_lt (lt_of_lt_of_le hpi0 hpiv)
  have hR_le : householdR0 n_c lamG v 0 ≤ 1 :=
    (householdR0_le_one_iff_ge_criticalVaccination hn hlam hv1.le zero_lt_one).mpr hv_low
  have hR_gt : 1 < householdR0 n_c lamG v pi :=
    (householdR0_gt_one_iff_lt_criticalVaccination hn hlam hv1.le hpi1).mpr hv_high
  have hpwm : pWm n_c lamG v = 1 := (pWm_eq_one_iff hn1 hlam hv0 hv1).mpr hR_le
  have hpme : pMe n_c lamG v pi < 1 := (pMe_lt_one_iff hn1 hlam hv1 hpi1 hpiv).mpr hR_gt
  linarith

/-- Universal lower bound `exp(-λ_G (1 - v)) ≤ p_{me}(v, π)` (`Paper.tex:255`). -/
theorem exp_neg_le_pMe {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ} (hlam : 0 ≤ lamG)
    (hv : v < 1) (hpi : pi < 1) (hpiv : pi ≤ v) :
    Real.exp (-lamG * (1 - v)) ≤ pMe n_c lamG v pi := by
  have hq0 : 0 ≤ barQ n_c lamG v pi := (barQ_mem_Icc (lamG := lamG) hn hv hpi hpiv).1
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv.le
  have hmul : 0 ≤ lamG * (1 - v) * barQ n_c lamG v pi := by positivity
  rw [pMe_def, Real.exp_le_exp]
  linarith [show -lamG * (1 - v) * (1 - barQ n_c lamG v pi) =
    -lamG * (1 - v) + lamG * (1 - v) * barQ n_c lamG v pi by ring]

/-- Strict lower bound `exp(-λ_G (1 - v)) < p_{me}(v, π)` whenever `λ_G > 0` and `π ≤ v < 1`. -/
theorem exp_neg_lt_pMe {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ} (hlam : 0 < lamG)
    (hpi : pi < 1) (hpiv : pi ≤ v) (hv : v < 1) :
    Real.exp (-lamG * (1 - v)) < pMe n_c lamG v pi := by
  have hq0 : 0 ≤ barQ n_c lamG v pi := (barQ_mem_Icc (lamG := lamG) hn hv hpi hpiv).1
  have hq_pos : 0 < barQ n_c lamG v pi := by
    refine lt_of_le_of_ne hq0 fun heq ↦ ?_
    have hfix := gwPGF_barQ hn (le_of_lt hlam) hv hpi hpiv
    rw [← heq] at hfix
    have hpos := gwPGF_pos (n_c := n_c) (lamG := lamG) hv.le hpi hpiv 0
    linarith
  have h1v : 0 < 1 - v := sub_pos.mpr hv
  have hmul : 0 < lamG * (1 - v) * barQ n_c lamG v pi := by positivity
  rw [pMe_def, Real.exp_lt_exp]
  linarith [show -lamG * (1 - v) * (1 - barQ n_c lamG v pi) =
    -lamG * (1 - v) + lamG * (1 - v) * barQ n_c lamG v pi by ring]

/-- Sufficient fixed-point comparison bound for `p_{wm}(v) ≤ exp(-λ_G (1 - v))`: if
`q_0 = exp(-λ_G (1 - v))` satisfies
`(v + (1 - v) q_0 exp(λ_G (1 - v) q_0))^{n_c - 1} exp(λ_G (1 - v) q_0) ≤ 1`, then
`gwPGF n_c lamG v 0 q_0 ≤ q_0` and hence `p_{wm}(v) ≤ exp(-λ_G (1 - v))`. -/
theorem pWm_le_exp_neg_of_subfixed {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v : ℝ} (hlam : 0 ≤ lamG)
    (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hsub : (v + (1 - v) * (Real.exp (-lamG * (1 - v)) *
        Real.exp (lamG * (1 - v) * Real.exp (-lamG * (1 - v))))) ^ (n_c - 1) *
      Real.exp (lamG * (1 - v) * Real.exp (-lamG * (1 - v))) ≤ 1) :
    pWm n_c lamG v ≤ Real.exp (-lamG * (1 - v)) := by
  set q₀ : ℝ := Real.exp (-lamG * (1 - v))
  have hq₀_pos : 0 < q₀ := Real.exp_pos _
  have hq₀_le : q₀ ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv1.le
    nlinarith
  have hq₀_mem : q₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hq₀_pos, hq₀_le⟩
  have hq₀_mem' : q₀ ∈ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc (by norm_num) le_rfl hq₀_mem
  have hpgf : gwPGF n_c lamG v 0 q₀ ≤ q₀ := by
    rw [gwPGF_def, unvaccClassProb_zero_right]
    have h1v : 1 - (1 - v) = v := by ring
    have hexp : -lamG * (1 - v) * (1 - q₀) = -lamG * (1 - v) + lamG * (1 - v) * q₀ := by ring
    rw [h1v, hexp, Real.exp_add]
    have hmul :
        (v + (1 - v) * (Real.exp (-lamG * (1 - v)) * Real.exp (lamG * (1 - v) * q₀))) ^ (n_c - 1) *
          (Real.exp (-lamG * (1 - v)) * Real.exp (lamG * (1 - v) * q₀)) =
        ((v + (1 - v) * (q₀ * Real.exp (lamG * (1 - v) * q₀))) ^ (n_c - 1) *
          Real.exp (lamG * (1 - v) * q₀)) * q₀ := by
      dsimp [q₀]
      ring
    rw [hmul]
    exact mul_le_of_le_one_left (le_of_lt hq₀_pos) hsub
  have : IsProbabilityMeasure (gwOffspringMeasure n_c lamG v 0) :=
    isProbabilityMeasure_gwOffspringMeasure hn hv1 zero_lt_one hv0
  have hpgf' : TauCeti.Probability.pgf id (gwOffspringMeasure n_c lamG v 0) q₀ ≤ q₀ := by
    rwa [pgf_gwOffspringMeasure hn hlam hv1 zero_lt_one hv0 hq₀_mem']
  exact ProbabilityTheory.gwExtinctionProb_le_of_pgf_le _ hq₀_mem hpgf'

/-- Protective low-vaccination regime (`Paper.tex:270, 279, 435–436`, `Fig. 4B`, `Fig. 11B`):
under the sub-fixed-point inequality for `q_0 = exp(-λ_G (1 - v))`, local vaccine mandates strictly
increase a medically exempt child's escape probability (`p_{wm}(v) < p_{me}(v, π)`) for every
`0 ≤ π ≤ v < 1`. -/
theorem pWm_lt_pMe_of_subfixed {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi : ℝ} (hlam : 0 < lamG)
    (hpi0 : 0 ≤ pi) (hpiv : pi ≤ v) (hv1 : v < 1)
    (hsub : (v + (1 - v) * (Real.exp (-lamG * (1 - v)) *
        Real.exp (lamG * (1 - v) * Real.exp (-lamG * (1 - v))))) ^ (n_c - 1) *
      Real.exp (lamG * (1 - v) * Real.exp (-lamG * (1 - v))) ≤ 1) :
    pWm n_c lamG v < pMe n_c lamG v pi := by
  have hv0 : 0 ≤ v := le_trans hpi0 hpiv
  have hpi1 : pi < 1 := lt_of_le_of_lt hpiv hv1
  exact lt_of_le_of_lt (pWm_le_exp_neg_of_subfixed hn (le_of_lt hlam) hv0 hv1 hsub)
    (exp_neg_lt_pMe hn hlam hpi1 hpiv hv1)

/-! ### 3. Continuity in `v` and switching threshold `v_s` (`Paper.tex:270, 274, 436, 441`) -/

private lemma gwPGF_strictConvexOn_Icc {n_c : ℕ} (_hn : 2 ≤ n_c) {lamG v pi : ℝ} (hlam : 0 < lamG)
    (hv : v < 1) (hpi : pi < 1) (hpiv : pi ≤ v) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (gwPGF n_c lamG v pi) := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv
  have hu0 : 0 < unvaccClassProb v pi := unvaccClassProb_pos hv hpi
  have hu1 : unvaccClassProb v pi ≤ 1 := unvaccClassProb_le_one hpi hpiv
  set α : ℝ := lamG * (1 - v)
  have hα : 0 < α := mul_pos hlam h1v
  let g : ℝ → ℝ := fun s ↦ Real.exp (-α * (1 - s))
  let f : ℝ → ℝ := fun s ↦ 1 - unvaccClassProb v pi + unvaccClassProb v pi * g s
  have hg_pos : ∀ s, 0 < g s := fun _ ↦ Real.exp_pos _
  have hg_strictMono : StrictMono g := fun a b hab ↦ Real.exp_lt_exp.mpr (by nlinarith)
  have hg_strictConv : StrictConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hlin : -α * (1 - (a * x + b * y)) = a * (-α * (1 - x)) + b * (-α * (1 - y)) := by
      linear_combination α * hab
    have hne : -α * (1 - x) ≠ -α * (1 - y) := fun h ↦ hxy (by nlinarith)
    have hexp := strictConvexOn_exp.2 (Set.mem_univ (-α * (1 - x)))
      (Set.mem_univ (-α * (1 - y))) hne ha hb hab
    dsimp [g]
    simp only [smul_eq_mul] at hexp ⊢
    rw [hlin]
    exact hexp
  have hf_pos : ∀ s, 0 < f s := fun s ↦ by
    dsimp [f]
    have := hg_pos s
    nlinarith
  have hf_mono : Monotone f := fun a b hab ↦ by
    dsimp [f]
    have := hg_strictMono.monotone hab
    nlinarith
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_smul, zero_add] at hab ⊢
      rw [hab, one_smul, one_smul]
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · simp only [zero_smul, add_zero] at hab ⊢
        rw [hab, one_smul, one_smul]
      · by_cases hxy : x = y
        · subst hxy
          simp only [smul_eq_mul]
          rw [show a * x + b * x = x by linear_combination x * hab]
          linear_combination (-f x) * hab
        · have hlt := hg_strictConv.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha' hb' hab
          dsimp [f]
          simp only [smul_eq_mul] at hlt ⊢
          nlinarith
  have hpow_conv : ∀ m : ℕ, ConvexOn ℝ Set.univ (fun s ↦ f s ^ m) := by
    intro m
    induction m with
    | zero => simpa using (convexOn_const (1 : ℝ) convex_univ)
    | succ m ih =>
      refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
      wlog hle : x ≤ y generalizing x y a b
      · have hcomm : b • y + a • x = a • x + b • y := add_comm _ _
        have hab' : b + a = 1 := by linarith
        simpa [hcomm, add_comm] using this y hy x hx b a hb ha hab' (le_of_not_ge hle)
      have h1 := ih.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have h2 := hf_conv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have hfm_nonneg : 0 ≤ f (a • x + b • y) ^ m := pow_nonneg (le_of_lt (hf_pos _)) m
      have hf_nonneg : 0 ≤ f (a • x + b • y) := le_of_lt (hf_pos _)
      have hfm_mono : f x ^ m ≤ f y ^ m :=
        pow_le_pow_left₀ (le_of_lt (hf_pos x)) (hf_mono hle) m
      have hf_xy : f x ≤ f y := hf_mono hle
      simp only [pow_succ, smul_eq_mul] at h1 h2 ⊢
      have hmul : (a * f x ^ m + b * f y ^ m) * (a * f x + b * f y) ≤
          a * (f x ^ m * f x) + b * (f y ^ m * f y) := by
        have hcross : 0 ≤ a * b * (f y ^ m - f x ^ m) * (f y - f x) :=
          mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hfm_mono))
            (sub_nonneg.mpr hf_xy)
        have hid : (a * (f x ^ m * f x) + b * (f y ^ m * f y)) -
            (a * f x ^ m + b * f y ^ m) * (a * f x + b * f y) =
            (1 - (a + b)) * (a * f x ^ m * f x + b * f y ^ m * f y) +
              a * b * (f y ^ m - f x ^ m) * (f y - f x) := by ring
        rw [hab, sub_self, zero_mul, zero_add] at hid
        linarith
      exact (mul_le_mul h1 h2 hf_nonneg (le_trans hfm_nonneg h1)).trans hmul
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  wlog hlt : x < y generalizing x y a b
  · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxy)
    have hcomm : b • y + a • x = a • x + b • y := add_comm _ _
    have hab' : b + a = 1 := by linarith
    simpa [hcomm, add_comm] using this y hy x hx (Ne.symm hxy) b a hb ha hab' hyx
  have h1 := (hpow_conv (n_c - 1)).2 (Set.mem_univ x) (Set.mem_univ y)
    (le_of_lt ha) (le_of_lt hb) hab
  have h2 := hg_strictConv.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
  have hfm_pos : 0 < f (a • x + b • y) ^ (n_c - 1) := pow_pos (hf_pos _) _
  have hfm_mono : f x ^ (n_c - 1) ≤ f y ^ (n_c - 1) :=
    pow_le_pow_left₀ (le_of_lt (hf_pos x)) (hf_mono (le_of_lt hlt)) _
  have hg_lt : g x < g y := hg_strictMono hlt
  have hmul1 : f (a • x + b • y) ^ (n_c - 1) * g (a • x + b • y) <
      f (a • x + b • y) ^ (n_c - 1) * (a • g x + b • g y) :=
    mul_lt_mul_of_pos_left h2 hfm_pos
  have hmul2 : f (a • x + b • y) ^ (n_c - 1) * (a • g x + b • g y) ≤
      (a • f x ^ (n_c - 1) + b • f y ^ (n_c - 1)) * (a • g x + b • g y) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have hstep1 := lt_of_lt_of_le hmul1 hmul2
  have hstep2 : (a • f x ^ (n_c - 1) + b • f y ^ (n_c - 1)) * (a • g x + b • g y) ≤
      a • (f x ^ (n_c - 1) * g x) + b • (f y ^ (n_c - 1) * g y) := by
    simp only [smul_eq_mul]
    have hcross : 0 ≤ a * b * (f y ^ (n_c - 1) - f x ^ (n_c - 1)) * (g y - g x) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt ha) (le_of_lt hb))
        (sub_nonneg.mpr hfm_mono)) (sub_nonneg.mpr (le_of_lt hg_lt))
    have hid : (a * (f x ^ (n_c - 1) * g x) + b * (f y ^ (n_c - 1) * g y)) -
        (a * f x ^ (n_c - 1) + b * f y ^ (n_c - 1)) * (a * g x + b * g y) =
        (1 - (a + b)) * (a * f x ^ (n_c - 1) * g x + b * f y ^ (n_c - 1) * g y) +
          a * b * (f y ^ (n_c - 1) - f x ^ (n_c - 1)) * (g y - g x) := by ring
    rw [hab, sub_self, zero_mul, zero_add] at hid
    linarith
  have heq_gw : ∀ s, gwPGF n_c lamG v pi s = f s ^ (n_c - 1) * g s := fun s ↦ by
    dsimp [f, g, α]
    rw [gwPGF_def]
    have hexp_eq : -lamG * (1 - v) * (1 - s) = -(lamG * (1 - v)) * (1 - s) := by ring
    rw [hexp_eq]
  simp only [heq_gw]
  exact lt_of_lt_of_le hstep1 hstep2

private lemma gwPGF_gt_self_of_lt_barQ {n_c : ℕ} (hn : 1 ≤ n_c) {lamG v pi q : ℝ}
    (hlam : 0 ≤ lamG) (hv : v < 1) (hpi : pi < 1) (hpiv : pi ≤ v)
    (hq0 : 0 ≤ q) (hq : q < barQ n_c lamG v pi) :
    q < gwPGF n_c lamG v pi q := by
  by_contra hle
  push Not at hle
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq0, le_of_lt (lt_of_lt_of_le hq
    (barQ_mem_Icc (lamG := lamG) hn hv hpi hpiv).2)⟩
  have hq_mem' : q ∈ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc (by norm_num) le_rfl hq_mem
  have : IsProbabilityMeasure (gwOffspringMeasure n_c lamG v pi) :=
    isProbabilityMeasure_gwOffspringMeasure hn hv hpi hpiv
  have hpgf' : TauCeti.Probability.pgf id (gwOffspringMeasure n_c lamG v pi) q ≤ q := by
    rwa [pgf_gwOffspringMeasure hn hlam hv hpi hpiv hq_mem']
  have hbar := ProbabilityTheory.gwExtinctionProb_le_of_pgf_le _ hq_mem hpgf'
  rw [← barQ_def] at hbar
  linarith

private lemma lt_barQ_of_lt_gwPGF {n_c : ℕ} (hn : 2 ≤ n_c) {lamG v pi q : ℝ}
    (hlam : 0 < lamG) (hv : v < 1) (hpi : pi < 1) (hpiv : pi ≤ v)
    (_hq0 : 0 ≤ q) (hq1 : q < 1) (hgt : q < gwPGF n_c lamG v pi q) :
    q < barQ n_c lamG v pi := by
  have hn1 : 1 ≤ n_c := by omega
  by_contra hle
  push Not at hle
  set q₀ : ℝ := barQ n_c lamG v pi
  have hq₀_nonneg : 0 ≤ q₀ := (barQ_mem_Icc (lamG := lamG) hn1 hv hpi hpiv).1
  have hq₀_lt1 : q₀ < 1 := lt_of_le_of_lt hle hq1
  set t : ℝ := (q - q₀) / (1 - q₀)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hq₀_lt1).le
  have ht1 : t < 1 := by
    rw [div_lt_one (sub_pos.mpr hq₀_lt1)]
    linarith
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
  have hcomb : (1 - t) • q₀ + t • (1 : ℝ) = q := by
    simp only [smul_eq_mul, mul_one]
    dsimp [t]
    have hne : 1 - q₀ ≠ 0 := ne_of_gt (sub_pos.mpr hq₀_lt1)
    field_simp [hne]
    ring
  have hconv := (gwPGF_strictConvexOn_Icc hn hlam hv hpi hpiv).convexOn.2
    ⟨hq₀_nonneg, le_of_lt hq₀_lt1⟩ ⟨zero_le_one, le_rfl⟩ h1t ht0 (sub_add_cancel 1 t)
  rw [gwPGF_barQ hn1 (le_of_lt hlam) hv hpi hpiv, gwPGF_one] at hconv
  rw [hcomb] at hconv
  linarith

private lemma gwPGF_lt_self_of_gt_barQ {n_c : ℕ} (hn : 2 ≤ n_c) {lamG v pi q : ℝ}
    (hlam : 0 < lamG) (hv : v < 1) (hpi : pi < 1) (hpiv : pi ≤ v)
    (hq_gt : barQ n_c lamG v pi < q) (hq1 : q < 1) :
    gwPGF n_c lamG v pi q < q := by
  have hn1 : 1 ≤ n_c := by omega
  set q₀ : ℝ := barQ n_c lamG v pi
  have hq₀_mem : q₀ ∈ Set.Icc (0 : ℝ) 1 := barQ_mem_Icc (lamG := lamG) hn1 hv hpi hpiv
  have hq₀_lt : q₀ < 1 := lt_trans hq_gt hq1
  set t : ℝ := (q - q₀) / (1 - q₀)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hq_gt) (sub_pos.mpr hq₀_lt)
  have ht1 : t < 1 := by
    rw [div_lt_one (sub_pos.mpr hq₀_lt)]
    linarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hcomb : (1 - t) • q₀ + t • (1 : ℝ) = q := by
    simp only [smul_eq_mul, mul_one]
    dsimp [t]
    have hne : 1 - q₀ ≠ 0 := ne_of_gt (sub_pos.mpr hq₀_lt)
    field_simp [hne]
    ring
  have hconv := (gwPGF_strictConvexOn_Icc hn hlam hv hpi hpiv).2 hq₀_mem ⟨zero_le_one, le_rfl⟩
    (ne_of_lt hq₀_lt) h1t ht0 (sub_add_cancel 1 t)
  rw [gwPGF_barQ hn1 (le_of_lt hlam) hv hpi hpiv, gwPGF_one] at hconv
  rwa [hcomb] at hconv

private lemma continuous_gwPGF_uncurry (n_c : ℕ) (lamG pi : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ gwPGF n_c lamG p.1 pi p.2) := by
  have hu : Continuous (fun p : ℝ × ℝ ↦ unvaccClassProb p.1 pi) :=
    (continuous_const.sub continuous_fst).div_const (1 - pi)
  have hexp : Continuous (fun p : ℝ × ℝ ↦
      Real.exp (-lamG * (1 - p.1) * (1 - p.2))) :=
    Real.continuous_exp.comp
      ((continuous_const.mul (continuous_const.sub continuous_fst)).mul
        (continuous_const.sub continuous_snd))
  have hbase : Continuous (fun p : ℝ × ℝ ↦
      1 - unvaccClassProb p.1 pi +
        unvaccClassProb p.1 pi * Real.exp (-lamG * (1 - p.1) * (1 - p.2))) :=
    (continuous_const.sub hu).add (hu.mul hexp)
  simp only [gwPGF_def]
  exact (hbase.pow (n_c - 1)).mul hexp

/-- Continuity of the extinction probability `v ↦ \bar{q}(v, π)` on `[π, 1)` (`Paper.tex:270`). -/
theorem continuousOn_barQ_v {n_c : ℕ} (hn : 2 ≤ n_c) {lamG pi : ℝ} (hlam : 0 < lamG)
    (hpi : pi < 1) :
    ContinuousOn (fun v ↦ barQ n_c lamG v pi) (Set.Ico pi 1) := by
  have hn1 : 1 ≤ n_c := by omega
  rw [Metric.continuousOn_iff]
  intro v₀ hv₀ ε hε
  set q₀ : ℝ := barQ n_c lamG v₀ pi
  have hq₀_mem : q₀ ∈ Set.Icc (0 : ℝ) 1 := barQ_mem_Icc (lamG := lamG) hn1 hv₀.2 hpi hv₀.1
  have hlow_exists :
      ∃ δ₁ > 0, ∀ v ∈ Set.Ico pi 1, dist v v₀ < δ₁ → q₀ - ε < barQ n_c lamG v pi := by
    rcases eq_or_lt_of_le hq₀_mem.1 with hq₀_zero | hq₀_pos
    · refine ⟨1, zero_lt_one, fun v hv _ ↦ ?_⟩
      have hq_nonneg : 0 ≤ barQ n_c lamG v pi := (barQ_mem_Icc (lamG := lamG) hn1 hv.2 hpi hv.1).1
      linarith
    · set ε₁ : ℝ := min (ε / 2) (q₀ / 2)
      have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) (half_pos hq₀_pos)
      have hε₁_lt_q₀ : ε₁ < q₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hq₀_pos)
      set K : Set ℝ := Set.Icc 0 (q₀ - ε₁)
      have hK_nonempty : K.Nonempty := ⟨0, ⟨le_rfl, by linarith⟩⟩
      have hK_comp : IsCompact K := isCompact_Icc
      let F : ℝ × ℝ → ℝ := fun p ↦ gwPGF n_c lamG p.1 pi p.2 - p.2
      have hF_cont : Continuous F := (continuous_gwPGF_uncurry n_c lamG pi).sub continuous_snd
      have hFv₀_cont : Continuous (fun q ↦ F (v₀, q)) :=
        hF_cont.comp (continuous_const.prodMk continuous_id)
      obtain ⟨q_min, hq_min_mem, hq_min_le⟩ :=
        hK_comp.exists_isMinOn hK_nonempty hFv₀_cont.continuousOn
      set m : ℝ := F (v₀, q_min)
      have hm_pos : 0 < m := by
        have hlt_q₀ : q_min < q₀ := by
          have := hq_min_mem.2
          linarith
        have hgt := gwPGF_gt_self_of_lt_barQ hn1 (le_of_lt hlam) hv₀.2 hpi hv₀.1
          hq_min_mem.1 hlt_q₀
        dsimp [m, F]
        linarith
      have htube : ∀ q ∈ K, ∃ δq > 0, ∀ p : ℝ × ℝ, dist p (v₀, q) < δq → m / 2 < F p := by
        intro q hq
        obtain ⟨δq, hδq_pos, hδq⟩ :=
          Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := (v₀, q))) (m / 2) (half_pos hm_pos)
        refine ⟨δq, hδq_pos, fun p hp ↦ ?_⟩
        have hdist := Real.dist_eq (F p) (F (v₀, q)) ▸ hδq hp
        have hFq_ge : m ≤ F (v₀, q) := hq_min_le hq
        linarith [(abs_lt.mp hdist).1]
      let U : ℝ → Set ℝ := fun q ↦
        if hq : q ∈ K then Metric.ball q ((Classical.choose (htube q hq)) / 2) else ∅
      have hU_open : ∀ q ∈ K, IsOpen (U q) := by
        intro q hq
        simp only [U, hq, ↓reduceDIte]
        exact Metric.isOpen_ball
      have hcover : K ⊆ ⋃ q ∈ K, U q := by
        intro q hq
        refine Set.mem_iUnion₂.mpr ⟨q, hq, ?_⟩
        simp only [U, hq, ↓reduceDIte]
        exact Metric.mem_ball_self (half_pos (Classical.choose_spec (htube q hq)).1)
      obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK_comp.elim_finite_subcover_image hU_open hcover
      let sf : Finset ℝ := hs_fin.toFinset
      let δs : Finset ℝ := sf.image (fun q ↦ if hq : q ∈ K then
        (Classical.choose (htube q hq)) / 2 else 1)
      have hδs_pos : ∀ r ∈ δs, 0 < r := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨q, _, rfl⟩
        split_ifs with hq
        · exact half_pos (Classical.choose_spec (htube q hq)).1
        · exact zero_lt_one
      set δ₁ : ℝ := if hne : δs.Nonempty then δs.min' hne else 1
      have hδ₁_pos : 0 < δ₁ := by
        dsimp [δ₁]
        split_ifs with hne
        · exact (Finset.lt_min'_iff δs hne).mpr hδs_pos
        · exact zero_lt_one
      refine ⟨δ₁, hδ₁_pos, fun v hv hdist ↦ ?_⟩
      by_contra hle
      push Not at hle
      set qv : ℝ := barQ n_c lamG v pi
      have hε₁_le : ε₁ ≤ ε / 2 := min_le_left _ _
      have hqv_mem : qv ∈ K :=
        ⟨(barQ_mem_Icc (lamG := lamG) hn1 hv.2 hpi hv.1).1, by linarith⟩
      obtain ⟨q_c, hq_c_s, hqv_U⟩ := Set.mem_iUnion₂.mp (hs_cov hqv_mem)
      have hq_c_K : q_c ∈ K := hs_sub hq_c_s
      have hq_c_sf : q_c ∈ sf := hs_fin.mem_toFinset.mpr hq_c_s
      simp only [U, hq_c_K, ↓reduceDIte] at hqv_U
      set δq : ℝ := Classical.choose (htube q_c hq_c_K)
      have hδq_spec := Classical.choose_spec (htube q_c hq_c_K)
      have hδ₁_le : δ₁ ≤ δq / 2 := by
        have hmem_δs : δq / 2 ∈ δs := by
          refine Finset.mem_image.mpr ⟨q_c, hq_c_sf, ?_⟩
          simp [hq_c_K, δq]
        have hne : δs.Nonempty := ⟨δq / 2, hmem_δs⟩
        simp only [δ₁, hne, ↓reduceDIte]
        exact Finset.min'_le δs _ hmem_δs
      have hp_dist : dist (v, qv) (v₀, q_c) < δq := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨lt_of_lt_of_le hdist (le_trans hδ₁_le (half_lt_self hδq_spec.1).le), ?_⟩
        rw [Metric.mem_ball] at hqv_U
        exact lt_trans hqv_U (half_lt_self hδq_spec.1)
      have hF_pos : m / 2 < F (v, qv) := hδq_spec.2 (v, qv) hp_dist
      have hF_zero : F (v, qv) = 0 := by
        dsimp [F, qv]
        rw [gwPGF_barQ hn1 (le_of_lt hlam) hv.2 hpi hv.1, sub_self]
      linarith
  have hhigh_exists :
      ∃ δ₂ > 0, ∀ v ∈ Set.Ico pi 1, dist v v₀ < δ₂ → barQ n_c lamG v pi < q₀ + ε := by
    rcases eq_or_lt_of_le hq₀_mem.2 with hq₀_one | hq₀_lt
    · refine ⟨1, zero_lt_one, fun v hv _ ↦ ?_⟩
      have hq_le : barQ n_c lamG v pi ≤ 1 := (barQ_mem_Icc (lamG := lamG) hn1 hv.2 hpi hv.1).2
      linarith
    · set ε₂ : ℝ := min (ε / 2) ((1 - q₀) / 2)
      have hε₂_pos : 0 < ε₂ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hq₀_lt))
      have hε₂_lt : ε₂ < 1 - q₀ :=
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hq₀_lt))
      set q_hi : ℝ := q₀ + ε₂
      have hq_hi_gt : q₀ < q_hi := by dsimp [q_hi]; linarith
      have hq_hi_lt : q_hi < 1 := by dsimp [q_hi]; linarith
      have hq_hi_mem : q_hi ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_of_lt (lt_of_le_of_lt hq₀_mem.1 hq_hi_gt), le_of_lt hq_hi_lt⟩
      have hq_hi_mem' : q_hi ∈ Set.Icc (-1 : ℝ) 1 :=
        Set.Icc_subset_Icc (by norm_num) le_rfl hq_hi_mem
      have hpgf_lt : gwPGF n_c lamG v₀ pi q_hi < q_hi :=
        gwPGF_lt_self_of_gt_barQ hn hlam hv₀.2 hpi hv₀.1 hq_hi_gt hq_hi_lt
      let Gv : ℝ → ℝ := fun v ↦ gwPGF n_c lamG v pi q_hi
      have hGv_cont : Continuous Gv :=
        (continuous_gwPGF_uncurry n_c lamG pi).comp (continuous_id.prodMk continuous_const)
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hGv_cont.continuousAt (x := v₀))
        (q_hi - Gv v₀) (sub_pos.mpr hpgf_lt)
      refine ⟨δ₂, hδ₂_pos, fun v hv hdist ↦ ?_⟩
      have hGv_le : Gv v ≤ q_hi := by
        have h1 := Real.dist_eq (Gv v) (Gv v₀) ▸ hδ₂ hdist
        linarith [(abs_lt.mp h1).2]
      have : IsProbabilityMeasure (gwOffspringMeasure n_c lamG v pi) :=
        isProbabilityMeasure_gwOffspringMeasure hn1 hv.2 hpi hv.1
      have hpgf_le' :
          TauCeti.Probability.pgf id (gwOffspringMeasure n_c lamG v pi) q_hi ≤ q_hi := by
        rwa [pgf_gwOffspringMeasure hn1 (le_of_lt hlam) hv.2 hpi hv.1 hq_hi_mem']
      have hbar := ProbabilityTheory.gwExtinctionProb_le_of_pgf_le _ hq_hi_mem hpgf_le'
      rw [← barQ_def] at hbar
      have hε₂_le : ε₂ ≤ ε / 2 := min_le_left _ _
      dsimp [q_hi] at hbar
      linarith
  obtain ⟨δ₁, hδ₁_pos, hlow⟩ := hlow_exists
  obtain ⟨δ₂, hδ₂_pos, hhigh⟩ := hhigh_exists
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun v hv hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hlow v hv (lt_of_lt_of_le hdist (min_le_left _ _))],
    by linarith [hhigh v hv (lt_of_lt_of_le hdist (min_le_right _ _))]⟩

/-- Continuity of `v ↦ p_{me}(v, π)` on `[π, 1)` (`Paper.tex:270`, `Fig. 3`, `Fig. 10`). -/
theorem continuousOn_pMe_v {n_c : ℕ} (hn : 2 ≤ n_c) {lamG pi : ℝ} (hlam : 0 < lamG)
    (hpi : pi < 1) :
    ContinuousOn (fun v ↦ pMe n_c lamG v pi) (Set.Ico pi 1) := by
  have hbar := continuousOn_barQ_v hn hlam hpi
  have harg : ContinuousOn (fun v ↦ -lamG * (1 - v) * (1 - barQ n_c lamG v pi)) (Set.Ico pi 1) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).continuousOn).mul
      (continuousOn_const.sub hbar)
  simp only [pMe_def]
  exact Real.continuous_exp.comp_continuousOn harg

/-- Continuity of `v ↦ p_{wm}(v)` on `[0, 1)` (`Paper.tex:270`, `Fig. 3`, `Fig. 10`). -/
theorem continuousOn_pWm_v {n_c : ℕ} (hn : 2 ≤ n_c) {lamG : ℝ} (hlam : 0 < lamG) :
    ContinuousOn (fun v ↦ pWm n_c lamG v) (Set.Ico 0 1) := by
  simpa [pWm_def] using continuousOn_barQ_v hn hlam zero_lt_one

/-- Existence of a switching vaccination coverage `v_s ∈ (v_{low}, v_{cr}(0))` where
`p_{me}(v_s, π) = p_{wm}(v_s)` (`Paper.tex:270, 274, 436, 441`, `Fig. 3`, `Fig. 10`). -/
theorem exists_switching_vaccination {n_c : ℕ} (hn : 2 ≤ n_c) {lamG pi v_low : ℝ}
    (hlam : 0 < lamG) (hpi0 : 0 < pi) (hpiv : pi ≤ v_low)
    (hv_lt : v_low < criticalVaccination n_c lamG 0)
    (hlow : pWm n_c lamG v_low < pMe n_c lamG v_low pi) :
    ∃ v_s ∈ Set.Ioo v_low (criticalVaccination n_c lamG 0),
      pMe n_c lamG v_s pi = pWm n_c lamG v_s := by
  set v_cr0 : ℝ := criticalVaccination n_c lamG 0
  have hv_cr0_lt : v_cr0 < 1 := criticalVaccination_lt_one hn hlam zero_lt_one
  have hpi1 : pi < 1 := lt_of_le_of_lt hpiv (lt_trans hv_lt hv_cr0_lt)
  have hv_cr_lt : v_cr0 < criticalVaccination n_c lamG pi :=
    criticalVaccination_zero_lt hn hlam hpi0 hpi1
  have hhigh : pMe n_c lamG v_cr0 pi < pWm n_c lamG v_cr0 :=
    pMe_lt_pWm_of_mem_Ico_criticalVaccination hn hlam hpi0 hpi1
      (le_of_lt (lt_of_le_of_lt hpiv hv_lt)) (le_refl v_cr0) hv_cr_lt
  have hsub_pi : Set.Icc v_low v_cr0 ⊆ Set.Ico pi 1 := fun x hx ↦
    ⟨le_trans hpiv hx.1, lt_of_le_of_lt hx.2 hv_cr0_lt⟩
  have hsub_0 : Set.Icc v_low v_cr0 ⊆ Set.Ico 0 1 := fun x hx ↦
    ⟨le_trans (le_of_lt (lt_of_lt_of_le hpi0 hpiv)) hx.1, lt_of_le_of_lt hx.2 hv_cr0_lt⟩
  have hcont : ContinuousOn (fun v ↦ pMe n_c lamG v pi - pWm n_c lamG v) (Set.Icc v_low v_cr0) :=
    ((continuousOn_pMe_v hn hlam hpi1).mono hsub_pi).sub
      ((continuousOn_pWm_v hn hlam).mono hsub_0)
  have hzero_mem : (0 : ℝ) ∈ Set.Icc
      (pMe n_c lamG v_cr0 pi - pWm n_c lamG v_cr0)
      (pMe n_c lamG v_low pi - pWm n_c lamG v_low) := ⟨by linarith, by linarith⟩
  obtain ⟨v_s, hv_s_mem, hv_s_eq⟩ := intermediate_value_Icc' (le_of_lt hv_lt) hcont hzero_mem
  have hv_s_ne_low : v_s ≠ v_low := fun h ↦ by
    rw [h] at hv_s_eq
    linarith
  have hv_s_ne_high : v_s ≠ v_cr0 := fun h ↦ by
    rw [h] at hv_s_eq
    linarith
  refine ⟨v_s, ⟨lt_of_le_of_ne hv_s_mem.1 (Ne.symm hv_s_ne_low),
    lt_of_le_of_ne hv_s_mem.2 hv_s_ne_high⟩, sub_eq_zero.mp hv_s_eq⟩

/-! ### 4. Converted parents (`Paper.tex:288–299`, `Fig. 5`) -/

/-- Total vaccination coverage `v = v_i + v_c` combining initial coverage `v_i` and converted
coverage `v_c ≤ 1 - v_i` (`Paper.tex:288, 296`). -/
@[expose, nolint defsWithUnderscore]
def convertedVaccination (v_i v_c : ℝ) : ℝ :=
  v_i + v_c

theorem convertedVaccination_def (v_i v_c : ℝ) :
    convertedVaccination v_i v_c = v_i + v_c := rfl

theorem convertedVaccination_le_one_iff (v_i v_c : ℝ) :
    convertedVaccination v_i v_c ≤ 1 ↔ v_c ≤ 1 - v_i := by
  rw [convertedVaccination]
  constructor <;> intro h <;> linarith

/-- Household reproduction number `R_{*,e}(v_i + v_c, π)` as a function of converted coverage `v_c`
(`Paper.tex:288, 294`, `Fig. 5` left). -/
@[expose, nolint defsWithUnderscore]
noncomputable def convertedHouseholdR0 (n_c : ℕ) (lamG pi v_i v_c : ℝ) : ℝ :=
  householdR0 n_c lamG (convertedVaccination v_i v_c) pi

theorem convertedHouseholdR0_def (n_c : ℕ) (lamG pi v_i v_c : ℝ) :
    convertedHouseholdR0 n_c lamG pi v_i v_c =
      householdR0 n_c lamG (convertedVaccination v_i v_c) pi := rfl

/-- Medically-exempt escape probability `p_{me}(v_i + v_c, π)` with converted parents
(`Paper.tex:295–297`, `Fig. 5` right). -/
@[expose, nolint defsWithUnderscore]
noncomputable def convertedPMe (n_c : ℕ) (lamG pi v_i v_c : ℝ) : ℝ :=
  pMe n_c lamG (convertedVaccination v_i v_c) pi

theorem convertedPMe_def (n_c : ℕ) (lamG pi v_i v_c : ℝ) :
    convertedPMe n_c lamG pi v_i v_c = pMe n_c lamG (convertedVaccination v_i v_c) pi := rfl

/-- No-mandate escape probability `p_{wm}(v_i + v_c)` at combined vaccination level `v_i + v_c`
(`Paper.tex:295–297`, `Fig. 5` right). -/
@[expose, nolint defsWithUnderscore]
noncomputable def convertedPWm (n_c : ℕ) (lamG v_i v_c : ℝ) : ℝ :=
  pWm n_c lamG (convertedVaccination v_i v_c)

theorem convertedPWm_def (n_c : ℕ) (lamG v_i v_c : ℝ) :
    convertedPWm n_c lamG v_i v_c = pWm n_c lamG (convertedVaccination v_i v_c) := rfl

/-- Critical converted vaccination fraction `v_c^* = v_{cr}(π) - v_i` solving
`R_{*,e}(v_i + v_c, π) = 1` (`Paper.tex:294`, red asterisk in `Fig. 5` left). -/
@[expose, nolint defsWithUnderscore]
noncomputable def criticalConversion (n_c : ℕ) (lamG pi v_i : ℝ) : ℝ :=
  criticalVaccination n_c lamG pi - v_i

theorem criticalConversion_def (n_c : ℕ) (lamG pi v_i : ℝ) :
    criticalConversion n_c lamG pi v_i = criticalVaccination n_c lamG pi - v_i := rfl

theorem convertedHouseholdR0_strictAnti_vc {n_c : ℕ} (hn : 1 ≤ n_c) {lamG : ℝ} (hlam : 0 < lamG)
    {pi v_i v_c₁ v_c₂ : ℝ} (hpi : pi < 1) (hvc₂ : v_c₂ ≤ 1 - v_i) (hlt : v_c₁ < v_c₂) :
    convertedHouseholdR0 n_c lamG pi v_i v_c₂ < convertedHouseholdR0 n_c lamG pi v_i v_c₁ :=
  householdR0_strictAnti_v hn hlam hpi
    ((convertedVaccination_le_one_iff v_i v_c₂).mpr hvc₂) (by simp [convertedVaccination, hlt])

theorem convertedHouseholdR0_criticalConversion {n_c : ℕ} (hn : 2 ≤ n_c) {lamG : ℝ}
    (hlam : 0 < lamG) {pi : ℝ} (hpi : pi < 1) (v_i : ℝ) :
    convertedHouseholdR0 n_c lamG pi v_i (criticalConversion n_c lamG pi v_i) = 1 := by
  have hid : convertedVaccination v_i (criticalConversion n_c lamG pi v_i) =
      criticalVaccination n_c lamG pi := by
    simp [convertedVaccination, criticalConversion]
  rw [convertedHouseholdR0, hid]
  exact householdR0_criticalVaccination hn hlam hpi

theorem convertedHouseholdR0_le_one_iff_ge_criticalConversion {n_c : ℕ} (hn : 2 ≤ n_c)
    {lamG : ℝ} (hlam : 0 < lamG) {pi v_i v_c : ℝ} (hpi : pi < 1) (hvc : v_c ≤ 1 - v_i) :
    convertedHouseholdR0 n_c lamG pi v_i v_c ≤ 1 ↔ criticalConversion n_c lamG pi v_i ≤ v_c := by
  rw [convertedHouseholdR0,
    householdR0_le_one_iff_ge_criticalVaccination hn hlam
      ((convertedVaccination_le_one_iff v_i v_c).mpr hvc) hpi,
    convertedVaccination, criticalConversion]
  constructor <;> intro h <;> linarith

/-! ### 5. Quantitative benchmarks for measles (`R_0 = 15`) and `R_0 = 6` (`Paper.tex:274, 441`) -/

private lemma exp_neg_le_inv_add_one {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ (t + 1)⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ (by linarith) (Real.add_one_le_exp t)

private lemma exp_le_inv_one_sub {s : ℝ} (hs : s < 1) :
    Real.exp s ≤ (1 - s)⁻¹ := by
  have h1 : Real.exp s = (Real.exp (-s))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [h1]
  exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-s)])

/-- Exact critical vaccination coverage without mandates for measles (`R_0 = 15`, `n_c = 25`,
`λ_G = 75 / 13`, `Paper.tex:274`): `v_{cr}(0) = 14 / 15` (`≈ 0.933`). -/
theorem criticalVaccination_measles_zero :
    criticalVaccination 25 (lambdaGOfR0 25 15) 0 = 14 / 15 := by
  have hsqrt : Real.sqrt ((1 - (0 : ℝ)) ^ 2 +
      4 * (1 - (0 : ℝ)) * (((25 : ℕ) : ℝ) - 1) / (75 / 13)) = 21 / 5 := by
    rw [show (1 - (0 : ℝ)) ^ 2 + 4 * (1 - (0 : ℝ)) * (((25 : ℕ) : ℝ) - 1) / (75 / 13) =
      (21 / 5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [criticalVaccination_def, lambdaGOfR0_measles_baseline, hsqrt]
  norm_num

/-- Bounds on the measles critical vaccination coverage with `π = 1 / 2` (`Paper.tex:274`,
`v_{cr}(1 / 2) ≈ 0.95`): `949 / 1000 < v_{cr}(1 / 2) < 95 / 100`. -/
theorem criticalVaccination_measles_half_bounds :
    949 / 1000 < criticalVaccination 25 (lambdaGOfR0 25 15) (1 / 2) ∧
    criticalVaccination 25 (lambdaGOfR0 25 15) (1 / 2) < 95 / 100 := by
  have hlt : 1 < householdR0 25 (lambdaGOfR0 25 15) (949 / 1000) (1 / 2) := by
    rw [householdR0_def, unvaccClassProb_def, lambdaGOfR0_measles_baseline]
    norm_num
  have hlt2 : householdR0 25 (lambdaGOfR0 25 15) (95 / 100) (1 / 2) < 1 := by
    rw [householdR0_def, unvaccClassProb_def, lambdaGOfR0_measles_baseline]
    norm_num
  have hlam : 0 < lambdaGOfR0 25 15 := lambdaGOfR0_pos (by decide) (by norm_num)
  refine ⟨(householdR0_gt_one_iff_lt_criticalVaccination (by decide) hlam (by norm_num)
      (by norm_num)).mp hlt,
    lt_of_le_of_ne ((householdR0_le_one_iff_ge_criticalVaccination (by decide) hlam
      (by norm_num) (by norm_num)).mp hlt2.le) fun heq ↦ ?_⟩
  have h1 := householdR0_criticalVaccination (n_c := 25) (by decide) hlam (pi := 1 / 2)
    (by norm_num)
  rw [heq] at h1
  linarith

/-- At `v = 0.93` for measles (`R_0 = 15`, `n_c = 25`), outbreaks can still occur without
mandates (`1 < R_{*,e}(0.93, 0)`), yet `π = 1 / 2` strictly reduces a medically exempt child's
escape probability (`p_{me}(0.93, 1 / 2) < p_{wm}(0.93)`, `Paper.tex:278`, `Fig. 4A`). -/
theorem measles_counterintuitive_at_ninetyThree :
    1 < householdR0 25 (lambdaGOfR0 25 15) (93 / 100) 0 ∧
    pMe 25 (lambdaGOfR0 25 15) (93 / 100) (1 / 2) <
      pWm 25 (lambdaGOfR0 25 15) (93 / 100) := by
  have hlam_eq : lambdaGOfR0 25 15 = 75 / 13 := lambdaGOfR0_measles_baseline
  have hlam : 0 < lambdaGOfR0 25 15 := by rw [hlam_eq]; norm_num
  have hR0 : 1 < householdR0 25 (lambdaGOfR0 25 15) (93 / 100) 0 := by
    rw [householdR0_def, unvaccClassProb_def, hlam_eq]
    norm_num
  refine ⟨hR0, ?_⟩
  have hpgf_me : gwPGF 25 (lambdaGOfR0 25 15) (93 / 100) (1 / 2) (9 / 20) ≤ 9 / 20 := by
    rw [gwPGF_def, unvaccClassProb_def, hlam_eq]
    set e : ℝ := Real.exp (-(75 / 13 : ℝ) * (1 - 93 / 100) * (1 - 9 / 20))
    have hexp_le : e ≤ 1040 / 1271 := by
      dsimp [e]
      rw [show -(75 / 13 : ℝ) * (1 - 93 / 100) * (1 - 9 / 20) = -(231 / 1040 : ℝ) by norm_num]
      exact (exp_neg_le_inv_add_one (by norm_num)).trans (by norm_num)
    have he_pos : 0 < e := Real.exp_pos _
    have hbase_eq : 1 - (1 - (93 / 100 : ℝ)) / (1 - 1 / 2) +
        (1 - (93 / 100 : ℝ)) / (1 - 1 / 2) * e = (43 / 50 : ℝ) + (7 / 50) * e := by ring
    rw [hbase_eq]
    have hbase_nonneg : 0 ≤ (43 / 50 : ℝ) + (7 / 50) * e := by positivity
    have hbase_le : (43 / 50 : ℝ) + (7 / 50) * e ≤ 61933 / 63550 := by linarith
    have hpow_le : ((43 / 50 : ℝ) + (7 / 50) * e) ^ (25 - 1) ≤ (61933 / 63550 : ℝ) ^ 24 :=
      pow_le_pow_left₀ hbase_nonneg hbase_le 24
    have hprod : ((43 / 50 : ℝ) + (7 / 50) * e) ^ (25 - 1) * e ≤
        (61933 / 63550 : ℝ) ^ 24 * (1040 / 1271) :=
      mul_le_mul hpow_le hexp_le (le_of_lt he_pos) (by positivity)
    linarith [show (61933 / 63550 : ℝ) ^ 24 * (1040 / 1271) ≤ 9 / 20 by norm_num]
  have : IsProbabilityMeasure (gwOffspringMeasure 25 (lambdaGOfR0 25 15) (93 / 100) (1 / 2)) :=
    isProbabilityMeasure_gwOffspringMeasure (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hpgf_me' : TauCeti.Probability.pgf id
      (gwOffspringMeasure 25 (lambdaGOfR0 25 15) (93 / 100) (1 / 2)) (9 / 20) ≤ 9 / 20 := by
    rwa [pgf_gwOffspringMeasure (by decide) (le_of_lt hlam) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩]
  have hbarQ_le : barQ 25 (lambdaGOfR0 25 15) (93 / 100) (1 / 2) ≤ 9 / 20 :=
    ProbabilityTheory.gwExtinctionProb_le_of_pgf_le _ ⟨by norm_num, by norm_num⟩ hpgf_me'
  have hpme_lt : pMe 25 (lambdaGOfR0 25 15) (93 / 100) (1 / 2) < 1040 / 1270 := by
    rw [pMe_def, hlam_eq]
    have hbarQ_le' : barQ 25 (75 / 13) (93 / 100) (1 / 2) ≤ 9 / 20 := by
      rwa [← hlam_eq]
    have hexp_le : Real.exp (-(75 / 13 : ℝ) * (1 - 93 / 100) *
        (1 - barQ 25 (75 / 13) (93 / 100) (1 / 2))) ≤
        Real.exp (-(231 / 1040 : ℝ)) := by
      rw [Real.exp_le_exp]
      linarith
    have hexp_lt : Real.exp (-(231 / 1040 : ℝ)) < 1040 / 1270 :=
      (exp_neg_le_inv_add_one (by norm_num)).trans_lt (by norm_num)
    exact lt_of_le_of_lt hexp_le hexp_lt
  have hpgf_wm : (1040 / 1270 : ℝ) < gwPGF 25 (lambdaGOfR0 25 15) (93 / 100) 0 (1040 / 1270) := by
    rw [gwPGF_def, unvaccClassProb_zero_right, hlam_eq]
    have hexp_ge : 1 - (483 / 6604 : ℝ) ≤
        Real.exp (-(75 / 13 : ℝ) * (1 - 93 / 100) * (1 - 1040 / 1270)) := by
      have h1 := Real.add_one_le_exp (-(75 / 13 : ℝ) * (1 - 93 / 100) * (1 - 1040 / 1270))
      linarith
    have hbase_ge : 1 - (7 / 100 : ℝ) * (483 / 6604) ≤
        1 - (1 - (93 / 100 : ℝ)) + (1 - (93 / 100 : ℝ)) *
          Real.exp (-(75 / 13 : ℝ) * (1 - 93 / 100) * (1 - 1040 / 1270)) := by
      nlinarith
    have hpow_ge : (1 - (7 / 100 : ℝ) * (483 / 6604)) ^ 24 ≤
        (1 - (1 - (93 / 100 : ℝ)) + (1 - (93 / 100 : ℝ)) *
          Real.exp (-(75 / 13 : ℝ) * (1 - 93 / 100) * (1 - 1040 / 1270))) ^ (25 - 1) :=
      pow_le_pow_left₀ (by norm_num) hbase_ge 24
    have hprod : (1 - (7 / 100 : ℝ) * (483 / 6604)) ^ 24 * (1 - (483 / 6604 : ℝ)) ≤
        (1 - (1 - (93 / 100 : ℝ)) + (1 - (93 / 100 : ℝ)) *
          Real.exp (-(75 / 13 : ℝ) * (1 - 93 / 100) * (1 - 1040 / 1270))) ^ (25 - 1) *
          Real.exp (-(75 / 13 : ℝ) * (1 - 93 / 100) * (1 - 1040 / 1270)) :=
      mul_le_mul hpow_ge hexp_ge (by norm_num) (by positivity)
    linarith [show (1040 / 1270 : ℝ) <
      (1 - (7 / 100 : ℝ) * (483 / 6604)) ^ 24 * (1 - (483 / 6604 : ℝ)) by norm_num]
  have hpwm_gt : (1040 / 1270 : ℝ) < pWm 25 (lambdaGOfR0 25 15) (93 / 100) := by
    rw [pWm_def]
    exact lt_barQ_of_lt_gwPGF (by decide) hlam (by norm_num) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) hpgf_wm
  linarith

/-- At `v = 0.90` for measles (`R_0 = 15`, `n_c = 25`), local vaccine mandates are protective
(`p_{wm}(0.90) < p_{me}(0.90, π)`) for every `0 ≤ π ≤ 0.90` (`Paper.tex:279`, `Fig. 4B`). -/
theorem measles_protective_at_ninety {pi : ℝ} (_hpi0 : 0 ≤ pi) (hpiv : pi ≤ 9 / 10) :
    pWm 25 (lambdaGOfR0 25 15) (9 / 10) < pMe 25 (lambdaGOfR0 25 15) (9 / 10) pi := by
  have hlam_eq : lambdaGOfR0 25 15 = 75 / 13 := lambdaGOfR0_measles_baseline
  have hlam : 0 < lambdaGOfR0 25 15 := by rw [hlam_eq]; norm_num
  have hpgf_wm : gwPGF 25 (lambdaGOfR0 25 15) (9 / 10) 0 (2 / 5) ≤ 2 / 5 := by
    rw [gwPGF_def, unvaccClassProb_zero_right, hlam_eq]
    set e : ℝ := Real.exp (-(75 / 13 : ℝ) * (1 - 9 / 10) * (1 - 2 / 5))
    have hexp_le : e ≤ 26 / 35 := by
      dsimp [e]
      rw [show -(75 / 13 : ℝ) * (1 - 9 / 10) * (1 - 2 / 5) = -(9 / 26 : ℝ) by norm_num]
      exact (exp_neg_le_inv_add_one (by norm_num)).trans (by norm_num)
    have he_pos : 0 < e := Real.exp_pos _
    have hbase_eq : 1 - (1 - (9 / 10 : ℝ)) + (1 - (9 / 10 : ℝ)) * e =
        (9 / 10 : ℝ) + (1 / 10) * e := by ring
    rw [hbase_eq]
    have hbase_nonneg : 0 ≤ (9 / 10 : ℝ) + (1 / 10) * e := by positivity
    have hbase_le : (9 / 10 : ℝ) + (1 / 10) * e ≤ 341 / 350 := by linarith
    have hpow_le : ((9 / 10 : ℝ) + (1 / 10) * e) ^ (25 - 1) ≤ (341 / 350 : ℝ) ^ 24 :=
      pow_le_pow_left₀ hbase_nonneg hbase_le 24
    have hprod : ((9 / 10 : ℝ) + (1 / 10) * e) ^ (25 - 1) * e ≤
        (341 / 350 : ℝ) ^ 24 * (26 / 35) :=
      mul_le_mul hpow_le hexp_le (le_of_lt he_pos) (by positivity)
    linarith [show (341 / 350 : ℝ) ^ 24 * (26 / 35) ≤ 2 / 5 by norm_num]
  have : IsProbabilityMeasure (gwOffspringMeasure 25 (lambdaGOfR0 25 15) (9 / 10) 0) :=
    isProbabilityMeasure_gwOffspringMeasure (by decide) (by norm_num) zero_lt_one (by norm_num)
  have hpgf_wm' : TauCeti.Probability.pgf id
      (gwOffspringMeasure 25 (lambdaGOfR0 25 15) (9 / 10) 0) (2 / 5) ≤ 2 / 5 := by
    rwa [pgf_gwOffspringMeasure (by decide) (le_of_lt hlam) (by norm_num) zero_lt_one
      (by norm_num) ⟨by norm_num, by norm_num⟩]
  have hpwm_le : pWm 25 (lambdaGOfR0 25 15) (9 / 10) ≤ 2 / 5 :=
    ProbabilityTheory.gwExtinctionProb_le_of_pgf_le _ ⟨by norm_num, by norm_num⟩ hpgf_wm'
  have hpi1 : pi < 1 := lt_of_le_of_lt hpiv (by norm_num)
  have hexp_gt : (2 / 5 : ℝ) < Real.exp (-lambdaGOfR0 25 15 * (1 - 9 / 10)) := by
    rw [hlam_eq]
    have h1 := Real.add_one_le_exp (-(75 / 13 : ℝ) * (1 - 9 / 10))
    linarith
  have hpme_gt : Real.exp (-lambdaGOfR0 25 15 * (1 - 9 / 10)) <
      pMe 25 (lambdaGOfR0 25 15) (9 / 10) pi :=
    exp_neg_lt_pMe (by decide) hlam hpi1 hpiv (by norm_num)
  linarith

/-- Existence of the switching coverage `v_s ∈ (0.90, 14 / 15)` for measles (`R_0 = 15`, `n_c = 25`,
`π = 1 / 2`, `Paper.tex:270, 274`, `Fig. 3`, where `v_s ≈ 0.925`). -/
theorem exists_switching_vaccination_measles :
    ∃ v_s ∈ Set.Ioo (9 / 10 : ℝ) (14 / 15),
      pMe 25 (lambdaGOfR0 25 15) v_s (1 / 2) = pWm 25 (lambdaGOfR0 25 15) v_s := by
  have hlam : 0 < lambdaGOfR0 25 15 := lambdaGOfR0_pos (by decide) (by norm_num)
  rw [← criticalVaccination_measles_zero]
  refine exists_switching_vaccination (by decide) hlam (by norm_num) (by norm_num) ?_
    (measles_protective_at_ninety (by norm_num) (by norm_num))
  rw [criticalVaccination_measles_zero]
  norm_num

/-- Global infection rate calibration for `R_0 = 6` and `n_c = 25` (`Paper.tex:433`, Appendix C):
`λ_G = 36 / 30 = 6 / 5`. -/
theorem lambdaGOfR0_lowerR0_baseline :
    lambdaGOfR0 25 6 = 6 / 5 := by
  norm_num [lambdaGOfR0_def]

/-- Exact critical vaccination coverage without mandates for `R_0 = 6` and `n_c = 25`
(`Paper.tex:441`, `Fig. 10`): `v_{cr}(0) = 5 / 6` (`≈ 0.83`). -/
theorem criticalVaccination_lowerR0_zero :
    criticalVaccination 25 (lambdaGOfR0 25 6) 0 = 5 / 6 := by
  have hsqrt : Real.sqrt ((1 - (0 : ℝ)) ^ 2 +
      4 * (1 - (0 : ℝ)) * (((25 : ℕ) : ℝ) - 1) / (6 / 5)) = 9 := by
    rw [show (1 - (0 : ℝ)) ^ 2 + 4 * (1 - (0 : ℝ)) * (((25 : ℕ) : ℝ) - 1) / (6 / 5) =
      (9 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [criticalVaccination_def, lambdaGOfR0_lowerR0_baseline, hsqrt]
  norm_num

/-- Bounds on the `R_0 = 6` critical vaccination coverage with `π = 1 / 2` (`Paper.tex:441`,
`v_{cr}(1 / 2) ≈ 0.88`): `878 / 1000 < v_{cr}(1 / 2) < 879 / 1000`. -/
theorem criticalVaccination_lowerR0_half_bounds :
    878 / 1000 < criticalVaccination 25 (lambdaGOfR0 25 6) (1 / 2) ∧
    criticalVaccination 25 (lambdaGOfR0 25 6) (1 / 2) < 879 / 1000 := by
  have hlt : 1 < householdR0 25 (lambdaGOfR0 25 6) (878 / 1000) (1 / 2) := by
    rw [householdR0_def, unvaccClassProb_def, lambdaGOfR0_lowerR0_baseline]
    norm_num
  have hlt2 : householdR0 25 (lambdaGOfR0 25 6) (879 / 1000) (1 / 2) < 1 := by
    rw [householdR0_def, unvaccClassProb_def, lambdaGOfR0_lowerR0_baseline]
    norm_num
  have hlam : 0 < lambdaGOfR0 25 6 := lambdaGOfR0_pos (by decide) (by norm_num)
  refine ⟨(householdR0_gt_one_iff_lt_criticalVaccination (by decide) hlam (by norm_num)
      (by norm_num)).mp hlt,
    lt_of_le_of_ne ((householdR0_le_one_iff_ge_criticalVaccination (by decide) hlam
      (by norm_num) (by norm_num)).mp hlt2.le) fun heq ↦ ?_⟩
  have h1 := householdR0_criticalVaccination (n_c := 25) (by decide) hlam (pi := 1 / 2)
    (by norm_num)
  rw [heq] at h1
  linarith

/-- At `v = 0.83` for `R_0 = 6` (`n_c = 25`), `1 < R_{*,e}(0.83, 0)` yet
`p_{me}(0.83, 1 / 2) < p_{wm}(0.83)` (`Paper.tex:449`, `Fig. 11A`). -/
theorem lowerR0_counterintuitive_at_eightyThree :
    1 < householdR0 25 (lambdaGOfR0 25 6) (83 / 100) 0 ∧
    pMe 25 (lambdaGOfR0 25 6) (83 / 100) (1 / 2) <
      pWm 25 (lambdaGOfR0 25 6) (83 / 100) := by
  have hlam_eq : lambdaGOfR0 25 6 = 6 / 5 := lambdaGOfR0_lowerR0_baseline
  have hlam : 0 < lambdaGOfR0 25 6 := by rw [hlam_eq]; norm_num
  have hR0 : 1 < householdR0 25 (lambdaGOfR0 25 6) (83 / 100) 0 := by
    rw [householdR0_def, unvaccClassProb_def, hlam_eq]
    norm_num
  refine ⟨hR0, ?_⟩
  have hpgf_me : gwPGF 25 (lambdaGOfR0 25 6) (83 / 100) (1 / 2) (1 / 2) ≤ 1 / 2 := by
    rw [gwPGF_def, unvaccClassProb_def, hlam_eq]
    set e : ℝ := Real.exp (-(6 / 5 : ℝ) * (1 - 83 / 100) * (1 - 1 / 2))
    have hexp_le : e ≤ 500 / 551 := by
      dsimp [e]
      rw [show -(6 / 5 : ℝ) * (1 - 83 / 100) * (1 - 1 / 2) = -(51 / 500 : ℝ) by norm_num]
      exact (exp_neg_le_inv_add_one (by norm_num)).trans (by norm_num)
    have he_pos : 0 < e := Real.exp_pos _
    have hbase_eq : 1 - (1 - (83 / 100 : ℝ)) / (1 - 1 / 2) +
        (1 - (83 / 100 : ℝ)) / (1 - 1 / 2) * e = (33 / 50 : ℝ) + (17 / 50) * e := by ring
    rw [hbase_eq]
    have hbase_nonneg : 0 ≤ (33 / 50 : ℝ) + (17 / 50) * e := by positivity
    have hbase_le : (33 / 50 : ℝ) + (17 / 50) * e ≤ 53366 / 55100 := by linarith
    have hpow_le : ((33 / 50 : ℝ) + (17 / 50) * e) ^ (25 - 1) ≤ (53366 / 55100 : ℝ) ^ 24 :=
      pow_le_pow_left₀ hbase_nonneg hbase_le 24
    have hprod : ((33 / 50 : ℝ) + (17 / 50) * e) ^ (25 - 1) * e ≤
        (53366 / 55100 : ℝ) ^ 24 * (500 / 551) :=
      mul_le_mul hpow_le hexp_le (le_of_lt he_pos) (by positivity)
    linarith [show (53366 / 55100 : ℝ) ^ 24 * (500 / 551) ≤ 1 / 2 by norm_num]
  have : IsProbabilityMeasure (gwOffspringMeasure 25 (lambdaGOfR0 25 6) (83 / 100) (1 / 2)) :=
    isProbabilityMeasure_gwOffspringMeasure (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hpgf_me' : TauCeti.Probability.pgf id
      (gwOffspringMeasure 25 (lambdaGOfR0 25 6) (83 / 100) (1 / 2)) (1 / 2) ≤ 1 / 2 := by
    rwa [pgf_gwOffspringMeasure (by decide) (le_of_lt hlam) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩]
  have hbarQ_le : barQ 25 (lambdaGOfR0 25 6) (83 / 100) (1 / 2) ≤ 1 / 2 :=
    ProbabilityTheory.gwExtinctionProb_le_of_pgf_le _ ⟨by norm_num, by norm_num⟩ hpgf_me'
  have hpme_lt : pMe 25 (lambdaGOfR0 25 6) (83 / 100) (1 / 2) < 91 / 100 := by
    rw [pMe_def, hlam_eq]
    have hbarQ_le' : barQ 25 (6 / 5) (83 / 100) (1 / 2) ≤ 1 / 2 := by
      rwa [← hlam_eq]
    have hexp_le : Real.exp (-(6 / 5 : ℝ) * (1 - 83 / 100) *
        (1 - barQ 25 (6 / 5) (83 / 100) (1 / 2))) ≤
        Real.exp (-(51 / 500 : ℝ)) := by
      rw [Real.exp_le_exp]
      linarith
    have hexp_lt : Real.exp (-(51 / 500 : ℝ)) < 91 / 100 :=
      (exp_neg_le_inv_add_one (by norm_num)).trans_lt (by norm_num)
    exact lt_of_le_of_lt hexp_le hexp_lt
  have hpgf_wm : (91 / 100 : ℝ) < gwPGF 25 (lambdaGOfR0 25 6) (83 / 100) 0 (91 / 100) := by
    rw [gwPGF_def, unvaccClassProb_zero_right, hlam_eq]
    have hexp_ge : 1 - (459 / 25000 : ℝ) ≤
        Real.exp (-(6 / 5 : ℝ) * (1 - 83 / 100) * (1 - 91 / 100)) := by
      have h1 := Real.add_one_le_exp (-(6 / 5 : ℝ) * (1 - 83 / 100) * (1 - 91 / 100))
      linarith
    have hbase_ge : 1 - (17 / 100 : ℝ) * (459 / 25000) ≤
        1 - (1 - (83 / 100 : ℝ)) + (1 - (83 / 100 : ℝ)) *
          Real.exp (-(6 / 5 : ℝ) * (1 - 83 / 100) * (1 - 91 / 100)) := by
      nlinarith
    have hpow_ge : (1 - (17 / 100 : ℝ) * (459 / 25000)) ^ 24 ≤
        (1 - (1 - (83 / 100 : ℝ)) + (1 - (83 / 100 : ℝ)) *
          Real.exp (-(6 / 5 : ℝ) * (1 - 83 / 100) * (1 - 91 / 100))) ^ (25 - 1) :=
      pow_le_pow_left₀ (by norm_num) hbase_ge 24
    have hprod : (1 - (17 / 100 : ℝ) * (459 / 25000)) ^ 24 * (1 - (459 / 25000 : ℝ)) ≤
        (1 - (1 - (83 / 100 : ℝ)) + (1 - (83 / 100 : ℝ)) *
          Real.exp (-(6 / 5 : ℝ) * (1 - 83 / 100) * (1 - 91 / 100))) ^ (25 - 1) *
          Real.exp (-(6 / 5 : ℝ) * (1 - 83 / 100) * (1 - 91 / 100)) :=
      mul_le_mul hpow_ge hexp_ge (by norm_num) (by positivity)
    linarith [show (91 / 100 : ℝ) <
      (1 - (17 / 100 : ℝ) * (459 / 25000)) ^ 24 * (1 - (459 / 25000 : ℝ)) by norm_num]
  have hpwm_gt : (91 / 100 : ℝ) < pWm 25 (lambdaGOfR0 25 6) (83 / 100) := by
    rw [pWm_def]
    exact lt_barQ_of_lt_gwPGF (by decide) hlam (by norm_num) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) hpgf_wm
  linarith

/-- At `v = 0.80` for `R_0 = 6` (`n_c = 25`), local vaccine mandates are protective
(`p_{wm}(0.80) < p_{me}(0.80, π)`) for every `0 ≤ π ≤ 0.80` (`Paper.tex:449`, `Fig. 11B`). -/
theorem lowerR0_protective_at_eighty {pi : ℝ} (_hpi0 : 0 ≤ pi) (hpiv : pi ≤ 4 / 5) :
    pWm 25 (lambdaGOfR0 25 6) (4 / 5) < pMe 25 (lambdaGOfR0 25 6) (4 / 5) pi := by
  have hlam_eq : lambdaGOfR0 25 6 = 6 / 5 := lambdaGOfR0_lowerR0_baseline
  have hlam : 0 < lambdaGOfR0 25 6 := by rw [hlam_eq]; norm_num
  have hpgf_wm : gwPGF 25 (lambdaGOfR0 25 6) (4 / 5) 0 (7 / 10) ≤ 7 / 10 := by
    rw [gwPGF_def, unvaccClassProb_zero_right, hlam_eq]
    set e : ℝ := Real.exp (-(6 / 5 : ℝ) * (1 - 4 / 5) * (1 - 7 / 10))
    have hexp_le : e ≤ 125 / 134 := by
      dsimp [e]
      rw [show -(6 / 5 : ℝ) * (1 - 4 / 5) * (1 - 7 / 10) = -(9 / 125 : ℝ) by norm_num]
      exact (exp_neg_le_inv_add_one (by norm_num)).trans (by norm_num)
    have he_pos : 0 < e := Real.exp_pos _
    have hbase_eq : 1 - (1 - (4 / 5 : ℝ)) + (1 - (4 / 5 : ℝ)) * e =
        (4 / 5 : ℝ) + (1 / 5) * e := by ring
    rw [hbase_eq]
    have hbase_nonneg : 0 ≤ (4 / 5 : ℝ) + (1 / 5) * e := by positivity
    have hbase_le : (4 / 5 : ℝ) + (1 / 5) * e ≤ 661 / 670 := by linarith
    have hpow_le : ((4 / 5 : ℝ) + (1 / 5) * e) ^ (25 - 1) ≤ (661 / 670 : ℝ) ^ 24 :=
      pow_le_pow_left₀ hbase_nonneg hbase_le 24
    have hprod : ((4 / 5 : ℝ) + (1 / 5) * e) ^ (25 - 1) * e ≤
        (661 / 670 : ℝ) ^ 24 * (125 / 134) :=
      mul_le_mul hpow_le hexp_le (le_of_lt he_pos) (by positivity)
    linarith [show (661 / 670 : ℝ) ^ 24 * (125 / 134) ≤ 7 / 10 by norm_num]
  have : IsProbabilityMeasure (gwOffspringMeasure 25 (lambdaGOfR0 25 6) (4 / 5) 0) :=
    isProbabilityMeasure_gwOffspringMeasure (by decide) (by norm_num) zero_lt_one (by norm_num)
  have hpgf_wm' : TauCeti.Probability.pgf id
      (gwOffspringMeasure 25 (lambdaGOfR0 25 6) (4 / 5) 0) (7 / 10) ≤ 7 / 10 := by
    rwa [pgf_gwOffspringMeasure (by decide) (le_of_lt hlam) (by norm_num) zero_lt_one
      (by norm_num) ⟨by norm_num, by norm_num⟩]
  have hpwm_le : pWm 25 (lambdaGOfR0 25 6) (4 / 5) ≤ 7 / 10 :=
    ProbabilityTheory.gwExtinctionProb_le_of_pgf_le _ ⟨by norm_num, by norm_num⟩ hpgf_wm'
  have hpi1 : pi < 1 := lt_of_le_of_lt hpiv (by norm_num)
  have hexp_gt : (7 / 10 : ℝ) < Real.exp (-lambdaGOfR0 25 6 * (1 - 4 / 5)) := by
    rw [hlam_eq]
    have h1 := Real.add_one_le_exp (-(6 / 5 : ℝ) * (1 - 4 / 5))
    linarith
  have hpme_gt : Real.exp (-lambdaGOfR0 25 6 * (1 - 4 / 5)) <
      pMe 25 (lambdaGOfR0 25 6) (4 / 5) pi :=
    exp_neg_lt_pMe (by decide) hlam hpi1 hpiv (by norm_num)
  linarith

/-- Existence of the switching coverage `v_s ∈ (0.80, 5 / 6)` for `R_0 = 6`, `n_c = 25`,
`π = 1 / 2` (`Paper.tex:436, 441`, `Fig. 10`, where `v_s ≈ 0.82`). -/
theorem exists_switching_vaccination_lowerR0 :
    ∃ v_s ∈ Set.Ioo (4 / 5 : ℝ) (5 / 6),
      pMe 25 (lambdaGOfR0 25 6) v_s (1 / 2) = pWm 25 (lambdaGOfR0 25 6) v_s := by
  have hlam : 0 < lambdaGOfR0 25 6 := lambdaGOfR0_pos (by decide) (by norm_num)
  rw [← criticalVaccination_lowerR0_zero]
  refine exists_switching_vaccination (by decide) hlam (by norm_num) (by norm_num) ?_
    (lowerR0_protective_at_eighty (by norm_num) (by norm_num))
  rw [criticalVaccination_lowerR0_zero]
  norm_num

end Papers.arxiv_2403_18859
