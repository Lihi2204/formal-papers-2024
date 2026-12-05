module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Brown, Greg Droge, Jacob Gunther,
   "A Position Allocation Approach to the Scheduling of Battery-Electric Bus Charging",
   arXiv:2405.11365 (v1), https://arxiv.org/abs/2405.11365v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11365.BatteryDynamics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Qin-Modified Threshold Heuristic and Comparative SOC Safety Analysis

Formalization of the Qin-Modified threshold-based heuristic scheduling strategy from Section 4.1
(`\label{beb-scenario}` lines 563–574) and its SOC safety comparison against the BEB Charging
MILP from Section 4.2 (`\label{results}` lines 603–612) of Alexander Brown, Greg Droge, and Jacob
Gunther, "A Position Allocation Approach to the Scheduling of Battery-Electric Bus Charging"
(`arXiv:2405.11365v1`).

## Main declarations

- **Threshold parameters and charger-selection rule**: `QinChargerChoice`,
  `qinLowThreshold`, `qinMedThreshold`, `qinHighThreshold`, `qinModifiedPolicy`,
  `qinModifiedPolicy_def`.
- **Charge-duration rule**: `qinModifiedDuration`, `qinModifiedDuration_def`.
- **Regime and upper-SOC guarantees**: `qinModifiedPolicy_above_high_eq_idle`,
  `qinModifiedPolicy_above_med_ne_fast`, `qinModifiedPolicy_le_low_of_fast`,
  `qinModifiedPolicy_le_med_of_slow`, `qinModifiedDuration_nonneg`,
  `qinModifiedDuration_le_dwell`, `qinModifiedDuration_post_soc_le`.
- **Lack of minimum-SOC guarantee vs. BEB Charging MILP feasibility**:
  `qinModified_lacks_soc_guarantee_while_milp_feasible`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.11365v1`):

- `\label{beb-scenario}` (lines 563–574): three SOC thresholds (`85%`, `90%`, `95%`), charger
  priority rule `qinModifiedPolicy`, and dwell/95%-cap duration rule `qinModifiedDuration`.
- `\label{results}` (lines 603–612): upper-SOC cap preservation
  `qinModifiedDuration_post_soc_le` and comparative counterexample
  `qinModified_lacks_soc_guarantee_while_milp_feasible` demonstrating that myopic threshold
  decisions can drop bus SOC to `0` kWh (violating both $\nu_b \kappa_b$ and $\beta_b \kappa_b$)
  on a well-posed fleet where `IsBEBChargingFeasible` admits a valid schedule.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_11365

open Optimization PaperLib.Optimization

/-! ### 1. Qin-Modified threshold constants, charger choice, and charge duration -/

section QinPolicy

/-- Charger-type assignment produced by the Qin-Modified threshold heuristic for a station visit:
`fast` charger, `slow` charger, or `idle` (no charging queue). -/
inductive QinChargerChoice where
  | fast
  | slow
  | idle
  deriving DecidableEq, Repr

/-- Low SOC threshold (`85%`) of the Qin-Modified strategy (`\label{beb-scenario}` line 567). -/
def qinLowThreshold : ℝ := 0.85

/-- Medium SOC threshold (`90%`) of the Qin-Modified strategy (`\label{beb-scenario}` line 567). -/
def qinMedThreshold : ℝ := 0.90

/-- High SOC threshold (`95%`) of the Qin-Modified strategy (`\label{beb-scenario}` line 568). -/
def qinHighThreshold : ℝ := 0.95

/-- Qin-Modified charger-selection rule as a function of arrival SOC ratio `socRatio = η_i / κ_b`
and charger availability booleans `fastAvail` and `slowAvail`:
- `socRatio ≤ 0.85`: prioritize `fast`, fallback to `slow`, else `idle`;
- `0.85 < socRatio ≤ 0.90`: prioritize `slow`, fallback to `fast`, else `idle`;
- `0.90 < socRatio ≤ 0.95`: use `slow` if available, else `idle`;
- `socRatio > 0.95`: `idle` (not placed in a charging queue). -/
noncomputable def qinModifiedPolicy (socRatio : ℝ)
    (fastAvail slowAvail : Bool) : QinChargerChoice :=
  if socRatio ≤ qinLowThreshold then
    if fastAvail then .fast else if slowAvail then .slow else .idle
  else if socRatio ≤ qinMedThreshold then
    if slowAvail then .slow else if fastAvail then .fast else .idle
  else if socRatio ≤ qinHighThreshold then
    if slowAvail then .slow else .idle
  else
    .idle

lemma qinModifiedPolicy_def (socRatio : ℝ) (fastAvail slowAvail : Bool) :
    qinModifiedPolicy socRatio fastAvail slowAvail =
      if socRatio ≤ qinLowThreshold then
        if fastAvail then .fast else if slowAvail then .slow else .idle
      else if socRatio ≤ qinMedThreshold then
        if slowAvail then .slow else if fastAvail then .fast else .idle
      else if socRatio ≤ qinHighThreshold then
        if slowAvail then .slow else .idle
      else
        .idle := rfl

/-- Qin-Modified charge duration rule (`\label{beb-scenario}` lines 572–574): once assigned to a
charger of rate `rate > 0`, the bus remains on the charger for its station dwell time
`departTime - arrTime` or until reaching the `95%` (`qinHighThreshold`) SOC cap, whichever comes
first. -/
noncomputable def qinModifiedDuration (arrTime departTime eta cap rate : ℝ) : ℝ :=
  min (departTime - arrTime) (max 0 (qinHighThreshold * cap - eta) / rate)

lemma qinModifiedDuration_def (arrTime departTime eta cap rate : ℝ) :
    qinModifiedDuration arrTime departTime eta cap rate =
      min (departTime - arrTime) (max 0 (qinHighThreshold * cap - eta) / rate) := rfl

end QinPolicy

/-! ### 2. Structural properties of the Qin-Modified policy -/

section QinProperties

/-- Above the high threshold (`socRatio > 0.95`), `qinModifiedPolicy` never assigns a charger. -/
theorem qinModifiedPolicy_above_high_eq_idle {socRatio : ℝ} (h : qinHighThreshold < socRatio)
    (fastAvail slowAvail : Bool) :
    qinModifiedPolicy socRatio fastAvail slowAvail = .idle := by
  have h1 : ¬ socRatio ≤ qinLowThreshold := by
    have : qinLowThreshold < qinHighThreshold := by norm_num [qinLowThreshold, qinHighThreshold]
    linarith
  have h2 : ¬ socRatio ≤ qinMedThreshold := by
    have : qinMedThreshold < qinHighThreshold := by norm_num [qinMedThreshold, qinHighThreshold]
    linarith
  have h3 : ¬ socRatio ≤ qinHighThreshold := not_le_of_gt h
  rw [qinModifiedPolicy_def, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- Above the medium threshold (`socRatio > 0.90`), `qinModifiedPolicy` never assigns a fast
charger. -/
theorem qinModifiedPolicy_above_med_ne_fast {socRatio : ℝ} (h : qinMedThreshold < socRatio)
    (fastAvail slowAvail : Bool) :
    qinModifiedPolicy socRatio fastAvail slowAvail ≠ .fast := by
  have h1 : ¬ socRatio ≤ qinLowThreshold := by
    have : qinLowThreshold < qinMedThreshold := by norm_num [qinLowThreshold, qinMedThreshold]
    linarith
  have h2 : ¬ socRatio ≤ qinMedThreshold := not_le_of_gt h
  rw [qinModifiedPolicy_def, ite_eq_right h1, ite_eq_right h2]
  split_ifs <;> decide

/-- Whenever `qinModifiedPolicy` selects `.fast`, the arrival SOC ratio is at most `0.90`
(`qinMedThreshold`). -/
theorem qinModifiedPolicy_le_med_of_fast {socRatio : ℝ} {fastAvail slowAvail : Bool}
    (h : qinModifiedPolicy socRatio fastAvail slowAvail = .fast) :
    socRatio ≤ qinMedThreshold := by
  by_contra hgt
  push Not at hgt
  exact qinModifiedPolicy_above_med_ne_fast hgt fastAvail slowAvail h

/-- Whenever `qinModifiedPolicy` selects `.slow`, the arrival SOC ratio is at most `0.95`
(`qinHighThreshold`). -/
theorem qinModifiedPolicy_le_high_of_slow {socRatio : ℝ} {fastAvail slowAvail : Bool}
    (h : qinModifiedPolicy socRatio fastAvail slowAvail = .slow) :
    socRatio ≤ qinHighThreshold := by
  by_contra hgt
  push Not at hgt
  rw [qinModifiedPolicy_above_high_eq_idle hgt] at h
  cases h

/-- Nonnegativity of `qinModifiedDuration`: whenever `arrTime ≤ departTime` and `0 < rate`,
`0 ≤ qinModifiedDuration arrTime departTime eta cap rate`. -/
theorem qinModifiedDuration_nonneg {arrTime departTime eta cap rate : ℝ}
    (hdwell : arrTime ≤ departTime) (hrate : 0 < rate) :
    0 ≤ qinModifiedDuration arrTime departTime eta cap rate := by
  rw [qinModifiedDuration_def]
  exact le_min (sub_nonneg.mpr hdwell) (div_nonneg (le_max_left 0 _) hrate.le)

/-- Dwell-time upper bound:
`qinModifiedDuration arrTime departTime eta cap rate ≤ departTime - arrTime`. -/
theorem qinModifiedDuration_le_dwell (arrTime departTime eta cap rate : ℝ) :
    qinModifiedDuration arrTime departTime eta cap rate ≤ departTime - arrTime := by
  rw [qinModifiedDuration_def]
  exact min_le_left _ _

/-- Upper-SOC safety of `qinModifiedDuration`: for `0 < rate`, charging for
`s = qinModifiedDuration arrTime departTime eta cap rate` yields post-charge SOC
`eta + s * rate ≤ max eta (0.95 * cap)`. -/
theorem qinModifiedDuration_post_soc_le {arrTime departTime eta cap rate : ℝ}
    (hrate : 0 < rate) :
    eta + qinModifiedDuration arrTime departTime eta cap rate * rate ≤
      max eta (qinHighThreshold * cap) := by
  rw [qinModifiedDuration_def]
  have hmin : min (departTime - arrTime) (max 0 (qinHighThreshold * cap - eta) / rate) ≤
      max 0 (qinHighThreshold * cap - eta) / rate := min_le_right _ _
  have hmul : min (departTime - arrTime) (max 0 (qinHighThreshold * cap - eta) / rate) * rate ≤
      (max 0 (qinHighThreshold * cap - eta) / rate) * rate :=
    mul_le_mul_of_nonneg_right hmin hrate.le
  rw [div_mul_cancel₀ _ hrate.ne'] at hmul
  rcases le_total eta (qinHighThreshold * cap) with hcap | hcap
  · have hmax : max 0 (qinHighThreshold * cap - eta) = qinHighThreshold * cap - eta :=
      max_eq_right (sub_nonneg.mpr hcap)
    exact le_trans (by linarith) (le_max_right eta (qinHighThreshold * cap))
  · have hmax : max 0 (qinHighThreshold * cap - eta) = 0 :=
      max_eq_left (sub_nonpos.mpr hcap)
    exact le_trans (by linarith) (le_max_left eta (qinHighThreshold * cap))

end QinProperties

/-! ### 3. Comparative counterexample: Qin-Modified SOC depletion vs. BEB MILP feasibility -/

section QinComparison

/-- Comparative theorem formalizing Section 4.2 (`\label{results}` lines 603–612):
there exists a well-posed single-bus, single-charger, three-visit BEB charging problem
(`capacity = 100` kWh, `initSocPct = 0.96`, `minSocPct = 0.20`, `finalSocPct = 0.70`,
first-route discharge `Δ_0 = 80` kWh) such that:
1. Because initial arrival SOC `96 / 100 = 0.96 > 0.95`, the myopic Qin-Modified rule assigns
   `qinModifiedPolicy = .idle`, yielding `0` kWh charge on visit `0` and driving the bus SOC at
   visit `1` to `96 - 80 = 16` kWh, strictly below the `20` kWh minimum threshold (`minSocPct`);
2. By contrast, `IsBEBChargingFeasible` admits a valid schedule that charges during visit `0`
   (`s_0 = 0.04` hr on the `100` kW charger, raising SOC to `100` kWh before the `80` kWh route and
   recharging `50` kWh on visit `1` to arrive at visit `2` with `70` kWh), maintaining
   `η_i ≥ 20` kWh at every visit and `η_2 ≥ 70` kWh at day's end. -/
theorem qinModified_lacks_soc_guarantee_while_milp_feasible :
    ∃ (P : BEBChargingProblem 1 1 3),
      P.IsWellPosed ∧
      qinModifiedPolicy (P.initSocPct 0) true true = .idle ∧
      P.initSocPct 0 * P.capacity 0 - P.routeDischarge 0 < P.minSocPct 0 * P.capacity 0 ∧
      ∃ (u d s v eta : Fin 3 → ℝ) (w g : Fin 3 → Fin 2 → ℝ) (σ ψ : Fin 3 → Fin 3 → ℝ),
        IsBEBChargingFeasible P u d s v eta w g σ ψ := by
  let P : BEBChargingProblem 1 1 3 := {
    busOf := fun _ ↦ 0
    nextVisit := fun i ↦
      if i.val = 0 then some ⟨1, by decide⟩
      else if i.val = 1 then some ⟨2, by decide⟩
      else none
    firstVisit := fun _ ↦ ⟨0, by decide⟩
    finalVisit := fun _ ↦ ⟨2, by decide⟩
    arrivalTime := fun i ↦ if i.val = 0 then 0 else if i.val = 1 then 4 else 7
    departDeadline := fun i ↦ if i.val = 0 then 1 else if i.val = 1 then 6 else 8
    horizon := 8
    capacity := fun _ ↦ 100
    initSocPct := fun _ ↦ 0.96
    finalSocPct := fun _ ↦ 0.70
    minSocPct := fun _ ↦ 0.20
    routeDischarge := fun i ↦ if i.val = 0 then 80 else 0
    chargeRate := fun q ↦ if q.val = 0 then 0 else 100
    assignCost := fun q ↦ if q.val = 0 then 0 else 1000
    usageCost := fun q ↦ if q.val = 0 then 0 else 100
    bigM := 8
  }
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · rw [BEBChargingProblem.isWellPosed_iff, FleetVisitStructure.isCoherentChain_iff]
    refine ⟨⟨by norm_num [P], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [P]
    · intro b; fin_cases b; simp [P]
    · intro i; fin_cases i <;> decide
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [P] at hij ⊢; norm_num
    · intro i₁ i₂ j h1 h2; fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> simp [P] at h1 h2 ⊢
    · intro j; fin_cases j
      · exact Or.inl (by decide)
      · exact Or.inr ⟨⟨0, by decide⟩, by decide⟩
      · exact Or.inr ⟨⟨1, by decide⟩, by decide⟩
    · refine ⟨fun i ↦ i.val, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp [P] at hij ⊢
    · intro b; norm_num [P]
    · intro b; norm_num [P]
    · intro q hq
      rw [isIdleQueue_iff] at hq
      fin_cases q <;> simp [P] at hq ⊢
    · intro q hq
      rw [isChargerQueue_iff] at hq
      fin_cases q <;> simp [P] at hq ⊢
    · norm_num [P]
  · exact qinModifiedPolicy_above_high_eq_idle (by norm_num [P, qinHighThreshold]) true true
  · norm_num [P]
  · let u : Fin 3 → ℝ := fun i ↦ if i.val = 0 then 0 else if i.val = 1 then 4 else 7
    let s : Fin 3 → ℝ := fun i ↦
      if i.val = 0 then (4 / 100 : ℝ) else if i.val = 1 then (50 / 100 : ℝ) else 0
    let d : Fin 3 → ℝ := fun i ↦ s i + u i
    let v : Fin 3 → ℝ := fun _ ↦ queueIndex (⟨1, by decide⟩ : Fin 2)
    let eta : Fin 3 → ℝ := fun i ↦ if i.val = 0 then 96 else if i.val = 1 then 20 else 70
    let w : Fin 3 → Fin 2 → ℝ := fun _ q ↦ if q = ⟨1, by decide⟩ then 1 else 0
    let g : Fin 3 → Fin 2 → ℝ := fun i q ↦ if q = ⟨1, by decide⟩ then s i else 0
    let σ : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if (i.val = 0 ∧ (j.val = 1 ∨ j.val = 2)) ∨ (i.val = 1 ∧ j.val = 2) then 1 else 0
    let ψ : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 0
    refine ⟨u, d, s, v, eta, w, g, σ, ψ, ?_⟩
    rw [isBEBChargingFeasible_iff, isUnitStripPackingBigM_iff]
    refine ⟨⟨fun i j ↦ ⟨isBinary_ite _, isBinary_zero⟩, fun i j hij ↦ ?_⟩,
      fun i q ↦ ⟨isBinary_ite _, ?_⟩,
      fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun b ↦ ?_, fun b ↦ ?_,
      fun i j hnext ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | norm_num [P, u, s, v, queueIndex_apply, σ, ψ]
    · fin_cases i <;> fin_cases q <;>
        norm_num [P, s, w, g, isNonnegBinProduct_iff]
    · fin_cases i <;> simp [w]
    · fin_cases i <;> simp [v, w, queueIndex_apply]
    · fin_cases i <;> simp [P, u, d, s] <;> norm_num
    · fin_cases b; simp [P, eta]; norm_num
    · fin_cases b; simp [P, eta]; norm_num
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hnext (by decide)
        | (simp [Fin.sum_univ_two, P, eta, g, s]; norm_num)
    · fin_cases i <;> simp [Fin.sum_univ_two, P, eta, g, s] <;> norm_num
    · fin_cases i <;> simp [Fin.sum_univ_two, P, eta, g, s] <;> norm_num

end QinComparison

end Papers.arxiv_2405_11365
