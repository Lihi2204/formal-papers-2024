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
(lines 563–574) and its SOC safety comparison against the BEB Charging MILP from Section 4.2
(lines 603–612) of Alexander Brown, Greg Droge, and Jacob Gunther, "A Position Allocation Approach
to the Scheduling of Battery-Electric Bus Charging" (`arXiv:2405.11365v1`).

## Main declarations

- **Threshold parameters and charger-selection rule**: `QinChargerChoice`,
  `qinLowThreshold`, `qinMedThreshold`, `qinHighThreshold`, `qinModifiedPolicy`,
  `qinModifiedPolicy_def`.
- **Charge-duration rule**: `qinModifiedDuration`, `qinModifiedDuration_def`.
- **Regime and upper-SOC guarantees**: `qinModifiedPolicy_above_high_eq_idle`,
  `qinModifiedPolicy_above_med_ne_fast`, `qinModifiedPolicy_le_med_of_fast`,
  `qinModifiedPolicy_le_high_of_slow`, `qinModifiedDuration_nonneg`,
  `qinModifiedDuration_le_dwell`, `qinModifiedDuration_post_soc_le`.
- **Multi-visit trajectory dynamics**: `IsQinModifiedTrajectory`,
  `isQinModifiedTrajectory_def`, `isQinModifiedTrajectory_iff`,
  `IsQinModifiedTrajectory.time_bounds`, `IsQinModifiedTrajectory.post_soc_le`,
  `IsQinModifiedTrajectory.charger_disjoint`.
- **Lack of minimum-SOC guarantee vs. BEB Charging MILP feasibility**:
  `qinModified_lacks_soc_guarantee_while_milp_feasible`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.11365v1`):

- Section 4.1 (lines 563–574): three SOC thresholds (`85%`, `90%`, `95%`), charger
  priority rule `qinModifiedPolicy`, and dwell/95%-cap duration rule `qinModifiedDuration`.
- Section 4.2 (lines 603–612): upper-SOC cap preservation
  `qinModifiedDuration_post_soc_le` / `IsQinModifiedTrajectory.post_soc_le`, multi-visit trajectory
  dynamics `IsQinModifiedTrajectory`, and comparative counterexample
  `qinModified_lacks_soc_guarantee_while_milp_feasible` demonstrating that myopic threshold
  decisions drop bus `0` SOC to `0` kWh (violating both $\nu_b \kappa_b$ and $\beta_b \kappa_b$)
  on a well-posed multi-bus fleet where `IsBEBChargingFeasible` admits a valid schedule.

## Formalization Notes

None.
-/

public section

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

/-- Low SOC threshold (`85%`) of the Qin-Modified strategy (Section 4.1, line 567). -/
@[expose] def qinLowThreshold : ℝ := 0.85

/-- Medium SOC threshold (`90%`) of the Qin-Modified strategy (Section 4.1, line 567). -/
@[expose] def qinMedThreshold : ℝ := 0.90

/-- High SOC threshold (`95%`) of the Qin-Modified strategy (Section 4.1, line 568). -/
@[expose] def qinHighThreshold : ℝ := 0.95

/-- Qin-Modified charger-selection rule as a function of arrival SOC ratio `socRatio = η_i / κ_b`
and charger availability booleans `fastAvail` and `slowAvail`:
- `socRatio ≤ 0.85`: prioritize `fast`, fallback to `slow`, else `idle`;
- `0.85 < socRatio ≤ 0.90`: prioritize `slow`, fallback to `fast`, else `idle`;
- `0.90 < socRatio ≤ 0.95`: use `slow` if available, else `idle`;
- `socRatio > 0.95`: `idle` (not placed in a charging queue). -/
@[expose] noncomputable def qinModifiedPolicy (socRatio : ℝ)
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

/-- Qin-Modified charge duration rule (Section 4.1, lines 572–574): once assigned to a
charger of rate `rate > 0`, the bus remains on the charger for its station dwell time
`departTime - arrTime` or until reaching the `95%` (`qinHighThreshold`) SOC cap, whichever comes
first. -/
@[expose] noncomputable def qinModifiedDuration (arrTime departTime eta cap rate : ℝ) : ℝ :=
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

/-! ### 3. Multi-visit Qin-Modified trajectory dynamics -/

section QinTrajectory

/-- Multi-visit Qin-Modified scheduling trajectory `(choice, qAssign, u, d, s, eta)` on a
`BEBChargingProblem nB nC nV` partitioned into fast-charger queues `isFast` and slow-charger
queues `isSlow`:
- At every visit `i`, charger-type availability `fastAvail` (resp. `slowAvail`) holds iff some
  fast (resp. slow) queue `q` is not occupied at `P.arrivalTime i` by any other visit `j ≠ i`
  (`P.arrivalTime i ∉ Set.Ico (u j) (d j)`).
- `choice i` equals `qinModifiedPolicy (eta i / P.capacity (P.busOf i)) fastAvail slowAvail`.
- Whenever `choice i = .fast` (resp. `.slow`), `qAssign i` is a free fast (resp. slow) queue at
  `P.arrivalTime i` and `s i` is `qinModifiedDuration` at rate `P.chargeRate (qAssign i)`;
  whenever `choice i = .idle`, `qAssign i` is an idle queue and `s i = 0`.
- Each visit starts charging at arrival (`u i = P.arrivalTime i`, `d i = u i + s i`), each bus
  starts the day at `eta (P.firstVisit b) = P.initSocPct b * P.capacity b`, and non-final visits
  propagate SOC via `eta j = eta i + s i * P.chargeRate (qAssign i) - P.routeDischarge i`. -/
@[expose] def IsQinModifiedTrajectory {nB nC nV : ℕ} (P : BEBChargingProblem nB nC nV)
    (isFast isSlow : Fin (nB + nC) → Prop)
    (choice : Fin nV → QinChargerChoice) (qAssign : Fin nV → Fin (nB + nC))
    (u d s eta : Fin nV → ℝ) : Prop :=
  (∀ i : Fin nV,
    ∃ fastAvail slowAvail : Bool,
      ((fastAvail = true) ↔ ∃ q : Fin (nB + nC), isFast q ∧
        ∀ j : Fin nV, j ≠ i → qAssign j = q → P.arrivalTime i ∉ Set.Ico (u j) (d j)) ∧
      ((slowAvail = true) ↔ ∃ q : Fin (nB + nC), isSlow q ∧
        ∀ j : Fin nV, j ≠ i → qAssign j = q → P.arrivalTime i ∉ Set.Ico (u j) (d j)) ∧
      choice i = qinModifiedPolicy (eta i / P.capacity (P.busOf i)) fastAvail slowAvail) ∧
  (∀ i : Fin nV,
    (choice i = .fast →
      isFast (qAssign i) ∧
      (∀ j : Fin nV, j ≠ i → qAssign j = qAssign i → P.arrivalTime i ∉ Set.Ico (u j) (d j)) ∧
      s i = qinModifiedDuration (P.arrivalTime i) (P.departDeadline i) (eta i)
        (P.capacity (P.busOf i)) (P.chargeRate (qAssign i))) ∧
    (choice i = .slow →
      isSlow (qAssign i) ∧
      (∀ j : Fin nV, j ≠ i → qAssign j = qAssign i → P.arrivalTime i ∉ Set.Ico (u j) (d j)) ∧
      s i = qinModifiedDuration (P.arrivalTime i) (P.departDeadline i) (eta i)
        (P.capacity (P.busOf i)) (P.chargeRate (qAssign i))) ∧
    (choice i = .idle → IsIdleQueue (qAssign i) ∧ s i = 0)) ∧
  (∀ i : Fin nV, u i = P.arrivalTime i ∧ d i = u i + s i) ∧
  (∀ b : Fin nB, eta (P.firstVisit b) = P.initSocPct b * P.capacity b) ∧
  (∀ i j : Fin nV, P.nextVisit i = some j →
    eta j = eta i + s i * P.chargeRate (qAssign i) - P.routeDischarge i)

lemma isQinModifiedTrajectory_def {nB nC nV : ℕ} (P : BEBChargingProblem nB nC nV)
    (isFast isSlow : Fin (nB + nC) → Prop)
    (choice : Fin nV → QinChargerChoice) (qAssign : Fin nV → Fin (nB + nC))
    (u d s eta : Fin nV → ℝ) :
    IsQinModifiedTrajectory P isFast isSlow choice qAssign u d s eta =
      ((∀ i : Fin nV,
        ∃ fastAvail slowAvail : Bool,
          ((fastAvail = true) ↔ ∃ q : Fin (nB + nC), isFast q ∧
            ∀ j : Fin nV, j ≠ i → qAssign j = q → P.arrivalTime i ∉ Set.Ico (u j) (d j)) ∧
          ((slowAvail = true) ↔ ∃ q : Fin (nB + nC), isSlow q ∧
            ∀ j : Fin nV, j ≠ i → qAssign j = q → P.arrivalTime i ∉ Set.Ico (u j) (d j)) ∧
          choice i = qinModifiedPolicy (eta i / P.capacity (P.busOf i)) fastAvail slowAvail) ∧
      (∀ i : Fin nV,
        (choice i = .fast →
          isFast (qAssign i) ∧
          (∀ j : Fin nV, j ≠ i → qAssign j = qAssign i → P.arrivalTime i ∉ Set.Ico (u j) (d j)) ∧
          s i = qinModifiedDuration (P.arrivalTime i) (P.departDeadline i) (eta i)
            (P.capacity (P.busOf i)) (P.chargeRate (qAssign i))) ∧
        (choice i = .slow →
          isSlow (qAssign i) ∧
          (∀ j : Fin nV, j ≠ i → qAssign j = qAssign i → P.arrivalTime i ∉ Set.Ico (u j) (d j)) ∧
          s i = qinModifiedDuration (P.arrivalTime i) (P.departDeadline i) (eta i)
            (P.capacity (P.busOf i)) (P.chargeRate (qAssign i))) ∧
        (choice i = .idle → IsIdleQueue (qAssign i) ∧ s i = 0)) ∧
      (∀ i : Fin nV, u i = P.arrivalTime i ∧ d i = u i + s i) ∧
      (∀ b : Fin nB, eta (P.firstVisit b) = P.initSocPct b * P.capacity b) ∧
      (∀ i j : Fin nV, P.nextVisit i = some j →
        eta j = eta i + s i * P.chargeRate (qAssign i) - P.routeDischarge i)) := rfl

lemma isQinModifiedTrajectory_iff {nB nC nV : ℕ} (P : BEBChargingProblem nB nC nV)
    (isFast isSlow : Fin (nB + nC) → Prop)
    (choice : Fin nV → QinChargerChoice) (qAssign : Fin nV → Fin (nB + nC))
    (u d s eta : Fin nV → ℝ) :
    IsQinModifiedTrajectory P isFast isSlow choice qAssign u d s eta ↔
      (∀ i : Fin nV,
        ∃ fastAvail slowAvail : Bool,
          ((fastAvail = true) ↔ ∃ q : Fin (nB + nC), isFast q ∧
            ∀ j : Fin nV, j ≠ i → qAssign j = q → P.arrivalTime i ∉ Set.Ico (u j) (d j)) ∧
          ((slowAvail = true) ↔ ∃ q : Fin (nB + nC), isSlow q ∧
            ∀ j : Fin nV, j ≠ i → qAssign j = q → P.arrivalTime i ∉ Set.Ico (u j) (d j)) ∧
          choice i = qinModifiedPolicy (eta i / P.capacity (P.busOf i)) fastAvail slowAvail) ∧
      (∀ i : Fin nV,
        (choice i = .fast →
          isFast (qAssign i) ∧
          (∀ j : Fin nV, j ≠ i → qAssign j = qAssign i → P.arrivalTime i ∉ Set.Ico (u j) (d j)) ∧
          s i = qinModifiedDuration (P.arrivalTime i) (P.departDeadline i) (eta i)
            (P.capacity (P.busOf i)) (P.chargeRate (qAssign i))) ∧
        (choice i = .slow →
          isSlow (qAssign i) ∧
          (∀ j : Fin nV, j ≠ i → qAssign j = qAssign i → P.arrivalTime i ∉ Set.Ico (u j) (d j)) ∧
          s i = qinModifiedDuration (P.arrivalTime i) (P.departDeadline i) (eta i)
            (P.capacity (P.busOf i)) (P.chargeRate (qAssign i))) ∧
        (choice i = .idle → IsIdleQueue (qAssign i) ∧ s i = 0)) ∧
      (∀ i : Fin nV, u i = P.arrivalTime i ∧ d i = u i + s i) ∧
      (∀ b : Fin nB, eta (P.firstVisit b) = P.initSocPct b * P.capacity b) ∧
      (∀ i j : Fin nV, P.nextVisit i = some j →
        eta j = eta i + s i * P.chargeRate (qAssign i) - P.routeDischarge i) := by rfl

/-- Temporal bounds along any Qin-Modified trajectory on a well-posed problem with strictly
positive fast and slow charger rates: `P.arrivalTime i ≤ u i ≤ d i ≤ P.departDeadline i`. -/
theorem IsQinModifiedTrajectory.time_bounds {nB nC nV : ℕ} {P : BEBChargingProblem nB nC nV}
    {isFast isSlow : Fin (nB + nC) → Prop} {choice : Fin nV → QinChargerChoice}
    {qAssign : Fin nV → Fin (nB + nC)} {u d s eta : Fin nV → ℝ}
    (hP : P.IsWellPosed) (hpos : ∀ q, isFast q ∨ isSlow q → 0 < P.chargeRate q)
    (htraj : IsQinModifiedTrajectory P isFast isSlow choice qAssign u d s eta)
    (i : Fin nV) :
    P.arrivalTime i ≤ u i ∧ u i ≤ d i ∧ d i ≤ P.departDeadline i := by
  have hdwell : P.arrivalTime i ≤ P.departDeadline i := (hP.1.2.1 i).2.1
  obtain ⟨hu, hd⟩ := htraj.2.2.1 i
  obtain ⟨hfast, hslow, hidle⟩ := htraj.2.1 i
  have hs0 : 0 ≤ s i := by
    cases hci : choice i with
    | fast =>
      obtain ⟨hf, _, hs⟩ := hfast hci
      rw [hs]
      exact qinModifiedDuration_nonneg hdwell (hpos (qAssign i) (Or.inl hf))
    | slow =>
      obtain ⟨hsl, _, hs⟩ := hslow hci
      rw [hs]
      exact qinModifiedDuration_nonneg hdwell (hpos (qAssign i) (Or.inr hsl))
    | idle =>
      rw [(hidle hci).2]
  have hsle : s i ≤ P.departDeadline i - P.arrivalTime i := by
    cases hci : choice i with
    | fast =>
      rw [(hfast hci).2.2]
      exact qinModifiedDuration_le_dwell _ _ _ _ _
    | slow =>
      rw [(hslow hci).2.2]
      exact qinModifiedDuration_le_dwell _ _ _ _ _
    | idle =>
      rw [(hidle hci).2]
      linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Upper-SOC cap preservation along any Qin-Modified trajectory: at every visit `i`,
post-charge SOC satisfies `eta i + s i * P.chargeRate (qAssign i) ≤ max (eta i) (0.95 * κ_b)`. -/
theorem IsQinModifiedTrajectory.post_soc_le {nB nC nV : ℕ} {P : BEBChargingProblem nB nC nV}
    {isFast isSlow : Fin (nB + nC) → Prop} {choice : Fin nV → QinChargerChoice}
    {qAssign : Fin nV → Fin (nB + nC)} {u d s eta : Fin nV → ℝ}
    (hP : P.IsWellPosed) (hpos : ∀ q, isFast q ∨ isSlow q → 0 < P.chargeRate q)
    (htraj : IsQinModifiedTrajectory P isFast isSlow choice qAssign u d s eta)
    (i : Fin nV) :
    eta i + s i * P.chargeRate (qAssign i) ≤
      max (eta i) (qinHighThreshold * P.capacity (P.busOf i)) := by
  obtain ⟨hfast, hslow, hidle⟩ := htraj.2.1 i
  cases hci : choice i with
  | fast =>
    obtain ⟨hf, _, hs⟩ := hfast hci
    rw [hs]
    exact qinModifiedDuration_post_soc_le (hpos (qAssign i) (Or.inl hf))
  | slow =>
    obtain ⟨hsl, _, hs⟩ := hslow hci
    rw [hs]
    exact qinModifiedDuration_post_soc_le (hpos (qAssign i) (Or.inr hsl))
  | idle =>
    obtain ⟨hq, hs⟩ := hidle hci
    rw [hs, hP.2.2.2.1 (qAssign i) hq, mul_zero, add_zero]
    exact le_max_left _ _

/-- Charger-queue non-overlap along any Qin-Modified trajectory: any two distinct non-idle visits
assigned to the same charger queue are temporally disjoint (`d i ≤ u j ∨ d j ≤ u i`). -/
theorem IsQinModifiedTrajectory.charger_disjoint {nB nC nV : ℕ}
    {P : BEBChargingProblem nB nC nV} {isFast isSlow : Fin (nB + nC) → Prop}
    {choice : Fin nV → QinChargerChoice} {qAssign : Fin nV → Fin (nB + nC)}
    {u d s eta : Fin nV → ℝ}
    (htraj : IsQinModifiedTrajectory P isFast isSlow choice qAssign u d s eta)
    {i j : Fin nV} (hij : i ≠ j) (hi : choice i ≠ .idle) (hj : choice j ≠ .idle)
    (hq : qAssign i = qAssign j) :
    d i ≤ u j ∨ d j ≤ u i := by
  have hfree : ∀ k m : Fin nV, k ≠ m → choice k ≠ .idle → qAssign m = qAssign k →
      P.arrivalTime k ∉ Set.Ico (u m) (d m) := by
    intro k m hkm hck hqk
    cases hck' : choice k with
    | fast => exact (htraj.2.1 k).1 hck' |>.2.1 m hkm.symm hqk
    | slow => exact (htraj.2.1 k).2.1 hck' |>.2.1 m hkm.symm hqk
    | idle => exact absurd hck' hck
  have hui := (htraj.2.2.1 i).1
  have huj := (htraj.2.2.1 j).1
  rcases le_total (u i) (u j) with hle | hle
  · left
    have hnot := hfree j i hij.symm hj hq
    rw [← huj, Set.mem_Ico, not_and_or, not_le, not_lt] at hnot
    rcases hnot with hlt | hge
    · exact absurd hle (not_le_of_gt hlt)
    · exact hge
  · right
    have hnot := hfree i j hij hi hq.symm
    rw [← hui, Set.mem_Ico, not_and_or, not_le, not_lt] at hnot
    rcases hnot with hlt | hge
    · exact absurd hle (not_le_of_gt hlt)
    · exact hge

end QinTrajectory

/-! ### 4. Comparative counterexample: Qin-Modified SOC depletion vs. BEB MILP feasibility -/

section QinComparison

private noncomputable def qinCounterexampleProblem : BEBChargingProblem 2 2 6 where
  busOf := fun i ↦ if i.val = 0 ∨ i.val = 3 ∨ i.val = 4 then 0 else 1
  nextVisit := fun i ↦
    if i.val = 0 then some ⟨3, by decide⟩
    else if i.val = 1 then some ⟨2, by decide⟩
    else if i.val = 2 then some ⟨5, by decide⟩
    else if i.val = 3 then some ⟨4, by decide⟩
    else none
  firstVisit := fun b ↦ if b = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  finalVisit := fun b ↦ if b = 0 then ⟨4, by decide⟩ else ⟨5, by decide⟩
  arrivalTime := fun i ↦
    if i.val = 0 then 0
    else if i.val = 1 then 1
    else if i.val = 2 then 2
    else if i.val = 3 then 202 / 100
    else if i.val = 4 then 3
    else 55 / 10
  departDeadline := fun i ↦
    if i.val = 0 then 3 / 20
    else if i.val = 1 then 11 / 10
    else if i.val = 2 then 5
    else if i.val = 3 then 237 / 100
    else if i.val = 4 then 31 / 10
    else 56 / 10
  horizon := 6
  capacity := fun _ ↦ 100
  initSocPct := fun _ ↦ 0.90
  finalSocPct := fun _ ↦ 0.70
  minSocPct := fun _ ↦ 0.20
  routeDischarge := fun i ↦
    if i.val = 0 then 70
    else if i.val = 1 then 72
    else if i.val = 3 then 30
    else 0
  chargeRate := fun q ↦
    if q.val = 2 then 20
    else if q.val = 3 then 200
    else 0
  assignCost := fun q ↦ if q.val < 2 then 0 else 1000 * (q.val + 1 : ℝ)
  usageCost := fun q ↦
    if q.val = 2 then 20
    else if q.val = 3 then 200
    else 0
  bigM := 6

private lemma qinCounterexampleProblem_isWellPosed :
    qinCounterexampleProblem.IsWellPosed := by
  rw [BEBChargingProblem.isWellPosed_iff, FleetVisitStructure.isCoherentChain_iff]
  refine ⟨⟨by norm_num [qinCounterexampleProblem], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [qinCounterexampleProblem]
  · intro b; fin_cases b <;> decide
  · intro i; fin_cases i <;> decide
  · intro i j hij
    fin_cases i <;> dsimp only [qinCounterexampleProblem] at hij <;> cases hij
    all_goals (simp [qinCounterexampleProblem]; norm_num)
  · intro i₁ i₂ j h1 h2
    fin_cases i₁ <;> dsimp only [qinCounterexampleProblem] at h1 <;> cases h1 <;>
      (fin_cases i₂ <;> dsimp only [qinCounterexampleProblem] at h2 <;> cases h2; rfl)
  · intro j; fin_cases j
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr ⟨⟨1, by decide⟩, by decide⟩
    · exact Or.inr ⟨⟨0, by decide⟩, by decide⟩
    · exact Or.inr ⟨⟨3, by decide⟩, by decide⟩
    · exact Or.inr ⟨⟨2, by decide⟩, by decide⟩
  · refine ⟨fun i ↦ i.val, fun i j hij ↦ ?_⟩
    fin_cases i <;> dsimp only [qinCounterexampleProblem] at hij <;> cases hij <;> decide
  · intro b; norm_num [qinCounterexampleProblem]
  · intro b; norm_num [qinCounterexampleProblem]
  · intro q hq
    rw [isIdleQueue_iff] at hq
    fin_cases q <;> simp [qinCounterexampleProblem] at hq ⊢
  · intro q hq
    rw [isChargerQueue_iff] at hq
    fin_cases q <;> simp [qinCounterexampleProblem] at hq ⊢
  · norm_num [qinCounterexampleProblem]

private lemma exists_qinModifiedTrajectory_qinCounterexample :
    ∃ choice qAssign u d s eta,
      IsQinModifiedTrajectory qinCounterexampleProblem
        (fun q ↦ q.val = 3) (fun q ↦ q.val = 2) choice qAssign u d s eta := by
  let choice : Fin 6 → QinChargerChoice := fun i ↦
    if i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5 then .slow else .fast
  let qAssign : Fin 6 → Fin 4 := fun i ↦
    if i.val = 0 ∨ i.val = 1 ∨ i.val = 3 ∨ i.val = 5 then ⟨2, by decide⟩ else ⟨3, by decide⟩
  let u : Fin 6 → ℝ := fun i ↦ qinCounterexampleProblem.arrivalTime i
  let s : Fin 6 → ℝ := fun i ↦
    if i.val = 0 then 3 / 20
    else if i.val = 1 then 1 / 10
    else if i.val = 2 then 3 / 8
    else if i.val = 3 then 7 / 20
    else if i.val = 4 then 1 / 10
    else 0
  let d : Fin 6 → ℝ := fun i ↦ u i + s i
  let eta : Fin 6 → ℝ := fun i ↦
    if i.val = 0 then 90
    else if i.val = 1 then 90
    else if i.val = 2 then 20
    else if i.val = 3 then 23
    else if i.val = 4 then 0
    else 95
  refine ⟨choice, qAssign, u, d, s, eta, ?_⟩
  rw [isQinModifiedTrajectory_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ⟨rfl, rfl⟩, fun b ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i
    · refine ⟨true, true, ?_, ?_, ?_⟩
      · simp only [true_iff]
        refine ⟨⟨3, by decide⟩, rfl, fun j hj hqj ↦ ?_⟩
        fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · simp only [true_iff]
        refine ⟨⟨2, by decide⟩, rfl, fun j hj hqj ↦ ?_⟩
        fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · norm_num [choice, eta, qinCounterexampleProblem, qinModifiedPolicy_def,
          qinLowThreshold, qinMedThreshold]
    · refine ⟨true, true, ?_, ?_, ?_⟩
      · simp only [true_iff]
        refine ⟨⟨3, by decide⟩, rfl, fun j hj hqj ↦ ?_⟩
        fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · simp only [true_iff]
        refine ⟨⟨2, by decide⟩, rfl, fun j hj hqj ↦ ?_⟩
        fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · norm_num [choice, eta, qinCounterexampleProblem, qinModifiedPolicy_def,
          qinLowThreshold, qinMedThreshold]
    · refine ⟨true, true, ?_, ?_, ?_⟩
      · simp only [true_iff]
        refine ⟨⟨3, by decide⟩, rfl, fun j hj hqj ↦ ?_⟩
        fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · simp only [true_iff]
        refine ⟨⟨2, by decide⟩, rfl, fun j hj hqj ↦ ?_⟩
        fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · norm_num [choice, eta, qinCounterexampleProblem, qinModifiedPolicy_def, qinLowThreshold]
    · refine ⟨false, true, ?_, ?_, ?_⟩
      · simp only [Bool.false_eq_true, false_iff, not_exists, not_and, not_forall, not_not]
        intro q hq
        have hq3 : q = ⟨3, by decide⟩ := Fin.ext hq
        refine ⟨⟨2, by decide⟩, by decide, by simp [qAssign, hq3], ?_⟩
        rw [Set.mem_Ico]
        norm_num [u, d, s, qinCounterexampleProblem]
      · simp only [true_iff]
        refine ⟨⟨2, by decide⟩, rfl, fun j hj hqj ↦ ?_⟩
        fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · norm_num [choice, eta, qinCounterexampleProblem, qinModifiedPolicy_def, qinLowThreshold]
    · refine ⟨true, true, ?_, ?_, ?_⟩
      · simp only [true_iff]
        refine ⟨⟨3, by decide⟩, rfl, fun j hj hqj ↦ ?_⟩
        fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · simp only [true_iff]
        refine ⟨⟨2, by decide⟩, rfl, fun j hj hqj ↦ ?_⟩
        fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · norm_num [choice, eta, qinCounterexampleProblem, qinModifiedPolicy_def, qinLowThreshold]
    · refine ⟨true, true, ?_, ?_, ?_⟩
      · simp only [true_iff]
        refine ⟨⟨3, by decide⟩, rfl, fun j hj hqj ↦ ?_⟩
        fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · simp only [true_iff]
        refine ⟨⟨2, by decide⟩, rfl, fun j hj hqj ↦ ?_⟩
        fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · norm_num [choice, eta, qinCounterexampleProblem, qinModifiedPolicy_def,
          qinLowThreshold, qinMedThreshold, qinHighThreshold]
  · fin_cases i
    · refine ⟨fun hc ↦ by simp [choice] at hc, fun hc ↦ ?_, fun hc ↦ by simp [choice] at hc⟩
      refine ⟨by simp [qAssign], fun j hj hqj ↦ ?_, ?_⟩
      · fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · norm_num [s, eta, qAssign, qinCounterexampleProblem, qinModifiedDuration_def,
          qinHighThreshold]
    · refine ⟨fun hc ↦ by simp [choice] at hc, fun hc ↦ ?_, fun hc ↦ by simp [choice] at hc⟩
      refine ⟨by simp [qAssign], fun j hj hqj ↦ ?_, ?_⟩
      · fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · norm_num [s, eta, qAssign, qinCounterexampleProblem, qinModifiedDuration_def,
          qinHighThreshold]
    · refine ⟨fun hc ↦ ?_, fun hc ↦ by simp [choice] at hc, fun hc ↦ by simp [choice] at hc⟩
      refine ⟨by simp [qAssign], fun j hj hqj ↦ ?_, ?_⟩
      · fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · norm_num [s, eta, qAssign, qinCounterexampleProblem, qinModifiedDuration_def,
          qinHighThreshold]
    · refine ⟨fun hc ↦ by simp [choice] at hc, fun hc ↦ ?_, fun hc ↦ by simp [choice] at hc⟩
      refine ⟨by simp [qAssign], fun j hj hqj ↦ ?_, ?_⟩
      · fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · norm_num [s, eta, qAssign, qinCounterexampleProblem, qinModifiedDuration_def,
          qinHighThreshold]
    · refine ⟨fun hc ↦ ?_, fun hc ↦ by simp [choice] at hc, fun hc ↦ by simp [choice] at hc⟩
      refine ⟨by simp [qAssign], fun j hj hqj ↦ ?_, ?_⟩
      · fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · norm_num [s, eta, qAssign, qinCounterexampleProblem, qinModifiedDuration_def,
          qinHighThreshold]
    · refine ⟨fun hc ↦ by simp [choice] at hc, fun hc ↦ ?_, fun hc ↦ by simp [choice] at hc⟩
      refine ⟨by simp [qAssign], fun j hj hqj ↦ ?_, ?_⟩
      · fin_cases j <;> (dsimp only [qAssign] at hqj; first
          | exact absurd rfl hj | exact absurd hqj (by decide)
          | norm_num [u, d, s, qinCounterexampleProblem, Set.mem_Ico])
      · norm_num [s, eta, qAssign, qinCounterexampleProblem, qinModifiedDuration_def,
          qinHighThreshold]
  · fin_cases b <;> norm_num [eta, qinCounterexampleProblem]
  · fin_cases i <;> dsimp only [qinCounterexampleProblem] at hij <;> cases hij <;>
      norm_num [eta, s, qAssign, qinCounterexampleProblem]

private lemma forall_qinModifiedTrajectory_final_soc_zero
    {choice : Fin 6 → QinChargerChoice} {qAssign : Fin 6 → Fin 4} {u d s eta : Fin 6 → ℝ}
    (htraj : IsQinModifiedTrajectory qinCounterexampleProblem
      (fun q ↦ q.val = 3) (fun q ↦ q.val = 2) choice qAssign u d s eta) :
    eta (qinCounterexampleProblem.finalVisit 0) = 0 := by
  have hu : ∀ i, u i = qinCounterexampleProblem.arrivalTime i := fun i ↦ (htraj.2.2.1 i).1
  have hd : ∀ i, d i = u i + s i := fun i ↦ (htraj.2.2.1 i).2
  have heta0 : eta 0 = 90 := by
    have h := htraj.2.2.2.1 0
    norm_num [qinCounterexampleProblem] at h
    exact h
  have heta1 : eta 1 = 90 := by
    have h := htraj.2.2.2.1 1
    norm_num [qinCounterexampleProblem] at h
    exact h
  -- Visit 0: eta 0 = 90, arrival 0 < all other arrivals, so fastAvail = true, slowAvail = true
  have h0_c : choice 0 = .slow := by
    obtain ⟨fa, sa, hfa, hsa, hc⟩ := htraj.1 0
    have hsa_t : sa = true := hsa.mpr ⟨⟨2, by decide⟩, rfl, fun j hj _ ↦ by
      rw [Set.mem_Ico, hu j]
      fin_cases j <;> first | exact absurd rfl hj | norm_num [qinCounterexampleProblem]⟩
    have hfa_t : fa = true := hfa.mpr ⟨⟨3, by decide⟩, rfl, fun j hj _ ↦ by
      rw [Set.mem_Ico, hu j]
      fin_cases j <;> first | exact absurd rfl hj | norm_num [qinCounterexampleProblem]⟩
    rw [hc, hfa_t, hsa_t, heta0]
    norm_num [qinCounterexampleProblem, qinModifiedPolicy_def, qinLowThreshold, qinMedThreshold]
  have h0_q : qAssign 0 = ⟨2, by decide⟩ :=
    Fin.ext ((htraj.2.1 0).2.1 h0_c).1
  have h0_s : s 0 = 3 / 20 := by
    have hs := ((htraj.2.1 0).2.1 h0_c).2.2
    rw [h0_q, heta0] at hs
    norm_num [qinCounterexampleProblem, qinModifiedDuration_def, qinHighThreshold] at hs
    exact hs
  have heta3 : eta 3 = 23 := by
    have hnext := htraj.2.2.2.2 0 3 (by decide)
    rw [h0_s, h0_q, heta0] at hnext
    norm_num [qinCounterexampleProblem] at hnext
    exact hnext
  -- Visit 1: eta 1 = 90, d 0 = 3/20 < 1, later visits arrive ≥ 2, so slowAvail = true
  have h1_c : choice 1 = .slow := by
    obtain ⟨fa, sa, hfa, hsa, hc⟩ := htraj.1 1
    have hsa_t : sa = true := hsa.mpr ⟨⟨2, by decide⟩, rfl, fun j hj _ ↦ by
      rw [Set.mem_Ico, hd j, hu j]
      fin_cases j <;> dsimp only
      · norm_num [h0_s, qinCounterexampleProblem]
      · exact absurd rfl hj
      all_goals norm_num [qinCounterexampleProblem]⟩
    have hfa_t : fa = true := hfa.mpr ⟨⟨3, by decide⟩, rfl, fun j hj _ ↦ by
      rw [Set.mem_Ico, hd j, hu j]
      fin_cases j <;> dsimp only
      · norm_num [h0_s, qinCounterexampleProblem]
      · exact absurd rfl hj
      all_goals norm_num [qinCounterexampleProblem]⟩
    rw [hc, hfa_t, hsa_t, heta1]
    norm_num [qinCounterexampleProblem, qinModifiedPolicy_def, qinLowThreshold, qinMedThreshold]
  have h1_q : qAssign 1 = ⟨2, by decide⟩ :=
    Fin.ext ((htraj.2.1 1).2.1 h1_c).1
  have h1_s : s 1 = 1 / 10 := by
    have hs := ((htraj.2.1 1).2.1 h1_c).2.2
    rw [h1_q, heta1] at hs
    norm_num [qinCounterexampleProblem, qinModifiedDuration_def, qinHighThreshold] at hs
    exact hs
  have heta2 : eta 2 = 20 := by
    have hnext := htraj.2.2.2.2 1 2 (by decide)
    rw [h1_s, h1_q, heta1] at hnext
    norm_num [qinCounterexampleProblem] at hnext
    exact hnext
  -- Visit 2: eta 2 = 20 ≤ 85, d 0 = 3/20 < 2, d 1 = 11/10 < 2, later arrivals > 2, so
  -- fastAvail = true
  have h2_c : choice 2 = .fast := by
    obtain ⟨fa, sa, hfa, _, hc⟩ := htraj.1 2
    have hfa_t : fa = true := hfa.mpr ⟨⟨3, by decide⟩, rfl, fun j hj _ ↦ by
      rw [Set.mem_Ico, hd j, hu j]
      fin_cases j <;> dsimp only
      · norm_num [h0_s, qinCounterexampleProblem]
      · norm_num [h1_s, qinCounterexampleProblem]
      · exact absurd rfl hj
      all_goals norm_num [qinCounterexampleProblem]⟩
    rw [hc, hfa_t, heta2]
    cases sa <;>
      norm_num [qinCounterexampleProblem, qinModifiedPolicy_def, qinLowThreshold]
  have h2_q : qAssign 2 = ⟨3, by decide⟩ :=
    Fin.ext ((htraj.2.1 2).1 h2_c).1
  have h2_s : s 2 = 3 / 8 := by
    have hs := ((htraj.2.1 2).1 h2_c).2.2
    rw [h2_q, heta2] at hs
    norm_num [qinCounterexampleProblem, qinModifiedDuration_def, qinHighThreshold] at hs
    exact hs
  -- Visit 3: at a 3 = 2.02, visit 2 occupies fast queue 3 on [2, 2.375), while slow queue 2 is free
  have h3_c : choice 3 = .slow := by
    obtain ⟨fa, sa, hfa, hsa, hc⟩ := htraj.1 3
    have hfa_f : fa = false := by
      by_contra hne
      have hfat : fa = true := Bool.eq_true_of_not_eq_false hne
      obtain ⟨q, hqf, hfree⟩ := hfa.mp hfat
      have hq3 : q = ⟨3, by decide⟩ := Fin.ext hqf
      have hmem := hfree 2 (by decide) (by rw [h2_q, hq3])
      apply hmem
      rw [Set.mem_Ico, hu 2, hd 2, hu 2, h2_s]
      norm_num [qinCounterexampleProblem]
    have hsa_t : sa = true := hsa.mpr ⟨⟨2, by decide⟩, rfl, fun j hj hqj ↦ by
      rw [Set.mem_Ico, hd j, hu j]
      fin_cases j <;> dsimp only at hqj ⊢
      · norm_num [h0_s, qinCounterexampleProblem]
      · norm_num [h1_s, qinCounterexampleProblem]
      · exact absurd (hqj.symm.trans h2_q) (by decide)
      · exact absurd rfl hj
      all_goals norm_num [qinCounterexampleProblem]⟩
    rw [hc, hfa_f, hsa_t, heta3]
    norm_num [qinCounterexampleProblem, qinModifiedPolicy_def, qinLowThreshold]
  have h3_q : qAssign 3 = ⟨2, by decide⟩ :=
    Fin.ext ((htraj.2.1 3).2.1 h3_c).1
  have h3_s : s 3 = 7 / 20 := by
    have hs := ((htraj.2.1 3).2.1 h3_c).2.2
    rw [h3_q, heta3] at hs
    norm_num [qinCounterexampleProblem, qinModifiedDuration_def, qinHighThreshold] at hs
    exact hs
  have heta4 : eta 4 = 0 := by
    have hnext := htraj.2.2.2.2 3 4 (by decide)
    rw [h3_s, h3_q, heta3] at hnext
    norm_num [qinCounterexampleProblem] at hnext
    exact hnext
  simpa [qinCounterexampleProblem] using heta4

private lemma exists_milp_feasible_qinCounterexample :
    ∃ (u d s v eta : Fin 6 → ℝ) (w g : Fin 6 → Fin 4 → ℝ) (σ ψ : Fin 6 → Fin 6 → ℝ),
      IsBEBChargingFeasible qinCounterexampleProblem u d s v eta w g σ ψ := by
  let qOf : Fin 6 → Fin 4 := fun i ↦
    if i.val = 2 then ⟨2, by decide⟩
    else if i.val = 4 then ⟨0, by decide⟩
    else if i.val = 5 then ⟨1, by decide⟩
    else ⟨3, by decide⟩
  let u : Fin 6 → ℝ := fun i ↦ qinCounterexampleProblem.arrivalTime i
  let s : Fin 6 → ℝ := fun i ↦
    if i.val = 0 then 1 / 20
    else if i.val = 1 then 1 / 20
    else if i.val = 2 then 21 / 10
    else if i.val = 3 then 7 / 20
    else 0
  let d : Fin 6 → ℝ := fun i ↦ s i + u i
  let v : Fin 6 → ℝ := fun i ↦ queueIndex (qOf i)
  let eta : Fin 6 → ℝ := fun i ↦
    if i.val = 0 then 90
    else if i.val = 1 then 90
    else if i.val = 2 then 28
    else if i.val = 3 then 30
    else 70
  let w : Fin 6 → Fin 4 → ℝ := fun i q ↦ if q = qOf i then 1 else 0
  let g : Fin 6 → Fin 4 → ℝ := fun i q ↦ if q = qOf i then s i else 0
  let σ : Fin 6 → Fin 6 → ℝ := fun i j ↦
    if qOf i = qOf j ∧ i.val < j.val then 1 else 0
  let ψ : Fin 6 → Fin 6 → ℝ := fun i j ↦
    if (qOf i).val < (qOf j).val then 1 else 0
  refine ⟨u, d, s, v, eta, w, g, σ, ψ, ?_⟩
  rw [isBEBChargingFeasible_iff, isUnitStripPackingBigM_iff]
  refine ⟨⟨fun i j ↦ ⟨isBinary_ite _, isBinary_ite _⟩, fun i j hij ↦ ?_⟩,
    fun i q ↦ ⟨isBinary_ite _, ?_⟩,
    fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun b ↦ ?_, fun b ↦ ?_,
    fun i j hnext ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp [qinCounterexampleProblem, u, s, v, qOf, queueIndex_apply, σ, ψ]; norm_num)
  · fin_cases i <;> fin_cases q <;>
      norm_num [qinCounterexampleProblem, s, w, g, qOf, isNonnegBinProduct_iff]
  · fin_cases i <;> simp [w, qOf]
  · fin_cases i <;> simp [v, w, qOf, queueIndex_apply]
  · fin_cases i <;> simp [qinCounterexampleProblem, u, d, s] <;> norm_num
  · fin_cases b <;> simp [qinCounterexampleProblem, eta] <;> norm_num
  · fin_cases b <;> simp [qinCounterexampleProblem, eta] <;> norm_num
  · fin_cases i <;> dsimp only [qinCounterexampleProblem] at hnext <;> cases hnext <;>
      (simp [Fin.sum_univ_four, qinCounterexampleProblem, eta, g, qOf, s]; norm_num)
  · fin_cases i <;>
      simp [Fin.sum_univ_four, qinCounterexampleProblem, eta, g, qOf, s] <;>
      norm_num
  · fin_cases i <;>
      simp [Fin.sum_univ_four, qinCounterexampleProblem, eta, g, qOf, s] <;>
      norm_num

/-- Comparative theorem formalizing Section 4.2 (lines 603–612):
there exists a well-posed two-bus, two-charger (one slow `20` kW, one fast `200` kW), six-visit
BEB charging problem with `capacity = 100` kWh, `initSocPct = 0.90`, `minSocPct = 0.20`, and
`finalSocPct = 0.70` such that:
1. A valid multi-visit Qin-Modified trajectory exists, and along **every** valid multi-visit
   Qin-Modified trajectory on this fleet, myopic charger-threshold decisions force bus `1` onto
   the fast charger while bus `0` is relegated to the slow charger, driving bus `0` to `0` kWh
   at `P.finalVisit 0` (violating both `minSocPct * capacity = 20` kWh and
   `finalSocPct * capacity = 70` kWh);
2. By contrast, `IsBEBChargingFeasible` admits a valid schedule on the exact same problem
   instance, keeping every visit at or above `20` kWh and finishing both buses at `70` kWh. -/
theorem qinModified_lacks_soc_guarantee_while_milp_feasible :
    ∃ (P : BEBChargingProblem 2 2 6) (isFast isSlow : Fin 4 → Prop),
      P.IsWellPosed ∧
      (∀ q : Fin 4, IsChargerQueue (nB := 2) (nC := 2) q ↔ isFast q ∨ isSlow q) ∧
      (∀ q : Fin 4, ¬ (isFast q ∧ isSlow q)) ∧
      (∀ q : Fin 4, isFast q ∨ isSlow q → 0 < P.chargeRate q) ∧
      (∀ qf qs : Fin 4, isFast qf → isSlow qs → P.chargeRate qs < P.chargeRate qf) ∧
      (∃ choice qAssign u d s eta,
        IsQinModifiedTrajectory P isFast isSlow choice qAssign u d s eta) ∧
      (∀ choice qAssign u d s eta,
        IsQinModifiedTrajectory P isFast isSlow choice qAssign u d s eta →
          eta (P.finalVisit 0) = 0 ∧
          eta (P.finalVisit 0) < P.minSocPct 0 * P.capacity 0 ∧
          eta (P.finalVisit 0) < P.finalSocPct 0 * P.capacity 0) ∧
      (∃ (u d s v eta : Fin 6 → ℝ) (w g : Fin 6 → Fin 4 → ℝ) (σ ψ : Fin 6 → Fin 6 → ℝ),
        IsBEBChargingFeasible P u d s v eta w g σ ψ) := by
  refine ⟨qinCounterexampleProblem, (fun q ↦ q.val = 3), (fun q ↦ q.val = 2),
    qinCounterexampleProblem_isWellPosed, ?_, ?_, ?_, ?_,
    exists_qinModifiedTrajectory_qinCounterexample,
    fun choice qAssign u d s eta htraj ↦ ?_,
    exists_milp_feasible_qinCounterexample⟩
  · intro q; fin_cases q <;> simp [isChargerQueue_iff]
  · intro q; fin_cases q <;> decide
  · intro q hq; fin_cases q <;> simp [qinCounterexampleProblem] at hq ⊢
  · intro qf qs hqf hqs
    fin_cases qf <;> fin_cases qs <;> simp [qinCounterexampleProblem] at hqf hqs ⊢
    norm_num
  · have heta := forall_qinModifiedTrajectory_final_soc_zero htraj
    refine ⟨heta, ?_, ?_⟩
    · rw [heta]; norm_num [qinCounterexampleProblem]
    · rw [heta]; norm_num [qinCounterexampleProblem]

end QinComparison

end Papers.arxiv_2405_11365
