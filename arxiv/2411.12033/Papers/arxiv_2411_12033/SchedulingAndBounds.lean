module

/- Source paper attribution (adapted work):
   Title: GO Competition Challenge 3: Problem, Solvers, and Solution Analysis
   Authors: Jesse T. Holzer, Stephen Elbert, Hans Mittelmann, Richard O'Neill, HyungSeon Oh
   Source: https://arxiv.org/abs/2411.12033 (arXiv:2411.12033, 2024-11-18)
   Copyright (c) 2024 the authors, retained under CC BY 4.0.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Distributed without warranties (CC BY 4.0 Section 5).
   This Lean 4 module is an AI-generated adapted formalization derived from the source paper.
   No endorsement by the original authors or licensors is implied. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Papers.arxiv_2411_12033.PowerBalance

/-!
# Device Discrete Settings, Scheduling, Bounds, Ramping, Reserves, and Shutdown Ramp Erratum

This module formalizes the base-case discrete commitment and branch-setting constraints,
multi-interval startup/shutdown scheduling and minimum uptime/downtime constraints, producing and
consuming device power bounds, inter-temporal ramping constraints, and spinning reserve constraints
of the ARPA-E GO Competition Challenge 3 unit commitment and AC optimal power flow formulation in
`arXiv:2411.12033`. It also develops the exact algebra of canonical startup/shutdown indicators and
proves a concrete 3-bus 2-period witness exhibiting the shutdown ramp-indicator discrepancy in the
printed formulation.

## Main declarations

- **Integer-binary bridge lemmas**: `Papers.arxiv_2411_12033.mem_zero_one_iff_isBinary`,
  `Papers.arxiv_2411_12033.int_bounds_iff_isBinary`.
- **Discrete settings feasibility**: `Papers.arxiv_2411_12033.IsDiscreteFeasible`,
  `isDiscreteFeasible_def`, `isDiscreteFeasible_iff`, `u_isBinary_of_isDiscreteFeasible`,
  `u_nonneg_of_isDiscreteFeasible`, `shunt_u_nonneg_of_isDiscreteFeasible`,
  `dc_zero_loss_of_isDiscreteFeasible`, `infeasible_of_mustRun_inter_forcedOutage`.
- **Multi-interval scheduling**: `Papers.arxiv_2411_12033.IsScheduleFeasible`,
  `isScheduleFeasible_def`, `isScheduleFeasible_iff`,
  `uSu_eq_zero_of_mem_downtimeWindow`, `uSd_eq_zero_of_mem_uptimeWindow`.
- **Power bounds, ramping, and reserves**: `Papers.arxiv_2411_12033.IsDeviceBoundFeasible`,
  `isDeviceBoundFeasible_def`, `isDeviceBoundFeasible_iff`,
  `Papers.arxiv_2411_12033.IsPrintedRampFeasible`, `isPrintedRampFeasible_def`,
  `isPrintedRampFeasible_iff`, `Papers.arxiv_2411_12033.IsRampFeasible`, `isRampFeasible_def`,
  `isRampFeasible_iff`, `Papers.arxiv_2411_12033.IsReserveFeasible`, `isReserveFeasible_def`,
  `isReserveFeasible_iff`, `pDev_eq_zero_of_u_eq_zero`, `qDev_eq_zero_of_u_eq_zero`,
  `pRsv_eq_zero_of_u_eq_zero`, `pDev_mem_Icc_of_nonneg_bounds`,
  `isDiscreteFeasible_shiftBaseAngles`, `isScheduleFeasible_shiftBaseAngles`,
  `isDeviceBoundFeasible_shiftBaseAngles`, `isRampFeasible_shiftBaseAngles`,
  `isPrintedRampFeasible_shiftBaseAngles`, `isReserveFeasible_shiftBaseAngles`.
- **Canonical startup/shutdown indicator algebra**: `Papers.arxiv_2411_12033.canonicalSu`,
  `Papers.arxiv_2411_12033.canonicalSd`, `canonicalSu_def`, `canonicalSd_def`,
  `canonicalSu_nonneg`, `canonicalSd_nonneg`, `canonicalSu_mem_zero_one`,
  `canonicalSd_mem_zero_one`, `sub_eq_canonicalSu_sub_canonicalSd`, `canonicalSu_mul_canonicalSd`,
  `abs_sub_eq_canonicalSu_add_canonicalSd`, `canonicalSu_sd_le_of_sub_eq`,
  `uSu_uSd_eq_of_sub_eq_neg_one`.
- **Printed shutdown ramp counterexample**:
  `Papers.arxiv_2411_12033.prev_pDev_nonpos_of_isPrintedRampFeasible_shutdown`,
  `Papers.arxiv_2411_12033.shutdown_infeasible_of_isPrintedRampFeasible`,
  `Papers.arxiv_2411_12033.exists_shutdown_infeasible_printedRampFeasible`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.12033`):
- Section "Device settings and feasible regions": `IsDiscreteFeasible` and extraction lemmas.
- Section "Producing and consuming device scheduling constraints": `IsScheduleFeasible`.
- Section "Producing and consuming device real and reactive power and reserves":
  `IsDeviceBoundFeasible`, `IsPrintedRampFeasible`, `IsRampFeasible`, `IsReserveFeasible`,
  and `pDev_mem_Icc_of_nonneg_bounds`.
- Section "Components of objective terms": `canonicalSu`, `canonicalSd`, and indicator algebra.
-/

@[expose] public section

namespace Papers.arxiv_2411_12033

/-! ### Binary and Discrete Settings Constraints -/

section DiscreteSettings

/-- An integer variable lies in `{0, 1}` if and only if its real cast satisfies
`Optimization.IsBinary`. -/
theorem mem_zero_one_iff_isBinary (x : ℤ) :
    (x = 0 ∨ x = 1) ↔ Optimization.IsBinary (x : ℝ) := by
  rw [Optimization.isBinary_iff]
  exact_mod_cast Iff.rfl

/-- An integer variable lies in `[0, 1]` if and only if its real cast satisfies
`Optimization.IsBinary`. -/
theorem int_bounds_iff_isBinary (x : ℤ) :
    (0 ≤ x ∧ x ≤ 1) ↔ Optimization.IsBinary (x : ℝ) := by
  rw [← mem_zero_one_iff_isBinary]
  omega

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device] [DecidableEq Device]

/-- Feasibility of discrete commitment, switching, shunt-step, tap/phase, DC-branch, and
bus-voltage-magnitude bounds across all time intervals. -/
def IsDiscreteFeasible
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) : Prop :=
  (∀ j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs, ∀ t : Fin nTime, 0 ≤ d.u j t ∧ d.u j t ≤ 1) ∧
    (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t ∈ G.mustRun j, d.u j t = 1) ∧
    (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t ∈ G.forcedOutage j, d.u j t = 0) ∧
    (∀ j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs, ∀ t : Fin nTime,
      (d.uSu j t = 0 ∨ d.uSu j t = 1) ∧ (d.uSd j t = 0 ∨ d.uSd j t = 1)) ∧
    (∀ j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs, ∀ t : Fin nTime,
      d.u j t - prevOrInit (d.u j) (G.initStatus j) t = d.uSu j t - d.uSd j t) ∧
    (∀ j ∈ G.shDevs, ∀ t : Fin nTime, G.shuntMin j ≤ d.u j t ∧ d.u j t ≤ G.shuntMax j) ∧
    (∀ j ∈ G.acDevs, ∀ t : Fin nTime,
      G.tauMin j ≤ d.tau j t ∧ d.tau j t ≤ G.tauMax j ∧
        G.phiMin j ≤ d.phi j t ∧ d.phi j t ≤ G.phiMax j) ∧
    (∀ j ∈ G.dcDevs, ∀ t : Fin nTime,
      -G.dcPMax j ≤ d.pFr j t ∧ d.pFr j t ≤ G.dcPMax j ∧
        -G.dcPMax j ≤ d.pTo j t ∧ d.pTo j t ≤ G.dcPMax j ∧
        G.dcQMinFr j ≤ d.qFr j t ∧ d.qFr j t ≤ G.dcQMaxFr j ∧
        G.dcQMinTo j ≤ d.qTo j t ∧ d.qTo j t ≤ G.dcQMaxTo j ∧
        d.pFr j t + d.pTo j t = 0) ∧
    (∀ i : Bus, ∀ t : Fin nTime, G.vMin i ≤ d.v i t ∧ d.v i t ≤ G.vMax i)

/-- Definitional unfolding of `IsDiscreteFeasible`. -/
lemma isDiscreteFeasible_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsDiscreteFeasible G d =
      ((∀ j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs, ∀ t : Fin nTime, 0 ≤ d.u j t ∧ d.u j t ≤ 1) ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t ∈ G.mustRun j, d.u j t = 1) ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t ∈ G.forcedOutage j, d.u j t = 0) ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs, ∀ t : Fin nTime,
          (d.uSu j t = 0 ∨ d.uSu j t = 1) ∧ (d.uSd j t = 0 ∨ d.uSd j t = 1)) ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs, ∀ t : Fin nTime,
          d.u j t - prevOrInit (d.u j) (G.initStatus j) t = d.uSu j t - d.uSd j t) ∧
        (∀ j ∈ G.shDevs, ∀ t : Fin nTime, G.shuntMin j ≤ d.u j t ∧ d.u j t ≤ G.shuntMax j) ∧
        (∀ j ∈ G.acDevs, ∀ t : Fin nTime,
          G.tauMin j ≤ d.tau j t ∧ d.tau j t ≤ G.tauMax j ∧
            G.phiMin j ≤ d.phi j t ∧ d.phi j t ≤ G.phiMax j) ∧
        (∀ j ∈ G.dcDevs, ∀ t : Fin nTime,
          -G.dcPMax j ≤ d.pFr j t ∧ d.pFr j t ≤ G.dcPMax j ∧
            -G.dcPMax j ≤ d.pTo j t ∧ d.pTo j t ≤ G.dcPMax j ∧
            G.dcQMinFr j ≤ d.qFr j t ∧ d.qFr j t ≤ G.dcQMaxFr j ∧
            G.dcQMinTo j ≤ d.qTo j t ∧ d.qTo j t ≤ G.dcQMaxTo j ∧
            d.pFr j t + d.pTo j t = 0) ∧
        (∀ i : Bus, ∀ t : Fin nTime, G.vMin i ≤ d.v i t ∧ d.v i t ≤ G.vMax i)) := rfl

/-- Characterization of `IsDiscreteFeasible`. -/
@[simp, grind =]
theorem isDiscreteFeasible_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsDiscreteFeasible G d ↔
      (∀ j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs, ∀ t : Fin nTime, 0 ≤ d.u j t ∧ d.u j t ≤ 1) ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t ∈ G.mustRun j, d.u j t = 1) ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t ∈ G.forcedOutage j, d.u j t = 0) ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs, ∀ t : Fin nTime,
          (d.uSu j t = 0 ∨ d.uSu j t = 1) ∧ (d.uSd j t = 0 ∨ d.uSd j t = 1)) ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs, ∀ t : Fin nTime,
          d.u j t - prevOrInit (d.u j) (G.initStatus j) t = d.uSu j t - d.uSd j t) ∧
        (∀ j ∈ G.shDevs, ∀ t : Fin nTime, G.shuntMin j ≤ d.u j t ∧ d.u j t ≤ G.shuntMax j) ∧
        (∀ j ∈ G.acDevs, ∀ t : Fin nTime,
          G.tauMin j ≤ d.tau j t ∧ d.tau j t ≤ G.tauMax j ∧
            G.phiMin j ≤ d.phi j t ∧ d.phi j t ≤ G.phiMax j) ∧
        (∀ j ∈ G.dcDevs, ∀ t : Fin nTime,
          -G.dcPMax j ≤ d.pFr j t ∧ d.pFr j t ≤ G.dcPMax j ∧
            -G.dcPMax j ≤ d.pTo j t ∧ d.pTo j t ≤ G.dcPMax j ∧
            G.dcQMinFr j ≤ d.qFr j t ∧ d.qFr j t ≤ G.dcQMaxFr j ∧
            G.dcQMinTo j ≤ d.qTo j t ∧ d.qTo j t ≤ G.dcQMaxTo j ∧
            d.pFr j t + d.pTo j t = 0) ∧
        (∀ i : Bus, ∀ t : Fin nTime, G.vMin i ≤ d.v i t ∧ d.v i t ≤ G.vMax i) := Iff.rfl

section Extraction

variable {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
variable {d : GridDecision Bus Device Contingency Zone nTime}

/-- Discrete status variables of producers, consumers, and AC branches cast to binary reals under
`IsDiscreteFeasible`. -/
theorem u_isBinary_of_isDiscreteFeasible (hdisc : IsDiscreteFeasible G d)
    {j : Device} (hj : j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs) (t : Fin nTime) :
    Optimization.IsBinary (d.u j t : ℝ) :=
  (int_bounds_iff_isBinary (d.u j t)).mp (((isDiscreteFeasible_iff G d).mp hdisc).1 j hj t)

/-- Discrete status variables of producers, consumers, and AC branches are nonnegative under
`IsDiscreteFeasible`. -/
theorem u_nonneg_of_isDiscreteFeasible (hdisc : IsDiscreteFeasible G d)
    {j : Device} (hj : j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs) (t : Fin nTime) :
    0 ≤ d.u j t :=
  (((isDiscreteFeasible_iff G d).mp hdisc).1 j hj t).1

/-- Shunt step counts are nonnegative under `IsDiscreteFeasible` whenever `0 ≤ G.shuntMin j`. -/
theorem shunt_u_nonneg_of_isDiscreteFeasible (hdisc : IsDiscreteFeasible G d)
    {j : Device} (hj : j ∈ G.shDevs) (hmin : 0 ≤ G.shuntMin j) (t : Fin nTime) :
    0 ≤ d.u j t :=
  hmin.trans (((isDiscreteFeasible_iff G d).mp hdisc).2.2.2.2.2.1 j hj t).1

/-- Every DC branch is lossless (`pFr + pTo = 0`) under `IsDiscreteFeasible`. -/
theorem dc_zero_loss_of_isDiscreteFeasible (hdisc : IsDiscreteFeasible G d)
    {j : Device} (hj : j ∈ G.dcDevs) (t : Fin nTime) :
    d.pFr j t + d.pTo j t = 0 :=
  (((isDiscreteFeasible_iff G d).mp hdisc).2.2.2.2.2.2.2.1 j hj t).2.2.2.2.2.2.2.2

/-- Overlapping must-run and forced-outage intervals for any producer or consumer render
`IsDiscreteFeasible` unsatisfiable. -/
theorem infeasible_of_mustRun_inter_forcedOutage
    (d : GridDecision Bus Device Contingency Zone nTime)
    {j : Device} (hj : j ∈ G.prDevs ∪ G.csDevs)
    (hne : (G.mustRun j ∩ G.forcedOutage j).Nonempty) :
    ¬ IsDiscreteFeasible G d := by
  intro hdisc
  obtain ⟨t, ht⟩ := hne
  rw [Finset.mem_inter] at ht
  have h1 := ((isDiscreteFeasible_iff G d).mp hdisc).2.1 j hj t ht.1
  have h0 := ((isDiscreteFeasible_iff G d).mp hdisc).2.2.1 j hj t ht.2
  omega

end Extraction

end DiscreteSettings

/-! ### Multi-Interval Scheduling Constraints -/

section Scheduling

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device] [DecidableEq Device]

/-- Feasibility of multi-interval startup/shutdown count limits and minimum downtime/uptime
exclusion constraints for producing and consuming devices. -/
def IsScheduleFeasible
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) : Prop :=
  (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ e ∈ G.suConstraints j,
    ∑ t ∈ G.suWindow e, d.uSu j t ≤ G.suMax j e) ∧
    (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ e ∈ G.sdConstraints j,
      ∑ t ∈ G.sdWindow e, d.uSd j t ≤ G.sdMax j e) ∧
    (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
      d.uSu j t ≤ 1 - ∑ t' ∈ G.downtimeWindow j t, d.uSd j t') ∧
    (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
      d.uSd j t ≤ 1 - ∑ t' ∈ G.uptimeWindow j t, d.uSu j t')

/-- Definitional unfolding of `IsScheduleFeasible`. -/
lemma isScheduleFeasible_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsScheduleFeasible G d =
      ((∀ j ∈ G.prDevs ∪ G.csDevs, ∀ e ∈ G.suConstraints j,
        ∑ t ∈ G.suWindow e, d.uSu j t ≤ G.suMax j e) ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ e ∈ G.sdConstraints j,
          ∑ t ∈ G.sdWindow e, d.uSd j t ≤ G.sdMax j e) ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
          d.uSu j t ≤ 1 - ∑ t' ∈ G.downtimeWindow j t, d.uSd j t') ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
          d.uSd j t ≤ 1 - ∑ t' ∈ G.uptimeWindow j t, d.uSu j t')) := rfl

/-- Characterization of `IsScheduleFeasible`. -/
@[simp, grind =]
theorem isScheduleFeasible_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsScheduleFeasible G d ↔
      (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ e ∈ G.suConstraints j,
        ∑ t ∈ G.suWindow e, d.uSu j t ≤ G.suMax j e) ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ e ∈ G.sdConstraints j,
          ∑ t ∈ G.sdWindow e, d.uSd j t ≤ G.sdMax j e) ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
          d.uSu j t ≤ 1 - ∑ t' ∈ G.downtimeWindow j t, d.uSd j t') ∧
        (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
          d.uSd j t ≤ 1 - ∑ t' ∈ G.uptimeWindow j t, d.uSu j t') := Iff.rfl

/-- Under `IsDiscreteFeasible` and `IsScheduleFeasible`, shutting down during the minimum-downtime
lookback window `G.downtimeWindow j t` precludes starting up at interval `t`. -/
theorem uSu_eq_zero_of_mem_downtimeWindow
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hdisc : IsDiscreteFeasible G d) (hsched : IsScheduleFeasible G d)
    {j : Device} (hj : j ∈ G.prDevs ∪ G.csDevs) {t t' : Fin nTime}
    (ht' : t' ∈ G.downtimeWindow j t) (hsd : d.uSd j t' = 1) :
    d.uSu j t = 0 := by
  have hj3 : j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs := Finset.mem_union_left G.acDevs hj
  have hsu_bin := (((isDiscreteFeasible_iff G d).mp hdisc).2.2.2.1 j hj3 t).1
  have hsd_nonneg : ∀ s ∈ G.downtimeWindow j t, 0 ≤ d.uSd j s := fun s _ ↦ by
    have hbin := (((isDiscreteFeasible_iff G d).mp hdisc).2.2.2.1 j hj3 s).2
    omega
  have hsum_ge : 1 ≤ ∑ s ∈ G.downtimeWindow j t, d.uSd j s := by
    calc
      1 = d.uSd j t' := hsd.symm
      _ ≤ ∑ s ∈ G.downtimeWindow j t, d.uSd j s := Finset.single_le_sum hsd_nonneg ht'
  have hbound := ((isScheduleFeasible_iff G d).mp hsched).2.2.1 j hj t
  omega

/-- Under `IsDiscreteFeasible` and `IsScheduleFeasible`, starting up during the minimum-uptime
lookback window `G.uptimeWindow j t` precludes shutting down at interval `t`. -/
theorem uSd_eq_zero_of_mem_uptimeWindow
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hdisc : IsDiscreteFeasible G d) (hsched : IsScheduleFeasible G d)
    {j : Device} (hj : j ∈ G.prDevs ∪ G.csDevs) {t t' : Fin nTime}
    (ht' : t' ∈ G.uptimeWindow j t) (hsu : d.uSu j t' = 1) :
    d.uSd j t = 0 := by
  have hj3 : j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs := Finset.mem_union_left G.acDevs hj
  have hsd_bin := (((isDiscreteFeasible_iff G d).mp hdisc).2.2.2.1 j hj3 t).2
  have hsu_nonneg : ∀ s ∈ G.uptimeWindow j t, 0 ≤ d.uSu j s := fun s _ ↦ by
    have hbin := (((isDiscreteFeasible_iff G d).mp hdisc).2.2.2.1 j hj3 s).1
    omega
  have hsum_ge : 1 ≤ ∑ s ∈ G.uptimeWindow j t, d.uSu j s := by
    calc
      1 = d.uSu j t' := hsu.symm
      _ ≤ ∑ s ∈ G.uptimeWindow j t, d.uSu j s := Finset.single_le_sum hsu_nonneg ht'
  have hbound := ((isScheduleFeasible_iff G d).mp hsched).2.2.2 j hj t
  omega

end Scheduling

/-! ### Device Power Bounds, Ramping, Reserves, and Gauge Invariance -/

section BoundsRampingReserves

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device] [DecidableEq Device]

/-- Time-varying commitment-scaled real and reactive power bounds for producing and consuming
devices. -/
def IsDeviceBoundFeasible
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) : Prop :=
  ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
    G.pMin j t * (d.u j t : ℝ) ≤ d.pDev j t ∧
      d.pDev j t ≤ G.pMax j t * (d.u j t : ℝ) ∧
      G.qMin j t * (d.u j t : ℝ) ≤ d.qDev j t ∧
      d.qDev j t ≤ G.qMax j t * (d.u j t : ℝ)

/-- Definitional unfolding of `IsDeviceBoundFeasible`. -/
lemma isDeviceBoundFeasible_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsDeviceBoundFeasible G d =
      (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
        G.pMin j t * (d.u j t : ℝ) ≤ d.pDev j t ∧
          d.pDev j t ≤ G.pMax j t * (d.u j t : ℝ) ∧
          G.qMin j t * (d.u j t : ℝ) ≤ d.qDev j t ∧
          d.qDev j t ≤ G.qMax j t * (d.u j t : ℝ)) := rfl

/-- Characterization of `IsDeviceBoundFeasible`. -/
@[simp, grind =]
theorem isDeviceBoundFeasible_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsDeviceBoundFeasible G d ↔
      ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
        G.pMin j t * (d.u j t : ℝ) ≤ d.pDev j t ∧
          d.pDev j t ≤ G.pMax j t * (d.u j t : ℝ) ∧
          G.qMin j t * (d.u j t : ℝ) ≤ d.qDev j t ∧
          d.qDev j t ≤ G.qMax j t * (d.u j t : ℝ) := Iff.rfl

/-- Literal printed inter-temporal real-power ramping constraint from `arXiv:2411.12033`, using the
startup indicator `d.uSu j t` on the shutdown ramp-rate term `G.rampSd j`. -/
def IsPrintedRampFeasible
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) : Prop :=
  ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
    -(G.duration t * (G.rampDown j * (d.u j t : ℝ) + G.rampSd j * (d.uSu j t : ℝ))) ≤
        d.pDev j t - prevOrInit (d.pDev j) (G.initPower j) t ∧
      d.pDev j t - prevOrInit (d.pDev j) (G.initPower j) t ≤
        G.duration t *
          (G.rampUp j * ((d.u j t : ℝ) - (d.uSu j t : ℝ)) +
            G.rampSu j * (d.uSu j t : ℝ))

/-- Definitional unfolding of `IsPrintedRampFeasible`. -/
lemma isPrintedRampFeasible_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsPrintedRampFeasible G d =
      (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
        -(G.duration t * (G.rampDown j * (d.u j t : ℝ) + G.rampSd j * (d.uSu j t : ℝ))) ≤
            d.pDev j t - prevOrInit (d.pDev j) (G.initPower j) t ∧
          d.pDev j t - prevOrInit (d.pDev j) (G.initPower j) t ≤
            G.duration t *
              (G.rampUp j * ((d.u j t : ℝ) - (d.uSu j t : ℝ)) +
                G.rampSu j * (d.uSu j t : ℝ))) := rfl

/-- Characterization of `IsPrintedRampFeasible`. -/
@[simp, grind =]
theorem isPrintedRampFeasible_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsPrintedRampFeasible G d ↔
      ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
        -(G.duration t * (G.rampDown j * (d.u j t : ℝ) + G.rampSd j * (d.uSu j t : ℝ))) ≤
            d.pDev j t - prevOrInit (d.pDev j) (G.initPower j) t ∧
          d.pDev j t - prevOrInit (d.pDev j) (G.initPower j) t ≤
            G.duration t *
              (G.rampUp j * ((d.u j t : ℝ) - (d.uSu j t : ℝ)) +
                G.rampSu j * (d.uSu j t : ℝ)) := Iff.rfl

/-- Repaired inter-temporal real-power ramping constraint, applying the shutdown indicator
`d.uSd j t` to the shutdown ramp-rate term `G.rampSd j`. -/
def IsRampFeasible
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) : Prop :=
  ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
    -(G.duration t * (G.rampDown j * (d.u j t : ℝ) + G.rampSd j * (d.uSd j t : ℝ))) ≤
        d.pDev j t - prevOrInit (d.pDev j) (G.initPower j) t ∧
      d.pDev j t - prevOrInit (d.pDev j) (G.initPower j) t ≤
        G.duration t *
          (G.rampUp j * ((d.u j t : ℝ) - (d.uSu j t : ℝ)) +
            G.rampSu j * (d.uSu j t : ℝ))

/-- Definitional unfolding of `IsRampFeasible`. -/
lemma isRampFeasible_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsRampFeasible G d =
      (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
        -(G.duration t * (G.rampDown j * (d.u j t : ℝ) + G.rampSd j * (d.uSd j t : ℝ))) ≤
            d.pDev j t - prevOrInit (d.pDev j) (G.initPower j) t ∧
          d.pDev j t - prevOrInit (d.pDev j) (G.initPower j) t ≤
            G.duration t *
              (G.rampUp j * ((d.u j t : ℝ) - (d.uSu j t : ℝ)) +
                G.rampSu j * (d.uSu j t : ℝ))) := rfl

/-- Characterization of `IsRampFeasible`. -/
@[simp, grind =]
theorem isRampFeasible_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsRampFeasible G d ↔
      ∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
        -(G.duration t * (G.rampDown j * (d.u j t : ℝ) + G.rampSd j * (d.uSd j t : ℝ))) ≤
            d.pDev j t - prevOrInit (d.pDev j) (G.initPower j) t ∧
          d.pDev j t - prevOrInit (d.pDev j) (G.initPower j) t ≤
            G.duration t *
              (G.rampUp j * ((d.u j t : ℝ) - (d.uSu j t : ℝ)) +
                G.rampSu j * (d.uSu j t : ℝ)) := Iff.rfl

/-- Spinning reserve capacity and joint energy-plus-reserve headroom feasibility for producing and
consuming devices. -/
def IsReserveFeasible
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) : Prop :=
  (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
    0 ≤ d.pRsv j t ∧ d.pRsv j t ≤ G.rsvMax j t * (d.u j t : ℝ)) ∧
    (∀ j ∈ G.prDevs, ∀ t : Fin nTime,
      d.pDev j t + d.pRsv j t ≤ G.pMax j t * (d.u j t : ℝ)) ∧
    (∀ j ∈ G.csDevs, ∀ t : Fin nTime,
      G.pMin j t * (d.u j t : ℝ) ≤ d.pDev j t - d.pRsv j t)

/-- Definitional unfolding of `IsReserveFeasible`. -/
lemma isReserveFeasible_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsReserveFeasible G d =
      ((∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
        0 ≤ d.pRsv j t ∧ d.pRsv j t ≤ G.rsvMax j t * (d.u j t : ℝ)) ∧
        (∀ j ∈ G.prDevs, ∀ t : Fin nTime,
          d.pDev j t + d.pRsv j t ≤ G.pMax j t * (d.u j t : ℝ)) ∧
        (∀ j ∈ G.csDevs, ∀ t : Fin nTime,
          G.pMin j t * (d.u j t : ℝ) ≤ d.pDev j t - d.pRsv j t)) := rfl

/-- Characterization of `IsReserveFeasible`. -/
@[simp, grind =]
theorem isReserveFeasible_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (d : GridDecision Bus Device Contingency Zone nTime) :
    IsReserveFeasible G d ↔
      (∀ j ∈ G.prDevs ∪ G.csDevs, ∀ t : Fin nTime,
        0 ≤ d.pRsv j t ∧ d.pRsv j t ≤ G.rsvMax j t * (d.u j t : ℝ)) ∧
        (∀ j ∈ G.prDevs, ∀ t : Fin nTime,
          d.pDev j t + d.pRsv j t ≤ G.pMax j t * (d.u j t : ℝ)) ∧
        (∀ j ∈ G.csDevs, ∀ t : Fin nTime,
          G.pMin j t * (d.u j t : ℝ) ≤ d.pDev j t - d.pRsv j t) := Iff.rfl

section ExtractionAndGauge

variable {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
variable {d : GridDecision Bus Device Contingency Zone nTime}

/-- An offline producer or consumer (`u = 0`) has zero real power injection or withdrawal under
`IsDeviceBoundFeasible`. -/
theorem pDev_eq_zero_of_u_eq_zero (hbnd : IsDeviceBoundFeasible G d)
    {j : Device} (hj : j ∈ G.prDevs ∪ G.csDevs) {t : Fin nTime} (hu : d.u j t = 0) :
    d.pDev j t = 0 := by
  have h := (isDeviceBoundFeasible_iff G d).mp hbnd j hj t
  rw [hu, Int.cast_zero, mul_zero, mul_zero] at h
  linarith

/-- An offline producer or consumer (`u = 0`) has zero reactive power injection or withdrawal
under `IsDeviceBoundFeasible`. -/
theorem qDev_eq_zero_of_u_eq_zero (hbnd : IsDeviceBoundFeasible G d)
    {j : Device} (hj : j ∈ G.prDevs ∪ G.csDevs) {t : Fin nTime} (hu : d.u j t = 0) :
    d.qDev j t = 0 := by
  have h := (isDeviceBoundFeasible_iff G d).mp hbnd j hj t
  rw [hu, Int.cast_zero, mul_zero, mul_zero] at h
  linarith

/-- An offline producer or consumer (`u = 0`) provides zero spinning reserve under
`IsReserveFeasible`. -/
theorem pRsv_eq_zero_of_u_eq_zero (hrsv : IsReserveFeasible G d)
    {j : Device} (hj : j ∈ G.prDevs ∪ G.csDevs) {t : Fin nTime} (hu : d.u j t = 0) :
    d.pRsv j t = 0 := by
  have h := ((isReserveFeasible_iff G d).mp hrsv).1 j hj t
  rw [hu, Int.cast_zero, mul_zero] at h
  linarith

/-- Under `IsDeviceBoundFeasible`, nonnegative `G.pMin j t ≤ G.pMax j t` and `0 ≤ d.u j t ≤ 1`
keep real power `d.pDev j t` within `[0, G.pMax j t]`. -/
theorem pDev_mem_Icc_of_nonneg_bounds (hbnd : IsDeviceBoundFeasible G d)
    {j : Device} (hj : j ∈ G.prDevs ∪ G.csDevs) {t : Fin nTime}
    (hpmin : 0 ≤ G.pMin j t) (hp : G.pMin j t ≤ G.pMax j t)
    (hu0 : 0 ≤ d.u j t) (hu1 : d.u j t ≤ 1) :
    d.pDev j t ∈ Set.Icc 0 (G.pMax j t) := by
  obtain ⟨hlo, hhi, -⟩ := (isDeviceBoundFeasible_iff G d).mp hbnd j hj t
  have hu0r : (0 : ℝ) ≤ (d.u j t : ℝ) := by exact_mod_cast hu0
  have hu1r : (d.u j t : ℝ) ≤ 1 := by exact_mod_cast hu1
  have hpmax_nonneg : 0 ≤ G.pMax j t := hpmin.trans hp
  refine ⟨?_, ?_⟩
  · exact (mul_nonneg hpmin hu0r).trans hlo
  · exact hhi.trans (by nlinarith)

/-- Base-case voltage-angle gauge shift `shiftBaseAngles` preserves `IsDiscreteFeasible`. -/
theorem isDiscreteFeasible_shiftBaseAngles (α : Fin nTime → ℝ)
    (hdisc : IsDiscreteFeasible G d) :
    IsDiscreteFeasible G (shiftBaseAngles d α) := by
  simpa only [isDiscreteFeasible_iff, shiftBaseAngles_u, shiftBaseAngles_uSu,
    shiftBaseAngles_uSd, shiftBaseAngles_tau, shiftBaseAngles_phi,
    shiftBaseAngles_pFr, shiftBaseAngles_pTo, shiftBaseAngles_qFr, shiftBaseAngles_qTo,
    shiftBaseAngles_v] using hdisc

/-- Base-case voltage-angle gauge shift `shiftBaseAngles` preserves `IsScheduleFeasible`. -/
theorem isScheduleFeasible_shiftBaseAngles (α : Fin nTime → ℝ)
    (hsched : IsScheduleFeasible G d) :
    IsScheduleFeasible G (shiftBaseAngles d α) := by
  simpa only [isScheduleFeasible_iff, shiftBaseAngles_uSu, shiftBaseAngles_uSd] using hsched

/-- Base-case voltage-angle gauge shift `shiftBaseAngles` preserves `IsDeviceBoundFeasible`. -/
theorem isDeviceBoundFeasible_shiftBaseAngles (α : Fin nTime → ℝ)
    (hbnd : IsDeviceBoundFeasible G d) :
    IsDeviceBoundFeasible G (shiftBaseAngles d α) := by
  simpa only [isDeviceBoundFeasible_iff, shiftBaseAngles_u, shiftBaseAngles_pDev,
    shiftBaseAngles_qDev] using hbnd

/-- Base-case voltage-angle gauge shift `shiftBaseAngles` preserves `IsRampFeasible`. -/
theorem isRampFeasible_shiftBaseAngles (α : Fin nTime → ℝ)
    (hramp : IsRampFeasible G d) :
    IsRampFeasible G (shiftBaseAngles d α) := by
  simpa only [isRampFeasible_iff, shiftBaseAngles_u, shiftBaseAngles_uSu,
    shiftBaseAngles_uSd, shiftBaseAngles_pDev] using hramp

/-- Base-case voltage-angle gauge shift `shiftBaseAngles` preserves `IsPrintedRampFeasible`. -/
theorem isPrintedRampFeasible_shiftBaseAngles (α : Fin nTime → ℝ)
    (hramp : IsPrintedRampFeasible G d) :
    IsPrintedRampFeasible G (shiftBaseAngles d α) := by
  simpa only [isPrintedRampFeasible_iff, shiftBaseAngles_u, shiftBaseAngles_uSu,
    shiftBaseAngles_pDev] using hramp

/-- Base-case voltage-angle gauge shift `shiftBaseAngles` preserves `IsReserveFeasible`. -/
theorem isReserveFeasible_shiftBaseAngles (α : Fin nTime → ℝ)
    (hrsv : IsReserveFeasible G d) :
    IsReserveFeasible G (shiftBaseAngles d α) := by
  simpa only [isReserveFeasible_iff, shiftBaseAngles_u, shiftBaseAngles_pDev,
    shiftBaseAngles_pRsv] using hrsv

end ExtractionAndGauge

end BoundsRampingReserves

/-! ### Canonical Startup and Shutdown Indicator Algebra -/

section CanonicalIndicators

/-- Canonical startup indicator `max 0 (u - uPrev)` associated with commitment transition from
`uPrev` to `u`. -/
def canonicalSu (u uPrev : ℤ) : ℤ := max 0 (u - uPrev)

/-- Canonical shutdown indicator `max 0 (uPrev - u)` associated with commitment transition from
`uPrev` to `u`. -/
def canonicalSd (u uPrev : ℤ) : ℤ := max 0 (uPrev - u)

/-- Definitional unfolding of `canonicalSu`. -/
lemma canonicalSu_def (u uPrev : ℤ) : canonicalSu u uPrev = max 0 (u - uPrev) := rfl

/-- Definitional unfolding of `canonicalSd`. -/
lemma canonicalSd_def (u uPrev : ℤ) : canonicalSd u uPrev = max 0 (uPrev - u) := rfl

/-- Canonical startup indicator is always nonnegative. -/
theorem canonicalSu_nonneg (u uPrev : ℤ) : 0 ≤ canonicalSu u uPrev :=
  le_max_left 0 (u - uPrev)

/-- Canonical shutdown indicator is always nonnegative. -/
theorem canonicalSd_nonneg (u uPrev : ℤ) : 0 ≤ canonicalSd u uPrev :=
  le_max_left 0 (uPrev - u)

/-- For binary commitment states `u, uPrev ∈ {0, 1}`, `canonicalSu u uPrev ∈ {0, 1}`. -/
theorem canonicalSu_mem_zero_one {u uPrev : ℤ}
    (hu : u = 0 ∨ u = 1) (huPrev : uPrev = 0 ∨ uPrev = 1) :
    canonicalSu u uPrev = 0 ∨ canonicalSu u uPrev = 1 := by
  rw [canonicalSu_def]
  rcases hu with rfl | rfl <;> rcases huPrev with rfl | rfl <;> omega

/-- For binary commitment states `u, uPrev ∈ {0, 1}`, `canonicalSd u uPrev ∈ {0, 1}`. -/
theorem canonicalSd_mem_zero_one {u uPrev : ℤ}
    (hu : u = 0 ∨ u = 1) (huPrev : uPrev = 0 ∨ uPrev = 1) :
    canonicalSd u uPrev = 0 ∨ canonicalSd u uPrev = 1 := by
  rw [canonicalSd_def]
  rcases hu with rfl | rfl <;> rcases huPrev with rfl | rfl <;> omega

/-- Commitment difference equals canonical startup minus canonical shutdown. -/
theorem sub_eq_canonicalSu_sub_canonicalSd (u uPrev : ℤ) :
    u - uPrev = canonicalSu u uPrev - canonicalSd u uPrev := by
  rw [canonicalSu_def, canonicalSd_def]
  omega

/-- Canonical startup and shutdown indicators never activate simultaneously. -/
theorem canonicalSu_mul_canonicalSd (u uPrev : ℤ) :
    canonicalSu u uPrev * canonicalSd u uPrev = 0 := by
  rw [canonicalSu_def, canonicalSd_def]
  by_cases h : u ≤ uPrev
  · have hsu : max 0 (u - uPrev) = 0 := max_eq_left (sub_nonpos.mpr h)
    rw [hsu, zero_mul]
  · have hsd : max 0 (uPrev - u) = 0 := max_eq_left (by omega)
    rw [hsd, mul_zero]

/-- Absolute commitment change `|u - uPrev|` equals `canonicalSu + canonicalSd`. -/
theorem abs_sub_eq_canonicalSu_add_canonicalSd (u uPrev : ℤ) :
    |u - uPrev| = canonicalSu u uPrev + canonicalSd u uPrev := by
  rw [canonicalSu_def, canonicalSd_def]
  by_cases h : uPrev ≤ u
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    omega
  · rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]
    omega

/-- Among all nonnegative indicator pairs `(uSu, uSd)` satisfying `u - uPrev = uSu - uSd`, the
canonical pair `(canonicalSu u uPrev, canonicalSd u uPrev)` is componentwise minimal. -/
theorem canonicalSu_sd_le_of_sub_eq {u uPrev uSu uSd : ℤ}
    (hSu : 0 ≤ uSu) (hSd : 0 ≤ uSd) (heq : u - uPrev = uSu - uSd) :
    canonicalSu u uPrev ≤ uSu ∧ canonicalSd u uPrev ≤ uSd := by
  rw [canonicalSu_def, canonicalSd_def]
  constructor <;> omega

/-- Any binary indicator pair `(uSu, uSd)` satisfying `-1 = uSu - uSd` is uniquely forced to
`(0, 1)`. -/
theorem uSu_uSd_eq_of_sub_eq_neg_one {uSu uSd : ℤ}
    (hSu : uSu = 0 ∨ uSu = 1) (hSd : uSd = 0 ∨ uSd = 1) (heq : (-1 : ℤ) = uSu - uSd) :
    uSu = 0 ∧ uSd = 1 := by
  have hSu0 : 0 ≤ uSu := by rcases hSu with rfl | rfl <;> omega
  have hSd0 : 0 ≤ uSd := by rcases hSd with rfl | rfl <;> omega
  have hcanon := canonicalSu_sd_le_of_sub_eq (u := 0) (uPrev := 1) hSu0 hSd0 heq
  rw [canonicalSu_def, canonicalSd_def] at hcanon
  rcases hSu with rfl | rfl <;> rcases hSd with rfl | rfl <;> omega

end CanonicalIndicators

/-! ### Printed Shutdown Ramp Discrepancy and Concrete 3-Bus 2-Period Counterexample -/

section ShutdownCounterexample

section GeneralObstruction

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device] [DecidableEq Device]

/-- Under `IsDiscreteFeasible`, `IsDeviceBoundFeasible`, and the printed ramping constraint
`IsPrintedRampFeasible`, shutting down a producer or consumer from `k` (`u = 1`) to `k + 1`
(`u = 0`) forces `d.pDev j ⟨k, _⟩ ≤ 0`. -/
theorem prev_pDev_nonpos_of_isPrintedRampFeasible_shutdown
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hdisc : IsDiscreteFeasible G d) (hbnd : IsDeviceBoundFeasible G d)
    (hramp : IsPrintedRampFeasible G d)
    {j : Device} (hj : j ∈ G.prDevs ∪ G.csDevs)
    {k : ℕ} (hk : k + 1 < nTime)
    (hu0 : d.u j ⟨k, Nat.lt_of_succ_lt hk⟩ = 1)
    (hu1 : d.u j ⟨k + 1, hk⟩ = 0) :
    d.pDev j ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ 0 := by
  let t0 : Fin nTime := ⟨k, Nat.lt_of_succ_lt hk⟩
  let t1 : Fin nTime := ⟨k + 1, hk⟩
  have hj3 : j ∈ G.prDevs ∪ G.csDevs ∪ G.acDevs := Finset.mem_union_left G.acDevs hj
  have hbin := (((isDiscreteFeasible_iff G d).mp hdisc).2.2.2.1 j hj3 t1)
  have htrans := (((isDiscreteFeasible_iff G d).mp hdisc).2.2.2.2.1 j hj3 t1)
  have hprev : prevOrInit (d.u j) (G.initStatus j) t1 = 1 := by
    change prevOrInit (d.u j) (G.initStatus j) ⟨k + 1, hk⟩ = 1
    rw [prevOrInit_succ, hu0]
  have hneg1 : (-1 : ℤ) = d.uSu j t1 - d.uSd j t1 := by
    rw [hprev, hu1] at htrans
    linarith
  obtain ⟨hsu0, -⟩ := uSu_uSd_eq_of_sub_eq_neg_one hbin.1 hbin.2 hneg1
  have hp1 : d.pDev j t1 = 0 := pDev_eq_zero_of_u_eq_zero hbnd hj hu1
  have hprev_p : prevOrInit (d.pDev j) (G.initPower j) t1 = d.pDev j t0 := by
    change prevOrInit (d.pDev j) (G.initPower j) ⟨k + 1, hk⟩ = d.pDev j ⟨k, _⟩
    rw [prevOrInit_succ]
  have hprinted := ((isPrintedRampFeasible_iff G d).mp hramp j hj t1).1
  rw [hu1, hsu0, Int.cast_zero, mul_zero, mul_zero, add_zero, mul_zero, neg_zero,
    hp1, hprev_p, zero_sub] at hprinted
  linarith

/-- Any shutdown `k → k + 1` of a producer or consumer with strictly positive minimum output
`G.pMin j ⟨k, _⟩ > 0` violates `IsPrintedRampFeasible` whenever `IsDiscreteFeasible` and
`IsDeviceBoundFeasible` hold. -/
theorem shutdown_infeasible_of_isPrintedRampFeasible
    {G : GridNetwork Bus Device Contingency Zone Constraint nTime}
    {d : GridDecision Bus Device Contingency Zone nTime}
    (hdisc : IsDiscreteFeasible G d) (hbnd : IsDeviceBoundFeasible G d)
    {j : Device} (hj : j ∈ G.prDevs ∪ G.csDevs)
    {k : ℕ} (hk : k + 1 < nTime)
    (hu0 : d.u j ⟨k, Nat.lt_of_succ_lt hk⟩ = 1)
    (hu1 : d.u j ⟨k + 1, hk⟩ = 0)
    (hpmin : 0 < G.pMin j ⟨k, Nat.lt_of_succ_lt hk⟩) :
    ¬ IsPrintedRampFeasible G d := by
  intro hramp
  have hle0 := prev_pDev_nonpos_of_isPrintedRampFeasible_shutdown hdisc hbnd hramp hj hk hu0 hu1
  have hge := ((isDeviceBoundFeasible_iff G d).mp hbnd j hj ⟨k, Nat.lt_of_succ_lt hk⟩).1
  rw [hu0, Int.cast_one, mul_one] at hge
  linarith

end GeneralObstruction

section Witness

private def shutdownKind : Fin 5 → DeviceKind
  | 0 => .producer
  | 1 => .consumer
  | 2 => .shunt
  | 3 => .acBranch
  | 4 => .dcBranch

private def shutdownBusOf : Fin 5 → Fin 3
  | 0 => 0
  | 1 => 2
  | _ => 1

private def shutdownFromBus : Fin 5 → Fin 3
  | 3 => 0
  | 4 => 1
  | _ => 0

private def shutdownToBus : Fin 5 → Fin 3
  | 3 => 1
  | 4 => 2
  | _ => 1

private noncomputable def fin3ShutdownGrid :
    GridNetwork (Fin 3) (Fin 5) (Fin 1) (Fin 1) (Fin 1) 2 where
  deviceKind := shutdownKind
  busOf := shutdownBusOf
  fromBus := shutdownFromBus
  toBus := shutdownToBus
  outagedBranch := fun _ ↦ 3
  inZoneDevs := fun _ ↦ {0, 1}
  mustRun := fun _ ↦ {0}
  forcedOutage := fun _ ↦ ∅
  downtimeWindow := fun _ _ ↦ ∅
  uptimeWindow := fun _ _ ↦ ∅
  suConstraints := fun _ ↦ {0}
  sdConstraints := fun _ ↦ {0}
  enConstraints := fun _ ↦ {0}
  suWindow := fun _ ↦ Finset.univ
  sdWindow := fun _ ↦ Finset.univ
  initStatus := fun _ ↦ 1
  shuntMin := fun _ ↦ 0
  shuntMax := fun _ ↦ 2
  tauMin := fun _ ↦ 0.9
  tauMax := fun _ ↦ 1.1
  phiMin := fun _ ↦ -0.2
  phiMax := fun _ ↦ 0.2
  dcPMax := fun _ ↦ 50
  dcQMinFr := fun _ ↦ -30
  dcQMaxFr := fun _ ↦ 30
  dcQMinTo := fun _ ↦ -30
  dcQMaxTo := fun _ ↦ 30
  vMin := fun _ ↦ 0.9
  vMax := fun _ ↦ 1.1
  suMax := fun _ _ ↦ 1
  sdMax := fun _ _ ↦ 1
  pMin := fun _ _ ↦ 10
  pMax := fun _ _ ↦ 100
  qMin := fun _ _ ↦ -30
  qMax := fun _ _ ↦ 30
  rsvMax := fun _ _ ↦ 10
  initPower := fun _ ↦ 20
  rampUp := fun _ ↦ 30
  rampDown := fun _ ↦ 30
  rampSu := fun _ ↦ 20
  rampSd := fun _ ↦ 20
  yShunt := fun _ ↦ (1 / 10 : ℂ) + (-1 / 2 : ℂ) * Complex.I
  ySeries := fun _ ↦ (-20 : ℂ) * Complex.I
  yFrom := fun _ ↦ 0
  yTo := fun _ ↦ 0
  bSeries := fun _ ↦ -20
  slackFactor := uniformSlackFactor (Fin 3)
  duration := fun _ ↦ 1
  rsvCost := fun _ ↦ 1
  suCost := fun _ ↦ 10
  sdCost := fun _ ↦ 5
  onCost := fun _ ↦ 2
  pPenalty := 1000
  qPenalty := 1000
  sPenalty := 1000
  swCost := 10
  enPenalty := 500
  zoneRsvPenalty := fun _ ↦ 500
  reserveFactor := fun _ ↦ 0.1
  sMax := fun _ ↦ 100
  sMaxCtg := fun _ ↦ 120
  enConst := fun _ _ ↦ 0
  enCoeff := fun _ _ _ ↦ 1
  energyFn := fun _ _ p ↦ 20 * p
  energyDomMin := fun _ _ ↦ 0
  energyDomMax := fun _ _ ↦ 100

private noncomputable def fin3ShutdownDecision :
    GridDecision (Fin 3) (Fin 5) (Fin 1) (Fin 1) 2 where
  v := fun _ _ ↦ 1
  θ := fun i t ↦ if i = 0 ∧ t = 0 then Real.pi / 2 else 0
  w := fun i t ↦ if i = 0 ∧ t = 0 then Complex.I else 1
  pBus := fun _ _ ↦ 0
  qBus := fun _ _ ↦ 0
  sBus := fun _ _ ↦ 0
  pDev := fun j t ↦ if (j = 0 ∨ j = 1) ∧ t = 0 then 20 else 0
  qDev := fun j t ↦ if j = 0 ∧ t = 0 then 20 else 0
  sDev := fun j t ↦
    if j = 0 ∧ t = 0 then (20 : ℂ) + (20 : ℂ) * Complex.I
    else if j = 1 ∧ t = 0 then (20 : ℂ)
    else 0
  pFr := fun j t ↦ if (j = 3 ∨ j = 4) ∧ t = 0 then 20 else 0
  qFr := fun j t ↦
    if j = 3 ∧ t = 0 then 20
    else if j = 4 ∧ t = 0 then -20
    else 0
  pTo := fun j t ↦ if (j = 3 ∨ j = 4) ∧ t = 0 then -20 else 0
  qTo := fun j t ↦ if j = 3 ∧ t = 0 then 20 else 0
  sFr := fun j t ↦
    if j = 3 ∧ t = 0 then (20 : ℂ) + (20 : ℂ) * Complex.I
    else if j = 4 ∧ t = 0 then (20 : ℂ) - (20 : ℂ) * Complex.I
    else 0
  sTo := fun j t ↦
    if j = 3 ∧ t = 0 then (-20 : ℂ) + (20 : ℂ) * Complex.I
    else if j = 4 ∧ t = 0 then (-20 : ℂ)
    else 0
  tau := fun _ _ ↦ 1
  phi := fun _ _ ↦ 0
  nu := fun _ _ ↦ 1
  u := fun j t ↦ if j = 2 then 0 else if (j = 0 ∨ j = 1) ∧ t = 1 then 0 else 1
  uSu := fun _ _ ↦ 0
  uSd := fun j t ↦ if (j = 0 ∨ j = 1) ∧ t = 1 then 1 else 0
  pRsv := fun j t ↦ if (j = 0 ∨ j = 1) ∧ t = 0 then 5 else 0
  pRsvReq := fun _ _ ↦ 0
  pRsvShort := fun _ _ ↦ 0
  thetaCtg := fun _ _ _ ↦ 0
  pCtg := fun _ _ _ ↦ 0
  pSlack := fun _ ↦ 0

private lemma fin3ShutdownGrid_busDevs (i : Fin 3) :
    fin3ShutdownGrid.busDevs i = match i with | 0 => {0} | 1 => {2} | 2 => {1} := by
  ext j
  rw [mem_busDevs]
  fin_cases i <;> fin_cases j <;> simp [fin3ShutdownGrid, shutdownKind, shutdownBusOf]

private lemma fin3ShutdownGrid_fromBranches (i : Fin 3) :
    fin3ShutdownGrid.fromBranches i = match i with | 0 => {3} | 1 => {4} | 2 => ∅ := by
  ext j
  rw [mem_fromBranches]
  fin_cases i <;> fin_cases j <;> simp [fin3ShutdownGrid, shutdownKind, shutdownFromBus]

private lemma fin3ShutdownGrid_toBranches (i : Fin 3) :
    fin3ShutdownGrid.toBranches i = match i with | 0 => ∅ | 1 => {3} | 2 => {4} := by
  ext j
  rw [mem_toBranches]
  fin_cases i <;> fin_cases j <;> simp [fin3ShutdownGrid, shutdownKind, shutdownToBus]

private lemma fin3Shutdown_isCoordinateFeasible :
    IsCoordinateFeasible fin3ShutdownGrid fin3ShutdownDecision := by
  rw [isCoordinateFeasible_iff]
  refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun j hj t ↦ ?_, fun j hj t ↦ ?_, fun j hj t ↦ ?_⟩
  · fin_cases t <;> fin_cases i <;>
      · apply Complex.ext <;> simp [fin3ShutdownDecision]
  · fin_cases t <;> fin_cases i <;> simp [fin3ShutdownDecision]
  · rw [mem_nonBranchDevs] at hj
    fin_cases j
    · fin_cases t <;> · apply Complex.ext <;> simp [fin3ShutdownDecision]
    · fin_cases t <;> simp [fin3ShutdownDecision]
    · fin_cases t <;> simp [fin3ShutdownDecision]
    · simp [fin3ShutdownGrid, shutdownKind] at hj
    · simp [fin3ShutdownGrid, shutdownKind] at hj
  · rw [mem_branchDevs] at hj
    fin_cases j
    · simp [fin3ShutdownGrid, shutdownKind] at hj
    · simp [fin3ShutdownGrid, shutdownKind] at hj
    · simp [fin3ShutdownGrid, shutdownKind] at hj
    · fin_cases t <;> constructor <;>
        · apply Complex.ext <;> simp [fin3ShutdownDecision]
    · fin_cases t <;> constructor <;>
        · apply Complex.ext <;> simp [fin3ShutdownDecision]
  · rw [mem_acDevs] at hj
    fin_cases j <;> simp [fin3ShutdownGrid, shutdownKind] at hj
    fin_cases t <;> simp [fin3ShutdownDecision]

private lemma fin3Shutdown_isPowerFlowFeasible
    (hpr : fin3ShutdownGrid.prDevs = {0})
    (hcs : fin3ShutdownGrid.csDevs = {1})
    (hsh : fin3ShutdownGrid.shDevs = {2})
    (hac : fin3ShutdownGrid.acDevs = {3}) :
    IsPowerFlowFeasible fin3ShutdownGrid fin3ShutdownDecision := by
  rw [isPowerFlowFeasible_iff]
  refine ⟨fun j hj t ↦ ?_, fun j hj t ↦ ?_, fun i t ↦ ?_⟩
  · rw [hsh, Finset.mem_singleton] at hj
    subst hj
    rw [shuntPower_def]
    fin_cases t <;> simp [fin3ShutdownDecision]
  · rw [hac, Finset.mem_singleton] at hj
    subst hj
    refine ⟨by norm_num [fin3ShutdownDecision], ?_, ?_⟩
    · rw [acBranchFlow_def]
      fin_cases t
      · apply Complex.ext <;>
          · simp [fin3ShutdownGrid, fin3ShutdownDecision, shutdownFromBus, shutdownToBus]
      · simp [fin3ShutdownGrid, fin3ShutdownDecision, shutdownFromBus, shutdownToBus]
    · rw [acBranchFlow_def]
      fin_cases t
      · apply Complex.ext <;>
          · simp [fin3ShutdownGrid, fin3ShutdownDecision, shutdownFromBus, shutdownToBus]
      · simp [fin3ShutdownGrid, fin3ShutdownDecision, shutdownFromBus, shutdownToBus]
  · rw [hcs, hsh, hpr, fin3ShutdownGrid_busDevs, fin3ShutdownGrid_fromBranches,
      fin3ShutdownGrid_toBranches]
    fin_cases t <;> fin_cases i <;>
      · apply Complex.ext <;> simp [fin3ShutdownDecision]

private lemma fin3Shutdown_isDiscreteFeasible :
    IsDiscreteFeasible fin3ShutdownGrid fin3ShutdownDecision := by
  rw [isDiscreteFeasible_iff]
  refine ⟨fun j hj t ↦ ?_, fun j hj t ht ↦ ?_, fun j hj t ht ↦ ?_,
    fun j hj t ↦ ?_, fun j hj t ↦ ?_, fun j hj t ↦ ?_,
    fun j hj t ↦ ?_, fun j hj t ↦ ?_, fun i t ↦ ?_⟩
  · fin_cases j <;> fin_cases t <;> simp [fin3ShutdownDecision]
  · simp only [Finset.mem_union, mem_prDevs, mem_csDevs] at hj
    simp only [fin3ShutdownGrid, Finset.mem_singleton] at ht
    subst ht
    fin_cases j
    · simp [fin3ShutdownDecision]
    · simp [fin3ShutdownDecision]
    all_goals simp [fin3ShutdownGrid, shutdownKind] at hj
  · simp [fin3ShutdownGrid] at ht
  · fin_cases j <;> fin_cases t <;> simp [fin3ShutdownDecision]
  · simp only [Finset.mem_union, mem_prDevs, mem_csDevs, mem_acDevs] at hj
    fin_cases j
    · fin_cases t
      · rw [prevOrInit_zero]; simp [fin3ShutdownGrid, fin3ShutdownDecision]
      · rw [prevOrInit_succ]; simp [fin3ShutdownDecision]
    · fin_cases t
      · rw [prevOrInit_zero]; simp [fin3ShutdownGrid, fin3ShutdownDecision]
      · rw [prevOrInit_succ]; simp [fin3ShutdownDecision]
    · simp [fin3ShutdownGrid, shutdownKind] at hj
    · fin_cases t
      · rw [prevOrInit_zero]; simp [fin3ShutdownGrid, fin3ShutdownDecision]
      · rw [prevOrInit_succ]; simp [fin3ShutdownDecision]
    · simp [fin3ShutdownGrid, shutdownKind] at hj
  · rw [mem_shDevs] at hj
    fin_cases j
    · simp [fin3ShutdownGrid, shutdownKind] at hj
    · simp [fin3ShutdownGrid, shutdownKind] at hj
    · fin_cases t <;> simp [fin3ShutdownGrid, fin3ShutdownDecision]
    all_goals simp [fin3ShutdownGrid, shutdownKind] at hj
  · fin_cases t <;> · dsimp [fin3ShutdownGrid, fin3ShutdownDecision]; norm_num
  · fin_cases j <;> fin_cases t <;>
      · dsimp [fin3ShutdownGrid, fin3ShutdownDecision]; norm_num
  · dsimp [fin3ShutdownGrid, fin3ShutdownDecision]; norm_num

private lemma fin3Shutdown_isScheduleFeasible :
    IsScheduleFeasible fin3ShutdownGrid fin3ShutdownDecision := by
  rw [isScheduleFeasible_iff]
  refine ⟨fun j hj e he ↦ ?_, fun j hj e he ↦ ?_, fun j hj t ↦ ?_, fun j hj t ↦ ?_⟩
  · simp [fin3ShutdownGrid, fin3ShutdownDecision]
  · fin_cases j <;> simp [fin3ShutdownGrid, fin3ShutdownDecision]
  · simp [fin3ShutdownGrid, fin3ShutdownDecision]
  · fin_cases j <;> fin_cases t <;> simp [fin3ShutdownGrid, fin3ShutdownDecision]

private lemma fin3Shutdown_isDeviceBoundFeasible :
    IsDeviceBoundFeasible fin3ShutdownGrid fin3ShutdownDecision := by
  rw [isDeviceBoundFeasible_iff]
  intro j hj t
  simp only [Finset.mem_union, mem_prDevs, mem_csDevs] at hj
  fin_cases j
  · fin_cases t <;> · dsimp [fin3ShutdownGrid, fin3ShutdownDecision]; norm_num
  · fin_cases t <;> · dsimp [fin3ShutdownGrid, fin3ShutdownDecision]; norm_num
  all_goals simp [fin3ShutdownGrid, shutdownKind] at hj

private lemma fin3Shutdown_isReserveFeasible :
    IsReserveFeasible fin3ShutdownGrid fin3ShutdownDecision := by
  rw [isReserveFeasible_iff]
  refine ⟨fun j hj t ↦ ?_, fun j hj t ↦ ?_, fun j hj t ↦ ?_⟩
  · fin_cases j <;> fin_cases t <;>
      · dsimp [fin3ShutdownGrid, fin3ShutdownDecision]; norm_num
  · rw [mem_prDevs] at hj
    fin_cases j
    · fin_cases t <;> · dsimp [fin3ShutdownGrid, fin3ShutdownDecision]; norm_num
    all_goals simp [fin3ShutdownGrid, shutdownKind] at hj
  · rw [mem_csDevs] at hj
    fin_cases j
    · simp [fin3ShutdownGrid, shutdownKind] at hj
    · fin_cases t <;> · dsimp [fin3ShutdownGrid, fin3ShutdownDecision]; norm_num
    all_goals simp [fin3ShutdownGrid, shutdownKind] at hj

private lemma fin3Shutdown_isRampFeasible :
    IsRampFeasible fin3ShutdownGrid fin3ShutdownDecision := by
  rw [isRampFeasible_iff]
  intro j hj t
  simp only [Finset.mem_union, mem_prDevs, mem_csDevs] at hj
  fin_cases j
  · fin_cases t
    · rw [prevOrInit_zero]
      dsimp [fin3ShutdownGrid, fin3ShutdownDecision]; norm_num
    · rw [prevOrInit_succ]
      dsimp [fin3ShutdownGrid, fin3ShutdownDecision]; norm_num
  · fin_cases t
    · rw [prevOrInit_zero]
      dsimp [fin3ShutdownGrid, fin3ShutdownDecision]; norm_num
    · rw [prevOrInit_succ]
      dsimp [fin3ShutdownGrid, fin3ShutdownDecision]; norm_num
  all_goals simp [fin3ShutdownGrid, shutdownKind] at hj

/-- Concrete non-degenerate 3-bus 2-period witness establishing the printed shutdown ramp
discrepancy:
1) `fin3ShutdownDecision` satisfies every standing network, power-flow, discrete, scheduling,
   device-bound, reserve, and repaired ramping constraint while shutting generator `0` down at
   `t = 1`.
2) Every decision `d'` satisfying `IsDiscreteFeasible`, `IsDeviceBoundFeasible`, `d'.u 0 0 = 1`,
   and `d'.u 0 1 = 0` fails `IsPrintedRampFeasible`. -/
theorem exists_shutdown_infeasible_printedRampFeasible :
    ∃ (G : GridNetwork (Fin 3) (Fin 5) (Fin 1) (Fin 1) (Fin 1) 2)
      (d : GridDecision (Fin 3) (Fin 5) (Fin 1) (Fin 1) 2),
      G.prDevs = {0} ∧ G.csDevs = {1} ∧ G.shDevs = {2} ∧
      G.acDevs = {3} ∧ G.dcDevs = {4} ∧
      IsUniformSlack G ∧ IsConsistentSusceptance G ∧ IsBranchOutage G ∧
      IsPositiveDurations G ∧ IsPassiveNetwork G ∧
      G.pMin 0 0 = 10 ∧ G.pMax 0 0 = 100 ∧ G.initPower 0 = 20 ∧
      G.rampDown 0 = 30 ∧ G.rampSd 0 = 20 ∧
      (∀ t : Fin 2, G.duration t = 1) ∧
      IsCoordinateFeasible G d ∧ IsPowerFlowFeasible G d ∧
      IsDiscreteFeasible G d ∧ IsScheduleFeasible G d ∧
      IsDeviceBoundFeasible G d ∧ IsReserveFeasible G d ∧ IsRampFeasible G d ∧
      d.u 0 0 = 1 ∧ d.pDev 0 0 = 20 ∧
      d.u 0 1 = 0 ∧ d.pDev 0 1 = 0 ∧ d.uSu 0 1 = 0 ∧ d.uSd 0 1 = 1 ∧
      ∀ d' : GridDecision (Fin 3) (Fin 5) (Fin 1) (Fin 1) 2,
        IsDiscreteFeasible G d' → IsDeviceBoundFeasible G d' →
        d'.u 0 0 = 1 → d'.u 0 1 = 0 →
        ¬ IsPrintedRampFeasible G d' := by
  have hpr : fin3ShutdownGrid.prDevs = {0} := by
    ext j; rw [mem_prDevs, Finset.mem_singleton]; fin_cases j <;> decide
  have hcs : fin3ShutdownGrid.csDevs = {1} := by
    ext j; rw [mem_csDevs, Finset.mem_singleton]; fin_cases j <;> decide
  have hsh : fin3ShutdownGrid.shDevs = {2} := by
    ext j; rw [mem_shDevs, Finset.mem_singleton]; fin_cases j <;> decide
  have hac : fin3ShutdownGrid.acDevs = {3} := by
    ext j; rw [mem_acDevs, Finset.mem_singleton]; fin_cases j <;> decide
  have hdc : fin3ShutdownGrid.dcDevs = {4} := by
    ext j; rw [mem_dcDevs, Finset.mem_singleton]; fin_cases j <;> decide
  have hslack : IsUniformSlack fin3ShutdownGrid := by
    rw [isUniformSlack_iff]; intro _; rfl
  have hsusc : IsConsistentSusceptance fin3ShutdownGrid := by
    rw [isConsistentSusceptance_iff]
    intro j _
    dsimp [fin3ShutdownGrid]
    simp
  have hout : IsBranchOutage fin3ShutdownGrid := by
    rw [isBranchOutage_iff]
    intro _
    left
    rfl
  have hdur : IsPositiveDurations fin3ShutdownGrid := by
    rw [isPositiveDurations_iff]
    intro _
    dsimp [fin3ShutdownGrid]
    norm_num
  have hpass : IsPassiveNetwork fin3ShutdownGrid := by
    rw [isPassiveNetwork_iff]
    refine ⟨fun j _ ↦ ?_, fun j _ ↦ ⟨?_, ?_, ?_⟩⟩ <;>
      · dsimp [fin3ShutdownGrid]; norm_num
  refine ⟨fin3ShutdownGrid, fin3ShutdownDecision, hpr, hcs, hsh, hac, hdc,
    hslack, hsusc, hout, hdur, hpass, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl,
    fin3Shutdown_isCoordinateFeasible, fin3Shutdown_isPowerFlowFeasible hpr hcs hsh hac,
    fin3Shutdown_isDiscreteFeasible, fin3Shutdown_isScheduleFeasible,
    fin3Shutdown_isDeviceBoundFeasible, fin3Shutdown_isReserveFeasible,
    fin3Shutdown_isRampFeasible, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [fin3ShutdownDecision]
  · simp [fin3ShutdownDecision]
  · simp [fin3ShutdownDecision]
  · simp [fin3ShutdownDecision]
  · simp [fin3ShutdownDecision]
  · simp [fin3ShutdownDecision]
  · intro d' hdisc' hbnd' hu0' hu1'
    have hj0 : (0 : Fin 5) ∈ fin3ShutdownGrid.prDevs ∪ fin3ShutdownGrid.csDevs :=
      Finset.mem_union_left _ (hpr ▸ Finset.mem_singleton_self 0)
    have hpmin0 : (0 : ℝ) < fin3ShutdownGrid.pMin 0 0 := by
      dsimp [fin3ShutdownGrid]; norm_num
    exact shutdown_infeasible_of_isPrintedRampFeasible hdisc' hbnd' hj0 (k := 0) (by decide)
      hu0' hu1' hpmin0

end Witness

end ShutdownCounterexample

end Papers.arxiv_2411_12033
