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

public import PaperLib.Optimization.IntegerProgramming.RectanglePacking.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Continuous-Time Position Allocation Problem (PAP) MILP Formulation

Formalization of Section 2 of Alexander Brown, Greg Droge, and Jacob Gunther, "A Position
Allocation Approach to the Scheduling of Battery-Electric Bus Charging" (`arXiv:2405.11365v1`),
modeling continuous-time and continuous-space charger allocation as a mixed-integer linear program
(MILP) via two-dimensional axis-aligned rectangle packing.

## Main declarations

- **PAP problem instance and objective**: `PAPInstance`, `PAPInstance.IsValid`,
  `papObjective`, `papObjective_def`, `papObjective_eq_waiting_plus_service`,
  `papObjective_le_of_le`.
- **Printed Section 2.2 PAP constraints Eq. `(2a)`–`(2i)` and inscribed PAP constraints**:
  `IsPrintedPAPFeasible`, `isPrintedPAPFeasible_def`, `isPrintedPAPFeasible_iff`,
  `IsInscribedPAPFeasible`, `isInscribedPAPFeasible_def`, `isInscribedPAPFeasible_iff`,
  `IsInscribedPAPFeasible.toIsPrintedPAPFeasible`.
- **Spatiotemporal soundness, exact geometric characterization, and Eq. `(2i)` boundary analysis**:
  `IsPrintedPAPFeasible.time_bounds`, `IsPrintedPAPFeasible.disjoint_axisRect`,
  `IsPrintedPAPFeasible.pairwise_disjoint_axisRect`,
  `exists_isInscribedPAPFeasible_iff_disjoint`,
  `printed_pap_eq2i_overflow_and_incompleteness`, `twoVehiclePAP_feasible_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.11365v1`):

- Section 2, Section 2.2: `PAPInstance`, `PAPInstance.IsValid`.
- Eq. `(1)`: `papObjective`, `papObjective_eq_waiting_plus_service`,
  `papObjective_le_of_le`.
- Eq. `(2)` (`(2a)`–`(2i)`):
  `IsPrintedPAPFeasible`, `IsInscribedPAPFeasible`, `IsPrintedPAPFeasible.time_bounds`,
  `IsPrintedPAPFeasible.disjoint_axisRect`, `exists_isInscribedPAPFeasible_iff_disjoint`,
  `printed_pap_eq2i_overflow_and_incompleteness`, and `twoVehiclePAP_feasible_witness`.

## Formalization Notes

- **Charger-bar upper boundary in Eq. `(2i)`**: Section 2.2 Eq. `(2i)`
  constrains the vehicle starting position on the continuous charger strip $[0, L]$ via
  $v_i \in [0, L]$ rather than $v_i + l_i \le L$. When a vehicle of positive width $l_i > 0$ has
  $L - l_i < v_i \le L$, its spatial footprint $[v_i, v_i + l_i)$ protrudes past $L$, and the
  inactive vertical Big-$M$ constraint `(2b)` ($v_j - v_i - l_i - (\psi_{ij} - 1)L \ge 0$ at
  $\psi_{ij} = 0$) fails even for geometrically disjoint vehicles (`v_j = 0`). Both the literal
  printed system (`IsPrintedPAPFeasible`) and the inscribed system (`IsInscribedPAPFeasible`,
  enforcing $v_i + l_i \le L$) are formalized, together with the explicit counterexample
  `printed_pap_eq2i_overflow_and_incompleteness`.
- **Implicit off-diagonal scope $i \ne j$**: Pairwise ordering constraints `(2a)`–`(2e)` require
  $i \ne j$ (as established in `PaperLib.Optimization.not_exists_diagonal_rect_indicators`).
-/

public section

namespace Papers.arxiv_2405_11365

open Optimization PaperLib.Optimization

/-! ### 1. PAP problem instance and turnaround-time objective -/

section PAPDefinition

/-- Input parameters of the continuous-time Position Allocation Problem (PAP) with `nV` vehicle
visits, continuous charger strip length `chargerLength` ($L$), planning horizon `horizon` ($T$),
arrival times `arrivalTime` ($a_i$), predefined charge durations `chargeTime` ($s_i$), and
vehicle widths `vehicleWidth` ($l_i$). -/
@[ext]
structure PAPInstance (nV : ℕ) where
  /-- Length $L$ of the continuous charger bar. -/
  chargerLength : ℝ
  /-- Planning time horizon $T$. -/
  horizon : ℝ
  /-- Arrival time $a_i$ of vehicle visit `i`. -/
  arrivalTime : Fin nV → ℝ
  /-- Required service (charge) duration $s_i$ of vehicle visit `i`. -/
  chargeTime : Fin nV → ℝ
  /-- Physical spatial width $l_i$ occupied on the charger bar by vehicle visit `i`. -/
  vehicleWidth : Fin nV → ℝ

/-- Standing parameter validity for a `PAPInstance nV`: nonnegative dimensions and box bounds
`0 ≤ a_i`, `0 ≤ s_i`, `a_i + s_i ≤ T`, and `0 ≤ l_i ≤ L` for every visit `i`. -/
@[expose] def PAPInstance.IsValid {nV : ℕ} (P : PAPInstance nV) : Prop :=
  0 ≤ P.horizon ∧ 0 ≤ P.chargerLength ∧
  ∀ i : Fin nV,
    0 ≤ P.arrivalTime i ∧
    0 ≤ P.chargeTime i ∧
    P.arrivalTime i + P.chargeTime i ≤ P.horizon ∧
    0 ≤ P.vehicleWidth i ∧
    P.vehicleWidth i ≤ P.chargerLength

lemma PAPInstance.isValid_def {nV : ℕ} (P : PAPInstance nV) :
    P.IsValid =
      (0 ≤ P.horizon ∧ 0 ≤ P.chargerLength ∧
        ∀ i : Fin nV,
          0 ≤ P.arrivalTime i ∧
          0 ≤ P.chargeTime i ∧
          P.arrivalTime i + P.chargeTime i ≤ P.horizon ∧
          0 ≤ P.vehicleWidth i ∧
          P.vehicleWidth i ≤ P.chargerLength) := rfl

@[simp, grind =]
lemma PAPInstance.isValid_iff {nV : ℕ} (P : PAPInstance nV) :
    P.IsValid ↔
      0 ≤ P.horizon ∧ 0 ≤ P.chargerLength ∧
      ∀ i : Fin nV,
        0 ≤ P.arrivalTime i ∧
        0 ≤ P.chargeTime i ∧
        P.arrivalTime i + P.chargeTime i ≤ P.horizon ∧
        0 ≤ P.vehicleWidth i ∧
        P.vehicleWidth i ≤ P.chargerLength := by rfl

/-- Section 2.2 Eq. `(1)` PAP objective: total turnaround time
`∑ i, (d i - P.arrivalTime i)` across all `nV` visits. -/
@[expose] def papObjective {nV : ℕ} (P : PAPInstance nV) (d : Fin nV → ℝ) : ℝ :=
  ∑ i : Fin nV, (d i - P.arrivalTime i)

lemma papObjective_def {nV : ℕ} (P : PAPInstance nV) (d : Fin nV → ℝ) :
    papObjective P d = ∑ i : Fin nV, (d i - P.arrivalTime i) := rfl

/-- Waiting-plus-service decomposition of the PAP objective: when `P.chargeTime i + u i = d i`
(Eq. `(2f)`), total turnaround time equals total waiting time `∑ i, (u i - P.arrivalTime i)` plus
the fixed total service time `∑ i, P.chargeTime i`. -/
theorem papObjective_eq_waiting_plus_service {nV : ℕ} (P : PAPInstance nV)
    {u d : Fin nV → ℝ} (hdet : ∀ i : Fin nV, P.chargeTime i + u i = d i) :
    papObjective P d =
      (∑ i : Fin nV, (u i - P.arrivalTime i)) + ∑ i : Fin nV, P.chargeTime i := by
  rw [papObjective_def P d, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  linarith [hdet i]

/-- Monotonicity of the PAP objective in start times `u`: if two schedules satisfy `s_i + u_i = d_i`
and `u_i ≤ u'_i` for every visit `i`, then `papObjective P d ≤ papObjective P d'`. -/
theorem papObjective_le_of_le {nV : ℕ} (P : PAPInstance nV)
    {u d u' d' : Fin nV → ℝ}
    (hdet : ∀ i : Fin nV, P.chargeTime i + u i = d i)
    (hdet' : ∀ i : Fin nV, P.chargeTime i + u' i = d' i)
    (hle : ∀ i : Fin nV, u i ≤ u' i) :
    papObjective P d ≤ papObjective P d' := by
  rw [papObjective_eq_waiting_plus_service P hdet, papObjective_eq_waiting_plus_service P hdet']
  exact add_le_add_left (Finset.sum_le_sum fun i _ ↦ sub_le_sub_right (hle i) _) _

end PAPDefinition

/-! ### 2. Printed Section 2.2 PAP constraints and inscribed PAP formulation -/

section PAPFeasibility

/-- Literal printed Section 2.2 PAP constraint system Eq. `(2a)`–`(2i)`,
combining the four-way disjunctive rectangle-packing constraints `IsRectPackingBigM` with
`s_i + u_i = d_i` (`(2f)`), `a_i ≤ u_i ≤ T - s_i` (`(2g)`), and `v_i ∈ [0, L]` (`(2i)`). -/
@[expose] def IsPrintedPAPFeasible {nV : ℕ} (P : PAPInstance nV)
    (u d v : Fin nV → ℝ) (σ ψ : Fin nV → Fin nV → ℝ) : Prop :=
  IsRectPackingBigM P.horizon P.chargerLength P.chargeTime P.vehicleWidth u v σ ψ ∧
  (∀ i : Fin nV,
    P.chargeTime i + u i = d i ∧
    P.arrivalTime i ≤ u i ∧
    u i ≤ P.horizon - P.chargeTime i ∧
    v i ∈ Set.Icc 0 P.chargerLength)

lemma isPrintedPAPFeasible_def {nV : ℕ} (P : PAPInstance nV)
    (u d v : Fin nV → ℝ) (σ ψ : Fin nV → Fin nV → ℝ) :
    IsPrintedPAPFeasible P u d v σ ψ =
      (IsRectPackingBigM P.horizon P.chargerLength P.chargeTime P.vehicleWidth u v σ ψ ∧
        ∀ i : Fin nV,
          P.chargeTime i + u i = d i ∧
          P.arrivalTime i ≤ u i ∧
          u i ≤ P.horizon - P.chargeTime i ∧
          v i ∈ Set.Icc 0 P.chargerLength) := rfl

@[simp, grind =]
lemma isPrintedPAPFeasible_iff {nV : ℕ} (P : PAPInstance nV)
    (u d v : Fin nV → ℝ) (σ ψ : Fin nV → Fin nV → ℝ) :
    IsPrintedPAPFeasible P u d v σ ψ ↔
      IsRectPackingBigM P.horizon P.chargerLength P.chargeTime P.vehicleWidth u v σ ψ ∧
      (∀ i : Fin nV,
        P.chargeTime i + u i = d i ∧
        P.arrivalTime i ≤ u i ∧
        u i ≤ P.horizon - P.chargeTime i ∧
        v i ∈ Set.Icc 0 P.chargerLength) := by rfl

/-- Strengthened container-inscribed PAP constraint system replacing `v_i ∈ [0, L]` in Eq. `(2i)`
with `0 ≤ v_i` and `v_i + l_i ≤ L` (`FitsInBox2D`). -/
@[expose] def IsInscribedPAPFeasible {nV : ℕ} (P : PAPInstance nV)
    (u d v : Fin nV → ℝ) (σ ψ : Fin nV → Fin nV → ℝ) : Prop :=
  IsRectPackingBigM P.horizon P.chargerLength P.chargeTime P.vehicleWidth u v σ ψ ∧
  (∀ i : Fin nV,
    P.chargeTime i + u i = d i ∧
    P.arrivalTime i ≤ u i ∧
    FitsInBox2D P.horizon P.chargerLength (u i) (v i) (P.chargeTime i) (P.vehicleWidth i))

lemma isInscribedPAPFeasible_def {nV : ℕ} (P : PAPInstance nV)
    (u d v : Fin nV → ℝ) (σ ψ : Fin nV → Fin nV → ℝ) :
    IsInscribedPAPFeasible P u d v σ ψ =
      (IsRectPackingBigM P.horizon P.chargerLength P.chargeTime P.vehicleWidth u v σ ψ ∧
        ∀ i : Fin nV,
          P.chargeTime i + u i = d i ∧
          P.arrivalTime i ≤ u i ∧
          FitsInBox2D P.horizon P.chargerLength (u i) (v i) (P.chargeTime i) (P.vehicleWidth i)) :=
  rfl

@[simp, grind =]
lemma isInscribedPAPFeasible_iff {nV : ℕ} (P : PAPInstance nV)
    (u d v : Fin nV → ℝ) (σ ψ : Fin nV → Fin nV → ℝ) :
    IsInscribedPAPFeasible P u d v σ ψ ↔
      IsRectPackingBigM P.horizon P.chargerLength P.chargeTime P.vehicleWidth u v σ ψ ∧
      (∀ i : Fin nV,
        P.chargeTime i + u i = d i ∧
        P.arrivalTime i ≤ u i ∧
        FitsInBox2D P.horizon P.chargerLength (u i) (v i) (P.chargeTime i) (P.vehicleWidth i)) :=
  by rfl

/-- Every inscribed PAP solution satisfies `IsPrintedPAPFeasible` whenever vehicle widths are
nonnegative (`0 ≤ P.vehicleWidth i`). -/
theorem IsInscribedPAPFeasible.toIsPrintedPAPFeasible {nV : ℕ} {P : PAPInstance nV}
    {u d v : Fin nV → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsInscribedPAPFeasible P u d v σ ψ) (hl : ∀ i : Fin nV, 0 ≤ P.vehicleWidth i) :
    IsPrintedPAPFeasible P u d v σ ψ := by
  obtain ⟨hpack, hvisit⟩ := (isInscribedPAPFeasible_iff P u d v σ ψ).mp h
  refine (isPrintedPAPFeasible_iff P u d v σ ψ).mpr ⟨hpack, fun i ↦ ?_⟩
  obtain ⟨hdet, ha, hfit⟩ := hvisit i
  rw [fitsInBox2D_iff] at hfit
  exact ⟨hdet, ha, by linarith, ⟨hfit.2.2.1, by linarith [hl i, hfit.2.2.2]⟩⟩

/-- Temporal feasibility chain for any printed PAP solution with nonnegative charge durations:
`P.arrivalTime i ≤ u i ≤ d i ≤ P.horizon`. -/
theorem IsPrintedPAPFeasible.time_bounds {nV : ℕ} {P : PAPInstance nV}
    {u d v : Fin nV → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsPrintedPAPFeasible P u d v σ ψ) (hs : ∀ i : Fin nV, 0 ≤ P.chargeTime i) (i : Fin nV) :
    P.arrivalTime i ≤ u i ∧ u i ≤ d i ∧ d i ≤ P.horizon := by
  obtain ⟨hdet, ha, huT, _⟩ := ((isPrintedPAPFeasible_iff P u d v σ ψ).mp h).2 i
  have hsi := hs i
  exact ⟨ha, by linarith, by linarith⟩

/-- Unconditional spatiotemporal non-overlap for `IsPrintedPAPFeasible`: for every pair of distinct
visits `i ≠ j`, the spatiotemporal rectangles `[u_i, u_i + s_i) × [v_i, v_i + l_i)` and
`[u_j, u_j + s_j) × [v_j, v_j + l_j)` are disjoint. -/
theorem IsPrintedPAPFeasible.disjoint_axisRect {nV : ℕ} {P : PAPInstance nV}
    {u d v : Fin nV → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsPrintedPAPFeasible P u d v σ ψ) {i j : Fin nV} (hij : i ≠ j) :
    Disjoint
      (axisRect (u i) (v i) (P.chargeTime i) (P.vehicleWidth i))
      (axisRect (u j) (v j) (P.chargeTime j) (P.vehicleWidth j)) :=
  (((isPrintedPAPFeasible_iff P u d v σ ψ).mp h).1).disjoint_axisRect hij

/-- Pairwise disjointness form of `IsPrintedPAPFeasible.disjoint_axisRect`. -/
theorem IsPrintedPAPFeasible.pairwise_disjoint_axisRect {nV : ℕ} {P : PAPInstance nV}
    {u d v : Fin nV → ℝ} {σ ψ : Fin nV → Fin nV → ℝ}
    (h : IsPrintedPAPFeasible P u d v σ ψ) :
    Pairwise fun i j ↦
      Disjoint
        (axisRect (u i) (v i) (P.chargeTime i) (P.vehicleWidth i))
        (axisRect (u j) (v j) (P.chargeTime j) (P.vehicleWidth j)) :=
  fun _ _ hij ↦ h.disjoint_axisRect hij

/-- Exact geometric characterization of inscribed PAP feasibility: for strictly positive vehicle
durations and widths (`0 < s_i`, `0 < l_i`) with `0 ≤ a_i`, `s_i + u_i = d_i`, `a_i ≤ u_i`, and
`FitsInBox2D`, there exist binary indicators `(σ, ψ)` satisfying `IsInscribedPAPFeasible` if and
only if all distinct spatiotemporal rectangles are pairwise disjoint. -/
theorem exists_isInscribedPAPFeasible_iff_disjoint {nV : ℕ} {P : PAPInstance nV}
    {u d v : Fin nV → ℝ}
    (hs : ∀ i : Fin nV, 0 < P.chargeTime i)
    (hl : ∀ i : Fin nV, 0 < P.vehicleWidth i)
    (hvisit : ∀ i : Fin nV,
      P.chargeTime i + u i = d i ∧
      P.arrivalTime i ≤ u i ∧
      FitsInBox2D P.horizon P.chargerLength (u i) (v i) (P.chargeTime i) (P.vehicleWidth i)) :
    (∃ σ ψ : Fin nV → Fin nV → ℝ, IsInscribedPAPFeasible P u d v σ ψ) ↔
      ∀ i j : Fin nV, i ≠ j →
        Disjoint
          (axisRect (u i) (v i) (P.chargeTime i) (P.vehicleWidth i))
          (axisRect (u j) (v j) (P.chargeTime j) (P.vehicleWidth j)) := by
  have hbox : ∀ i : Fin nV,
      0 < P.chargeTime i ∧ 0 < P.vehicleWidth i ∧
        FitsInBox2D P.horizon P.chargerLength (u i) (v i) (P.chargeTime i) (P.vehicleWidth i) :=
    fun i ↦ ⟨hs i, hl i, (hvisit i).2.2⟩
  rw [← exists_isRectPackingBigM_iff_disjoint hbox]
  constructor
  · rintro ⟨σ, ψ, h⟩
    exact ⟨σ, ψ, ((isInscribedPAPFeasible_iff P u d v σ ψ).mp h).1⟩
  · rintro ⟨σ, ψ, hpack⟩
    exact ⟨σ, ψ, (isInscribedPAPFeasible_iff P u d v σ ψ).mpr ⟨hpack, hvisit⟩⟩

/-! ### 3. Counterexample for Eq. `(2i)` and concrete PAP benchmark witness -/

/-- Counterexample showing both pathologies of printed Eq. `(2i)` ($v_i \in [0, L]$ instead of
$v_i + l_i \le L$) on valid `PAPInstance 2` instances (witnessed at $T = 10, L = 10$):
(1) a feasible `IsPrintedPAPFeasible` schedule whose rectangle protrudes outside the container
`[0, P.horizon) × [0, P.chargerLength)`, and (2) disjoint rectangles with
`v_i ∈ [0, P.chargerLength]` for which no binary `(σ, ψ)` satisfies `IsPrintedPAPFeasible`. -/
theorem printed_pap_eq2i_overflow_and_incompleteness :
    (∃ (P : PAPInstance 2) (u d v : Fin 2 → ℝ) (σ ψ : Fin 2 → Fin 2 → ℝ),
      P.IsValid ∧ IsPrintedPAPFeasible P u d v σ ψ ∧
      ¬ axisRect (u 0) (v 0) (P.chargeTime 0) (P.vehicleWidth 0) ⊆
          axisRect 0 0 P.horizon P.chargerLength) ∧
    (∃ (P : PAPInstance 2) (u d v : Fin 2 → ℝ),
      P.IsValid ∧
      (∀ i : Fin 2,
        P.chargeTime i + u i = d i ∧ P.arrivalTime i ≤ u i ∧
        u i ≤ P.horizon - P.chargeTime i ∧ v i ∈ Set.Icc 0 P.chargerLength) ∧
      Disjoint
        (axisRect (u 0) (v 0) (P.chargeTime 0) (P.vehicleWidth 0))
        (axisRect (u 1) (v 1) (P.chargeTime 1) (P.vehicleWidth 1)) ∧
      ¬ ∃ σ ψ : Fin 2 → Fin 2 → ℝ, IsPrintedPAPFeasible P u d v σ ψ) := by
  constructor
  · let P : PAPInstance 2 := {
      chargerLength := 10
      horizon := 10
      arrivalTime := fun _ ↦ 0
      chargeTime := fun _ ↦ 2
      vehicleWidth := fun i ↦ if i = 0 then 4 else 2
    }
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 3
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 8 else 5
    let σ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let ψ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    refine ⟨P, u, d, v, σ, ψ, ?_, ?_, ?_⟩
    · rw [PAPInstance.isValid_iff]
      refine ⟨by norm_num [P], by norm_num [P], fun i ↦ ?_⟩
      fin_cases i <;> norm_num [P]
    · rw [isPrintedPAPFeasible_iff, isRectPackingBigM_iff]
      refine ⟨⟨fun i j ↦ ⟨isBinary_ite _, isBinary_zero⟩, fun i j hij ↦ ?_⟩, fun i ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;>
          first
          | exact absurd rfl hij
          | norm_num [P, u, v, σ, ψ]
      · fin_cases i <;> norm_num [P, u, d, v, Set.mem_Icc]
    · intro hsub
      have hmem : ((0 : ℝ), (10 : ℝ)) ∈
          axisRect (u 0) (v 0) (P.chargeTime 0) (P.vehicleWidth 0) := by
        rw [mem_axisRect_iff]
        norm_num [P, u, v]
      have hout := mem_axisRect_iff.mp (hsub hmem)
      norm_num [P] at hout
  · let P : PAPInstance 2 := {
      chargerLength := 10
      horizon := 10
      arrivalTime := fun _ ↦ 0
      chargeTime := fun _ ↦ 2
      vehicleWidth := fun i ↦ if i = 0 then 5 else 2
    }
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 3
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 8 else 0
    refine ⟨P, u, d, v, ?_, ?_, ?_, ?_⟩
    · rw [PAPInstance.isValid_iff]
      refine ⟨by norm_num [P], by norm_num [P], fun i ↦ ?_⟩
      fin_cases i <;> norm_num [P]
    · intro i
      fin_cases i <;> norm_num [P, u, d, v, Set.mem_Icc]
    · apply disjoint_axisRect_of_sep
      left
      norm_num [P, u]
    · rintro ⟨σ, ψ, h⟩
      obtain ⟨hpack, _⟩ := (isPrintedPAPFeasible_iff P u d v σ ψ).mp h
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have hpack' := (isRectPackingBigM_iff
        P.horizon P.chargerLength P.chargeTime P.vehicleWidth u v σ ψ).mp hpack
      have hv := (hpack'.2 0 1 h01).2.1
      have hv0 : v 0 = 8 := by norm_num [v]
      have hv1 : v 1 = 0 := by norm_num [v]
      have hl0 : P.vehicleWidth 0 = 5 := by norm_num [P]
      have hL : P.chargerLength = 10 := by norm_num [P]
      rw [hv0, hv1, hl0, hL] at hv
      rcases isBinary_iff (ψ 0 1) |>.mp (hpack.isBinary_psi 0 1) with hψ | hψ <;>
        rw [hψ] at hv <;> linarith

/-- Concrete non-vacuity witness for `PAPInstance 2` (`T = 10, L = 6`) with two vehicles sharing
the charger strip at overlapping times `[1, 4)` and `[2, 6)` at non-overlapping vertical positions
`v 0 = 0` (width `2`) and `v 1 = 3` (width `3`), achieving `papObjective = 7`. -/
theorem twoVehiclePAP_feasible_witness :
    ∃ (P : PAPInstance 2) (u d v : Fin 2 → ℝ) (σ ψ : Fin 2 → Fin 2 → ℝ),
      P.IsValid ∧
      IsInscribedPAPFeasible P u d v σ ψ ∧
      IsPrintedPAPFeasible P u d v σ ψ ∧
      papObjective P d = 7 := by
  let P : PAPInstance 2 := {
    chargerLength := 6
    horizon := 10
    arrivalTime := fun i ↦ if i = 0 then 1 else 2
    chargeTime := fun i ↦ if i = 0 then 3 else 4
    vehicleWidth := fun i ↦ if i = 0 then 2 else 3
  }
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 6
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 3
  let σ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
  let ψ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hvalid : P.IsValid := by
    rw [PAPInstance.isValid_iff]
    refine ⟨by norm_num [P], by norm_num [P], fun i ↦ ?_⟩
    fin_cases i <;> norm_num [P]
  have hinsc : IsInscribedPAPFeasible P u d v σ ψ := by
    rw [isInscribedPAPFeasible_iff, isRectPackingBigM_iff]
    refine ⟨⟨fun i j ↦ ⟨isBinary_zero, isBinary_ite (i = 0 ∧ j = 1)⟩, fun i j hij ↦ ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | norm_num [P, u, v, σ, ψ]
    · intro i
      fin_cases i <;> norm_num [P, u, d, v, fitsInBox2D_iff]
  have hprint : IsPrintedPAPFeasible P u d v σ ψ :=
    hinsc.toIsPrintedPAPFeasible fun i ↦ (hvalid.2.2 i).2.2.2.1
  have hobj : papObjective P d = 7 := by
    simp only [papObjective_def, Fin.sum_univ_two, P, d]
    norm_num
  exact ⟨P, u, d, v, σ, ψ, hvalid, hinsc, hprint, hobj⟩

end PAPFeasibility

end Papers.arxiv_2405_11365
