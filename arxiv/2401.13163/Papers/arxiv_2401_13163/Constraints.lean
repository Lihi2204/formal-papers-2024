module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Silva, Alexandre Moreira, Miguel
   Heleno, Andre Luis Marcato, "Boundary Technology Costs for Economic Viability of
   Long-Duration Energy Storage Systems", arXiv:2401.13163 (v1), https://arxiv.org/abs/2401.13163v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.OrderIso
public import Papers.arxiv_2401_13163.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Baseline Feasibility Constraints, Optimality, Storage Conservation, and Multi-Step Ramping

This module formalizes the hourly balance, reserve margin, storage dynamics, and generator
capacity/ramping/retirement constraints of the baseline capacity expansion and dispatch linear
program from Section II-A of Silva, Moreira, Heleno, and Marcato (`arXiv:2401.13163v1`), together
with baseline optimality, cyclic storage conservation, horizon-integrated energy balance, and
multi-step ramping inequalities.

## Main declarations

- `Papers.arxiv_2401_13163.IsBalanceFeasible`,
  `Papers.arxiv_2401_13163.IsReserveMarginFeasible`,
  `Papers.arxiv_2401_13163.IsStorageFeasible`,
  `Papers.arxiv_2401_13163.IsGeneratorFeasible`,
  `Papers.arxiv_2401_13163.IsZeroNonProviderReserve`: subsystem feasibility predicates.
- `Papers.arxiv_2401_13163.IsBaselineFeasible`, `Papers.arxiv_2401_13163.baselineFeasibleSet`,
  `Papers.arxiv_2401_13163.IsBaselineOptimal`: full baseline feasibility and optimality.
- `Papers.arxiv_2401_13163.IsStorageFeasible.sum_pStDis_eq_eta_mul_sum_pStCh`,
  `Papers.arxiv_2401_13163.IsStorageFeasible.sum_pStCh_sub_pStDis_eq`,
  `Papers.arxiv_2401_13163.IsStorageFeasible.sum_pStCh_sub_pStDis_nonneg`,
  `IsBaselineFeasible.sum_gen_eq_sum_demand_add_storageLoss_add_imbalance`: cyclic storage
  conservation and horizon-integrated system energy balance.
- `Papers.arxiv_2401_13163.IsGeneratorFeasible.p_sub_p_le_firmFixedGen`,
  `Papers.arxiv_2401_13163.IsGeneratorFeasible.p_sub_p_le_rdFactor_firmFixedGen`,
  `Papers.arxiv_2401_13163.IsGeneratorFeasible.p_sub_p_le_firmCandGen`,
  `Papers.arxiv_2401_13163.IsGeneratorFeasible.p_sub_p_le_rdFactor_firmCandGen`: multi-step
  ramping bounds.

## Source correspondence

- `arXiv:2401.13163v1`, Section II-A:
  - `\label{BaselineModel_v1_2}`–`\label{BaselineModel_v1_5}`: `IsBalanceFeasible`,
    `IsReserveMarginFeasible`.
  - `\label{BaselineModel_v1_6}`–`\label{BaselineModel_v1_19}`: `IsStorageFeasible`, cyclic storage
    conservation, and horizon-integrated energy balance.
  - `\label{BaselineModel_v1_20}`–`\label{BaselineModel_v1_36}`: `IsGeneratorFeasible` (modeling
    candidate generation capacity in `\eqref{BaselineModel_v1_25}`, `\eqref{BaselineModel_v1_28}`,
    `\eqref{BaselineModel_v1_33}`, `\eqref{BaselineModel_v1_34}` as the scalar `s.xInvGen g` from
    Nomenclature, `\eqref{BaselineModel_v1_1}`, and `\eqref{BaselineModel_v1_30}`) and multi-step
    ramping inequalities.
  - `\label{BaselineModel_v1_1}`: `IsBaselineOptimal`, `IsBaselineOptimal.baselineCost_eq`,
    `IsBaselineOptimal.baselineCost_eq_sInf`.

## Formalization Notes

- Generator reserve bounds `\eqref{BaselineModel_v1_23}`–`\eqref{BaselineModel_v1_24}` and
  `\eqref{BaselineModel_v1_28}`–`\eqref{BaselineModel_v1_29}` constrain $r^{\mathrm{up}}_{gt}$ only
  on $G^{\mathrm{firm}} \cup (G^{\mathrm{renew}} \cap G^{\mathrm{res,providers}})$; see
  `IsZeroNonProviderReserve` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13163

/-! ### Baseline feasibility constraints and optimality -/

section Constraints
variable {G H : Type*} {T : ℕ}

/-- Hourly power balance and imbalance nonnegativity constraints of the baseline model. -/
def IsBalanceFeasible [Fintype G] [Fintype H] (grid : PowerGrid G H T)
    (s : DispatchPlan G H T) : Prop :=
  (∀ t : Fin T, ∑ g : G, s.p g t =
    grid.demand t + (∑ h : H, (s.pStCh h t - s.pStDis h t)) - s.deltaNeg t + s.deltaPos t) ∧
    ∀ t : Fin T, 0 ≤ s.deltaNeg t ∧ 0 ≤ s.deltaPos t

lemma isBalanceFeasible_def [Fintype G] [Fintype H] (grid : PowerGrid G H T)
    (s : DispatchPlan G H T) : IsBalanceFeasible grid s =
      ((∀ t : Fin T, ∑ g : G, s.p g t =
        grid.demand t + (∑ h : H, (s.pStCh h t - s.pStDis h t)) - s.deltaNeg t + s.deltaPos t) ∧
        ∀ t : Fin T, 0 ≤ s.deltaNeg t ∧ 0 ≤ s.deltaPos t) := by rfl

@[simp, grind =] lemma isBalanceFeasible_iff [Fintype G] [Fintype H] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} : IsBalanceFeasible grid s ↔
      (∀ t : Fin T, ∑ g : G, s.p g t =
        grid.demand t + (∑ h : H, (s.pStCh h t - s.pStDis h t)) - s.deltaNeg t + s.deltaPos t) ∧
        ∀ t : Fin T, 0 ≤ s.deltaNeg t ∧ 0 ≤ s.deltaPos t := by rfl

/-- Hourly power balance equation. -/
theorem IsBalanceFeasible.power_balance [Fintype G] [Fintype H] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsBalanceFeasible grid s) (t : Fin T) : ∑ g : G, s.p g t =
      grid.demand t + (∑ h : H, (s.pStCh h t - s.pStDis h t)) - s.deltaNeg t + s.deltaPos t :=
  hs.1 t

/-- Nonnegativity of negative power imbalance `deltaNeg t`. -/
theorem IsBalanceFeasible.deltaNeg_nonneg [Fintype G] [Fintype H] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsBalanceFeasible grid s) (t : Fin T) :
    0 ≤ s.deltaNeg t := (hs.2 t).1

/-- Nonnegativity of positive power imbalance `deltaPos t`. -/
theorem IsBalanceFeasible.deltaPos_nonneg [Fintype G] [Fintype H] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsBalanceFeasible grid s) (t : Fin T) :
    0 ≤ s.deltaPos t := (hs.2 t).2

/-- System upward reserve requirement and reserve-shortage nonnegativity constraints. -/
def IsReserveMarginFeasible [Fintype H] (grid : PowerGrid G H T) (s : DispatchPlan G H T) : Prop :=
  (∀ t : Fin T, grid.rUpMin t - s.deltaUpShort t ≤
    (∑ g ∈ grid.resProviders, s.rUp g t) + ∑ h : H, s.rStUp h t) ∧ ∀ t : Fin T, 0 ≤ s.deltaUpShort t

lemma isReserveMarginFeasible_def [Fintype H] (grid : PowerGrid G H T) (s : DispatchPlan G H T) :
    IsReserveMarginFeasible grid s = ((∀ t : Fin T, grid.rUpMin t - s.deltaUpShort t ≤
      (∑ g ∈ grid.resProviders, s.rUp g t) + ∑ h : H, s.rStUp h t) ∧
      ∀ t : Fin T, 0 ≤ s.deltaUpShort t) := by rfl

@[simp, grind =] lemma isReserveMarginFeasible_iff [Fintype H] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} : IsReserveMarginFeasible grid s ↔
      (∀ t : Fin T, grid.rUpMin t - s.deltaUpShort t ≤
        (∑ g ∈ grid.resProviders, s.rUp g t) + ∑ h : H, s.rStUp h t) ∧
        ∀ t : Fin T, 0 ≤ s.deltaUpShort t := by rfl

/-- Upward reserve margin inequality. -/
theorem IsReserveMarginFeasible.reserve_margin [Fintype H] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsReserveMarginFeasible grid s) (t : Fin T) :
    grid.rUpMin t - s.deltaUpShort t ≤
      (∑ g ∈ grid.resProviders, s.rUp g t) + ∑ h : H, s.rStUp h t := hs.1 t

/-- Nonnegativity of upward reserve shortage `deltaUpShort t`. -/
theorem IsReserveMarginFeasible.deltaUpShort_nonneg [Fintype H] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsReserveMarginFeasible grid s) (t : Fin T) :
    0 ≤ s.deltaUpShort t := hs.2 t

/-- Storage state-of-charge transition equations, cyclic boundary condition, energy/power capacity
limits, reserve backing, duration coupling, investment caps, and variable nonnegativity. -/
def IsStorageFeasible [NeZero T] (grid : PowerGrid G H T) (s : DispatchPlan G H T) : Prop :=
  (∀ h : H, s.v h ⟨0, NeZero.pos T⟩ =
    s.vIni h + grid.eta h * s.pStCh h ⟨0, NeZero.pos T⟩ - s.pStDis h ⟨0, NeZero.pos T⟩) ∧
    (∀ (h : H) (t : Fin T), 1 ≤ (t : ℕ) → s.v h t =
      s.v h ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ +
        grid.eta h * s.pStCh h t - s.pStDis h t) ∧
    (∀ h : H, s.vIni h = s.v h ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩) ∧
    (∀ h ∈ grid.fixedSt, ∀ t : Fin T, grid.vMin h ≤ s.v h t ∧ s.v h t ≤ grid.vMax h) ∧
    (∀ h ∈ grid.candSt, ∀ t : Fin T,
      grid.vMin h ≤ s.v h t ∧ s.v h t ≤ grid.vIniMax h + s.xStEnergy h) ∧
    (∀ h ∈ grid.fixedSt, ∀ t : Fin T, 0 ≤ s.pStCh h t ∧ s.pStCh h t ≤ grid.pStMax h) ∧
    (∀ h ∈ grid.fixedSt, ∀ t : Fin T,
      0 ≤ s.pStDis h t + s.rStUp h t ∧ s.pStDis h t + s.rStUp h t ≤ grid.pStMax h) ∧
    (∀ h ∈ grid.candSt, ∀ t : Fin T,
      0 ≤ s.pStCh h t ∧ s.pStCh h t ≤ grid.pStIni h + s.xStPower h) ∧
    (∀ h ∈ grid.candSt, ∀ t : Fin T, 0 ≤ s.pStDis h t + s.rStUp h t ∧
      s.pStDis h t + s.rStUp h t ≤ grid.pStIni h + s.xStPower h) ∧
    (∀ (h : H) (t : Fin T), grid.vMin h ≤ s.v h t - s.rStUp h t) ∧
    (∀ h ∈ grid.candSt, s.xStEnergy h = s.xStPower h * grid.duration h) ∧
    (∀ h ∈ grid.candSt, 0 ≤ s.xStPower h ∧ s.xStPower h ≤ grid.xStPowerMax h) ∧
    (∀ h ∈ grid.candSt, 0 ≤ s.xStEnergy h ∧ s.xStEnergy h ≤ grid.xStEnergyMax h) ∧
    ∀ (h : H) (t : Fin T), 0 ≤ s.pStCh h t ∧ 0 ≤ s.pStDis h t ∧ 0 ≤ s.rStUp h t

lemma isStorageFeasible_def [NeZero T] (grid : PowerGrid G H T) (s : DispatchPlan G H T) :
    IsStorageFeasible grid s =
      ((∀ h : H, s.v h ⟨0, NeZero.pos T⟩ =
        s.vIni h + grid.eta h * s.pStCh h ⟨0, NeZero.pos T⟩ - s.pStDis h ⟨0, NeZero.pos T⟩) ∧
        (∀ (h : H) (t : Fin T), 1 ≤ (t : ℕ) → s.v h t =
          s.v h ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ +
            grid.eta h * s.pStCh h t - s.pStDis h t) ∧
        (∀ h : H, s.vIni h = s.v h ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩) ∧
        (∀ h ∈ grid.fixedSt, ∀ t : Fin T, grid.vMin h ≤ s.v h t ∧ s.v h t ≤ grid.vMax h) ∧
        (∀ h ∈ grid.candSt, ∀ t : Fin T,
          grid.vMin h ≤ s.v h t ∧ s.v h t ≤ grid.vIniMax h + s.xStEnergy h) ∧
        (∀ h ∈ grid.fixedSt, ∀ t : Fin T, 0 ≤ s.pStCh h t ∧ s.pStCh h t ≤ grid.pStMax h) ∧
        (∀ h ∈ grid.fixedSt, ∀ t : Fin T,
          0 ≤ s.pStDis h t + s.rStUp h t ∧ s.pStDis h t + s.rStUp h t ≤ grid.pStMax h) ∧
        (∀ h ∈ grid.candSt, ∀ t : Fin T,
          0 ≤ s.pStCh h t ∧ s.pStCh h t ≤ grid.pStIni h + s.xStPower h) ∧
        (∀ h ∈ grid.candSt, ∀ t : Fin T, 0 ≤ s.pStDis h t + s.rStUp h t ∧
          s.pStDis h t + s.rStUp h t ≤ grid.pStIni h + s.xStPower h) ∧
        (∀ (h : H) (t : Fin T), grid.vMin h ≤ s.v h t - s.rStUp h t) ∧
        (∀ h ∈ grid.candSt, s.xStEnergy h = s.xStPower h * grid.duration h) ∧
        (∀ h ∈ grid.candSt, 0 ≤ s.xStPower h ∧ s.xStPower h ≤ grid.xStPowerMax h) ∧
        (∀ h ∈ grid.candSt, 0 ≤ s.xStEnergy h ∧ s.xStEnergy h ≤ grid.xStEnergyMax h) ∧
        ∀ (h : H) (t : Fin T), 0 ≤ s.pStCh h t ∧ 0 ≤ s.pStDis h t ∧ 0 ≤ s.rStUp h t) := by rfl

@[simp, grind =] lemma isStorageFeasible_iff [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} : IsStorageFeasible grid s ↔
      (∀ h : H, s.v h ⟨0, NeZero.pos T⟩ =
        s.vIni h + grid.eta h * s.pStCh h ⟨0, NeZero.pos T⟩ - s.pStDis h ⟨0, NeZero.pos T⟩) ∧
        (∀ (h : H) (t : Fin T), 1 ≤ (t : ℕ) → s.v h t =
          s.v h ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ +
            grid.eta h * s.pStCh h t - s.pStDis h t) ∧
        (∀ h : H, s.vIni h = s.v h ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩) ∧
        (∀ h ∈ grid.fixedSt, ∀ t : Fin T, grid.vMin h ≤ s.v h t ∧ s.v h t ≤ grid.vMax h) ∧
        (∀ h ∈ grid.candSt, ∀ t : Fin T,
          grid.vMin h ≤ s.v h t ∧ s.v h t ≤ grid.vIniMax h + s.xStEnergy h) ∧
        (∀ h ∈ grid.fixedSt, ∀ t : Fin T, 0 ≤ s.pStCh h t ∧ s.pStCh h t ≤ grid.pStMax h) ∧
        (∀ h ∈ grid.fixedSt, ∀ t : Fin T,
          0 ≤ s.pStDis h t + s.rStUp h t ∧ s.pStDis h t + s.rStUp h t ≤ grid.pStMax h) ∧
        (∀ h ∈ grid.candSt, ∀ t : Fin T,
          0 ≤ s.pStCh h t ∧ s.pStCh h t ≤ grid.pStIni h + s.xStPower h) ∧
        (∀ h ∈ grid.candSt, ∀ t : Fin T, 0 ≤ s.pStDis h t + s.rStUp h t ∧
          s.pStDis h t + s.rStUp h t ≤ grid.pStIni h + s.xStPower h) ∧
        (∀ (h : H) (t : Fin T), grid.vMin h ≤ s.v h t - s.rStUp h t) ∧
        (∀ h ∈ grid.candSt, s.xStEnergy h = s.xStPower h * grid.duration h) ∧
        (∀ h ∈ grid.candSt, 0 ≤ s.xStPower h ∧ s.xStPower h ≤ grid.xStPowerMax h) ∧
        (∀ h ∈ grid.candSt, 0 ≤ s.xStEnergy h ∧ s.xStEnergy h ≤ grid.xStEnergyMax h) ∧
        ∀ (h : H) (t : Fin T), 0 ≤ s.pStCh h t ∧ 0 ≤ s.pStDis h t ∧ 0 ≤ s.rStUp h t := by rfl

/-- Initial-period state-of-charge transition equation. -/
theorem IsStorageFeasible.soc_zero [NeZero T] {grid : PowerGrid G H T} {s : DispatchPlan G H T}
    (hs : IsStorageFeasible grid s) (h : H) : s.v h ⟨0, NeZero.pos T⟩ =
      s.vIni h + grid.eta h * s.pStCh h ⟨0, NeZero.pos T⟩ - s.pStDis h ⟨0, NeZero.pos T⟩ := hs.1 h
/-- Subsequent-period state-of-charge transition equation. -/
theorem IsStorageFeasible.soc_succ [NeZero T] {grid : PowerGrid G H T} {s : DispatchPlan G H T}
    (hs : IsStorageFeasible grid s) (h : H) (t : Fin T) (ht : 1 ≤ (t : ℕ)) : s.v h t =
      s.v h ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ +
        grid.eta h * s.pStCh h t - s.pStDis h t := hs.2.1 h t ht
/-- Cyclic boundary condition equating initial and final states of charge. -/
theorem IsStorageFeasible.soc_cyclic [NeZero T] {grid : PowerGrid G H T} {s : DispatchPlan G H T}
    (hs : IsStorageFeasible grid s) (h : H) :
    s.vIni h = s.v h ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ := hs.2.2.1 h
/-- State-of-charge bounds for existing storage `h ∈ grid.fixedSt`. -/
theorem IsStorageFeasible.v_bounds_fixedSt [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) {h : H} (hh : h ∈ grid.fixedSt)
    (t : Fin T) : grid.vMin h ≤ s.v h t ∧ s.v h t ≤ grid.vMax h := hs.2.2.2.1 h hh t
/-- State-of-charge bounds for candidate storage `h ∈ grid.candSt`. -/
theorem IsStorageFeasible.v_bounds_candSt [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) {h : H} (hh : h ∈ grid.candSt)
    (t : Fin T) : grid.vMin h ≤ s.v h t ∧ s.v h t ≤ grid.vIniMax h + s.xStEnergy h :=
  hs.2.2.2.2.1 h hh t
/-- Charging power bounds for existing storage `h ∈ grid.fixedSt`. -/
theorem IsStorageFeasible.pStCh_bounds_fixedSt [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) {h : H} (hh : h ∈ grid.fixedSt)
    (t : Fin T) : 0 ≤ s.pStCh h t ∧ s.pStCh h t ≤ grid.pStMax h := hs.2.2.2.2.2.1 h hh t
/-- Discharging plus reserve bounds for existing storage `h ∈ grid.fixedSt`. -/
theorem IsStorageFeasible.pStDis_add_rStUp_bounds_fixedSt [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) {h : H} (hh : h ∈ grid.fixedSt)
    (t : Fin T) : 0 ≤ s.pStDis h t + s.rStUp h t ∧ s.pStDis h t + s.rStUp h t ≤ grid.pStMax h :=
  hs.2.2.2.2.2.2.1 h hh t
/-- Charging power bounds for candidate storage `h ∈ grid.candSt`. -/
theorem IsStorageFeasible.pStCh_bounds_candSt [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) {h : H} (hh : h ∈ grid.candSt)
    (t : Fin T) : 0 ≤ s.pStCh h t ∧ s.pStCh h t ≤ grid.pStIni h + s.xStPower h :=
  hs.2.2.2.2.2.2.2.1 h hh t
/-- Discharging plus reserve bounds for candidate storage `h ∈ grid.candSt`. -/
theorem IsStorageFeasible.pStDis_add_rStUp_bounds_candSt [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) {h : H} (hh : h ∈ grid.candSt)
    (t : Fin T) : 0 ≤ s.pStDis h t + s.rStUp h t ∧
      s.pStDis h t + s.rStUp h t ≤ grid.pStIni h + s.xStPower h := hs.2.2.2.2.2.2.2.2.1 h hh t
/-- State-of-charge reserve-headroom inequality `vMin h ≤ v h t - rStUp h t`. -/
theorem IsStorageFeasible.soc_reserve_headroom [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) (h : H) (t : Fin T) :
    grid.vMin h ≤ s.v h t - s.rStUp h t := hs.2.2.2.2.2.2.2.2.2.1 h t
/-- Energy-to-power duration coupling for candidate storage `h ∈ grid.candSt`. -/
theorem IsStorageFeasible.xStEnergy_eq_mul_duration [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) {h : H} (hh : h ∈ grid.candSt) :
    s.xStEnergy h = s.xStPower h * grid.duration h := hs.2.2.2.2.2.2.2.2.2.2.1 h hh
/-- Power capacity investment bounds for candidate storage `h ∈ grid.candSt`. -/
theorem IsStorageFeasible.xStPower_bounds [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) {h : H} (hh : h ∈ grid.candSt) :
    0 ≤ s.xStPower h ∧ s.xStPower h ≤ grid.xStPowerMax h := hs.2.2.2.2.2.2.2.2.2.2.2.1 h hh
/-- Energy capacity investment bounds for candidate storage `h ∈ grid.candSt`. -/
theorem IsStorageFeasible.xStEnergy_bounds [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) {h : H} (hh : h ∈ grid.candSt) :
    0 ≤ s.xStEnergy h ∧ s.xStEnergy h ≤ grid.xStEnergyMax h :=
  hs.2.2.2.2.2.2.2.2.2.2.2.2.1 h hh
/-- Nonnegativity of storage charging power `pStCh h t`. -/
theorem IsStorageFeasible.pStCh_nonneg [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) (h : H) (t : Fin T) :
    0 ≤ s.pStCh h t := (hs.2.2.2.2.2.2.2.2.2.2.2.2.2 h t).1
/-- Nonnegativity of storage discharging power `pStDis h t`. -/
theorem IsStorageFeasible.pStDis_nonneg [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) (h : H) (t : Fin T) :
    0 ≤ s.pStDis h t := (hs.2.2.2.2.2.2.2.2.2.2.2.2.2 h t).2.1
/-- Nonnegativity of storage upward reserve `rStUp h t`. -/
theorem IsStorageFeasible.rStUp_nonneg [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) (h : H) (t : Fin T) :
    0 ≤ s.rStUp h t := (hs.2.2.2.2.2.2.2.2.2.2.2.2.2 h t).2.2

/-- Generation output limits, upward reserve limits, investment bounds, ramping constraints, and
capacity retirement constraints for existing and candidate generators. -/
def IsGeneratorFeasible (grid : PowerGrid G H T) (s : DispatchPlan G H T) : Prop :=
  (∀ g ∈ grid.firmFixedGen, ∀ t : Fin T, 0 ≤ s.p g t ∧ s.p g t ≤ s.pRem g - s.rUp g t) ∧
    (∀ g ∈ grid.renewFixedGen, g ∉ grid.resProviders → ∀ t : Fin T,
      0 ≤ s.p g t ∧ s.p g t ≤ grid.pMax g * grid.fAvailable g t) ∧
    (∀ g ∈ grid.renewFixedGen, g ∈ grid.resProviders → ∀ t : Fin T,
      0 ≤ s.p g t ∧ s.p g t ≤ grid.pMax g * grid.fAvailable g t - s.rUp g t) ∧
    (∀ g ∈ grid.firmFixedGen, ∀ t : Fin T,
      0 ≤ s.rUp g t ∧ s.rUp g t ≤ s.pRem g * grid.rUpFactor g) ∧
    (∀ g ∈ grid.renewFixedGen, g ∈ grid.resProviders → ∀ t : Fin T,
      0 ≤ s.rUp g t ∧ s.rUp g t ≤ grid.pMax g * grid.fAvailable g t * grid.rUpFactor g) ∧
    (∀ g ∈ grid.firmCandGen, ∀ t : Fin T, 0 ≤ s.p g t ∧ s.p g t ≤ s.xInvGen g - s.rUp g t) ∧
    (∀ g ∈ grid.renewCandGen, g ∉ grid.resProviders → ∀ t : Fin T,
      0 ≤ s.p g t ∧ s.p g t ≤ s.xInvGen g * grid.fAvailable g t) ∧
    (∀ g ∈ grid.renewCandGen, g ∈ grid.resProviders → ∀ t : Fin T,
      0 ≤ s.p g t ∧ s.p g t ≤ s.xInvGen g * grid.fAvailable g t - s.rUp g t) ∧
    (∀ g ∈ grid.firmCandGen, ∀ t : Fin T,
      0 ≤ s.rUp g t ∧ s.rUp g t ≤ s.xInvGen g * grid.rUpFactor g) ∧
    (∀ g ∈ grid.renewCandGen, g ∈ grid.resProviders → ∀ t : Fin T,
      0 ≤ s.rUp g t ∧ s.rUp g t ≤ s.xInvGen g * grid.fAvailable g t * grid.rUpFactor g) ∧
    (∀ g ∈ grid.candGen, 0 ≤ s.xInvGen g ∧ s.xInvGen g ≤ grid.xInvGenMax g) ∧
    (∀ g ∈ grid.firmFixedGen, ∀ t : Fin T, 1 ≤ (t : ℕ) →
      s.p g t - s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤
        grid.ruFactor g * s.pRem g) ∧
    (∀ g ∈ grid.firmFixedGen, ∀ t : Fin T, 1 ≤ (t : ℕ) →
      s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ - s.p g t ≤
        grid.rdFactor g * s.pRem g) ∧
    (∀ g ∈ grid.firmCandGen, ∀ t : Fin T, 1 ≤ (t : ℕ) →
      s.p g t - s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤
        grid.ruFactor g * s.xInvGen g) ∧
    (∀ g ∈ grid.firmCandGen, ∀ t : Fin T, 1 ≤ (t : ℕ) →
      s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ - s.p g t ≤
        grid.rdFactor g * s.xInvGen g) ∧
    (∀ g ∈ grid.firmFixedGen, s.pRem g = grid.pMax g - s.xRetGen g) ∧
    ∀ g ∈ grid.firmFixedGen,
      grid.xRetGenMin g * grid.pMax g ≤ s.xRetGen g ∧
        s.xRetGen g ≤ grid.xRetGenMax g * grid.pMax g

lemma isGeneratorFeasible_def (grid : PowerGrid G H T) (s : DispatchPlan G H T) :
    IsGeneratorFeasible grid s =
      ((∀ g ∈ grid.firmFixedGen, ∀ t : Fin T, 0 ≤ s.p g t ∧ s.p g t ≤ s.pRem g - s.rUp g t) ∧
        (∀ g ∈ grid.renewFixedGen, g ∉ grid.resProviders → ∀ t : Fin T,
          0 ≤ s.p g t ∧ s.p g t ≤ grid.pMax g * grid.fAvailable g t) ∧
        (∀ g ∈ grid.renewFixedGen, g ∈ grid.resProviders → ∀ t : Fin T,
          0 ≤ s.p g t ∧ s.p g t ≤ grid.pMax g * grid.fAvailable g t - s.rUp g t) ∧
        (∀ g ∈ grid.firmFixedGen, ∀ t : Fin T,
          0 ≤ s.rUp g t ∧ s.rUp g t ≤ s.pRem g * grid.rUpFactor g) ∧
        (∀ g ∈ grid.renewFixedGen, g ∈ grid.resProviders → ∀ t : Fin T,
          0 ≤ s.rUp g t ∧ s.rUp g t ≤ grid.pMax g * grid.fAvailable g t * grid.rUpFactor g) ∧
        (∀ g ∈ grid.firmCandGen, ∀ t : Fin T, 0 ≤ s.p g t ∧ s.p g t ≤ s.xInvGen g - s.rUp g t) ∧
        (∀ g ∈ grid.renewCandGen, g ∉ grid.resProviders → ∀ t : Fin T,
          0 ≤ s.p g t ∧ s.p g t ≤ s.xInvGen g * grid.fAvailable g t) ∧
        (∀ g ∈ grid.renewCandGen, g ∈ grid.resProviders → ∀ t : Fin T,
          0 ≤ s.p g t ∧ s.p g t ≤ s.xInvGen g * grid.fAvailable g t - s.rUp g t) ∧
        (∀ g ∈ grid.firmCandGen, ∀ t : Fin T,
          0 ≤ s.rUp g t ∧ s.rUp g t ≤ s.xInvGen g * grid.rUpFactor g) ∧
        (∀ g ∈ grid.renewCandGen, g ∈ grid.resProviders → ∀ t : Fin T,
          0 ≤ s.rUp g t ∧ s.rUp g t ≤ s.xInvGen g * grid.fAvailable g t * grid.rUpFactor g) ∧
        (∀ g ∈ grid.candGen, 0 ≤ s.xInvGen g ∧ s.xInvGen g ≤ grid.xInvGenMax g) ∧
        (∀ g ∈ grid.firmFixedGen, ∀ t : Fin T, 1 ≤ (t : ℕ) →
          s.p g t - s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤
            grid.ruFactor g * s.pRem g) ∧
        (∀ g ∈ grid.firmFixedGen, ∀ t : Fin T, 1 ≤ (t : ℕ) →
          s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ - s.p g t ≤
            grid.rdFactor g * s.pRem g) ∧
        (∀ g ∈ grid.firmCandGen, ∀ t : Fin T, 1 ≤ (t : ℕ) →
          s.p g t - s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤
            grid.ruFactor g * s.xInvGen g) ∧
        (∀ g ∈ grid.firmCandGen, ∀ t : Fin T, 1 ≤ (t : ℕ) →
          s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ - s.p g t ≤
            grid.rdFactor g * s.xInvGen g) ∧
        (∀ g ∈ grid.firmFixedGen, s.pRem g = grid.pMax g - s.xRetGen g) ∧
        ∀ g ∈ grid.firmFixedGen,
          grid.xRetGenMin g * grid.pMax g ≤ s.xRetGen g ∧
            s.xRetGen g ≤ grid.xRetGenMax g * grid.pMax g) := by rfl

@[simp, grind =] lemma isGeneratorFeasible_iff {grid : PowerGrid G H T} {s : DispatchPlan G H T} :
    IsGeneratorFeasible grid s ↔
      (∀ g ∈ grid.firmFixedGen, ∀ t : Fin T, 0 ≤ s.p g t ∧ s.p g t ≤ s.pRem g - s.rUp g t) ∧
        (∀ g ∈ grid.renewFixedGen, g ∉ grid.resProviders → ∀ t : Fin T,
          0 ≤ s.p g t ∧ s.p g t ≤ grid.pMax g * grid.fAvailable g t) ∧
        (∀ g ∈ grid.renewFixedGen, g ∈ grid.resProviders → ∀ t : Fin T,
          0 ≤ s.p g t ∧ s.p g t ≤ grid.pMax g * grid.fAvailable g t - s.rUp g t) ∧
        (∀ g ∈ grid.firmFixedGen, ∀ t : Fin T,
          0 ≤ s.rUp g t ∧ s.rUp g t ≤ s.pRem g * grid.rUpFactor g) ∧
        (∀ g ∈ grid.renewFixedGen, g ∈ grid.resProviders → ∀ t : Fin T,
          0 ≤ s.rUp g t ∧ s.rUp g t ≤ grid.pMax g * grid.fAvailable g t * grid.rUpFactor g) ∧
        (∀ g ∈ grid.firmCandGen, ∀ t : Fin T, 0 ≤ s.p g t ∧ s.p g t ≤ s.xInvGen g - s.rUp g t) ∧
        (∀ g ∈ grid.renewCandGen, g ∉ grid.resProviders → ∀ t : Fin T,
          0 ≤ s.p g t ∧ s.p g t ≤ s.xInvGen g * grid.fAvailable g t) ∧
        (∀ g ∈ grid.renewCandGen, g ∈ grid.resProviders → ∀ t : Fin T,
          0 ≤ s.p g t ∧ s.p g t ≤ s.xInvGen g * grid.fAvailable g t - s.rUp g t) ∧
        (∀ g ∈ grid.firmCandGen, ∀ t : Fin T,
          0 ≤ s.rUp g t ∧ s.rUp g t ≤ s.xInvGen g * grid.rUpFactor g) ∧
        (∀ g ∈ grid.renewCandGen, g ∈ grid.resProviders → ∀ t : Fin T,
          0 ≤ s.rUp g t ∧ s.rUp g t ≤ s.xInvGen g * grid.fAvailable g t * grid.rUpFactor g) ∧
        (∀ g ∈ grid.candGen, 0 ≤ s.xInvGen g ∧ s.xInvGen g ≤ grid.xInvGenMax g) ∧
        (∀ g ∈ grid.firmFixedGen, ∀ t : Fin T, 1 ≤ (t : ℕ) →
          s.p g t - s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤
            grid.ruFactor g * s.pRem g) ∧
        (∀ g ∈ grid.firmFixedGen, ∀ t : Fin T, 1 ≤ (t : ℕ) →
          s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ - s.p g t ≤
            grid.rdFactor g * s.pRem g) ∧
        (∀ g ∈ grid.firmCandGen, ∀ t : Fin T, 1 ≤ (t : ℕ) →
          s.p g t - s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤
            grid.ruFactor g * s.xInvGen g) ∧
        (∀ g ∈ grid.firmCandGen, ∀ t : Fin T, 1 ≤ (t : ℕ) →
          s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ - s.p g t ≤
            grid.rdFactor g * s.xInvGen g) ∧
        (∀ g ∈ grid.firmFixedGen, s.pRem g = grid.pMax g - s.xRetGen g) ∧
        ∀ g ∈ grid.firmFixedGen,
          grid.xRetGenMin g * grid.pMax g ≤ s.xRetGen g ∧
            s.xRetGen g ≤ grid.xRetGenMax g * grid.pMax g := by rfl

/-- Generation bounds for existing firm generator `g ∈ grid.firmFixedGen`. -/
theorem IsGeneratorFeasible.p_bounds_firmFixedGen {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.firmFixedGen) (t : Fin T) :
    0 ≤ s.p g t ∧ s.p g t ≤ s.pRem g - s.rUp g t := hs.1 g hg t
/-- Generation bounds for existing non-reserve renewable generator `g ∈ grid.renewFixedGen`. -/
theorem IsGeneratorFeasible.p_bounds_renewFixedGen_not_res {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.renewFixedGen) (hres : g ∉ grid.resProviders) (t : Fin T) :
    0 ≤ s.p g t ∧ s.p g t ≤ grid.pMax g * grid.fAvailable g t := hs.2.1 g hg hres t
/-- Generation bounds for existing reserve-providing renewable generator `g ∈ grid.renewFixedGen`.
-/
theorem IsGeneratorFeasible.p_bounds_renewFixedGen_res {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.renewFixedGen) (hres : g ∈ grid.resProviders) (t : Fin T) :
    0 ≤ s.p g t ∧ s.p g t ≤ grid.pMax g * grid.fAvailable g t - s.rUp g t := hs.2.2.1 g hg hres t
/-- Upward reserve bounds for existing firm generator `g ∈ grid.firmFixedGen`. -/
theorem IsGeneratorFeasible.rUp_bounds_firmFixedGen {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.firmFixedGen) (t : Fin T) :
    0 ≤ s.rUp g t ∧ s.rUp g t ≤ s.pRem g * grid.rUpFactor g := hs.2.2.2.1 g hg t
/-- Upward reserve bounds for existing reserve-providing renewable `g ∈ grid.renewFixedGen`. -/
theorem IsGeneratorFeasible.rUp_bounds_renewFixedGen_res {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.renewFixedGen) (hres : g ∈ grid.resProviders) (t : Fin T) :
    0 ≤ s.rUp g t ∧ s.rUp g t ≤ grid.pMax g * grid.fAvailable g t * grid.rUpFactor g :=
  hs.2.2.2.2.1 g hg hres t
/-- Generation bounds for candidate firm generator `g ∈ grid.firmCandGen`. -/
theorem IsGeneratorFeasible.p_bounds_firmCandGen {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.firmCandGen) (t : Fin T) :
    0 ≤ s.p g t ∧ s.p g t ≤ s.xInvGen g - s.rUp g t := hs.2.2.2.2.2.1 g hg t
/-- Generation bounds for candidate non-reserve renewable generator `g ∈ grid.renewCandGen`. -/
theorem IsGeneratorFeasible.p_bounds_renewCandGen_not_res {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.renewCandGen) (hres : g ∉ grid.resProviders) (t : Fin T) :
    0 ≤ s.p g t ∧ s.p g t ≤ s.xInvGen g * grid.fAvailable g t := hs.2.2.2.2.2.2.1 g hg hres t
/-- Generation bounds for candidate reserve-providing renewable generator `g ∈ grid.renewCandGen`.
-/
theorem IsGeneratorFeasible.p_bounds_renewCandGen_res {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.renewCandGen) (hres : g ∈ grid.resProviders) (t : Fin T) :
    0 ≤ s.p g t ∧ s.p g t ≤ s.xInvGen g * grid.fAvailable g t - s.rUp g t :=
  hs.2.2.2.2.2.2.2.1 g hg hres t
/-- Upward reserve bounds for candidate firm generator `g ∈ grid.firmCandGen`. -/
theorem IsGeneratorFeasible.rUp_bounds_firmCandGen {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.firmCandGen) (t : Fin T) :
    0 ≤ s.rUp g t ∧ s.rUp g t ≤ s.xInvGen g * grid.rUpFactor g := hs.2.2.2.2.2.2.2.2.1 g hg t
/-- Upward reserve bounds for candidate reserve-providing renewable `g ∈ grid.renewCandGen`. -/
theorem IsGeneratorFeasible.rUp_bounds_renewCandGen_res {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.renewCandGen) (hres : g ∈ grid.resProviders) (t : Fin T) :
    0 ≤ s.rUp g t ∧ s.rUp g t ≤ s.xInvGen g * grid.fAvailable g t * grid.rUpFactor g :=
  hs.2.2.2.2.2.2.2.2.2.1 g hg hres t
/-- Capacity investment bounds for candidate generator `g ∈ grid.candGen`. -/
theorem IsGeneratorFeasible.xInvGen_bounds {grid : PowerGrid G H T} {s : DispatchPlan G H T}
    (hs : IsGeneratorFeasible grid s) {g : G} (hg : g ∈ grid.candGen) :
    0 ≤ s.xInvGen g ∧ s.xInvGen g ≤ grid.xInvGenMax g := hs.2.2.2.2.2.2.2.2.2.2.1 g hg
/-- Single-step ramp-up bound for existing firm generator `g ∈ grid.firmFixedGen`. -/
theorem IsGeneratorFeasible.ramp_up_firmFixedGen {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.firmFixedGen) (t : Fin T) (ht : 1 ≤ (t : ℕ)) :
    s.p g t - s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤
      grid.ruFactor g * s.pRem g := hs.2.2.2.2.2.2.2.2.2.2.2.1 g hg t ht
/-- Single-step ramp-down bound for existing firm generator `g ∈ grid.firmFixedGen`. -/
theorem IsGeneratorFeasible.ramp_down_firmFixedGen {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.firmFixedGen) (t : Fin T) (ht : 1 ≤ (t : ℕ)) :
    s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ - s.p g t ≤
      grid.rdFactor g * s.pRem g := hs.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg t ht
/-- Single-step ramp-up bound for candidate firm generator `g ∈ grid.firmCandGen`. -/
theorem IsGeneratorFeasible.ramp_up_firmCandGen {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.firmCandGen) (t : Fin T) (ht : 1 ≤ (t : ℕ)) :
    s.p g t - s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤
      grid.ruFactor g * s.xInvGen g := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg t ht
/-- Single-step ramp-down bound for candidate firm generator `g ∈ grid.firmCandGen`. -/
theorem IsGeneratorFeasible.ramp_down_firmCandGen {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.firmCandGen) (t : Fin T) (ht : 1 ≤ (t : ℕ)) :
    s.p g ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ - s.p g t ≤
      grid.rdFactor g * s.xInvGen g := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg t ht
/-- Remaining capacity identity `pRem g = pMax g - xRetGen g` for `g ∈ grid.firmFixedGen`. -/
theorem IsGeneratorFeasible.pRem_eq {grid : PowerGrid G H T} {s : DispatchPlan G H T}
    (hs : IsGeneratorFeasible grid s) {g : G} (hg : g ∈ grid.firmFixedGen) :
    s.pRem g = grid.pMax g - s.xRetGen g := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg
/-- Capacity retirement bounds for existing firm generator `g ∈ grid.firmFixedGen`. -/
theorem IsGeneratorFeasible.xRetGen_bounds {grid : PowerGrid G H T} {s : DispatchPlan G H T}
    (hs : IsGeneratorFeasible grid s) {g : G} (hg : g ∈ grid.firmFixedGen) :
    grid.xRetGenMin g * grid.pMax g ≤ s.xRetGen g ∧
      s.xRetGen g ≤ grid.xRetGenMax g * grid.pMax g := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 g hg

/-- Restriction setting upward reserve to zero on generators outside `grid.resProviders`. -/
def IsZeroNonProviderReserve (grid : PowerGrid G H T) (s : DispatchPlan G H T) : Prop :=
  ∀ g, g ∉ grid.resProviders → ∀ t, s.rUp g t = 0

lemma isZeroNonProviderReserve_def (grid : PowerGrid G H T) (s : DispatchPlan G H T) :
    IsZeroNonProviderReserve grid s = (∀ g, g ∉ grid.resProviders → ∀ t, s.rUp g t = 0) := by rfl

@[simp, grind =] lemma isZeroNonProviderReserve_iff {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} :
    IsZeroNonProviderReserve grid s ↔ ∀ g, g ∉ grid.resProviders → ∀ t, s.rUp g t = 0 := by rfl

/-- Full primal feasibility for the baseline capacity expansion and dispatch model. -/
def IsBaselineFeasible [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (s : DispatchPlan G H T) : Prop :=
  IsBalanceFeasible grid s ∧ IsReserveMarginFeasible grid s ∧ IsStorageFeasible grid s ∧
    IsGeneratorFeasible grid s

lemma isBaselineFeasible_def [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (s : DispatchPlan G H T) : IsBaselineFeasible grid s =
      (IsBalanceFeasible grid s ∧ IsReserveMarginFeasible grid s ∧ IsStorageFeasible grid s ∧
        IsGeneratorFeasible grid s) := by rfl

@[simp, grind =] lemma isBaselineFeasible_iff [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s : DispatchPlan G H T} : IsBaselineFeasible grid s ↔
      IsBalanceFeasible grid s ∧ IsReserveMarginFeasible grid s ∧ IsStorageFeasible grid s ∧
        IsGeneratorFeasible grid s := by rfl

/-- Power-balance feasibility projection. -/
theorem IsBaselineFeasible.isBalanceFeasible [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s : DispatchPlan G H T} (hs : IsBaselineFeasible grid s) :
    IsBalanceFeasible grid s := hs.1
/-- Reserve-margin feasibility projection. -/
theorem IsBaselineFeasible.isReserveMarginFeasible [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s : DispatchPlan G H T} (hs : IsBaselineFeasible grid s) :
    IsReserveMarginFeasible grid s := hs.2.1
/-- Storage feasibility projection. -/
theorem IsBaselineFeasible.isStorageFeasible [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s : DispatchPlan G H T} (hs : IsBaselineFeasible grid s) :
    IsStorageFeasible grid s := hs.2.2.1
/-- Generator feasibility projection. -/
theorem IsBaselineFeasible.isGeneratorFeasible [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s : DispatchPlan G H T} (hs : IsBaselineFeasible grid s) :
    IsGeneratorFeasible grid s := hs.2.2.2

/-- Set of all baseline-feasible dispatch plans for `grid`. -/
def baselineFeasibleSet [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T) :
    Set (DispatchPlan G H T) := {s | IsBaselineFeasible grid s}

lemma baselineFeasibleSet_def [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T) :
    baselineFeasibleSet grid = {s | IsBaselineFeasible grid s} := by rfl

@[simp, grind =] lemma mem_baselineFeasibleSet_iff [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s : DispatchPlan G H T} :
    s ∈ baselineFeasibleSet grid ↔ IsBaselineFeasible grid s := by rfl

/-- Optimality for the baseline capacity expansion and dispatch model. -/
def IsBaselineOptimal [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (s : DispatchPlan G H T) : Prop :=
  IsBaselineFeasible grid s ∧
    ∀ s', IsBaselineFeasible grid s' → baselineCost grid s ≤ baselineCost grid s'

lemma isBaselineOptimal_def [Fintype G] [Fintype H] [NeZero T] (grid : PowerGrid G H T)
    (s : DispatchPlan G H T) : IsBaselineOptimal grid s = (IsBaselineFeasible grid s ∧
      ∀ s', IsBaselineFeasible grid s' → baselineCost grid s ≤ baselineCost grid s') := by rfl

@[grind =] lemma isBaselineOptimal_iff [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s : DispatchPlan G H T} : IsBaselineOptimal grid s ↔
      IsBaselineFeasible grid s ∧
        ∀ s', IsBaselineFeasible grid s' → baselineCost grid s ≤ baselineCost grid s' := by rfl

/-- A baseline-optimal dispatch plan is baseline-feasible. -/
theorem IsBaselineOptimal.isBaselineFeasible [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s : DispatchPlan G H T} (hs : IsBaselineOptimal grid s) :
    IsBaselineFeasible grid s := hs.1

/-- A baseline-optimal dispatch plan minimizes `baselineCost grid` over feasible plans. -/
theorem IsBaselineOptimal.baselineCost_le [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s s' : DispatchPlan G H T} (hs : IsBaselineOptimal grid s)
    (hs' : IsBaselineFeasible grid s') : baselineCost grid s ≤ baselineCost grid s' := hs.2 s' hs'

/-- Any two baseline-optimal dispatch plans attain the same optimal baseline cost. -/
theorem IsBaselineOptimal.baselineCost_eq [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s₁ s₂ : DispatchPlan G H T}
    (hs₁ : IsBaselineOptimal grid s₁) (hs₂ : IsBaselineOptimal grid s₂) :
    baselineCost grid s₁ = baselineCost grid s₂ :=
  le_antisymm (hs₁.baselineCost_le hs₂.isBaselineFeasible)
    (hs₂.baselineCost_le hs₁.isBaselineFeasible)

/-- The objective value of any baseline-optimal plan equals `sInf` over `baselineFeasibleSet`. -/
theorem IsBaselineOptimal.baselineCost_eq_sInf [Fintype G] [Fintype H] [NeZero T]
    {grid : PowerGrid G H T} {s : DispatchPlan G H T} (hs : IsBaselineOptimal grid s) :
    baselineCost grid s = sInf (baselineCost grid '' baselineFeasibleSet grid) :=
  (show IsLeast (baselineCost grid '' baselineFeasibleSet grid) (baselineCost grid s) from
    ⟨⟨s, mem_baselineFeasibleSet_iff.mpr hs.isBaselineFeasible, rfl⟩,
      by rintro _ ⟨s', hs', rfl⟩; exact hs.baselineCost_le (mem_baselineFeasibleSet_iff.mp hs')⟩
    ).csInf_eq.symm

end Constraints

/-! ### Cyclic storage conservation and horizon-integrated energy balance -/

section ConservationAndRamping
variable {G H : Type*} {T : ℕ}

private lemma soc_partial_sum [NeZero T] {grid : PowerGrid G H T} {s : DispatchPlan G H T}
    (hs : IsStorageFeasible grid s) (h : H) (k : ℕ) (hk : k < T) :
    s.v h ⟨k, hk⟩ = s.vIni h + ∑ j : Fin (k + 1),
      (grid.eta h * s.pStCh h ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ -
        s.pStDis h ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩) := by
  induction k with
  | zero =>
      rw [Fin.sum_univ_one]
      have hz1 : (⟨0, hk⟩ : Fin T) = ⟨0, NeZero.pos T⟩ := rfl
      have hz2 : (⟨(0 : Fin 1).1, Nat.lt_of_lt_of_le (0 : Fin 1).2 hk⟩ : Fin T) =
          ⟨0, NeZero.pos T⟩ := rfl
      rw [hz1, hz2, hs.soc_zero h]; ring
  | succ k ih =>
      have hk' : k < T := Nat.lt_of_succ_lt hk
      rw [Fin.sum_univ_castSucc]
      have hsucc := hs.soc_succ h ⟨k + 1, hk⟩ (Nat.succ_pos k)
      simp only [Nat.add_sub_cancel] at hsucc
      change s.v h ⟨k + 1, hk⟩ = s.vIni h + ((∑ j : Fin (k + 1),
        (grid.eta h * s.pStCh h ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩ -
          s.pStDis h ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩)) +
        (grid.eta h * s.pStCh h ⟨k + 1, hk⟩ - s.pStDis h ⟨k + 1, hk⟩))
      rw [hsucc, ih hk']; ring

/-- Over a complete cyclic horizon, total discharging energy equals round-trip efficiency `eta h`
times total charging energy. -/
theorem IsStorageFeasible.sum_pStDis_eq_eta_mul_sum_pStCh [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) (h : H) :
    ∑ t : Fin T, s.pStDis h t = grid.eta h * ∑ t : Fin T, s.pStCh h t := by
  have hpos : 0 < T := NeZero.pos T
  have htel := soc_partial_sum hs h (T - 1) (Nat.sub_lt hpos Nat.one_pos)
  rw [← hs.soc_cyclic h] at htel
  have hsum_eq :
      (∑ j : Fin (T - 1 + 1),
          (grid.eta h * s.pStCh h ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_lt hpos Nat.one_pos)⟩ -
            s.pStDis h ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_lt hpos Nat.one_pos)⟩)) =
        ∑ t : Fin T, (grid.eta h * s.pStCh h t - s.pStDis h t) :=
    Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hpos)) _ _ fun _ ↦ rfl
  rw [hsum_eq, Finset.sum_sub_distrib, ← Finset.mul_sum] at htel
  linarith

/-- Net cyclic charging minus discharging over the horizon equals `(1 - eta h)` times total
charging energy. -/
theorem IsStorageFeasible.sum_pStCh_sub_pStDis_eq [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsStorageFeasible grid s) (h : H) :
    ∑ t : Fin T, (s.pStCh h t - s.pStDis h t) = (1 - grid.eta h) * ∑ t : Fin T, s.pStCh h t := by
  rw [Finset.sum_sub_distrib, hs.sum_pStDis_eq_eta_mul_sum_pStCh h]; ring

/-- Nonnegativity of net cyclic storage charging loss when `eta h ≤ 1`. -/
theorem IsStorageFeasible.sum_pStCh_sub_pStDis_nonneg [NeZero T] {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hg : IsWellFormedGrid grid) (hs : IsStorageFeasible grid s) (h : H) :
    0 ≤ ∑ t : Fin T, (s.pStCh h t - s.pStDis h t) := by
  rw [hs.sum_pStCh_sub_pStDis_eq h]
  exact mul_nonneg (sub_nonneg.mpr (hg.eta_le_one h))
    (Finset.sum_nonneg fun t _ ↦ hs.pStCh_nonneg h t)

/-- Total generation across the horizon equals total demand plus total cyclic storage conversion
losses plus net positive minus negative power imbalance. -/
theorem IsBaselineFeasible.sum_gen_eq_sum_demand_add_storageLoss_add_imbalance [Fintype G]
    [Fintype H] [NeZero T] {grid : PowerGrid G H T} {s : DispatchPlan G H T}
    (hs : IsBaselineFeasible grid s) :
    ∑ t : Fin T, ∑ g : G, s.p g t =
      (∑ t : Fin T, grid.demand t) +
        (∑ h : H, (1 - grid.eta h) * ∑ t : Fin T, s.pStCh h t) -
        (∑ t : Fin T, s.deltaNeg t) + ∑ t : Fin T, s.deltaPos t := by
  have hbal : (∑ t : Fin T, ∑ g : G, s.p g t) =
      ∑ t : Fin T, (grid.demand t + (∑ h : H, (s.pStCh h t - s.pStDis h t)) -
        s.deltaNeg t + s.deltaPos t) :=
    Finset.sum_congr rfl fun t _ ↦ hs.isBalanceFeasible.power_balance t
  rw [hbal, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_comm (f := fun t h ↦ s.pStCh h t - s.pStDis h t)]
  have hst : (∑ h : H, ∑ t : Fin T, (s.pStCh h t - s.pStDis h t)) =
      ∑ h : H, (1 - grid.eta h) * ∑ t : Fin T, s.pStCh h t :=
    Finset.sum_congr rfl fun h _ ↦ hs.isStorageFeasible.sum_pStCh_sub_pStDis_eq h
  rw [hst]

private lemma sub_le_of_step_bound {f : Fin T → ℝ} {B : ℝ}
    (hstep : ∀ t : Fin T, 1 ≤ (t : ℕ) →
      f t - f ⟨(t : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ ≤ B) :
    ∀ {k : ℕ} (t₁ t₂ : Fin T), (t₂ : ℕ) - (t₁ : ℕ) = k → t₁ ≤ t₂ → f t₂ - f t₁ ≤ (k : ℝ) * B
  | 0, t₁, t₂, hk, hle => by
      have hEq : t₁ = t₂ := Fin.ext (Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hk))
      subst hEq; simp
  | k + 1, t₁, ⟨n + 1, hn⟩, hk, _ => by
      have hk' : n + 1 - (t₁ : ℕ) = k + 1 := hk
      have ht₁_le : (t₁ : ℕ) ≤ n := by omega
      let prev : Fin T := ⟨n, (Nat.lt_succ_self n).trans hn⟩
      have ih := sub_le_of_step_bound hstep t₁ prev (by change n - (t₁ : ℕ) = k; omega) ht₁_le
      have h1 := hstep ⟨n + 1, hn⟩ (Nat.succ_pos n)
      simp only [Nat.add_sub_cancel] at h1
      push_cast; linarith
  | k + 1, _, ⟨0, _⟩, hk, _ => by simp at hk

/-- Multi-step ramp-up bound for existing firm generator `g ∈ grid.firmFixedGen`. -/
theorem IsGeneratorFeasible.p_sub_p_le_firmFixedGen {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.firmFixedGen) {t₁ t₂ : Fin T} (hle : t₁ ≤ t₂) :
    s.p g t₂ - s.p g t₁ ≤ (((t₂ : ℕ) - (t₁ : ℕ) : ℕ) : ℝ) * (grid.ruFactor g * s.pRem g) :=
  sub_le_of_step_bound (hs.ramp_up_firmFixedGen hg) t₁ t₂ rfl hle

/-- Multi-step ramp-down bound for existing firm generator `g ∈ grid.firmFixedGen`. -/
theorem IsGeneratorFeasible.p_sub_p_le_rdFactor_firmFixedGen {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.firmFixedGen) {t₁ t₂ : Fin T} (hle : t₁ ≤ t₂) :
    s.p g t₁ - s.p g t₂ ≤ (((t₂ : ℕ) - (t₁ : ℕ) : ℕ) : ℝ) * (grid.rdFactor g * s.pRem g) := by
  have h := sub_le_of_step_bound (f := fun t ↦ -s.p g t) (B := grid.rdFactor g * s.pRem g)
    (fun t ht ↦ by linarith [hs.ramp_down_firmFixedGen hg t ht]) t₁ t₂ rfl hle
  linarith

/-- Multi-step ramp-up bound for candidate firm generator `g ∈ grid.firmCandGen`. -/
theorem IsGeneratorFeasible.p_sub_p_le_firmCandGen {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.firmCandGen) {t₁ t₂ : Fin T} (hle : t₁ ≤ t₂) :
    s.p g t₂ - s.p g t₁ ≤ (((t₂ : ℕ) - (t₁ : ℕ) : ℕ) : ℝ) * (grid.ruFactor g * s.xInvGen g) :=
  sub_le_of_step_bound (hs.ramp_up_firmCandGen hg) t₁ t₂ rfl hle

/-- Multi-step ramp-down bound for candidate firm generator `g ∈ grid.firmCandGen`. -/
theorem IsGeneratorFeasible.p_sub_p_le_rdFactor_firmCandGen {grid : PowerGrid G H T}
    {s : DispatchPlan G H T} (hs : IsGeneratorFeasible grid s) {g : G}
    (hg : g ∈ grid.firmCandGen) {t₁ t₂ : Fin T} (hle : t₁ ≤ t₂) :
    s.p g t₁ - s.p g t₂ ≤ (((t₂ : ℕ) - (t₁ : ℕ) : ℕ) : ℝ) * (grid.rdFactor g * s.xInvGen g) := by
  have h := sub_le_of_step_bound (f := fun t ↦ -s.p g t) (B := grid.rdFactor g * s.xInvGen g)
    (fun t ht ↦ by linarith [hs.ramp_down_firmCandGen hg t ht]) t₁ t₂ rfl hle
  linarith

end ConservationAndRamping

end Papers.arxiv_2401_13163
