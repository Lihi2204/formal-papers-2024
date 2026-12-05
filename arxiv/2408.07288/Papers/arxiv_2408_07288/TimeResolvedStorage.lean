module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miguel Heleno, Paul Lesur, Alexandre Moreira, "A Modeling Framework for Equitable Deployment
of Energy Storage in Disadvantaged Communities", arXiv:2408.07288v1,
https://arxiv.org/abs/2408.07288v1. Original paper copyright (c) 2024 Miguel Heleno, Paul Lesur,
Alexandre Moreira, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Time-Resolved Rooftop Solar–Storage Dispatch and Exact Self-Consumption

Formalization of Section 3.3.1 ("Time-resolved model"), the exact self-consumption and surplus
threshold characterization of Section 3.3.2, and battery dispatch conservation bounds of Section
3.3.3 in Miguel Heleno, Paul Lesur, and Alexandre Moreira, *A Modeling Framework for Equitable
Deployment of Energy Storage in Disadvantaged Communities* (`arXiv:2408.07288v1`,
<https://arxiv.org/abs/2408.07288v1>).

## Main declarations

- **Time profiles and dispatch variables**: `HouseholdTimeProfile`,
  `HouseholdTimeProfile.annualZeta`, `HouseholdTimeProfile.annualZeta_def`,
  `HouseholdTimeProfile.annualZeta_apply`, `HourlyDispatch`, `HourlyDispatch.aggSc`,
  `HourlyDispatch.aggSc_def`, `HourlyDispatch.aggSc_apply`, `HourlyDispatch.aggSg`,
  `HourlyDispatch.aggSg_def`, `HourlyDispatch.aggSg_apply`, `HourlyDispatch.aggSt`,
  `HourlyDispatch.aggSt_def`, `HourlyDispatch.aggSt_apply`, `HourlyDispatch.aggPc`,
  `HourlyDispatch.aggPc_def`, `HourlyDispatch.aggPc_apply`.
- **Literal vs. repaired state-of-charge transition**: `IsLiteralSocEq`, `isLiteralSocEq_def`,
  `isLiteralSocEq_iff`, `IsLiteralSocEq.pc_eq_pd`, `IsLiteralSocEq.pd_eq_zero_of_zeta_zero`,
  `IsTimeResolvedDispatch`, `isTimeResolvedDispatch_def`, `isTimeResolvedDispatch_iff`.
- **Conservation and capacity bounds**: `IsTimeResolvedDispatch.soc_telescope`,
  `IsTimeResolvedDispatch.aggPc_eq_aggSt_of_periodic`,
  `IsTimeResolvedDispatch.annual_energy_balance`,
  `IsTimeResolvedDispatch.aggSc_add_aggSg_add_aggPc`,
  `IsTimeResolvedDispatch.aggSt_le_aggPc_of_soc_le`,
  `IsTimeResolvedDispatch.eq_zero_of_cap_zero`, `IsTimeResolvedDispatch.aggSt_le_cap_div_dur`,
  `exists_repaired_not_literal_dispatch`.
- **Exact self-consumption curve and surplus threshold**: `exactSelfConsumption`,
  `exactSelfConsumption_def`, `exactSelfConsumption_apply`, `exactSurplus`, `exactSurplus_def`,
  `exactSurplus_apply`, `exactSelfConsumption_add_exactSurplus`, `IsSurplusThreshold`,
  `isSurplusThreshold_def`, `isSurplusThreshold_iff`,
  `exactSelfConsumption_eq_linear_of_le_threshold`,
  `exactSelfConsumption_lt_linear_of_gt_threshold`, `exactSelfConsumption_concaveOn`,
  `exactSelfConsumption_monotone`, `exactSelfConsumption_zero`, `exists_isSurplusThreshold`,
  `IsTimeResolvedDispatch.aggSc_le_exactSelfConsumption`,
  `IsTimeResolvedDispatch.aggSc_add_aggSt_le_linear`,
  `exists_noBattery_exactSelfConsumption_dispatch`.

## Source correspondence

Corresponds to `arXiv:2408.07288v1`:
- Section 3.3.1 (`eq:stagg`–`eq:lim_dc`): `HourlyDispatch`, aggregate energy functionals
  `HourlyDispatch.aggSc`, `HourlyDispatch.aggSg`, `HourlyDispatch.aggSt`, `IsLiteralSocEq`,
  `IsTimeResolvedDispatch`, and conservation/bound theorems linking the hourly model to annual
  rooftop solar balance (`eqn:rooftop_generation` and `eqn:rtop_generation`).
- Section 3.3.2 (`eqn:rts_sc`): `exactSelfConsumption`, `exactSurplus`, `IsSurplusThreshold`,
  linearity below and strict deficit above the surplus threshold $Z_k^1$, concavity, monotonicity,
  and existence of $Z_k^1$.
- Section 3.3.3 (`eqn:g_batt`): `IsTimeResolvedDispatch.aggSc_le_exactSelfConsumption`,
  `IsTimeResolvedDispatch.aggSc_add_aggSt_le_linear`, and
  `exists_noBattery_exactSelfConsumption_dispatch`.

## Formalization notes

- In Section 3.3.1, Eq. (`eq:soc_lim`) writes the subscript order as $soc_{t,k}$ instead of
  $soc_{k,t}$, and nonnegativity constraints (`0 ≤ sc`, `0 ≤ sg`, `0 ≤ soc`) are stated explicitly
  in `IsTimeResolvedDispatch`.
- Battery duration is written $D^{batt}$ in Eqs. (`eq:lim_ch`)–(`eq:lim_dc`) and Section 3.3.3,
  and $D$ in Section 3.3.2; here it is unified as `dur`.
- Eq. (`eqn:rts_sc`) uses $d^{rts}_k \le Z_k^1$ while Figure 1 writes $d^{rts}_k < Z_k^1$ and
  Eq. (`eqn:g_batt`) puts the equality case in the second branch; both branches agree at
  $d^{rts}_k = Z_k^1$ (`exactSelfConsumption_eq_linear_of_le_threshold`).
- Concavity `exactSelfConsumption_concaveOn` holds without requiring `0 ≤ prof.zeta t`,
  `exists_isSurplusThreshold` requires only `∀ t, 0 ≤ prof.eld t` and `∃ t, 0 < prof.zeta t`,
  and `exists_noBattery_exactSelfConsumption_dispatch` holds for any `dur : ℝ`.
- In Section 3.3.1, Eq. (`eq:soc`) is printed as $soc_{k,t} = soc_{k,t} + pc_{k,t} - pd_{k,t}$
  with identical time indices on both sides, which forces $pc_{k,t} = pd_{k,t}$ at every hour
  (`IsLiteralSocEq.pc_eq_pd`), prevents nighttime battery discharge whenever $\zeta_{\tau,t} = 0$
  (`IsLiteralSocEq.pd_eq_zero_of_zeta_zero`), and excludes intertemporal charge-then-discharge
  schedules (`exists_repaired_not_literal_dispatch`). The intended temporal transition
  $soc_{k,t+1} = soc_{k,t} + pc_{k,t} - pd_{k,t}$ over `Fin (T + 1)` is formalized in
  `IsTimeResolvedDispatch.soc_transition`.
-/

@[expose] public section

namespace Papers.arxiv_2408_07288

/-! ### 1. Time profiles and hourly dispatch structures -/

section ProfilesAndDispatch

/-- Household hourly solar productivity and electricity demand profile over `T` time periods. -/
@[ext]
structure HouseholdTimeProfile (T : ℕ) where
  /-- Hourly solar productivity factor $\zeta_{\tau,t}$. -/
  zeta : Fin T → ℝ
  /-- Hourly household electricity demand $eld_{k,t}$. -/
  eld : Fin T → ℝ

/-- Annual (total) solar productivity factor $\sum_{t} \zeta_{\tau,t}$ of a household profile. -/
def HouseholdTimeProfile.annualZeta {T : ℕ} (prof : HouseholdTimeProfile T) : ℝ :=
  ∑ t : Fin T, prof.zeta t

/-- Definitional unfolding lemma for `HouseholdTimeProfile.annualZeta`. -/
lemma HouseholdTimeProfile.annualZeta_def {T : ℕ} (prof : HouseholdTimeProfile T) :
    prof.annualZeta = ∑ t : Fin T, prof.zeta t := rfl

/-- Simplification lemma for `HouseholdTimeProfile.annualZeta`. -/
@[simp, grind =]
lemma HouseholdTimeProfile.annualZeta_apply {T : ℕ} (prof : HouseholdTimeProfile T) :
    prof.annualZeta = ∑ t : Fin T, prof.zeta t := rfl

/-- Hourly rooftop solar and battery dispatch decision variables over `T` time periods, with
battery state of charge `soc` indexed on `Fin (T + 1)` covering initial and terminal states. -/
@[ext]
structure HourlyDispatch (T : ℕ) where
  /-- Hourly self-consumed rooftop solar electricity $sc^{rts}_{k,t}$. -/
  sc : Fin T → ℝ
  /-- Hourly rooftop solar electricity injected directly into the grid $sg^{rts}_{k,t}$. -/
  sg : Fin T → ℝ
  /-- Hourly battery charging power/energy $pc_{k,t}$. -/
  pc : Fin T → ℝ
  /-- Hourly battery discharging power/energy $pd_{k,t}$. -/
  pd : Fin T → ℝ
  /-- Battery state of charge $soc_{k,t}$ across period boundaries `0 .. T`. -/
  soc : Fin (T + 1) → ℝ

variable {T : ℕ}

/-- Aggregate self-consumed rooftop solar energy $\sum_t sc^{rts}_{k,t}$ (`eq:scagg`). -/
def HourlyDispatch.aggSc (u : HourlyDispatch T) : ℝ :=
  ∑ t : Fin T, u.sc t

/-- Definitional unfolding lemma for `HourlyDispatch.aggSc`. -/
lemma HourlyDispatch.aggSc_def (u : HourlyDispatch T) :
    u.aggSc = ∑ t : Fin T, u.sc t := rfl

/-- Simplification lemma for `HourlyDispatch.aggSc`. -/
@[simp, grind =]
lemma HourlyDispatch.aggSc_apply (u : HourlyDispatch T) :
    u.aggSc = ∑ t : Fin T, u.sc t := rfl

/-- Aggregate grid-injected rooftop solar energy $\sum_t sg^{rts}_{k,t}$ (`eq:sgagg`). -/
def HourlyDispatch.aggSg (u : HourlyDispatch T) : ℝ :=
  ∑ t : Fin T, u.sg t

/-- Definitional unfolding lemma for `HourlyDispatch.aggSg`. -/
lemma HourlyDispatch.aggSg_def (u : HourlyDispatch T) :
    u.aggSg = ∑ t : Fin T, u.sg t := rfl

/-- Simplification lemma for `HourlyDispatch.aggSg`. -/
@[simp, grind =]
lemma HourlyDispatch.aggSg_apply (u : HourlyDispatch T) :
    u.aggSg = ∑ t : Fin T, u.sg t := rfl

/-- Aggregate stored and discharged battery energy $\sum_t pd_{k,t}$ (`eq:stagg`). -/
def HourlyDispatch.aggSt (u : HourlyDispatch T) : ℝ :=
  ∑ t : Fin T, u.pd t

/-- Definitional unfolding lemma for `HourlyDispatch.aggSt`. -/
lemma HourlyDispatch.aggSt_def (u : HourlyDispatch T) :
    u.aggSt = ∑ t : Fin T, u.pd t := rfl

/-- Simplification lemma for `HourlyDispatch.aggSt`. -/
@[simp, grind =]
lemma HourlyDispatch.aggSt_apply (u : HourlyDispatch T) :
    u.aggSt = ∑ t : Fin T, u.pd t := rfl

/-- Aggregate energy charged into the battery $\sum_t pc_{k,t}$. -/
def HourlyDispatch.aggPc (u : HourlyDispatch T) : ℝ :=
  ∑ t : Fin T, u.pc t

/-- Definitional unfolding lemma for `HourlyDispatch.aggPc`. -/
lemma HourlyDispatch.aggPc_def (u : HourlyDispatch T) :
    u.aggPc = ∑ t : Fin T, u.pc t := rfl

/-- Simplification lemma for `HourlyDispatch.aggPc`. -/
@[simp, grind =]
lemma HourlyDispatch.aggPc_apply (u : HourlyDispatch T) :
    u.aggPc = ∑ t : Fin T, u.pc t := rfl

end ProfilesAndDispatch

/-! ### 2. Literal vs. repaired state-of-charge equation and time-resolved feasibility -/

section DispatchFeasibility

variable {T : ℕ}

/-- Literal transcription of Eq. (`eq:soc`) as printed
(`soc t.castSucc = soc t.castSucc + pc - pd`), capturing the indexing typo that equates `soc` at
the same period on both sides. -/
structure IsLiteralSocEq (u : HourlyDispatch T) : Prop where
  /-- Literal printed state-of-charge equality at each period `t`. -/
  soc_eq : ∀ t : Fin T, u.soc t.castSucc = u.soc t.castSucc + u.pc t - u.pd t

/-- Definitional unfolding lemma for `IsLiteralSocEq`. -/
lemma isLiteralSocEq_def (u : HourlyDispatch T) :
    IsLiteralSocEq u ↔
      ∀ t : Fin T, u.soc t.castSucc = u.soc t.castSucc + u.pc t - u.pd t :=
  ⟨fun h ↦ h.soc_eq, fun h ↦ ⟨h⟩⟩

/-- Simplification lemma for `IsLiteralSocEq`. -/
@[simp, grind =]
lemma isLiteralSocEq_iff (u : HourlyDispatch T) :
    IsLiteralSocEq u ↔
      ∀ t : Fin T, u.soc t.castSucc = u.soc t.castSucc + u.pc t - u.pd t :=
  isLiteralSocEq_def u

/-- The literal printed Eq. (`eq:soc`) forces battery charging and discharging to match at every
hour (`pc = pd`), preventing intertemporal energy shifting. -/
theorem IsLiteralSocEq.pc_eq_pd {u : HourlyDispatch T} (h : IsLiteralSocEq u) (t : Fin T) :
    u.pc t = u.pd t := by
  have ht := h.soc_eq t
  linarith

/-- Under the literal printed Eq. (`eq:soc`), combined with the solar generation balance
(`eq:solar_time`) and nonnegativity of `sc`, `sg`, `pc`, a battery cannot discharge during any
period `t` with zero solar productivity (`prof.zeta t = 0`). -/
theorem IsLiteralSocEq.pd_eq_zero_of_zeta_zero {prof : HouseholdTimeProfile T}
    {dRts : ℝ} {u : HourlyDispatch T}
    (hLit : IsLiteralSocEq u)
    (hBal : ∀ t : Fin T, u.sc t + u.sg t + u.pc t = dRts * prof.zeta t)
    (hSc : ∀ t : Fin T, 0 ≤ u.sc t) (hSg : ∀ t : Fin T, 0 ≤ u.sg t)
    (hPc : ∀ t : Fin T, 0 ≤ u.pc t) {t : Fin T} (hZeta : prof.zeta t = 0) :
    u.pc t = 0 ∧ u.pd t = 0 := by
  have hSum : u.sc t + u.sg t + u.pc t = 0 := by rw [hBal t, hZeta, mul_zero]
  have hPc0 : u.pc t = 0 := by linarith [hSc t, hSg t, hPc t]
  exact ⟨hPc0, by linarith [hLit.pc_eq_pd t]⟩

/-- Feasibility predicate for the repaired Section 3.3.1 time-resolved rooftop solar and storage
operation model for rooftop PV capacity `dRts`, battery capacity `capBatt`, and battery duration
`dur`. -/
structure IsTimeResolvedDispatch (prof : HouseholdTimeProfile T) (dRts capBatt dur : ℝ)
    (u : HourlyDispatch T) : Prop where
  /-- Hourly solar generation balance (`eq:solar_time`). -/
  solar_balance : ∀ t : Fin T, u.sc t + u.sg t + u.pc t = dRts * prof.zeta t
  /-- Nonnegativity of hourly self-consumption. -/
  sc_nonneg : ∀ t : Fin T, 0 ≤ u.sc t
  /-- Nonnegativity of hourly grid injection. -/
  sg_nonneg : ∀ t : Fin T, 0 ≤ u.sg t
  /-- Hourly self-consumption bounded by hourly demand (`eq:sc_time`). -/
  sc_le_eld : ∀ t : Fin T, u.sc t ≤ prof.eld t
  /-- Repaired intertemporal battery state-of-charge transition (`eq:soc`). -/
  soc_transition : ∀ t : Fin T, u.soc t.succ = u.soc t.castSucc + u.pc t - u.pd t
  /-- Nonnegativity of battery state of charge. -/
  soc_nonneg : ∀ t : Fin (T + 1), 0 ≤ u.soc t
  /-- Battery capacity upper bound on state of charge (`eq:soc_lim`). -/
  soc_le_cap : ∀ t : Fin (T + 1), u.soc t ≤ capBatt
  /-- Nonnegativity of hourly battery charging (`eq:lim_ch`). -/
  pc_nonneg : ∀ t : Fin T, 0 ≤ u.pc t
  /-- Duration-scaled charging power limit (`eq:lim_ch`). -/
  pc_mul_dur_le : ∀ t : Fin T, u.pc t * dur ≤ capBatt
  /-- Nonnegativity of hourly battery discharging (`eq:lim_dc`). -/
  pd_nonneg : ∀ t : Fin T, 0 ≤ u.pd t
  /-- Duration-scaled discharging power limit (`eq:lim_dc`). -/
  pd_mul_dur_le : ∀ t : Fin T, u.pd t * dur ≤ capBatt

/-- Definitional unfolding lemma for `IsTimeResolvedDispatch`. -/
lemma isTimeResolvedDispatch_def (prof : HouseholdTimeProfile T) (dRts capBatt dur : ℝ)
    (u : HourlyDispatch T) :
    IsTimeResolvedDispatch prof dRts capBatt dur u ↔
      (∀ t : Fin T, u.sc t + u.sg t + u.pc t = dRts * prof.zeta t) ∧
      (∀ t : Fin T, 0 ≤ u.sc t) ∧
      (∀ t : Fin T, 0 ≤ u.sg t) ∧
      (∀ t : Fin T, u.sc t ≤ prof.eld t) ∧
      (∀ t : Fin T, u.soc t.succ = u.soc t.castSucc + u.pc t - u.pd t) ∧
      (∀ t : Fin (T + 1), 0 ≤ u.soc t) ∧
      (∀ t : Fin (T + 1), u.soc t ≤ capBatt) ∧
      (∀ t : Fin T, 0 ≤ u.pc t) ∧
      (∀ t : Fin T, u.pc t * dur ≤ capBatt) ∧
      (∀ t : Fin T, 0 ≤ u.pd t) ∧
      (∀ t : Fin T, u.pd t * dur ≤ capBatt) :=
  ⟨fun h ↦ ⟨h.solar_balance, h.sc_nonneg, h.sg_nonneg, h.sc_le_eld, h.soc_transition,
      h.soc_nonneg, h.soc_le_cap, h.pc_nonneg, h.pc_mul_dur_le, h.pd_nonneg, h.pd_mul_dur_le⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

/-- Simplification lemma for `IsTimeResolvedDispatch`. -/
@[simp, grind =]
lemma isTimeResolvedDispatch_iff (prof : HouseholdTimeProfile T) (dRts capBatt dur : ℝ)
    (u : HourlyDispatch T) :
    IsTimeResolvedDispatch prof dRts capBatt dur u ↔
      (∀ t : Fin T, u.sc t + u.sg t + u.pc t = dRts * prof.zeta t) ∧
      (∀ t : Fin T, 0 ≤ u.sc t) ∧
      (∀ t : Fin T, 0 ≤ u.sg t) ∧
      (∀ t : Fin T, u.sc t ≤ prof.eld t) ∧
      (∀ t : Fin T, u.soc t.succ = u.soc t.castSucc + u.pc t - u.pd t) ∧
      (∀ t : Fin (T + 1), 0 ≤ u.soc t) ∧
      (∀ t : Fin (T + 1), u.soc t ≤ capBatt) ∧
      (∀ t : Fin T, 0 ≤ u.pc t) ∧
      (∀ t : Fin T, u.pc t * dur ≤ capBatt) ∧
      (∀ t : Fin T, 0 ≤ u.pd t) ∧
      (∀ t : Fin T, u.pd t * dur ≤ capBatt) :=
  isTimeResolvedDispatch_def prof dRts capBatt dur u

end DispatchFeasibility

/-! ### 3. Conservation and capacity-bound theorems -/

section ConservationAndBounds

variable {T : ℕ}

private lemma fin_sum_succ_sub_castSucc (f : Fin (T + 1) → ℝ) :
    ∑ t : Fin T, (f t.succ - f t.castSucc) = f (Fin.last T) - f 0 := by
  have hSucc : ∑ i : Fin (T + 1), f i = f 0 + ∑ t : Fin T, f t.succ :=
    Fin.sum_univ_succ f
  have hCast : ∑ i : Fin (T + 1), f i = (∑ t : Fin T, f t.castSucc) + f (Fin.last T) :=
    Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]
  linarith

/-- Telescoping state-of-charge conservation: net change in battery state of charge over the
horizon equals total energy charged minus total energy discharged. -/
theorem IsTimeResolvedDispatch.soc_telescope {prof : HouseholdTimeProfile T}
    {dRts capBatt dur : ℝ} {u : HourlyDispatch T}
    (h : IsTimeResolvedDispatch prof dRts capBatt dur u) :
    u.soc (Fin.last T) - u.soc 0 = u.aggPc - u.aggSt := by
  rw [HourlyDispatch.aggPc_apply, HourlyDispatch.aggSt_apply, ← Finset.sum_sub_distrib]
  have hSum : ∑ t : Fin T, (u.pc t - u.pd t) = ∑ t : Fin T, (u.soc t.succ - u.soc t.castSucc) :=
    Finset.sum_congr rfl fun t _ ↦ by linarith [h.soc_transition t]
  rw [hSum, fin_sum_succ_sub_castSucc]

/-- Under periodic state-of-charge boundary conditions `u.soc (Fin.last T) = u.soc 0`, total
charging equals total discharging (`u.aggPc = u.aggSt`). -/
theorem IsTimeResolvedDispatch.aggPc_eq_aggSt_of_periodic {prof : HouseholdTimeProfile T}
    {dRts capBatt dur : ℝ} {u : HourlyDispatch T}
    (h : IsTimeResolvedDispatch prof dRts capBatt dur u)
    (hPer : u.soc (Fin.last T) = u.soc 0) :
    u.aggPc = u.aggSt := by
  linarith [h.soc_telescope, hPer]

/-- Unconditional annual solar generation balance before period-boundary elimination: total
self-consumption, grid injection, and battery charging equal `dRts * prof.annualZeta`. -/
theorem IsTimeResolvedDispatch.aggSc_add_aggSg_add_aggPc {prof : HouseholdTimeProfile T}
    {dRts capBatt dur : ℝ} {u : HourlyDispatch T}
    (h : IsTimeResolvedDispatch prof dRts capBatt dur u) :
    u.aggSc + u.aggSg + u.aggPc = dRts * prof.annualZeta := by
  simp only [HourlyDispatch.aggSc_apply, HourlyDispatch.aggSg_apply,
    HourlyDispatch.aggPc_apply, HouseholdTimeProfile.annualZeta_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ h.solar_balance t

/-- Periodic annual energy balance linking the time-resolved model to the annual rooftop solar
generation decomposition: when `u.soc (Fin.last T) = u.soc 0`,
`u.aggSc + u.aggSt + u.aggSg = dRts * prof.annualZeta`. -/
theorem IsTimeResolvedDispatch.annual_energy_balance {prof : HouseholdTimeProfile T}
    {dRts capBatt dur : ℝ} {u : HourlyDispatch T}
    (h : IsTimeResolvedDispatch prof dRts capBatt dur u)
    (hPer : u.soc (Fin.last T) = u.soc 0) :
    u.aggSc + u.aggSt + u.aggSg = dRts * prof.annualZeta := by
  linarith [h.aggSc_add_aggSg_add_aggPc, h.aggPc_eq_aggSt_of_periodic hPer]

/-- When final state of charge is at least initial state of charge, total battery discharge cannot
exceed total battery charge. -/
theorem IsTimeResolvedDispatch.aggSt_le_aggPc_of_soc_le {prof : HouseholdTimeProfile T}
    {dRts capBatt dur : ℝ} {u : HourlyDispatch T}
    (h : IsTimeResolvedDispatch prof dRts capBatt dur u)
    (hEnd : u.soc 0 ≤ u.soc (Fin.last T)) :
    u.aggSt ≤ u.aggPc := by
  linarith [h.soc_telescope, hEnd]

/-- Zero-battery collapse: when battery capacity is zero (`capBatt = 0`) and battery duration is
strictly positive (`0 < dur`), charging, discharging, state of charge, and aggregate stored energy
all vanish identically. -/
theorem IsTimeResolvedDispatch.eq_zero_of_cap_zero {prof : HouseholdTimeProfile T}
    {dRts capBatt dur : ℝ} {u : HourlyDispatch T}
    (h : IsTimeResolvedDispatch prof dRts capBatt dur u)
    (hCap : capBatt = 0) (hDur : 0 < dur) :
    (∀ t, u.pc t = 0) ∧ (∀ t, u.pd t = 0) ∧ (∀ t, u.soc t = 0) ∧ u.aggSt = 0 := by
  have hPc : ∀ t, u.pc t = 0 := fun t ↦ by
    have hNonneg := h.pc_nonneg t
    have hMul : u.pc t * dur ≤ 0 := by linarith [h.pc_mul_dur_le t, hCap]
    nlinarith
  have hPd : ∀ t, u.pd t = 0 := fun t ↦ by
    have hNonneg := h.pd_nonneg t
    have hMul : u.pd t * dur ≤ 0 := by linarith [h.pd_mul_dur_le t, hCap]
    nlinarith
  have hSoc : ∀ t, u.soc t = 0 := fun t ↦ by
    linarith [h.soc_nonneg t, h.soc_le_cap t, hCap]
  have hAgg : u.aggSt = 0 := by
    rw [HourlyDispatch.aggSt_apply]
    exact Finset.sum_eq_zero fun t _ ↦ hPd t
  exact ⟨hPc, hPd, hSoc, hAgg⟩

/-- Horizon throughput bound: for positive battery duration `0 < dur`, aggregate battery discharge
cannot exceed `(T : ℝ) * (capBatt / dur)`. -/
theorem IsTimeResolvedDispatch.aggSt_le_cap_div_dur {prof : HouseholdTimeProfile T}
    {dRts capBatt dur : ℝ} {u : HourlyDispatch T}
    (h : IsTimeResolvedDispatch prof dRts capBatt dur u) (hDur : 0 < dur) :
    u.aggSt ≤ (T : ℝ) * (capBatt / dur) := by
  rw [HourlyDispatch.aggSt_apply]
  have hSum : ∑ t : Fin T, u.pd t ≤ ∑ _ : Fin T, capBatt / dur :=
    Finset.sum_le_sum fun t _ ↦ (le_div_iff₀ hDur).mpr (h.pd_mul_dur_le t)
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hSum

/-- Intended-domain witness separating the repaired state-of-charge transition from the literal
printed equation: over `T = 2` hours with `zeta = ![1, 0]`, `eld = ![0, 1]`, `dRts = 1`,
`capBatt = 1`, and `dur = 1`, there exists a feasible periodic dispatch storing `1` unit of PV
surplus in hour `0` and discharging it to meet demand in hour `1`, which violates
`IsLiteralSocEq`. -/
theorem exists_repaired_not_literal_dispatch :
    ∃ (prof : HouseholdTimeProfile 2) (u : HourlyDispatch 2),
      (∀ t, 0 ≤ prof.zeta t) ∧
      (∀ t, 0 ≤ prof.eld t) ∧
      IsTimeResolvedDispatch prof 1 1 1 u ∧
      u.soc (Fin.last 2) = u.soc 0 ∧
      u.aggSt = 1 ∧
      ¬ IsLiteralSocEq u := by
  let prof : HouseholdTimeProfile 2 := { zeta := ![1, 0], eld := ![0, 1] }
  let u : HourlyDispatch 2 :=
    { sc := ![0, 0]
      sg := ![0, 0]
      pc := ![1, 0]
      pd := ![0, 1]
      soc := ![0, 1, 0] }
  refine ⟨prof, u, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro t
    fin_cases t <;> norm_num [prof]
  · intro t
    fin_cases t <;> norm_num [prof]
  · refine
      { solar_balance := fun t ↦ by fin_cases t <;> norm_num [prof, u]
        sc_nonneg := fun t ↦ by fin_cases t <;> norm_num [u]
        sg_nonneg := fun t ↦ by fin_cases t <;> norm_num [u]
        sc_le_eld := fun t ↦ by fin_cases t <;> norm_num [prof, u]
        soc_transition := fun t ↦ by fin_cases t <;> norm_num [u]
        soc_nonneg := fun t ↦ by fin_cases t <;> norm_num [u]
        soc_le_cap := fun t ↦ by fin_cases t <;> norm_num [u]
        pc_nonneg := fun t ↦ by fin_cases t <;> norm_num [u]
        pc_mul_dur_le := fun t ↦ by fin_cases t <;> norm_num [u]
        pd_nonneg := fun t ↦ by fin_cases t <;> norm_num [u]
        pd_mul_dur_le := fun t ↦ by fin_cases t <;> norm_num [u] }
  · simp [u, Fin.sum_univ_two]
  · intro hLit
    have h0 := hLit.pc_eq_pd 0
    norm_num [u] at h0

end ConservationAndBounds

/-! ### 4. Exact self-consumption curve and surplus threshold $Z_k^1$ -/

section ExactSelfConsumption

variable {T : ℕ}

/-- Exact hourly self-consumption curve $sc^{rts}_k(d^{rts}_k) = \sum_t \min(d^{rts}_k \zeta_t,
eld_t)$ as a function of installed rooftop PV capacity `dRts`. -/
noncomputable def exactSelfConsumption (prof : HouseholdTimeProfile T) (dRts : ℝ) : ℝ :=
  ∑ t : Fin T, min (dRts * prof.zeta t) (prof.eld t)

lemma exactSelfConsumption_def (prof : HouseholdTimeProfile T) (dRts : ℝ) :
    exactSelfConsumption prof dRts = ∑ t : Fin T, min (dRts * prof.zeta t) (prof.eld t) := rfl

@[simp, grind =]
lemma exactSelfConsumption_apply (prof : HouseholdTimeProfile T) (dRts : ℝ) :
    exactSelfConsumption prof dRts = ∑ t : Fin T, min (dRts * prof.zeta t) (prof.eld t) := rfl

/-- Exact hourly PV surplus curve $\sum_t \max(d^{rts}_k \zeta_t - eld_t, 0)$ as a function of
installed rooftop PV capacity `dRts`. -/
noncomputable def exactSurplus (prof : HouseholdTimeProfile T) (dRts : ℝ) : ℝ :=
  ∑ t : Fin T, max (dRts * prof.zeta t - prof.eld t) 0

lemma exactSurplus_def (prof : HouseholdTimeProfile T) (dRts : ℝ) :
    exactSurplus prof dRts = ∑ t : Fin T, max (dRts * prof.zeta t - prof.eld t) 0 := rfl

@[simp, grind =]
lemma exactSurplus_apply (prof : HouseholdTimeProfile T) (dRts : ℝ) :
    exactSurplus prof dRts = ∑ t : Fin T, max (dRts * prof.zeta t - prof.eld t) 0 := rfl

/-- Conservation of total rooftop solar generation between self-consumption and surplus:
`exactSelfConsumption prof dRts + exactSurplus prof dRts = dRts * prof.annualZeta`. -/
theorem exactSelfConsumption_add_exactSurplus (prof : HouseholdTimeProfile T) (dRts : ℝ) :
    exactSelfConsumption prof dRts + exactSurplus prof dRts = dRts * prof.annualZeta := by
  simp only [exactSelfConsumption_apply, exactSurplus_apply,
    HouseholdTimeProfile.annualZeta_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rcases le_total (dRts * prof.zeta t) (prof.eld t) with hLe | hGe
  · rw [min_eq_left hLe, max_eq_right (sub_nonpos.mpr hLe), add_zero]
  · rw [min_eq_right hGe, max_eq_left (sub_nonneg.mpr hGe)]
    ring

/-- Predicate characterizing the exact rooftop PV surplus threshold $Z_k^1$ (`eqn:rts_sc`): at
capacity `z1`, solar output never exceeds hourly demand, whereas every strictly larger capacity
`z1 < d` creates strictly positive surplus in at least one period. -/
def IsSurplusThreshold (prof : HouseholdTimeProfile T) (z1 : ℝ) : Prop :=
  (∀ t : Fin T, z1 * prof.zeta t ≤ prof.eld t) ∧
    (∀ d, z1 < d → ∃ t : Fin T, prof.eld t < d * prof.zeta t)

lemma isSurplusThreshold_def (prof : HouseholdTimeProfile T) (z1 : ℝ) :
    IsSurplusThreshold prof z1 ↔
      (∀ t : Fin T, z1 * prof.zeta t ≤ prof.eld t) ∧
        (∀ d, z1 < d → ∃ t : Fin T, prof.eld t < d * prof.zeta t) :=
  Iff.rfl

@[simp, grind =]
lemma isSurplusThreshold_iff (prof : HouseholdTimeProfile T) (z1 : ℝ) :
    IsSurplusThreshold prof z1 ↔
      (∀ t : Fin T, z1 * prof.zeta t ≤ prof.eld t) ∧
        (∀ d, z1 < d → ∃ t : Fin T, prof.eld t < d * prof.zeta t) :=
  Iff.rfl

/-- Linear regime below the surplus threshold (`eqn:rts_sc`): when `0 ≤ prof.zeta t` everywhere,
`z1 * prof.zeta t ≤ prof.eld t`, and `dRts ≤ z1`, all PV generation is self-consumed and surplus
vanishes. -/
theorem exactSelfConsumption_eq_linear_of_le_threshold
    {prof : HouseholdTimeProfile T} {z1 dRts : ℝ}
    (hZeta : ∀ t, 0 ≤ prof.zeta t) (hLe : ∀ t, z1 * prof.zeta t ≤ prof.eld t)
    (hD : dRts ≤ z1) :
    exactSelfConsumption prof dRts = dRts * prof.annualZeta ∧ exactSurplus prof dRts = 0 := by
  have hPoint : ∀ t : Fin T, dRts * prof.zeta t ≤ prof.eld t := fun t ↦
    (mul_le_mul_of_nonneg_right hD (hZeta t)).trans (hLe t)
  have hSc : exactSelfConsumption prof dRts = dRts * prof.annualZeta := by
    simp only [exactSelfConsumption_apply, HouseholdTimeProfile.annualZeta_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ min_eq_left (hPoint t)
  have hSg : exactSurplus prof dRts = 0 := by
    linarith [exactSelfConsumption_add_exactSurplus prof dRts, hSc]
  exact ⟨hSc, hSg⟩

/-- Strict surplus regime above the threshold `z1`: whenever `IsSurplusThreshold prof z1` and
`z1 < dRts`, exact self-consumption falls strictly below linear generation `dRts * prof.annualZeta`
and exact surplus is strictly positive. -/
theorem exactSelfConsumption_lt_linear_of_gt_threshold
    {prof : HouseholdTimeProfile T} {z1 dRts : ℝ}
    (hThr : IsSurplusThreshold prof z1) (hGt : z1 < dRts) :
    exactSelfConsumption prof dRts < dRts * prof.annualZeta ∧ 0 < exactSurplus prof dRts := by
  rcases (isSurplusThreshold_iff _ _).mp hThr |>.2 dRts hGt with ⟨t₀, ht₀⟩
  have hSc : exactSelfConsumption prof dRts < dRts * prof.annualZeta := by
    simp only [exactSelfConsumption_apply, HouseholdTimeProfile.annualZeta_apply, Finset.mul_sum]
    exact Finset.sum_lt_sum (fun t _ ↦ min_le_left _ _)
      ⟨t₀, Finset.mem_univ t₀, (min_le_right _ _).trans_lt ht₀⟩
  have hSg : 0 < exactSurplus prof dRts := by
    linarith [exactSelfConsumption_add_exactSurplus prof dRts, hSc]
  exact ⟨hSc, hSg⟩

/-- Global concavity of the exact self-consumption curve `dRts ↦ exactSelfConsumption prof dRts`
on `Set.univ`. -/
theorem exactSelfConsumption_concaveOn (prof : HouseholdTimeProfile T) :
    ConcaveOn ℝ Set.univ (exactSelfConsumption prof) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, exactSelfConsumption_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ le_min ?_ ?_
  · calc
      a * min (x * prof.zeta t) (prof.eld t) + b * min (y * prof.zeta t) (prof.eld t)
          ≤ a * (x * prof.zeta t) + b * (y * prof.zeta t) :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
              (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
      _ = (a * x + b * y) * prof.zeta t := by ring
  · calc
      a * min (x * prof.zeta t) (prof.eld t) + b * min (y * prof.zeta t) (prof.eld t)
          ≤ a * prof.eld t + b * prof.eld t :=
            add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
              (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
      _ = prof.eld t := by rw [← add_mul, hab, one_mul]

/-- Monotonicity of the exact self-consumption curve when hourly solar productivity factors are
nonnegative (`∀ t, 0 ≤ prof.zeta t`). -/
theorem exactSelfConsumption_monotone (prof : HouseholdTimeProfile T)
    (hZeta : ∀ t, 0 ≤ prof.zeta t) :
    Monotone (exactSelfConsumption prof) := by
  intro d₁ d₂ hLe
  simp only [exactSelfConsumption_apply]
  exact Finset.sum_le_sum fun t _ ↦ min_le_min (mul_le_mul_of_nonneg_right hLe (hZeta t)) le_rfl

/-- Exact self-consumption vanishes at zero PV capacity whenever hourly demand is nonnegative. -/
theorem exactSelfConsumption_zero (prof : HouseholdTimeProfile T)
    (hEld : ∀ t, 0 ≤ prof.eld t) :
    exactSelfConsumption prof 0 = 0 := by
  simp only [exactSelfConsumption_apply, zero_mul]
  exact Finset.sum_eq_zero fun t _ ↦ min_eq_left (hEld t)

/-- Existence of a nonnegative surplus threshold $Z_k^1 \ge 0$ whenever hourly demand is
nonnegative and solar productivity is strictly positive in at least one period. -/
theorem exists_isSurplusThreshold (prof : HouseholdTimeProfile T)
    (hEld : ∀ t, 0 ≤ prof.eld t) (hPos : ∃ t, 0 < prof.zeta t) :
    ∃ z1 ≥ 0, IsSurplusThreshold prof z1 := by
  classical
  let S : Finset (Fin T) := Finset.univ.filter fun t ↦ 0 < prof.zeta t
  have hSNe : S.Nonempty := by
    rcases hPos with ⟨t, ht⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  obtain ⟨t₀, ht₀Mem, ht₀Min⟩ := S.exists_min_image (fun t ↦ prof.eld t / prof.zeta t) hSNe
  have ht₀Pos : 0 < prof.zeta t₀ := (Finset.mem_filter.mp ht₀Mem).2
  let z1 : ℝ := prof.eld t₀ / prof.zeta t₀
  have hz1Nonneg : 0 ≤ z1 := div_nonneg (hEld t₀) ht₀Pos.le
  refine ⟨z1, hz1Nonneg, (isSurplusThreshold_iff _ _).mpr ⟨fun t ↦ ?_, fun d hd ↦ ?_⟩⟩
  · by_cases ht : 0 < prof.zeta t
    · have htMem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
      exact (le_div_iff₀ ht).mp (ht₀Min t htMem)
    · exact (mul_nonpos_of_nonneg_of_nonpos hz1Nonneg (not_lt.mp ht)).trans (hEld t)
  · exact ⟨t₀, (div_lt_iff₀ ht₀Pos).mp hd⟩

/-- Aggregate direct self-consumption of any feasible time-resolved dispatch cannot exceed the
exact self-consumption curve `exactSelfConsumption prof dRts`. -/
theorem IsTimeResolvedDispatch.aggSc_le_exactSelfConsumption
    {prof : HouseholdTimeProfile T} {dRts capBatt dur : ℝ} {u : HourlyDispatch T}
    (h : IsTimeResolvedDispatch prof dRts capBatt dur u) :
    u.aggSc ≤ exactSelfConsumption prof dRts := by
  simp only [HourlyDispatch.aggSc_apply, exactSelfConsumption_apply]
  refine Finset.sum_le_sum fun t _ ↦ le_min ?_ (h.sc_le_eld t)
  linarith [h.solar_balance t, h.sg_nonneg t, h.pc_nonneg t]

/-- Combined direct self-consumption and battery storage throughput cannot exceed total annual
solar generation `dRts * prof.annualZeta` when `u.soc 0 ≤ u.soc (Fin.last T)`. -/
theorem IsTimeResolvedDispatch.aggSc_add_aggSt_le_linear
    {prof : HouseholdTimeProfile T} {dRts capBatt dur : ℝ} {u : HourlyDispatch T}
    (h : IsTimeResolvedDispatch prof dRts capBatt dur u)
    (hEnd : u.soc 0 ≤ u.soc (Fin.last T)) :
    u.aggSc + u.aggSt ≤ dRts * prof.annualZeta := by
  have hSgNonneg : 0 ≤ u.aggSg := by
    rw [HourlyDispatch.aggSg_apply]
    exact Finset.sum_nonneg fun t _ ↦ h.sg_nonneg t
  linarith [h.aggSt_le_aggPc_of_soc_le hEnd, h.aggSc_add_aggSg_add_aggPc]

/-- Realizability of the exact self-consumption and surplus curves by a zero-storage dispatch:
for nonnegative `dRts`, `prof.zeta`, `prof.eld`, and `capBatt`, setting `sc` and `sg` to the
pointwise exact self-consumption and surplus with zero battery activity yields a feasible periodic
dispatch achieving `u.aggSc = exactSelfConsumption prof dRts`, `u.aggSt = 0`, and
`u.aggSg = exactSurplus prof dRts`. -/
theorem exists_noBattery_exactSelfConsumption_dispatch
    (prof : HouseholdTimeProfile T) (dRts capBatt dur : ℝ)
    (hD : 0 ≤ dRts) (hZeta : ∀ t, 0 ≤ prof.zeta t) (hEld : ∀ t, 0 ≤ prof.eld t)
    (hCap : 0 ≤ capBatt) :
    ∃ u : HourlyDispatch T,
      IsTimeResolvedDispatch prof dRts capBatt dur u ∧
      u.soc 0 = 0 ∧
      u.soc (Fin.last T) = 0 ∧
      u.aggSc = exactSelfConsumption prof dRts ∧
      u.aggSt = 0 ∧
      u.aggSg = exactSurplus prof dRts := by
  let u : HourlyDispatch T :=
    { sc := fun t ↦ min (dRts * prof.zeta t) (prof.eld t)
      sg := fun t ↦ max (dRts * prof.zeta t - prof.eld t) 0
      pc := fun _ ↦ 0
      pd := fun _ ↦ 0
      soc := fun _ ↦ 0 }
  refine ⟨u, ?_, rfl, rfl, rfl, ?_, rfl⟩
  · refine
      { solar_balance := fun t ↦ by
          dsimp [u]
          rcases le_total (dRts * prof.zeta t) (prof.eld t) with hLe | hGe
          · rw [min_eq_left hLe, max_eq_right (sub_nonpos.mpr hLe)]
            ring
          · rw [min_eq_right hGe, max_eq_left (sub_nonneg.mpr hGe)]
            ring
        sc_nonneg := fun t ↦ le_min (mul_nonneg hD (hZeta t)) (hEld t)
        sg_nonneg := fun _ ↦ le_max_right _ 0
        sc_le_eld := fun _ ↦ min_le_right _ _
        soc_transition := fun _ ↦ by simp [u]
        soc_nonneg := fun _ ↦ le_rfl
        soc_le_cap := fun _ ↦ hCap
        pc_nonneg := fun _ ↦ le_rfl
        pc_mul_dur_le := fun _ ↦ by simpa [u] using hCap
        pd_nonneg := fun _ ↦ le_rfl
        pd_mul_dur_le := fun _ ↦ by simpa [u] using hCap }
  · simp [u]

end ExactSelfConsumption

end Papers.arxiv_2408_07288
