module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miguel Heleno, Paul Lesur, Alexandre Moreira, "A Modeling Framework for Equitable Deployment
of Energy Storage in Disadvantaged Communities", arXiv:2408.07288v1,
https://arxiv.org/abs/2408.07288v1. Original paper copyright (c) 2024 Miguel Heleno, Paul Lesur,
Alexandre Moreira, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator

import Mathlib.Tactic.Linarith

/-!
# Piecewise Linear Approximation of Solar Self-Consumption and Energy Storage

Formalization of Sections 3.3.2 and 3.3.3 of Heleno, Lesur, and Moreira (`arXiv:2408.07288`),
modeling the annual decomposition of rooftop solar generation into self-consumption ($sc^{rts}_k$),
battery-stored solar ($st^{rts}_k$), and grid export ($sg^{rts}_k$) as piecewise-linear functions
of rooftop solar deployment $d^{rts}_k$ via disjunctive Big-$M$ MILP constraints.

## Main declarations

- **Parameters and piecewise regression functions**: `HouseholdApproxParams`,
  `pwlSelfConsumption`, `pwlSelfConsumption_def`, `pwlSelfConsumption_of_le`,
  `pwlSelfConsumption_of_gt`, `pwlStorageOpp`, `pwlStorageOpp_def`, `pwlStorageOpp_of_lt`,
  `pwlStorageOpp_of_ge`, `pwlStored`, `pwlStored_def`, `pwlStored_apply`, `pwlGridExport`,
  `pwlGridExport_def`, `pwlGridExport_apply`, `pwlComponents_sum_eq`.
- **Self-consumption Big-$M$ system**: `IsSelfConsumptionDisj`, `isSelfConsumptionDisj_def`,
  `isSelfConsumptionDisj_iff`, `IsSelfConsumptionDisj.of_z_zero`,
  `IsSelfConsumptionDisj.of_z_one`, `IsSelfConsumptionDisj.eq_pwlSelfConsumption_of_ne`,
  `IsSelfConsumptionDisj.z_eq_zero_of_lt`, `IsSelfConsumptionDisj.z_eq_one_of_gt`,
  `IsSelfConsumptionDisj.eq_pwlSelfConsumption_of_continuous`, `isSelfConsumptionDisj_zero`,
  `isSelfConsumptionDisj_one`, `exists_isSelfConsumptionDisj_iff`.
- **Energy storage Big-$M$ system (repaired and literal)**: `IsStorageDisjRepaired`,
  `isStorageDisjRepaired_def`, `isStorageDisjRepaired_iff`, `IsStorageDisjLiteral`,
  `isStorageDisjLiteral_def`, `isStorageDisjLiteral_iff`,
  `IsStorageDisjLiteral.stOpp_le_rtsMax_of_delta_one`, `exists_storageDisjLiteral_infeasible`,
  `IsStorageDisjRepaired.of_z_zero`, `IsStorageDisjRepaired.no_battery_below_threshold`,
  `IsStorageDisjRepaired.of_z_one`, `IsStorageDisjRepaired.st_eq_delta_mul_stOpp`,
  `IsStorageDisjRepaired.eq_pwlStored_of_continuous`, `isStorageDisjRepaired_zero`,
  `isStorageDisjRepaired_one`, `exists_disjunctive_iff_pwl`, `exists_pwl_disjunctive_witnesses`.

## Source correspondence

Corresponds to Sections 3.3.2–3.3.3 of `arXiv:2408.07288v1`:
- Component decomposition (`eqn:components`, `eqn:rts_sc`, `eqn:g_batt`):
  `HouseholdApproxParams`, `pwlSelfConsumption`, `pwlStorageOpp`, `pwlStored`, `pwlGridExport`,
  `pwlComponents_sum_eq`.
- Disjunctive self-consumption constraints (`zg`–`1l`): `IsSelfConsumptionDisj`, soundness lemmas
  `IsSelfConsumptionDisj.of_z_zero` through
  `IsSelfConsumptionDisj.eq_pwlSelfConsumption_of_continuous`, and completeness
  `exists_isSelfConsumptionDisj_iff`.
- Disjunctive storage constraints (`lim_delta`–`st_lim`): `IsStorageDisjRepaired`,
  `IsStorageDisjLiteral`, `IsStorageDisjLiteral.stOpp_le_rtsMax_of_delta_one`,
  `exists_storageDisjLiteral_infeasible`, soundness and completeness for `IsStorageDisjRepaired`,
  and the combined characterization `exists_disjunctive_iff_pwl`.

## Formalization notes

- Breakpoint continuity and zero-tolerance Big-$M$ ambiguity: Eqs. (`zg`)–(`zl`) enforce the
  threshold $d_k^{rts} \ge Z_k^1$ vs. $d_k^{rts} \le Z_k^1$ with zero separation tolerance, so
  both $z_k = 0$ and $z_k = 1$ are feasible at $d_k^{rts} = Z_k^1$; exactness across the
  breakpoint uses continuity of both regressions ($S^{sc}_k Z_k^1 + Y^{sc}_k = \zeta_\tau Z_k^1$
  and $S^{st}_k Z_k^1 + Y^{st}_k = 0$).
- Domain, horizon, and no-battery hypotheses: Soundness and completeness of the disjunctive
  systems state explicitly $0 \le Z_k^1 \le \overline{RTS_k}$,
  $0 \le d_k^{rts} \le \overline{RTS_k}$, $T \ge 1$, validity of the Big-$M$ constant
  $\zeta_\tau \overline{RTS_k} T$, nonnegativity and capacity bounds
  $0 \le S^{st}_k d_k^{rts} + Y^{st}_k \le \zeta_\tau \overline{RTS_k}$ for
  $d_k^{rts} \ge Z_k^1$, and $d_k^{rts} < Z_k^1 \to \delta_k^{batt} = 0$ for the converse of
  `exists_disjunctive_iff_pwl`.
- Notation notes: Section 3.3.2 prose contains a stray equation reference inside
  $d_k^{rts} \ge Z_k^1$, Section 3.3.3 alternates $d_{rts}^k$ with $d_k^{rts}$, and
  Eq. (`eqn:components`) suppresses the dependence of $st^{rts}_k$ on $\delta_k^{batt}$ made
  explicit in Section 3.3.3.
- Dimensional discrepancy in storage capacity cap (`1_st_l`): Section 3.3.3 Eq. (`1_st_l`) writes
  $st^{rts}_k \le \overline{RTS_k} \cdot \delta_k^{batt}$, omitting the annual solar productivity
  factor $\zeta_\tau$ that appears in Eq. (`1_st_g`)
  ($st^{rts}_k \ge \overline{st^{rts}_k} - \zeta_\tau \cdot \overline{RTS_k} \cdot
  (1 - \delta_k^{batt})$) and in the units of annual solar generation
  ($d^{rts}_k \cdot \zeta_\tau$). Whenever $\delta_k^{batt} = 1$, Eqs. (`1_st_g`), (`1_st_l`),
  and (`st_opp`) jointly force $\overline{st^{rts}_k} \le \overline{RTS_k}$, rendering the literal
  system `IsStorageDisjLiteral` infeasible on realistic annual parameters where $\zeta_\tau > 1$
  and stored solar exceeds $\overline{RTS_k}$
  (`IsStorageDisjLiteral.stOpp_le_rtsMax_of_delta_one`, `exists_storageDisjLiteral_infeasible`).
  Replacing the upper bound with $\zeta_\tau \cdot \overline{RTS_k} \cdot \delta_k^{batt}$ in
  `IsStorageDisjRepaired` restores dimensional consistency and exact equivalence with `pwlStored`.
-/

@[expose] public section

namespace Papers.arxiv_2408_07288

/-! ### 1. Parameters and piecewise regression functions -/

section PiecewiseFunctions

/-- Household-level parameters for the Section 3.3 piecewise-linear approximation of annual
rooftop solar self-consumption and behind-the-meter battery storage. -/
@[ext]
structure HouseholdApproxParams where
  /-- Tract solar productivity factor $\zeta_\tau$ (annual generation per unit PV capacity). -/
  zeta : ℝ
  /-- Maximum rooftop solar deployment capacity $\overline{RTS_k}$ allowed for household $k$. -/
  rtsMax : ℝ
  /-- Breakpoint solar capacity $Z_k^1$ below which all PV generation is self-consumed. -/
  z1 : ℝ
  /-- Big-$M$ horizon multiplier $T$ (e.g., $8760$ hours/year) scaling the disjunctive bounds. -/
  horizon : ℝ
  /-- Linear regression slope $S_k^{sc}$ for self-consumption above $Z_k^1$. -/
  sSc : ℝ
  /-- Linear regression intercept $Y_k^{sc}$ for self-consumption above $Z_k^1$. -/
  ySc : ℝ
  /-- Linear regression slope $S_k^{st}$ for battery storage opportunity above $Z_k^1$. -/
  sSt : ℝ
  /-- Linear regression intercept $Y_k^{st}$ for battery storage opportunity above $Z_k^1$. -/
  ySt : ℝ

/-- Linearized piecewise self-consumption function $sc^{rts}_k(d^{rts}_k)$ from Eq.
(`eqn:rts_sc`): equals $\zeta_\tau d^{rts}_k$ for $d^{rts}_k \le Z_k^1$ and
$S^{sc}_k d^{rts}_k + Y^{sc}_k$ for $d^{rts}_k > Z_k^1$. -/
noncomputable def pwlSelfConsumption (p : HouseholdApproxParams) (dRts : ℝ) : ℝ := by
  classical exact if dRts ≤ p.z1 then p.zeta * dRts else p.sSc * dRts + p.ySc

/-- Definitional unfolding lemma for `pwlSelfConsumption`. -/
lemma pwlSelfConsumption_def (p : HouseholdApproxParams) (dRts : ℝ) :
    pwlSelfConsumption p dRts =
      if dRts ≤ p.z1 then p.zeta * dRts else p.sSc * dRts + p.ySc := rfl

@[simp]
lemma pwlSelfConsumption_of_le {p : HouseholdApproxParams} {dRts : ℝ} (h : dRts ≤ p.z1) :
    pwlSelfConsumption p dRts = p.zeta * dRts := by
  rw [pwlSelfConsumption_def, ite_eq_left]
  exact h

@[simp]
lemma pwlSelfConsumption_of_gt {p : HouseholdApproxParams} {dRts : ℝ} (h : p.z1 < dRts) :
    pwlSelfConsumption p dRts = p.sSc * dRts + p.ySc := by
  rw [pwlSelfConsumption_def, ite_eq_right]
  intro hn
  exact absurd hn (not_le_of_gt h)

/-- Linearized piecewise battery storage opportunity $\overline{st^{rts}_k}(d^{rts}_k)$ from
Eq. (`eqn:g_batt`): vanishes for $d^{rts}_k < Z_k^1$ and equals
$S^{st}_k d^{rts}_k + Y^{st}_k$ for $d^{rts}_k \ge Z_k^1$. -/
noncomputable def pwlStorageOpp (p : HouseholdApproxParams) (dRts : ℝ) : ℝ := by
  classical exact if dRts < p.z1 then 0 else p.sSt * dRts + p.ySt

/-- Definitional unfolding lemma for `pwlStorageOpp`. -/
lemma pwlStorageOpp_def (p : HouseholdApproxParams) (dRts : ℝ) :
    pwlStorageOpp p dRts =
      if dRts < p.z1 then 0 else p.sSt * dRts + p.ySt := rfl

@[simp]
lemma pwlStorageOpp_of_lt {p : HouseholdApproxParams} {dRts : ℝ} (h : dRts < p.z1) :
    pwlStorageOpp p dRts = 0 := by
  rw [pwlStorageOpp_def, ite_eq_left]
  exact h

@[simp]
lemma pwlStorageOpp_of_ge {p : HouseholdApproxParams} {dRts : ℝ} (h : p.z1 ≤ dRts) :
    pwlStorageOpp p dRts = p.sSt * dRts + p.ySt := by
  rw [pwlStorageOpp_def, ite_eq_right]
  intro hn
  exact absurd hn (not_lt_of_ge h)

/-- Realized annual stored solar generation $st^{rts}_k$ under binary battery investment
decision `deltaBatt`, equal to `deltaBatt * pwlStorageOpp p dRts`. -/
noncomputable def pwlStored (p : HouseholdApproxParams) (dRts deltaBatt : ℝ) : ℝ :=
  deltaBatt * pwlStorageOpp p dRts

/-- Definitional unfolding lemma for `pwlStored`. -/
lemma pwlStored_def (p : HouseholdApproxParams) (dRts deltaBatt : ℝ) :
    pwlStored p dRts deltaBatt = deltaBatt * pwlStorageOpp p dRts := rfl

@[simp, grind =]
lemma pwlStored_apply (p : HouseholdApproxParams) (dRts deltaBatt : ℝ) :
    pwlStored p dRts deltaBatt = deltaBatt * pwlStorageOpp p dRts := rfl

/-- Residual annual grid-injected solar generation $sg^{rts}_k$ from Eq. (`eqn:components`),
defined as total PV output minus self-consumption and stored solar energy. -/
noncomputable def pwlGridExport (p : HouseholdApproxParams) (dRts deltaBatt : ℝ) : ℝ :=
  p.zeta * dRts - pwlSelfConsumption p dRts - pwlStored p dRts deltaBatt

/-- Definitional unfolding lemma for `pwlGridExport`. -/
lemma pwlGridExport_def (p : HouseholdApproxParams) (dRts deltaBatt : ℝ) :
    pwlGridExport p dRts deltaBatt =
      p.zeta * dRts - pwlSelfConsumption p dRts - pwlStored p dRts deltaBatt := rfl

@[simp, grind =]
lemma pwlGridExport_apply (p : HouseholdApproxParams) (dRts deltaBatt : ℝ) :
    pwlGridExport p dRts deltaBatt =
      p.zeta * dRts - pwlSelfConsumption p dRts - pwlStored p dRts deltaBatt := rfl

/-- Conservation of total annual rooftop solar generation across the three piecewise-linear
components (`eqn:components`): self-consumption plus storage plus grid export equals
`p.zeta * dRts`. -/
theorem pwlComponents_sum_eq (p : HouseholdApproxParams) (dRts deltaBatt : ℝ) :
    pwlSelfConsumption p dRts + pwlStored p dRts deltaBatt +
      pwlGridExport p dRts deltaBatt = p.zeta * dRts := by
  rw [pwlGridExport_apply]
  linarith

end PiecewiseFunctions

/-! ### 2. Disjunctive self-consumption constraints (`zg`–`1l`) -/

section SelfConsumptionDisj

/-- Disjunctive Big-$M$ MILP constraints (`zg`)–(`1l`) from Section 3.3.2 linearizing
`sc = pwlSelfConsumption p dRts` via binary surplus indicator `z`. -/
structure IsSelfConsumptionDisj (p : HouseholdApproxParams) (dRts z sc : ℝ) : Prop where
  /-- Lower deployment disjunction (`zg`): forces `p.z1 ≤ dRts` when `z = 1`. -/
  d_ge : p.z1 - p.rtsMax * (1 - z) ≤ dRts
  /-- Upper deployment disjunction (`zl`): forces `dRts ≤ p.z1` when `z = 0`. -/
  d_le : dRts ≤ p.z1 + p.rtsMax * z
  /-- Nonnegativity of rooftop solar deployment (`d_bound`). -/
  d_nonneg : 0 ≤ dRts
  /-- Above-threshold self-consumption lower Big-$M$ bound (`2g`). -/
  sc_ge_upper : p.sSc * dRts + p.ySc - p.zeta * p.rtsMax * p.horizon * (1 - z) ≤ sc
  /-- Above-threshold self-consumption upper Big-$M$ bound (`2l`). -/
  sc_le_upper : sc ≤ p.sSc * dRts + p.ySc + p.zeta * p.rtsMax * p.horizon * (1 - z)
  /-- Below-threshold self-consumption lower Big-$M$ bound (`1g`). -/
  sc_ge_lower : p.zeta * dRts - p.zeta * p.rtsMax * p.horizon * z ≤ sc
  /-- Below-threshold self-consumption upper Big-$M$ bound (`1l`). -/
  sc_le_lower : sc ≤ p.zeta * dRts + p.zeta * p.rtsMax * p.horizon * z

/-- Definitional unfolding lemma for `IsSelfConsumptionDisj`. -/
lemma isSelfConsumptionDisj_def (p : HouseholdApproxParams) (dRts z sc : ℝ) :
    IsSelfConsumptionDisj p dRts z sc ↔
      p.z1 - p.rtsMax * (1 - z) ≤ dRts ∧
      dRts ≤ p.z1 + p.rtsMax * z ∧
      0 ≤ dRts ∧
      p.sSc * dRts + p.ySc - p.zeta * p.rtsMax * p.horizon * (1 - z) ≤ sc ∧
      sc ≤ p.sSc * dRts + p.ySc + p.zeta * p.rtsMax * p.horizon * (1 - z) ∧
      p.zeta * dRts - p.zeta * p.rtsMax * p.horizon * z ≤ sc ∧
      sc ≤ p.zeta * dRts + p.zeta * p.rtsMax * p.horizon * z :=
  ⟨fun h ↦ ⟨h.d_ge, h.d_le, h.d_nonneg, h.sc_ge_upper, h.sc_le_upper, h.sc_ge_lower,
    h.sc_le_lower⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

@[simp, grind =]
lemma isSelfConsumptionDisj_iff (p : HouseholdApproxParams) (dRts z sc : ℝ) :
    IsSelfConsumptionDisj p dRts z sc ↔
      p.z1 - p.rtsMax * (1 - z) ≤ dRts ∧
      dRts ≤ p.z1 + p.rtsMax * z ∧
      0 ≤ dRts ∧
      p.sSc * dRts + p.ySc - p.zeta * p.rtsMax * p.horizon * (1 - z) ≤ sc ∧
      sc ≤ p.sSc * dRts + p.ySc + p.zeta * p.rtsMax * p.horizon * (1 - z) ∧
      p.zeta * dRts - p.zeta * p.rtsMax * p.horizon * z ≤ sc ∧
      sc ≤ p.zeta * dRts + p.zeta * p.rtsMax * p.horizon * z :=
  isSelfConsumptionDisj_def p dRts z sc

/-- When `z = 0`, the self-consumption disjunctive system forces `dRts ≤ p.z1` and
`sc = p.zeta * dRts`. -/
theorem IsSelfConsumptionDisj.of_z_zero {p : HouseholdApproxParams} {dRts z sc : ℝ}
    (h : IsSelfConsumptionDisj p dRts z sc) (hz : z = 0) :
    dRts ≤ p.z1 ∧ sc = p.zeta * dRts := by
  have hd : dRts ≤ p.z1 := by simpa [hz] using h.d_le
  have hge : p.zeta * dRts ≤ sc := by simpa [hz] using h.sc_ge_lower
  have hle : sc ≤ p.zeta * dRts := by simpa [hz] using h.sc_le_lower
  exact ⟨hd, by linarith⟩

/-- When `z = 1`, the self-consumption disjunctive system forces `p.z1 ≤ dRts` and
`sc = p.sSc * dRts + p.ySc`. -/
theorem IsSelfConsumptionDisj.of_z_one {p : HouseholdApproxParams} {dRts z sc : ℝ}
    (h : IsSelfConsumptionDisj p dRts z sc) (hz : z = 1) :
    p.z1 ≤ dRts ∧ sc = p.sSc * dRts + p.ySc := by
  have hd : p.z1 ≤ dRts := by simpa [hz] using h.d_ge
  have hge : p.sSc * dRts + p.ySc ≤ sc := by simpa [hz] using h.sc_ge_upper
  have hle : sc ≤ p.sSc * dRts + p.ySc := by simpa [hz] using h.sc_le_upper
  exact ⟨hd, by linarith⟩

/-- Soundness away from the breakpoint: for binary `z` and `dRts ≠ p.z1`, any feasible `sc` equals
`pwlSelfConsumption p dRts`. -/
theorem IsSelfConsumptionDisj.eq_pwlSelfConsumption_of_ne
    {p : HouseholdApproxParams} {dRts z sc : ℝ}
    (h : IsSelfConsumptionDisj p dRts z sc) (hzBin : Optimization.IsBinary z)
    (hne : dRts ≠ p.z1) :
    sc = pwlSelfConsumption p dRts := by
  rcases hzBin with rfl | rfl
  · obtain ⟨hd, hsc⟩ := h.of_z_zero rfl
    rw [pwlSelfConsumption_of_le hd, hsc]
  · obtain ⟨hd, hsc⟩ := h.of_z_one rfl
    rw [pwlSelfConsumption_of_gt (lt_of_le_of_ne hd hne.symm), hsc]

/-- Below the threshold (`dRts < p.z1`), binary feasibility forces `z = 0`. -/
theorem IsSelfConsumptionDisj.z_eq_zero_of_lt {p : HouseholdApproxParams} {dRts z sc : ℝ}
    (h : IsSelfConsumptionDisj p dRts z sc) (hzBin : Optimization.IsBinary z)
    (hlt : dRts < p.z1) :
    z = 0 := by
  rcases hzBin with rfl | rfl
  · rfl
  · exact absurd (h.of_z_one rfl).1 (not_le_of_gt hlt)

/-- Strictly above the threshold (`p.z1 < dRts`), binary feasibility forces `z = 1`. -/
theorem IsSelfConsumptionDisj.z_eq_one_of_gt {p : HouseholdApproxParams} {dRts z sc : ℝ}
    (h : IsSelfConsumptionDisj p dRts z sc) (hzBin : Optimization.IsBinary z)
    (hgt : p.z1 < dRts) :
    z = 1 := by
  rcases hzBin with rfl | rfl
  · exact absurd (h.of_z_zero rfl).1 (not_le_of_gt hgt)
  · rfl

/-- Global soundness under breakpoint continuity: when `z` is binary and the two regression
pieces agree at `p.z1`, every feasible `sc` equals `pwlSelfConsumption p dRts`. -/
theorem IsSelfConsumptionDisj.eq_pwlSelfConsumption_of_continuous
    {p : HouseholdApproxParams} {dRts z sc : ℝ}
    (h : IsSelfConsumptionDisj p dRts z sc) (hzBin : Optimization.IsBinary z)
    (hCont : p.sSc * p.z1 + p.ySc = p.zeta * p.z1) :
    sc = pwlSelfConsumption p dRts := by
  by_cases hne : dRts = p.z1
  · subst hne
    rw [pwlSelfConsumption_of_le le_rfl]
    rcases hzBin with rfl | rfl
    · exact (h.of_z_zero rfl).2
    · rw [(h.of_z_one rfl).2, hCont]
  · exact h.eq_pwlSelfConsumption_of_ne hzBin hne

/-- Completeness for the below-threshold branch (`z = 0`): when `0 ≤ dRts ≤ p.z1 ≤ p.rtsMax` and
the Big-$M$ bound dominates the piece difference, `(0, p.zeta * dRts)` satisfies
`IsSelfConsumptionDisj`. -/
theorem isSelfConsumptionDisj_zero {p : HouseholdApproxParams} {dRts : ℝ}
    (hd0 : 0 ≤ dRts) (hdz1 : dRts ≤ p.z1) (hz1Max : p.z1 ≤ p.rtsMax)
    (hBigM : |p.zeta * dRts - (p.sSc * dRts + p.ySc)| ≤ p.zeta * p.rtsMax * p.horizon) :
    IsSelfConsumptionDisj p dRts 0 (p.zeta * dRts) := by
  obtain ⟨hLower, hUpper⟩ := abs_le.mp hBigM
  refine
    { d_ge := by linarith
      d_le := by linarith
      d_nonneg := hd0
      sc_ge_upper := by linarith
      sc_le_upper := by linarith
      sc_ge_lower := by linarith
      sc_le_lower := by linarith }

/-- Completeness for the above-threshold branch (`z = 1`): when `0 ≤ p.z1 ≤ dRts ≤ p.rtsMax` and
the Big-$M$ bound dominates the piece difference, `(1, p.sSc * dRts + p.ySc)` satisfies
`IsSelfConsumptionDisj`. -/
theorem isSelfConsumptionDisj_one {p : HouseholdApproxParams} {dRts : ℝ}
    (hz10 : 0 ≤ p.z1) (hz1d : p.z1 ≤ dRts) (hdMax : dRts ≤ p.rtsMax)
    (hBigM : |p.zeta * dRts - (p.sSc * dRts + p.ySc)| ≤ p.zeta * p.rtsMax * p.horizon) :
    IsSelfConsumptionDisj p dRts 1 (p.sSc * dRts + p.ySc) := by
  obtain ⟨hLower, hUpper⟩ := abs_le.mp hBigM
  refine
    { d_ge := by linarith
      d_le := by linarith
      d_nonneg := le_trans hz10 hz1d
      sc_ge_upper := by linarith
      sc_le_upper := by linarith
      sc_ge_lower := by linarith
      sc_le_lower := by linarith }

/-- Exact equivalence between the disjunctive self-consumption MILP constraints and
`pwlSelfConsumption` under breakpoint continuity, domain bounds, and Big-$M$ validity. -/
theorem exists_isSelfConsumptionDisj_iff {p : HouseholdApproxParams} {dRts sc : ℝ}
    (hz10 : 0 ≤ p.z1) (hz1Max : p.z1 ≤ p.rtsMax)
    (hd0 : 0 ≤ dRts) (hdMax : dRts ≤ p.rtsMax)
    (hCont : p.sSc * p.z1 + p.ySc = p.zeta * p.z1)
    (hBigM : |p.zeta * dRts - (p.sSc * dRts + p.ySc)| ≤ p.zeta * p.rtsMax * p.horizon) :
    (∃ z, Optimization.IsBinary z ∧ IsSelfConsumptionDisj p dRts z sc) ↔
      sc = pwlSelfConsumption p dRts := by
  refine ⟨fun ⟨_, hzBin, hDisj⟩ ↦ hDisj.eq_pwlSelfConsumption_of_continuous hzBin hCont, ?_⟩
  intro hsc
  subst hsc
  rcases le_or_gt dRts p.z1 with hle | hgt
  · rw [pwlSelfConsumption_of_le hle]
    exact ⟨0, Optimization.isBinary_zero, isSelfConsumptionDisj_zero hd0 hle hz1Max hBigM⟩
  · rw [pwlSelfConsumption_of_gt hgt]
    exact ⟨1, Optimization.isBinary_one, isSelfConsumptionDisj_one hz10 hgt.le hdMax hBigM⟩

end SelfConsumptionDisj

/-! ### 3. Disjunctive storage constraints (`lim_delta`–`st_lim`, repaired and literal) -/

section StorageDisj

/-- Dimensionally consistent disjunctive Big-$M$ MILP constraints (`lim_delta`)–(`st_lim`) from
Section 3.3.3 for storage opportunity `stOpp` and realized stored energy `st`, repairing
Eq. (`1_st_l`) to `st ≤ p.zeta * p.rtsMax * deltaBatt`. -/
structure IsStorageDisjRepaired (p : HouseholdApproxParams)
    (dRts z deltaBatt stOpp st : ℝ) : Prop where
  /-- Battery deployment indicator cannot exceed solar surplus indicator (`lim_delta`). -/
  delta_le_z : deltaBatt ≤ z
  /-- Above-threshold storage opportunity lower Big-$M$ bound (`2_bat_g`). -/
  stOpp_ge_upper : p.sSt * dRts + p.ySt - p.zeta * p.rtsMax * p.horizon * (1 - z) ≤ stOpp
  /-- Above-threshold storage opportunity upper Big-$M$ bound (`2_bat_l`). -/
  stOpp_le_upper : stOpp ≤ p.sSt * dRts + p.ySt + p.zeta * p.rtsMax * p.horizon * (1 - z)
  /-- Below-threshold storage opportunity lower Big-$M$ bound (`1_bat_g`). -/
  stOpp_ge_lower : -(p.zeta * p.rtsMax * p.horizon * z) ≤ stOpp
  /-- Below-threshold storage opportunity upper Big-$M$ bound (`1_bat_l`). -/
  stOpp_le_lower : stOpp ≤ p.zeta * p.rtsMax * p.horizon * z
  /-- Realized storage lower Big-$M$ bound when battery is deployed (`1_st_g`). -/
  st_ge_opp : stOpp - p.zeta * p.rtsMax * (1 - deltaBatt) ≤ st
  /-- Repaired capacity cap on realized storage (`1_st_l`, including factor `p.zeta`). -/
  st_le_cap : st ≤ p.zeta * p.rtsMax * deltaBatt
  /-- Realized storage cannot exceed storage opportunity (`st_opp`). -/
  st_le_opp : st ≤ stOpp
  /-- Nonnegativity of storage opportunity (`st_lim`). -/
  stOpp_nonneg : 0 ≤ stOpp
  /-- Nonnegativity of realized stored energy (`st_lim`). -/
  st_nonneg : 0 ≤ st

/-- Definitional unfolding lemma for `IsStorageDisjRepaired`. -/
lemma isStorageDisjRepaired_def (p : HouseholdApproxParams)
    (dRts z deltaBatt stOpp st : ℝ) :
    IsStorageDisjRepaired p dRts z deltaBatt stOpp st ↔
      deltaBatt ≤ z ∧
      p.sSt * dRts + p.ySt - p.zeta * p.rtsMax * p.horizon * (1 - z) ≤ stOpp ∧
      stOpp ≤ p.sSt * dRts + p.ySt + p.zeta * p.rtsMax * p.horizon * (1 - z) ∧
      -(p.zeta * p.rtsMax * p.horizon * z) ≤ stOpp ∧
      stOpp ≤ p.zeta * p.rtsMax * p.horizon * z ∧
      stOpp - p.zeta * p.rtsMax * (1 - deltaBatt) ≤ st ∧
      st ≤ p.zeta * p.rtsMax * deltaBatt ∧
      st ≤ stOpp ∧
      0 ≤ stOpp ∧
      0 ≤ st :=
  ⟨fun h ↦ ⟨h.delta_le_z, h.stOpp_ge_upper, h.stOpp_le_upper, h.stOpp_ge_lower,
    h.stOpp_le_lower, h.st_ge_opp, h.st_le_cap, h.st_le_opp, h.stOpp_nonneg, h.st_nonneg⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

@[simp, grind =]
lemma isStorageDisjRepaired_iff (p : HouseholdApproxParams)
    (dRts z deltaBatt stOpp st : ℝ) :
    IsStorageDisjRepaired p dRts z deltaBatt stOpp st ↔
      deltaBatt ≤ z ∧
      p.sSt * dRts + p.ySt - p.zeta * p.rtsMax * p.horizon * (1 - z) ≤ stOpp ∧
      stOpp ≤ p.sSt * dRts + p.ySt + p.zeta * p.rtsMax * p.horizon * (1 - z) ∧
      -(p.zeta * p.rtsMax * p.horizon * z) ≤ stOpp ∧
      stOpp ≤ p.zeta * p.rtsMax * p.horizon * z ∧
      stOpp - p.zeta * p.rtsMax * (1 - deltaBatt) ≤ st ∧
      st ≤ p.zeta * p.rtsMax * deltaBatt ∧
      st ≤ stOpp ∧
      0 ≤ stOpp ∧
      0 ≤ st :=
  isStorageDisjRepaired_def p dRts z deltaBatt stOpp st

/-- Literal verbatim encoding of Eqs. (`lim_delta`)–(`st_lim`) from Section 3.3.3, retaining
`st ≤ p.rtsMax * deltaBatt` from Eq. (`1_st_l`) without the solar factor `p.zeta`. -/
structure IsStorageDisjLiteral (p : HouseholdApproxParams)
    (dRts z deltaBatt stOpp st : ℝ) : Prop where
  /-- Battery deployment indicator cannot exceed solar surplus indicator (`lim_delta`). -/
  delta_le_z : deltaBatt ≤ z
  /-- Above-threshold storage opportunity lower Big-$M$ bound (`2_bat_g`). -/
  stOpp_ge_upper : p.sSt * dRts + p.ySt - p.zeta * p.rtsMax * p.horizon * (1 - z) ≤ stOpp
  /-- Above-threshold storage opportunity upper Big-$M$ bound (`2_bat_l`). -/
  stOpp_le_upper : stOpp ≤ p.sSt * dRts + p.ySt + p.zeta * p.rtsMax * p.horizon * (1 - z)
  /-- Below-threshold storage opportunity lower Big-$M$ bound (`1_bat_g`). -/
  stOpp_ge_lower : -(p.zeta * p.rtsMax * p.horizon * z) ≤ stOpp
  /-- Below-threshold storage opportunity upper Big-$M$ bound (`1_bat_l`). -/
  stOpp_le_lower : stOpp ≤ p.zeta * p.rtsMax * p.horizon * z
  /-- Realized storage lower Big-$M$ bound when battery is deployed (`1_st_g`). -/
  st_ge_opp : stOpp - p.zeta * p.rtsMax * (1 - deltaBatt) ≤ st
  /-- Literal Eq. (`1_st_l`) capacity cap omitting `p.zeta`: `st ≤ p.rtsMax * deltaBatt`. -/
  st_le_cap : st ≤ p.rtsMax * deltaBatt
  /-- Realized storage cannot exceed storage opportunity (`st_opp`). -/
  st_le_opp : st ≤ stOpp
  /-- Nonnegativity of storage opportunity (`st_lim`). -/
  stOpp_nonneg : 0 ≤ stOpp
  /-- Nonnegativity of realized stored energy (`st_lim`). -/
  st_nonneg : 0 ≤ st

/-- Definitional unfolding lemma for `IsStorageDisjLiteral`. -/
lemma isStorageDisjLiteral_def (p : HouseholdApproxParams)
    (dRts z deltaBatt stOpp st : ℝ) :
    IsStorageDisjLiteral p dRts z deltaBatt stOpp st ↔
      deltaBatt ≤ z ∧
      p.sSt * dRts + p.ySt - p.zeta * p.rtsMax * p.horizon * (1 - z) ≤ stOpp ∧
      stOpp ≤ p.sSt * dRts + p.ySt + p.zeta * p.rtsMax * p.horizon * (1 - z) ∧
      -(p.zeta * p.rtsMax * p.horizon * z) ≤ stOpp ∧
      stOpp ≤ p.zeta * p.rtsMax * p.horizon * z ∧
      stOpp - p.zeta * p.rtsMax * (1 - deltaBatt) ≤ st ∧
      st ≤ p.rtsMax * deltaBatt ∧
      st ≤ stOpp ∧
      0 ≤ stOpp ∧
      0 ≤ st :=
  ⟨fun h ↦ ⟨h.delta_le_z, h.stOpp_ge_upper, h.stOpp_le_upper, h.stOpp_ge_lower,
    h.stOpp_le_lower, h.st_ge_opp, h.st_le_cap, h.st_le_opp, h.stOpp_nonneg, h.st_nonneg⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

@[simp, grind =]
lemma isStorageDisjLiteral_iff (p : HouseholdApproxParams)
    (dRts z deltaBatt stOpp st : ℝ) :
    IsStorageDisjLiteral p dRts z deltaBatt stOpp st ↔
      deltaBatt ≤ z ∧
      p.sSt * dRts + p.ySt - p.zeta * p.rtsMax * p.horizon * (1 - z) ≤ stOpp ∧
      stOpp ≤ p.sSt * dRts + p.ySt + p.zeta * p.rtsMax * p.horizon * (1 - z) ∧
      -(p.zeta * p.rtsMax * p.horizon * z) ≤ stOpp ∧
      stOpp ≤ p.zeta * p.rtsMax * p.horizon * z ∧
      stOpp - p.zeta * p.rtsMax * (1 - deltaBatt) ≤ st ∧
      st ≤ p.rtsMax * deltaBatt ∧
      st ≤ stOpp ∧
      0 ≤ stOpp ∧
      0 ≤ st :=
  isStorageDisjLiteral_def p dRts z deltaBatt stOpp st

/-- When a battery is deployed (`deltaBatt = 1`), the literal constraint system
`IsStorageDisjLiteral` forces `st = stOpp` and clamps annual storage opportunity below the
unscaled PV capacity bound `p.rtsMax`. -/
theorem IsStorageDisjLiteral.stOpp_le_rtsMax_of_delta_one {p : HouseholdApproxParams}
    {dRts z stOpp st : ℝ} (h : IsStorageDisjLiteral p dRts z 1 stOpp st) :
    st = stOpp ∧ stOpp ≤ p.rtsMax := by
  have hge : stOpp ≤ st := by simpa using h.st_ge_opp
  have hle : st ≤ stOpp := h.st_le_opp
  have hcap : st ≤ p.rtsMax := by simpa using h.st_le_cap
  have heq : st = stOpp := by linarith
  exact ⟨heq, by linarith⟩

/-- Infeasibility witness for `IsStorageDisjLiteral`: on realistic annual rooftop solar
parameters (`zeta = 1200`, `rtsMax = 5`, `z1 = 1`, `horizon = 8760`, `dRts = 4`,
`stOpp = 1200`), `IsSelfConsumptionDisj` and `IsStorageDisjRepaired` are feasible while
`IsStorageDisjLiteral` admits no feasible `(stOpp', st')` when `deltaBatt = 1`. -/
theorem exists_storageDisjLiteral_infeasible :
    ∃ p : HouseholdApproxParams,
      0 < p.zeta ∧ 0 < p.rtsMax ∧ 0 < p.z1 ∧ p.z1 < p.rtsMax ∧ 1 ≤ p.horizon ∧
      p.sSc * p.z1 + p.ySc = p.zeta * p.z1 ∧
      p.sSt * p.z1 + p.ySt = 0 ∧
      0 < (4 : ℝ) ∧ (4 : ℝ) ≤ p.rtsMax ∧
      (0 : ℝ) ≤ 2100 ∧ (0 : ℝ) ≤ 1200 ∧
      (2100 : ℝ) + 1200 ≤ p.zeta * 4 ∧ (1200 : ℝ) ≤ p.zeta * p.rtsMax ∧
      IsSelfConsumptionDisj p 4 1 2100 ∧
      IsStorageDisjRepaired p 4 1 1 1200 1200 ∧
      ∀ stOpp' st', ¬ IsStorageDisjLiteral p 4 1 1 stOpp' st' := by
  let p : HouseholdApproxParams :=
    { zeta := 1200
      rtsMax := 5
      z1 := 1
      horizon := 8760
      sSc := 300
      ySc := 900
      sSt := 400
      ySt := -400 }
  refine ⟨p, by norm_num [p], by norm_num [p], by norm_num [p], by norm_num [p],
    by norm_num [p], by norm_num [p], by norm_num [p],
    by norm_num, by norm_num [p], by norm_num, by norm_num, by norm_num [p],
    by norm_num [p], ?_, ?_, ?_⟩
  · rw [isSelfConsumptionDisj_iff]
    norm_num [p]
  · rw [isStorageDisjRepaired_iff]
    norm_num [p]
  · intro stOpp' st' hLit
    have hcap := (hLit.stOpp_le_rtsMax_of_delta_one).2
    have hge : 400 * (4 : ℝ) + (-400) ≤ stOpp' := by simpa [p] using hLit.stOpp_ge_upper
    have hrts : p.rtsMax = 5 := rfl
    linarith

/-- When `z = 0` and `deltaBatt` is binary, `IsStorageDisjRepaired` forces `deltaBatt = 0`,
`stOpp = 0`, and `st = 0`. -/
theorem IsStorageDisjRepaired.of_z_zero {p : HouseholdApproxParams}
    {dRts z deltaBatt stOpp st : ℝ}
    (h : IsStorageDisjRepaired p dRts z deltaBatt stOpp st)
    (hDelta : Optimization.IsBinary deltaBatt) (hz : z = 0) :
    deltaBatt = 0 ∧ stOpp = 0 ∧ st = 0 := by
  have hdle : deltaBatt ≤ 0 := by simpa [hz] using h.delta_le_z
  have hd0 : deltaBatt = 0 := by
    rcases hDelta with rfl | rfl
    · rfl
    · exact absurd hdle (by norm_num)
  have hOppLe : stOpp ≤ 0 := by simpa [hz] using h.stOpp_le_lower
  have hOpp0 : stOpp = 0 := by linarith [h.stOpp_nonneg]
  have hst0 : st = 0 := by linarith [h.st_le_opp, h.st_nonneg]
  exact ⟨hd0, hOpp0, hst0⟩

/-- Below the threshold (`dRts < p.z1`), joint binary feasibility of `IsSelfConsumptionDisj` and
`IsStorageDisjRepaired` forbids battery deployment and forces `z = 0`, `deltaBatt = 0`,
`stOpp = 0`, and `st = 0`. -/
theorem IsStorageDisjRepaired.no_battery_below_threshold {p : HouseholdApproxParams}
    {dRts z deltaBatt sc stOpp st : ℝ}
    (hSt : IsStorageDisjRepaired p dRts z deltaBatt stOpp st)
    (hzBin : Optimization.IsBinary z) (hDelta : Optimization.IsBinary deltaBatt)
    (hSC : IsSelfConsumptionDisj p dRts z sc) (hlt : dRts < p.z1) :
    z = 0 ∧ deltaBatt = 0 ∧ stOpp = 0 ∧ st = 0 := by
  have hz0 : z = 0 := hSC.z_eq_zero_of_lt hzBin hlt
  exact ⟨hz0, hSt.of_z_zero hDelta hz0⟩

/-- For any binary battery decision `deltaBatt`, `IsStorageDisjRepaired` enforces
`st = deltaBatt * stOpp`. -/
theorem IsStorageDisjRepaired.st_eq_delta_mul_stOpp {p : HouseholdApproxParams}
    {dRts z deltaBatt stOpp st : ℝ}
    (h : IsStorageDisjRepaired p dRts z deltaBatt stOpp st)
    (hDelta : Optimization.IsBinary deltaBatt) :
    st = deltaBatt * stOpp := by
  rcases hDelta with rfl | rfl
  · have hcap : st ≤ 0 := by simpa using h.st_le_cap
    linarith [h.st_nonneg]
  · have hge : stOpp ≤ st := by simpa using h.st_ge_opp
    linarith [h.st_le_opp]

/-- When `z = 1` and `deltaBatt` is binary, `IsStorageDisjRepaired` forces
`stOpp = p.sSt * dRts + p.ySt` and `st = deltaBatt * (p.sSt * dRts + p.ySt)`. -/
theorem IsStorageDisjRepaired.of_z_one {p : HouseholdApproxParams}
    {dRts z deltaBatt stOpp st : ℝ}
    (h : IsStorageDisjRepaired p dRts z deltaBatt stOpp st)
    (hz : z = 1) (hDelta : Optimization.IsBinary deltaBatt) :
    stOpp = p.sSt * dRts + p.ySt ∧ st = deltaBatt * (p.sSt * dRts + p.ySt) := by
  have hge : p.sSt * dRts + p.ySt ≤ stOpp := by simpa [hz] using h.stOpp_ge_upper
  have hle : stOpp ≤ p.sSt * dRts + p.ySt := by simpa [hz] using h.stOpp_le_upper
  have hOpp : stOpp = p.sSt * dRts + p.ySt := by linarith
  exact ⟨hOpp, by rw [h.st_eq_delta_mul_stOpp hDelta, hOpp]⟩

/-- Global storage soundness under continuity at `p.z1`: for binary `z` and `deltaBatt`, joint
feasibility of `IsSelfConsumptionDisj` and `IsStorageDisjRepaired` forces
`stOpp = pwlStorageOpp p dRts` and `st = pwlStored p dRts deltaBatt`. -/
theorem IsStorageDisjRepaired.eq_pwlStored_of_continuous {p : HouseholdApproxParams}
    {dRts z deltaBatt sc stOpp st : ℝ}
    (hSt : IsStorageDisjRepaired p dRts z deltaBatt stOpp st)
    (hzBin : Optimization.IsBinary z) (hDelta : Optimization.IsBinary deltaBatt)
    (hSC : IsSelfConsumptionDisj p dRts z sc)
    (hCont : p.sSt * p.z1 + p.ySt = 0) :
    stOpp = pwlStorageOpp p dRts ∧ st = pwlStored p dRts deltaBatt := by
  have hOpp : stOpp = pwlStorageOpp p dRts := by
    rcases hzBin with rfl | rfl
    · obtain ⟨hd, _⟩ := hSC.of_z_zero rfl
      obtain ⟨_, hOpp0, _⟩ := hSt.of_z_zero hDelta rfl
      rcases lt_or_eq_of_le hd with hlt | rfl
      · rw [pwlStorageOpp_of_lt hlt, hOpp0]
      · rw [pwlStorageOpp_of_ge le_rfl, hCont, hOpp0]
    · obtain ⟨hd, _⟩ := hSC.of_z_one rfl
      obtain ⟨hOppEq, _⟩ := hSt.of_z_one rfl hDelta
      rw [pwlStorageOpp_of_ge hd, hOppEq]
  exact ⟨hOpp, by rw [pwlStored_apply, hSt.st_eq_delta_mul_stOpp hDelta, hOpp]⟩

/-- Completeness for the below-threshold storage branch (`z = 0`, `deltaBatt = 0`, `stOpp = 0`,
`st = 0`). -/
theorem isStorageDisjRepaired_zero {p : HouseholdApproxParams} {dRts : ℝ}
    (hCap : 0 ≤ p.zeta * p.rtsMax) (hHoriz : 0 ≤ p.zeta * p.rtsMax * p.horizon)
    (hBigM : |p.sSt * dRts + p.ySt| ≤ p.zeta * p.rtsMax * p.horizon) :
    IsStorageDisjRepaired p dRts 0 0 0 0 := by
  obtain ⟨hLower, hUpper⟩ := abs_le.mp hBigM
  refine
    { delta_le_z := le_rfl
      stOpp_ge_upper := by linarith
      stOpp_le_upper := by linarith
      stOpp_ge_lower := neg_nonpos.mpr (mul_nonneg hHoriz le_rfl)
      stOpp_le_lower := mul_nonneg hHoriz le_rfl
      st_ge_opp := by linarith
      st_le_cap := mul_nonneg hCap le_rfl
      st_le_opp := le_rfl
      stOpp_nonneg := le_rfl
      st_nonneg := le_rfl }

/-- Completeness for the above-threshold storage branch (`z = 1`): when `deltaBatt` is binary,
`0 ≤ p.sSt * dRts + p.ySt ≤ p.zeta * p.rtsMax`, and `1 ≤ p.horizon`, the piecewise storage
opportunity and realized storage satisfy `IsStorageDisjRepaired`. -/
theorem isStorageDisjRepaired_one {p : HouseholdApproxParams} {dRts deltaBatt : ℝ}
    (hDelta : Optimization.IsBinary deltaBatt)
    (hOppNonneg : 0 ≤ p.sSt * dRts + p.ySt)
    (hOppCap : p.sSt * dRts + p.ySt ≤ p.zeta * p.rtsMax)
    (hHoriz : 1 ≤ p.horizon) :
    IsStorageDisjRepaired p dRts 1 deltaBatt
      (p.sSt * dRts + p.ySt) (deltaBatt * (p.sSt * dRts + p.ySt)) := by
  have hCapNonneg : 0 ≤ p.zeta * p.rtsMax := le_trans hOppNonneg hOppCap
  have hHorizLe : p.zeta * p.rtsMax ≤ p.zeta * p.rtsMax * p.horizon :=
    le_mul_of_one_le_right hCapNonneg hHoriz
  have hHorizNonneg : 0 ≤ p.zeta * p.rtsMax * p.horizon := le_trans hCapNonneg hHorizLe
  refine
    { delta_le_z := hDelta.le_one
      stOpp_ge_upper := by linarith
      stOpp_le_upper := by linarith
      stOpp_ge_lower := by linarith
      stOpp_le_lower := by linarith
      st_ge_opp := by
        rcases hDelta with rfl | rfl <;> linarith
      st_le_cap := by
        rcases hDelta with rfl | rfl <;> linarith
      st_le_opp := by
        rcases hDelta with rfl | rfl <;> linarith
      stOpp_nonneg := hOppNonneg
      st_nonneg := mul_nonneg hDelta.nonneg hOppNonneg }

/-- Combined soundness and completeness characterization for Sections 3.3.2–3.3.3: under binary
`deltaBatt`, domain and horizon bounds, breakpoint continuity for both regressions, Big-$M$
bounds, above-threshold storage bounds, and the no-battery implication below `p.z1`, existence
of binary `z` and `stOpp` satisfying the disjunctive MILP constraints is equivalent to
`sc = pwlSelfConsumption p dRts ∧ st = pwlStored p dRts deltaBatt`. -/
theorem exists_disjunctive_iff_pwl
    {p : HouseholdApproxParams} {dRts deltaBatt sc st : ℝ}
    (hDelta : Optimization.IsBinary deltaBatt)
    (hz10 : 0 ≤ p.z1) (hz1Max : p.z1 ≤ p.rtsMax)
    (hd0 : 0 ≤ dRts) (hdMax : dRts ≤ p.rtsMax)
    (hHoriz : 1 ≤ p.horizon)
    (hContSc : p.sSc * p.z1 + p.ySc = p.zeta * p.z1)
    (hContSt : p.sSt * p.z1 + p.ySt = 0)
    (hBigMSc : |p.zeta * dRts - (p.sSc * dRts + p.ySc)| ≤ p.zeta * p.rtsMax * p.horizon)
    (hBigMSt : |p.sSt * dRts + p.ySt| ≤ p.zeta * p.rtsMax * p.horizon)
    (hStNonneg : p.z1 ≤ dRts → 0 ≤ p.sSt * dRts + p.ySt)
    (hStCap : p.z1 ≤ dRts → p.sSt * dRts + p.ySt ≤ p.zeta * p.rtsMax)
    (hNoBatt : dRts < p.z1 → deltaBatt = 0) :
    (∃ z stOpp, Optimization.IsBinary z ∧
      IsSelfConsumptionDisj p dRts z sc ∧
      IsStorageDisjRepaired p dRts z deltaBatt stOpp st) ↔
      (sc = pwlSelfConsumption p dRts ∧ st = pwlStored p dRts deltaBatt) := by
  constructor
  · rintro ⟨z, stOpp, hzBin, hSC, hSt⟩
    exact ⟨hSC.eq_pwlSelfConsumption_of_continuous hzBin hContSc,
      (hSt.eq_pwlStored_of_continuous hzBin hDelta hSC hContSt).2⟩
  · rintro ⟨hsc, hst⟩
    subst hsc hst
    have hHorizNonneg : 0 ≤ p.zeta * p.rtsMax * p.horizon :=
      (abs_nonneg _).trans hBigMSc
    have hCapNonneg : 0 ≤ p.zeta * p.rtsMax := by nlinarith
    rcases lt_or_ge dRts p.z1 with hlt | hge
    · obtain rfl := hNoBatt hlt
      refine ⟨0, 0, Optimization.isBinary_zero, ?_, ?_⟩
      · simpa [pwlSelfConsumption_of_le hlt.le] using
          isSelfConsumptionDisj_zero hd0 hlt.le hz1Max hBigMSc
      · simpa [pwlStored_apply, pwlStorageOpp_of_lt hlt] using
          isStorageDisjRepaired_zero hCapNonneg hHorizNonneg hBigMSt
    · refine ⟨1, p.sSt * dRts + p.ySt, Optimization.isBinary_one, ?_, ?_⟩
      · have hScEq : pwlSelfConsumption p dRts = p.sSc * dRts + p.ySc := by
          rcases eq_or_lt_of_le hge with heq | hgt
          · rw [← heq, pwlSelfConsumption_of_le le_rfl, hContSc]
          · rw [pwlSelfConsumption_of_gt hgt]
        rw [hScEq]
        exact isSelfConsumptionDisj_one hz10 hge hdMax hBigMSc
      · simpa [pwlStored_apply, pwlStorageOpp_of_ge hge] using
          isStorageDisjRepaired_one hDelta (hStNonneg hge) (hStCap hge) hHoriz

/-- Intended-domain witnesses showing non-vacuity of `exists_disjunctive_iff_pwl` and
`pwlComponents_sum_eq` both strictly below the surplus threshold (`dRts = 1 / 2 < 1`, no
battery) and above the surplus threshold (`dRts = 4 ≥ 1`, battery deployed). -/
theorem exists_pwl_disjunctive_witnesses :
    ∃ p : HouseholdApproxParams,
      (IsSelfConsumptionDisj p (1 / 2) 0 600 ∧
        IsStorageDisjRepaired p (1 / 2) 0 0 0 0 ∧
        pwlSelfConsumption p (1 / 2) = 600 ∧
        pwlStored p (1 / 2) 0 = 0 ∧
        pwlGridExport p (1 / 2) 0 = 0) ∧
      (IsSelfConsumptionDisj p 4 1 2100 ∧
        IsStorageDisjRepaired p 4 1 1 1200 1200 ∧
        pwlSelfConsumption p 4 = 2100 ∧
        pwlStored p 4 1 = 1200 ∧
        pwlGridExport p 4 1 = 1500) := by
  let p : HouseholdApproxParams :=
    { zeta := 1200
      rtsMax := 5
      z1 := 1
      horizon := 8760
      sSc := 300
      ySc := 900
      sSt := 400
      ySt := -400 }
  have hHalfLt : (1 / 2 : ℝ) < p.z1 := by norm_num [p]
  have hFourGt : p.z1 < (4 : ℝ) := by norm_num [p]
  refine ⟨p, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [isSelfConsumptionDisj_iff]; norm_num [p]
  · rw [isStorageDisjRepaired_iff]; norm_num [p]
  · rw [pwlSelfConsumption_of_le hHalfLt.le]; norm_num [p]
  · rw [pwlStored_apply, pwlStorageOpp_of_lt hHalfLt]; norm_num
  · rw [pwlGridExport_apply, pwlSelfConsumption_of_le hHalfLt.le, pwlStored_apply,
      pwlStorageOpp_of_lt hHalfLt]
    norm_num [p]
  · rw [isSelfConsumptionDisj_iff]; norm_num [p]
  · rw [isStorageDisjRepaired_iff]; norm_num [p]
  · rw [pwlSelfConsumption_of_gt hFourGt]; norm_num [p]
  · rw [pwlStored_apply, pwlStorageOpp_of_ge hFourGt.le]; norm_num [p]
  · rw [pwlGridExport_apply, pwlSelfConsumption_of_gt hFourGt, pwlStored_apply,
      pwlStorageOpp_of_ge hFourGt.le]
    norm_num [p]

end StorageDisj

end Papers.arxiv_2408_07288
