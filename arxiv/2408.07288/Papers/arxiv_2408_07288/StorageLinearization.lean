module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miguel Heleno, Paul Lesur, Alexandre Moreira, "A Modeling Framework for Equitable Deployment
of Energy Storage in Disadvantaged Communities", arXiv:2408.07288v1,
https://arxiv.org/abs/2408.07288v1. Original paper copyright (c) 2024 Miguel Heleno, Paul Lesur,
Alexandre Moreira, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Benders.Basic

/-!
# Rooftop Solar–Storage Co-Deployment Linearization and Net-Billing Energy Burden

Formalization of Sections 3.1 and 3.2 of Miguel Heleno, Paul Lesur, and Alexandre Moreira,
*A Modeling Framework for Equitable Deployment of Energy Storage in Disadvantaged Communities*
(`arXiv:2408.07288v1`, <https://arxiv.org/abs/2408.07288v1>), covering:

1. **Rooftop solar and storage co-deployment linearization**: the four-inequality disjunctive
   linearization `IsBatteryCapLinearized` of the bilinear product `deltaBatt * beta * dRts`, its
   exact equivalence with the nonlinear battery annualized cost `batteryCostNonlinear` when
   `deltaBatt` is binary (`Optimization.IsBinary`), proportional sizing corollaries, cost
   positivity via `Optimization.capitalRecoveryFactor`, and an explicit LP-relaxation gap witness
   showing binary integrality is essential.
2. **Net-billing energy burden decomposition**: the rooftop generation decomposition
   `gRts = sc + st + sg` into self-consumption, battery storage, and grid injection, the exact
   decomposition of `netBillingBurden` into `netMeteringBurden` plus the grid-export penalty
   `sg * (pel - pvRem) / income`, net-metering reduction and storage invariance when `pvRem = pel`,
   the net-billing arbitrage value of shifting generation from grid export to storage, monotonicity
   in the PV remuneration rate, and an exact sensitivity / Lipschitz bound between decompositions
   with equal total rooftop generation.

## Main declarations

- **Battery capacity linearization & annualized cost**: `IsBatteryCapLinearized`,
  `isBatteryCapLinearized_def`, `isBatteryCapLinearized_iff`, `batteryCostNonlinear`,
  `batteryCostNonlinear_def`, `batteryCostNonlinear_apply`, `batteryCostLinear`,
  `batteryCostLinear_def`, `batteryCostLinear_apply`, `isBatteryCapLinearized_iff_eq_mul`,
  `batteryCost_linear_iff_nonlinear`, `IsBatteryCapLinearized.eq_zero_of_delta_zero`,
  `IsBatteryCapLinearized.eq_beta_mul_of_delta_one`,
  `IsBatteryCapLinearized.div_eq_beta_of_delta_one`, `batteryCostLinear_nonneg`,
  `batteryCostLinear_pos`, `exists_batteryCapLinearized_fractional_gap`,
  `exists_batteryCapLinearized_binary_witness`.
- **Net-metering and net-billing energy burden**: `netMeteringBurden`, `netMeteringBurden_def`,
  `netMeteringBurden_apply`, `netBillingBurden`, `netBillingBurden_def`,
  `netBillingBurden_apply`, `netBillingBurden_eq_netMetering_add_gridPenalty`,
  `netBillingBurden_eq_netMetering_of_eq`, `netBillingBurden_invariant_under_netMetering`,
  `netBillingBurden_sub_of_storage_shift`, `netBillingBurden_lt_of_storage_shift`,
  `netMeteringBurden_le_netBillingBurden`, `netBillingBurden_antitone_pvRem`,
  `abs_netBillingBurden_sub_eq`, `abs_netBillingBurden_sub_le`.

## Source correspondence

Corresponds to `arXiv:2408.07288v1`:
- Section 2.1 (`eqn:energy burden_definition`, `eqn:energy_generation`): `netMeteringBurden`.
- Section 3.1 (`eqn:linear_rel_PV_batt`, `eqn:cost_battery`, `eqn:cost_batteries_linear`,
  `eqn:cost_batteries_dij_inf`, `eqn:cost_batteries_sup`, `eqn:cost_batteries_inf`):
  `IsBatteryCapLinearized`, `batteryCostNonlinear`, `batteryCostLinear`,
  `isBatteryCapLinearized_iff_eq_mul`, `batteryCost_linear_iff_nonlinear`, proportional sizing
  corollaries, `exists_batteryCapLinearized_fractional_gap`, and
  `exists_batteryCapLinearized_binary_witness`.
- Section 3.2 (`eqn:rooftop_generation`, `eqn:energy burden_new`): `netBillingBurden`,
  `netBillingBurden_eq_netMetering_add_gridPenalty`, `netBillingBurden_eq_netMetering_of_eq`,
  `netBillingBurden_invariant_under_netMetering`, `netBillingBurden_sub_of_storage_shift`,
  `netBillingBurden_lt_of_storage_shift`, `netMeteringBurden_le_netBillingBurden`,
  `netBillingBurden_antitone_pvRem`, `abs_netBillingBurden_sub_eq`, and
  `abs_netBillingBurden_sub_le`.

## Formalization notes

- In Section 3.1, the prose cites Eqs. (`eqn:cost_batteries_linear`)–(`eqn:cost_batteries_sup`)
  for the linearized battery system, whereas the displayed block immediately below includes the
  nonnegativity line (`eqn:cost_batteries_inf`) (`cap_k^{batt} ≥ 0`), which is included in
  `IsBatteryCapLinearized`.
- The capital recovery factor `r / (1 - (1 + r)^(-L_batt))` algebraically equals
  `Optimization.capitalRecoveryFactor r lifeBatt` for `1 + r ≠ 0`.
- The equivalence between the bilinear battery capacity product and its disjunctive
  linearization uses standard model domain assumptions `0 ≤ beta` and `0 ≤ dRts ≤ rtsMax`
  (from `eqn:rtop_generation?lim`) alongside binary integrality of `deltaBatt`.
- Energy burden comparison lemmas state positivity `0 < income` explicitly for order-preserving
  division.
-/

@[expose] public section

namespace Papers.arxiv_2408_07288

open PaperLib

/-! ### 1. Rooftop solar and storage co-deployment linearization -/

section StorageCoDeployment

/-- The four-inequality disjunctive linearization of the bilinear battery capacity
`capBatt = deltaBatt * beta * dRts`, using the household rooftop solar upper bound `rtsMax`,
battery-to-PV sizing ratio `beta`, deployed rooftop PV capacity `dRts`, and binary battery
investment indicator `deltaBatt`. -/
structure IsBatteryCapLinearized (beta rtsMax dRts deltaBatt capBatt : ℝ) : Prop where
  /-- Upper bound by the proportional PV-scaled capacity `beta * dRts`. -/
  le_scaled : capBatt ≤ beta * dRts
  /-- Disjunctive lower bound active when `deltaBatt = 1`. -/
  ge_scaled_sub : beta * dRts - rtsMax * beta * (1 - deltaBatt) ≤ capBatt
  /-- Disjunctive upper bound active when `deltaBatt = 0`. -/
  le_cap_mul_delta : capBatt ≤ rtsMax * beta * deltaBatt
  /-- Nonnegativity of deployed battery capacity. -/
  nonneg : 0 ≤ capBatt

lemma isBatteryCapLinearized_def (beta rtsMax dRts deltaBatt capBatt : ℝ) :
    IsBatteryCapLinearized beta rtsMax dRts deltaBatt capBatt ↔
      capBatt ≤ beta * dRts ∧
      beta * dRts - rtsMax * beta * (1 - deltaBatt) ≤ capBatt ∧
      capBatt ≤ rtsMax * beta * deltaBatt ∧
      0 ≤ capBatt :=
  ⟨fun h ↦ ⟨h.le_scaled, h.ge_scaled_sub, h.le_cap_mul_delta, h.nonneg⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

@[simp, grind =]
lemma isBatteryCapLinearized_iff (beta rtsMax dRts deltaBatt capBatt : ℝ) :
    IsBatteryCapLinearized beta rtsMax dRts deltaBatt capBatt ↔
      capBatt ≤ beta * dRts ∧
      beta * dRts - rtsMax * beta * (1 - deltaBatt) ≤ capBatt ∧
      capBatt ≤ rtsMax * beta * deltaBatt ∧
      0 ≤ capBatt :=
  isBatteryCapLinearized_def beta rtsMax dRts deltaBatt capBatt

/-- Nonlinear annualized battery installation cost as a bilinear product of the binary battery
investment decision `deltaBatt` and rooftop PV capacity `dRts`, scaled by unit investment cost
`icBatt`, battery-to-PV ratio `beta`, and capital recovery factor
`Optimization.capitalRecoveryFactor r lifeBatt`. -/
noncomputable def batteryCostNonlinear
    (icBatt deltaBatt beta dRts r : ℝ) (lifeBatt : ℕ) : ℝ :=
  icBatt * deltaBatt * beta * dRts * Optimization.capitalRecoveryFactor r lifeBatt

lemma batteryCostNonlinear_def (icBatt deltaBatt beta dRts r : ℝ) (lifeBatt : ℕ) :
    batteryCostNonlinear icBatt deltaBatt beta dRts r lifeBatt =
      icBatt * deltaBatt * beta * dRts * Optimization.capitalRecoveryFactor r lifeBatt := rfl

@[simp, grind =]
lemma batteryCostNonlinear_apply (icBatt deltaBatt beta dRts r : ℝ) (lifeBatt : ℕ) :
    batteryCostNonlinear icBatt deltaBatt beta dRts r lifeBatt =
      icBatt * deltaBatt * beta * dRts * Optimization.capitalRecoveryFactor r lifeBatt := rfl

/-- Linearized annualized battery installation cost expressed directly in terms of the auxiliary
battery capacity variable `capBatt`, unit investment cost `icBatt`, discount rate `r`, and battery
lifetime `lifeBatt`. -/
noncomputable def batteryCostLinear (icBatt capBatt r : ℝ) (lifeBatt : ℕ) : ℝ :=
  icBatt * capBatt * Optimization.capitalRecoveryFactor r lifeBatt

lemma batteryCostLinear_def (icBatt capBatt r : ℝ) (lifeBatt : ℕ) :
    batteryCostLinear icBatt capBatt r lifeBatt =
      icBatt * capBatt * Optimization.capitalRecoveryFactor r lifeBatt := rfl

@[simp, grind =]
lemma batteryCostLinear_apply (icBatt capBatt r : ℝ) (lifeBatt : ℕ) :
    batteryCostLinear icBatt capBatt r lifeBatt =
      icBatt * capBatt * Optimization.capitalRecoveryFactor r lifeBatt := rfl

/-- Exact equivalence of the disjunctive battery-capacity linearization: for binary
`deltaBatt ∈ {0, 1}`, nonnegative sizing ratio `0 ≤ beta`, and feasible rooftop solar deployment
`0 ≤ dRts ≤ rtsMax`, the four linear constraints `IsBatteryCapLinearized` hold if and only if
`capBatt = deltaBatt * beta * dRts`. -/
theorem isBatteryCapLinearized_iff_eq_mul {beta rtsMax dRts deltaBatt capBatt : ℝ}
    (hBin : Optimization.IsBinary deltaBatt) (hBeta : 0 ≤ beta) (hD : 0 ≤ dRts)
    (hMax : dRts ≤ rtsMax) :
    IsBatteryCapLinearized beta rtsMax dRts deltaBatt capBatt ↔
      capBatt = deltaBatt * beta * dRts := by
  rw [isBatteryCapLinearized_iff]
  rcases hBin with rfl | rfl
  · constructor
    · rintro ⟨_, _, hSup, hNonneg⟩
      simp only [mul_zero] at hSup
      linarith
    · intro hEq
      have hZero : capBatt = 0 := by simpa using hEq
      subst hZero
      have hProd : 0 ≤ beta * dRts := mul_nonneg hBeta hD
      have hLe : beta * dRts ≤ rtsMax * beta := by
        rw [mul_comm rtsMax beta]
        exact mul_le_mul_of_nonneg_left hMax hBeta
      refine ⟨hProd, by linarith, by simp, le_refl 0⟩
  · constructor
    · rintro ⟨hLe, hGe, _, _⟩
      have hSub : beta * dRts ≤ capBatt := by simpa using hGe
      linarith
    · intro hEq
      have hCap : capBatt = beta * dRts := by simpa using hEq
      subst hCap
      have hProd : 0 ≤ beta * dRts := mul_nonneg hBeta hD
      have hLe : beta * dRts ≤ rtsMax * beta := by
        rw [mul_comm rtsMax beta]
        exact mul_le_mul_of_nonneg_left hMax hBeta
      refine ⟨le_refl _, by simp, by simpa using hLe, hProd⟩

/-- Equivalence of the linearized and nonlinear annualized battery cost formulations: under binary
`deltaBatt`, `0 ≤ beta`, and `0 ≤ dRts ≤ rtsMax`, satisfying the linearized capacity constraints
and `cBatt = batteryCostLinear` is equivalent to `capBatt = deltaBatt * beta * dRts` and
`cBatt = batteryCostNonlinear`. -/
theorem batteryCost_linear_iff_nonlinear
    {icBatt beta rtsMax dRts deltaBatt capBatt cBatt r : ℝ} {lifeBatt : ℕ}
    (hBin : Optimization.IsBinary deltaBatt) (hBeta : 0 ≤ beta) (hD : 0 ≤ dRts)
    (hMax : dRts ≤ rtsMax) :
    (IsBatteryCapLinearized beta rtsMax dRts deltaBatt capBatt ∧
        cBatt = batteryCostLinear icBatt capBatt r lifeBatt) ↔
      (capBatt = deltaBatt * beta * dRts ∧
        cBatt = batteryCostNonlinear icBatt deltaBatt beta dRts r lifeBatt) := by
  rw [isBatteryCapLinearized_iff_eq_mul hBin hBeta hD hMax]
  constructor <;> rintro ⟨hCap, hCost⟩ <;> refine ⟨hCap, ?_⟩
  · rw [hCost, hCap, batteryCostLinear_apply, batteryCostNonlinear_apply]
    ring
  · rw [hCost, hCap, batteryCostLinear_apply, batteryCostNonlinear_apply]
    ring

/-- When no battery is installed (`deltaBatt = 0`), the disjunctive linearization forces
`capBatt = 0`. -/
theorem IsBatteryCapLinearized.eq_zero_of_delta_zero {beta rtsMax dRts deltaBatt capBatt : ℝ}
    (h : IsBatteryCapLinearized beta rtsMax dRts deltaBatt capBatt)
    (hDelta : deltaBatt = 0) :
    capBatt = 0 := by
  have hSup := h.le_cap_mul_delta
  have hNonneg := h.nonneg
  rw [hDelta, mul_zero] at hSup
  linarith

/-- When a battery is installed (`deltaBatt = 1`), the disjunctive linearization forces
`capBatt = beta * dRts`. -/
theorem IsBatteryCapLinearized.eq_beta_mul_of_delta_one {beta rtsMax dRts deltaBatt capBatt : ℝ}
    (h : IsBatteryCapLinearized beta rtsMax dRts deltaBatt capBatt)
    (hDelta : deltaBatt = 1) :
    capBatt = beta * dRts := by
  have hLe := h.le_scaled
  have hGe := h.ge_scaled_sub
  rw [hDelta] at hGe
  linarith

/-- When a battery is installed (`deltaBatt = 1`) alongside positive rooftop PV (`dRts ≠ 0`),
the ratio `capBatt / dRts` recovers the proportional sizing parameter `beta`. -/
theorem IsBatteryCapLinearized.div_eq_beta_of_delta_one {beta rtsMax dRts deltaBatt capBatt : ℝ}
    (h : IsBatteryCapLinearized beta rtsMax dRts deltaBatt capBatt)
    (hDelta : deltaBatt = 1) (hD : dRts ≠ 0) :
    capBatt / dRts = beta := by
  rw [h.eq_beta_mul_of_delta_one hDelta, mul_div_cancel_right₀ beta hD]

/-- Nonnegativity of the linearized annualized battery cost for `0 ≤ icBatt`, `0 ≤ capBatt`,
`0 < r`, and `0 < lifeBatt`. -/
theorem batteryCostLinear_nonneg {icBatt capBatt r : ℝ} {lifeBatt : ℕ}
    (hIc : 0 ≤ icBatt) (hCap : 0 ≤ capBatt) (hr : 0 < r) (hLife : 0 < lifeBatt) :
    0 ≤ batteryCostLinear icBatt capBatt r lifeBatt := by
  rw [batteryCostLinear_apply]
  exact mul_nonneg (mul_nonneg hIc hCap) (Optimization.capitalRecoveryFactor_pos hr hLife).le

/-- Strict positivity of the linearized annualized battery cost for `0 < icBatt`, `0 < capBatt`,
`0 < r`, and `0 < lifeBatt`. -/
theorem batteryCostLinear_pos {icBatt capBatt r : ℝ} {lifeBatt : ℕ}
    (hIc : 0 < icBatt) (hCap : 0 < capBatt) (hr : 0 < r) (hLife : 0 < lifeBatt) :
    0 < batteryCostLinear icBatt capBatt r lifeBatt := by
  rw [batteryCostLinear_apply]
  exact mul_pos (mul_pos hIc hCap) (Optimization.capitalRecoveryFactor_pos hr hLife)

/-- LP-relaxation sharpness witness: when binary integrality of `deltaBatt` is relaxed to
`0 < deltaBatt < 1`, the four linear constraints `IsBatteryCapLinearized` admit feasible points
with `capBatt ≠ deltaBatt * beta * dRts`. -/
theorem exists_batteryCapLinearized_fractional_gap :
    ∃ beta rtsMax dRts deltaBatt capBatt : ℝ,
      0 < beta ∧ 0 < dRts ∧ dRts ≤ rtsMax ∧ 0 < deltaBatt ∧ deltaBatt < 1 ∧
      IsBatteryCapLinearized beta rtsMax dRts deltaBatt capBatt ∧
      capBatt ≠ deltaBatt * beta * dRts := by
  refine ⟨1, 10, 4, 1 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, by norm_num⟩
  rw [isBatteryCapLinearized_iff]
  norm_num

end StorageCoDeployment

/-! ### 2. Rooftop solar decomposition and net-billing energy burden -/

section EnergyBurden

/-- Household energy burden under a uniform net-metering scheme, where all distributed generation
(rooftop solar `gRts`, community solar `gCs`, and community wind `gCw`) is remunerated at the
retail electricity price `pel`, relative to baseline energy expenditure `ec` and annual household
income `income`. -/
noncomputable def netMeteringBurden (ec gRts gCs gCw pel income : ℝ) : ℝ :=
  (ec - (gRts + gCs + gCw) * pel) / income

lemma netMeteringBurden_def (ec gRts gCs gCw pel income : ℝ) :
    netMeteringBurden ec gRts gCs gCw pel income =
      (ec - (gRts + gCs + gCw) * pel) / income := rfl

@[simp, grind =]
lemma netMeteringBurden_apply (ec gRts gCs gCw pel income : ℝ) :
    netMeteringBurden ec gRts gCs gCw pel income =
      (ec - (gRts + gCs + gCw) * pel) / income := rfl

/-- Household energy burden under a net-billing compensation scheme: self-consumed rooftop solar
`sc`, battery-stored rooftop solar `st`, community solar `gCs`, and community wind `gCw` offset
demand at the electricity price `pel`, while grid-injected rooftop solar `sg` is remunerated at
rate `pvRem`. -/
noncomputable def netBillingBurden (ec sc st sg gCs gCw pel pvRem income : ℝ) : ℝ :=
  (ec - (sc + st + gCs + gCw) * pel - sg * pvRem) / income

lemma netBillingBurden_def (ec sc st sg gCs gCw pel pvRem income : ℝ) :
    netBillingBurden ec sc st sg gCs gCw pel pvRem income =
      (ec - (sc + st + gCs + gCw) * pel - sg * pvRem) / income := rfl

@[simp, grind =]
lemma netBillingBurden_apply (ec sc st sg gCs gCw pel pvRem income : ℝ) :
    netBillingBurden ec sc st sg gCs gCw pel pvRem income =
      (ec - (sc + st + gCs + gCw) * pel - sg * pvRem) / income := rfl

/-- Exact decomposition of net-billing energy burden into the net-metering energy burden plus the
per-income revenue shortfall `sg * (pel - pvRem) / income` on grid-injected solar generation,
whenever `gRts = sc + st + sg`. -/
theorem netBillingBurden_eq_netMetering_add_gridPenalty
    {ec gRts sc st sg gCs gCw pel pvRem income : ℝ} (hBal : gRts = sc + st + sg) :
    netBillingBurden ec sc st sg gCs gCw pel pvRem income =
      netMeteringBurden ec gRts gCs gCw pel income + sg * (pel - pvRem) / income := by
  rw [netBillingBurden_apply, netMeteringBurden_apply, hBal, ← add_div]
  congr 1
  ring

/-- Net-metering reduction: when the PV grid remuneration equals the retail electricity price
(`pvRem = pel`) and `gRts = sc + st + sg`, the net-billing energy burden coincides with the
net-metering energy burden. -/
theorem netBillingBurden_eq_netMetering_of_eq
    {ec gRts sc st sg gCs gCw pel pvRem income : ℝ}
    (hBal : gRts = sc + st + sg) (hNM : pvRem = pel) :
    netBillingBurden ec sc st sg gCs gCw pel pvRem income =
      netMeteringBurden ec gRts gCs gCw pel income := by
  rw [netBillingBurden_eq_netMetering_add_gridPenalty hBal, hNM]
  simp

/-- Net-metering storage invariance: when `pvRem = pel`, any two decompositions
`(sc₁, st₁, sg₁)` and `(sc₂, st₂, sg₂)` with the same total rooftop solar generation yield the
same household energy burden. -/
theorem netBillingBurden_invariant_under_netMetering
    {ec sc₁ st₁ sg₁ sc₂ st₂ sg₂ gCs gCw pel pvRem income : ℝ}
    (hNM : pvRem = pel) (hTot : sc₁ + st₁ + sg₁ = sc₂ + st₂ + sg₂) :
    netBillingBurden ec sc₁ st₁ sg₁ gCs gCw pel pvRem income =
      netBillingBurden ec sc₂ st₂ sg₂ gCs gCw pel pvRem income := by
  rw [netBillingBurden_eq_netMetering_of_eq rfl hNM,
    netBillingBurden_eq_netMetering_of_eq hTot hNM]

/-- Net-billing arbitrage value of battery storage: shifting an amount `delta` of rooftop PV
generation from grid injection (`sg - delta`) to battery storage (`st + delta`) reduces the
household energy burden by exactly `delta * (pel - pvRem) / income`. -/
theorem netBillingBurden_sub_of_storage_shift
    (ec sc st sg gCs gCw pel pvRem income delta : ℝ) :
    netBillingBurden ec sc st sg gCs gCw pel pvRem income -
        netBillingBurden ec sc (st + delta) (sg - delta) gCs gCw pel pvRem income =
      delta * (pel - pvRem) / income := by
  rw [netBillingBurden_apply, netBillingBurden_apply, ← sub_div]
  congr 1
  ring

/-- Strict burden reduction from storage arbitrage: under net-billing (`pvRem < pel`) with positive
household income (`0 < income`), shifting a strictly positive amount `0 < delta` from grid export
to battery storage strictly lowers household energy burden. -/
theorem netBillingBurden_lt_of_storage_shift
    {ec sc st sg gCs gCw pel pvRem income delta : ℝ}
    (hDelta : 0 < delta) (hNB : pvRem < pel) (hInc : 0 < income) :
    netBillingBurden ec sc (st + delta) (sg - delta) gCs gCw pel pvRem income <
      netBillingBurden ec sc st sg gCs gCw pel pvRem income := by
  have hDiff :
      0 < netBillingBurden ec sc st sg gCs gCw pel pvRem income -
        netBillingBurden ec sc (st + delta) (sg - delta) gCs gCw pel pvRem income := by
    rw [netBillingBurden_sub_of_storage_shift]
    exact div_pos (mul_pos hDelta (sub_pos.mpr hNB)) hInc
  linarith

/-- Lower bound by net-metering: when `gRts = sc + st + sg`, grid export is nonnegative
(`0 ≤ sg`), PV remuneration does not exceed the retail electricity price (`pvRem ≤ pel`), and
household income is positive (`0 < income`), the net-metering burden lower-bounds the net-billing
burden. -/
theorem netMeteringBurden_le_netBillingBurden
    {ec gRts sc st sg gCs gCw pel pvRem income : ℝ}
    (hBal : gRts = sc + st + sg) (hSg : 0 ≤ sg) (hLe : pvRem ≤ pel) (hInc : 0 < income) :
    netMeteringBurden ec gRts gCs gCw pel income ≤
      netBillingBurden ec sc st sg gCs gCw pel pvRem income := by
  rw [netBillingBurden_eq_netMetering_add_gridPenalty hBal]
  have hPen : 0 ≤ sg * (pel - pvRem) / income :=
    div_nonneg (mul_nonneg hSg (sub_nonneg.mpr hLe)) hInc.le
  linarith

/-- Antitonicity in PV remuneration: for nonnegative grid injection (`0 ≤ sg`) and positive
household income (`0 < income`), a higher PV export remuneration rate (`pvRem₁ ≤ pvRem₂`) yields a
lower or equal net-billing energy burden. -/
theorem netBillingBurden_antitone_pvRem
    {ec sc st sg gCs gCw pel pvRem₁ pvRem₂ income : ℝ}
    (hSg : 0 ≤ sg) (hInc : 0 < income) (hRem : pvRem₁ ≤ pvRem₂) :
    netBillingBurden ec sc st sg gCs gCw pel pvRem₂ income ≤
      netBillingBurden ec sc st sg gCs gCw pel pvRem₁ income := by
  rw [netBillingBurden_apply, netBillingBurden_apply]
  refine div_le_div_of_nonneg_right ?_ hInc.le
  have hMul : sg * pvRem₁ ≤ sg * pvRem₂ := mul_le_mul_of_nonneg_left hRem hSg
  linarith

/-- Exact difference magnitude between two rooftop generation decompositions with identical total
generation `sc₁ + st₁ + sg₁ = sc₂ + st₂ + sg₂` and positive income `0 < income`. -/
theorem abs_netBillingBurden_sub_eq
    {ec sc₁ st₁ sg₁ sc₂ st₂ sg₂ gCs gCw pel pvRem income : ℝ}
    (hTot : sc₁ + st₁ + sg₁ = sc₂ + st₂ + sg₂) (hInc : 0 < income) :
    |netBillingBurden ec sc₁ st₁ sg₁ gCs gCw pel pvRem income -
        netBillingBurden ec sc₂ st₂ sg₂ gCs gCw pel pvRem income| =
      |sg₁ - sg₂| * |pel - pvRem| / income := by
  have hSub :
      netBillingBurden ec sc₁ st₁ sg₁ gCs gCw pel pvRem income -
          netBillingBurden ec sc₂ st₂ sg₂ gCs gCw pel pvRem income =
        (sg₁ - sg₂) * (pel - pvRem) / income := by
    rw [netBillingBurden_eq_netMetering_add_gridPenalty (gRts := sc₁ + st₁ + sg₁) rfl,
      netBillingBurden_eq_netMetering_add_gridPenalty (gRts := sc₁ + st₁ + sg₁) hTot]
    ring
  rw [hSub, abs_div, abs_mul, abs_of_pos hInc]

/-- Lipschitz bound on net-billing energy burden across decompositions with identical total
rooftop generation `sc₁ + st₁ + sg₁ = sc₂ + st₂ + sg₂` and positive income `0 < income`: the
burden difference is bounded by `(|sc₁ - sc₂| + |st₁ - st₂|) * |pel - pvRem| / income`. -/
theorem abs_netBillingBurden_sub_le
    {ec sc₁ st₁ sg₁ sc₂ st₂ sg₂ gCs gCw pel pvRem income : ℝ}
    (hTot : sc₁ + st₁ + sg₁ = sc₂ + st₂ + sg₂) (hInc : 0 < income) :
    |netBillingBurden ec sc₁ st₁ sg₁ gCs gCw pel pvRem income -
        netBillingBurden ec sc₂ st₂ sg₂ gCs gCw pel pvRem income| ≤
      (|sc₁ - sc₂| + |st₁ - st₂|) * |pel - pvRem| / income := by
  rw [abs_netBillingBurden_sub_eq hTot hInc]
  refine div_le_div_of_nonneg_right ?_ hInc.le
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hSg : sg₁ - sg₂ = -((sc₁ - sc₂) + (st₁ - st₂)) := by linarith
  rw [hSg, abs_neg]
  exact abs_add_le (sc₁ - sc₂) (st₁ - st₂)

/-- Concrete positive binary witness: when a battery is deployed (`deltaBatt = 1`, `beta = 1 / 2`,
`dRts = 4 ≤ 5`, `capBatt = 2`), `IsBatteryCapLinearized` holds, annualized battery cost is strictly
positive at `r = 3%` and `lifeBatt = 5`, and shifting `1200` kWh from grid export to storage
strictly lowers net-billing energy burden under `pvRem = 0.6 * pel`. -/
theorem exists_batteryCapLinearized_binary_witness :
    ∃ (icBatt beta rtsMax dRts capBatt r ec sc st sg gCs gCw pel pvRem income : ℝ)
      (lifeBatt : ℕ),
      Optimization.IsBinary 1 ∧
      IsBatteryCapLinearized beta rtsMax dRts 1 capBatt ∧
      capBatt = 1 * beta * dRts ∧
      0 < batteryCostLinear icBatt capBatt r lifeBatt ∧
      pvRem < pel ∧
      0 < income ∧
      netBillingBurden ec sc st sg gCs gCw pel pvRem income <
        netBillingBurden ec sc 0 (st + sg) gCs gCw pel pvRem income := by
  refine ⟨1200, 1 / 2, 5, 4, 2, 3 / 100, 2200, 2100, 1200, 1500, 0, 0,
    15 / 100, 9 / 100, 30000, 5, Optimization.isBinary_one, ?_, by norm_num, ?_,
    by norm_num, by norm_num, ?_⟩
  · rw [isBatteryCapLinearized_iff]
    norm_num
  · exact batteryCostLinear_pos (by norm_num) (by norm_num) (by norm_num) (by decide)
  · simpa using netBillingBurden_lt_of_storage_shift
      (ec := 2200) (sc := 2100) (st := 0) (sg := 1200 + 1500) (gCs := 0) (gCw := 0)
      (pel := 15 / 100) (pvRem := 9 / 100) (income := 30000) (delta := 1200)
      (by norm_num) (by norm_num) (by norm_num)

end EnergyBurden

end Papers.arxiv_2408_07288
