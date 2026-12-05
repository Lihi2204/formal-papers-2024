module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eléa Prat, Richard M. Lusby, Juan Miguel
   Morales, Salvador Pineda, Pierre Pinson, "How long is long enough? Finite-horizon
   approximation of energy storage scheduling problems", arXiv:2411.17463,
   https://arxiv.org/abs/2411.17463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.EnergyStorage.Basic
public import PaperLib.Optimization.Control.EnergyStorage.Reachability
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.SetNotation
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2411_17463.Defs

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2411_17463.ForecastHorizon

/-!
# Analytical Necessary Condition, Lower Bound, and Minimum Forecast Horizon Algorithm

Formalizes the price-independent necessary condition for forecast horizons, the analytical lower
bound `T^{\mathrm{min}}` on the minimum forecast horizon, exact `T^{\mathrm{min}}` evaluations on
the four benchmark storage systems at `H = 24`, the multiplicity-aware state gap `min_gap`, the
iterative minimum forecast horizon search algorithm, and a joint intended-domain non-vacuity
verification for Prat, Lusby, Morales, Pineda, and Pinson (`arXiv:2411.17463`) under standard Lean
axioms.

## Main declarations

- **Analytical necessary condition**:
  `Papers.arxiv_2411_17463.necessaryCondVal_nonpos_of_equal_state`,
  `Papers.arxiv_2411_17463.prop1_necessary_cond`,
  `Papers.arxiv_2411_17463.not_isForecastHorizon_of_necessaryCondVal_pos`.
- **Analytical lower bound `tMin` and benchmark evaluations**:
  `Papers.arxiv_2411_17463.necessaryCondVal_antitone`,
  `Papers.arxiv_2411_17463.exists_necessaryCondVal_nonpos`,
  `Papers.arxiv_2411_17463.tMin`,
  `Papers.arxiv_2411_17463.tMin_le_of_isForecastHorizon`,
  `Papers.arxiv_2411_17463.tMin_fastStorageDevice`,
  `Papers.arxiv_2411_17463.tMin_fastStorageLowEffDevice`,
  `Papers.arxiv_2411_17463.tMin_slowStorageDevice`,
  `Papers.arxiv_2411_17463.tMin_slowStorageLeakageDevice`.
- **Multiplicity-aware state gap and minimum forecast horizon search**:
  `Papers.arxiv_2411_17463.isCompact_fixedEndOptSet`,
  `Papers.arxiv_2411_17463.horizonGap`,
  `Papers.arxiv_2411_17463.horizonGap_eq_zero_iff`,
  `Papers.arxiv_2411_17463.algSearchFrom`,
  `Papers.arxiv_2411_17463.algMinForecastHorizon`,
  `Papers.arxiv_2411_17463.algMinForecastHorizon_correct`,
  `Papers.arxiv_2411_17463.algMinForecastHorizon_complete`,
  `Papers.arxiv_2411_17463.joint_nonvacuity_slowStorageLeakage`.

## Source correspondence

- `sections/3-prop.tex` (`prop1`, `eq:cond2` at L88--103;
  `sec:algo`, `alg` at L104--137).
- `sections/4-app.tex` (`tab:data_stg`, `fig:res_fcst` at L4--64).
- `sections/appendix.tex` (`app:proof2` at L397--516).
-/

public section

namespace Papers.arxiv_2411_17463

open EnergyStorage

/-! ### Algebraic geometric-sum helpers -/

private lemma sum_Ico_pow_add (r : ℝ) (H K : ℕ) :
    ∑ t ∈ Finset.Ico K (H + K), r ^ t = r ^ K * ∑ t ∈ Finset.range H, r ^ t := by
  rw [Finset.sum_Ico_eq_sum_range, show H + K - K = H by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [pow_add]

private lemma sum_range_pow_add_comm (r : ℝ) (H K : ℕ) :
    ∑ t ∈ Finset.range (H + K), r ^ t =
      (∑ t ∈ Finset.range K, r ^ t) + r ^ K * ∑ t ∈ Finset.range H, r ^ t := by
  rw [Nat.add_comm H K, Finset.sum_range_add, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [pow_add]

private lemma one_le_sum_range_pow {r : ℝ} (hr : 0 ≤ r) {H : ℕ} (hH : 1 ≤ H) :
    1 ≤ ∑ t ∈ Finset.range H, r ^ t := by
  have hmem : 0 ∈ Finset.range H := Finset.mem_range.mpr hH
  calc (1 : ℝ) = r ^ 0 := (pow_zero r).symm
    _ ≤ ∑ t ∈ Finset.range H, r ^ t :=
      Finset.single_le_sum (fun t _ ↦ pow_nonneg hr t) hmem

/-! ### Price-independent necessary condition for forecast horizons -/

/-- Pure state-reachability necessary condition: if two feasible schedules over `T ≥ H ≥ 1` attain
`minReachable dev T` and `maxReachable dev T` at step `T` while sharing the same stored energy
state at step `H`, then `necessaryCondVal dev H T ≤ 0`. -/
theorem necessaryCondVal_nonpos_of_equal_state {dev : Device} (hdev : dev.Valid)
    {H T : ℕ} (hH : 1 ≤ H) (hHT : H ≤ T) {xLow xHigh : Schedule T}
    (hxLow : IsFeasible dev T xLow) (hxHigh : IsFeasible dev T xHigh)
    (hLow_end : xLow.state (Fin.last T) = minReachable dev T)
    (hHigh_end : xHigh.state (Fin.last T) = maxReachable dev T)
    (heq : xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩ = xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩) :
    necessaryCondVal dev H T ≤ 0 := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hHT
  let idxH : Fin (H + K + 1) := ⟨H, Nat.lt_succ_of_le (Nat.le_add_right H K)⟩
  have hidx : (⟨H, Nat.lt_succ_of_le hHT⟩ : Fin (H + K + 1)) = idxH := rfl
  set S : ℝ := xLow.state idxH
  have hHigh_S : xHigh.state idxH = S := heq.symm.trans (congrArg xLow.state hidx)
  have hxLow_from : IsFeasibleFrom dev dev.sInit (H + K) xLow := (isFeasible_def _ _ _).mp hxLow
  have hxHigh_from : IsFeasibleFrom dev dev.sInit (H + K) xHigh := (isFeasible_def _ _ _).mp hxHigh
  have hsMin_S : dev.sMin ≤ S := hxLow_from.sMin_le_state_all hdev.sMin_le_sInit idxH
  have hsMax_S : S ≤ dev.sMax := hxLow_from.state_le_sMax_all hdev.sInit_le_sMax idxH
  -- Suffix reachability from `S` over `[H, H + K]`.
  have hxLow_suf : IsFeasibleFrom dev S K (xLow.suffix H K) := hxLow_from.suffix
  have hxHigh_suf : IsFeasibleFrom dev S K (xHigh.suffix H K) := hHigh_S ▸ hxHigh_from.suffix
  have hsuf_low_le : minReachableFrom dev S K ≤ minReachable dev (H + K) := by
    have h1 := minReachableFrom_le_state hdev hsMin_S hxLow_suf K le_rfl
    have h2 : (xLow.suffix H K).state ⟨K, Nat.lt_succ_of_le le_rfl⟩ =
        xLow.state (Fin.last (H + K)) := by
      simp [Fin.last]
    exact h1.trans_eq (h2.trans hLow_end)
  have hsuf_high_ge : maxReachable dev (H + K) ≤ maxReachableFrom dev S K := by
    have h1 := state_le_maxReachableFrom hdev hsMax_S hxHigh_suf K le_rfl
    have h2 : (xHigh.suffix H K).state ⟨K, Nat.lt_succ_of_le le_rfl⟩ =
        xHigh.state (Fin.last (H + K)) := by
      simp [Fin.last]
    exact (hHigh_end.symm.trans h2.symm).trans_le h1
  set sumK : ℝ := ∑ t ∈ Finset.range K, dev.rho ^ t
  set sumH : ℝ := ∑ t ∈ Finset.range H, dev.rho ^ t
  set aC : ℝ := dev.dt * dev.etaCharge * dev.pChargeMax
  set aD : ℝ := (dev.dt / dev.etaDischarge) * dev.pDischargeMax
  have hproof6 : dev.rho ^ K * S - aD * sumK ≤ minReachable dev (H + K) := by
    rw [minReachableFrom_def] at hsuf_low_le
    have h := (le_max_right _ _).trans hsuf_low_le
    have hring : dev.dt * sumK * (1 / dev.etaDischarge) * dev.pDischargeMax = aD * sumK := by
      simp only [aD]; ring
    linarith
  have hproof7 : maxReachable dev (H + K) ≤ dev.rho ^ K * S + aC * sumK := by
    rw [maxReachableFrom_def] at hsuf_high_ge
    have h := hsuf_high_ge.trans (min_le_right _ _)
    have hring : dev.dt * sumK * dev.etaCharge * dev.pChargeMax = aC * sumK := by
      simp only [aC]; ring
    linarith
  have hmin_eq : minReachable dev (H + K) =
      max dev.sMin (dev.rho ^ (H + K) * dev.sInit - aD * (sumK + dev.rho ^ K * sumH)) := by
    rw [minReachable_def, minReachableFrom_def, sum_range_pow_add_comm]
    congr 1
    simp only [aD]; ring
  have hmax_eq : maxReachable dev (H + K) =
      min dev.sMax (dev.rho ^ (H + K) * dev.sInit + aC * (sumK + dev.rho ^ K * sumH)) := by
    rw [maxReachable_def, maxReachableFrom_def, sum_range_pow_add_comm]
    congr 1
    simp only [aC]; ring
  rw [necessaryCondVal_def, Nat.add_sub_cancel_left, sum_Ico_pow_add]
  change min (dev.sMax - dev.sMin - sumK * (aC + aD))
    (min (dev.rho ^ (H + K) * dev.sInit - dev.sMin + aC * (dev.rho ^ K * sumH) - aD * sumK)
      (dev.sMax - dev.rho ^ (H + K) * dev.sInit - aC * sumK + aD * (dev.rho ^ K * sumH))) ≤ 0
  rw [hmin_eq] at hproof6
  rw [hmax_eq] at hproof7
  rcases max_choice dev.sMin
      (dev.rho ^ (H + K) * dev.sInit - aD * (sumK + dev.rho ^ K * sumH)) with hmin | hmin <;>
    rcases min_choice dev.sMax
      (dev.rho ^ (H + K) * dev.sInit + aC * (sumK + dev.rho ^ K * sumH)) with hmax | hmax
  · -- Case 1: `minReachable = sMin` and `maxReachable = sMax`.
    rw [hmin] at hproof6
    rw [hmax] at hproof7
    exact (min_le_left _ _).trans (by linarith)
  · -- Case 2: `minReachable = sMin` and `maxReachable` is power-limited.
    rw [hmin] at hproof6
    rw [hmax] at hproof7
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  · -- Case 3: `minReachable` is power-limited and `maxReachable = sMax`.
    rw [hmin] at hproof6
    rw [hmax] at hproof7
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  · -- Case 4: both endpoints are power-limited, impossible for `H ≥ 1`.
    rw [hmin] at hproof6
    rw [hmax] at hproof7
    have haC_pos : 0 < aC :=
      mul_pos (mul_pos hdev.dt_pos hdev.etaCharge_pos) hdev.pChargeMax_pos
    have haD_pos : 0 < aD :=
      mul_pos (div_pos hdev.dt_pos hdev.etaDischarge_pos) hdev.pDischargeMax_pos
    have hsumH_pos : 0 < sumH :=
      lt_of_lt_of_le zero_lt_one (one_le_sum_range_pow hdev.rho_pos.le hH)
    have hrK_pos : 0 < dev.rho ^ K := pow_pos hdev.rho_pos K
    have hpos : 0 < (aC + aD) * (dev.rho ^ K * sumH) :=
      mul_pos (add_pos haC_pos haD_pos) (mul_pos hrK_pos hsumH_pos)
    linarith

/-- Necessary condition for forecast horizons: under steady-state bound reachability, any forecast
horizon `T ≥ H ≥ 1` satisfies `necessaryCondVal dev H T ≤ 0`. -/
theorem prop1_necessary_cond {dev : Device} (hdev : dev.Valid) {H T : ℕ} (hH : 1 ≤ H)
    (hHT : H ≤ T) {priceHat : Fin T → ℝ}
    (hreach_ub : dev.rho = 1 ∨
      (1 - dev.rho) * dev.sMax < dev.dt * dev.etaCharge * dev.pChargeMax)
    (hreach_lb : dev.rho = 1 ∨
      -(1 - dev.rho) * dev.sMin < (dev.dt / dev.etaDischarge) * dev.pDischargeMax)
    (hfh : IsForecastHorizon dev H T hHT priceHat) :
    necessaryCondVal dev H T ≤ 0 := by
  obtain ⟨xLow, hxLow, xHigh, hxHigh, heq⟩ :=
    theorem1_converse hdev hHT hreach_ub hreach_lb hfh
  rw [mem_minEndOptSet_iff, mem_fixedEndOptSet_iff] at hxLow
  rw [mem_maxEndOptSet_iff, mem_fixedEndOptSet_iff] at hxHigh
  exact necessaryCondVal_nonpos_of_equal_state hdev hH hHT hxLow.1 hxHigh.1 hxLow.2.1 hxHigh.2.1
    heq

/-- Contrapositive screening criterion: if `0 < necessaryCondVal dev H T` (with `1 ≤ H ≤ T` and
steady-state bound reachability), then `T` is not a forecast horizon for any forecast `priceHat`.
-/
theorem not_isForecastHorizon_of_necessaryCondVal_pos {dev : Device} (hdev : dev.Valid)
    {H T : ℕ} (hH : 1 ≤ H) (hHT : H ≤ T) (priceHat : Fin T → ℝ)
    (hreach_ub : dev.rho = 1 ∨
      (1 - dev.rho) * dev.sMax < dev.dt * dev.etaCharge * dev.pChargeMax)
    (hreach_lb : dev.rho = 1 ∨
      -(1 - dev.rho) * dev.sMin < (dev.dt / dev.etaDischarge) * dev.pDischargeMax)
    (hpos : 0 < necessaryCondVal dev H T) :
    ¬ IsForecastHorizon dev H T hHT priceHat :=
  fun hfh ↦ not_le_of_gt hpos (prop1_necessary_cond hdev hH hHT hreach_ub hreach_lb hfh)

/-! ### Monotonicity, existence, and lower bound `tMin` -/

/-- Under steady-state bound maintainability, `necessaryCondVal dev H` is antitone (monotone
nonincreasing) on planning horizons `T ≥ H`. -/
theorem necessaryCondVal_antitone {dev : Device} (hdev : dev.Valid) {H T₁ T₂ : ℕ}
    (hub : (1 - dev.rho) * dev.sMax ≤ dev.dt * dev.etaCharge * dev.pChargeMax)
    (hlb : -(1 - dev.rho) * dev.sMin ≤ (dev.dt / dev.etaDischarge) * dev.pDischargeMax)
    (hHT₁ : H ≤ T₁) (hT₁₂ : T₁ ≤ T₂) :
    necessaryCondVal dev H T₂ ≤ necessaryCondVal dev H T₁ := by
  induction T₂, hT₁₂ using Nat.le_induction with
  | base => exact le_rfl
  | succ T hT₁T ih =>
    refine le_trans ?_ ih
    obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le (hHT₁.trans hT₁T)
    set r : ℝ := dev.rho
    set sumK : ℝ := ∑ t ∈ Finset.range K, r ^ t
    set sumH : ℝ := ∑ t ∈ Finset.range H, r ^ t
    set aC : ℝ := dev.dt * dev.etaCharge * dev.pChargeMax
    set aD : ℝ := (dev.dt / dev.etaDischarge) * dev.pDischargeMax
    have hr_nonneg : 0 ≤ r := hdev.rho_pos.le
    have hr1_nonneg : 0 ≤ 1 - r := sub_nonneg.mpr hdev.rho_le_one
    have hsumH_nonneg : 0 ≤ sumH := Finset.sum_nonneg fun t _ ↦ pow_nonneg hr_nonneg t
    have hrK_nonneg : 0 ≤ r ^ K := pow_nonneg hr_nonneg K
    have haC_pos : 0 < aC :=
      mul_pos (mul_pos hdev.dt_pos hdev.etaCharge_pos) hdev.pChargeMax_pos
    have haD_pos : 0 < aD :=
      mul_pos (div_pos hdev.dt_pos hdev.etaDischarge_pos) hdev.pDischargeMax_pos
    have hgeomH : sumH * (1 - r) = 1 - r ^ H := geom_sum_mul_neg r H
    -- Upper bound `r ^ H * sInit - aD * sumH ≤ sMax` and lower bound `sMin ≤ r ^ H * sInit + ...`
    have hsMin_step : dev.sMin ≤ r ^ H * dev.sInit + aC * sumH := by
      have h1 : (1 - r ^ H) * dev.sMin ≤ aC * sumH := by
        have hm' := mul_le_mul_of_nonneg_right hdev.sMin_maintainable hsumH_nonneg
        linarith [show (1 - r) * dev.sMin * sumH = (sumH * (1 - r)) * dev.sMin by ring,
          congrArg (· * dev.sMin) hgeomH]
      have h2 : r ^ H * dev.sMin ≤ r ^ H * dev.sInit :=
        mul_le_mul_of_nonneg_left hdev.sMin_le_sInit (pow_nonneg hr_nonneg H)
      linarith
    have hsMax_step : r ^ H * dev.sInit - aD * sumH ≤ dev.sMax := by
      have hm : -aD ≤ (1 - r) * dev.sMax := by linarith [hdev.sMax_maintainable]
      have h1 : -aD * sumH ≤ (1 - r ^ H) * dev.sMax := by
        have hm' := mul_le_mul_of_nonneg_right hm hsumH_nonneg
        linarith [show (1 - r) * dev.sMax * sumH = (sumH * (1 - r)) * dev.sMax by ring,
          congrArg (· * dev.sMax) hgeomH]
      have h2 : r ^ H * dev.sInit ≤ r ^ H * dev.sMax :=
        mul_le_mul_of_nonneg_left hdev.sInit_le_sMax (pow_nonneg hr_nonneg H)
      linarith
    have hdiff2 : (r - 1) * (r ^ H * dev.sInit + aC * sumH) - aD ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left hsMin_step hr1_nonneg
      linarith
    have hdiff3 : (1 - r) * (r ^ H * dev.sInit - aD * sumH) - aC ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left hsMax_step hr1_nonneg
      linarith
    have hsub1 : H + K + 1 - H = K + 1 := by omega
    rw [necessaryCondVal_def, necessaryCondVal_def, Nat.add_sub_cancel_left, hsub1,
      show H + K + 1 = H + (K + 1) by omega, sum_Ico_pow_add r H K, sum_Ico_pow_add r H (K + 1),
      Finset.sum_range_succ]
    change min (dev.sMax - dev.sMin - (sumK + r ^ K) * (aC + aD))
        (min (r ^ (H + (K + 1)) * dev.sInit - dev.sMin +
            aC * (r ^ (K + 1) * sumH) - aD * (sumK + r ^ K))
          (dev.sMax - r ^ (H + (K + 1)) * dev.sInit -
            aC * (sumK + r ^ K) + aD * (r ^ (K + 1) * sumH))) ≤
      min (dev.sMax - dev.sMin - sumK * (aC + aD))
        (min (r ^ (H + K) * dev.sInit - dev.sMin + aC * (r ^ K * sumH) - aD * sumK)
          (dev.sMax - r ^ (H + K) * dev.sInit - aC * sumK + aD * (r ^ K * sumH)))
    refine min_le_min ?_ (min_le_min ?_ ?_)
    · have hnn : 0 ≤ r ^ K * (aC + aD) := mul_nonneg hrK_nonneg (add_pos haC_pos haD_pos).le
      linarith
    · have hnp : r ^ K * ((r - 1) * (r ^ H * dev.sInit + aC * sumH) - aD) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hrK_nonneg hdiff2
      have hpow1 : r ^ (H + (K + 1)) = r * r ^ (H + K) := by rw [← add_assoc, pow_succ']
      have hpow2 : r ^ (K + 1) = r * r ^ K := pow_succ' r K
      have hpow3 : r ^ (H + K) = r ^ K * r ^ H := by rw [pow_add, mul_comm]
      rw [hpow1, hpow2, hpow3]
      linarith
    · have hnp : r ^ K * ((1 - r) * (r ^ H * dev.sInit - aD * sumH) - aC) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hrK_nonneg hdiff3
      have hpow1 : r ^ (H + (K + 1)) = r * r ^ (H + K) := by rw [← add_assoc, pow_succ']
      have hpow2 : r ^ (K + 1) = r * r ^ K := pow_succ' r K
      have hpow3 : r ^ (H + K) = r ^ K * r ^ H := by rw [pow_add, mul_comm]
      rw [hpow1, hpow2, hpow3]
      linarith

/-- Existence of a finite planning horizon satisfying the analytical necessary condition whenever
either `dev.rho = 1` or at least one storage bound is strictly reachable in steady state. -/
theorem exists_necessaryCondVal_nonpos {dev : Device} (hdev : dev.Valid) (H : ℕ)
    (hreach : dev.rho = 1 ∨
      -(1 - dev.rho) * dev.sMin < (dev.dt / dev.etaDischarge) * dev.pDischargeMax ∨
      (1 - dev.rho) * dev.sMax < dev.dt * dev.etaCharge * dev.pChargeMax) :
    ∃ T : ℕ, H ≤ T ∧ necessaryCondVal dev H T ≤ 0 := by
  set aC : ℝ := dev.dt * dev.etaCharge * dev.pChargeMax
  set aD : ℝ := (dev.dt / dev.etaDischarge) * dev.pDischargeMax
  have haC_pos : 0 < aC :=
    mul_pos (mul_pos hdev.dt_pos hdev.etaCharge_pos) hdev.pChargeMax_pos
  have haD_pos : 0 < aD :=
    mul_pos (div_pos hdev.dt_pos hdev.etaDischarge_pos) hdev.pDischargeMax_pos
  by_cases hr1 : dev.rho = 1
  · obtain ⟨K, hK⟩ := exists_nat_gt ((dev.sMax - dev.sMin) / (aC + aD))
    refine ⟨H + K, Nat.le_add_right H K, ?_⟩
    rw [necessaryCondVal_def, Nat.add_sub_cancel_left, hr1]
    have hsum : (∑ t ∈ Finset.range K, (1 : ℝ) ^ t) = (K : ℝ) := by simp
    rw [hsum]
    refine (min_le_left _ _).trans ?_
    have hpos : 0 < aC + aD := add_pos haC_pos haD_pos
    have hmul : dev.sMax - dev.sMin < (K : ℝ) * (aC + aD) := (div_lt_iff₀ hpos).mp hK
    change dev.sMax - dev.sMin - (K : ℝ) * (aC + aD) ≤ 0
    linarith
  · have hr_lt : dev.rho < 1 := lt_of_le_of_ne hdev.rho_le_one hr1
    have h1mr_pos : 0 < 1 - dev.rho := sub_pos.mpr hr_lt
    have htend : Filter.Tendsto (fun K : ℕ ↦ dev.rho ^ K) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hdev.rho_pos.le hr_lt
    set sumH : ℝ := ∑ t ∈ Finset.range H, dev.rho ^ t
    rcases hreach with h | hlb | hub
    · exact absurd h hr1
    · -- Term 2 becomes negative for large `K`.
      have hδ : 0 < aD / (1 - dev.rho) + dev.sMin := by
        have hlt : -dev.sMin < aD / (1 - dev.rho) := by
          rw [lt_div_iff₀ h1mr_pos]
          linarith
        linarith
      let M : ℝ := dev.rho ^ H * dev.sInit + aC * sumH + aD / (1 - dev.rho)
      have htendM : Filter.Tendsto (fun K : ℕ ↦ dev.rho ^ K * M) Filter.atTop (nhds 0) := by
        simpa using htend.mul_const M
      obtain ⟨K, hK⟩ := (htendM.eventually (gt_mem_nhds hδ)).exists
      refine ⟨H + K, Nat.le_add_right H K, ?_⟩
      rw [necessaryCondVal_def, Nat.add_sub_cancel_left, sum_Ico_pow_add]
      refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      have hgeom : ∑ t ∈ Finset.range K, dev.rho ^ t = (1 - dev.rho ^ K) / (1 - dev.rho) := by
        rw [geom_sum_eq hr1]
        have hne : dev.rho - 1 ≠ 0 := sub_ne_zero.mpr hr1
        have hne' : 1 - dev.rho ≠ 0 := h1mr_pos.ne'
        field_simp
        ring
      rw [hgeom, pow_add]
      change dev.rho ^ H * dev.rho ^ K * dev.sInit - dev.sMin +
        aC * (dev.rho ^ K * sumH) - aD * ((1 - dev.rho ^ K) / (1 - dev.rho)) ≤ 0
      have hid : dev.rho ^ H * dev.rho ^ K * dev.sInit - dev.sMin +
          aC * (dev.rho ^ K * sumH) - aD * ((1 - dev.rho ^ K) / (1 - dev.rho)) =
          dev.rho ^ K * M - (aD / (1 - dev.rho) + dev.sMin) := by
        simp only [M]
        have hne' : 1 - dev.rho ≠ 0 := h1mr_pos.ne'
        field_simp
        ring
      linarith
    · -- Term 3 becomes negative for large `K`.
      have hδ : 0 < aC / (1 - dev.rho) - dev.sMax := by
        have hlt : dev.sMax < aC / (1 - dev.rho) := (lt_div_iff₀ h1mr_pos).mpr (by linarith)
        linarith
      let M : ℝ := -dev.rho ^ H * dev.sInit + aD * sumH + aC / (1 - dev.rho)
      have htendM : Filter.Tendsto (fun K : ℕ ↦ dev.rho ^ K * M) Filter.atTop (nhds 0) := by
        simpa using htend.mul_const M
      obtain ⟨K, hK⟩ := (htendM.eventually (gt_mem_nhds hδ)).exists
      refine ⟨H + K, Nat.le_add_right H K, ?_⟩
      rw [necessaryCondVal_def, Nat.add_sub_cancel_left, sum_Ico_pow_add]
      refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      have hgeom : ∑ t ∈ Finset.range K, dev.rho ^ t = (1 - dev.rho ^ K) / (1 - dev.rho) := by
        rw [geom_sum_eq hr1]
        have hne : dev.rho - 1 ≠ 0 := sub_ne_zero.mpr hr1
        have hne' : 1 - dev.rho ≠ 0 := h1mr_pos.ne'
        field_simp
        ring
      rw [hgeom, pow_add]
      change dev.sMax - dev.rho ^ H * dev.rho ^ K * dev.sInit -
        aC * ((1 - dev.rho ^ K) / (1 - dev.rho)) + aD * (dev.rho ^ K * sumH) ≤ 0
      have hid : dev.sMax - dev.rho ^ H * dev.rho ^ K * dev.sInit -
          aC * ((1 - dev.rho ^ K) / (1 - dev.rho)) + aD * (dev.rho ^ K * sumH) =
          dev.rho ^ K * M - (aC / (1 - dev.rho) - dev.sMax) := by
        simp only [M]
        have hne' : 1 - dev.rho ≠ 0 := h1mr_pos.ne'
        field_simp
        ring
      linarith

/-- Analytical lower bound `T^{\mathrm{min}}` on the minimum forecast horizon: the smallest
planning horizon `T ≥ H` satisfying `necessaryCondVal dev H T ≤ 0`, defaulting to `H` when no such
horizon exists. -/
noncomputable def tMin (dev : Device) (H : ℕ) : ℕ :=
  max H (sInf {T : ℕ | H ≤ T ∧ necessaryCondVal dev H T ≤ 0})

/-- Definitional equation unfolding `tMin`. -/
theorem tMin_def (dev : Device) (H : ℕ) :
    tMin dev H = max H (sInf {T : ℕ | H ≤ T ∧ necessaryCondVal dev H T ≤ 0}) := by
  rfl

/-- The analytical lower bound `tMin dev H` is always at least the decision horizon `H`. -/
theorem le_tMin (dev : Device) (H : ℕ) : H ≤ tMin dev H :=
  le_max_left H _

/-- Whenever some planning horizon `T ≥ H` satisfies `necessaryCondVal dev H T ≤ 0`, `tMin dev H`
satisfies `necessaryCondVal dev H (tMin dev H) ≤ 0`. -/
theorem necessaryCondVal_tMin_nonpos {dev : Device} {H : ℕ}
    (hex : ∃ T : ℕ, H ≤ T ∧ necessaryCondVal dev H T ≤ 0) :
    necessaryCondVal dev H (tMin dev H) ≤ 0 := by
  have hmem : sInf {T : ℕ | H ≤ T ∧ necessaryCondVal dev H T ≤ 0} ∈
      {T : ℕ | H ≤ T ∧ necessaryCondVal dev H T ≤ 0} := Nat.sInf_mem hex
  rw [tMin_def, max_eq_right hmem.1]
  exact hmem.2

/-- Minimality of `tMin`: any `T ≥ H` satisfying `necessaryCondVal dev H T ≤ 0` satisfies
`tMin dev H ≤ T`. -/
theorem tMin_le_of_necessaryCondVal_nonpos {dev : Device} {H T : ℕ} (hHT : H ≤ T)
    (hcond : necessaryCondVal dev H T ≤ 0) : tMin dev H ≤ T := by
  rw [tMin_def]
  exact max_le hHT (Nat.sInf_le ⟨hHT, hcond⟩)

/-- Every planning horizon `T` with `H ≤ T < tMin dev H` violates the analytical necessary
condition (`0 < necessaryCondVal dev H T`). -/
theorem lt_tMin_necessaryCondVal_pos {dev : Device} {H T : ℕ} (hHT : H ≤ T)
    (hlt : T < tMin dev H) : 0 < necessaryCondVal dev H T := by
  by_contra hle
  push Not at hle
  exact not_le_of_gt hlt (tMin_le_of_necessaryCondVal_nonpos hHT hle)

/-- Under steady-state bound reachability and `1 ≤ H`, `tMin dev H` is a price-independent lower
bound on every forecast horizon `T ≥ H`. -/
theorem tMin_le_of_isForecastHorizon {dev : Device} (hdev : dev.Valid) {H T : ℕ}
    (hH : 1 ≤ H) (hHT : H ≤ T) {priceHat : Fin T → ℝ}
    (hreach_ub : dev.rho = 1 ∨
      (1 - dev.rho) * dev.sMax < dev.dt * dev.etaCharge * dev.pChargeMax)
    (hreach_lb : dev.rho = 1 ∨
      -(1 - dev.rho) * dev.sMin < (dev.dt / dev.etaDischarge) * dev.pDischargeMax)
    (hfh : IsForecastHorizon dev H T hHT priceHat) :
    tMin dev H ≤ T :=
  tMin_le_of_necessaryCondVal_nonpos hHT
    (prop1_necessary_cond hdev hH hHT hreach_ub hreach_lb hfh)

/-! ### Exact `tMin` evaluations on the four benchmark storage devices (`H = 24`) -/

private lemma tMin_eq_of_antitone_threshold {dev : Device} (hdev : dev.Valid) {H T : ℕ}
    (hub : (1 - dev.rho) * dev.sMax ≤ dev.dt * dev.etaCharge * dev.pChargeMax)
    (hlb : -(1 - dev.rho) * dev.sMin ≤ (dev.dt / dev.etaDischarge) * dev.pDischargeMax)
    (hHT : H < T) (hpos : 0 < necessaryCondVal dev H (T - 1))
    (hnonpos : necessaryCondVal dev H T ≤ 0) :
    tMin dev H = T := by
  refine le_antisymm (tMin_le_of_necessaryCondVal_nonpos hHT.le hnonpos) ?_
  by_contra hlt
  push Not at hlt
  have hle_pred : tMin dev H ≤ T - 1 := by omega
  have hanti := necessaryCondVal_antitone hdev hub hlb (le_tMin dev H) hle_pred
  have htmin_nonpos := necessaryCondVal_tMin_nonpos ⟨T, hHT.le, hnonpos⟩
  linarith

private lemma necessaryCondVal_rho_eq_one {dev : Device} (hr : dev.rho = 1) {H T : ℕ}
    (hHT : H ≤ T) :
    necessaryCondVal dev H T = min
      (dev.sMax - dev.sMin - ((T - H : ℕ) : ℝ) *
        (dev.dt * dev.etaCharge * dev.pChargeMax + (dev.dt / dev.etaDischarge) * dev.pDischargeMax))
      (min
        (dev.sInit - dev.sMin +
          dev.dt * dev.etaCharge * dev.pChargeMax * (H : ℝ) -
          (dev.dt / dev.etaDischarge) * dev.pDischargeMax * ((T - H : ℕ) : ℝ))
        (dev.sMax - dev.sInit -
          dev.dt * dev.etaCharge * dev.pChargeMax * ((T - H : ℕ) : ℝ) +
          (dev.dt / dev.etaDischarge) * dev.pDischargeMax * (H : ℝ))) := by
  rw [necessaryCondVal_def, hr]
  have hcard : Finset.Ico (T - H) T = Finset.Ico (T - H) (H + (T - H)) := by
    rw [Nat.add_sub_of_le hHT]
  rw [hcard, sum_Ico_pow_add]
  simp

/-- Closed-form analytical lower bound `tMin fastStorageDevice 24 = 29` hours for the fast storage
benchmark device with a 24-hour decision horizon. -/
theorem tMin_fastStorageDevice : tMin fastStorageDevice 24 = 29 := by
  refine tMin_eq_of_antitone_threshold table1Devices_valid.1
    (by rw [fastStorageDevice_def]; norm_num)
    (by rw [fastStorageDevice_def]; norm_num) (by omega) ?_ ?_
  · rw [show (29 - 1 : ℕ) = 28 by omega,
      necessaryCondVal_rho_eq_one (by rw [fastStorageDevice_def]) (by omega),
      fastStorageDevice_def]
    norm_num
  · rw [necessaryCondVal_rho_eq_one (by rw [fastStorageDevice_def]) (by omega),
      fastStorageDevice_def]
    norm_num

/-- Closed-form analytical lower bound `tMin fastStorageLowEffDevice 24 = 29` hours for the
low-efficiency fast storage benchmark device with a 24-hour decision horizon. -/
theorem tMin_fastStorageLowEffDevice : tMin fastStorageLowEffDevice 24 = 29 := by
  refine tMin_eq_of_antitone_threshold table1Devices_valid.2.1
    (by rw [fastStorageLowEffDevice_def]; norm_num)
    (by rw [fastStorageLowEffDevice_def]; norm_num) (by omega) ?_ ?_
  · rw [show (29 - 1 : ℕ) = 28 by omega,
      necessaryCondVal_rho_eq_one (by rw [fastStorageLowEffDevice_def]) (by omega),
      fastStorageLowEffDevice_def]
    norm_num
  · rw [necessaryCondVal_rho_eq_one (by rw [fastStorageLowEffDevice_def]) (by omega),
      fastStorageLowEffDevice_def]
    norm_num

/-- Closed-form analytical lower bound `tMin slowStorageDevice 24 = 49` hours for the slow storage
benchmark device with a 24-hour decision horizon. -/
theorem tMin_slowStorageDevice : tMin slowStorageDevice 24 = 49 := by
  refine tMin_eq_of_antitone_threshold table1Devices_valid.2.2.1
    (by rw [slowStorageDevice_def]; norm_num)
    (by rw [slowStorageDevice_def]; norm_num) (by omega) ?_ ?_
  · rw [show (49 - 1 : ℕ) = 48 by omega,
      necessaryCondVal_rho_eq_one (by rw [slowStorageDevice_def]) (by omega),
      slowStorageDevice_def]
    norm_num
  · rw [necessaryCondVal_rho_eq_one (by rw [slowStorageDevice_def]) (by omega),
      slowStorageDevice_def]
    norm_num

/-- Closed-form analytical lower bound `tMin slowStorageLeakageDevice 24 = 53` hours for the leaky
slow storage benchmark device with a 24-hour decision horizon. -/
theorem tMin_slowStorageLeakageDevice : tMin slowStorageLeakageDevice 24 = 53 := by
  have hr_ne : slowStorageLeakageDevice.rho ≠ 1 := by
    rw [slowStorageLeakageDevice_def]; norm_num
  refine tMin_eq_of_antitone_threshold table1Devices_valid.2.2.2
    (by rw [slowStorageLeakageDevice_def]; norm_num)
    (by rw [slowStorageLeakageDevice_def]; norm_num) (by omega) ?_ ?_
  · rw [show (53 - 1 : ℕ) = 52 by omega, necessaryCondVal_def,
      show (52 - 24 : ℕ) = 28 by omega,
      show Finset.Ico 28 52 = Finset.Ico 28 (24 + 28) by rfl,
      sum_Ico_pow_add, geom_sum_eq hr_ne 28, geom_sum_eq hr_ne 24,
      slowStorageLeakageDevice_def]
    norm_num
  · rw [necessaryCondVal_def, show (53 - 24 : ℕ) = 29 by omega,
      show Finset.Ico 29 53 = Finset.Ico 29 (24 + 29) by rfl,
      sum_Ico_pow_add, geom_sum_eq hr_ne 29, geom_sum_eq hr_ne 24,
      slowStorageLeakageDevice_def]
    norm_num

/-- A 48-hour planning horizon is never a forecast horizon for the slow storage benchmark device
with a 24-hour decision horizon, regardless of the price forecast. -/
theorem not_isForecastHorizon_slowStorage_48 (priceHat : Fin 48 → ℝ) :
    ¬ IsForecastHorizon slowStorageDevice 24 48 (by omega) priceHat := by
  intro hfh
  have hle := tMin_le_of_isForecastHorizon table1Devices_valid.2.2.1 (by omega) (by omega)
    (Or.inl (by rw [slowStorageDevice_def])) (Or.inl (by rw [slowStorageDevice_def])) hfh
  rw [tMin_slowStorageDevice] at hle
  omega

/-- A 48-hour planning horizon is never a forecast horizon for the leaky slow storage benchmark
device with a 24-hour decision horizon, regardless of the price forecast. -/
theorem not_isForecastHorizon_slowStorageLeakage_48 (priceHat : Fin 48 → ℝ) :
    ¬ IsForecastHorizon slowStorageLeakageDevice 24 48 (by omega) priceHat := by
  intro hfh
  have hle := tMin_le_of_isForecastHorizon table1Devices_valid.2.2.2 (by omega) (by omega)
    (Or.inr (by rw [slowStorageLeakageDevice_def]; norm_num))
    (Or.inr (by rw [slowStorageLeakageDevice_def]; norm_num)) hfh
  rw [tMin_slowStorageLeakageDevice] at hle
  omega

/-! ### Compactness of fixed-endpoint optimal sets and multiplicity-aware `horizonGap` -/

private lemma continuous_state_at {T : ℕ} (t : Fin (T + 1)) :
    Continuous (fun x : Schedule T ↦ x.state t) := by
  have hproj : Continuous (fun x : Schedule T ↦ (x.pCharge, x.pDischarge, x.state)) :=
    continuous_induced_dom
  exact (continuous_apply t).comp (continuous_snd.comp (continuous_snd.comp hproj))

/-- For any valid device and terminal state `sEnd`, `fixedEndOptSet dev T price sEnd` is compact.
-/
theorem isCompact_fixedEndOptSet {dev : Device} (hdev : dev.Valid) (T : ℕ) (price : Fin T → ℝ)
    (sEnd : ℝ) : IsCompact (fixedEndOptSet dev T price sEnd) := by
  by_cases hne : (fixedEndOptSet dev T price sEnd).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    rw [mem_fixedEndOptSet_iff] at hx₀
    rcases hx₀ with ⟨hx₀_feas, hx₀_end, hx₀_max⟩
    have hx₀_mem : IsFeasibleFrom dev dev.sInit T x₀ ∧ x₀.state (Fin.last T) = sEnd :=
      ⟨(isFeasible_def _ _ _).mp hx₀_feas, hx₀_end⟩
    set v : ℝ := objective dev T price x₀
    have heq : fixedEndOptSet dev T price sEnd =
        {y : Schedule T | IsFeasibleFrom dev dev.sInit T y ∧ y.state (Fin.last T) = sEnd} ∩
          {y : Schedule T | v ≤ objective dev T price y} := by
      ext x
      rw [mem_fixedEndOptSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        isFeasible_def]
      refine ⟨fun ⟨h1, h2, hmax⟩ ↦ ⟨⟨h1, h2⟩, hmax hx₀_mem⟩,
        fun ⟨⟨h1, h2⟩, hv⟩ ↦ ⟨h1, h2, fun y hy ↦ (hx₀_max hy).trans hv⟩⟩
    rw [heq]
    exact (isCompact_feasibleFromSet_fixedEnd hdev.etaCharge_pos hdev.etaDischarge_pos
      dev.sInit sEnd T).inter_right
      (isClosed_le continuous_const (continuous_objective dev T price))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isCompact_empty

/-- For any valid device, `minEndOptSet dev T price` is compact. -/
theorem isCompact_minEndOptSet {dev : Device} (hdev : dev.Valid) (T : ℕ) (price : Fin T → ℝ) :
    IsCompact (minEndOptSet dev T price) := by
  have heq : minEndOptSet dev T price = fixedEndOptSet dev T price (minReachable dev T) :=
    Set.ext fun _ ↦ mem_minEndOptSet_iff
  rw [heq]
  exact isCompact_fixedEndOptSet hdev T price (minReachable dev T)

/-- For any valid device, `maxEndOptSet dev T price` is compact. -/
theorem isCompact_maxEndOptSet {dev : Device} (hdev : dev.Valid) (T : ℕ) (price : Fin T → ℝ) :
    IsCompact (maxEndOptSet dev T price) := by
  have heq : maxEndOptSet dev T price = fixedEndOptSet dev T price (maxReachable dev T) :=
    Set.ext fun _ ↦ mem_maxEndOptSet_iff
  rw [heq]
  exact isCompact_fixedEndOptSet hdev T price (maxReachable dev T)

/-- Multiplicity-aware state gap at step `H ≤ T`: minimum absolute difference
`|xHigh.state H - xLow.state H|` over all optimal extreme-endpoint pairs
`(xLow, xHigh) ∈ minEndOptSet dev T priceHat ×ˢ maxEndOptSet dev T priceHat`. -/
noncomputable def horizonGap (dev : Device) (H T : ℕ) (hHT : H ≤ T) (priceHat : Fin T → ℝ) : ℝ :=
  sInf ((fun p : Schedule T × Schedule T ↦
    |p.2.state ⟨H, Nat.lt_succ_of_le hHT⟩ - p.1.state ⟨H, Nat.lt_succ_of_le hHT⟩|) ''
      (minEndOptSet dev T priceHat ×ˢ maxEndOptSet dev T priceHat))

theorem horizonGap_def (dev : Device) (H T : ℕ) (hHT : H ≤ T) (priceHat : Fin T → ℝ) :
    horizonGap dev H T hHT priceHat =
      sInf ((fun p : Schedule T × Schedule T ↦
        |p.2.state ⟨H, Nat.lt_succ_of_le hHT⟩ - p.1.state ⟨H, Nat.lt_succ_of_le hHT⟩|) ''
          (minEndOptSet dev T priceHat ×ˢ maxEndOptSet dev T priceHat)) := by
  simp only [horizonGap]

/-- The multiplicity-aware state gap `horizonGap` is always nonnegative. -/
theorem horizonGap_nonneg (dev : Device) (H T : ℕ) (hHT : H ≤ T) (priceHat : Fin T → ℝ) :
    0 ≤ horizonGap dev H T hHT priceHat := by
  rw [horizonGap_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, _, rfl⟩
  exact abs_nonneg _

/-- Any pair `xLow ∈ minEndOptSet dev T priceHat` and `xHigh ∈ maxEndOptSet dev T priceHat`
upper-bounds `horizonGap dev H T hHT priceHat`. -/
theorem horizonGap_le {dev : Device} {H T : ℕ} (hHT : H ≤ T) {priceHat : Fin T → ℝ}
    {xLow xHigh : Schedule T} (hxLow : xLow ∈ minEndOptSet dev T priceHat)
    (hxHigh : xHigh ∈ maxEndOptSet dev T priceHat) :
    horizonGap dev H T hHT priceHat ≤
      |xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩ - xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩| := by
  rw [horizonGap_def]
  refine csInf_le ⟨0, ?_⟩ ⟨(xLow, xHigh), ⟨hxLow, hxHigh⟩, rfl⟩
  rintro _ ⟨_, _, rfl⟩
  exact abs_nonneg _

/-- For a valid device, the infimum defining `horizonGap` is attained by an optimal pair in
`minEndOptSet ×ˢ maxEndOptSet`. -/
theorem exists_horizonGap_eq {dev : Device} (hdev : dev.Valid) (H T : ℕ) (hHT : H ≤ T)
    (priceHat : Fin T → ℝ) :
    ∃ xLow ∈ minEndOptSet dev T priceHat, ∃ xHigh ∈ maxEndOptSet dev T priceHat,
      |xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩ - xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩| =
        horizonGap dev H T hHT priceHat := by
  set idxH : Fin (T + 1) := ⟨H, Nat.lt_succ_of_le hHT⟩
  let g : Schedule T × Schedule T → ℝ := fun p ↦ |p.2.state idxH - p.1.state idxH|
  have hg_cont : Continuous g :=
    (((continuous_state_at idxH).comp continuous_snd).sub
      ((continuous_state_at idxH).comp continuous_fst)).abs
  have hcomp : IsCompact (g '' (minEndOptSet dev T priceHat ×ˢ maxEndOptSet dev T priceHat)) :=
    ((isCompact_minEndOptSet hdev T priceHat).prod
      (isCompact_maxEndOptSet hdev T priceHat)).image hg_cont
  have hne : (g '' (minEndOptSet dev T priceHat ×ˢ maxEndOptSet dev T priceHat)).Nonempty :=
    ((exists_mem_minEndOptSet dev hdev T priceHat).prod
      (exists_mem_maxEndOptSet dev hdev T priceHat)).image g
  obtain ⟨⟨xLow, xHigh⟩, ⟨hxLow, hxHigh⟩, heq⟩ := hcomp.sInf_mem hne
  exact ⟨xLow, hxLow, xHigh, hxHigh, heq.trans (horizonGap_def dev H T hHT priceHat).symm⟩

/-- Exact multiplicity-aware optimality characterization: for a valid device,
`horizonGap dev H T hHT priceHat = 0` if and only if there exist `xLow ∈ minEndOptSet` and
`xHigh ∈ maxEndOptSet` with equal state at step `H`. -/
theorem horizonGap_eq_zero_iff {dev : Device} (hdev : dev.Valid) {H T : ℕ} (hHT : H ≤ T)
    (priceHat : Fin T → ℝ) :
    horizonGap dev H T hHT priceHat = 0 ↔
      ∃ xLow ∈ minEndOptSet dev T priceHat, ∃ xHigh ∈ maxEndOptSet dev T priceHat,
        xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩ = xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩ := by
  refine ⟨fun h0 ↦ ?_, fun ⟨xLow, hxLow, xHigh, hxHigh, heq⟩ ↦ ?_⟩
  · obtain ⟨xLow, hxLow, xHigh, hxHigh, hgap⟩ := exists_horizonGap_eq hdev H T hHT priceHat
    rw [h0, abs_eq_zero, sub_eq_zero] at hgap
    exact ⟨xLow, hxLow, xHigh, hxHigh, hgap.symm⟩
  · refine le_antisymm ?_ (horizonGap_nonneg dev H T hHT priceHat)
    have hle := horizonGap_le hHT hxLow hxHigh
    rw [heq, sub_self, abs_zero] at hle
    exact hle

/-! ### Iterative minimum forecast horizon search algorithm -/

/-- Recursive search loop starting from candidate horizon `T ≥ H` with `fuel` remaining steps up to
`tMax`, stopping at the first `T ≤ tMax` where `horizonGap` vanishes. -/
noncomputable def algSearchFrom (dev : Device) (H tMax : ℕ) (price : ℕ → ℝ) :
    (T : ℕ) → H ≤ T → ℕ → Option {T : ℕ // H ≤ T}
  | _, _, 0 => none
  | T, hHT, fuel + 1 =>
    if T ≤ tMax then
      if horizonGap dev H T hHT (fun t : Fin T ↦ price t.1) = 0 then
        some ⟨T, hHT⟩
      else
        algSearchFrom dev H tMax price (T + 1) (Nat.le_succ_of_le hHT) fuel
    else
      none

@[simp]
theorem algSearchFrom_zero (dev : Device) (H tMax : ℕ) (price : ℕ → ℝ) (T : ℕ) (hHT : H ≤ T) :
    algSearchFrom dev H tMax price T hHT 0 = none := by
  simp only [algSearchFrom]

@[simp]
theorem algSearchFrom_succ (dev : Device) (H tMax : ℕ) (price : ℕ → ℝ) (T : ℕ) (hHT : H ≤ T)
    (fuel : ℕ) :
    algSearchFrom dev H tMax price T hHT (fuel + 1) =
      if T ≤ tMax then
        if horizonGap dev H T hHT (fun t : Fin T ↦ price t.1) = 0 then
          some ⟨T, hHT⟩
        else
          algSearchFrom dev H tMax price (T + 1) (Nat.le_succ_of_le hHT) fuel
      else
        none := by
  simp only [algSearchFrom]

/-- Iterative minimum forecast horizon search initialized at the analytical lower bound
`T := tMin dev H` and testing candidate planning horizons sequentially up to `tMax`. -/
noncomputable def algMinForecastHorizon (dev : Device) (H tMax : ℕ) (price : ℕ → ℝ) :
    Option {T : ℕ // H ≤ T} :=
  algSearchFrom dev H tMax price (tMin dev H) (le_tMin dev H) (tMax + 1 - tMin dev H)

theorem algMinForecastHorizon_def (dev : Device) (H tMax : ℕ) (price : ℕ → ℝ) :
    algMinForecastHorizon dev H tMax price =
      algSearchFrom dev H tMax price (tMin dev H) (le_tMin dev H) (tMax + 1 - tMin dev H) := by
  simp only [algMinForecastHorizon]

private lemma algSearchFrom_eq_some_iff (dev : Device) (H tMax : ℕ) (price : ℕ → ℝ) :
    ∀ (fuel T₀ : ℕ) (hHT₀ : H ≤ T₀), fuel = tMax + 1 - T₀ →
      ∀ (T : ℕ) (hHT : H ≤ T),
        algSearchFrom dev H tMax price T₀ hHT₀ fuel = some ⟨T, hHT⟩ ↔
          T₀ ≤ T ∧ T ≤ tMax ∧ horizonGap dev H T hHT (fun t : Fin T ↦ price t.1) = 0 ∧
            ∀ (T' : ℕ) (hHT' : H ≤ T'), T₀ ≤ T' → T' < T →
              0 < horizonGap dev H T' hHT' (fun t : Fin T' ↦ price t.1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro T₀ hHT₀ hfuel T hHT
    simp only [algSearchFrom_zero, reduceCtorEq, false_iff]
    rintro ⟨h1, h2, _⟩
    omega
  | succ k ih =>
    intro T₀ hHT₀ hfuel T hHT
    have hT₀_le : T₀ ≤ tMax := by omega
    rw [algSearchFrom_succ]
    simp only [hT₀_le, ↓reduceIte]
    split_ifs with hgap0
    · simp only [Option.some.injEq, Subtype.mk.injEq]
      refine ⟨fun heq ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
      · subst heq
        exact ⟨le_rfl, hT₀_le, hgap0, fun T' _ hge hlt ↦ by omega⟩
      · by_contra hne
        have hlt : T₀ < T := lt_of_le_of_ne h1 hne
        have hpos := h4 T₀ hHT₀ le_rfl hlt
        linarith
    · have hk : k = tMax + 1 - (T₀ + 1) := by omega
      rw [ih (T₀ + 1) (Nat.le_succ_of_le hHT₀) hk T hHT]
      have hpos₀ : 0 < horizonGap dev H T₀ hHT₀ (fun t : Fin T₀ ↦ price t.1) :=
        lt_of_le_of_ne (horizonGap_nonneg dev H T₀ hHT₀ _) (Ne.symm hgap0)
      refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by omega, h2, h3, fun T' hHT' hge hlt ↦ ?_⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨?_, h2, h3, fun T' hHT' hge hlt ↦ h4 T' hHT' (by omega) hlt⟩⟩
      · by_cases heq' : T' = T₀
        · subst heq'
          exact hpos₀
        · exact h4 T' hHT' (by omega) hlt
      · by_cases heq : T = T₀
        · subst heq
          exact False.elim (hgap0 h3)
        · omega

private lemma algSearchFrom_eq_none_iff (dev : Device) (H tMax : ℕ) (price : ℕ → ℝ) :
    ∀ (fuel T₀ : ℕ) (hHT₀ : H ≤ T₀), fuel = tMax + 1 - T₀ →
      (algSearchFrom dev H tMax price T₀ hHT₀ fuel = none ↔
        ∀ (T' : ℕ) (hHT' : H ≤ T'), T₀ ≤ T' → T' ≤ tMax →
          0 < horizonGap dev H T' hHT' (fun t : Fin T' ↦ price t.1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro T₀ hHT₀ hfuel
    simp only [algSearchFrom_zero, true_iff]
    intro T' _ h1 h2
    omega
  | succ k ih =>
    intro T₀ hHT₀ hfuel
    have hT₀_le : T₀ ≤ tMax := by omega
    rw [algSearchFrom_succ]
    simp only [hT₀_le, ↓reduceIte]
    split_ifs with hgap0
    · simp only [false_iff]
      intro hall
      have hpos := hall T₀ hHT₀ le_rfl hT₀_le
      linarith
    · have hk : k = tMax + 1 - (T₀ + 1) := by omega
      rw [ih (T₀ + 1) (Nat.le_succ_of_le hHT₀) hk]
      have hpos₀ : 0 < horizonGap dev H T₀ hHT₀ (fun t : Fin T₀ ↦ price t.1) :=
        lt_of_le_of_ne (horizonGap_nonneg dev H T₀ hHT₀ _) (Ne.symm hgap0)
      refine ⟨fun hall T' hHT' h1 h2 ↦ ?_, fun hall T' hHT' h1 h2 ↦ hall T' hHT' (by omega) h2⟩
      by_cases heq : T' = T₀
      · subst heq
        exact hpos₀
      · exact hall T' hHT' (by omega) h2

/-- Characterization of `algMinForecastHorizon = some ⟨T, hHT⟩` in terms of `tMin` and
`horizonGap`. -/
theorem algMinForecastHorizon_eq_some_iff (dev : Device) (H tMax : ℕ) (price : ℕ → ℝ)
    (T : ℕ) (hHT : H ≤ T) :
    algMinForecastHorizon dev H tMax price = some ⟨T, hHT⟩ ↔
      tMin dev H ≤ T ∧ T ≤ tMax ∧ horizonGap dev H T hHT (fun t : Fin T ↦ price t.1) = 0 ∧
        ∀ (T' : ℕ) (hHT' : H ≤ T'), tMin dev H ≤ T' → T' < T →
          0 < horizonGap dev H T' hHT' (fun t : Fin T' ↦ price t.1) := by
  rw [algMinForecastHorizon_def]
  exact algSearchFrom_eq_some_iff dev H tMax price (tMax + 1 - tMin dev H) (tMin dev H)
    (le_tMin dev H) rfl T hHT

/-- Characterization of `algMinForecastHorizon = none` in terms of `tMin` and `horizonGap`. -/
theorem algMinForecastHorizon_eq_none_iff (dev : Device) (H tMax : ℕ) (price : ℕ → ℝ) :
    algMinForecastHorizon dev H tMax price = none ↔
      ∀ (T' : ℕ) (hHT' : H ≤ T'), tMin dev H ≤ T' → T' ≤ tMax →
        0 < horizonGap dev H T' hHT' (fun t : Fin T' ↦ price t.1) := by
  rw [algMinForecastHorizon_def]
  exact algSearchFrom_eq_none_iff dev H tMax price (tMax + 1 - tMin dev H) (tMin dev H)
    (le_tMin dev H) rfl

/-- Exact correctness of `algMinForecastHorizon`: under steady-state bound reachability, `1 ≤ H`,
and nonnegative prices up to `tMax` (or lossless conversion),
1. if the search returns `some ⟨T, hHT⟩`, then `tMin dev H ≤ T ≤ tMax` and `T` is the minimum
   forecast horizon;
2. if the search returns `none`, then no horizon `T' ∈ [H, tMax]` is a forecast horizon. -/
theorem algMinForecastHorizon_correct {dev : Device} (hdev : dev.Valid) {H tMax : ℕ}
    (hH : 1 ≤ H) {price : ℕ → ℝ}
    (hreach_ub : dev.rho = 1 ∨
      (1 - dev.rho) * dev.sMax < dev.dt * dev.etaCharge * dev.pChargeMax)
    (hreach_lb : dev.rho = 1 ∨
      -(1 - dev.rho) * dev.sMin < (dev.dt / dev.etaDischarge) * dev.pDischargeMax)
    (hprice : ∀ T ≤ tMax, (∀ t : Fin T, 0 ≤ price t.1) ∨ dev.roundTripEff = 1) :
    (∀ (T : ℕ) (hHT : H ≤ T),
      algMinForecastHorizon dev H tMax price = some ⟨T, hHT⟩ →
        tMin dev H ≤ T ∧ T ≤ tMax ∧ IsMinForecastHorizon dev H T hHT (fun t : Fin T ↦ price t.1)) ∧
    (algMinForecastHorizon dev H tMax price = none →
      ∀ (T' : ℕ) (hHT' : H ≤ T'), T' ≤ tMax →
        ¬ IsForecastHorizon dev H T' hHT' (fun t : Fin T' ↦ price t.1)) := by
  refine ⟨fun T hHT hsome ↦ ?_, fun hnone T' hHT' hle hfh' ↦ ?_⟩
  · obtain ⟨htMin, hle_max, hgap0, hprev⟩ :=
      (algMinForecastHorizon_eq_some_iff dev H tMax price T hHT).mp hsome
    have hmatch := (horizonGap_eq_zero_iff hdev hHT (fun t : Fin T ↦ price t.1)).mp hgap0
    have hfh : IsForecastHorizon dev H T hHT (fun t : Fin T ↦ price t.1) :=
      theorem1_sufficiency hdev hHT (hprice T hle_max) hmatch
    refine ⟨htMin, hle_max, isMinForecastHorizon_iff _ _ _ _ _ |>.mpr ⟨hfh, ?_⟩⟩
    intro T' hHT' hlt hfh'
    have htMin' : tMin dev H ≤ T' :=
      tMin_le_of_isForecastHorizon hdev hH hHT' hreach_ub hreach_lb hfh'
    have hpos := hprev T' hHT' htMin' hlt
    have hmatch' := theorem1_converse hdev hHT' hreach_ub hreach_lb hfh'
    have hzero := (horizonGap_eq_zero_iff hdev hHT' (fun t : Fin T' ↦ price t.1)).mpr hmatch'
    linarith
  · have hall := (algMinForecastHorizon_eq_none_iff dev H tMax price).mp hnone
    have htMin' : tMin dev H ≤ T' :=
      tMin_le_of_isForecastHorizon hdev hH hHT' hreach_ub hreach_lb hfh'
    have hpos := hall T' hHT' htMin' hle
    have hmatch' := theorem1_converse hdev hHT' hreach_ub hreach_lb hfh'
    have hzero := (horizonGap_eq_zero_iff hdev hHT' (fun t : Fin T' ↦ price t.1)).mpr hmatch'
    linarith

/-- Completeness of `algMinForecastHorizon`: whenever some forecast horizon `T₀ ≤ tMax` (`H ≤ T₀`)
exists, `algMinForecastHorizon` terminates with `some ⟨T, hHT⟩` satisfying `tMin dev H ≤ T ≤ T₀`
and `IsMinForecastHorizon dev H T hHT (fun t ↦ price t.1)`. -/
theorem algMinForecastHorizon_complete {dev : Device} (hdev : dev.Valid) {H T₀ tMax : ℕ}
    (hH : 1 ≤ H) (hHT₀ : H ≤ T₀) (hT₀_max : T₀ ≤ tMax) {price : ℕ → ℝ}
    (hreach_ub : dev.rho = 1 ∨
      (1 - dev.rho) * dev.sMax < dev.dt * dev.etaCharge * dev.pChargeMax)
    (hreach_lb : dev.rho = 1 ∨
      -(1 - dev.rho) * dev.sMin < (dev.dt / dev.etaDischarge) * dev.pDischargeMax)
    (hprice : ∀ T ≤ tMax, (∀ t : Fin T, 0 ≤ price t.1) ∨ dev.roundTripEff = 1)
    (hfh₀ : IsForecastHorizon dev H T₀ hHT₀ (fun t : Fin T₀ ↦ price t.1)) :
    ∃ (T : ℕ) (hHT : H ≤ T),
      algMinForecastHorizon dev H tMax price = some ⟨T, hHT⟩ ∧
        tMin dev H ≤ T ∧ T ≤ T₀ ∧
        IsMinForecastHorizon dev H T hHT (fun t : Fin T ↦ price t.1) := by
  have hcorr := algMinForecastHorizon_correct hdev hH hreach_ub hreach_lb hprice
  cases hres : algMinForecastHorizon dev H tMax price with
  | none => exact False.elim (hcorr.2 hres T₀ hHT₀ hT₀_max hfh₀)
  | some p =>
    rcases p with ⟨T, hHT⟩
    obtain ⟨htMin, _, hmin⟩ := hcorr.1 T hHT hres
    have hT_le_T₀ : T ≤ T₀ := by
      by_contra hgt
      push Not at hgt
      exact (isMinForecastHorizon_iff _ _ _ _ _ |>.mp hmin).2 T₀ hHT₀ hgt hfh₀
    exact ⟨T, hHT, rfl, htMin, hT_le_T₀, hmin⟩

/-! ### Joint intended-domain non-vacuity on `slowStorageLeakageDevice` -/

private lemma slowStorageLeakage_obj24_eq (y : Schedule 24)
    (hy : IsFeasible slowStorageLeakageDevice 24 y) :
    objective slowStorageLeakageDevice 24
        (fun t : Fin 24 ↦ (99 / 100 : ℝ) ^ (23 - t.1)) y =
      (9 / 10 : ℝ) * ((99 / 100 : ℝ) ^ 24 * 25 - y.state (Fin.last 24)) -
        (19 / 100 : ℝ) * ∑ t : Fin 24, (99 / 100 : ℝ) ^ (23 - t.1) * y.pCharge t := by
  have hy_from : IsFeasibleFrom slowStorageLeakageDevice slowStorageLeakageDevice.sInit 24 y :=
    (isFeasible_def _ _ _).mp hy
  have hstate := state_last_eq_sum slowStorageLeakageDevice y hy_from.state_succ
  rw [hy_from.state_zero] at hstate
  rw [hstate, objective_def, slowStorageLeakageDevice_def]
  simp only [one_mul]
  have hsub : (9 / 10 : ℝ) *
      ((99 / 100 : ℝ) ^ 24 * 25 -
        ((99 / 100 : ℝ) ^ 24 * 25 +
          ∑ k : Fin 24, (99 / 100 : ℝ) ^ (24 - 1 - k.1) *
            (9 / 10 * y.pCharge k - 1 / (9 / 10) * y.pDischarge k))) =
      ∑ k : Fin 24, -((9 / 10 : ℝ) * ((99 / 100 : ℝ) ^ (23 - k.1) *
        (9 / 10 * y.pCharge k - 1 / (9 / 10) * y.pDischarge k))) := by
    rw [show (99 / 100 : ℝ) ^ 24 * 25 -
        ((99 / 100 : ℝ) ^ 24 * 25 +
          ∑ k : Fin 24, (99 / 100 : ℝ) ^ (24 - 1 - k.1) *
            (9 / 10 * y.pCharge k - 1 / (9 / 10) * y.pDischarge k)) =
      -(∑ k : Fin 24, (99 / 100 : ℝ) ^ (23 - k.1) *
        (9 / 10 * y.pCharge k - 1 / (9 / 10) * y.pDischarge k)) by ring,
      mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [hsub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

private lemma slowStorageLeakage_obj24_le (y : Schedule 24)
    (hy : IsFeasible slowStorageLeakageDevice 24 y) :
    objective slowStorageLeakageDevice 24
        (fun t : Fin 24 ↦ (99 / 100 : ℝ) ^ (23 - t.1)) y ≤
      (9 / 10 : ℝ) * ((99 / 100 : ℝ) ^ 24 * 25) := by
  have hy_from : IsFeasibleFrom slowStorageLeakageDevice slowStorageLeakageDevice.sInit 24 y :=
    (isFeasible_def _ _ _).mp hy
  have hsMin_y : 0 ≤ y.state (Fin.last 24) := by
    have h := hy_from.sMin_le_state_all table1Devices_valid.2.2.2.sMin_le_sInit (Fin.last 24)
    rw [slowStorageLeakageDevice_def] at h
    exact h
  have hsum_eq := slowStorageLeakage_obj24_eq y hy
  have hpC_nonneg : 0 ≤ ∑ t : Fin 24, (99 / 100 : ℝ) ^ (23 - t.1) * y.pCharge t :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (by positivity) (hy.pCharge_nonneg t)
  linarith

/-- Joint intended-domain non-vacuity verification on the leaky, lossy benchmark storage system
`slowStorageLeakageDevice` (`0 < rho < 1`, `roundTripEff < 1`, `sMin < sInit < sMax`) at decision
horizon `H = 24`: there exists a nonnegative, absolutely summable price profile strictly positive on
the 24-hour decision horizon such that all hypotheses of `theorem1_iff`, `prop1_necessary_cond`, and
`algMinForecastHorizon_correct` hold jointly and `algMinForecastHorizon` returns a minimum forecast
horizon `T ∈ [53, 105]`. -/
theorem joint_nonvacuity_slowStorageLeakage :
    let dev := slowStorageLeakageDevice
    ∃ price : ℕ → ℝ,
      dev.Valid ∧
      0 < dev.rho ∧ dev.rho < 1 ∧
      dev.roundTripEff < 1 ∧
      dev.sMin < dev.sInit ∧ dev.sInit < dev.sMax ∧
      (∀ t < 24, 0 < price t) ∧
      (∀ t : ℕ, 0 ≤ price t) ∧
      Summable (fun t ↦ |price t|) ∧
      ∃ (T : ℕ) (hHT : 24 ≤ T),
        algMinForecastHorizon dev 24 105 price = some ⟨T, hHT⟩ ∧
        53 ≤ T ∧ T ≤ 105 ∧
        IsMinForecastHorizon dev 24 T hHT (fun t : Fin T ↦ price t.1) ∧
        necessaryCondVal dev 24 T ≤ 0 := by
  let dev := slowStorageLeakageDevice
  have hdev : dev.Valid := table1Devices_valid.2.2.2
  let price : ℕ → ℝ := fun t ↦ if t < 24 then (99 / 100 : ℝ) ^ (23 - t) else 0
  have hp_pos : ∀ t < 24, 0 < price t := fun t ht ↦ by
    simp only [price, ht, ↓reduceIte]
    positivity
  have hp_nn : ∀ t : ℕ, 0 ≤ price t := fun t ↦ by
    simp only [price]
    split_ifs <;> positivity
  have hp_sum : Summable (fun t ↦ |price t|) := by
    refine summable_of_ne_finset_zero (s := Finset.range 24) fun t ht ↦ ?_
    have hnt : ¬ t < 24 := by simpa [Finset.mem_range] using ht
    simp [price, hnt]
  have hreach_ub : dev.rho = 1 ∨
      (1 - dev.rho) * dev.sMax < dev.dt * dev.etaCharge * dev.pChargeMax :=
    Or.inr (by simp only [dev]; rw [slowStorageLeakageDevice_def]; norm_num)
  have hreach_lb : dev.rho = 1 ∨
      -(1 - dev.rho) * dev.sMin < (dev.dt / dev.etaDischarge) * dev.pDischargeMax :=
    Or.inr (by simp only [dev]; rw [slowStorageLeakageDevice_def]; norm_num)
  -- Show `T₀ = 105 = 24 + 81` is a forecast horizon for `price`.
  have hr_ne : dev.rho ≠ 1 := by simp only [dev]; rw [slowStorageLeakageDevice_def]; norm_num
  have hsMin0 : dev.sMin = 0 := by simp only [dev]; rw [slowStorageLeakageDevice_def]
  have hmin24 : minReachable dev 24 = 0 := by
    rw [minReachable_def, minReachableFrom_def, geom_sum_eq hr_ne 24]
    simp only [dev]; rw [slowStorageLeakageDevice_def]
    norm_num
  have hmin105 : minReachable dev 105 = 0 := by
    rw [minReachable_def, minReachableFrom_def, geom_sum_eq hr_ne 105]
    simp only [dev]; rw [slowStorageLeakageDevice_def]
    norm_num
  have hmax105 : maxReachable dev 105 = 50 := by
    rw [maxReachable_def, maxReachableFrom_def, geom_sum_eq hr_ne 105]
    simp only [dev]; rw [slowStorageLeakageDevice_def]
    norm_num
  have hmin81_0 : minReachableFrom dev 0 81 = 0 := by
    rw [minReachableFrom_def, geom_sum_eq hr_ne 81]
    simp only [dev]; rw [slowStorageLeakageDevice_def]
    norm_num
  have hmax81_0 : maxReachableFrom dev 0 81 = 50 := by
    rw [maxReachableFrom_def, geom_sum_eq hr_ne 81]
    simp only [dev]; rw [slowStorageLeakageDevice_def]
    norm_num
  -- Optimal 24-hour prefix `x₀` reaching state `0` with zero charging.
  let x₀ : Schedule 24 := Schedule.ofNetRate dev 24 dev.sInit (minReachableNetRate dev dev.sInit 24)
  have hx₀_feas : IsFeasible dev 24 x₀ :=
    (isFeasible_def _ _ _).mpr
      (isFeasibleFrom_minReachableSchedule hdev hdev.sMin_le_sInit hdev.sInit_le_sMax 24)
  have hx₀_end : x₀.state (Fin.last 24) = 0 := by
    have h := ofNetRate_minReachableNetRate_state hdev hdev.sMin_le_sInit 24 (Fin.last 24)
    simpa [x₀, Fin.last, minReachable_def] using h.trans hmin24
  have hx₀_pC : ∀ t : Fin 24, x₀.pCharge t = 0 := fun t ↦ by
    rw [Schedule.ofNetRate_pCharge, minReachableNetRate_def]
    have hge : 0 ≤ minReachableFrom dev dev.sInit t.1 := by
      rw [← hsMin0]
      exact sMin_le_minReachableFrom dev dev.sInit t.1
    have hu_le : max (-dev.pDischargeMax / dev.etaDischarge)
        ((dev.sMin - dev.rho * minReachableFrom dev dev.sInit t.1) / dev.dt) ≤ 0 := by
      refine max_le ?_ ?_
      · simp only [dev]; rw [slowStorageLeakageDevice_def]; norm_num
      · have h1 : (dev.sMin - dev.rho * minReachableFrom dev dev.sInit t.1) / dev.dt =
            -(99 / 100 : ℝ) * minReachableFrom dev dev.sInit t.1 := by
          have hrho : dev.rho = 99 / 100 := by simp only [dev]; rw [slowStorageLeakageDevice_def]
          have hdt : dev.dt = 1 := by simp only [dev]; rw [slowStorageLeakageDevice_def]
          rw [hsMin0, hrho, hdt]; ring
        rw [h1]
        linarith
    rw [max_eq_right hu_le, zero_div]
  have hx₀_obj : objective dev 24 (fun t : Fin 24 ↦ (99 / 100 : ℝ) ^ (23 - t.1)) x₀ =
      (9 / 10 : ℝ) * ((99 / 100 : ℝ) ^ 24 * 25) := by
    rw [slowStorageLeakage_obj24_eq x₀ hx₀_feas, hx₀_end]
    simp [hx₀_pC]
  -- Splice `x₀` with 81-step tails from state `0` to `minReachable dev 105 = 0` and
  -- `maxReachable dev 105 = 50`.
  have hs0_min : dev.sMin ≤ 0 := by rw [hsMin0]
  have hs0_max : 0 ≤ dev.sMax := by simp only [dev]; rw [slowStorageLeakageDevice_def]; norm_num
  obtain ⟨tailLow, htailLow_feas, htailLow_end⟩ :=
    exists_isFeasibleFrom_state_eq_minReachableFrom hdev hs0_min hs0_max 81
  obtain ⟨tailHigh, htailHigh_feas, htailHigh_end⟩ :=
    exists_isFeasibleFrom_state_eq_maxReachableFrom hdev hs0_min hs0_max 81
  let xLow : Schedule 105 := x₀.splice tailLow
  let xHigh : Schedule 105 := x₀.splice tailHigh
  have hmatchLow : x₀.state (Fin.last 24) = tailLow.state 0 :=
    hx₀_end.trans htailLow_feas.state_zero.symm
  have hmatchHigh : x₀.state (Fin.last 24) = tailHigh.state 0 :=
    hx₀_end.trans htailHigh_feas.state_zero.symm
  have hxLow_feas : IsFeasible dev 105 xLow :=
    (isFeasible_def _ _ _).mpr
      (isFeasibleFrom_splice ((isFeasible_def _ _ _).mp hx₀_feas) (hx₀_end ▸ htailLow_feas)
        hmatchLow)
  have hxHigh_feas : IsFeasible dev 105 xHigh :=
    (isFeasible_def _ _ _).mpr
      (isFeasibleFrom_splice ((isFeasible_def _ _ _).mp hx₀_feas) (hx₀_end ▸ htailHigh_feas)
        hmatchHigh)
  have hxLow_end : xLow.state (Fin.last 105) = minReachable dev 105 := by
    have h1 : xLow.state (Fin.last 105) = tailLow.state (Fin.last 81) := by
      have hidx : (Fin.last 105 : Fin (24 + 81 + 1)) = ⟨24 + (Fin.last 81).1, by omega⟩ :=
        Fin.ext (by simp)
      rw [hidx]
      exact Schedule.splice_state_add x₀ tailLow hmatchLow (Fin.last 81)
    rw [h1, htailLow_end, hmin81_0, hmin105]
  have hxHigh_end : xHigh.state (Fin.last 105) = maxReachable dev 105 := by
    have h1 : xHigh.state (Fin.last 105) = tailHigh.state (Fin.last 81) := by
      have hidx : (Fin.last 105 : Fin (24 + 81 + 1)) = ⟨24 + (Fin.last 81).1, by omega⟩ :=
        Fin.ext (by simp)
      rw [hidx]
      exact Schedule.splice_state_add x₀ tailHigh hmatchHigh (Fin.last 81)
    rw [h1, htailHigh_end, hmax81_0, hmax105]
  have hp_left : (fun t : Fin 24 ↦ price (Fin.castAdd 81 t).1) =
      fun t : Fin 24 ↦ (99 / 100 : ℝ) ^ (23 - t.1) := by
    ext t; simp [price, t.2]
  have hp_right : (fun t : Fin 81 ↦ price (Fin.natAdd 24 t).1) = fun _ ↦ 0 := by
    ext t
    have hnt : ¬ 24 + t.1 < 24 := by omega
    simp [price, hnt]
  have hobj_105_eq : ∀ y : Schedule 105,
      objective dev 105 (fun t : Fin 105 ↦ price t.1) y =
        objective dev 24 (fun t : Fin 24 ↦ (99 / 100 : ℝ) ^ (23 - t.1))
          (y.restrict 24 (by omega)) := fun y ↦ by
    conv_lhs => rw [← Schedule.restrict_splice_suffix 24 81 y]
    change objective dev (24 + 81) (fun t : Fin (24 + 81) ↦ price t.1)
      ((y.restrict 24 (by omega)).splice (y.suffix 24 81)) = _
    rw [objective_splice, hp_left, hp_right, objective_def]
    simp
  have hxLow_mem : xLow ∈ minEndOptSet dev 105 (fun t : Fin 105 ↦ price t.1) := by
    rw [mem_minEndOptSet_iff, mem_fixedEndOptSet_iff]
    refine ⟨hxLow_feas, hxLow_end, fun y ⟨hy_feas, _⟩ ↦ ?_⟩
    change objective dev 105 (fun t : Fin 105 ↦ price t.1) y ≤
      objective dev 105 (fun t : Fin 105 ↦ price t.1) xLow
    rw [hobj_105_eq y, hobj_105_eq xLow, Schedule.restrict_splice_left, hx₀_obj]
    exact slowStorageLeakage_obj24_le (y.restrict 24 (by omega))
      ((isFeasible_def _ _ _).mpr (hy_feas.restrict 24 (by omega)))
  have hxHigh_mem : xHigh ∈ maxEndOptSet dev 105 (fun t : Fin 105 ↦ price t.1) := by
    rw [mem_maxEndOptSet_iff, mem_fixedEndOptSet_iff]
    refine ⟨hxHigh_feas, hxHigh_end, fun y ⟨hy_feas, _⟩ ↦ ?_⟩
    change objective dev 105 (fun t : Fin 105 ↦ price t.1) y ≤
      objective dev 105 (fun t : Fin 105 ↦ price t.1) xHigh
    rw [hobj_105_eq y, hobj_105_eq xHigh, Schedule.restrict_splice_left, hx₀_obj]
    exact slowStorageLeakage_obj24_le (y.restrict 24 (by omega))
      ((isFeasible_def _ _ _).mpr (hy_feas.restrict 24 (by omega)))
  have hstate24_eq : xLow.state ⟨24, by omega⟩ = xHigh.state ⟨24, by omega⟩ := by
    have h1 := Schedule.splice_state_left x₀ tailLow (Fin.last 24)
    have h2 := Schedule.splice_state_left x₀ tailHigh (Fin.last 24)
    exact h1.trans h2.symm
  have hfh105 : IsForecastHorizon dev 24 105 (by omega) (fun t : Fin 105 ↦ price t.1) :=
    theorem1_sufficiency hdev (by omega) (Or.inl fun t ↦ hp_nn t.1)
      ⟨xLow, hxLow_mem, xHigh, hxHigh_mem, hstate24_eq⟩
  obtain ⟨T, hHT, halg, htMin_le, hT_le, hmin⟩ :=
    algMinForecastHorizon_complete hdev (by omega) (by omega) le_rfl hreach_ub hreach_lb
      (fun _ _ ↦ Or.inl fun t ↦ hp_nn t.1) hfh105
  rw [tMin_slowStorageLeakageDevice] at htMin_le
  have hcond_T : necessaryCondVal dev 24 T ≤ 0 :=
    prop1_necessary_cond hdev (by omega) hHT hreach_ub hreach_lb
      (isMinForecastHorizon_iff _ _ _ _ _ |>.mp hmin).1
  refine ⟨price, hdev, ?_, ?_, ?_, ?_, ?_, hp_pos, hp_nn, hp_sum,
    T, hHT, halg, htMin_le, hT_le, hmin, hcond_T⟩
  · rw [slowStorageLeakageDevice_def]; norm_num
  · rw [slowStorageLeakageDevice_def]; norm_num
  · rw [Device.roundTripEff_def, slowStorageLeakageDevice_def]; norm_num
  · rw [slowStorageLeakageDevice_def]; norm_num
  · rw [slowStorageLeakageDevice_def]; norm_num

end Papers.arxiv_2411_17463
