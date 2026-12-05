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
public import Papers.arxiv_2411_17463.Defs

import PaperLib.Optimization.Control.EnergyStorage.Reachability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2411_17463.ForecastHorizon

/-!
# Counterexamples for Forecast-Horizon and Suboptimality Boundary Conditions

Constructs explicit, non-degenerate counterexamples on genuine `EnergyStorage.Device`,
`EnergyStorage.Schedule`, and `EnergyStorage.InfiniteSchedule` carriers under standard Lean
axioms, establishing the necessity of each explicit hypothesis recorded in
`README.md#formalization-notes`:

## Main declarations

- **Negative forecast prices with conversion losses**:
  `Papers.arxiv_2411_17463.theorem1_neg_price_sufficiency_counterexample` shows that when
  `dev.roundTripEff < 1` and forecast prices take negative values, matching state of energy at
  `H` between `minEndOptSet` and `maxEndOptSet` does not imply `IsForecastHorizon`.
- **Multiple optimal schedules and subset vs. existential forecast horizons**:
  `Papers.arxiv_2411_17463.theorem1_subset_ties_counterexample` shows that even for a lossless
  device with nonnegative forecast prices where `minEndOptSet` and `maxEndOptSet` agree at `H`
  and `IsForecastHorizon` holds, ties in `finiteOptDecisionSet` can violate
  `IsStrongForecastHorizon`.
- **Steady-state capacity reachability under self-discharge**:
  `Papers.arxiv_2411_17463.theorem1_converse_unreachable_sMax_counterexample` and
  `Papers.arxiv_2411_17463.prop1_unreachability_counterexample` show that when
  `dev.dt * dev.etaCharge * dev.pChargeMax < (1 - dev.rho) * dev.sMax`, a planning horizon can
  satisfy `IsForecastHorizon` while `minEndOptSet` and `maxEndOptSet` have no solution with
  matching state at `H` and `0 < necessaryCondVal dev H T`.
- **Signed future price extensions in the forecast-horizon converse**:
  `Papers.arxiv_2411_17463.theorem1_converse_nonneg_ext_counterexample` shows that even with
  `dev.rho = 1` and full capacity reachability, restricting infinite-horizon extensions to
  nonnegative prices allows a decision schedule to remain optimal for all nonnegative extensions
  without `minEndOptSet` and `maxEndOptSet` agreeing at `H`.
- **Positive minimum state of energy with self-discharge in suboptimality**:
  `Papers.arxiv_2411_17463.prop2_sMin_pos_counterexample` shows that when `0 < dev.sMin` and
  `dev.rho < 1`, the infinite-horizon suboptimality gap under nonnegative prices can strictly
  exceed `suboptBoundPaper`, while satisfying `suboptBoundGeneral`.

## Source correspondence

- `sections/2-setup.tex` (`Definition (Forecast horizon)`).
- `sections/3-prop.tex` (`theorem1`, `prop2`, `eq:subopt1`,
  `prop1`, `eq:cond2`).
- `sections/appendix.tex` (`app:proof1`, `app:proof3`,
  `app:proof2`).
- `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_17463

open EnergyStorage

/-! ### Private evaluation helpers for finite-support and zero-price schedules -/

private lemma summable_abs_of_eq_zero_ge {price : ℕ → ℝ} (N : ℕ)
    (hzero : ∀ t, N ≤ t → price t = 0) : Summable (fun t ↦ |price t|) := by
  refine summable_of_ne_finset_zero (s := Finset.range N) fun t ht ↦ ?_
  rw [Finset.mem_range, not_lt] at ht
  simp [hzero t ht]

private lemma infiniteSeriesObj_eq_sum_range_of_eq_zero_ge (dev : Device) {price : ℕ → ℝ}
    (N : ℕ) (hzero : ∀ t, N ≤ t → price t = 0) (x : InfiniteSchedule) :
    infiniteSeriesObj dev price x =
      ∑ t ∈ Finset.range N, dev.dt * price t * (x.pDischarge t - x.pCharge t) := by
  rw [infiniteSeriesObj_def]
  refine tsum_eq_sum fun t ht ↦ ?_
  rw [Finset.mem_range, not_lt] at ht
  simp [hzero t ht]

private lemma objective_eq_zero_of_price_zero (dev : Device) (T : ℕ) {priceHat : Fin T → ℝ}
    (h0 : ∀ t, priceHat t = 0) (x : Schedule T) : objective dev T priceHat x = 0 := by
  rw [objective_def]
  exact Finset.sum_eq_zero fun t _ ↦ by simp [h0 t]

private lemma mem_fixedEndOptSet_of_price_zero {dev : Device} {T : ℕ} {priceHat : Fin T → ℝ}
    (h0 : ∀ t, priceHat t = 0) {sEnd : ℝ} {x : Schedule T} (hx : IsFeasible dev T x)
    (hend : x.state (Fin.last T) = sEnd) : x ∈ fixedEndOptSet dev T priceHat sEnd := by
  refine mem_fixedEndOptSet_iff.mpr ⟨hx, hend, fun y _ ↦ ?_⟩
  simp [objective_eq_zero_of_price_zero dev T h0]

private lemma mem_finiteOptSet_of_price_zero {dev : Device} {T : ℕ} {priceHat : Fin T → ℝ}
    (h0 : ∀ t, priceHat t = 0) {x : Schedule T} (hx : IsFeasible dev T x) :
    x ∈ finiteOptSet dev T priceHat := by
  refine mem_finiteOptSet_iff.mpr ⟨hx, fun y _ ↦ ?_⟩
  simp [objective_eq_zero_of_price_zero dev T h0]

private lemma not_exists_equal_end_state_of_ne {dev : Device} {priceHat : Fin 1 → ℝ}
    (hne : minReachable dev 1 ≠ maxReachable dev 1) :
    ¬ ∃ xLow ∈ minEndOptSet dev 1 priceHat, ∃ xHigh ∈ maxEndOptSet dev 1 priceHat,
      xLow.state ⟨1, Nat.lt_succ_of_le le_rfl⟩ =
        xHigh.state ⟨1, Nat.lt_succ_of_le le_rfl⟩ := by
  rintro ⟨xLow, hxLow, xHigh, hxHigh, heq⟩
  have hLow : xLow.state (Fin.last 1) = minReachable dev 1 :=
    (mem_fixedEndOptSet_iff.mp (mem_minEndOptSet_iff.mp hxLow)).2.1
  have hHigh : xHigh.state (Fin.last 1) = maxReachable dev 1 :=
    (mem_fixedEndOptSet_iff.mp (mem_maxEndOptSet_iff.mp hxHigh)).2.1
  exact hne (hLow.symm.trans (heq.trans hHigh))

/-! ### 1. Negative forecast prices break sufficiency under conversion losses -/

/-- When `dev.roundTripEff < 1` and forecast prices take negative values, matching state of
energy at `H` between `minEndOptSet` and `maxEndOptSet` is not sufficient for `T` to be a
forecast horizon. -/
theorem theorem1_neg_price_sufficiency_counterexample :
    ∃ (dev : Device) (H T : ℕ) (hHT : H ≤ T) (priceHat : Fin T → ℝ),
      dev.Valid ∧ dev.sMin < dev.sMax ∧ dev.roundTripEff < 1 ∧ dev.rho = 1 ∧ 1 ≤ H ∧
      (∃ xLow ∈ minEndOptSet dev T priceHat, ∃ xHigh ∈ maxEndOptSet dev T priceHat,
        xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩ = xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩) ∧
      ¬ IsForecastHorizon dev H T hHT priceHat := by
  let dev : Device := ⟨1, 0, 10, 0, 10, 10, 1, 1 / 2, 1⟩
  have hdev : dev.Valid := by
    refine Device.Valid.of_rho_eq_one ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ <;> norm_num [dev]
  have hHT : (1 : ℕ) ≤ 2 := by decide
  let priceHat : Fin 2 → ℝ := ![-7, -10]
  let xLow : Schedule 2 := ⟨![10, 0], ![0, 5], ![0, 5, 0]⟩
  let xHigh : Schedule 2 := ⟨![10, 10], ![0, 0], ![0, 5, 10]⟩
  have hminR : minReachable dev 2 = 0 := by
    rw [minReachable_def, minReachableFrom_def]; norm_num [dev]
  have hmaxR : maxReachable dev 2 = 10 := by
    rw [maxReachable_def, maxReachableFrom_def]; norm_num [dev]
  have hxLow_feas : IsFeasible dev 2 xLow := by
    refine ⟨by norm_num [xLow, dev], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro t; fin_cases t <;> norm_num [dev, xLow]
  have hxHigh_feas : IsFeasible dev 2 xHigh := by
    refine ⟨by norm_num [xHigh, dev], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro t; fin_cases t <;> norm_num [dev, xHigh]
  have hobj : ∀ y : Schedule 2, objective dev 2 priceHat y =
      7 * (y.pCharge 0 - y.pDischarge 0) + 10 * (y.pCharge 1 - y.pDischarge 1) := by
    intro y; rw [objective_def]; simp [Fin.sum_univ_two, dev, priceHat]; ring
  have hxLow_mem : xLow ∈ minEndOptSet dev 2 priceHat := by
    rw [mem_minEndOptSet_iff, mem_fixedEndOptSet_iff, hminR]
    refine ⟨hxLow_feas, rfl, fun y ⟨hy, hyEnd⟩ ↦ ?_⟩
    have hs1 : y.state 1 = (1 / 2) * y.pCharge 0 - y.pDischarge 0 := by
      have h := hy.state_succ 0; have h0 := hy.state_zero
      dsimp [dev] at h h0; linarith
    have hs2 : 0 = y.state 1 + (1 / 2) * y.pCharge 1 - y.pDischarge 1 := by
      have h := hy.state_succ 1; have hl : y.state (Fin.last 2) = y.state 2 := rfl
      dsimp [dev] at h; linarith
    have hc0_le := hy.pCharge_le_max 0; have hc0_ge := hy.pCharge_nonneg 0
    have hd0_ge := hy.pDischarge_nonneg 0; have hc1_ge := hy.pCharge_nonneg 1
    have hd1_ge := hy.pDischarge_nonneg 1
    have hs1_ge : 0 ≤ y.state 1 := by simpa [dev] using hy.sMin_le_state 0
    change objective dev 2 priceHat y ≤ objective dev 2 priceHat xLow
    rw [hobj y, hobj xLow]; norm_num [xLow]
    rcases mul_eq_zero.mp (hy.complementarity 0) with h0 | h0 <;>
      rcases mul_eq_zero.mp (hy.complementarity 1) with h1 | h1 <;>
      (rw [h0] at hs1 ⊢; rw [h1] at hs2 ⊢; dsimp [dev] at hc0_le; linarith)
  have hxHigh_mem : xHigh ∈ maxEndOptSet dev 2 priceHat := by
    rw [mem_maxEndOptSet_iff, mem_fixedEndOptSet_iff, hmaxR]
    refine ⟨hxHigh_feas, rfl, fun y ⟨hy, _⟩ ↦ ?_⟩
    change objective dev 2 priceHat y ≤ objective dev 2 priceHat xHigh
    have hc0 := hy.pCharge_le_max 0; have hc1 := hy.pCharge_le_max 1
    have hd0 := hy.pDischarge_nonneg 0; have hd1 := hy.pDischarge_nonneg 1
    rw [hobj y, hobj xHigh]; dsimp [dev, xHigh] at hc0 hc1 ⊢; linarith
  have hnot_fh : ¬ IsForecastHorizon dev 1 2 hHT priceHat := by
    rw [isForecastHorizon_iff]
    rintro ⟨z, hz_fin, hz_inf⟩
    obtain ⟨x, hx_opt, rfl⟩ := mem_finiteOptDecisionSet_iff.mp hz_fin
    obtain ⟨hx_feas, hx_max⟩ := mem_finiteOptSet_iff.mp hx_opt
    have hx_ge : 170 ≤ objective dev 2 priceHat x := by
      have h : objective dev 2 priceHat xHigh ≤ objective dev 2 priceHat x := hx_max hxHigh_feas
      have h170 : objective dev 2 priceHat xHigh = 170 := by rw [hobj xHigh]; norm_num [xHigh]
      linarith
    have hx_st1 : x.state 1 = 5 := by
      have hs1 : x.state 1 = (1 / 2) * x.pCharge 0 - x.pDischarge 0 := by
        have h := hx_feas.state_succ 0; have h0 := hx_feas.state_zero
        dsimp [dev] at h h0; linarith
      have hc0 := hx_feas.pCharge_le_max 0; have hc1 := hx_feas.pCharge_le_max 1
      have hd0 := hx_feas.pDischarge_nonneg 0; have hd1 := hx_feas.pDischarge_nonneg 1
      rw [hobj x] at hx_ge; dsimp [dev] at hc0 hc1; linarith
    let price : ℕ → ℝ := fun t ↦
      if t = 0 then -7 else if t = 1 then -10 else if t = 2 then -15 else 0
    have hp_zero : ∀ t, 3 ≤ t → price t = 0 := fun t ht ↦ by
      have h0 : t ≠ 0 := by omega
      have h1 : t ≠ 1 := by omega
      have h2 : t ≠ 2 := by omega
      simp [price, h0, h1, h2]
    have hp_sum : Summable (fun t ↦ |price t|) := summable_abs_of_eq_zero_ge 3 hp_zero
    have hp_ext : ∀ t : Fin 2, price t.1 = priceHat t := fun t ↦ by
      fin_cases t <;> simp [price, priceHat]
    obtain ⟨y, hy_opt, hy_trunc⟩ := mem_infiniteOptDecisionSet_iff.mp (hz_inf price hp_sum hp_ext)
    obtain ⟨hy_feas, hy_max⟩ := mem_infiniteOptSet_iff.mp hy_opt
    have hy_st1 : y.state 1 = 5 := by
      have h : (y.trunc 1).state 1 = (x.restrict 1 hHT).state 1 :=
        congrArg (fun s ↦ s.state 1) hy_trunc
      simpa [hx_st1] using h
    have hy_obj_le : infiniteSeriesObj dev price y ≤ 220 := by
      rw [infiniteSeriesObj_eq_sum_range_of_eq_zero_ge dev 3 hp_zero y]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hs1 := hy_feas.state_succ 0
      have hs2 := hy_feas.state_succ 1
      have hs3 := hy_feas.state_succ 2
      have hs0 := hy_feas.state_zero
      have hs3_le := hy_feas.state_le_sMax 2
      have hc0_le := hy_feas.pCharge_le_max 0; have hd0_ge := hy_feas.pDischarge_nonneg 0
      have hc1_le := hy_feas.pCharge_le_max 1; have hc2_le := hy_feas.pCharge_le_max 2
      have hd1_ge := hy_feas.pDischarge_nonneg 1; have hd2_ge := hy_feas.pDischarge_nonneg 2
      rw [hs0, hy_st1] at hs1; rw [hy_st1] at hs2
      dsimp [dev, price] at hs1 hs2 hs3 hs3_le hc0_le hc1_le hc2_le ⊢
      rcases mul_eq_zero.mp (hy_feas.complementarity 1) with h1 | h1 <;>
        rcases mul_eq_zero.mp (hy_feas.complementarity 2) with h2 | h2 <;>
        (rw [h1] at hs2 ⊢; rw [h2] at hs3 ⊢; linarith)
    let yAlt : InfiniteSchedule :=
      { pCharge := fun t ↦ match t with | 1 | 2 => 10 | _ => 0
        pDischarge := fun _ ↦ 0
        state := fun t ↦ match t with | 0 | 1 => 0 | 2 => 5 | _ => 10 }
    have hyAlt_feas : IsInfiniteFeasible dev yAlt := by
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, fun _ ↦ le_rfl,
        fun _ ↦ by norm_num [dev, yAlt], fun _ ↦ mul_zero _⟩
      all_goals intro t; rcases t with _ | _ | _ | t <;> norm_num [dev, yAlt]
    have hyAlt_obj : infiniteSeriesObj dev price yAlt = 250 := by
      rw [infiniteSeriesObj_eq_sum_range_of_eq_zero_ge dev 3 hp_zero yAlt]
      simp [Finset.sum_range_succ, dev, price, yAlt]; norm_num
    have hmax : infiniteSeriesObj dev price yAlt ≤ infiniteSeriesObj dev price y :=
      hy_max hyAlt_feas
    linarith
  refine ⟨dev, 1, 2, hHT, priceHat, hdev, by norm_num [dev], ?_, rfl, le_rfl,
    ⟨xLow, hxLow_mem, xHigh, hxHigh_mem, rfl⟩, hnot_fh⟩
  rw [Device.roundTripEff_def]; norm_num [dev]

/-! ### 2. Ties break subset forecast-horizon inclusion even for lossless nonnegative instances -/

/-- Even when `dev.Valid`, `dev.rho = 1`, `dev.roundTripEff = 1`, and forecast prices are
nonnegative so that matching states at `H` between `minEndOptSet` and `maxEndOptSet` guarantee
`IsForecastHorizon`, ties among optimal finite-horizon decisions can violate
`IsStrongForecastHorizon`. -/
theorem theorem1_subset_ties_counterexample :
    ∃ (dev : Device) (H T : ℕ) (hHT : H ≤ T) (priceHat : Fin T → ℝ),
      dev.Valid ∧ dev.sMin < dev.sInit ∧ dev.sInit < dev.sMax ∧
      dev.rho = 1 ∧ dev.roundTripEff = 1 ∧ 1 ≤ H ∧ (∀ t : Fin T, 0 ≤ priceHat t) ∧
      (∃ xLow ∈ minEndOptSet dev T priceHat, ∃ xHigh ∈ maxEndOptSet dev T priceHat,
        xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩ = xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩) ∧
      IsForecastHorizon dev H T hHT priceHat ∧
      ¬ IsStrongForecastHorizon dev H T hHT priceHat := by
  let dev : Device := ⟨1, 0, 4, 2, 1, 1, 1, 1, 1⟩
  have hdev : dev.Valid := by
    refine Device.Valid.of_rho_eq_one ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ <;> norm_num [dev]
  have hHT : (1 : ℕ) ≤ 3 := by decide
  let priceHat : Fin 3 → ℝ := ![0, 0, 0]
  have hp0 : ∀ t : Fin 3, priceHat t = 0 := fun t ↦ by fin_cases t <;> rfl
  have hp_nn : ∀ t : Fin 3, 0 ≤ priceHat t := fun t ↦ (hp0 t).ge
  have hminR : minReachable dev 3 = 0 := by
    rw [minReachable_def, minReachableFrom_def]; norm_num [dev]
  have hmaxR : maxReachable dev 3 = 4 := by
    rw [maxReachable_def, maxReachableFrom_def]; norm_num [dev]
  let xLow : Schedule 3 := ⟨![0, 0, 0], ![0, 1, 1], ![2, 2, 1, 0]⟩
  let xHigh : Schedule 3 := ⟨![0, 1, 1], ![0, 0, 0], ![2, 2, 3, 4]⟩
  let xBad : Schedule 3 := ⟨![0, 0, 0], ![1, 0, 0], ![2, 1, 1, 1]⟩
  have hxLow_feas : IsFeasible dev 3 xLow := by
    refine ⟨by norm_num [xLow, dev], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro t; fin_cases t <;> norm_num [dev, xLow]
  have hxHigh_feas : IsFeasible dev 3 xHigh := by
    refine ⟨by norm_num [xHigh, dev], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro t; fin_cases t <;> norm_num [dev, xHigh]
  have hxBad_feas : IsFeasible dev 3 xBad := by
    refine ⟨by norm_num [xBad, dev], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro t; fin_cases t <;> norm_num [dev, xBad]
  have hxLow_mem : xLow ∈ minEndOptSet dev 3 priceHat := by
    rw [mem_minEndOptSet_iff, hminR]
    exact mem_fixedEndOptSet_of_price_zero hp0 hxLow_feas rfl
  have hxHigh_mem : xHigh ∈ maxEndOptSet dev 3 priceHat := by
    rw [mem_maxEndOptSet_iff, hmaxR]
    exact mem_fixedEndOptSet_of_price_zero hp0 hxHigh_feas rfl
  have hcond : ∃ xL ∈ minEndOptSet dev 3 priceHat, ∃ xH ∈ maxEndOptSet dev 3 priceHat,
      xL.state ⟨1, Nat.lt_succ_of_le hHT⟩ = xH.state ⟨1, Nat.lt_succ_of_le hHT⟩ :=
    ⟨xLow, hxLow_mem, xHigh, hxHigh_mem, rfl⟩
  have hfh : IsForecastHorizon dev 1 3 hHT priceHat :=
    theorem1_sufficiency hdev hHT (Or.inl hp_nn) hcond
  have hnot_strong : ¬ IsStrongForecastHorizon dev 1 3 hHT priceHat := by
    rw [isStrongForecastHorizon_iff]
    intro hstrong
    let price : ℕ → ℝ := fun t ↦ if 3 ≤ t ∧ t < 7 then 10 else 0
    have hp_zero : ∀ t, 7 ≤ t → price t = 0 := fun t ht ↦ by
      have h : ¬ (3 ≤ t ∧ t < 7) := by omega
      simp [price, h]
    have hp_sum : Summable (fun t ↦ |price t|) := summable_abs_of_eq_zero_ge 7 hp_zero
    have hp_ext : ∀ t : Fin 3, price t.1 = priceHat t := fun t ↦ by
      have h : ¬ (3 ≤ t.1 ∧ t.1 < 7) := by omega
      simp [price, h, hp0 t]
    have hzBad_fin : xBad.restrict 1 hHT ∈ finiteOptDecisionSet dev 1 3 hHT priceHat :=
      mem_finiteOptDecisionSet_iff.mpr ⟨xBad, mem_finiteOptSet_of_price_zero hp0 hxBad_feas, rfl⟩
    have hzBad_inf := hstrong price hp_sum hp_ext hzBad_fin
    obtain ⟨y, hy_opt, hy_trunc⟩ := mem_infiniteOptDecisionSet_iff.mp hzBad_inf
    obtain ⟨hy_feas, hy_max⟩ := mem_infiniteOptSet_iff.mp hy_opt
    have hy_st1 : y.state 1 = 1 := by
      have h := congrArg (fun s ↦ s.state 1) hy_trunc
      simpa [xBad] using h
    have hy_obj_le : infiniteSeriesObj dev price y ≤ 30 := by
      rw [infiniteSeriesObj_eq_sum_range_of_eq_zero_ge dev 7 hp_zero y]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hs1 := hy_feas.state_succ 1; have hs2 := hy_feas.state_succ 2
      have hs3 := hy_feas.state_succ 3; have hs4 := hy_feas.state_succ 4
      have hs5 := hy_feas.state_succ 5; have hs6 := hy_feas.state_succ 6
      have hc1 := hy_feas.pCharge_le_max 1; have hc2 := hy_feas.pCharge_le_max 2
      have hd1 := hy_feas.pDischarge_nonneg 1; have hd2 := hy_feas.pDischarge_nonneg 2
      have hs7 := hy_feas.sMin_le_state 6
      rw [hy_st1] at hs1
      dsimp [dev, price] at hs1 hs2 hs3 hs4 hs5 hs6 hc1 hc2 hs7 ⊢
      linarith
    let yGood : InfiniteSchedule :=
      { pCharge := fun t ↦ match t with | 1 | 2 => 1 | _ => 0
        pDischarge := fun t ↦ match t with | 3 | 4 | 5 | 6 => 1 | _ => 0
        state := fun t ↦ match t with
          | 0 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 1 | _ => 0 }
    have hyGood_feas : IsInfiniteFeasible dev yGood := by
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals intro t; rcases t with _ | _ | _ | _ | _ | _ | _ | t <;> norm_num [dev, yGood]
    have hyGood_obj : infiniteSeriesObj dev price yGood = 40 := by
      rw [infiniteSeriesObj_eq_sum_range_of_eq_zero_ge dev 7 hp_zero yGood]
      simp [Finset.sum_range_succ, dev, price, yGood]; norm_num
    have hmax : infiniteSeriesObj dev price yGood ≤ infiniteSeriesObj dev price y :=
      hy_max hyGood_feas
    linarith
  refine ⟨dev, 1, 3, hHT, priceHat, hdev, by norm_num [dev], by norm_num [dev], rfl, ?_,
    le_rfl, hp_nn, hcond, hfh, hnot_strong⟩
  rw [Device.roundTripEff_def]; norm_num [dev]

/-! ### 3. Unreachable upper capacity under self-discharge breaks converse and necessary bound -/

private lemma unreachable_sMax_witness :
    ∃ dev : Device,
      dev.Valid ∧ dev.sMin < dev.sMax ∧
      dev.dt * dev.etaCharge * dev.pChargeMax < (1 - dev.rho) * dev.sMax ∧
      minReachable dev 1 = 0 ∧ maxReachable dev 1 = 1 ∧
      IsForecastHorizon dev 1 1 le_rfl ![0] ∧
      necessaryCondVal dev 1 1 = 1 := by
  let dev : Device := ⟨1, 0, 10, 0, 1, 1, 1 / 2, 1, 1⟩
  have hdev : dev.Valid := by
    refine Device.Valid.of_sMin_le_zero ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [dev]
  have hminR : minReachable dev 1 = 0 := by
    rw [minReachable_def, minReachableFrom_one]; norm_num [dev]
  have hmaxR : maxReachable dev 1 = 1 := by
    rw [maxReachable_def, maxReachableFrom_one]; norm_num [dev]
  have hnec : necessaryCondVal dev 1 1 = 1 := by
    rw [necessaryCondVal_def]; norm_num [dev]
  let priceHat : Fin 1 → ℝ := ![0]
  have hp0 : ∀ t : Fin 1, priceHat t = 0 := fun t ↦ by fin_cases t; rfl
  let z : Schedule 1 := ⟨![1], ![0], ![0, 1]⟩
  have hz_feas : IsFeasible dev 1 z := by
    refine ⟨by norm_num [z, dev], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro t; fin_cases t; norm_num [dev, z]
  have hz_fin : z ∈ finiteOptDecisionSet dev 1 1 le_rfl priceHat :=
    mem_finiteOptDecisionSet_iff.mpr ⟨z, mem_finiteOptSet_of_price_zero hp0 hz_feas, by simp⟩
  have hfh : IsForecastHorizon dev 1 1 le_rfl priceHat := by
    rw [isForecastHorizon_iff]
    refine ⟨z, hz_fin, fun price hp_sum hp_ext ↦ ?_⟩
    obtain ⟨xInf, hxInf_opt⟩ := infiniteOptSet_nonempty dev hdev price hp_sum
    obtain ⟨hxInf_feas, hxInf_max⟩ := mem_infiniteOptSet_iff.mp hxInf_opt
    have hx_le_two : ∀ k : ℕ, xInf.state k ≤ 2 := by
      intro k
      induction k with
      | zero =>
        have h0 := hxInf_feas.state_zero; dsimp [dev] at h0; linarith
      | succ k ih =>
        have hs := hxInf_feas.state_succ k
        have hc := hxInf_feas.pCharge_le_max k
        have hd := hxInf_feas.pDischarge_nonneg k
        dsimp [dev] at hs hc; linarith
    have hx1_le : xInf.state 1 ≤ 1 := by
      have hs := hxInf_feas.state_succ 0
      have h0 := hxInf_feas.state_zero
      have hc := hxInf_feas.pCharge_le_max 0
      have hd := hxInf_feas.pDischarge_nonneg 0
      dsimp [dev] at hs h0 hc; linarith
    have hx1_ge : 0 ≤ xInf.state 1 := by simpa [dev] using hxInf_feas.sMin_le_state 0
    let δ : ℝ := 1 - xInf.state 1
    have hδ_ge : 0 ≤ δ := by dsimp [δ]; linarith
    have hδ_le : δ ≤ 1 := by dsimp [δ]; linarith
    let yInf : InfiniteSchedule :=
      { pCharge := fun t ↦ if t = 0 then 1 else xInf.pCharge t
        pDischarge := fun t ↦ if t = 0 then 0 else xInf.pDischarge t
        state := fun t ↦ match t with
          | 0 => 0
          | k + 1 => xInf.state (k + 1) + (1 / 2 : ℝ) ^ k * δ }
    have hyInf_feas : IsInfiniteFeasible dev yInf := by
      refine ⟨rfl, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
        fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
      · cases t with
        | zero => dsimp [dev, yInf, δ]; ring
        | succ k =>
          have hs := hxInf_feas.state_succ (k + 1)
          dsimp [dev] at hs
          dsimp [dev, yInf]
          rw [hs]; ring
      · have hs := hxInf_feas.sMin_le_state t
        have hpow : 0 ≤ (1 / 2 : ℝ) ^ t * δ := mul_nonneg (by positivity) hδ_ge
        dsimp [dev, yInf] at hs ⊢; linarith
      · have hs := hx_le_two (t + 1)
        have hpow : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hmul : (1 / 2 : ℝ) ^ t * δ ≤ 1 :=
          (mul_le_mul_of_nonneg_right hpow hδ_ge).trans (by linarith)
        dsimp [dev, yInf]; linarith
      · cases t with
        | zero => norm_num [yInf]
        | succ k => exact hxInf_feas.pCharge_nonneg (k + 1)
      · cases t with
        | zero => norm_num [dev, yInf]
        | succ k => exact hxInf_feas.pCharge_le_max (k + 1)
      · cases t with
        | zero => norm_num [yInf]
        | succ k => exact hxInf_feas.pDischarge_nonneg (k + 1)
      · cases t with
        | zero => norm_num [dev, yInf]
        | succ k => exact hxInf_feas.pDischarge_le_max (k + 1)
      · cases t with
        | zero => norm_num [yInf]
        | succ k => exact hxInf_feas.complementarity (k + 1)
    have hp0_eq : price 0 = 0 := by simpa [priceHat] using hp_ext 0
    have hyInf_obj : infiniteSeriesObj dev price yInf = infiniteSeriesObj dev price xInf := by
      rw [infiniteSeriesObj_def, infiniteSeriesObj_def]
      refine tsum_congr fun t ↦ ?_
      cases t with
      | zero => simp [hp0_eq]
      | succ k => rfl
    have hyInf_opt : yInf ∈ infiniteOptSet dev price := by
      refine mem_infiniteOptSet_iff.mpr ⟨hyInf_feas, fun w hw ↦ ?_⟩
      rw [hyInf_obj]
      exact hxInf_max hw
    refine mem_infiniteOptDecisionSet_iff.mpr ⟨yInf, hyInf_opt, ?_⟩
    ext t
    · fin_cases t; rfl
    · fin_cases t; rfl
    · fin_cases t
      · rfl
      · dsimp [yInf, z, δ]; ring
  exact ⟨dev, hdev, by norm_num [dev], by norm_num [dev], hminR, hmaxR, hfh, hnec⟩

/-- When self-discharge makes `dev.sMax` unreachable from below
(`dev.dt * dev.etaCharge * dev.pChargeMax < (1 - dev.rho) * dev.sMax`), a planning horizon `T` can
satisfy `IsForecastHorizon` even though `minEndOptSet` and `maxEndOptSet` admit no pair of
schedules with equal state at `H`. -/
theorem theorem1_converse_unreachable_sMax_counterexample :
    ∃ (dev : Device) (H T : ℕ) (hHT : H ≤ T) (priceHat : Fin T → ℝ),
      dev.Valid ∧ dev.sMin < dev.sMax ∧ 1 ≤ H ∧ (∀ t : Fin T, 0 ≤ priceHat t) ∧
      dev.dt * dev.etaCharge * dev.pChargeMax < (1 - dev.rho) * dev.sMax ∧
      IsForecastHorizon dev H T hHT priceHat ∧
      ¬ ∃ xLow ∈ minEndOptSet dev T priceHat, ∃ xHigh ∈ maxEndOptSet dev T priceHat,
        xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩ = xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩ := by
  obtain ⟨dev, hdev, hs, hunreach, hminR, hmaxR, hfh, _⟩ := unreachable_sMax_witness
  refine ⟨dev, 1, 1, le_rfl, ![0], hdev, hs, le_rfl, ?_, hunreach, hfh, ?_⟩
  · intro t; fin_cases t; norm_num
  · exact not_exists_equal_end_state_of_ne (by rw [hminR, hmaxR]; norm_num)

/-- When self-discharge makes `dev.sMax` unreachable from below
(`dev.dt * dev.etaCharge * dev.pChargeMax < (1 - dev.rho) * dev.sMax`), a planning horizon `T` can
satisfy `IsForecastHorizon` while `0 < necessaryCondVal dev H T`. -/
theorem prop1_unreachability_counterexample :
    ∃ (dev : Device) (H T : ℕ) (hHT : H ≤ T) (priceHat : Fin T → ℝ),
      dev.Valid ∧ dev.sMin < dev.sMax ∧ 1 ≤ H ∧ (∀ t : Fin T, 0 ≤ priceHat t) ∧
      dev.dt * dev.etaCharge * dev.pChargeMax < (1 - dev.rho) * dev.sMax ∧
      IsForecastHorizon dev H T hHT priceHat ∧
      0 < necessaryCondVal dev H T := by
  obtain ⟨dev, hdev, hs, hunreach, _, _, hfh, hnec⟩ := unreachable_sMax_witness
  refine ⟨dev, 1, 1, le_rfl, ![0], hdev, hs, le_rfl, ?_, hunreach, hfh, by linarith⟩
  intro t; fin_cases t; norm_num

/-! ### 4. Restricting extensions to nonnegative prices breaks the forecast-horizon converse -/

/-- Even when `dev.Valid`, `dev.rho = 1`, and capacity bounds are fully reachable, restricting
infinite-horizon price extensions to nonnegative sequences (`0 ≤ price t`) allows a decision
schedule `z` to be optimal for every nonnegative summable price extension without `minEndOptSet`
and `maxEndOptSet` agreeing at `H` (and while `¬ IsForecastHorizon dev H T hHT priceHat` under
signed extensions). -/
theorem theorem1_converse_nonneg_ext_counterexample :
    ∃ (dev : Device) (H T : ℕ) (hHT : H ≤ T) (priceHat : Fin T → ℝ),
      dev.Valid ∧ dev.sMin < dev.sInit ∧ dev.sInit < dev.sMax ∧
      dev.rho = 1 ∧ dev.roundTripEff < 1 ∧ 1 ≤ H ∧ (∀ t : Fin T, 0 ≤ priceHat t) ∧
      (∃ z ∈ finiteOptDecisionSet dev H T hHT priceHat,
        ∀ price : ℕ → ℝ, Summable (fun t ↦ |price t|) → (∀ t : ℕ, 0 ≤ price t) →
          (∀ t : Fin T, price t.1 = priceHat t) →
          z ∈ infiniteOptDecisionSet dev H price) ∧
      (¬ ∃ xLow ∈ minEndOptSet dev T priceHat, ∃ xHigh ∈ maxEndOptSet dev T priceHat,
        xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩ = xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩) ∧
      ¬ IsForecastHorizon dev H T hHT priceHat := by
  let dev : Device := ⟨1, 0, 10, 5, 1, 1, 1, 1 / 2, 1⟩
  have hdev : dev.Valid := by
    refine Device.Valid.of_rho_eq_one ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ <;> norm_num [dev]
  let priceHat : Fin 1 → ℝ := ![0]
  have hp0 : ∀ t : Fin 1, priceHat t = 0 := fun t ↦ by fin_cases t; rfl
  have hminR : minReachable dev 1 = 4 := by
    rw [minReachable_def, minReachableFrom_one]; norm_num [dev]
  have hmaxR : maxReachable dev 1 = 11 / 2 := by
    rw [maxReachable_def, maxReachableFrom_one]; norm_num [dev]
  let z : Schedule 1 := ⟨![1], ![0], ![5, 11 / 2]⟩
  have hz_feas : IsFeasible dev 1 z := by
    refine ⟨by norm_num [z, dev], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro t; fin_cases t; norm_num [dev, z]
  have hz_fin : z ∈ finiteOptDecisionSet dev 1 1 le_rfl priceHat :=
    mem_finiteOptDecisionSet_iff.mpr ⟨z, mem_finiteOptSet_of_price_zero hp0 hz_feas, by simp⟩
  have hnn_fh : ∀ price : ℕ → ℝ, Summable (fun t ↦ |price t|) → (∀ t : ℕ, 0 ≤ price t) →
      (∀ t : Fin 1, price t.1 = priceHat t) → z ∈ infiniteOptDecisionSet dev 1 price := by
    intro price hp_sum hp_nn hp_ext
    obtain ⟨xInf, hxInf_opt⟩ := infiniteOptSet_nonempty dev hdev price hp_sum
    obtain ⟨hxInf_feas, hxInf_max⟩ := mem_infiniteOptSet_iff.mp hxInf_opt
    let u : ℕ → ℝ := fun k ↦ (1 / 2) * xInf.pCharge (k + 1) - xInf.pDischarge (k + 1)
    let S : ℕ → ℝ := fun k ↦ Nat.rec (11 / 2 : ℝ) (fun j s ↦ min 10 (s + u j)) k
    have hS_bounds : ∀ k : ℕ, xInf.state (k + 1) ≤ S k ∧ S k ≤ 10 := by
      intro k
      induction k with
      | zero =>
        have hs1 := hxInf_feas.state_succ 0
        have hs0 := hxInf_feas.state_zero
        have hc0 := hxInf_feas.pCharge_le_max 0
        have hd0 := hxInf_feas.pDischarge_nonneg 0
        dsimp [dev, S] at hs1 hs0 hc0 ⊢
        exact ⟨by linarith, by norm_num⟩
      | succ k ih =>
        have hs_next := hxInf_feas.state_succ (k + 1)
        have hs_ub := hxInf_feas.state_le_sMax (k + 1)
        dsimp [dev] at hs_next hs_ub
        change xInf.state (k + 2) ≤ min 10 (S k + u k) ∧ min 10 (S k + u k) ≤ 10
        refine ⟨le_min hs_ub ?_, min_le_left _ _⟩
        dsimp [u]; linarith [ih.1]
    let v : ℕ → ℝ := fun k ↦ S (k + 1) - S k
    have hv_char : ∀ k : ℕ,
        (2 * max (v k) 0) * max (-v k) 0 = 0 ∧
        0 ≤ 2 * max (v k) 0 ∧ 2 * max (v k) 0 ≤ xInf.pCharge (k + 1) ∧
        max (-v k) 0 = xInf.pDischarge (k + 1) ∧
        (1 / 2) * (2 * max (v k) 0) - max (-v k) 0 = v k := by
      intro k
      have hSk_le : S k ≤ 10 := (hS_bounds k).2
      have hv_eq : v k = min (10 - S k) (u k) := by
        change min 10 (S k + u k) - S k = min (10 - S k) (u k)
        rcases le_total 10 (S k + u k) with h | h
        · rw [min_eq_left h, min_eq_left (by linarith)]
        · rw [min_eq_right h, min_eq_right (by linarith)]; ring
      have hc_ge := hxInf_feas.pCharge_nonneg (k + 1)
      have hd_ge := hxInf_feas.pDischarge_nonneg (k + 1)
      rcases mul_eq_zero.mp (hxInf_feas.complementarity (k + 1)) with hc0 | hd0
      · have hu : u k = -xInf.pDischarge (k + 1) := by dsimp [u]; rw [hc0]; ring
        have hvk : v k = -xInf.pDischarge (k + 1) := by
          rw [hv_eq, hu, min_eq_right (by linarith)]
        have hv_np : v k ≤ 0 := by linarith
        rw [max_eq_right hv_np, max_eq_left (by linarith)]
        exact ⟨by ring, by norm_num, by simp [hc0], by linarith, by linarith⟩
      · have hu : u k = (1 / 2) * xInf.pCharge (k + 1) := by dsimp [u]; rw [hd0]; ring
        have hv_nn : 0 ≤ v k := by rw [hv_eq]; exact le_min (by linarith) (by linarith)
        have hv_le : v k ≤ (1 / 2) * xInf.pCharge (k + 1) := by
          rw [hv_eq, ← hu]; exact min_le_right _ _
        rw [max_eq_left hv_nn, max_eq_right (by linarith)]
        exact ⟨by ring, by linarith, by linarith, hd0.symm, by ring⟩
    let yInf : InfiniteSchedule :=
      { pCharge := fun t ↦ match t with
          | 0 => 1
          | k + 1 => 2 * max (v k) 0
        pDischarge := fun t ↦ match t with
          | 0 => 0
          | k + 1 => max (-v k) 0
        state := fun t ↦ match t with
          | 0 => 5
          | k + 1 => S k }
    have hyInf_feas : IsInfiniteFeasible dev yInf := by
      refine ⟨rfl, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
        fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
      · cases t with
        | zero => norm_num [dev, yInf, S]
        | succ k =>
          have h := (hv_char k).2.2.2.2
          dsimp [dev, yInf, v] at h ⊢; linarith
      · have hx_min := hxInf_feas.sMin_le_state t
        have hle := (hS_bounds t).1
        dsimp [dev, yInf] at hx_min ⊢; linarith
      · exact (hS_bounds t).2
      · cases t with
        | zero => norm_num [yInf]
        | succ k => exact (hv_char k).2.1
      · cases t with
        | zero => norm_num [dev, yInf]
        | succ k => exact ((hv_char k).2.2.1).trans (hxInf_feas.pCharge_le_max (k + 1))
      · cases t with
        | zero => norm_num [yInf]
        | succ k =>
          dsimp [yInf]; rw [(hv_char k).2.2.2.1]; exact hxInf_feas.pDischarge_nonneg (k + 1)
      · cases t with
        | zero => norm_num [dev, yInf]
        | succ k =>
          dsimp [yInf]; rw [(hv_char k).2.2.2.1]; exact hxInf_feas.pDischarge_le_max (k + 1)
      · cases t with
        | zero => norm_num [yInf]
        | succ k => exact (hv_char k).1
    have hp0_eq : price 0 = 0 := by simpa [priceHat] using hp_ext 0
    have hge : infiniteSeriesObj dev price xInf ≤ infiniteSeriesObj dev price yInf := by
      have hsum_x := summable_infiniteObj_of_summable_price dev price hp_sum hxInf_feas
      have hsum_y := summable_infiniteObj_of_summable_price dev price hp_sum hyInf_feas
      rw [infiniteSeriesObj_def, infiniteSeriesObj_def]
      refine hsum_x.tsum_le_tsum (fun t ↦ ?_) hsum_y
      cases t with
      | zero => simp [hp0_eq]
      | succ k =>
        dsimp [dev, yInf]
        rw [(hv_char k).2.2.2.1]
        have hle := (hv_char k).2.2.1
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [hp_nn (k + 1)])
    have hyInf_opt : yInf ∈ infiniteOptSet dev price :=
      mem_infiniteOptSet_iff.mpr ⟨hyInf_feas, fun w hw ↦ (hxInf_max hw).trans hge⟩
    refine mem_infiniteOptDecisionSet_iff.mpr ⟨yInf, hyInf_opt, ?_⟩
    ext t
    · fin_cases t; rfl
    · fin_cases t; rfl
    · fin_cases t <;> rfl
  have hno_eq : ¬ ∃ xLow ∈ minEndOptSet dev 1 priceHat, ∃ xHigh ∈ maxEndOptSet dev 1 priceHat,
      xLow.state ⟨1, Nat.lt_succ_of_le le_rfl⟩ = xHigh.state ⟨1, Nat.lt_succ_of_le le_rfl⟩ :=
    not_exists_equal_end_state_of_ne (by rw [hminR, hmaxR]; norm_num)
  have hnot_fh : ¬ IsForecastHorizon dev 1 1 le_rfl priceHat := fun hfh ↦
    hno_eq (theorem1_converse hdev le_rfl (Or.inl rfl) (Or.inl rfl) hfh)
  refine ⟨dev, 1, 1, le_rfl, priceHat, hdev, by norm_num [dev], by norm_num [dev], rfl, ?_,
    le_rfl, fun t ↦ (hp0 t).ge, ⟨z, hz_fin, hnn_fh⟩, hno_eq, hnot_fh⟩
  rw [Device.roundTripEff_def]; norm_num [dev]

/-! ### 5. Positive minimum storage bound with self-discharge breaks paper suboptimality bound -/

/-- When `0 < dev.sMin` and `dev.rho < 1`, maintaining `dev.sMin` against self-discharge requires
charging rather than discharging, so even under nonnegative prices the infinite-horizon
suboptimality gap can strictly exceed `suboptBoundPaper`, while satisfying `suboptBoundGeneral`. -/
theorem prop2_sMin_pos_counterexample :
    ∃ (dev : Device) (H T : ℕ) (hHT : H ≤ T) (price : ℕ → ℝ) (cMin cMax : ℝ)
      (xLow xHigh : Schedule T) (sLowH sHighH sH : ℝ) (xDH xOptDH : Schedule H)
      (xInf yR : InfiniteSchedule),
      dev.Valid ∧ 0 < dev.sMin ∧ dev.sMin < dev.sMax ∧ dev.rho < 1 ∧ 1 ≤ H ∧
      Summable (fun t ↦ |price t|) ∧ (∀ t : ℕ, 0 ≤ price t) ∧
      cMin ≤ 0 ∧ 0 ≤ cMax ∧ (∀ t : ℕ, H ≤ t → cMin ≤ price t ∧ price t ≤ cMax) ∧
      xLow ∈ minEndOptSet dev T (fun t ↦ price t.1) ∧
      xHigh ∈ maxEndOptSet dev T (fun t ↦ price t.1) ∧
      sLowH = xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩ ∧
      sHighH = xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩ ∧
      sH ∈ Set.Icc sLowH sHighH ∧
      IsFeasible dev H xDH ∧ xDH.state (Fin.last H) = sH ∧
      IsFeasible dev H xOptDH ∧ xOptDH.state (Fin.last H) ∈ Set.Icc sLowH sHighH ∧
      IsMaxOn (objective dev H (fun t ↦ price t.1))
        {y | IsFeasible dev H y ∧ y.state (Fin.last H) ∈ Set.Icc sLowH sHighH} xOptDH ∧
      xInf ∈ infiniteOptSet dev price ∧
      yR ∈ infiniteOptSet { dev with sInit := sH } (fun k ↦ price (k + H)) ∧
      suboptBoundPaper dev cMin cMax sLowH sHighH sH
        (objective dev H (fun t ↦ price t.1) xOptDH)
        (objective dev H (fun t ↦ price t.1) xDH) <
        infiniteSeriesObj dev price xInf -
          (objective dev H (fun t ↦ price t.1) xDH +
            infiniteSeriesObj { dev with sInit := sH } (fun k ↦ price (k + H)) yR) ∧
      infiniteSeriesObj dev price xInf -
          (objective dev H (fun t ↦ price t.1) xDH +
            infiniteSeriesObj { dev with sInit := sH } (fun k ↦ price (k + H)) yR) ≤
        suboptBoundGeneral dev cMin cMax sLowH sHighH sH
          (objective dev H (fun t ↦ price t.1) xOptDH)
          (objective dev H (fun t ↦ price t.1) xDH) := by
  let dev : Device := ⟨1, 10, 20, 10, 20, 20, 1 / 2, 1 / 2, 1 / 2⟩
  have hdev : dev.Valid := by
    rw [Device.valid_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [dev]
  let price : ℕ → ℝ := fun t ↦ if t = 1 then 10 else 0
  have hp_zero : ∀ t, 2 ≤ t → price t = 0 := fun t ht ↦ by
    have h : t ≠ 1 := by omega
    simp [price, h]
  have hp_sum : Summable (fun t ↦ |price t|) := summable_abs_of_eq_zero_ge 2 hp_zero
  have hp_nn : ∀ t : ℕ, 0 ≤ price t := fun t ↦ by dsimp [price]; split_ifs <;> norm_num
  have hp_bds : ∀ t : ℕ, 1 ≤ t → (0 : ℝ) ≤ price t ∧ price t ≤ 10 := fun t _ ↦ by
    dsimp [price]; split_ifs <;> norm_num
  have hpHat0 : ∀ t : Fin 1, price t.1 = 0 := fun t ↦ by fin_cases t; simp [price]
  have hminR : minReachable dev 1 = 10 := by
    rw [minReachable_def, minReachableFrom_one]; norm_num [dev]
  have hmaxR : maxReachable dev 1 = 15 := by
    rw [maxReachable_def, maxReachableFrom_one]; norm_num [dev]
  let xLow : Schedule 1 := ⟨![10], ![0], ![10, 10]⟩
  let xHigh : Schedule 1 := ⟨![20], ![0], ![10, 15]⟩
  have hxLow_feas : IsFeasible dev 1 xLow := by
    refine ⟨by norm_num [xLow, dev], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro t; fin_cases t; norm_num [dev, xLow]
  have hxHigh_feas : IsFeasible dev 1 xHigh := by
    refine ⟨by norm_num [xHigh, dev], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intro t; fin_cases t; norm_num [dev, xHigh]
  have hxLow_mem : xLow ∈ minEndOptSet dev 1 (fun t ↦ price t.1) := by
    rw [mem_minEndOptSet_iff, hminR]
    exact mem_fixedEndOptSet_of_price_zero hpHat0 hxLow_feas rfl
  have hxHigh_mem : xHigh ∈ maxEndOptSet dev 1 (fun t ↦ price t.1) := by
    rw [mem_maxEndOptSet_iff, hmaxR]
    exact mem_fixedEndOptSet_of_price_zero hpHat0 hxHigh_feas rfl
  let xInf : InfiniteSchedule :=
    { pCharge := fun t ↦ if t = 0 then 20 else if t = 1 then 5 else 10
      pDischarge := fun _ ↦ 0
      state := fun t ↦ if t = 1 then 15 else 10 }
  have hxInf_feas : IsInfiniteFeasible dev xInf := by
    refine ⟨rfl, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
      fun _ ↦ le_rfl, fun _ ↦ by norm_num [dev, xInf], fun _ ↦ mul_zero _⟩
    · rcases eq_or_ne t 0 with rfl | ht0
      · norm_num [dev, xInf]
      · rcases eq_or_ne t 1 with rfl | ht1
        · norm_num [dev, xInf]
        · simp [dev, xInf, ht0, ht1]; norm_num
    · dsimp [dev, xInf]; split_ifs <;> norm_num
    · dsimp [dev, xInf]; split_ifs <;> norm_num
    · dsimp [xInf]; split_ifs <;> norm_num
    · dsimp [dev, xInf]; split_ifs <;> norm_num
  have hxInf_obj : infiniteSeriesObj dev price xInf = -50 := by
    rw [infiniteSeriesObj_eq_sum_range_of_eq_zero_ge dev 2 hp_zero xInf]
    simp [Finset.sum_range_succ, dev, price, xInf]; norm_num
  have hxInf_opt : xInf ∈ infiniteOptSet dev price := by
    refine mem_infiniteOptSet_iff.mpr ⟨hxInf_feas, fun w hw ↦ ?_⟩
    change infiniteSeriesObj dev price w ≤ infiniteSeriesObj dev price xInf
    rw [hxInf_obj, infiniteSeriesObj_eq_sum_range_of_eq_zero_ge dev 2 hp_zero w]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hs1 := hw.state_succ 0; have hs2 := hw.state_succ 1
    have hs0 := hw.state_zero; have hs2_ge := hw.sMin_le_state 1
    have hc0 := hw.pCharge_le_max 0; have hd0 := hw.pDischarge_nonneg 0
    have hd1 := hw.pDischarge_nonneg 1
    dsimp [dev, price] at hs1 hs2 hs0 hs2_ge hc0 ⊢
    linarith
  let priceTail : ℕ → ℝ := fun k ↦ price (k + 1)
  have hpTail_zero : ∀ k, 1 ≤ k → priceTail k = 0 := fun k hk ↦ hp_zero (k + 1) (by omega)
  let yR : InfiniteSchedule :=
    { pCharge := fun _ ↦ 10
      pDischarge := fun _ ↦ 0
      state := fun _ ↦ 10 }
  have hdev_eq : { dev with sInit := (10 : ℝ) } = dev := rfl
  have hyR_feas : IsInfiniteFeasible { dev with sInit := (10 : ℝ) } yR := by
    rw [hdev_eq]
    refine ⟨rfl, fun _ ↦ by norm_num [dev, yR], fun _ ↦ by norm_num [dev, yR],
      fun _ ↦ by norm_num [dev, yR], fun _ ↦ by norm_num [yR], fun _ ↦ by norm_num [dev, yR],
      fun _ ↦ le_rfl, fun _ ↦ by norm_num [dev, yR], fun _ ↦ mul_zero _⟩
  have hyR_obj : infiniteSeriesObj { dev with sInit := (10 : ℝ) } priceTail yR = -100 := by
    rw [hdev_eq, infiniteSeriesObj_eq_sum_range_of_eq_zero_ge dev 1 hpTail_zero yR]
    simp [dev, priceTail, price, yR]; norm_num
  have hyR_opt : yR ∈ infiniteOptSet { dev with sInit := (10 : ℝ) } priceTail := by
    refine mem_infiniteOptSet_iff.mpr ⟨hyR_feas, fun w hw ↦ ?_⟩
    change infiniteSeriesObj { dev with sInit := (10 : ℝ) } priceTail w ≤
      infiniteSeriesObj { dev with sInit := (10 : ℝ) } priceTail yR
    rw [hyR_obj, hdev_eq, infiniteSeriesObj_eq_sum_range_of_eq_zero_ge dev 1 hpTail_zero w]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hdev_eq] at hw
    have hs1 := hw.state_succ 0; have hs0 := hw.state_zero
    have hs1_ge := hw.sMin_le_state 0; have hd0 := hw.pDischarge_nonneg 0
    dsimp [dev, priceTail, price] at hs1 hs0 hs1_ge ⊢
    linarith
  have hobj_xLow : objective dev 1 (fun t ↦ price t.1) xLow = 0 :=
    objective_eq_zero_of_price_zero dev 1 hpHat0 xLow
  have hxLow_maxDH : IsMaxOn (objective dev 1 (fun t ↦ price t.1))
      {y | IsFeasible dev 1 y ∧ y.state (Fin.last 1) ∈ Set.Icc (10 : ℝ) 15} xLow := by
    intro y _
    change objective dev 1 (fun t ↦ price t.1) y ≤ objective dev 1 (fun t ↦ price t.1) xLow
    rw [objective_eq_zero_of_price_zero dev 1 hpHat0 y, hobj_xLow]
  have hbound_paper : suboptBoundPaper dev 0 10 10 15 10 0 0 = 25 := by
    rw [suboptBoundPaper_def]; norm_num [dev]
  have hbound_gen : suboptBoundGeneral dev 0 10 10 15 10 0 0 = 100 := by
    rw [suboptBoundGeneral_def]; norm_num [dev]
  refine ⟨dev, 1, 1, le_rfl, price, 0, 10, xLow, xHigh, 10, 15, 10, xLow, xLow, xInf, yR,
    hdev, by norm_num [dev], by norm_num [dev], by norm_num [dev], le_rfl,
    hp_sum, hp_nn, le_rfl, by norm_num, hp_bds, hxLow_mem, hxHigh_mem, rfl, rfl,
    ⟨le_rfl, by norm_num⟩, hxLow_feas, rfl, hxLow_feas,
    ⟨by norm_num [xLow], by norm_num [xLow]⟩, hxLow_maxDH,
    hxInf_opt, hyR_opt, ?_, ?_⟩
  · rw [hobj_xLow, hbound_paper, hxInf_obj, hyR_obj]; norm_num
  · rw [hobj_xLow, hbound_gen, hxInf_obj, hyR_obj]; norm_num

end Papers.arxiv_2411_17463
