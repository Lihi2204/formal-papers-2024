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
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Setup, Forecast Horizons, and Benchmark Devices

Formalizes Section 2 (`sec:setup`, `pb:opt`, forecast horizon and minimum forecast horizon),
the fixed-endpoint problem setup (`F(T, C, S^end)`), and the Section 4 Table 1 benchmark storage
devices (`tab:data_stg`) of Prat, Lusby, Morales, Pineda, and Pinson (`arXiv:2411.17463`) on
canonical `EnergyStorage` carriers.

## Main declarations

- **Finite- and infinite-horizon optimal sets (`pb:opt`, `sec:setup`)**:
  `Papers.arxiv_2411_17463.finiteOptSet`, `Papers.arxiv_2411_17463.finiteOptDecisionSet`,
  `Papers.arxiv_2411_17463.infiniteOptSet`, `Papers.arxiv_2411_17463.infiniteOptDecisionSet`.
- **Forecast horizons (`Definition (Forecast horizon)`, `Definition (Minimum forecast horizon)`)**:
  `Papers.arxiv_2411_17463.IsForecastHorizon`,
  `Papers.arxiv_2411_17463.IsStrongForecastHorizon`,
  `Papers.arxiv_2411_17463.IsForecastHorizon.mono`,
  `Papers.arxiv_2411_17463.IsMinForecastHorizon`.
- **Fixed-endpoint problems and envelope optimal sets (`sec:criteria`)**:
  `Papers.arxiv_2411_17463.fixedEndOptSet`, `Papers.arxiv_2411_17463.minEndOptSet`,
  `Papers.arxiv_2411_17463.maxEndOptSet`, `Papers.arxiv_2411_17463.necessaryCondVal`,
  `Papers.arxiv_2411_17463.suboptBoundPaper`, `Papers.arxiv_2411_17463.suboptBoundGeneral`,
  `Papers.arxiv_2411_17463.fastStorageDevice`,
  `Papers.arxiv_2411_17463.fastStorageLowEffDevice`,
  `Papers.arxiv_2411_17463.slowStorageDevice`,
  `Papers.arxiv_2411_17463.slowStorageLeakageDevice`,
  `Papers.arxiv_2411_17463.table1Devices_valid`.

## Source correspondence

- `sections/2-setup.tex` (`pb:opt`, `eq:obj`--`eq:cc`,
  `Definition (Forecast horizon)`, `Definition (Minimum forecast horizon)`).
- `sections/3-prop.tex` (`sec:criteria`, `eq:sT_min`,
  `eq:sT_max`, `eq:cond2`).
- `sections/4-app.tex` (`tab:data_stg`).

## Formalization Notes

See `README.md#formalization-notes` regarding `Definition (Forecast horizon)` subset vs.
existential optimality under multiple optimal solutions.
-/

public section

namespace Papers.arxiv_2411_17463

open EnergyStorage

/-! ### Finite- and infinite-horizon problems `S(T, C)` and `S(ℕ⁺, C)` -/

/-- Set of optimal schedules for the finite-horizon storage scheduling problem `S(T, C)`. -/
def finiteOptSet (dev : Device) (T : ℕ) (price : Fin T → ℝ) : Set (Schedule T) :=
  {x | IsFeasible dev T x ∧ IsMaxOn (objective dev T price) {y | IsFeasible dev T y} x}

@[simp, grind =]
theorem mem_finiteOptSet_iff {dev : Device} {T : ℕ} {price : Fin T → ℝ} {x : Schedule T} :
    x ∈ finiteOptSet dev T price ↔
      IsFeasible dev T x ∧ IsMaxOn (objective dev T price) {y | IsFeasible dev T y} x :=
  Iff.rfl

/-- Projection `X_H(S(T, C))` of optimal schedules of `S(T, C)` onto the decision horizon
`H ≤ T`. -/
def finiteOptDecisionSet (dev : Device) (H T : ℕ) (hHT : H ≤ T) (price : Fin T → ℝ) :
    Set (Schedule H) :=
  {z | ∃ x ∈ finiteOptSet dev T price, x.restrict H hHT = z}

@[simp, grind =]
theorem mem_finiteOptDecisionSet_iff {dev : Device} {H T : ℕ} {hHT : H ≤ T}
    {price : Fin T → ℝ} {z : Schedule H} :
    z ∈ finiteOptDecisionSet dev H T hHT price ↔
      ∃ x ∈ finiteOptSet dev T price, x.restrict H hHT = z :=
  Iff.rfl

/-- Set of optimal infinite-horizon schedules for `S(ℕ⁺, C)`. -/
def infiniteOptSet (dev : Device) (price : ℕ → ℝ) : Set InfiniteSchedule :=
  {x | IsInfiniteFeasible dev x ∧
    IsMaxOn (infiniteSeriesObj dev price) {y | IsInfiniteFeasible dev y} x}

@[simp, grind =]
theorem mem_infiniteOptSet_iff {dev : Device} {price : ℕ → ℝ} {x : InfiniteSchedule} :
    x ∈ infiniteOptSet dev price ↔
      IsInfiniteFeasible dev x ∧
        IsMaxOn (infiniteSeriesObj dev price) {y | IsInfiniteFeasible dev y} x :=
  Iff.rfl

/-- Projection `X_H(S(ℕ⁺, C))` of optimal infinite-horizon schedules onto the decision horizon
`H`. -/
def infiniteOptDecisionSet (dev : Device) (H : ℕ) (price : ℕ → ℝ) : Set (Schedule H) :=
  {z | ∃ x ∈ infiniteOptSet dev price, x.trunc H = z}

@[simp, grind =]
theorem mem_infiniteOptDecisionSet_iff {dev : Device} {H : ℕ} {price : ℕ → ℝ}
    {z : Schedule H} :
    z ∈ infiniteOptDecisionSet dev H price ↔
      ∃ x ∈ infiniteOptSet dev price, x.trunc H = z :=
  Iff.rfl

/-- For a valid device, `finiteOptSet` (and hence `finiteOptDecisionSet`) is nonempty. -/
theorem finiteOptSet_nonempty (dev : Device) (hdev : dev.Valid) (T : ℕ) (price : Fin T → ℝ) :
    (finiteOptSet dev T price).Nonempty := by
  obtain ⟨x, hx, hx_max⟩ := (isCompact_feasibleSet hdev T).exists_isMaxOn
    (nonempty_feasibleSet hdev T) (continuous_objective dev T price).continuousOn
  exact ⟨x, hx, hx_max⟩

/-- For a valid device and `H ≤ T`, `finiteOptDecisionSet` is nonempty. -/
theorem finiteOptDecisionSet_nonempty (dev : Device) (hdev : dev.Valid) (H T : ℕ) (hHT : H ≤ T)
    (price : Fin T → ℝ) : (finiteOptDecisionSet dev H T hHT price).Nonempty :=
  let ⟨x, hx⟩ := finiteOptSet_nonempty dev hdev T price
  ⟨x.restrict H hHT, x, hx, rfl⟩

/-- For a valid device and absolutely summable price sequence, `infiniteOptSet` is nonempty. -/
theorem infiniteOptSet_nonempty (dev : Device) (hdev : dev.Valid) (price : ℕ → ℝ)
    (hprice : Summable (fun t ↦ |price t|)) :
    (infiniteOptSet dev price).Nonempty := by
  obtain ⟨x, hx, hx_max⟩ := (isCompact_infiniteFeasibleSet hdev.etaCharge_pos
    hdev.etaDischarge_pos).exists_isMaxOn (nonempty_infiniteFeasibleSet hdev)
    (continuousOn_infiniteSeriesObj_of_summable_price dev price hprice)
  exact ⟨x, hx, hx_max⟩

/-- For a valid device and absolutely summable price sequence, `infiniteOptDecisionSet` is
nonempty. -/
theorem infiniteOptDecisionSet_nonempty (dev : Device) (hdev : dev.Valid) (H : ℕ)
    (price : ℕ → ℝ) (hprice : Summable (fun t ↦ |price t|)) :
    (infiniteOptDecisionSet dev H price).Nonempty :=
  let ⟨x, hx⟩ := infiniteOptSet_nonempty dev hdev price hprice
  ⟨x.trunc H, x, hx, rfl⟩

/-! ### Forecast horizons and minimum forecast horizons -/

/-- Existential forecast-horizon predicate: a planning horizon `T ≥ H` is a forecast horizon for
`priceHat : Fin T → ℝ` if there exists a single `H`-step decision schedule
`z ∈ X_H(S(T, priceHat))` that belongs to `X_H(S(ℕ⁺, price))` for every absolutely summable
price extension `price` agreeing with `priceHat` on `Fin T`. -/
def IsForecastHorizon (dev : Device) (H T : ℕ) (hHT : H ≤ T) (priceHat : Fin T → ℝ) : Prop :=
  ∃ z ∈ finiteOptDecisionSet dev H T hHT priceHat,
    ∀ price : ℕ → ℝ, Summable (fun t ↦ |price t|) →
      (∀ t : Fin T, price t.1 = priceHat t) →
      z ∈ infiniteOptDecisionSet dev H price

theorem isForecastHorizon_iff (dev : Device) (H T : ℕ) (hHT : H ≤ T) (priceHat : Fin T → ℝ) :
    IsForecastHorizon dev H T hHT priceHat ↔
      ∃ z ∈ finiteOptDecisionSet dev H T hHT priceHat,
        ∀ price : ℕ → ℝ, Summable (fun t ↦ |price t|) →
          (∀ t : Fin T, price t.1 = priceHat t) →
          z ∈ infiniteOptDecisionSet dev H price :=
  Iff.rfl

/-- Subset forecast-horizon predicate matching the set-inclusion display
`X_H(S(T, priceHat)) ⊆ X_H(S(ℕ⁺, price))` for all absolutely summable extensions `price`. -/
def IsStrongForecastHorizon (dev : Device) (H T : ℕ) (hHT : H ≤ T) (priceHat : Fin T → ℝ) :
    Prop :=
  ∀ price : ℕ → ℝ, Summable (fun t ↦ |price t|) →
    (∀ t : Fin T, price t.1 = priceHat t) →
    finiteOptDecisionSet dev H T hHT priceHat ⊆ infiniteOptDecisionSet dev H price

theorem isStrongForecastHorizon_iff (dev : Device) (H T : ℕ) (hHT : H ≤ T)
    (priceHat : Fin T → ℝ) :
    IsStrongForecastHorizon dev H T hHT priceHat ↔
      ∀ price : ℕ → ℝ, Summable (fun t ↦ |price t|) →
        (∀ t : Fin T, price t.1 = priceHat t) →
        finiteOptDecisionSet dev H T hHT priceHat ⊆ infiniteOptDecisionSet dev H price :=
  Iff.rfl

/-- Any strong (subset) forecast horizon for a valid device is an existential forecast horizon. -/
theorem IsStrongForecastHorizon.isForecastHorizon {dev : Device} (hdev : dev.Valid)
    {H T : ℕ} {hHT : H ≤ T} {priceHat : Fin T → ℝ}
    (h : IsStrongForecastHorizon dev H T hHT priceHat) :
    IsForecastHorizon dev H T hHT priceHat :=
  let ⟨z, hz⟩ := finiteOptDecisionSet_nonempty dev hdev H T hHT priceHat
  ⟨z, hz, fun price hp hext ↦ h price hp hext hz⟩

/-- When `S(T, priceHat)` has a unique optimal `H`-step decision schedule, `IsForecastHorizon` and
`IsStrongForecastHorizon` are equivalent. -/
theorem isForecastHorizon_iff_isStrongForecastHorizon_of_subsingleton {dev : Device}
    (hdev : dev.Valid) {H T : ℕ} {hHT : H ≤ T} {priceHat : Fin T → ℝ}
    (huniq : (finiteOptDecisionSet dev H T hHT priceHat).Subsingleton) :
    IsForecastHorizon dev H T hHT priceHat ↔
      IsStrongForecastHorizon dev H T hHT priceHat := by
  refine ⟨fun ⟨z, hz, hfor⟩ price hp hext z' hz' ↦ ?_,
    fun h ↦ h.isForecastHorizon hdev⟩
  rw [huniq hz' hz]
  exact hfor price hp hext

/-- Helper: extending a finite schedule `x : Schedule T` greedily to an infinite feasible schedule
matches `x` on `Fin T` and agrees on states up to `T`. -/
theorem exists_infiniteFeasible_trunc_eq {dev : Device} (hdev : dev.Valid) {T : ℕ}
    {x : Schedule T} (hx : IsFeasible dev T x) :
    ∃ xInf : InfiniteSchedule, IsInfiniteFeasible dev xInf ∧ xInf.trunc T = x := by
  classical
  let step : ℝ → ℝ := fun s ↦
    max (-dev.pDischargeMax / dev.etaDischarge)
      (min (dev.etaCharge * dev.pChargeMax) ((dev.sMin - dev.rho * s) / dev.dt))
  have hstep_bounds : ∀ s : ℝ,
      -dev.pDischargeMax / dev.etaDischarge ≤ step s ∧
        step s ≤ dev.etaCharge * dev.pChargeMax := fun s ↦
    ⟨le_max_left _ _, max_le ((div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hdev.pDischargeMax_pos.le) hdev.etaDischarge_pos.le).trans
      (mul_nonneg hdev.etaCharge_pos.le hdev.pChargeMax_pos.le)) (min_le_left _ _)⟩
  have hstep_next : ∀ s : ℝ, dev.sMin ≤ s → s ≤ dev.sMax →
      dev.sMin ≤ dev.rho * s + dev.dt * step s ∧
        dev.rho * s + dev.dt * step s ≤ dev.sMax := by
    intro s hs1 hs2
    set uMin := -dev.pDischargeMax / dev.etaDischarge
    set uMax := dev.etaCharge * dev.pChargeMax
    set z := (dev.sMin - dev.rho * s) / dev.dt
    have hdtz : dev.dt * z = dev.sMin - dev.rho * s := mul_div_cancel₀ _ hdev.dt_pos.ne'
    refine ⟨?_, ?_⟩
    · by_cases hz : z ≤ uMax
      · linarith [mul_le_mul_of_nonneg_left (show z ≤ step s by
          change z ≤ max uMin (min uMax z); rw [min_eq_right hz]; exact le_max_right _ _)
          hdev.dt_pos.le]
      · linarith [mul_le_mul_of_nonneg_left (show uMax ≤ step s by
          change uMax ≤ max uMin (min uMax z)
          rw [min_eq_left (le_of_not_ge hz)]; exact le_max_right _ _) hdev.dt_pos.le,
          mul_le_mul_of_nonneg_left hs1 hdev.rho_pos.le, hdev.sMin_maintainable]
    · by_cases hcase : min uMax z ≤ uMin
      · have hs : step s = uMin := max_eq_left hcase
        have hdtu : dev.dt * uMin = -(dev.dt / dev.etaDischarge) * dev.pDischargeMax := by
          simp only [uMin]; ring
        rw [hs, hdtu]
        linarith [mul_le_mul_of_nonneg_left hs2 hdev.rho_pos.le, hdev.sMax_maintainable]
      · have hs : step s = min uMax z := max_eq_right (le_of_not_ge hcase)
        rw [hs]
        linarith [mul_le_mul_of_nonneg_left (min_le_right uMax z) hdev.dt_pos.le,
          hdev.sMin_le_sMax]
  let seqState : ℕ → ℝ := fun n ↦
    Nat.rec (x.state (Fin.last T)) (fun _ s ↦ dev.rho * s + dev.dt * step s) n
  have hseqState_bounds : ∀ n : ℕ, dev.sMin ≤ seqState n ∧ seqState n ≤ dev.sMax := by
    intro n
    induction n with
    | zero =>
      exact ⟨hx.sMin_le_state_all hdev.sMin_le_sInit (Fin.last T),
        hx.state_le_sMax_all hdev.sInit_le_sMax (Fin.last T)⟩
    | succ k ih => exact hstep_next _ ih.1 ih.2
  let xInf : InfiniteSchedule :=
    { pCharge := fun t ↦ if h : t < T then x.pCharge ⟨t, h⟩
        else max (step (seqState (t - T))) 0 / dev.etaCharge
      pDischarge := fun t ↦ if h : t < T then x.pDischarge ⟨t, h⟩
        else dev.etaDischarge * max (-step (seqState (t - T))) 0
      state := fun t ↦ if h : t ≤ T then x.state ⟨t, Nat.lt_succ_of_le h⟩
        else seqState (t - T) }
  have hc := hdev.etaCharge_pos
  have hd := hdev.etaDischarge_pos
  have hxInf_feas : IsInfiniteFeasible dev xInf := by
    refine ⟨by simpa [xInf] using hx.state_zero, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
      fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · by_cases ht1 : t + 1 ≤ T
      · have ht : t < T := ht1
        simpa [xInf, ht, ht1, ht.le] using hx.state_succ ⟨t, ht⟩
      · have hnt : ¬ t < T := by omega
        by_cases ht_eq : t = T
        · subst t
          have hsT : x.state ⟨T, Nat.lt_succ_of_le le_rfl⟩ = seqState 0 := rfl
          have hst : seqState (T + 1 - T) = dev.rho * seqState 0 + dev.dt * step (seqState 0) :=
            by simp [seqState]
          simp only [xInf, hnt, ↓reduceDIte, ht1, Nat.le_refl, tsub_self]
          rw [hst, ← hsT, mul_div_cancel₀ _ hc.ne', ← mul_assoc, one_div_mul_cancel hd.ne',
            one_mul, max_zero_sub_max_neg_zero_eq_self]
        · have hnt0 : ¬ t ≤ T := by omega
          have hsub : t + 1 - T = (t - T) + 1 := by omega
          simp only [xInf, hnt, ↓reduceDIte, ht1, hnt0, hsub]
          change seqState (t - T + 1) = _
          simp only [seqState]
          rw [mul_div_cancel₀ _ hc.ne', ← mul_assoc, one_div_mul_cancel hd.ne', one_mul,
            max_zero_sub_max_neg_zero_eq_self]
    · by_cases ht1 : t + 1 ≤ T
      · have ht : t < T := ht1
        simpa [xInf, ht1] using hx.sMin_le_state ⟨t, ht⟩
      · simpa [xInf, ht1] using (hseqState_bounds (t + 1 - T)).1
    · by_cases ht1 : t + 1 ≤ T
      · have ht : t < T := ht1
        simpa [xInf, ht1] using hx.state_le_sMax ⟨t, ht⟩
      · simpa [xInf, ht1] using (hseqState_bounds (t + 1 - T)).2
    · by_cases ht : t < T
      · simpa [xInf, ht] using hx.pCharge_nonneg ⟨t, ht⟩
      · simp only [xInf, ht, ↓reduceDIte]
        exact div_nonneg (le_max_right _ _) hc.le
    · by_cases ht : t < T
      · simpa [xInf, ht] using hx.pCharge_le_max ⟨t, ht⟩
      · simp only [xInf, ht, ↓reduceDIte]
        rw [div_le_iff₀' hc]
        exact max_le (hstep_bounds _).2 (mul_nonneg hc.le hdev.pChargeMax_pos.le)
    · by_cases ht : t < T
      · simpa [xInf, ht] using hx.pDischarge_nonneg ⟨t, ht⟩
      · simp only [xInf, ht, ↓reduceDIte]
        exact mul_nonneg hd.le (le_max_right _ _)
    · by_cases ht : t < T
      · simpa [xInf, ht] using hx.pDischarge_le_max ⟨t, ht⟩
      · simp only [xInf, ht, ↓reduceDIte]
        have hlb := (hstep_bounds (seqState (t - T))).1
        exact (mul_le_mul_of_nonneg_left (max_le (by rw [neg_div] at hlb; linarith)
          (div_nonneg hdev.pDischargeMax_pos.le hd.le)) hd.le).trans_eq
          (mul_div_cancel₀ _ hd.ne')
    · by_cases ht : t < T
      · simpa [xInf, ht] using hx.complementarity ⟨t, ht⟩
      · simp only [xInf, ht, ↓reduceDIte]
        set u := step (seqState (t - T))
        have hmul : max u 0 * max (-u) 0 = 0 := by
          rcases le_total u 0 with hu | hu <;> simp [hu]
        rw [show (max u 0 / dev.etaCharge) * (dev.etaDischarge * max (-u) 0) =
          (dev.etaDischarge / dev.etaCharge) * (max u 0 * max (-u) 0) by ring, hmul, mul_zero]
  refine ⟨xInf, hxInf_feas, ?_⟩
  ext t
  · simp [xInf, t.2]
  · simp [xInf, t.2]
  · simp [xInf, Nat.lt_succ_iff.mp t.2]

/-- Monotonicity of forecast horizons (`sec:setup`): if `T ≥ H` is a forecast horizon for
`priceHat` and `T' ≥ T` with `priceHat'` agreeing with `priceHat` on `Fin T`, then `T'` is also
a forecast horizon for `priceHat'`. -/
theorem IsForecastHorizon.mono {dev : Device} (hdev : dev.Valid)
    {H T T' : ℕ} (hHT : H ≤ T) (hTT' : T ≤ T')
    {priceHat : Fin T → ℝ} {priceHat' : Fin T' → ℝ}
    (hext : ∀ t : Fin T, priceHat' (Fin.castLE hTT' t) = priceHat t)
    (hfh : IsForecastHorizon dev H T hHT priceHat) :
    IsForecastHorizon dev H T' (hHT.trans hTT') priceHat' := by
  obtain ⟨z, _, hz_inf⟩ := hfh
  -- Extend `priceHat'` by zeros after `T'` to show `z` is optimal for `S(T', priceHat')`.
  let priceZero : ℕ → ℝ := fun t ↦ if h : t < T' then priceHat' ⟨t, h⟩ else 0
  have hpZ_sum : Summable (fun t ↦ |priceZero t|) := by
    refine summable_of_ne_finset_zero (s := Finset.range T') fun t ht ↦ ?_
    have hnt : ¬ t < T' := by simpa [Finset.mem_range] using ht
    simp [priceZero, hnt]
  have hpZ_ext : ∀ t : Fin T, priceZero t.1 = priceHat t := fun t ↦ by
    have ht : t.1 < T' := lt_of_lt_of_le t.2 hTT'
    simp only [priceZero, ht, ↓reduceDIte]
    exact hext t
  obtain ⟨xInf, ⟨hxInf_feas, hxInf_max⟩, hxInf_trunc⟩ := hz_inf priceZero hpZ_sum hpZ_ext
  have hz_fin : z ∈ finiteOptDecisionSet dev H T' (hHT.trans hTT') priceHat' := by
    refine ⟨xInf.trunc T', ⟨hxInf_feas.trunc T', ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨yInf, hyInf_feas, hyInf_trunc⟩ := exists_infiniteFeasible_trunc_eq hdev hy
      have hmax : infiniteSeriesObj dev priceZero yInf ≤ infiniteSeriesObj dev priceZero xInf :=
        hxInf_max hyInf_feas
      have hsum_x := summable_infiniteObj_of_summable_price dev priceZero hpZ_sum hxInf_feas
      have hsum_y := summable_infiniteObj_of_summable_price dev priceZero hpZ_sum hyInf_feas
      simp only [infiniteSeriesObj_def] at hmax
      rw [← hsum_y.sum_add_tsum_nat_add T', ← hsum_x.sum_add_tsum_nat_add T'] at hmax
      have htail0 : ∀ w : InfiniteSchedule,
          (∑' k : ℕ, dev.dt * priceZero (k + T') * (w.pDischarge (k + T') - w.pCharge (k + T')))
            = 0 := fun w ↦
        (tsum_congr fun k ↦ by
          have hnt : ¬ k + T' < T' := by omega
          simp [priceZero, hnt]).trans tsum_zero
      rw [htail0 yInf, htail0 xInf, add_zero, add_zero] at hmax
      have hhead_eq : ∀ w : InfiniteSchedule,
          (∑ t ∈ Finset.range T', dev.dt * priceZero t * (w.pDischarge t - w.pCharge t)) =
            objective dev T' priceHat' (w.trunc T') := fun w ↦ by
        rw [← Fin.sum_univ_eq_sum_range, objective_def]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp [priceZero, t.2]
      rw [hhead_eq yInf, hhead_eq xInf, hyInf_trunc] at hmax
      exact hmax
    · rw [← hxInf_trunc]; rfl
  refine ⟨z, hz_fin, fun price hp hext' ↦ hz_inf price hp fun t ↦ ?_⟩
  rw [← hext t]
  exact hext' (Fin.castLE hTT' t)

/-- Minimum forecast horizon (`Definition (Minimum forecast horizon)`): `T ≥ H` is a minimum
forecast horizon for `priceHat : Fin T → ℝ` if `T` is a forecast horizon for `priceHat` and no
shorter planning horizon `T'` with `H ≤ T' < T` is a forecast horizon for the restricted forecast
on `Fin T'`. -/
def IsMinForecastHorizon (dev : Device) (H T : ℕ) (hHT : H ≤ T) (priceHat : Fin T → ℝ) : Prop :=
  IsForecastHorizon dev H T hHT priceHat ∧
    ∀ T' : ℕ, ∀ hHT' : H ≤ T', ∀ hTT' : T' < T,
      ¬ IsForecastHorizon dev H T' hHT' (fun t : Fin T' ↦ priceHat (Fin.castLE hTT'.le t))

theorem isMinForecastHorizon_iff (dev : Device) (H T : ℕ) (hHT : H ≤ T)
    (priceHat : Fin T → ℝ) :
    IsMinForecastHorizon dev H T hHT priceHat ↔
      IsForecastHorizon dev H T hHT priceHat ∧
        ∀ T' : ℕ, ∀ hHT' : H ≤ T', ∀ hTT' : T' < T,
          ¬ IsForecastHorizon dev H T' hHT' (fun t : Fin T' ↦ priceHat (Fin.castLE hTT'.le t)) :=
  Iff.rfl

/-- Every forecast horizon `T ≥ H` contains a minimum forecast horizon `T' ∈ [H, T]`. -/
theorem exists_isMinForecastHorizon_of_isForecastHorizon {dev : Device} {H T : ℕ} {hHT : H ≤ T}
    {priceHat : Fin T → ℝ} (hfh : IsForecastHorizon dev H T hHT priceHat) :
    ∃ (T' : ℕ) (hHT' : H ≤ T') (hT'T : T' ≤ T),
      IsMinForecastHorizon dev H T' hHT' (fun t : Fin T' ↦ priceHat (Fin.castLE hT'T t)) := by
  classical
  let P : ℕ → Prop := fun T' ↦ ∃ (h1 : H ≤ T') (h2 : T' ≤ T),
    IsForecastHorizon dev H T' h1 (fun t : Fin T' ↦ priceHat (Fin.castLE h2 t))
  have hex : ∃ T', P T' := ⟨T, hHT, le_rfl, hfh⟩
  obtain ⟨hHT', hT'T, hfh'⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hHT', hT'T, hfh', fun T'' hHT'' hlt hbad ↦ ?_⟩
  exact Nat.find_min hex hlt ⟨hHT'', hlt.le.trans hT'T, hbad⟩

/-! ### Fixed-endpoint optimal sets `X^*`, `\underline{X}`, and `\overline{X}` -/

/-- Set of optimal schedules for `F(T, C, sEnd)` with fixed terminal state `sEnd`. -/
def fixedEndOptSet (dev : Device) (T : ℕ) (price : Fin T → ℝ) (sEnd : ℝ) : Set (Schedule T) :=
  {x | IsFeasible dev T x ∧ x.state (Fin.last T) = sEnd ∧
    IsMaxOn (objective dev T price)
      {y | IsFeasibleFrom dev dev.sInit T y ∧ y.state (Fin.last T) = sEnd} x}

@[simp, grind =]
theorem mem_fixedEndOptSet_iff {dev : Device} {T : ℕ} {price : Fin T → ℝ} {sEnd : ℝ}
    {x : Schedule T} :
    x ∈ fixedEndOptSet dev T price sEnd ↔
      IsFeasible dev T x ∧ x.state (Fin.last T) = sEnd ∧
        IsMaxOn (objective dev T price)
          {y | IsFeasibleFrom dev dev.sInit T y ∧ y.state (Fin.last T) = sEnd} x :=
  Iff.rfl

/-- Set `\underline{X}` of optimal schedules for `F(T, C, minReachable dev T)`. -/
noncomputable def minEndOptSet (dev : Device) (T : ℕ) (price : Fin T → ℝ) : Set (Schedule T) :=
  fixedEndOptSet dev T price (minReachable dev T)

@[simp, grind =]
theorem mem_minEndOptSet_iff {dev : Device} {T : ℕ} {price : Fin T → ℝ} {x : Schedule T} :
    x ∈ minEndOptSet dev T price ↔ x ∈ fixedEndOptSet dev T price (minReachable dev T) :=
  Iff.rfl

/-- Set `\overline{X}` of optimal schedules for `F(T, C, maxReachable dev T)`. -/
noncomputable def maxEndOptSet (dev : Device) (T : ℕ) (price : Fin T → ℝ) : Set (Schedule T) :=
  fixedEndOptSet dev T price (maxReachable dev T)

@[simp, grind =]
theorem mem_maxEndOptSet_iff {dev : Device} {T : ℕ} {price : Fin T → ℝ} {x : Schedule T} :
    x ∈ maxEndOptSet dev T price ↔ x ∈ fixedEndOptSet dev T price (maxReachable dev T) :=
  Iff.rfl

/-- Every reachable terminal state `sEnd ∈ [minReachable dev T, maxReachable dev T]` has a
nonempty fixed-endpoint optimal set `fixedEndOptSet dev T price sEnd`. -/
theorem exists_mem_fixedEndOptSet (dev : Device) (hdev : dev.Valid) (T : ℕ) (price : Fin T → ℝ)
    {sEnd : ℝ} (hsEnd : sEnd ∈ Set.Icc (minReachable dev T) (maxReachable dev T)) :
    (fixedEndOptSet dev T price sEnd).Nonempty := by
  obtain ⟨x₀, hx₀_feas, hx₀_end⟩ := exists_isFeasible_state_eq_of_mem_Icc hdev T hsEnd
  obtain ⟨x, ⟨hx_feas, hx_end⟩, hx_max⟩ :=
    (isCompact_feasibleFromSet_fixedEnd hdev.etaCharge_pos hdev.etaDischarge_pos
      dev.sInit sEnd T).exists_isMaxOn ⟨x₀, hx₀_feas, hx₀_end⟩
      (continuous_objective dev T price).continuousOn
  exact ⟨x, hx_feas, hx_end, hx_max⟩

/-- For a valid device, `\underline{X} = minEndOptSet dev T price` is nonempty. -/
theorem exists_mem_minEndOptSet (dev : Device) (hdev : dev.Valid) (T : ℕ) (price : Fin T → ℝ) :
    (minEndOptSet dev T price).Nonempty :=
  exists_mem_fixedEndOptSet dev hdev T price ⟨le_rfl, minReachable_le_maxReachable hdev T⟩

/-- For a valid device, `\overline{X} = maxEndOptSet dev T price` is nonempty. -/
theorem exists_mem_maxEndOptSet (dev : Device) (hdev : dev.Valid) (T : ℕ) (price : Fin T → ℝ) :
    (maxEndOptSet dev T price).Nonempty :=
  exists_mem_fixedEndOptSet dev hdev T price ⟨minReachable_le_maxReachable hdev T, le_rfl⟩

/-- Any optimal schedule of `S(T, C)` belongs to
`fixedEndOptSet dev T price (x.state (Fin.last T))`. -/
theorem finiteOptSet.mem_fixedEndOptSet {dev : Device} {T : ℕ} {price : Fin T → ℝ}
    {x : Schedule T} (hx : x ∈ finiteOptSet dev T price) :
    x ∈ fixedEndOptSet dev T price (x.state (Fin.last T)) :=
  ⟨hx.1, rfl, fun _ hy ↦ hx.2 hy.1⟩

/-- Truncating an optimal infinite-horizon schedule `x` at step `T` yields an optimal
fixed-endpoint schedule in `fixedEndOptSet dev T (fun t ↦ price t.1) (x.state T)`. -/
theorem infiniteOptSet.trunc_mem_fixedEndOptSet {dev : Device} {price : ℕ → ℝ}
    (hprice : Summable (fun t ↦ |price t|)) {x : InfiniteSchedule}
    (hx : x ∈ infiniteOptSet dev price) (T : ℕ) :
    x.trunc T ∈ fixedEndOptSet dev T (fun t : Fin T ↦ price t.1) (x.state T) := by
  refine ⟨hx.1.trunc T, rfl, ?_⟩
  rintro y ⟨hy_feas, hy_end⟩
  let yInf : InfiniteSchedule :=
    { pCharge := fun t ↦ if h : t < T then y.pCharge ⟨t, h⟩ else x.pCharge t
      pDischarge := fun t ↦ if h : t < T then y.pDischarge ⟨t, h⟩ else x.pDischarge t
      state := fun t ↦ if h : t ≤ T then y.state ⟨t, Nat.lt_succ_of_le h⟩ else x.state t }
  have hyInf_feas : IsInfiniteFeasible dev yInf := by
    refine ⟨by simpa [yInf] using hy_feas.state_zero, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
      fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · by_cases ht1 : t + 1 ≤ T
      · have ht : t < T := ht1
        simpa [yInf, ht, ht1, ht.le] using hy_feas.state_succ ⟨t, ht⟩
      · have hnt : ¬ t < T := by omega
        by_cases ht_eq : t = T
        · subst t
          have hst : y.state ⟨T, Nat.lt_succ_of_le le_rfl⟩ = x.state T := by
            simpa [Fin.last] using hy_end
          have hnt1 : ¬ T + 1 ≤ T := by omega
          simp only [yInf, hnt, ↓reduceDIte, hnt1, le_rfl]
          rw [hst]
          exact hx.1.state_succ T
        · have hnt0 : ¬ t ≤ T := by omega
          have hnt1 : ¬ t + 1 ≤ T := ht1
          simpa [yInf, hnt, hnt0, hnt1] using hx.1.state_succ t
    · by_cases ht1 : t + 1 ≤ T
      · have ht : t < T := ht1
        simpa [yInf, ht1] using hy_feas.sMin_le_state ⟨t, ht⟩
      · simpa [yInf, ht1] using hx.1.sMin_le_state t
    · by_cases ht1 : t + 1 ≤ T
      · have ht : t < T := ht1
        simpa [yInf, ht1] using hy_feas.state_le_sMax ⟨t, ht⟩
      · simpa [yInf, ht1] using hx.1.state_le_sMax t
    · by_cases ht : t < T
      · simpa [yInf, ht] using hy_feas.pCharge_nonneg ⟨t, ht⟩
      · simpa [yInf, ht] using hx.1.pCharge_nonneg t
    · by_cases ht : t < T
      · simpa [yInf, ht] using hy_feas.pCharge_le_max ⟨t, ht⟩
      · simpa [yInf, ht] using hx.1.pCharge_le_max t
    · by_cases ht : t < T
      · simpa [yInf, ht] using hy_feas.pDischarge_nonneg ⟨t, ht⟩
      · simpa [yInf, ht] using hx.1.pDischarge_nonneg t
    · by_cases ht : t < T
      · simpa [yInf, ht] using hy_feas.pDischarge_le_max ⟨t, ht⟩
      · simpa [yInf, ht] using hx.1.pDischarge_le_max t
    · by_cases ht : t < T
      · simpa [yInf, ht] using hy_feas.complementarity ⟨t, ht⟩
      · simpa [yInf, ht] using hx.1.complementarity t
  have hmax : infiniteSeriesObj dev price yInf ≤ infiniteSeriesObj dev price x := hx.2 hyInf_feas
  have hsum_x := summable_infiniteObj_of_summable_price dev price hprice hx.1
  have hsum_y := summable_infiniteObj_of_summable_price dev price hprice hyInf_feas
  simp only [infiniteSeriesObj_def] at hmax
  rw [← hsum_y.sum_add_tsum_nat_add T, ← hsum_x.sum_add_tsum_nat_add T] at hmax
  have htail : (∑' k : ℕ, dev.dt * price (k + T) *
      (yInf.pDischarge (k + T) - yInf.pCharge (k + T))) =
      ∑' k : ℕ, dev.dt * price (k + T) * (x.pDischarge (k + T) - x.pCharge (k + T)) := by
    refine tsum_congr fun k ↦ ?_
    have hk : ¬ (k + T < T) := by omega
    simp [yInf, hk]
  rw [htail] at hmax
  have hhead : ∑ t ∈ Finset.range T, dev.dt * price t * (yInf.pDischarge t - yInf.pCharge t) ≤
      ∑ t ∈ Finset.range T, dev.dt * price t * (x.pDischarge t - x.pCharge t) := by linarith
  have hly : ∑ t ∈ Finset.range T, dev.dt * price t * (yInf.pDischarge t - yInf.pCharge t) =
      objective dev T (fun t : Fin T ↦ price t.1) y := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [yInf, t.2]
  have hlx : ∑ t ∈ Finset.range T, dev.dt * price t * (x.pDischarge t - x.pCharge t) =
      objective dev T (fun t : Fin T ↦ price t.1) (x.trunc T) := by
    rw [← infinitePartialObj_eq_objective_trunc, infinitePartialObj_def]
  change objective dev T (fun t : Fin T ↦ price t.1) y ≤
    objective dev T (fun t : Fin T ↦ price t.1) (x.trunc T)
  linarith

/-! ### Analytical lower-bound functional `eq:cond2` and suboptimality bound `eq:subopt1` -/

/-- Three-term price-independent analytical necessary-condition expression for forecast horizons. -/
noncomputable def necessaryCondVal (dev : Device) (H T : ℕ) : ℝ :=
  min
    (dev.sMax - dev.sMin - (∑ t ∈ Finset.range (T - H), dev.rho ^ t) *
      (dev.dt * dev.etaCharge * dev.pChargeMax + (dev.dt / dev.etaDischarge) * dev.pDischargeMax))
    (min
      (dev.rho ^ T * dev.sInit - dev.sMin +
        dev.dt * dev.etaCharge * dev.pChargeMax * (∑ t ∈ Finset.Ico (T - H) T, dev.rho ^ t) -
        (dev.dt / dev.etaDischarge) * dev.pDischargeMax *
          (∑ t ∈ Finset.range (T - H), dev.rho ^ t))
      (dev.sMax - dev.rho ^ T * dev.sInit -
        dev.dt * dev.etaCharge * dev.pChargeMax * (∑ t ∈ Finset.range (T - H), dev.rho ^ t) +
        (dev.dt / dev.etaDischarge) * dev.pDischargeMax *
          (∑ t ∈ Finset.Ico (T - H) T, dev.rho ^ t)))

theorem necessaryCondVal_def (dev : Device) (H T : ℕ) :
    necessaryCondVal dev H T = min
      (dev.sMax - dev.sMin - (∑ t ∈ Finset.range (T - H), dev.rho ^ t) *
        (dev.dt * dev.etaCharge * dev.pChargeMax +
          (dev.dt / dev.etaDischarge) * dev.pDischargeMax))
      (min
        (dev.rho ^ T * dev.sInit - dev.sMin +
          dev.dt * dev.etaCharge * dev.pChargeMax * (∑ t ∈ Finset.Ico (T - H) T, dev.rho ^ t) -
          (dev.dt / dev.etaDischarge) * dev.pDischargeMax *
            (∑ t ∈ Finset.range (T - H), dev.rho ^ t))
        (dev.sMax - dev.rho ^ T * dev.sInit -
          dev.dt * dev.etaCharge * dev.pChargeMax * (∑ t ∈ Finset.range (T - H), dev.rho ^ t) +
          (dev.dt / dev.etaDischarge) * dev.pDischargeMax *
            (∑ t ∈ Finset.Ico (T - H) T, dev.rho ^ t))) := by
  simp only [necessaryCondVal]

/-- Suboptimality upper bound expression with discharging efficiency on the upper deficit branch. -/
noncomputable def suboptBoundPaper (dev : Device) (cMin cMax sLowH sHighH sH zOptDH zDH : ℝ) :
    ℝ :=
  zOptDH - zDH + max (-cMin * (1 / dev.etaCharge) * (sH - sLowH))
    (cMax * dev.etaDischarge * (sHighH - sH))

theorem suboptBoundPaper_def (dev : Device) (cMin cMax sLowH sHighH sH zOptDH zDH : ℝ) :
    suboptBoundPaper dev cMin cMax sLowH sHighH sH zOptDH zDH =
      zOptDH - zDH + max (-cMin * (1 / dev.etaCharge) * (sH - sLowH))
        (cMax * dev.etaDischarge * (sHighH - sH)) := by
  simp only [suboptBoundPaper]

/-- General suboptimality bound expression valid even when `dev.sMin > 0` and `dev.rho < 1`. -/
noncomputable def suboptBoundGeneral (dev : Device) (cMin cMax sLowH sHighH sH zOptDH zDH : ℝ) :
    ℝ :=
  zOptDH - zDH + max (-cMin * (1 / dev.etaCharge) * (sH - sLowH))
    (cMax * (1 / dev.etaCharge) * (sHighH - sH))

theorem suboptBoundGeneral_def (dev : Device) (cMin cMax sLowH sHighH sH zOptDH zDH : ℝ) :
    suboptBoundGeneral dev cMin cMax sLowH sHighH sH zOptDH zDH =
      zOptDH - zDH + max (-cMin * (1 / dev.etaCharge) * (sH - sLowH))
        (cMax * (1 / dev.etaCharge) * (sHighH - sH)) := by
  simp only [suboptBoundGeneral]

/-! ### Benchmark storage devices (`tab:data_stg`) -/

/-- Fast benchmark storage device (`10` kWh capacity, `0.9` efficiencies, lossless retention),
initialized at half capacity. -/
noncomputable def fastStorageDevice : Device :=
  ⟨1, 0, 10, 5, 1, 1, 1, 9 / 10, 9 / 10⟩

theorem fastStorageDevice_def :
    fastStorageDevice = ⟨1, 0, 10, 5, 1, 1, 1, 9 / 10, 9 / 10⟩ := by
  simp only [fastStorageDevice]

/-- Fast low-efficiency benchmark storage device (`10` kWh capacity, `0.6` efficiencies, lossless
retention), initialized at half capacity. -/
noncomputable def fastStorageLowEffDevice : Device :=
  ⟨1, 0, 10, 5, 3 / 2, 7 / 10, 1, 3 / 5, 3 / 5⟩

theorem fastStorageLowEffDevice_def :
    fastStorageLowEffDevice = ⟨1, 0, 10, 5, 3 / 2, 7 / 10, 1, 3 / 5, 3 / 5⟩ := by
  simp only [fastStorageLowEffDevice]

/-- Slow lossless benchmark storage device (`50` kWh capacity, `0.9` efficiencies, `rho = 1`),
initialized at half capacity. -/
noncomputable def slowStorageDevice : Device :=
  ⟨1, 0, 50, 25, 1, 1, 1, 9 / 10, 9 / 10⟩

theorem slowStorageDevice_def :
    slowStorageDevice = ⟨1, 0, 50, 25, 1, 1, 1, 9 / 10, 9 / 10⟩ := by
  simp only [slowStorageDevice]

/-- Slow leaky benchmark storage device (`50` kWh capacity, `0.9` efficiencies, `rho = 0.99`),
initialized at half capacity. -/
noncomputable def slowStorageLeakageDevice : Device :=
  ⟨1, 0, 50, 25, 1, 1, 99 / 100, 9 / 10, 9 / 10⟩

theorem slowStorageLeakageDevice_def :
    slowStorageLeakageDevice = ⟨1, 0, 50, 25, 1, 1, 99 / 100, 9 / 10, 9 / 10⟩ := by
  simp only [slowStorageLeakageDevice]

/-- All four benchmark storage devices satisfy `Device.Valid`. -/
theorem table1Devices_valid :
    fastStorageDevice.Valid ∧ fastStorageLowEffDevice.Valid ∧
      slowStorageDevice.Valid ∧ slowStorageLeakageDevice.Valid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Device.Valid.of_rho_eq_one ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ <;>
      norm_num [fastStorageDevice]
  · refine Device.Valid.of_rho_eq_one ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ <;>
      norm_num [fastStorageLowEffDevice]
  · refine Device.Valid.of_rho_eq_one ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ <;>
      norm_num [slowStorageDevice]
  · refine Device.Valid.of_sMin_le_zero ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [slowStorageLeakageDevice]

end Papers.arxiv_2411_17463
