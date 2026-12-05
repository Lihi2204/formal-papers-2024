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
public import Papers.arxiv_2411_17463.Defs
public import Papers.arxiv_2411_17463.ForecastHorizon

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2411_17463.PerturbationDefs
import Papers.arxiv_2411_17463.PerturbationStep

/-!
# Non-Existence of Finite Forecast Horizons (Section 3.3 and Figure 2)

Formalizes the counterexample family and concrete realization from Section 3.3 (`sec:existence`)
and `figures/soe_ex.tex` of Prat, Lusby, Morales, Pineda, and Pinson
(`arXiv:2411.17463`), proving that under lossless retention (`dev.rho = 1`), imperfect round-trip
conversion (`dev.roundTripEff < 1`), strictly interior initial state, and prices strictly trapped
between `dev.roundTripEff * price 0` and `price 0`, no finite planning horizon `T ≥ 1` is a
forecast horizon, under standard Lean axioms.

## Main declarations

- **Extreme lower- and upper-endpoint trajectories (`figures/soe_ex.tex`)**:
  `Papers.arxiv_2411_17463.nonExistenceBlueSchedule`,
  `Papers.arxiv_2411_17463.nonExistenceRedSchedule`.
- **General and concrete non-existence theorems (`sec:existence`)**:
  `Papers.arxiv_2411_17463.nonExistenceExample`,
  `Papers.arxiv_2411_17463.nonExistenceExample_concrete`.

## Source correspondence

- `sections/3-prop.tex` (`sec:existence`, `fig:existence` at
  L58--87).
- `figures/soe_ex.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_17463

open EnergyStorage

/-! ### Non-existence of finite forecast horizons -/

/-- Extreme lower-endpoint schedule that discharges from `dev.sInit` to `dev.sMin` at step `0`
and remains at `dev.sMin` thereafter. -/
noncomputable def nonExistenceBlueSchedule (dev : Device) (T : ℕ) : Schedule T where
  pCharge _ := 0
  pDischarge t := if t.1 = 0 then (dev.etaDischarge / dev.dt) * (dev.sInit - dev.sMin) else 0
  state k := if k.1 = 0 then dev.sInit else dev.sMin

/-- Unapplied structural equation for `nonExistenceBlueSchedule`. -/
theorem nonExistenceBlueSchedule_def (dev : Device) (T : ℕ) :
    nonExistenceBlueSchedule dev T =
      ⟨fun _ ↦ 0,
        fun t ↦ if t.1 = 0 then (dev.etaDischarge / dev.dt) * (dev.sInit - dev.sMin) else 0,
        fun k ↦ if k.1 = 0 then dev.sInit else dev.sMin⟩ := by
  simp only [nonExistenceBlueSchedule]

/-- Extreme upper-endpoint schedule that remains at `dev.sInit` through step `T - 1` and charges
to `dev.sMax` at the final step `T - 1`. -/
noncomputable def nonExistenceRedSchedule (dev : Device) (T : ℕ) : Schedule T where
  pCharge t := if t.1 + 1 = T then (dev.sMax - dev.sInit) / (dev.dt * dev.etaCharge) else 0
  pDischarge _ := 0
  state k := if k.1 = T then dev.sMax else dev.sInit

/-- Unapplied structural equation for `nonExistenceRedSchedule`. -/
theorem nonExistenceRedSchedule_def (dev : Device) (T : ℕ) :
    nonExistenceRedSchedule dev T =
      ⟨fun t ↦ if t.1 + 1 = T then (dev.sMax - dev.sInit) / (dev.dt * dev.etaCharge) else 0,
        fun _ ↦ 0,
        fun k ↦ if k.1 = T then dev.sMax else dev.sInit⟩ := by
  simp only [nonExistenceRedSchedule]

private lemma isFeasible_nonExistenceBlueSchedule {dev : Device} (hdev : dev.Valid)
    (hrho : dev.rho = 1) (hD_full : dev.sMax - dev.sMin ≤ (dev.dt / dev.etaDischarge) *
      dev.pDischargeMax) (T : ℕ) :
    IsFeasible dev T (nonExistenceBlueSchedule dev T) := by
  have hdt := hdev.dt_pos
  have hd := hdev.etaDischarge_pos
  refine ⟨by simp [nonExistenceBlueSchedule_def], fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun _ ↦ le_rfl, fun _ ↦ hdev.pChargeMax_pos.le, fun t ↦ ?_, fun t ↦ ?_,
    fun _ ↦ by simp [nonExistenceBlueSchedule_def]⟩
  · simp only [nonExistenceBlueSchedule_def, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Fin.val_castSucc, hrho, one_mul, mul_zero, zero_sub]
    split_ifs with ht0
    · have hdt0 := hdt.ne'
      have hd0 := hd.ne'
      field_simp
      ring
    · ring
  · simp [nonExistenceBlueSchedule_def]
  · simp [nonExistenceBlueSchedule_def, hdev.sMin_le_sMax]
  · simp only [nonExistenceBlueSchedule_def]
    split_ifs
    · exact mul_nonneg (div_pos hd hdt).le (sub_nonneg.mpr hdev.sMin_le_sInit)
    · exact le_rfl
  · simp only [nonExistenceBlueSchedule_def]
    split_ifs
    · have h1 : dev.sInit - dev.sMin ≤ (dev.dt / dev.etaDischarge) * dev.pDischargeMax :=
        (sub_le_sub_right hdev.sInit_le_sMax _).trans hD_full
      calc
        (dev.etaDischarge / dev.dt) * (dev.sInit - dev.sMin) ≤
            (dev.etaDischarge / dev.dt) * ((dev.dt / dev.etaDischarge) * dev.pDischargeMax) :=
          mul_le_mul_of_nonneg_left h1 (div_pos hd hdt).le
        _ = dev.pDischargeMax := by
          have hdt0 := hdt.ne'
          have hd0 := hd.ne'
          field_simp
    · exact hdev.pDischargeMax_pos.le

private lemma isFeasible_nonExistenceRedSchedule {dev : Device} (hdev : dev.Valid)
    (hrho : dev.rho = 1) (hC_full : dev.sMax - dev.sMin ≤ dev.dt * dev.etaCharge * dev.pChargeMax)
    {T : ℕ} (h1T : 1 ≤ T) :
    IsFeasible dev T (nonExistenceRedSchedule dev T) := by
  have hdt := hdev.dt_pos
  have hc := hdev.etaCharge_pos
  have hT0 : 0 ≠ T := by omega
  refine ⟨by simp [nonExistenceRedSchedule_def, hT0], fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun _ ↦ le_rfl, fun _ ↦ hdev.pDischargeMax_pos.le,
    fun _ ↦ by simp [nonExistenceRedSchedule_def]⟩
  · have hlt : t.1 ≠ T := t.2.ne
    simp only [nonExistenceRedSchedule_def, Fin.val_succ, Fin.val_castSucc, hlt, ↓reduceIte,
      hrho, one_mul, mul_zero, sub_zero]
    split_ifs with htlast
    · have hdt0 := hdt.ne'
      have hc0 := hc.ne'
      field_simp
      ring
    · ring
  · simp only [nonExistenceRedSchedule_def]
    split_ifs
    · exact hdev.sMin_le_sMax
    · exact hdev.sMin_le_sInit
  · simp only [nonExistenceRedSchedule_def]
    split_ifs
    · exact le_rfl
    · exact hdev.sInit_le_sMax
  · simp only [nonExistenceRedSchedule_def]
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr hdev.sInit_le_sMax) (mul_pos hdt hc).le
    · exact le_rfl
  · simp only [nonExistenceRedSchedule_def]
    split_ifs
    · rw [div_le_iff₀ (mul_pos hdt hc)]
      have h1 : dev.sMax - dev.sInit ≤ dev.dt * dev.etaCharge * dev.pChargeMax :=
        (sub_le_sub_left hdev.sMin_le_sInit _).trans hC_full
      linarith
    · exact hdev.pChargeMax_pos.le

private lemma minReachable_eq_sMin_of_full {dev : Device} (hdev : dev.Valid) (hrho : dev.rho = 1)
    (hD_full : dev.sMax - dev.sMin ≤ (dev.dt / dev.etaDischarge) * dev.pDischargeMax)
    {T : ℕ} (h1T : 1 ≤ T) :
    minReachable dev T = dev.sMin := by
  have hfeas := isFeasible_nonExistenceBlueSchedule hdev hrho hD_full T
  have hlast : (nonExistenceBlueSchedule dev T).state (Fin.last T) = dev.sMin := by
    have hne : T ≠ 0 := by omega
    simp [nonExistenceBlueSchedule_def, Fin.last, hne]
  have hge : dev.sMin ≤ minReachable dev T := by
    rw [minReachable_def, minReachableFrom_def]
    exact le_max_left _ _
  exact le_antisymm ((minReachable_le_state_last hdev hfeas).trans_eq hlast) hge

private lemma maxReachable_eq_sMax_of_full {dev : Device} (hdev : dev.Valid) (hrho : dev.rho = 1)
    (hC_full : dev.sMax - dev.sMin ≤ dev.dt * dev.etaCharge * dev.pChargeMax)
    {T : ℕ} (h1T : 1 ≤ T) :
    maxReachable dev T = dev.sMax := by
  have hfeas := isFeasible_nonExistenceRedSchedule hdev hrho hC_full h1T
  have hlast : (nonExistenceRedSchedule dev T).state (Fin.last T) = dev.sMax := by
    simp [nonExistenceRedSchedule_def, Fin.last]
  have hle : maxReachable dev T ≤ dev.sMax := by
    rw [maxReachable_def]
    exact maxReachableFrom_le_sMax dev dev.sInit T
  exact le_antisymm hle (hlast ▸ state_last_le_maxReachable hdev hfeas)

private lemma state_last_sub_state_zero_eq_sum {dev : Device} (hrho : dev.rho = 1)
    {T : ℕ} {y : Schedule T} (hy : IsFeasibleFrom dev dev.sInit T y) :
    y.state (Fin.last T) - dev.sInit =
      ∑ t : Fin T,
        dev.dt * (dev.etaCharge * y.pCharge t - (1 / dev.etaDischarge) * y.pDischarge t) := by
  have h := state_last_eq_sum dev y hy.state_succ
  simp only [hrho, one_pow, one_mul, hy.state_zero, Finset.mul_sum] at h
  linarith

/-- Under lossless retention (`dev.rho = 1`), imperfect round-trip conversion
(`dev.roundTripEff < 1`), strictly interior initial state (`dev.sMin < dev.sInit < dev.sMax`),
one-step full charge/discharge capability, and prices satisfying `0 < price 0` and
`dev.roundTripEff * price 0 < price t < price 0` for all `t ≥ 1`, every planning horizon `T ≥ 1`
satisfies:
1. every `xLow ∈ minEndOptSet dev T (fun t ↦ price t.1)` reaches `dev.sMin` at step `1`,
2. every `xHigh ∈ maxEndOptSet dev T (fun t ↦ price t.1)` maintains at least `dev.sInit` at
   step `1`, and
3. `T` is not a forecast horizon for decision horizon `H = 1`. -/
theorem nonExistenceExample {dev : Device} (hdev : dev.Valid) (hrho : dev.rho = 1)
    (hη : dev.roundTripEff < 1) (hsInit_gt : dev.sMin < dev.sInit)
    (hsInit_lt : dev.sInit < dev.sMax)
    (hC_full : dev.sMax - dev.sMin ≤ dev.dt * dev.etaCharge * dev.pChargeMax)
    (hD_full : dev.sMax - dev.sMin ≤ (dev.dt / dev.etaDischarge) * dev.pDischargeMax)
    {price : ℕ → ℝ} (hp0 : 0 < price 0)
    (hpt : ∀ t : ℕ, 1 ≤ t → dev.roundTripEff * price 0 < price t ∧ price t < price 0)
    (T : ℕ) (h1T : 1 ≤ T) :
    (∀ xLow ∈ minEndOptSet dev T (fun t : Fin T ↦ price t.1),
      xLow.state ⟨1, Nat.lt_succ_of_le h1T⟩ = dev.sMin) ∧
    (∀ xHigh ∈ maxEndOptSet dev T (fun t : Fin T ↦ price t.1),
      dev.sInit ≤ xHigh.state ⟨1, Nat.lt_succ_of_le h1T⟩) ∧
    ¬ IsForecastHorizon dev 1 T h1T (fun t : Fin T ↦ price t.1) := by
  let priceHat : Fin T → ℝ := fun t ↦ price t.1
  have hminR := minReachable_eq_sMin_of_full hdev hrho hD_full h1T
  have hmaxR := maxReachable_eq_sMax_of_full hdev hrho hC_full h1T
  have hxBlue_feas := isFeasible_nonExistenceBlueSchedule hdev hrho hD_full T
  have hxBlue_end : (nonExistenceBlueSchedule dev T).state (Fin.last T) = dev.sMin := by
    have hne : T ≠ 0 := by omega
    simp [nonExistenceBlueSchedule_def, Fin.last, hne]
  have hxBlue_obj : objective dev T priceHat (nonExistenceBlueSchedule dev T) =
      price 0 * dev.etaDischarge * (dev.sInit - dev.sMin) := by
    rw [objective_def]
    let t0 : Fin T := ⟨0, h1T⟩
    rw [Finset.sum_eq_single t0]
    · simp only [nonExistenceBlueSchedule_def, t0, ↓reduceIte, sub_zero, priceHat]
      have hdt0 := hdev.dt_pos.ne'
      field_simp
    · intro t _ hne
      have ht0 : t.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [nonExistenceBlueSchedule_def, ht0]
    · intro h; exact absurd (Finset.mem_univ t0) h
  have hLow_claim : ∀ xLow ∈ minEndOptSet dev T priceHat,
      xLow.state ⟨1, Nat.lt_succ_of_le h1T⟩ = dev.sMin := by
    intro y hy
    rw [mem_minEndOptSet_iff, mem_fixedEndOptSet_iff, hminR] at hy
    have hy_f := (isFeasible_def dev T y).mp hy.1
    have hge_blue : objective dev T priceHat (nonExistenceBlueSchedule dev T) ≤
        objective dev T priceHat y :=
      hy.2.2 ⟨(isFeasible_def _ _ _).mp hxBlue_feas, hxBlue_end⟩
    have htel := state_last_sub_state_zero_eq_sum hrho hy_f
    rw [hy.2.1] at htel
    have hsum_id : dev.etaDischarge * (dev.sInit - dev.sMin) =
        ∑ t : Fin T, dev.dt * (y.pDischarge t - dev.roundTripEff * y.pCharge t) := by
      have hmul := congrArg (fun r ↦ -dev.etaDischarge * r) htel
      rw [show -dev.etaDischarge * (dev.sMin - dev.sInit) =
          dev.etaDischarge * (dev.sInit - dev.sMin) by ring, Finset.mul_sum] at hmul
      rw [hmul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Device.roundTripEff_def]
      have hd0 := hdev.etaDischarge_pos.ne'
      field_simp
      ring
    have hdiff_sum : objective dev T priceHat (nonExistenceBlueSchedule dev T) -
        objective dev T priceHat y =
        ∑ t : Fin T, dev.dt * ((price 0 - price t.1) * y.pDischarge t +
          (price t.1 - dev.roundTripEff * price 0) * y.pCharge t) := by
      rw [hxBlue_obj, show price 0 * dev.etaDischarge * (dev.sInit - dev.sMin) =
          price 0 * (dev.etaDischarge * (dev.sInit - dev.sMin)) by ring, hsum_id,
        objective_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by dsimp only [priceHat]; ring
    have hterm_nn : ∀ t : Fin T,
        0 ≤ dev.dt * ((price 0 - price t.1) * y.pDischarge t +
          (price t.1 - dev.roundTripEff * price 0) * y.pCharge t) := by
      intro t
      by_cases ht0 : t.1 = 0
      · rw [ht0]
        have hpos : 0 ≤ (price 0 - dev.roundTripEff * price 0) * y.pCharge t :=
          mul_nonneg (by nlinarith) (hy_f.pCharge_nonneg t)
        exact mul_nonneg hdev.dt_pos.le (by linarith)
      · obtain ⟨h1, h2⟩ := hpt t.1 (Nat.one_le_iff_ne_zero.mpr ht0)
        exact mul_nonneg hdev.dt_pos.le (add_nonneg
          (mul_nonneg (by linarith) (hy_f.pDischarge_nonneg t))
          (mul_nonneg (by linarith) (hy_f.pCharge_nonneg t)))
    have hsum_zero : ∑ t : Fin T, dev.dt * ((price 0 - price t.1) * y.pDischarge t +
        (price t.1 - dev.roundTripEff * price 0) * y.pCharge t) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun t _ ↦ hterm_nn t)
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ hterm_nn t).mp hsum_zero
    have htail_eq : y.state (Fin.last T) - y.state ⟨1, Nat.lt_succ_of_le h1T⟩ = 0 := by
      have hbw := state_eq_sum_between dev y hy_f.state_succ h1T le_rfl
      simp only [hrho, one_pow, one_mul] at hbw
      have hsum0 : ∑ k ∈ Finset.Ico 1 T,
          (if hk : k < T then dev.etaCharge * y.pCharge ⟨k, hk⟩ -
            (1 / dev.etaDischarge) * y.pDischarge ⟨k, hk⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_lt : k < T := (Finset.mem_Ico.mp hk).2
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        let tk : Fin T := ⟨k, hk_lt⟩
        have htk0 := hall_zero tk (Finset.mem_univ tk)
        obtain ⟨hp_lo, hp_hi⟩ := hpt k hk1
        have hinner0 : (price 0 - price k) * y.pDischarge tk +
            (price k - dev.roundTripEff * price 0) * y.pCharge tk = 0 :=
          (mul_eq_zero.mp htk0).resolve_left hdev.dt_pos.ne'
        have hd_nn : 0 ≤ (price 0 - price k) * y.pDischarge tk :=
          mul_nonneg (by linarith) (hy_f.pDischarge_nonneg tk)
        have hc_nn : 0 ≤ (price k - dev.roundTripEff * price 0) * y.pCharge tk :=
          mul_nonneg (by linarith) (hy_f.pCharge_nonneg tk)
        have hd0 : y.pDischarge tk = 0 :=
          (mul_eq_zero.mp (by linarith : (price 0 - price k) * y.pDischarge tk = 0)).resolve_left
            (by linarith)
        have hc0 : y.pCharge tk = 0 :=
          (mul_eq_zero.mp (by linarith :
            (price k - dev.roundTripEff * price 0) * y.pCharge tk = 0)).resolve_left (by linarith)
        simp [hk_lt, tk, hc0, hd0]
      rw [hsum0, mul_zero, add_zero] at hbw
      change y.state ⟨T, Nat.lt_succ_of_le le_rfl⟩ - y.state ⟨1, Nat.lt_succ_of_le h1T⟩ = 0
      linarith
    linarith [hy.2.1]
  have hHigh_claim : ∀ xHigh ∈ maxEndOptSet dev T priceHat,
      dev.sInit ≤ xHigh.state ⟨1, Nat.lt_succ_of_le h1T⟩ := by
    intro v hv
    rw [mem_maxEndOptSet_iff, mem_fixedEndOptSet_iff, hmaxR] at hv
    by_cases hT1 : T = 1
    · subst hT1
      have hlast : (⟨1, Nat.lt_succ_of_le h1T⟩ : Fin 2) = Fin.last 1 := rfl
      rw [hlast, hv.2.1]
      exact hsInit_lt.le
    · by_contra hlt1
      push Not at hlt1
      classical
      have hv_f := (isFeasible_def dev T v).mp hv.1
      let P : ℕ → Prop := fun k ↦
        ∃ hk : k ≤ T, 1 ≤ k ∧ dev.sInit ≤ v.state ⟨k, Nat.lt_succ_of_le hk⟩
      have hexP : ∃ k, P k := ⟨T, le_rfl, h1T, by
        change dev.sInit ≤ v.state (Fin.last T)
        rw [hv.2.1]
        exact hsInit_lt.le⟩
      let k₂ := Nat.find hexP
      obtain ⟨hk₂_le, hk₂_ge1, hk₂_st⟩ := Nat.find_spec hexP
      have hk₂_ne1 : k₂ ≠ 1 := by
        intro heq
        have hlt_find : v.state ⟨k₂, Nat.lt_succ_of_le hk₂_le⟩ < dev.sInit := by
          simpa [heq] using hlt1
        linarith
      have hk₂_ge2 : 2 ≤ k₂ := by omega
      let t₁ : Fin T := ⟨0, h1T⟩
      let t₂ : Fin T := ⟨k₂ - 1, by omega⟩
      have ht : t₁ < t₂ := by change 0 < k₂ - 1; omega
      let u := nonExistenceRedSchedule dev T
      have hu_f := (isFeasible_def dev T u).mp (isFeasible_nonExistenceRedSchedule hdev hrho hC_full
        h1T)
      have h1_pre : u.state t₁.castSucc ≤ v.state t₁.castSucc := by
        have h0T : 0 ≠ T := by omega
        have hv0 : v.state t₁.castSucc = dev.sInit := hv_f.state_zero
        rw [hv0]
        simp [u, nonExistenceRedSchedule_def, t₁, h0T]
      have hseg : ∀ s : Fin (T + 1), t₁.1 < s.1 → s.1 ≤ t₂.1 → v.state s < u.state s := by
        intro s hs1 hs2
        have hs_lt_k2 : s.1 < k₂ := by dsimp [t₂] at hs2; omega
        have hs_lt_T : s.1 < T := hs_lt_k2.trans_le hk₂_le
        have hnotP := Nat.find_min hexP hs_lt_k2
        have hv_lt : v.state s < dev.sInit := by
          by_contra hge
          push Not at hge
          exact hnotP ⟨hs_lt_T.le, by dsimp [t₁] at hs1; omega, hge⟩
        simpa [u, nonExistenceRedSchedule_def, hs_lt_T.ne] using hv_lt
      have h2_post : u.state t₂.succ ≤ v.state t₂.succ := by
        have ht2_val : (t₂.succ : Fin (T + 1)).1 = k₂ := by simp [t₂]; omega
        have ht2_eq : t₂.succ = ⟨k₂, Nat.lt_succ_of_le hk₂_le⟩ := Fin.ext ht2_val
        rw [ht2_eq]
        by_cases hkT : k₂ = T
        · have hlast : (⟨k₂, Nat.lt_succ_of_le hk₂_le⟩ : Fin (T + 1)) = Fin.last T :=
            Fin.ext hkT
          rw [hlast, hv.2.1]
          simp [u, nonExistenceRedSchedule_def, Fin.last]
        · simpa [u, nonExistenceRedSchedule_def, hkT] using hk₂_st
      obtain ⟨ε, hε_pos, hv'_feas, hv'_last, _, _⟩ :=
        increaseSegment_step_exists hdev hu_f hv_f ht h1_pre hseg h2_post
          (fun _ ↦ dev.sMax) (fun _ ↦ le_rfl)
          (fun s ↦ hu_f.state_le_sMax_all hdev.sInit_le_sMax s)
      have hd1_pos : 0 < v.pDischarge t₁ := by
        have hst0 := hv_f.state_succ t₁
        have hv0 : v.state t₁.castSucc = dev.sInit := hv_f.state_zero
        have hv1 : v.state t₁.succ = v.state ⟨1, Nat.lt_succ_of_le h1T⟩ := rfl
        rw [hv0, hv1, hrho, one_mul] at hst0
        have hc_nn : 0 ≤ dev.etaCharge * v.pCharge t₁ :=
          mul_nonneg hdev.etaCharge_pos.le (hv_f.pCharge_nonneg t₁)
        have hneg : dev.etaCharge * v.pCharge t₁ - (1 / dev.etaDischarge) * v.pDischarge t₁ < 0 :=
          by nlinarith [hdev.dt_pos]
        have : 0 < (1 / dev.etaDischarge) * v.pDischarge t₁ := by linarith
        exact pos_of_mul_pos_right this (one_div_nonneg.mpr hdev.etaDischarge_pos.le)
      have hc2_pos : 0 < v.pCharge t₂ := by
        have hpre_lt : v.state t₂.castSucc < dev.sInit := by
          have := hseg t₂.castSucc (by simp [t₁, t₂]; omega) le_rfl
          have ht2_ne : t₂.1 ≠ T := t₂.2.ne
          simpa [u, nonExistenceRedSchedule_def, ht2_ne] using this
        have ht2_val : (t₂.succ : Fin (T + 1)).1 = k₂ := by simp [t₂]; omega
        have ht2_eq : t₂.succ = ⟨k₂, Nat.lt_succ_of_le hk₂_le⟩ := Fin.ext ht2_val
        have hpost_ge : dev.sInit ≤ v.state t₂.succ := ht2_eq ▸ hk₂_st
        have hst2 := hv_f.state_succ t₂
        rw [hrho, one_mul] at hst2
        have hd_nn : 0 ≤ (1 / dev.etaDischarge) * v.pDischarge t₂ :=
          mul_nonneg (one_div_nonneg.mpr hdev.etaDischarge_pos.le) (hv_f.pDischarge_nonneg t₂)
        have hpos : 0 < dev.etaCharge * v.pCharge t₂ -
            (1 / dev.etaDischarge) * v.pDischarge t₂ := by
          nlinarith [hdev.dt_pos]
        have : 0 < dev.etaCharge * v.pCharge t₂ := by linarith
        exact pos_of_mul_pos_right this hdev.etaCharge_pos.le
      have hobj_inc := objective_increaseSegment dev priceHat hv_f ht ε
      simp only [hd1_pos, hc2_pos, ↓reduceIte, hrho, one_pow] at hobj_inc
      have ht2_ge1 : 1 ≤ t₂.1 := by dsimp [t₂]; omega
      have hpt2 := (hpt t₂.1 ht2_ge1).1
      rw [Device.roundTripEff_def] at hpt2
      have hgain_pos : 0 < (1 / (dev.etaCharge * dev.etaDischarge)) * priceHat t₂ - priceHat t₁ :=
        by
          dsimp only [priceHat, t₁]
          rw [sub_pos, show (1 / (dev.etaCharge * dev.etaDischarge)) * price t₂.1 =
              price t₂.1 / (dev.etaCharge * dev.etaDischarge) by ring,
            lt_div_iff₀' hdev.etaCharge_mul_etaDischarge_pos]
          exact hpt2
      have hstrict : objective dev T priceHat v <
          objective dev T priceHat (increaseSegment dev v t₁ t₂ ε) := by
        have : 0 < dev.dt * ε *
            ((1 / (dev.etaCharge * dev.etaDischarge)) * priceHat t₂ - priceHat t₁) :=
          mul_pos (mul_pos hdev.dt_pos hε_pos) hgain_pos
        linarith
      have hle_opt : objective dev T priceHat (increaseSegment dev v t₁ t₂ ε) ≤
          objective dev T priceHat v :=
        hv.2.2 ⟨hv'_feas, hv'_last.trans hv.2.1⟩
      linarith
  refine ⟨hLow_claim, hHigh_claim, fun hfh ↦ ?_⟩
  obtain ⟨xLow, hxLow, xHigh, hxHigh, heq⟩ :=
    theorem1_converse hdev h1T (Or.inl hrho) (Or.inl hrho) hfh
  have h1 := hLow_claim xLow hxLow
  have h2 := hHigh_claim xHigh hxHigh
  linarith

/-- Concrete non-existence witness matching the diagram parameters `sMin = 0`, `sInit = 5`,
`sMax = 10`, `dt = 1`, `rho = 1`, `etaCharge = 1/2`, `etaDischarge = 1`, `pChargeMax = 20`,
`pDischargeMax = 20`, and `price t = if t = 0 then 4 else 3`, proving that no finite planning
horizon `T ≥ 1` is a forecast horizon for `H = 1` and verifying optimality of both extreme
trajectories. -/
theorem nonExistenceExample_concrete :
    let dev : Device := ⟨1, 0, 10, 5, 20, 20, 1, 1 / 2, 1⟩
    let price : ℕ → ℝ := fun t ↦ if t = 0 then 4 else 3
    dev.Valid ∧
      ∀ T : ℕ, ∀ h1T : 1 ≤ T,
        nonExistenceBlueSchedule dev T ∈ minEndOptSet dev T (fun t : Fin T ↦ price t.1) ∧
        nonExistenceRedSchedule dev T ∈ maxEndOptSet dev T (fun t : Fin T ↦ price t.1) ∧
        (∀ xLow ∈ minEndOptSet dev T (fun t : Fin T ↦ price t.1),
          xLow.state ⟨1, Nat.lt_succ_of_le h1T⟩ = 0) ∧
        (∀ xHigh ∈ maxEndOptSet dev T (fun t : Fin T ↦ price t.1),
          5 ≤ xHigh.state ⟨1, Nat.lt_succ_of_le h1T⟩) ∧
        ¬ IsForecastHorizon dev 1 T h1T (fun t : Fin T ↦ price t.1) := by
  intro dev price
  have hdev : dev.Valid := by
    refine Device.Valid.of_rho_eq_one ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ <;> norm_num [dev]
  have hp0 : 0 < price 0 := by norm_num [price]
  have hpt : ∀ t : ℕ, 1 ≤ t → dev.roundTripEff * price 0 < price t ∧ price t < price 0 := by
    intro t ht
    have ht0 : t ≠ 0 := by omega
    rw [Device.roundTripEff_def]
    simp only [price, ht0, ↓reduceIte, dev]
    norm_num
  refine ⟨hdev, fun T h1T ↦ ?_⟩
  have hgen := nonExistenceExample hdev rfl
    (by rw [Device.roundTripEff_def]; norm_num [dev])
    (by norm_num [dev]) (by norm_num [dev]) (by norm_num [dev]) (by norm_num [dev])
    hp0 hpt T h1T
  have hminR : minReachable dev T = 0 :=
    minReachable_eq_sMin_of_full hdev rfl (by norm_num [dev]) h1T
  have hmaxR : maxReachable dev T = 10 :=
    maxReachable_eq_sMax_of_full hdev rfl (by norm_num [dev]) h1T
  have hBlue_mem : nonExistenceBlueSchedule dev T ∈
      minEndOptSet dev T (fun t : Fin T ↦ price t.1) := by
    rw [mem_minEndOptSet_iff, mem_fixedEndOptSet_iff, hminR]
    have hxB_feas := isFeasible_nonExistenceBlueSchedule hdev rfl (by norm_num [dev]) T
    have hxB_end : (nonExistenceBlueSchedule dev T).state (Fin.last T) = 0 := by
      have hne : T ≠ 0 := by omega
      simp [nonExistenceBlueSchedule_def, Fin.last, hne, dev]
    refine ⟨hxB_feas, hxB_end, fun y ⟨hy_f, hy_end⟩ ↦ ?_⟩
    change objective dev T (fun t : Fin T ↦ price t.1) y ≤
      objective dev T (fun t : Fin T ↦ price t.1) (nonExistenceBlueSchedule dev T)
    have hxB_obj : objective dev T (fun t : Fin T ↦ price t.1) (nonExistenceBlueSchedule dev T) =
        20 := by
      rw [objective_def]
      let t0 : Fin T := ⟨0, h1T⟩
      rw [Finset.sum_eq_single t0]
      · simp [nonExistenceBlueSchedule_def, t0, price, dev]; norm_num
      · intro t _ hne
        have ht0 : t.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp [nonExistenceBlueSchedule_def, ht0]
      · intro h; exact absurd (Finset.mem_univ t0) h
    have htel := state_last_sub_state_zero_eq_sum (dev := dev) rfl hy_f
    rw [hy_end] at htel
    have hsum_id : (5 : ℝ) = ∑ t : Fin T, (y.pDischarge t - (1 / 2) * y.pCharge t) := by
      dsimp [dev] at htel
      have hmul := congrArg (fun r ↦ -r) htel
      rw [← Finset.sum_neg_distrib] at hmul
      have hcongr : ∑ x : Fin T,
          -(1 * (1 / 2 * y.pCharge x - 1 / 1 * y.pDischarge x)) =
          ∑ x : Fin T, (y.pDischarge x - (1 / 2) * y.pCharge x) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      linarith
    rw [hxB_obj, show (20 : ℝ) = 4 * 5 by norm_num, hsum_id, objective_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hc_nn := hy_f.pCharge_nonneg t
    have hd_nn := hy_f.pDischarge_nonneg t
    by_cases ht0 : t.1 = 0
    · simp only [dev, price, ht0, ↓reduceIte]; linarith
    · simp only [dev, price, ht0, ↓reduceIte]; linarith
  have hRed_mem : nonExistenceRedSchedule dev T ∈
      maxEndOptSet dev T (fun t : Fin T ↦ price t.1) := by
    rw [mem_maxEndOptSet_iff, mem_fixedEndOptSet_iff, hmaxR]
    have hxR_feas := isFeasible_nonExistenceRedSchedule hdev rfl (by norm_num [dev]) h1T
    have hxR_end : (nonExistenceRedSchedule dev T).state (Fin.last T) = 10 := by
      simp [nonExistenceRedSchedule_def, Fin.last, dev]
    refine ⟨hxR_feas, hxR_end, fun y ⟨hy_f, hy_end⟩ ↦ ?_⟩
    change objective dev T (fun t : Fin T ↦ price t.1) y ≤
      objective dev T (fun t : Fin T ↦ price t.1) (nonExistenceRedSchedule dev T)
    have htel := state_last_sub_state_zero_eq_sum (dev := dev) rfl hy_f
    rw [hy_end] at htel
    have hsum_id : (10 : ℝ) = ∑ t : Fin T, (y.pCharge t - 2 * y.pDischarge t) := by
      dsimp [dev] at htel
      have hmul := congrArg (fun r ↦ 2 * r) htel
      rw [Finset.mul_sum] at hmul
      have hcongr : ∑ x : Fin T,
          2 * (1 * (1 / 2 * y.pCharge x - 1 / 1 * y.pDischarge x)) =
          ∑ x : Fin T, (y.pCharge x - 2 * y.pDischarge x) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      linarith
    let tLast : Fin T := ⟨T - 1, by omega⟩
    have hxR_obj : objective dev T (fun t : Fin T ↦ price t.1) (nonExistenceRedSchedule dev T) =
        -(price (T - 1) * 10) := by
      rw [objective_def, Finset.sum_eq_single tLast]
      · have hlast_eq : tLast.1 + 1 = T := by dsimp [tLast]; omega
        simp only [nonExistenceRedSchedule_def, hlast_eq, ↓reduceIte, dev, zero_sub]
        ring
      · intro t _ hne
        have hnot : t.1 + 1 ≠ T := fun h ↦ hne (Fin.ext (by dsimp [tLast]; omega))
        simp [nonExistenceRedSchedule_def, hnot]
      · intro h; exact absurd (Finset.mem_univ tLast) h
    rw [hxR_obj, hsum_id, show -(price (T - 1) * ∑ t : Fin T, (y.pCharge t - 2 * y.pDischarge t)) =
        ∑ t : Fin T, (-price (T - 1)) * (y.pCharge t - 2 * y.pDischarge t) by
      rw [← Finset.mul_sum]; ring, objective_def]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hc_nn := hy_f.pCharge_nonneg t
    have hd_nn := hy_f.pDischarge_nonneg t
    by_cases hT1 : T = 1
    · subst hT1
      have ht0 : t.1 = 0 := by omega
      simp only [dev, price, ht0, Nat.sub_self, ↓reduceIte]
      linarith
    · have hTm1 : T - 1 ≠ 0 := by omega
      by_cases ht0 : t.1 = 0
      · simp only [dev, price, ht0, hTm1, ↓reduceIte]; linarith
      · simp only [dev, price, ht0, hTm1, ↓reduceIte]; linarith
  exact ⟨hBlue_mem, hRed_mem, hgen.1, hgen.2.1, hgen.2.2⟩

end Papers.arxiv_2411_17463
