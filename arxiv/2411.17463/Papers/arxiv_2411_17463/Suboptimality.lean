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
public import Papers.arxiv_2411_17463.Envelope
public import Papers.arxiv_2411_17463.ForecastHorizon

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Suboptimality Upper Bounds (Proposition 1)

Formalizes the infinite-horizon suboptimality upper bound (`Proposition 1`,
`eq:subopt1`) for Prat, Lusby, Morales, Pineda, and Pinson (`arXiv:2411.17463`) on canonical
`EnergyStorage` carriers under standard Lean axioms.

## Main declarations

- **Decision-horizon optimal set and tail continuation**:
  `Papers.arxiv_2411_17463.decisionHorizonOptSet`,
  `Papers.arxiv_2411_17463.exists_mem_decisionHorizonOptSet`,
  `Papers.arxiv_2411_17463.shiftInfSchedule`,
  `Papers.arxiv_2411_17463.spliceWithTail`.
- **Suboptimality upper bounds (`prop2`, `eq:subopt1`)**:
  `Papers.arxiv_2411_17463.subopt_gap_nonneg`,
  `Papers.arxiv_2411_17463.prop2_subopt_bound_paper`,
  `Papers.arxiv_2411_17463.prop2_subopt_bound_general`,
  `Papers.arxiv_2411_17463.exists_mem_fixedEndOptSet_state_mem_Icc`,
  `Papers.arxiv_2411_17463.prop2_subopt_bound_from_envelopes`,
  `Papers.arxiv_2411_17463.prop2_subopt_bound_general_from_envelopes`,
  `Papers.arxiv_2411_17463.suboptBoundPaper_eq_zero_of_eq`.

## Source correspondence

- `sections/3-prop.tex` (`sec:subopt`, `prop2`, `eq:subopt1` at
  L34--56).
- `sections/appendix.tex` (`app:proof3` at L371--395).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2411_17463/ErrataCounterexamples.lean`
regarding (1) the condition `dev.sMin ≤ 0 ∨ dev.rho = 1` for the discharging-efficiency branch in
`prop2_subopt_bound_paper` versus `prop2_subopt_bound_general`, and (2) nonnegative forecast
prices or lossless conversion for the envelope bridge in `prop2_subopt_bound_from_envelopes`.
-/

public section

namespace Papers.arxiv_2411_17463

open EnergyStorage

/-! ### Decision-horizon restricted optimal set and tail continuation -/

/-- Set of optimal schedules over a decision horizon `H` when the terminal state at step `H` is
constrained to lie in `[sLowH, sHighH]`. -/
def decisionHorizonOptSet (dev : Device) (H : ℕ) (price : Fin H → ℝ) (sLowH sHighH : ℝ) :
    Set (Schedule H) :=
  {x | IsFeasible dev H x ∧ x.state (Fin.last H) ∈ Set.Icc sLowH sHighH ∧
    IsMaxOn (objective dev H price)
      {y | IsFeasible dev H y ∧ y.state (Fin.last H) ∈ Set.Icc sLowH sHighH} x}

/-- Membership characterization for `decisionHorizonOptSet`. -/
@[simp, grind =]
theorem mem_decisionHorizonOptSet_iff {dev : Device} {H : ℕ} {price : Fin H → ℝ}
    {sLowH sHighH : ℝ} {x : Schedule H} :
    x ∈ decisionHorizonOptSet dev H price sLowH sHighH ↔
      IsFeasible dev H x ∧ x.state (Fin.last H) ∈ Set.Icc sLowH sHighH ∧
        IsMaxOn (objective dev H price)
          {y | IsFeasible dev H y ∧ y.state (Fin.last H) ∈ Set.Icc sLowH sHighH} x :=
  Iff.rfl

/-- Whenever `[sLowH, sHighH]` intersects `[minReachable dev H, maxReachable dev H]`, the
interval-constrained decision-horizon optimal set `decisionHorizonOptSet` is nonempty. -/
theorem exists_mem_decisionHorizonOptSet (dev : Device) (hdev : dev.Valid) (H : ℕ)
    (price : Fin H → ℝ) {sLowH sHighH : ℝ} (hle : sLowH ≤ sHighH)
    (hmin : minReachable dev H ≤ sHighH) (hmax : sLowH ≤ maxReachable dev H) :
    (decisionHorizonOptSet dev H price sLowH sHighH).Nonempty := by
  let sTarget := max sLowH (minReachable dev H)
  have hs_reach : sTarget ∈ Set.Icc (minReachable dev H) (maxReachable dev H) :=
    ⟨le_max_right _ _, max_le hmax (minReachable_le_maxReachable hdev H)⟩
  have hs_icc : sTarget ∈ Set.Icc sLowH sHighH := ⟨le_max_left _ _, max_le hle hmin⟩
  obtain ⟨x₀, hx₀_feas, hx₀_end⟩ := exists_isFeasible_state_eq_of_mem_Icc hdev H hs_reach
  have hx_cont : Continuous (fun y : Schedule H ↦ (y.pCharge, y.pDischarge, y.state)) :=
    continuous_induced_dom
  have hs_cont : Continuous (fun y : Schedule H ↦ y.state (Fin.last H)) :=
    (continuous_apply (Fin.last H)).comp (continuous_snd.comp (continuous_snd.comp hx_cont))
  have hcomp : IsCompact
      {y : Schedule H | IsFeasible dev H y ∧ y.state (Fin.last H) ∈ Set.Icc sLowH sHighH} :=
    (isCompact_feasibleSet hdev H).inter_right (isClosed_Icc.preimage hs_cont)
  obtain ⟨x, ⟨hx_feas, hx_mem⟩, hx_max⟩ :=
    hcomp.exists_isMaxOn ⟨x₀, hx₀_feas, hx₀_end.symm ▸ hs_icc⟩
      (continuous_objective dev H price).continuousOn
  exact ⟨x, mem_decisionHorizonOptSet_iff.mpr ⟨hx_feas, hx_mem, hx_max⟩⟩

/-- Replacing the initial state of a valid device `dev` by any `sH ∈ [dev.sMin, dev.sMax]`
preserves `Device.Valid`. -/
private theorem valid_with_sInit {dev : Device} (hdev : dev.Valid) {sH : ℝ}
    (hsMin : dev.sMin ≤ sH) (hsMax : sH ≤ dev.sMax) :
    { dev with sInit := sH }.Valid :=
  ⟨hdev.dt_pos, hdev.sMin_le_sMax, hsMin, hsMax, hdev.pChargeMax_pos, hdev.pDischargeMax_pos,
    hdev.rho_pos, hdev.rho_le_one, hdev.etaCharge_pos, hdev.etaCharge_le_one,
    hdev.etaDischarge_pos, hdev.etaDischarge_le_one, hdev.sMin_maintainable,
    hdev.sMax_maintainable⟩

/-- Shift an infinite-horizon schedule forward by `H` time steps. -/
def shiftInfSchedule (H : ℕ) (xInf : InfiniteSchedule) : InfiniteSchedule where
  pCharge k := xInf.pCharge (k + H)
  pDischarge k := xInf.pDischarge (k + H)
  state k := xInf.state (k + H)

/-- Unapplied structural equation for `shiftInfSchedule`. -/
theorem shiftInfSchedule_def (H : ℕ) (xInf : InfiniteSchedule) :
    shiftInfSchedule H xInf =
      ⟨fun k ↦ xInf.pCharge (k + H), fun k ↦ xInf.pDischarge (k + H),
        fun k ↦ xInf.state (k + H)⟩ := by
  simp only [shiftInfSchedule]

/-- Charging power of `shiftInfSchedule` at step `k`. -/
@[simp, grind =]
theorem shiftInfSchedule_pCharge (H : ℕ) (xInf : InfiniteSchedule) (k : ℕ) :
    (shiftInfSchedule H xInf).pCharge k = xInf.pCharge (k + H) := by
  simp only [shiftInfSchedule_def]

/-- Discharging power of `shiftInfSchedule` at step `k`. -/
@[simp, grind =]
theorem shiftInfSchedule_pDischarge (H : ℕ) (xInf : InfiniteSchedule) (k : ℕ) :
    (shiftInfSchedule H xInf).pDischarge k = xInf.pDischarge (k + H) := by
  simp only [shiftInfSchedule_def]

/-- Stored energy state of `shiftInfSchedule` at step `k`. -/
@[simp, grind =]
theorem shiftInfSchedule_state (H : ℕ) (xInf : InfiniteSchedule) (k : ℕ) :
    (shiftInfSchedule H xInf).state k = xInf.state (k + H) := by
  simp only [shiftInfSchedule_def]

/-- Shifting a feasible infinite-horizon schedule by `H` yields a feasible infinite-horizon
schedule starting from `xInf.state H`. -/
theorem isInfiniteFeasible_shiftInfSchedule {dev : Device} {xInf : InfiniteSchedule}
    (hxInf : IsInfiniteFeasible dev xInf) (H : ℕ) :
    IsInfiniteFeasible { dev with sInit := xInf.state H } (shiftInfSchedule H xInf) := by
  refine ⟨by simp, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_⟩
  · simpa [Nat.add_right_comm k 1 H] using hxInf.state_succ (k + H)
  · simpa [Nat.add_right_comm k 1 H] using hxInf.sMin_le_state (k + H)
  · simpa [Nat.add_right_comm k 1 H] using hxInf.state_le_sMax (k + H)
  · simp [hxInf.pCharge_nonneg (k + H)]
  · simp [hxInf.pCharge_le_max (k + H)]
  · simp [hxInf.pDischarge_nonneg (k + H)]
  · simp [hxInf.pDischarge_le_max (k + H)]
  · simp [hxInf.complementarity (k + H)]

/-- Decompose the infinite-horizon objective at horizon `H` into the decision-horizon objective of
`xInf.trunc H` plus the tail objective of `shiftInfSchedule H xInf`. -/
theorem infiniteSeriesObj_eq_trunc_add_shift {dev : Device} {price : ℕ → ℝ}
    (hsum : Summable (fun t ↦ |price t|)) {xInf : InfiniteSchedule}
    (hxInf : IsInfiniteFeasible dev xInf) (H : ℕ) :
    infiniteSeriesObj dev price xInf =
      objective dev H (fun t : Fin H ↦ price t.1) (xInf.trunc H) +
        infiniteSeriesObj { dev with sInit := xInf.state H } (fun k ↦ price (k + H))
          (shiftInfSchedule H xInf) := by
  have hsum_obj := summable_infiniteObj_of_summable_price dev price hsum hxInf
  rw [infiniteSeriesObj_def, ← hsum_obj.sum_add_tsum_nat_add H, ← infinitePartialObj_def,
    infinitePartialObj_eq_objective_trunc, infiniteSeriesObj_def]
  simp only [shiftInfSchedule_pCharge, shiftInfSchedule_pDischarge]

/-- Concatenate a finite `H`-step decision schedule `xDH` with an `H`-indexed tail schedule
`yTail`. -/
noncomputable def spliceWithTail {H : ℕ} (xDH : Schedule H) (yTail : InfiniteSchedule) :
    InfiniteSchedule where
  pCharge t := if h : t < H then xDH.pCharge ⟨t, h⟩ else yTail.pCharge (t - H)
  pDischarge t := if h : t < H then xDH.pDischarge ⟨t, h⟩ else yTail.pDischarge (t - H)
  state t := if h : t ≤ H then xDH.state ⟨t, Nat.lt_succ_of_le h⟩ else yTail.state (t - H)

/-- Unapplied structural equation for `spliceWithTail`. -/
theorem spliceWithTail_def {H : ℕ} (xDH : Schedule H) (yTail : InfiniteSchedule) :
    spliceWithTail xDH yTail =
      ⟨fun t ↦ if h : t < H then xDH.pCharge ⟨t, h⟩ else yTail.pCharge (t - H),
        fun t ↦ if h : t < H then xDH.pDischarge ⟨t, h⟩ else yTail.pDischarge (t - H),
        fun t ↦ if h : t ≤ H then xDH.state ⟨t, Nat.lt_succ_of_le h⟩
          else yTail.state (t - H)⟩ := by
  simp only [spliceWithTail]

/-- Truncating `spliceWithTail xDH yTail` to `H` recovers `xDH`. -/
@[simp, grind =]
theorem spliceWithTail_trunc {H : ℕ} (xDH : Schedule H) (yTail : InfiniteSchedule) :
    (spliceWithTail xDH yTail).trunc H = xDH := by
  ext t
  · simp [spliceWithTail_def, t.2]
  · simp [spliceWithTail_def, t.2]
  · simp [spliceWithTail_def, Nat.lt_succ_iff.mp t.2]

/-- Splicing a feasible decision-horizon schedule `xDH` ending at `sH` with a tail schedule
`yTail` feasible from `sH` produces a feasible infinite-horizon schedule for `dev`. -/
theorem isInfiniteFeasible_spliceWithTail {dev : Device} {H : ℕ} {sH : ℝ}
    {xDH : Schedule H} {yTail : InfiniteSchedule}
    (hxDH : IsFeasible dev H xDH) (hxDH_end : xDH.state (Fin.last H) = sH)
    (hyTail : IsInfiniteFeasible { dev with sInit := sH } yTail) :
    IsInfiniteFeasible dev (spliceWithTail xDH yTail) := by
  refine ⟨by simpa [spliceWithTail_def] using hxDH.state_zero,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun t ↦ ?_⟩
  · by_cases ht1 : t + 1 ≤ H
    · have ht : t < H := ht1
      simpa [spliceWithTail_def, ht, ht1, ht.le] using hxDH.state_succ ⟨t, ht⟩
    · have hnt : ¬ t < H := by omega
      by_cases ht_eq : t = H
      · subst t
        have hst : xDH.state ⟨H, Nat.lt_succ_of_le le_rfl⟩ = yTail.state 0 := by
          have hy0 : yTail.state 0 = sH := hyTail.state_zero
          simpa [Fin.last, hy0] using hxDH_end
        have hnt1 : ¬ H + 1 ≤ H := by omega
        simp only [spliceWithTail_def, hnt, ↓reduceDIte, hnt1, le_rfl,
          Nat.add_sub_cancel_left]
        rw [hst]
        simpa using hyTail.state_succ 0
      · have hnt0 : ¬ t ≤ H := by omega
        have hsub : t + 1 - H = (t - H) + 1 := by omega
        simpa [spliceWithTail_def, hnt, hnt0, ht1, hsub] using hyTail.state_succ (t - H)
  · by_cases ht1 : t + 1 ≤ H
    · have ht : t < H := ht1
      simpa [spliceWithTail_def, ht1] using hxDH.sMin_le_state ⟨t, ht⟩
    · have hsub : t + 1 - H = (t - H) + 1 := by omega
      simpa [spliceWithTail_def, ht1, hsub] using hyTail.sMin_le_state (t - H)
  · by_cases ht1 : t + 1 ≤ H
    · have ht : t < H := ht1
      simpa [spliceWithTail_def, ht1] using hxDH.state_le_sMax ⟨t, ht⟩
    · have hsub : t + 1 - H = (t - H) + 1 := by omega
      simpa [spliceWithTail_def, ht1, hsub] using hyTail.state_le_sMax (t - H)
  · by_cases ht : t < H
    · simpa [spliceWithTail_def, ht] using hxDH.pCharge_nonneg ⟨t, ht⟩
    · simpa [spliceWithTail_def, ht] using hyTail.pCharge_nonneg (t - H)
  · by_cases ht : t < H
    · simpa [spliceWithTail_def, ht] using hxDH.pCharge_le_max ⟨t, ht⟩
    · simpa [spliceWithTail_def, ht] using hyTail.pCharge_le_max (t - H)
  · by_cases ht : t < H
    · simpa [spliceWithTail_def, ht] using hxDH.pDischarge_nonneg ⟨t, ht⟩
    · simpa [spliceWithTail_def, ht] using hyTail.pDischarge_nonneg (t - H)
  · by_cases ht : t < H
    · simpa [spliceWithTail_def, ht] using hxDH.pDischarge_le_max ⟨t, ht⟩
    · simpa [spliceWithTail_def, ht] using hyTail.pDischarge_le_max (t - H)
  · by_cases ht : t < H
    · simpa [spliceWithTail_def, ht] using hxDH.complementarity ⟨t, ht⟩
    · simpa [spliceWithTail_def, ht] using hyTail.complementarity (t - H)

/-- Objective decomposition for `spliceWithTail xDH yTail` into the finite decision-horizon
objective of `xDH` plus the shifted tail objective of `yTail`. -/
theorem infiniteSeriesObj_spliceWithTail {dev : Device} {price : ℕ → ℝ}
    (hsum : Summable (fun t ↦ |price t|)) {H : ℕ} {sH : ℝ}
    {xDH : Schedule H} {yTail : InfiniteSchedule}
    (hxDH : IsFeasible dev H xDH) (hxDH_end : xDH.state (Fin.last H) = sH)
    (hyTail : IsInfiniteFeasible { dev with sInit := sH } yTail) :
    infiniteSeriesObj dev price (spliceWithTail xDH yTail) =
      objective dev H (fun t : Fin H ↦ price t.1) xDH +
        infiniteSeriesObj { dev with sInit := sH } (fun k ↦ price (k + H)) yTail := by
  have hs := isInfiniteFeasible_spliceWithTail hxDH hxDH_end hyTail
  rw [infiniteSeriesObj_eq_trunc_add_shift hsum hs H, spliceWithTail_trunc]
  congr 1
  rw [infiniteSeriesObj_def, infiniteSeriesObj_def]
  refine tsum_congr fun k ↦ ?_
  have hnk : ¬ k + H < H := by omega
  simp [spliceWithTail_def, hnk]

/-! ### Infinite-horizon tail coupling bounds -/

private lemma psi_lip {etaC etaD u v : ℝ} (hc : 0 < etaC) (hd : 0 < etaD)
    (hη : etaC * etaD ≤ 1) (huv : u ≤ v) :
    0 ≤ (max v 0 / etaC - etaD * max (-v) 0) - (max u 0 / etaC - etaD * max (-u) 0) ∧
      (max v 0 / etaC - etaD * max (-v) 0) - (max u 0 / etaC - etaD * max (-u) 0) ≤
        (1 / etaC) * (v - u) := by
  have hle : etaD ≤ 1 / etaC := (le_div_iff₀ hc).mpr (by linarith)
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
  · rw [max_eq_right hu, max_eq_left (neg_nonneg.mpr hu), max_eq_right hv,
      max_eq_left (neg_nonneg.mpr hv)]
    refine ⟨by nlinarith, ?_⟩
    have := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr huv)
    linarith
  · rw [max_eq_right hu, max_eq_left (neg_nonneg.mpr hu), max_eq_left hv,
      max_eq_right (neg_nonpos.mpr hv), zero_div, mul_zero]
    have h1 : etaD * (-u) ≤ (1 / etaC) * (-u) :=
      mul_le_mul_of_nonneg_right hle (neg_nonneg.mpr hu)
    have h2 : 0 ≤ v / etaC := div_nonneg hv hc.le
    have h3 : v / etaC = (1 / etaC) * v := by ring
    have h4 : 0 ≤ etaD * (-u) := mul_nonneg hd.le (neg_nonneg.mpr hu)
    refine ⟨by linarith, by linarith⟩
  · have huv0 : u = 0 ∧ v = 0 := ⟨le_antisymm (huv.trans hv) hu, le_antisymm hv (hu.trans huv)⟩
    simp [huv0.1, huv0.2]
  · rw [max_eq_left hu, max_eq_right (neg_nonpos.mpr hu), max_eq_left hv,
      max_eq_right (neg_nonpos.mpr hv)]
    have h1 : 0 ≤ (v - u) / etaC := div_nonneg (sub_nonneg.mpr huv) hc.le
    refine ⟨by linarith [show v / etaC - u / etaC = (v - u) / etaC by ring],
      by linarith [show v / etaC - u / etaC = (1 / etaC) * (v - u) by ring]⟩

private lemma inf_pDischarge_sub_pCharge_eq_netRate {dev : Device} (hdev : dev.Valid)
    {x : InfiniteSchedule} (hx : IsInfiniteFeasible dev x) (k : ℕ) :
    x.pDischarge k - x.pCharge k =
      dev.etaDischarge * max (-(dev.etaCharge * x.pCharge k -
        (1 / dev.etaDischarge) * x.pDischarge k)) 0 -
      max (dev.etaCharge * x.pCharge k - (1 / dev.etaDischarge) * x.pDischarge k) 0 /
        dev.etaCharge := by
  have hc := hdev.etaCharge_pos
  have hd := hdev.etaDischarge_pos
  rcases mul_eq_zero.mp (hx.complementarity k) with hc0 | hd0
  · rw [hc0]
    have hnn : 0 ≤ (1 / dev.etaDischarge) * x.pDischarge k :=
      mul_nonneg (one_div_nonneg.mpr hd.le) (hx.pDischarge_nonneg k)
    simp only [mul_zero, zero_sub, neg_neg, max_eq_left hnn, max_eq_right (neg_nonpos.mpr hnn),
      zero_div, sub_zero]
    field_simp
  · rw [hd0]
    have hnn : 0 ≤ dev.etaCharge * x.pCharge k := mul_nonneg hc.le (hx.pCharge_nonneg k)
    simp only [mul_zero, sub_zero, max_eq_right (neg_nonpos.mpr hnn), max_eq_left hnn, zero_sub]
    field_simp

private lemma infiniteSeriesObj_sub_le_of_partial {dev₁ dev₂ : Device} {priceTail : ℕ → ℝ}
    (hsum : Summable (fun k ↦ |priceTail k|))
    {yStar w : InfiniteSchedule}
    (hyStar : IsInfiniteFeasible dev₁ yStar) (hw : IsInfiniteFeasible dev₂ w)
    {B : ℝ}
    (hN : ∀ N : ℕ,
      infinitePartialObj dev₁ priceTail N yStar - infinitePartialObj dev₂ priceTail N w ≤ B) :
    infiniteSeriesObj dev₁ priceTail yStar - infiniteSeriesObj dev₂ priceTail w ≤ B := by
  have ht₁ := tendsto_infinitePartialObj_of_summable_price dev₁ priceTail hsum hyStar
  have ht₂ := tendsto_infinitePartialObj_of_summable_price dev₂ priceTail hsum hw
  exact le_of_tendsto' (ht₁.sub ht₂) hN

private lemma isInfiniteFeasible_of_netRate_seq {dev : Device} (hdev : dev.Valid)
    {s0 : ℝ} {S u : ℕ → ℝ}
    (hS0 : S 0 = s0)
    (hu_def : ∀ k : ℕ, u k = (S (k + 1) - dev.rho * S k) / dev.dt)
    (hS_min : ∀ k : ℕ, dev.sMin ≤ S (k + 1))
    (hS_max : ∀ k : ℕ, S (k + 1) ≤ dev.sMax)
    (hu_lb : ∀ k : ℕ, -dev.pDischargeMax / dev.etaDischarge ≤ u k)
    (hu_ub : ∀ k : ℕ, u k ≤ dev.etaCharge * dev.pChargeMax) :
    IsInfiniteFeasible { dev with sInit := s0 }
      ⟨fun k ↦ max (u k) 0 / dev.etaCharge,
        fun k ↦ dev.etaDischarge * max (-u k) 0, S⟩ := by
  have hc := hdev.etaCharge_pos
  have hd := hdev.etaDischarge_pos
  have hdt := hdev.dt_pos
  refine ⟨hS0, fun k ↦ ?_, hS_min, hS_max, fun k ↦ div_nonneg (le_max_right _ _) hc.le,
    fun k ↦ ?_, fun k ↦ mul_nonneg hd.le (le_max_right _ _), fun k ↦ ?_, fun k ↦ ?_⟩
  · dsimp only
    have hsplit : max (u k) 0 - max (-u k) 0 = u k := by
      rcases le_total (u k) 0 with hk | hk
      · simp [max_eq_right hk, max_eq_left (neg_nonneg.mpr hk)]
      · simp [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk)]
    rw [mul_div_cancel₀ _ hc.ne', ← mul_assoc, one_div_mul_cancel hd.ne', one_mul, hsplit,
      hu_def k, mul_div_cancel₀ _ hdt.ne']
    ring
  · dsimp only
    rw [div_le_iff₀' hc]
    exact max_le (hu_ub k) (mul_nonneg hc.le hdev.pChargeMax_pos.le)
  · dsimp only
    have hlb := hu_lb k
    exact (mul_le_mul_of_nonneg_left (max_le (by rw [neg_div] at hlb; linarith)
      (div_nonneg hdev.pDischargeMax_pos.le hd.le)) hd.le).trans_eq (mul_div_cancel₀ _ hd.ne')
  · dsimp only
    have hmul : max (u k) 0 * max (-u k) 0 = 0 := by
      rcases le_total (u k) 0 with hk | hk <;> simp [hk]
    rw [show (max (u k) 0 / dev.etaCharge) * (dev.etaDischarge * max (-u k) 0) =
      (dev.etaDischarge / dev.etaCharge) * (max (u k) 0 * max (-u k) 0) by ring, hmul, mul_zero]

private lemma inf_netRate_bounds {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    {y : InfiniteSchedule} (hy : IsInfiniteFeasible { dev with sInit := s0 } y) (k : ℕ) :
    -dev.pDischargeMax / dev.etaDischarge ≤
        dev.etaCharge * y.pCharge k - (1 / dev.etaDischarge) * y.pDischarge k ∧
      dev.etaCharge * y.pCharge k - (1 / dev.etaDischarge) * y.pDischarge k ≤
        dev.etaCharge * dev.pChargeMax := by
  have hc := hdev.etaCharge_pos
  have hd := hdev.etaDischarge_pos
  have h1 : 0 ≤ dev.etaCharge * y.pCharge k := mul_nonneg hc.le (hy.pCharge_nonneg k)
  have h2 : dev.etaCharge * y.pCharge k ≤ dev.etaCharge * dev.pChargeMax :=
    mul_le_mul_of_nonneg_left (hy.pCharge_le_max k) hc.le
  have h3 : 0 ≤ (1 / dev.etaDischarge) * y.pDischarge k :=
    mul_nonneg (one_div_nonneg.mpr hd.le) (hy.pDischarge_nonneg k)
  have h4 : (1 / dev.etaDischarge) * y.pDischarge k ≤ dev.pDischargeMax / dev.etaDischarge := by
    simpa [one_div, div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left (hy.pDischarge_le_max k) (inv_nonneg.mpr hd.le)
  exact ⟨by rw [neg_div]; linarith, by linarith⟩

/-- Tail coupling bound when the committed state `sH` exceeds `sStar`: starting from `sH ≥ sStar`,
there exists a feasible continuation whose objective loss relative to `yStar` is at most
`-cMin * (1 / dev.etaCharge) * (sH - sStar)`. -/
private theorem tail_subopt_bound_high {dev : Device} (hdev : dev.Valid)
    {sStar sH : ℝ} (hsStar_min : dev.sMin ≤ sStar) (hsH_max : sH ≤ dev.sMax)
    (hle : sStar ≤ sH) {yStar : InfiniteSchedule}
    (hyStar : IsInfiniteFeasible { dev with sInit := sStar } yStar)
    {priceTail : ℕ → ℝ} (hsum : Summable (fun k ↦ |priceTail k|))
    {cMin : ℝ} (hcMin : cMin ≤ 0) (hprice_lb : ∀ k : ℕ, cMin ≤ priceTail k) :
    ∃ w : InfiniteSchedule, IsInfiniteFeasible { dev with sInit := sH } w ∧
      infiniteSeriesObj { dev with sInit := sStar } priceTail yStar -
        infiniteSeriesObj { dev with sInit := sH } priceTail w ≤
          -cMin * (1 / dev.etaCharge) * (sH - sStar) := by
  let yNet : ℕ → ℝ := fun k ↦
    dev.etaCharge * yStar.pCharge k - (1 / dev.etaDischarge) * yStar.pDischarge k
  let S : ℕ → ℝ := fun n ↦
    Nat.rec sH (fun k s ↦ min dev.sMax (dev.rho * s + dev.dt * yNet k)) n
  have hS_inv : ∀ k : ℕ, yStar.state k ≤ S k ∧ S k ≤ dev.sMax := by
    intro k
    induction k with
    | zero => exact ⟨hyStar.state_zero.trans_le hle, hsH_max⟩
    | succ k ih =>
      refine ⟨le_min (hyStar.state_le_sMax k) ?_, min_le_left _ _⟩
      have hst : yStar.state (k + 1) = dev.rho * yStar.state k + dev.dt * yNet k :=
        hyStar.state_succ k
      linarith [mul_le_mul_of_nonneg_left ih.1 hdev.rho_pos.le]
  let wNet : ℕ → ℝ := fun k ↦ (S (k + 1) - dev.rho * S k) / dev.dt
  have hwNet_le : ∀ k : ℕ, wNet k ≤ yNet k := fun k ↦ by
    rw [div_le_iff₀ hdev.dt_pos]
    have hle_min : S (k + 1) ≤ dev.rho * S k + dev.dt * yNet k := min_le_right _ _
    linarith
  have hwNet_lb : ∀ k : ℕ, -dev.pDischargeMax / dev.etaDischarge ≤ wNet k := fun k ↦ by
    by_cases hcase : dev.sMax ≤ dev.rho * S k + dev.dt * yNet k
    · have hSk1 : S (k + 1) = dev.sMax := min_eq_left hcase
      rw [show wNet k = (S (k + 1) - dev.rho * S k) / dev.dt from rfl, hSk1,
        le_div_iff₀ hdev.dt_pos]
      have hdtu : (-dev.pDischargeMax / dev.etaDischarge) * dev.dt =
          -(dev.dt / dev.etaDischarge) * dev.pDischargeMax := by ring
      rw [hdtu]
      linarith [mul_le_mul_of_nonneg_left (hS_inv k).2 hdev.rho_pos.le, hdev.sMax_maintainable]
    · have hSk1 : S (k + 1) = dev.rho * S k + dev.dt * yNet k :=
        min_eq_right (le_of_not_ge hcase)
      have hw_eq : wNet k = yNet k := by
        change (S (k + 1) - dev.rho * S k) / dev.dt = yNet k
        rw [hSk1, add_sub_cancel_left, mul_div_cancel_left₀ _ hdev.dt_pos.ne']
      rw [hw_eq]
      exact (inf_netRate_bounds hdev hyStar k).1
  let w : InfiniteSchedule :=
    ⟨fun k ↦ max (wNet k) 0 / dev.etaCharge, fun k ↦ dev.etaDischarge * max (-wNet k) 0, S⟩
  have hw_feas : IsInfiniteFeasible { dev with sInit := sH } w :=
    isInfiniteFeasible_of_netRate_seq hdev rfl (fun _ ↦ rfl)
      (fun k ↦ (hyStar.sMin_le_state k).trans (hS_inv (k + 1)).1)
      (fun k ↦ (hS_inv (k + 1)).2) hwNet_lb
      (fun k ↦ (hwNet_le k).trans (inf_netRate_bounds hdev hyStar k).2)
  refine ⟨w, hw_feas, infiniteSeriesObj_sub_le_of_partial hsum hyStar hw_feas fun N ↦ ?_⟩
  rw [infinitePartialObj_def, infinitePartialObj_def, ← Finset.sum_sub_distrib]
  let g : ℕ → ℝ := fun k ↦ S k - yStar.state k
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦ sub_nonneg.mpr (hS_inv k).1
  have hdev_sStar : { dev with sInit := sStar }.Valid :=
    valid_with_sInit hdev hsStar_min (hle.trans hsH_max)
  have hterm : ∀ k : ℕ,
      dev.dt * priceTail k * (yStar.pDischarge k - yStar.pCharge k) -
        dev.dt * priceTail k * (w.pDischarge k - w.pCharge k) ≤
      -cMin * (1 / dev.etaCharge) * (g k - g (k + 1)) := by
    intro k
    have hy_eq := inf_pDischarge_sub_pCharge_eq_netRate hdev_sStar hyStar k
    obtain ⟨hd_nn, hd_ub⟩ := psi_lip hdev.etaCharge_pos hdev.etaDischarge_pos
      hdev.etaCharge_mul_etaDischarge_le_one (hwNet_le k)
    set d := (max (yNet k) 0 / dev.etaCharge - dev.etaDischarge * max (-yNet k) 0) -
      (max (wNet k) 0 / dev.etaCharge - dev.etaDischarge * max (-wNet k) 0)
    have hdiff_eq : (yStar.pDischarge k - yStar.pCharge k) - (w.pDischarge k - w.pCharge k) =
        -d := by
      change (yStar.pDischarge k - yStar.pCharge k) -
        (dev.etaDischarge * max (-wNet k) 0 - max (wNet k) 0 / dev.etaCharge) = -d
      rw [hy_eq]
      dsimp only [yNet, d]
      ring
    have h1 : dev.dt * priceTail k * (yStar.pDischarge k - yStar.pCharge k) -
        dev.dt * priceTail k * (w.pDischarge k - w.pCharge k) =
        dev.dt * (-priceTail k) * d := by
      rw [← mul_sub, hdiff_eq]; ring
    have h2 : dev.dt * (-priceTail k) * d ≤ dev.dt * (-cMin) * d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (neg_le_neg (hprice_lb k)) hdev.dt_pos.le) hd_nn
    have h3 : dev.dt * (-cMin) * d ≤
        (-cMin) * (1 / dev.etaCharge) * (dev.dt * (yNet k - wNet k)) := by
      have hc0 : 0 ≤ -cMin := neg_nonneg.mpr hcMin
      have := mul_le_mul_of_nonneg_left hd_ub (mul_nonneg hc0 hdev.dt_pos.le)
      linarith
    have hstep_y : yStar.state (k + 1) = dev.rho * yStar.state k + dev.dt * yNet k :=
      hyStar.state_succ k
    have hstep_w : dev.dt * wNet k = S (k + 1) - dev.rho * S k :=
      mul_div_cancel₀ _ hdev.dt_pos.ne'
    have h4 : dev.dt * (yNet k - wNet k) = dev.rho * g k - g (k + 1) := by
      dsimp only [g]; linarith
    have h5 : dev.rho * g k - g (k + 1) ≤ g k - g (k + 1) := by
      linarith [mul_le_of_le_one_left (hg_nn k) hdev.rho_le_one]
    have hcoeff : 0 ≤ -cMin * (1 / dev.etaCharge) :=
      mul_nonneg (neg_nonneg.mpr hcMin) (one_div_nonneg.mpr hdev.etaCharge_pos.le)
    exact (h1.trans_le (h2.trans h3)).trans
      (by rw [h4]; exact mul_le_mul_of_nonneg_left h5 hcoeff)
  calc
    ∑ k ∈ Finset.range N,
        (dev.dt * priceTail k * (yStar.pDischarge k - yStar.pCharge k) -
          dev.dt * priceTail k * (w.pDischarge k - w.pCharge k))
      ≤ ∑ k ∈ Finset.range N, (-cMin * (1 / dev.etaCharge) * (g k - g (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = -cMin * (1 / dev.etaCharge) * ∑ k ∈ Finset.range N, (g k - g (k + 1)) :=
        (Finset.mul_sum _ _ _).symm
    _ = -cMin * (1 / dev.etaCharge) * (g 0 - g N) := by rw [Finset.sum_range_sub' g N]
    _ ≤ -cMin * (1 / dev.etaCharge) * (sH - sStar) := by
        have hcoeff : 0 ≤ -cMin * (1 / dev.etaCharge) :=
          mul_nonneg (neg_nonneg.mpr hcMin) (one_div_nonneg.mpr hdev.etaCharge_pos.le)
        have hg0 : g 0 = sH - sStar := by simp [g, S, hyStar.state_zero]
        exact mul_le_mul_of_nonneg_left (by linarith [hg_nn N]) hcoeff

/-- General tail coupling bound when `sH ≤ sStar` (valid for all `dev.Valid`, including
`dev.sMin > 0` with `dev.rho < 1`), bounding the tail objective loss by
`cMax * (1 / dev.etaCharge) * (sStar - sH)`. -/
private theorem tail_subopt_bound_low_general {dev : Device} (hdev : dev.Valid)
    {sH sStar : ℝ} (hsH_min : dev.sMin ≤ sH) (hsStar_max : sStar ≤ dev.sMax)
    (hle : sH ≤ sStar) {yStar : InfiniteSchedule}
    (hyStar : IsInfiniteFeasible { dev with sInit := sStar } yStar)
    {priceTail : ℕ → ℝ} (hsum : Summable (fun k ↦ |priceTail k|))
    {cMax : ℝ} (hcMax : 0 ≤ cMax) (hprice_ub : ∀ k : ℕ, priceTail k ≤ cMax) :
    ∃ w : InfiniteSchedule, IsInfiniteFeasible { dev with sInit := sH } w ∧
      infiniteSeriesObj { dev with sInit := sStar } priceTail yStar -
        infiniteSeriesObj { dev with sInit := sH } priceTail w ≤
          cMax * (1 / dev.etaCharge) * (sStar - sH) := by
  let yNet : ℕ → ℝ := fun k ↦
    dev.etaCharge * yStar.pCharge k - (1 / dev.etaDischarge) * yStar.pDischarge k
  let S : ℕ → ℝ := fun n ↦
    Nat.rec sH (fun k s ↦ max dev.sMin (dev.rho * s + dev.dt * yNet k)) n
  have hS_inv : ∀ k : ℕ, dev.sMin ≤ S k ∧ S k ≤ yStar.state k := by
    intro k
    induction k with
    | zero => exact ⟨hsH_min, hle.trans_eq hyStar.state_zero.symm⟩
    | succ k ih =>
      refine ⟨le_max_left _ _, max_le (hyStar.sMin_le_state k) ?_⟩
      have hst : yStar.state (k + 1) = dev.rho * yStar.state k + dev.dt * yNet k :=
        hyStar.state_succ k
      linarith [mul_le_mul_of_nonneg_left ih.2 hdev.rho_pos.le]
  let wNet : ℕ → ℝ := fun k ↦ (S (k + 1) - dev.rho * S k) / dev.dt
  have hyNet_le : ∀ k : ℕ, yNet k ≤ wNet k := fun k ↦ by
    rw [le_div_iff₀ hdev.dt_pos]
    have hge_max : dev.rho * S k + dev.dt * yNet k ≤ S (k + 1) := le_max_right _ _
    linarith
  have hwNet_ub : ∀ k : ℕ, wNet k ≤ dev.etaCharge * dev.pChargeMax := fun k ↦ by
    by_cases hcase : dev.rho * S k + dev.dt * yNet k ≤ dev.sMin
    · have hSk1 : S (k + 1) = dev.sMin := max_eq_left hcase
      rw [show wNet k = (S (k + 1) - dev.rho * S k) / dev.dt from rfl, hSk1,
        div_le_iff₀ hdev.dt_pos]
      linarith [mul_le_mul_of_nonneg_left (hS_inv k).1 hdev.rho_pos.le, hdev.sMin_maintainable]
    · have hSk1 : S (k + 1) = dev.rho * S k + dev.dt * yNet k :=
        max_eq_right (le_of_not_ge hcase)
      have hw_eq : wNet k = yNet k := by
        change (S (k + 1) - dev.rho * S k) / dev.dt = yNet k
        rw [hSk1, add_sub_cancel_left, mul_div_cancel_left₀ _ hdev.dt_pos.ne']
      rw [hw_eq]
      exact (inf_netRate_bounds hdev hyStar k).2
  let w : InfiniteSchedule :=
    ⟨fun k ↦ max (wNet k) 0 / dev.etaCharge, fun k ↦ dev.etaDischarge * max (-wNet k) 0, S⟩
  have hw_feas : IsInfiniteFeasible { dev with sInit := sH } w :=
    isInfiniteFeasible_of_netRate_seq hdev rfl (fun _ ↦ rfl)
      (fun k ↦ (hS_inv (k + 1)).1)
      (fun k ↦ (hS_inv (k + 1)).2.trans (hyStar.state_le_sMax k))
      (fun k ↦ (inf_netRate_bounds hdev hyStar k).1.trans (hyNet_le k))
      hwNet_ub
  refine ⟨w, hw_feas, infiniteSeriesObj_sub_le_of_partial hsum hyStar hw_feas fun N ↦ ?_⟩
  rw [infinitePartialObj_def, infinitePartialObj_def, ← Finset.sum_sub_distrib]
  let g : ℕ → ℝ := fun k ↦ yStar.state k - S k
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦ sub_nonneg.mpr (hS_inv k).2
  have hdev_sStar : { dev with sInit := sStar }.Valid :=
    valid_with_sInit hdev (hsH_min.trans hle) hsStar_max
  have hterm : ∀ k : ℕ,
      dev.dt * priceTail k * (yStar.pDischarge k - yStar.pCharge k) -
        dev.dt * priceTail k * (w.pDischarge k - w.pCharge k) ≤
      cMax * (1 / dev.etaCharge) * (g k - g (k + 1)) := by
    intro k
    have hy_eq := inf_pDischarge_sub_pCharge_eq_netRate hdev_sStar hyStar k
    obtain ⟨hd_nn, hd_ub⟩ := psi_lip hdev.etaCharge_pos hdev.etaDischarge_pos
      hdev.etaCharge_mul_etaDischarge_le_one (hyNet_le k)
    set d := (max (wNet k) 0 / dev.etaCharge - dev.etaDischarge * max (-wNet k) 0) -
      (max (yNet k) 0 / dev.etaCharge - dev.etaDischarge * max (-yNet k) 0)
    have hdiff_eq : (yStar.pDischarge k - yStar.pCharge k) - (w.pDischarge k - w.pCharge k) =
        d := by
      change (yStar.pDischarge k - yStar.pCharge k) -
        (dev.etaDischarge * max (-wNet k) 0 - max (wNet k) 0 / dev.etaCharge) = d
      rw [hy_eq]
      dsimp only [yNet, d]
      ring
    have h1 : dev.dt * priceTail k * (yStar.pDischarge k - yStar.pCharge k) -
        dev.dt * priceTail k * (w.pDischarge k - w.pCharge k) =
        dev.dt * priceTail k * d := by
      rw [← mul_sub, hdiff_eq]
    have h2 : dev.dt * priceTail k * d ≤ dev.dt * cMax * d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hprice_ub k) hdev.dt_pos.le) hd_nn
    have h3 : dev.dt * cMax * d ≤
        cMax * (1 / dev.etaCharge) * (dev.dt * (wNet k - yNet k)) := by
      have := mul_le_mul_of_nonneg_left hd_ub (mul_nonneg hcMax hdev.dt_pos.le)
      linarith
    have hstep_y : yStar.state (k + 1) = dev.rho * yStar.state k + dev.dt * yNet k :=
      hyStar.state_succ k
    have hstep_w : dev.dt * wNet k = S (k + 1) - dev.rho * S k :=
      mul_div_cancel₀ _ hdev.dt_pos.ne'
    have h4 : dev.dt * (wNet k - yNet k) = dev.rho * g k - g (k + 1) := by
      dsimp only [g]; linarith
    have h5 : dev.rho * g k - g (k + 1) ≤ g k - g (k + 1) := by
      linarith [mul_le_of_le_one_left (hg_nn k) hdev.rho_le_one]
    have hcoeff : 0 ≤ cMax * (1 / dev.etaCharge) :=
      mul_nonneg hcMax (one_div_nonneg.mpr hdev.etaCharge_pos.le)
    exact (h1.trans_le (h2.trans h3)).trans
      (by rw [h4]; exact mul_le_mul_of_nonneg_left h5 hcoeff)
  calc
    ∑ k ∈ Finset.range N,
        (dev.dt * priceTail k * (yStar.pDischarge k - yStar.pCharge k) -
          dev.dt * priceTail k * (w.pDischarge k - w.pCharge k))
      ≤ ∑ k ∈ Finset.range N, (cMax * (1 / dev.etaCharge) * (g k - g (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = cMax * (1 / dev.etaCharge) * ∑ k ∈ Finset.range N, (g k - g (k + 1)) :=
        (Finset.mul_sum _ _ _).symm
    _ = cMax * (1 / dev.etaCharge) * (g 0 - g N) := by rw [Finset.sum_range_sub' g N]
    _ ≤ cMax * (1 / dev.etaCharge) * (sStar - sH) := by
        have hcoeff : 0 ≤ cMax * (1 / dev.etaCharge) :=
          mul_nonneg hcMax (one_div_nonneg.mpr hdev.etaCharge_pos.le)
        have hg0 : g 0 = sStar - sH := by simp [g, S, hyStar.state_zero]
        exact mul_le_mul_of_nonneg_left (by linarith [hg_nn N]) hcoeff

/-- Sharpened tail coupling bound when `sH ≤ sStar` under `dev.sMin ≤ 0 ∨ dev.rho = 1`: by only
reducing discharging without increasing charging, the tail objective loss is bounded by
`cMax * dev.etaDischarge * (sStar - sH)`. -/
private theorem tail_subopt_bound_low_paper {dev : Device} (hdev : dev.Valid)
    (hfloor : dev.sMin ≤ 0 ∨ dev.rho = 1)
    {sH sStar : ℝ} (hsH_min : dev.sMin ≤ sH)
    (hle : sH ≤ sStar) {yStar : InfiniteSchedule}
    (hyStar : IsInfiniteFeasible { dev with sInit := sStar } yStar)
    {priceTail : ℕ → ℝ} (hsum : Summable (fun k ↦ |priceTail k|))
    {cMax : ℝ} (hcMax : 0 ≤ cMax) (hprice_ub : ∀ k : ℕ, priceTail k ≤ cMax) :
    ∃ w : InfiniteSchedule, IsInfiniteFeasible { dev with sInit := sH } w ∧
      infiniteSeriesObj { dev with sInit := sStar } priceTail yStar -
        infiniteSeriesObj { dev with sInit := sH } priceTail w ≤
          cMax * dev.etaDischarge * (sStar - sH) := by
  let S : ℕ → ℝ := fun n ↦
    Nat.rec sH
      (fun k s ↦ min (yStar.state (k + 1)) (dev.rho * s + dev.dt * dev.etaCharge * yStar.pCharge k))
      n
  have hS_inv : ∀ k : ℕ, dev.sMin ≤ S k ∧ S k ≤ yStar.state k := by
    intro k
    induction k with
    | zero => exact ⟨hsH_min, hle.trans_eq hyStar.state_zero.symm⟩
    | succ k ih =>
      refine ⟨le_min (hyStar.sMin_le_state k) ?_, min_le_left _ _⟩
      have hcharge_nn : 0 ≤ dev.dt * dev.etaCharge * yStar.pCharge k :=
        mul_nonneg (mul_nonneg hdev.dt_pos.le hdev.etaCharge_pos.le) (hyStar.pCharge_nonneg k)
      have hrho_min : dev.sMin ≤ dev.rho * S k := by
        rcases hfloor with hs0 | hr1
        · rcases le_or_gt 0 (S k) with hSk | hSk
          · exact hs0.trans (mul_nonneg hdev.rho_pos.le hSk)
          · have : S k ≤ dev.rho * S k := by nlinarith [hdev.rho_le_one]
            exact ih.1.trans this
        · rw [hr1, one_mul]; exact ih.1
      linarith
  let wD : ℕ → ℝ := fun k ↦
    (dev.etaDischarge / dev.dt) *
      (dev.rho * S k + dev.dt * dev.etaCharge * yStar.pCharge k - S (k + 1))
  have hwD_bounds : ∀ k : ℕ, 0 ≤ wD k ∧ wD k ≤ yStar.pDischarge k := by
    intro k
    have hcoeff : 0 < dev.etaDischarge / dev.dt := div_pos hdev.etaDischarge_pos hdev.dt_pos
    have hnn : 0 ≤ dev.rho * S k + dev.dt * dev.etaCharge * yStar.pCharge k - S (k + 1) :=
      sub_nonneg.mpr (min_le_right _ _)
    refine ⟨mul_nonneg hcoeff.le hnn, ?_⟩
    by_cases hcase : yStar.state (k + 1) ≤ dev.rho * S k + dev.dt * dev.etaCharge * yStar.pCharge k
    · have hSk1 : S (k + 1) = yStar.state (k + 1) := min_eq_left hcase
      have hst : yStar.state (k + 1) =
          dev.rho * yStar.state k +
            dev.dt * (dev.etaCharge * yStar.pCharge k -
              (1 / dev.etaDischarge) * yStar.pDischarge k) :=
        hyStar.state_succ k
      have hdt_mul : dev.dt * ((1 / dev.etaDischarge) * yStar.pDischarge k) =
          (dev.dt / dev.etaDischarge) * yStar.pDischarge k := by ring
      have hdiff_le :
          dev.rho * S k + dev.dt * dev.etaCharge * yStar.pCharge k - S (k + 1) ≤
            (dev.dt / dev.etaDischarge) * yStar.pDischarge k := by
        rw [hSk1, hst]
        linarith [mul_le_mul_of_nonneg_left (hS_inv k).2 hdev.rho_pos.le, hdt_mul]
      calc
        wD k ≤ (dev.etaDischarge / dev.dt) * ((dev.dt / dev.etaDischarge) * yStar.pDischarge k) :=
          mul_le_mul_of_nonneg_left hdiff_le hcoeff.le
        _ = yStar.pDischarge k := by
          have hdt0 := hdev.dt_pos.ne'
          have hd0 := hdev.etaDischarge_pos.ne'
          field_simp
    · have hSk1 : S (k + 1) = dev.rho * S k + dev.dt * dev.etaCharge * yStar.pCharge k :=
        min_eq_right (le_of_not_ge hcase)
      have hw0 : wD k = 0 := by
        change (dev.etaDischarge / dev.dt) * (_ - S (k + 1)) = 0
        rw [hSk1, sub_self, mul_zero]
      rw [hw0]
      exact hyStar.pDischarge_nonneg k
  let w : InfiniteSchedule := ⟨yStar.pCharge, wD, S⟩
  have hw_feas : IsInfiniteFeasible { dev with sInit := sH } w := by
    refine ⟨rfl, fun k ↦ ?_, fun k ↦ (hS_inv (k + 1)).1,
      fun k ↦ (hS_inv (k + 1)).2.trans (hyStar.state_le_sMax k),
      fun k ↦ hyStar.pCharge_nonneg k, fun k ↦ hyStar.pCharge_le_max k,
      fun k ↦ (hwD_bounds k).1,
      fun k ↦ (hwD_bounds k).2.trans (hyStar.pDischarge_le_max k), fun k ↦ ?_⟩
    · dsimp only [w, wD]
      have hdt0 := hdev.dt_pos.ne'
      have hd0 := hdev.etaDischarge_pos.ne'
      field_simp
      ring
    · dsimp only [w]
      rcases mul_eq_zero.mp (hyStar.complementarity k) with hc0 | hd0
      · rw [hc0, zero_mul]
      · have hw0 : wD k = 0 := le_antisymm ((hwD_bounds k).2.trans_eq hd0) (hwD_bounds k).1
        rw [hw0, mul_zero]
  refine ⟨w, hw_feas, infiniteSeriesObj_sub_le_of_partial hsum hyStar hw_feas fun N ↦ ?_⟩
  rw [infinitePartialObj_def, infinitePartialObj_def, ← Finset.sum_sub_distrib]
  let g : ℕ → ℝ := fun k ↦ yStar.state k - S k
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k ↦ sub_nonneg.mpr (hS_inv k).2
  have hterm : ∀ k : ℕ,
      dev.dt * priceTail k * (yStar.pDischarge k - yStar.pCharge k) -
        dev.dt * priceTail k * (w.pDischarge k - w.pCharge k) ≤
      cMax * dev.etaDischarge * (g k - g (k + 1)) := by
    intro k
    have hdiff : (yStar.pDischarge k - yStar.pCharge k) - (w.pDischarge k - w.pCharge k) =
        yStar.pDischarge k - wD k := by
      dsimp only [w]; ring
    have hd_nn : 0 ≤ yStar.pDischarge k - wD k := sub_nonneg.mpr (hwD_bounds k).2
    have h1 : dev.dt * priceTail k * (yStar.pDischarge k - yStar.pCharge k) -
        dev.dt * priceTail k * (w.pDischarge k - w.pCharge k) ≤
        cMax * (dev.dt * (yStar.pDischarge k - wD k)) := by
      rw [← mul_sub, hdiff]
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hprice_ub k) hdev.dt_pos.le) hd_nn
      linarith
    have hstep_y : yStar.state (k + 1) =
        dev.rho * yStar.state k +
          dev.dt * (dev.etaCharge * yStar.pCharge k -
            (1 / dev.etaDischarge) * yStar.pDischarge k) :=
      hyStar.state_succ k
    have hstep_w : S (k + 1) =
        dev.rho * S k +
          dev.dt * (dev.etaCharge * yStar.pCharge k - (1 / dev.etaDischarge) * wD k) :=
      hw_feas.state_succ k
    have hdt_diff : dev.dt * (yStar.pDischarge k - wD k) =
        dev.etaDischarge * (dev.rho * g k - g (k + 1)) := by
      have hd0 := hdev.etaDischarge_pos.ne'
      have hsub : g (k + 1) = dev.rho * g k -
          (dev.dt / dev.etaDischarge) * (yStar.pDischarge k - wD k) := by
        dsimp only [g]
        rw [hstep_y, hstep_w]
        ring
      have hmul := congrArg (fun r ↦ dev.etaDischarge * r) hsub
      field_simp at hmul
      linarith
    have h5 : dev.rho * g k - g (k + 1) ≤ g k - g (k + 1) := by
      linarith [mul_le_of_le_one_left (hg_nn k) hdev.rho_le_one]
    have hcoeff : 0 ≤ cMax * dev.etaDischarge := mul_nonneg hcMax hdev.etaDischarge_pos.le
    exact h1.trans (by
      rw [hdt_diff, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h5 hcoeff)
  calc
    ∑ k ∈ Finset.range N,
        (dev.dt * priceTail k * (yStar.pDischarge k - yStar.pCharge k) -
          dev.dt * priceTail k * (w.pDischarge k - w.pCharge k))
      ≤ ∑ k ∈ Finset.range N, (cMax * dev.etaDischarge * (g k - g (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = cMax * dev.etaDischarge * ∑ k ∈ Finset.range N, (g k - g (k + 1)) :=
        (Finset.mul_sum _ _ _).symm
    _ = cMax * dev.etaDischarge * (g 0 - g N) := by rw [Finset.sum_range_sub' g N]
    _ ≤ cMax * dev.etaDischarge * (sStar - sH) := by
        have hcoeff : 0 ≤ cMax * dev.etaDischarge := mul_nonneg hcMax hdev.etaDischarge_pos.le
        have hg0 : g 0 = sStar - sH := by simp [g, S, hyStar.state_zero]
        exact mul_le_mul_of_nonneg_left (by linarith [hg_nn N]) hcoeff

/-! ### Suboptimality upper bounds over the infinite horizon -/

/-- Nonnegativity of the suboptimality gap `ΔZ` between an optimal infinite-horizon schedule and
any feasible decision-horizon schedule `xDH` followed by an optimal tail continuation `yR`. -/
theorem subopt_gap_nonneg {dev : Device} {H : ℕ} {price : ℕ → ℝ}
    (hsum : Summable (fun t ↦ |price t|))
    {xInf : InfiniteSchedule} (hxInf : xInf ∈ infiniteOptSet dev price)
    {xDH : Schedule H} (hxDH : IsFeasible dev H xDH)
    {sH : ℝ} (hxDH_end : xDH.state (Fin.last H) = sH)
    {yR : InfiniteSchedule}
    (hyR : yR ∈ infiniteOptSet { dev with sInit := sH } (fun k ↦ price (k + H))) :
    0 ≤ infiniteSeriesObj dev price xInf -
      (objective dev H (fun t : Fin H ↦ price t.1) xDH +
        infiniteSeriesObj { dev with sInit := sH } (fun k ↦ price (k + H)) yR) := by
  rw [mem_infiniteOptSet_iff] at hxInf hyR
  have hs := isInfiniteFeasible_spliceWithTail hxDH hxDH_end hyR.1
  rw [← infiniteSeriesObj_spliceWithTail hsum hxDH hxDH_end hyR.1]
  exact sub_nonneg.mpr (hxInf.2 hs)

/-- Suboptimality upper bound under `dev.sMin ≤ 0 ∨ dev.rho = 1` when the infinite-horizon
optimal state `xInf.state H` lies in `[sLowH, sHighH]`, `xDH` is any feasible decision-horizon
schedule with terminal state `sH`, and future prices after `H` lie in `[cMin, cMax]` with
`cMin ≤ 0 ≤ cMax`. -/
theorem prop2_subopt_bound_paper {dev : Device} (hdev : dev.Valid)
    (hfloor : dev.sMin ≤ 0 ∨ dev.rho = 1) {H : ℕ}
    {price : ℕ → ℝ} (hsum : Summable (fun t ↦ |price t|))
    {cMin cMax : ℝ} (hcMin : cMin ≤ 0) (hcMax : 0 ≤ cMax)
    (hprice_bounds : ∀ t : ℕ, H ≤ t → cMin ≤ price t ∧ price t ≤ cMax)
    {sLowH sHighH : ℝ}
    {xInf : InfiniteSchedule} (hxInf : xInf ∈ infiniteOptSet dev price)
    (hxInf_H : xInf.state H ∈ Set.Icc sLowH sHighH)
    {xDH : Schedule H} (hxDH : IsFeasible dev H xDH)
    {sH : ℝ} (hxDH_end : xDH.state (Fin.last H) = sH)
    {yR : InfiniteSchedule}
    (hyR : yR ∈ infiniteOptSet { dev with sInit := sH } (fun k ↦ price (k + H)))
    {xOptDH : Schedule H}
    (hxOptDH : xOptDH ∈ decisionHorizonOptSet dev H (fun t : Fin H ↦ price t.1) sLowH sHighH) :
    infiniteSeriesObj dev price xInf -
      (objective dev H (fun t : Fin H ↦ price t.1) xDH +
        infiniteSeriesObj { dev with sInit := sH } (fun k ↦ price (k + H)) yR) ≤
      suboptBoundPaper dev cMin cMax sLowH sHighH sH
        (objective dev H (fun t : Fin H ↦ price t.1) xOptDH)
        (objective dev H (fun t : Fin H ↦ price t.1) xDH) := by
  rw [mem_infiniteOptSet_iff] at hxInf hyR
  rw [mem_decisionHorizonOptSet_iff] at hxOptDH
  rw [suboptBoundPaper_def, infiniteSeriesObj_eq_trunc_add_shift hsum hxInf.1 H]
  have htr_feas : IsFeasible dev H (xInf.trunc H) := hxInf.1.trunc H
  have htr_state : (xInf.trunc H).state (Fin.last H) = xInf.state H := by
    simp [Fin.last]
  have hDH_le : objective dev H (fun t : Fin H ↦ price t.1) (xInf.trunc H) ≤
      objective dev H (fun t : Fin H ↦ price t.1) xOptDH :=
    hxOptDH.2.2 ⟨htr_feas, htr_state.symm ▸ hxInf_H⟩
  let priceTail : ℕ → ℝ := fun k ↦ price (k + H)
  have hsum_tail : Summable (fun k ↦ |priceTail k|) := (summable_nat_add_iff H).mpr hsum
  have hyStar_feas := isInfiniteFeasible_shiftInfSchedule hxInf.1 H
  have hsStar_min : dev.sMin ≤ xInf.state H := by
    simpa [Fin.last] using
      (isFeasible_def dev H (xInf.trunc H)).mp htr_feas |>.sMin_le_state_all
        hdev.sMin_le_sInit (Fin.last H)
  have hsH_min : dev.sMin ≤ sH := by
    rw [← hxDH_end]
    exact ((isFeasible_def dev H xDH).mp hxDH).sMin_le_state_all hdev.sMin_le_sInit (Fin.last H)
  have hsH_max : sH ≤ dev.sMax := by
    rw [← hxDH_end]
    exact ((isFeasible_def dev H xDH).mp hxDH).state_le_sMax_all hdev.sInit_le_sMax (Fin.last H)
  have htail_le :
      infiniteSeriesObj { dev with sInit := xInf.state H } priceTail (shiftInfSchedule H xInf) -
        infiniteSeriesObj { dev with sInit := sH } priceTail yR ≤
      max (-cMin * (1 / dev.etaCharge) * (sH - sLowH))
        (cMax * dev.etaDischarge * (sHighH - sH)) := by
    rcases le_total (xInf.state H) sH with hle | hle
    · obtain ⟨w, hw_feas, hw_bd⟩ := tail_subopt_bound_high hdev hsStar_min hsH_max hle
        hyStar_feas hsum_tail hcMin (fun k ↦ (hprice_bounds (k + H) (Nat.le_add_left H k)).1)
      have hw_opt : infiniteSeriesObj { dev with sInit := sH } priceTail w ≤
          infiniteSeriesObj { dev with sInit := sH } priceTail yR := hyR.2 hw_feas
      have hcoeff : 0 ≤ -cMin * (1 / dev.etaCharge) :=
        mul_nonneg (neg_nonneg.mpr hcMin) (one_div_nonneg.mpr hdev.etaCharge_pos.le)
      have hmono : -cMin * (1 / dev.etaCharge) * (sH - xInf.state H) ≤
          -cMin * (1 / dev.etaCharge) * (sH - sLowH) :=
        mul_le_mul_of_nonneg_left (by linarith [hxInf_H.1]) hcoeff
      exact (by linarith : _ ≤ -cMin * (1 / dev.etaCharge) * (sH - xInf.state H)).trans
        (hmono.trans (le_max_left _ _))
    · obtain ⟨w, hw_feas, hw_bd⟩ := tail_subopt_bound_low_paper hdev hfloor hsH_min hle
        hyStar_feas hsum_tail hcMax (fun k ↦ (hprice_bounds (k + H) (Nat.le_add_left H k)).2)
      have hw_opt : infiniteSeriesObj { dev with sInit := sH } priceTail w ≤
          infiniteSeriesObj { dev with sInit := sH } priceTail yR := hyR.2 hw_feas
      have hcoeff : 0 ≤ cMax * dev.etaDischarge := mul_nonneg hcMax hdev.etaDischarge_pos.le
      have hmono : cMax * dev.etaDischarge * (xInf.state H - sH) ≤
          cMax * dev.etaDischarge * (sHighH - sH) :=
        mul_le_mul_of_nonneg_left (by linarith [hxInf_H.2]) hcoeff
      exact (by linarith : _ ≤ cMax * dev.etaDischarge * (xInf.state H - sH)).trans
        (hmono.trans (le_max_right _ _))
  dsimp only [priceTail] at htail_le
  linarith

/-- General suboptimality upper bound valid for every `dev.Valid` (without requiring
`dev.sMin ≤ 0 ∨ dev.rho = 1`) when `xInf.state H ∈ [sLowH, sHighH]` and `xDH` is any feasible
decision-horizon schedule with terminal state `sH`, using factor `1 / dev.etaCharge` on both sides
of the maximum. -/
theorem prop2_subopt_bound_general {dev : Device} (hdev : dev.Valid) {H : ℕ}
    {price : ℕ → ℝ} (hsum : Summable (fun t ↦ |price t|))
    {cMin cMax : ℝ} (hcMin : cMin ≤ 0) (hcMax : 0 ≤ cMax)
    (hprice_bounds : ∀ t : ℕ, H ≤ t → cMin ≤ price t ∧ price t ≤ cMax)
    {sLowH sHighH : ℝ}
    {xInf : InfiniteSchedule} (hxInf : xInf ∈ infiniteOptSet dev price)
    (hxInf_H : xInf.state H ∈ Set.Icc sLowH sHighH)
    {xDH : Schedule H} (hxDH : IsFeasible dev H xDH)
    {sH : ℝ} (hxDH_end : xDH.state (Fin.last H) = sH)
    {yR : InfiniteSchedule}
    (hyR : yR ∈ infiniteOptSet { dev with sInit := sH } (fun k ↦ price (k + H)))
    {xOptDH : Schedule H}
    (hxOptDH : xOptDH ∈ decisionHorizonOptSet dev H (fun t : Fin H ↦ price t.1) sLowH sHighH) :
    infiniteSeriesObj dev price xInf -
      (objective dev H (fun t : Fin H ↦ price t.1) xDH +
        infiniteSeriesObj { dev with sInit := sH } (fun k ↦ price (k + H)) yR) ≤
      suboptBoundGeneral dev cMin cMax sLowH sHighH sH
        (objective dev H (fun t : Fin H ↦ price t.1) xOptDH)
        (objective dev H (fun t : Fin H ↦ price t.1) xDH) := by
  rw [mem_infiniteOptSet_iff] at hxInf hyR
  rw [mem_decisionHorizonOptSet_iff] at hxOptDH
  rw [suboptBoundGeneral_def, infiniteSeriesObj_eq_trunc_add_shift hsum hxInf.1 H]
  have htr_feas : IsFeasible dev H (xInf.trunc H) := hxInf.1.trunc H
  have htr_state : (xInf.trunc H).state (Fin.last H) = xInf.state H := by
    simp [Fin.last]
  have hDH_le : objective dev H (fun t : Fin H ↦ price t.1) (xInf.trunc H) ≤
      objective dev H (fun t : Fin H ↦ price t.1) xOptDH :=
    hxOptDH.2.2 ⟨htr_feas, htr_state.symm ▸ hxInf_H⟩
  let priceTail : ℕ → ℝ := fun k ↦ price (k + H)
  have hsum_tail : Summable (fun k ↦ |priceTail k|) := (summable_nat_add_iff H).mpr hsum
  have hyStar_feas := isInfiniteFeasible_shiftInfSchedule hxInf.1 H
  have hsStar_min : dev.sMin ≤ xInf.state H := by
    simpa [Fin.last] using
      (isFeasible_def dev H (xInf.trunc H)).mp htr_feas |>.sMin_le_state_all
        hdev.sMin_le_sInit (Fin.last H)
  have hsStar_max : xInf.state H ≤ dev.sMax := by
    simpa [Fin.last] using
      (isFeasible_def dev H (xInf.trunc H)).mp htr_feas |>.state_le_sMax_all
        hdev.sInit_le_sMax (Fin.last H)
  have hsH_min : dev.sMin ≤ sH := by
    rw [← hxDH_end]
    exact ((isFeasible_def dev H xDH).mp hxDH).sMin_le_state_all hdev.sMin_le_sInit (Fin.last H)
  have hsH_max : sH ≤ dev.sMax := by
    rw [← hxDH_end]
    exact ((isFeasible_def dev H xDH).mp hxDH).state_le_sMax_all hdev.sInit_le_sMax (Fin.last H)
  have htail_le :
      infiniteSeriesObj { dev with sInit := xInf.state H } priceTail (shiftInfSchedule H xInf) -
        infiniteSeriesObj { dev with sInit := sH } priceTail yR ≤
      max (-cMin * (1 / dev.etaCharge) * (sH - sLowH))
        (cMax * (1 / dev.etaCharge) * (sHighH - sH)) := by
    rcases le_total (xInf.state H) sH with hle | hle
    · obtain ⟨w, hw_feas, hw_bd⟩ := tail_subopt_bound_high hdev hsStar_min hsH_max hle
        hyStar_feas hsum_tail hcMin (fun k ↦ (hprice_bounds (k + H) (Nat.le_add_left H k)).1)
      have hw_opt : infiniteSeriesObj { dev with sInit := sH } priceTail w ≤
          infiniteSeriesObj { dev with sInit := sH } priceTail yR := hyR.2 hw_feas
      have hcoeff : 0 ≤ -cMin * (1 / dev.etaCharge) :=
        mul_nonneg (neg_nonneg.mpr hcMin) (one_div_nonneg.mpr hdev.etaCharge_pos.le)
      have hmono : -cMin * (1 / dev.etaCharge) * (sH - xInf.state H) ≤
          -cMin * (1 / dev.etaCharge) * (sH - sLowH) :=
        mul_le_mul_of_nonneg_left (by linarith [hxInf_H.1]) hcoeff
      exact (by linarith : _ ≤ -cMin * (1 / dev.etaCharge) * (sH - xInf.state H)).trans
        (hmono.trans (le_max_left _ _))
    · obtain ⟨w, hw_feas, hw_bd⟩ := tail_subopt_bound_low_general hdev hsH_min hsStar_max hle
        hyStar_feas hsum_tail hcMax (fun k ↦ (hprice_bounds (k + H) (Nat.le_add_left H k)).2)
      have hw_opt : infiniteSeriesObj { dev with sInit := sH } priceTail w ≤
          infiniteSeriesObj { dev with sInit := sH } priceTail yR := hyR.2 hw_feas
      have hcoeff : 0 ≤ cMax * (1 / dev.etaCharge) :=
        mul_nonneg hcMax (one_div_nonneg.mpr hdev.etaCharge_pos.le)
      have hmono : cMax * (1 / dev.etaCharge) * (xInf.state H - sH) ≤
          cMax * (1 / dev.etaCharge) * (sHighH - sH) :=
        mul_le_mul_of_nonneg_left (by linarith [hxInf_H.2]) hcoeff
      exact (by linarith : _ ≤ cMax * (1 / dev.etaCharge) * (xInf.state H - sH)).trans
        (hmono.trans (le_max_right _ _))
  dsimp only [priceTail] at htail_le
  linarith

/-! ### Envelope bridge to extreme fixed-endpoint solutions -/

private lemma fin_pDischarge_sub_pCharge_eq_min {dev : Device} (hdev : dev.Valid)
    {T : ℕ} {x : Schedule T} (hx : IsFeasibleFrom dev dev.sInit T x) (t : Fin T) :
    x.pDischarge t - x.pCharge t =
      min (-dev.etaDischarge * (dev.etaCharge * x.pCharge t -
          (1 / dev.etaDischarge) * x.pDischarge t))
        (-(dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t) /
          dev.etaCharge) := by
  have hc := hdev.etaCharge_pos
  have hd := hdev.etaDischarge_pos
  rcases mul_eq_zero.mp (hx.complementarity t) with hc0 | hd0
  · rw [hc0]
    have hp := hx.pDischarge_nonneg t
    have h1 : -dev.etaDischarge * (dev.etaCharge * 0 - (1 / dev.etaDischarge) * x.pDischarge t) =
        x.pDischarge t := by
      have hd_ne := hd.ne'
      field_simp
      ring
    have h2 : -(dev.etaCharge * 0 - (1 / dev.etaDischarge) * x.pDischarge t) / dev.etaCharge =
        (1 / (dev.etaCharge * dev.etaDischarge)) * x.pDischarge t := by
      have hc_ne := hc.ne'
      have hd_ne := hd.ne'
      field_simp
      ring
    rw [h1, h2, sub_zero, min_eq_left]
    have hge : 1 ≤ 1 / (dev.etaCharge * dev.etaDischarge) :=
      (le_div_iff₀ hdev.etaCharge_mul_etaDischarge_pos).mpr
        (by linarith [hdev.etaCharge_mul_etaDischarge_le_one])
    exact le_mul_of_one_le_left hp hge
  · rw [hd0]
    have hp := hx.pCharge_nonneg t
    have h1 : -dev.etaDischarge * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * 0) =
        -(dev.etaCharge * dev.etaDischarge) * x.pCharge t := by ring
    have h2 : -(dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * 0) / dev.etaCharge =
        -x.pCharge t := by
      have hc_ne := hc.ne'
      field_simp
      ring
    rw [h1, h2, zero_sub, min_eq_right]
    nlinarith [hdev.etaCharge_mul_etaDischarge_le_one]

private lemma ofNetRate_pDischarge_sub_pCharge_eq_min {dev : Device} (hdev : dev.Valid)
    (T : ℕ) (u : Fin T → ℝ) (t : Fin T) :
    (Schedule.ofNetRate dev T dev.sInit u).pDischarge t -
        (Schedule.ofNetRate dev T dev.sInit u).pCharge t =
      min (-dev.etaDischarge * u t) (-u t / dev.etaCharge) := by
  have hc := hdev.etaCharge_pos
  have hle : dev.etaDischarge ≤ 1 / dev.etaCharge :=
    (le_div_iff₀ hc).mpr (by linarith [hdev.etaCharge_mul_etaDischarge_le_one])
  rw [Schedule.ofNetRate_pDischarge, Schedule.ofNetRate_pCharge]
  rcases le_total (u t) 0 with hu | hu
  · rw [max_eq_left (neg_nonneg.mpr hu), max_eq_right hu, zero_div, sub_zero, min_eq_left]
    · ring
    · have := mul_le_mul_of_nonneg_right hle (neg_nonneg.mpr hu)
      linarith [show (1 / dev.etaCharge) * (-u t) = -u t / dev.etaCharge by ring]
  · rw [max_eq_right (neg_nonpos.mpr hu), max_eq_left hu, mul_zero, zero_sub,
      show -u t / dev.etaCharge = -(u t / dev.etaCharge) by ring, min_eq_right]
    have h1 : dev.etaDischarge * u t ≤ (1 / dev.etaCharge) * u t :=
      mul_le_mul_of_nonneg_right hle hu
    linarith [show (1 / dev.etaCharge) * u t = u t / dev.etaCharge by ring]

private lemma ofNetRate_own_state_eq {dev : Device} (hdev : dev.Valid) {T : ℕ} {z : Schedule T}
    (hz : IsFeasibleFrom dev dev.sInit T z) (k : Fin (T + 1)) :
    (Schedule.ofNetRate dev T dev.sInit
      (fun t ↦ dev.etaCharge * z.pCharge t - (1 / dev.etaDischarge) * z.pDischarge t)).state k =
      z.state k := by
  refine Fin.induction ?_ (fun t ih ↦ ?_) k
  · rw [Schedule.ofNetRate_state_zero, hz.state_zero]
  · rw [Schedule.ofNetRate_state_succ_of_ne_zero dev hdev.etaCharge_pos.ne'
      hdev.etaDischarge_pos.ne', ih, hz.state_succ t]

/-- Under nonnegative forecast prices or lossless round-trip conversion, for any extreme
fixed-endpoint optimal schedules `xLow ∈ minEndOptSet dev T priceHat` and
`xHigh ∈ maxEndOptSet dev T priceHat` with `xLow.state H ≤ xHigh.state H` and any reachable
terminal state `sEnd`, there exists `xStar ∈ fixedEndOptSet dev T priceHat sEnd` with
`xStar.state H ∈ [xLow.state H, xHigh.state H]`. -/
theorem exists_mem_fixedEndOptSet_state_mem_Icc {dev : Device} (hdev : dev.Valid)
    {H T : ℕ} (hHT : H ≤ T) {priceHat : Fin T → ℝ}
    (hprice : (∀ t : Fin T, 0 ≤ priceHat t) ∨ dev.roundTripEff = 1)
    {xLow : Schedule T} (hxLow : xLow ∈ minEndOptSet dev T priceHat)
    {xHigh : Schedule T} (hxHigh : xHigh ∈ maxEndOptSet dev T priceHat)
    (hleH : xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩ ≤ xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩)
    {sEnd : ℝ} (hsEnd : sEnd ∈ Set.Icc (minReachable dev T) (maxReachable dev T)) :
    ∃ xStar ∈ fixedEndOptSet dev T priceHat sEnd,
      xStar.state ⟨H, Nat.lt_succ_of_le hHT⟩ ∈
        Set.Icc (xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩)
          (xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩) := by
  let iH : Fin (T + 1) := ⟨H, Nat.lt_succ_of_le hHT⟩
  obtain ⟨x₁, hx₁_mem, hx₁_ge⟩ := lemma1_lower hdev hprice hxLow hsEnd
  obtain ⟨x₂, hx₂_mem, hx₂_le⟩ := lemma1_upper hdev hprice hxHigh hsEnd
  by_cases h1 : x₁.state iH ≤ xHigh.state iH
  · exact ⟨x₁, hx₁_mem, ⟨hx₁_ge iH, h1⟩⟩
  by_cases h2 : xLow.state iH ≤ x₂.state iH
  · exact ⟨x₂, hx₂_mem, ⟨h2, hx₂_le iH⟩⟩
  push Not at h1 h2
  have hlt : x₂.state iH < x₁.state iH := h2.trans (hleH.trans_lt h1)
  let lam : ℝ := (xLow.state iH - x₂.state iH) / (x₁.state iH - x₂.state iH)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h1lam : 0 ≤ 1 - lam := by linarith
  rw [mem_fixedEndOptSet_iff] at hx₁_mem hx₂_mem
  have hx₁_f := (isFeasible_def dev T x₁).mp hx₁_mem.1
  have hx₂_f := (isFeasible_def dev T x₂).mp hx₂_mem.1
  let u₁ : Fin T → ℝ := fun t ↦
    dev.etaCharge * x₁.pCharge t - (1 / dev.etaDischarge) * x₁.pDischarge t
  let u₂ : Fin T → ℝ := fun t ↦
    dev.etaCharge * x₂.pCharge t - (1 / dev.etaDischarge) * x₂.pDischarge t
  let u : Fin T → ℝ := fun t ↦ (1 - lam) * u₂ t + lam * u₁ t
  let xStar := Schedule.ofNetRate dev T dev.sInit u
  have hxStar_st : ∀ k : Fin (T + 1), xStar.state k = (1 - lam) * x₂.state k + lam * x₁.state k :=
    fun k ↦ by
      rw [show xStar.state k = _ from ofNetRate_state_convex hdev.etaCharge_pos.ne'
        hdev.etaDischarge_pos.ne' T dev.sInit u₂ u₁ lam k,
        ofNetRate_own_state_eq hdev hx₂_f k, ofNetRate_own_state_eq hdev hx₁_f k]
  have hu_bounds : ∀ t : Fin T,
      -dev.pDischargeMax / dev.etaDischarge ≤ u t ∧ u t ≤ dev.etaCharge * dev.pChargeMax := by
    intro t
    have hc := hdev.etaCharge_pos
    have hd := hdev.etaDischarge_pos
    have hu₁_lb : -dev.pDischargeMax / dev.etaDischarge ≤ u₁ t := by
      have h : (1 / dev.etaDischarge) * x₁.pDischarge t ≤ dev.pDischargeMax / dev.etaDischarge := by
        simpa [one_div, div_eq_mul_inv, mul_comm] using
          mul_le_mul_of_nonneg_left (hx₁_f.pDischarge_le_max t) (inv_nonneg.mpr hd.le)
      have := mul_nonneg hc.le (hx₁_f.pCharge_nonneg t)
      rw [neg_div]; dsimp only [u₁]; linarith
    have hu₂_lb : -dev.pDischargeMax / dev.etaDischarge ≤ u₂ t := by
      have h : (1 / dev.etaDischarge) * x₂.pDischarge t ≤ dev.pDischargeMax / dev.etaDischarge := by
        simpa [one_div, div_eq_mul_inv, mul_comm] using
          mul_le_mul_of_nonneg_left (hx₂_f.pDischarge_le_max t) (inv_nonneg.mpr hd.le)
      have := mul_nonneg hc.le (hx₂_f.pCharge_nonneg t)
      rw [neg_div]; dsimp only [u₂]; linarith
    have hu₁_ub : u₁ t ≤ dev.etaCharge * dev.pChargeMax := by
      have := mul_le_mul_of_nonneg_left (hx₁_f.pCharge_le_max t) hc.le
      have := mul_nonneg (one_div_nonneg.mpr hd.le) (hx₁_f.pDischarge_nonneg t)
      dsimp only [u₁]; linarith
    have hu₂_ub : u₂ t ≤ dev.etaCharge * dev.pChargeMax := by
      have := mul_le_mul_of_nonneg_left (hx₂_f.pCharge_le_max t) hc.le
      have := mul_nonneg (one_div_nonneg.mpr hd.le) (hx₂_f.pDischarge_nonneg t)
      dsimp only [u₂]; linarith
    dsimp only [u]
    exact ⟨by nlinarith, by nlinarith⟩
  have hxStar_feas : IsFeasible dev T xStar := by
    rw [isFeasible_def]
    have hc := hdev.etaCharge_pos
    have hd := hdev.etaDischarge_pos
    refine ⟨Schedule.ofNetRate_state_zero _ _ _ _, Schedule.ofNetRate_state_succ _ _ _ _,
      fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
      Schedule.ofNetRate_complementarity _ _ _ _⟩
    · rw [hxStar_st t.succ]
      nlinarith [hx₂_f.sMin_le_state t, hx₁_f.sMin_le_state t]
    · rw [hxStar_st t.succ]
      nlinarith [hx₂_f.state_le_sMax t, hx₁_f.state_le_sMax t]
    · rw [Schedule.ofNetRate_pCharge]; exact div_nonneg (le_max_right _ _) hc.le
    · rw [Schedule.ofNetRate_pCharge, div_le_iff₀' hc]
      exact max_le (hu_bounds t).2 (mul_nonneg hc.le hdev.pChargeMax_pos.le)
    · rw [Schedule.ofNetRate_pDischarge]; exact mul_nonneg hd.le (le_max_right _ _)
    · rw [Schedule.ofNetRate_pDischarge]
      have hlb := (hu_bounds t).1
      exact (mul_le_mul_of_nonneg_left (max_le (by rw [neg_div] at hlb; linarith)
        (div_nonneg hdev.pDischargeMax_pos.le hd.le)) hd.le).trans_eq (mul_div_cancel₀ _ hd.ne')
  have hxStar_end : xStar.state (Fin.last T) = sEnd := by
    rw [hxStar_st (Fin.last T), hx₂_mem.2.1, hx₁_mem.2.1]; ring
  have hxStar_iH : xStar.state iH = xLow.state iH := by
    rw [hxStar_st iH]
    dsimp only [lam]
    have hne : x₁.state iH - x₂.state iH ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp
    ring
  have hxStar_obj : (1 - lam) * objective dev T priceHat x₂ + lam * objective dev T priceHat x₁ ≤
      objective dev T priceHat xStar := by
    rw [objective_def, objective_def, objective_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hmStar := ofNetRate_pDischarge_sub_pCharge_eq_min hdev T u t
    have hm₁ := fin_pDischarge_sub_pCharge_eq_min hdev hx₁_f t
    have hm₂ := fin_pDischarge_sub_pCharge_eq_min hdev hx₂_f t
    change _ ≤ dev.dt * priceHat t * (xStar.pDischarge t - xStar.pCharge t)
    rw [show xStar.pDischarge t - xStar.pCharge t = _ from hmStar, hm₁, hm₂]
    dsimp only [u, u₁, u₂]
    rcases hprice with hp | hη
    · have hconc :
          (1 - lam) * min (-dev.etaDischarge * u₂ t) (-u₂ t / dev.etaCharge) +
            lam * min (-dev.etaDischarge * u₁ t) (-u₁ t / dev.etaCharge) ≤
          min (-dev.etaDischarge * ((1 - lam) * u₂ t + lam * u₁ t))
            (-((1 - lam) * u₂ t + lam * u₁ t) / dev.etaCharge) := by
        refine le_min ?_ ?_
        · have := mul_le_mul_of_nonneg_left (min_le_left (-dev.etaDischarge * u₂ t)
            (-u₂ t / dev.etaCharge)) h1lam
          have := mul_le_mul_of_nonneg_left (min_le_left (-dev.etaDischarge * u₁ t)
            (-u₁ t / dev.etaCharge)) hlam0
          linarith
        · have hdiv : -((1 - lam) * u₂ t + lam * u₁ t) / dev.etaCharge =
              (1 - lam) * (-u₂ t / dev.etaCharge) + lam * (-u₁ t / dev.etaCharge) := by ring
          rw [hdiv]
          have := mul_le_mul_of_nonneg_left (min_le_right (-dev.etaDischarge * u₂ t)
            (-u₂ t / dev.etaCharge)) h1lam
          have := mul_le_mul_of_nonneg_left (min_le_right (-dev.etaDischarge * u₁ t)
            (-u₁ t / dev.etaCharge)) hlam0
          linarith
      have hdtp : 0 ≤ dev.dt * priceHat t := mul_nonneg hdev.dt_pos.le (hp t)
      have := mul_le_mul_of_nonneg_left hconc hdtp
      dsimp only [u₁, u₂] at this
      linarith
    · rw [Device.roundTripEff_def] at hη
      have hinv : (1 : ℝ) / dev.etaCharge = dev.etaDischarge :=
        (div_eq_iff hdev.etaCharge_pos.ne').mpr (by linarith)
      have heq_min : ∀ w : ℝ, min (-dev.etaDischarge * w) (-w / dev.etaCharge) =
          -dev.etaDischarge * w := fun w ↦ by
        rw [show -w / dev.etaCharge = -(1 / dev.etaCharge) * w by ring, hinv, min_self]
      rw [heq_min, heq_min, heq_min]
      ring_nf
      exact le_rfl
  refine ⟨xStar, mem_fixedEndOptSet_iff.mpr ⟨hxStar_feas, hxStar_end, fun y hy ↦ ?_⟩, ?_⟩
  · change objective dev T priceHat y ≤ objective dev T priceHat xStar
    have hy₂ : objective dev T priceHat y ≤ objective dev T priceHat x₂ := hx₂_mem.2.2 hy
    have hy₁ : objective dev T priceHat y ≤ objective dev T priceHat x₁ := hx₁_mem.2.2 hy
    have hconv : (1 - lam) * objective dev T priceHat y + lam * objective dev T priceHat y ≤
        (1 - lam) * objective dev T priceHat x₂ + lam * objective dev T priceHat x₁ :=
      add_le_add (mul_le_mul_of_nonneg_left hy₂ h1lam) (mul_le_mul_of_nonneg_left hy₁ hlam0)
    linarith
  · rw [hxStar_iH]
    exact ⟨le_rfl, hleH⟩

/-- Full infinite-horizon suboptimality upper bound stated directly from extreme fixed-endpoint
optimal schedules `xLow ∈ minEndOptSet` and `xHigh ∈ maxEndOptSet` over any planning horizon
`T ≥ H` under nonnegative forecast prices or lossless conversion and `dev.sMin ≤ 0 ∨ dev.rho = 1`.
-/
theorem prop2_subopt_bound_from_envelopes {dev : Device} (hdev : dev.Valid)
    (hfloor : dev.sMin ≤ 0 ∨ dev.rho = 1) {H T : ℕ} (hHT : H ≤ T)
    {price : ℕ → ℝ} (hsum : Summable (fun t ↦ |price t|))
    (hprice : (∀ t : Fin T, 0 ≤ price t.1) ∨ dev.roundTripEff = 1)
    {cMin cMax : ℝ} (hcMin : cMin ≤ 0) (hcMax : 0 ≤ cMax)
    (hprice_bounds : ∀ t : ℕ, H ≤ t → cMin ≤ price t ∧ price t ≤ cMax)
    {xLow : Schedule T} (hxLow : xLow ∈ minEndOptSet dev T (fun t : Fin T ↦ price t.1))
    {xHigh : Schedule T} (hxHigh : xHigh ∈ maxEndOptSet dev T (fun t : Fin T ↦ price t.1))
    {xInf : InfiniteSchedule} (hxInf : xInf ∈ infiniteOptSet dev price)
    {xDH : Schedule H} (hxDH : IsFeasible dev H xDH)
    {sH : ℝ} (hxDH_end : xDH.state (Fin.last H) = sH)
    (hsH : sH ∈ Set.Icc (xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩)
      (xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩))
    {yR : InfiniteSchedule}
    (hyR : yR ∈ infiniteOptSet { dev with sInit := sH } (fun k ↦ price (k + H)))
    {xOptDH : Schedule H}
    (hxOptDH : xOptDH ∈ decisionHorizonOptSet dev H (fun t : Fin H ↦ price t.1)
      (xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩) (xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩)) :
    infiniteSeriesObj dev price xInf -
      (objective dev H (fun t : Fin H ↦ price t.1) xDH +
        infiniteSeriesObj { dev with sInit := sH } (fun k ↦ price (k + H)) yR) ≤
      suboptBoundPaper dev cMin cMax
        (xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩)
        (xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩)
        sH
        (objective dev H (fun t : Fin H ↦ price t.1) xOptDH)
        (objective dev H (fun t : Fin H ↦ price t.1) xDH) := by
  have hxInf_mem := mem_infiniteOptSet_iff.mp hxInf
  have htrT := hxInf_mem.1.trunc T
  have hsEnd : xInf.state T ∈ Set.Icc (minReachable dev T) (maxReachable dev T) :=
    ⟨by simpa using minReachable_le_state_last hdev htrT,
      by simpa using state_last_le_maxReachable hdev htrT⟩
  obtain ⟨xStar, hxStar_mem, hxStar_H⟩ :=
    exists_mem_fixedEndOptSet_state_mem_Icc hdev hHT hprice hxLow hxHigh (hsH.1.trans hsH.2) hsEnd
  rw [mem_fixedEndOptSet_iff] at hxStar_mem
  have htr_opt := mem_fixedEndOptSet_iff.mp (infiniteOptSet.trunc_mem_fixedEndOptSet hsum hxInf T)
  have hobj_eq : objective dev T (fun t : Fin T ↦ price t.1) xStar =
      objective dev T (fun t : Fin T ↦ price t.1) (xInf.trunc T) :=
    le_antisymm (htr_opt.2.2 ⟨(isFeasible_def _ _ _).mp hxStar_mem.1, hxStar_mem.2.1⟩)
      (hxStar_mem.2.2 ⟨(isFeasible_def _ _ _).mp htr_opt.1, htr_opt.2.1⟩)
  let xInf' := spliceInfSchedule xStar xInf
  have hxInf'_feas := isInfiniteFeasible_spliceInfSchedule hxStar_mem.1 hxInf_mem.1 hxStar_mem.2.1
  have hseries_eq : infiniteSeriesObj dev price xInf' = infiniteSeriesObj dev price xInf := by
    have hdiff := infiniteSeriesObj_spliceInfSchedule_sub hsum hxStar_mem.1 hxInf_mem.1
      hxStar_mem.2.1
    linarith
  have hxInf'_opt : xInf' ∈ infiniteOptSet dev price :=
    mem_infiniteOptSet_iff.mpr ⟨hxInf'_feas, fun w hw ↦ (hxInf_mem.2 hw).trans_eq hseries_eq.symm⟩
  have hxInf'_H : xInf'.state H ∈ Set.Icc (xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩)
      (xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩) := by
    have hx'_eq : xInf'.state H = xStar.state ⟨H, Nat.lt_succ_of_le hHT⟩ := by
      have h1 : (xInf'.trunc T).state ⟨H, Nat.lt_succ_of_le hHT⟩ = xInf'.state H :=
        InfiniteSchedule.trunc_state T xInf' ⟨H, Nat.lt_succ_of_le hHT⟩
      rw [← h1, show xInf'.trunc T = xStar from spliceInfSchedule_trunc xStar xInf]
    rw [hx'_eq]
    exact hxStar_H
  rw [← hseries_eq]
  exact prop2_subopt_bound_paper hdev hfloor hsum hcMin hcMax hprice_bounds hxInf'_opt hxInf'_H
    hxDH hxDH_end hyR hxOptDH

/-- General envelope-based suboptimality upper bound valid for every `dev.Valid` without requiring
`dev.sMin ≤ 0 ∨ dev.rho = 1`. -/
theorem prop2_subopt_bound_general_from_envelopes {dev : Device} (hdev : dev.Valid)
    {H T : ℕ} (hHT : H ≤ T)
    {price : ℕ → ℝ} (hsum : Summable (fun t ↦ |price t|))
    (hprice : (∀ t : Fin T, 0 ≤ price t.1) ∨ dev.roundTripEff = 1)
    {cMin cMax : ℝ} (hcMin : cMin ≤ 0) (hcMax : 0 ≤ cMax)
    (hprice_bounds : ∀ t : ℕ, H ≤ t → cMin ≤ price t ∧ price t ≤ cMax)
    {xLow : Schedule T} (hxLow : xLow ∈ minEndOptSet dev T (fun t : Fin T ↦ price t.1))
    {xHigh : Schedule T} (hxHigh : xHigh ∈ maxEndOptSet dev T (fun t : Fin T ↦ price t.1))
    {xInf : InfiniteSchedule} (hxInf : xInf ∈ infiniteOptSet dev price)
    {xDH : Schedule H} (hxDH : IsFeasible dev H xDH)
    {sH : ℝ} (hxDH_end : xDH.state (Fin.last H) = sH)
    (hsH : sH ∈ Set.Icc (xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩)
      (xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩))
    {yR : InfiniteSchedule}
    (hyR : yR ∈ infiniteOptSet { dev with sInit := sH } (fun k ↦ price (k + H)))
    {xOptDH : Schedule H}
    (hxOptDH : xOptDH ∈ decisionHorizonOptSet dev H (fun t : Fin H ↦ price t.1)
      (xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩) (xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩)) :
    infiniteSeriesObj dev price xInf -
      (objective dev H (fun t : Fin H ↦ price t.1) xDH +
        infiniteSeriesObj { dev with sInit := sH } (fun k ↦ price (k + H)) yR) ≤
      suboptBoundGeneral dev cMin cMax
        (xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩)
        (xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩)
        sH
        (objective dev H (fun t : Fin H ↦ price t.1) xOptDH)
        (objective dev H (fun t : Fin H ↦ price t.1) xDH) := by
  have hxInf_mem := mem_infiniteOptSet_iff.mp hxInf
  have htrT := hxInf_mem.1.trunc T
  have hsEnd : xInf.state T ∈ Set.Icc (minReachable dev T) (maxReachable dev T) :=
    ⟨by simpa using minReachable_le_state_last hdev htrT,
      by simpa using state_last_le_maxReachable hdev htrT⟩
  obtain ⟨xStar, hxStar_mem, hxStar_H⟩ :=
    exists_mem_fixedEndOptSet_state_mem_Icc hdev hHT hprice hxLow hxHigh (hsH.1.trans hsH.2) hsEnd
  rw [mem_fixedEndOptSet_iff] at hxStar_mem
  have htr_opt := mem_fixedEndOptSet_iff.mp (infiniteOptSet.trunc_mem_fixedEndOptSet hsum hxInf T)
  have hobj_eq : objective dev T (fun t : Fin T ↦ price t.1) xStar =
      objective dev T (fun t : Fin T ↦ price t.1) (xInf.trunc T) :=
    le_antisymm (htr_opt.2.2 ⟨(isFeasible_def _ _ _).mp hxStar_mem.1, hxStar_mem.2.1⟩)
      (hxStar_mem.2.2 ⟨(isFeasible_def _ _ _).mp htr_opt.1, htr_opt.2.1⟩)
  let xInf' := spliceInfSchedule xStar xInf
  have hxInf'_feas := isInfiniteFeasible_spliceInfSchedule hxStar_mem.1 hxInf_mem.1 hxStar_mem.2.1
  have hseries_eq : infiniteSeriesObj dev price xInf' = infiniteSeriesObj dev price xInf := by
    have hdiff := infiniteSeriesObj_spliceInfSchedule_sub hsum hxStar_mem.1 hxInf_mem.1
      hxStar_mem.2.1
    linarith
  have hxInf'_opt : xInf' ∈ infiniteOptSet dev price :=
    mem_infiniteOptSet_iff.mpr ⟨hxInf'_feas, fun w hw ↦ (hxInf_mem.2 hw).trans_eq hseries_eq.symm⟩
  have hxInf'_H : xInf'.state H ∈ Set.Icc (xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩)
      (xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩) := by
    have hx'_eq : xInf'.state H = xStar.state ⟨H, Nat.lt_succ_of_le hHT⟩ := by
      have h1 : (xInf'.trunc T).state ⟨H, Nat.lt_succ_of_le hHT⟩ = xInf'.state H :=
        InfiniteSchedule.trunc_state T xInf' ⟨H, Nat.lt_succ_of_le hHT⟩
      rw [← h1, show xInf'.trunc T = xStar from spliceInfSchedule_trunc xStar xInf]
    rw [hx'_eq]
    exact hxStar_H
  rw [← hseries_eq]
  exact prop2_subopt_bound_general hdev hsum hcMin hcMax hprice_bounds hxInf'_opt hxInf'_H
    hxDH hxDH_end hyR hxOptDH

/-- When the extreme states at `H` coincide (`sLowH = sHighH = sH`) and `zOptDH = zDH`, the
suboptimality upper bound vanishes identically. -/
@[simp, grind =]
theorem suboptBoundPaper_eq_zero_of_eq (dev : Device) (cMin cMax sH zDH : ℝ) :
    suboptBoundPaper dev cMin cMax sH sH sH zDH zDH = 0 := by
  rw [suboptBoundPaper_def]
  simp


end Papers.arxiv_2411_17463
