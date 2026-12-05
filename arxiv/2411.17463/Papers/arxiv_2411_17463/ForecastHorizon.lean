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

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences

/-!
# Necessary and Sufficient Forecast Horizon Condition

Formalizes Theorem 1 (`theorem1`, sufficiency, converse, and equivalence) and infinite-horizon
splicing and coupling lemmas for Prat, Lusby, Morales, Pineda, and Pinson (`arXiv:2411.17463`) on
canonical `EnergyStorage` carriers.

## Main declarations

- **Infinite-horizon splicing**: `Papers.arxiv_2411_17463.spliceInfSchedule`,
  `Papers.arxiv_2411_17463.isInfiniteFeasible_spliceInfSchedule`,
  `Papers.arxiv_2411_17463.infiniteSeriesObj_spliceInfSchedule_sub`.
- **Theorem 1 (`theorem1`)**:
  `Papers.arxiv_2411_17463.theorem1_sufficiency`,
  `Papers.arxiv_2411_17463.theorem1_converse`,
  `Papers.arxiv_2411_17463.theorem1_iff`.

## Source correspondence

- `sections/3-prop.tex` (`theorem1` at L24--26).
- `sections/appendix.tex` (Appendix A proof of Theorem 1 at
  L360--369).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2411_17463/ErrataCounterexamples.lean`
regarding (1) nonnegative prices or lossless conversion in Theorem 1 sufficiency, (2) existential
vs. subset forecast-horizon agreement under multiple optimal solutions, and (3) steady-state bound
reachability and signed price extensions in Theorem 1 converse.
-/

public section

namespace Papers.arxiv_2411_17463

open EnergyStorage

/-! ### Infinite-horizon schedule splicing -/

/-- Splice a `T`-step finite schedule `x` onto the tail (`t ≥ T`) of an infinite schedule `xInf`. -/
noncomputable def spliceInfSchedule {T : ℕ} (x : Schedule T) (xInf : InfiniteSchedule) :
    InfiniteSchedule where
  pCharge t := if h : t < T then x.pCharge ⟨t, h⟩ else xInf.pCharge t
  pDischarge t := if h : t < T then x.pDischarge ⟨t, h⟩ else xInf.pDischarge t
  state t := if h : t ≤ T then x.state ⟨t, Nat.lt_succ_of_le h⟩ else xInf.state t

theorem spliceInfSchedule_def {T : ℕ} (x : Schedule T) (xInf : InfiniteSchedule) :
    spliceInfSchedule x xInf =
      ⟨fun t ↦ if h : t < T then x.pCharge ⟨t, h⟩ else xInf.pCharge t,
        fun t ↦ if h : t < T then x.pDischarge ⟨t, h⟩ else xInf.pDischarge t,
        fun t ↦ if h : t ≤ T then x.state ⟨t, Nat.lt_succ_of_le h⟩ else xInf.state t⟩ := by
  simp only [spliceInfSchedule]

/-- Splicing a feasible `T`-step schedule `x` onto an infinite feasible schedule `xInf` with
matching state at `T` preserves infinite-horizon feasibility. -/
theorem isInfiniteFeasible_spliceInfSchedule {dev : Device} {T : ℕ}
    {x : Schedule T} {xInf : InfiniteSchedule}
    (hx : IsFeasible dev T x) (hxInf : IsInfiniteFeasible dev xInf)
    (hmatch : x.state (Fin.last T) = xInf.state T) :
    IsInfiniteFeasible dev (spliceInfSchedule x xInf) := by
  refine ⟨by simpa [spliceInfSchedule] using hx.state_zero, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases ht1 : t + 1 ≤ T
    · have ht : t < T := ht1
      simpa [spliceInfSchedule, ht, ht1, ht.le] using hx.state_succ ⟨t, ht⟩
    · have hnt : ¬ t < T := by omega
      by_cases ht_eq : t = T
      · subst t
        have hst : x.state ⟨T, Nat.lt_succ_of_le le_rfl⟩ = xInf.state T := by
          simpa [Fin.last] using hmatch
        have hnt1 : ¬ T + 1 ≤ T := by omega
        simp only [spliceInfSchedule, hnt, ↓reduceDIte, hnt1, le_rfl]
        rw [hst]
        exact hxInf.state_succ T
      · have hnt0 : ¬ t ≤ T := by omega
        simpa [spliceInfSchedule, hnt, hnt0, ht1] using hxInf.state_succ t
  · by_cases ht1 : t + 1 ≤ T
    · have ht : t < T := ht1
      simpa [spliceInfSchedule, ht1] using hx.sMin_le_state ⟨t, ht⟩
    · simpa [spliceInfSchedule, ht1] using hxInf.sMin_le_state t
  · by_cases ht1 : t + 1 ≤ T
    · have ht : t < T := ht1
      simpa [spliceInfSchedule, ht1] using hx.state_le_sMax ⟨t, ht⟩
    · simpa [spliceInfSchedule, ht1] using hxInf.state_le_sMax t
  · by_cases ht : t < T
    · simpa [spliceInfSchedule, ht] using hx.pCharge_nonneg ⟨t, ht⟩
    · simpa [spliceInfSchedule, ht] using hxInf.pCharge_nonneg t
  · by_cases ht : t < T
    · simpa [spliceInfSchedule, ht] using hx.pCharge_le_max ⟨t, ht⟩
    · simpa [spliceInfSchedule, ht] using hxInf.pCharge_le_max t
  · by_cases ht : t < T
    · simpa [spliceInfSchedule, ht] using hx.pDischarge_nonneg ⟨t, ht⟩
    · simpa [spliceInfSchedule, ht] using hxInf.pDischarge_nonneg t
  · by_cases ht : t < T
    · simpa [spliceInfSchedule, ht] using hx.pDischarge_le_max ⟨t, ht⟩
    · simpa [spliceInfSchedule, ht] using hxInf.pDischarge_le_max t
  · by_cases ht : t < T
    · simpa [spliceInfSchedule, ht] using hx.complementarity ⟨t, ht⟩
    · simpa [spliceInfSchedule, ht] using hxInf.complementarity t

@[simp, grind =]
theorem spliceInfSchedule_trunc {T : ℕ} (x : Schedule T) (xInf : InfiniteSchedule) :
    (spliceInfSchedule x xInf).trunc T = x := by
  ext t
  · simp [spliceInfSchedule, t.2]
  · simp [spliceInfSchedule, t.2]
  · simp [spliceInfSchedule, Nat.lt_succ_iff.mp t.2]

/-- Objective difference between `spliceInfSchedule x xInf` and `xInf` reduces to the finite
objective difference over `Fin T`. -/
theorem infiniteSeriesObj_spliceInfSchedule_sub {dev : Device} {price : ℕ → ℝ}
    (hprice : Summable (fun t ↦ |price t|)) {T : ℕ}
    {x : Schedule T} {xInf : InfiniteSchedule}
    (hx : IsFeasible dev T x) (hxInf : IsInfiniteFeasible dev xInf)
    (hmatch : x.state (Fin.last T) = xInf.state T) :
    infiniteSeriesObj dev price (spliceInfSchedule x xInf) -
      infiniteSeriesObj dev price xInf =
        objective dev T (fun t : Fin T ↦ price t.1) x -
          objective dev T (fun t : Fin T ↦ price t.1) (xInf.trunc T) := by
  have hs_feas := isInfiniteFeasible_spliceInfSchedule hx hxInf hmatch
  have hsum_s := summable_infiniteObj_of_summable_price dev price hprice hs_feas
  have hsum_x := summable_infiniteObj_of_summable_price dev price hprice hxInf
  rw [infiniteSeriesObj_def, ← hsum_s.sum_add_tsum_nat_add T,
    infiniteSeriesObj_def, ← hsum_x.sum_add_tsum_nat_add T]
  have htail : (∑' k : ℕ, dev.dt * price (k + T) *
      ((spliceInfSchedule x xInf).pDischarge (k + T) -
        (spliceInfSchedule x xInf).pCharge (k + T))) =
      ∑' k : ℕ, dev.dt * price (k + T) * (xInf.pDischarge (k + T) - xInf.pCharge (k + T)) := by
    refine tsum_congr fun k ↦ ?_
    have hk : ¬ (k + T < T) := by omega
    simp [spliceInfSchedule, hk]
  have hhead_s : ∑ t ∈ Finset.range T, dev.dt * price t *
      ((spliceInfSchedule x xInf).pDischarge t - (spliceInfSchedule x xInf).pCharge t) =
      objective dev T (fun t : Fin T ↦ price t.1) x := by
    rw [← Fin.sum_univ_eq_sum_range, objective_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [spliceInfSchedule, t.2]
  have hhead_x : ∑ t ∈ Finset.range T, dev.dt * price t *
      (xInf.pDischarge t - xInf.pCharge t) =
      objective dev T (fun t : Fin T ↦ price t.1) (xInf.trunc T) := by
    rw [← infinitePartialObj_eq_objective_trunc, infinitePartialObj_def]
  rw [htail, hhead_s, hhead_x]
  ring

private lemma restrict_eq_of_sandwiched {dev : Device} (hdev : dev.Valid)
    {H T : ℕ} (hHT : H ≤ T) {xLow xHigh x : Schedule T}
    (hxLow : IsFeasible dev T xLow) (hx : IsFeasible dev T x)
    (hrestr : xLow.restrict H hHT = xHigh.restrict H hHT)
    (hLow : ∀ t : Fin (T + 1), xLow.state t ≤ x.state t)
    (hHigh : ∀ t : Fin (T + 1), x.state t ≤ xHigh.state t) :
    x.restrict H hHT = xLow.restrict H hHT := by
  refine (hx.restrict H hHT).eq_of_state_eq hdev (hxLow.restrict H hHT) ?_
  ext t
  simp only [Schedule.restrict_state]
  have hlo := hLow (Fin.castLE (Nat.add_le_add_right hHT 1) t)
  have hhi := hHigh (Fin.castLE (Nat.add_le_add_right hHT 1) t)
  have heq : xLow.state (Fin.castLE (Nat.add_le_add_right hHT 1) t) =
      xHigh.state (Fin.castLE (Nat.add_le_add_right hHT 1) t) := by
    simpa [Schedule.restrict_state] using congrArg (fun s ↦ s.state t) hrestr
  linarith

/-! ### Theorem 1: Sufficiency -/

/-- Sufficient condition for forecast horizons (sufficiency): under nonnegative forecast prices or
lossless round-trip conversion (`dev.roundTripEff = 1`), if there exist
`xLow ∈ minEndOptSet dev T priceHat` and `xHigh ∈ maxEndOptSet dev T priceHat` with
`xLow.state H = xHigh.state H`, then `T` is a forecast horizon for `priceHat`. -/
theorem theorem1_sufficiency {dev : Device} (hdev : dev.Valid) {H T : ℕ} (hHT : H ≤ T)
    {priceHat : Fin T → ℝ}
    (hprice : (∀ t : Fin T, 0 ≤ priceHat t) ∨ dev.roundTripEff = 1)
    (hcond : ∃ xLow ∈ minEndOptSet dev T priceHat, ∃ xHigh ∈ maxEndOptSet dev T priceHat,
      xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩ = xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩) :
    IsForecastHorizon dev H T hHT priceHat := by
  obtain ⟨xLow₀, hxLow₀, xHigh₀, hxHigh₀, heq⟩ := hcond
  obtain ⟨xLow, hxLow, xHigh, hxHigh, hrestr, hord⟩ :=
    lemma2 hdev hprice hxLow₀ hxHigh₀ hHT heq
  have hxLow_feas : IsFeasible dev T xLow :=
    (mem_fixedEndOptSet_iff.mp (mem_minEndOptSet_iff.mp hxLow)).1
  let z : Schedule H := xLow.restrict H hHT
  have hz_fin : z ∈ finiteOptDecisionSet dev H T hHT priceHat := by
    obtain ⟨xOpt, hxOpt⟩ := finiteOptSet_nonempty dev hdev T priceHat
    have hxOpt_mem := mem_finiteOptSet_iff.mp hxOpt
    have hsEnd : xOpt.state (Fin.last T) ∈
        Set.Icc (minReachable dev T) (maxReachable dev T) :=
      ⟨minReachable_le_state_last hdev hxOpt_mem.1, state_last_le_maxReachable hdev hxOpt_mem.1⟩
    obtain ⟨xStar, hxStar_mem, hsand⟩ := corol1 hdev hprice hxLow hxHigh hord hsEnd
    rw [mem_fixedEndOptSet_iff] at hxStar_mem
    have hxStar_fin : xStar ∈ finiteOptSet dev T priceHat := by
      refine mem_finiteOptSet_iff.mpr ⟨hxStar_mem.1, fun y hy ↦ ?_⟩
      exact (hxOpt_mem.2 hy).trans (hxStar_mem.2.2 ⟨hxOpt_mem.1, rfl⟩)
    exact mem_finiteOptDecisionSet_iff.mpr ⟨xStar, hxStar_fin,
      restrict_eq_of_sandwiched hdev hHT hxLow_feas hxStar_mem.1 hrestr
        (fun t ↦ (hsand t).1) (fun t ↦ (hsand t).2)⟩
  rw [isForecastHorizon_iff]
  refine ⟨z, hz_fin, fun price hp hext ↦ ?_⟩
  obtain ⟨xInf, hxInf⟩ := infiniteOptSet_nonempty dev hdev price hp
  have hxInf_mem := mem_infiniteOptSet_iff.mp hxInf
  have hsEnd : xInf.state T ∈ Set.Icc (minReachable dev T) (maxReachable dev T) := by
    have htr := hxInf_mem.1.trunc T
    exact ⟨by simpa using minReachable_le_state_last hdev htr,
      by simpa using state_last_le_maxReachable hdev htr⟩
  obtain ⟨xStar, hxStar_mem, hsand⟩ := corol1 hdev hprice hxLow hxHigh hord hsEnd
  rw [mem_fixedEndOptSet_iff] at hxStar_mem
  have htr_mem := infiniteOptSet.trunc_mem_fixedEndOptSet hp hxInf T
  have hfun_eq : (fun t : Fin T ↦ price t.1) = priceHat := funext hext
  rw [hfun_eq, mem_fixedEndOptSet_iff] at htr_mem
  have hobj_le : objective dev T priceHat (xInf.trunc T) ≤ objective dev T priceHat xStar :=
    hxStar_mem.2.2 ⟨htr_mem.1, htr_mem.2.1⟩
  let yInf := spliceInfSchedule xStar xInf
  have hyInf_feas : IsInfiniteFeasible dev yInf :=
    isInfiniteFeasible_spliceInfSchedule hxStar_mem.1 hxInf_mem.1 hxStar_mem.2.1
  have hyInf_diff : infiniteSeriesObj dev price yInf - infiniteSeriesObj dev price xInf =
      objective dev T priceHat xStar - objective dev T priceHat (xInf.trunc T) := by
    simpa [hfun_eq] using infiniteSeriesObj_spliceInfSchedule_sub hp hxStar_mem.1 hxInf_mem.1
      hxStar_mem.2.1
  have hyInf_opt : yInf ∈ infiniteOptSet dev price := by
    refine mem_infiniteOptSet_iff.mpr ⟨hyInf_feas, fun w hw ↦ ?_⟩
    have h1 : infiniteSeriesObj dev price w ≤ infiniteSeriesObj dev price xInf := hxInf_mem.2 hw
    change infiniteSeriesObj dev price w ≤ infiniteSeriesObj dev price yInf
    linarith
  refine mem_infiniteOptDecisionSet_iff.mpr ⟨yInf, hyInf_opt, ?_⟩
  rw [← yInf.restrict_trunc H hHT, spliceInfSchedule_trunc]
  exact restrict_eq_of_sandwiched hdev hHT hxLow_feas hxStar_mem.1 hrestr
    (fun t ↦ (hsand t).1) (fun t ↦ (hsand t).2)

/-! ### Converse coupling helpers and Theorem 1 converse -/

private lemma netRate_to_diff {etaC etaD u v : ℝ} (hc : 0 < etaC)
    (hη : etaC * etaD ≤ 1) (huv : u ≤ v) :
    etaD * (v - u) ≤
      (etaD * max (-u) 0 - max u 0 / etaC) - (etaD * max (-v) 0 - max v 0 / etaC) := by
  have hle : etaD ≤ 1 / etaC := (le_div_iff₀ hc).mpr (by linarith)
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
  · have hmu : max u 0 = 0 := max_eq_right hu
    have hm_u : max (-u) 0 = -u := max_eq_left (neg_nonneg.mpr hu)
    have hmv : max v 0 = 0 := max_eq_right hv
    have hm_v : max (-v) 0 = -v := max_eq_left (neg_nonneg.mpr hv)
    rw [hmu, hm_u, hmv, hm_v]
    linarith
  · have hmu : max u 0 = 0 := max_eq_right hu
    have hm_u : max (-u) 0 = -u := max_eq_left (neg_nonneg.mpr hu)
    have hmv : max v 0 = v := max_eq_left hv
    have hm_v : max (-v) 0 = 0 := max_eq_right (neg_nonpos.mpr hv)
    rw [hmu, hm_u, hmv, hm_v, zero_div, mul_zero]
    have h1 : etaD * v ≤ (1 / etaC) * v := mul_le_mul_of_nonneg_right hle hv
    rw [show (1 / etaC) * v = v / etaC by ring] at h1
    linarith
  · have huv0 : u = 0 ∧ v = 0 :=
      ⟨le_antisymm (huv.trans hv) hu, le_antisymm hv (hu.trans huv)⟩
    simp [huv0.1, huv0.2]
  · have hmu : max u 0 = u := max_eq_left hu
    have hm_u : max (-u) 0 = 0 := max_eq_right (neg_nonpos.mpr hu)
    have hmv : max v 0 = v := max_eq_left hv
    have hm_v : max (-v) 0 = 0 := max_eq_right (neg_nonpos.mpr hv)
    rw [hmu, hm_u, hmv, hm_v]
    have h1 : etaD * (v - u) ≤ (1 / etaC) * (v - u) :=
      mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr huv)
    rw [show (1 / etaC) * (v - u) = v / etaC - u / etaC by ring] at h1
    linarith

private lemma pDischarge_sub_pCharge_eq_netRate {dev : Device} (hdev : dev.Valid)
    {s0 : ℝ} {T : ℕ} {x : Schedule T} (hx : IsFeasibleFrom dev s0 T x) (t : Fin T) :
    x.pDischarge t - x.pCharge t =
      dev.etaDischarge * max (-(dev.etaCharge * x.pCharge t -
        (1 / dev.etaDischarge) * x.pDischarge t)) 0 -
      max (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t) 0 /
        dev.etaCharge := by
  have hc := hdev.etaCharge_pos
  have hd := hdev.etaDischarge_pos
  rcases mul_eq_zero.mp (hx.complementarity t) with hc0 | hd0
  · rw [hc0]
    have hnonpos : -((1 / dev.etaDischarge) * x.pDischarge t) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (one_div_nonneg.mpr hd.le) (hx.pDischarge_nonneg t))
    have hnonneg : 0 ≤ (1 / dev.etaDischarge) * x.pDischarge t :=
      mul_nonneg (one_div_nonneg.mpr hd.le) (hx.pDischarge_nonneg t)
    simp only [mul_zero, zero_sub, neg_neg, max_eq_left hnonneg, max_eq_right hnonpos, zero_div,
      sub_zero]
    field_simp
  · rw [hd0]
    have hnonneg : 0 ≤ dev.etaCharge * x.pCharge t := mul_nonneg hc.le (hx.pCharge_nonneg t)
    have hnonpos : -(dev.etaCharge * x.pCharge t) ≤ 0 := neg_nonpos.mpr hnonneg
    simp only [mul_zero, sub_zero, max_eq_right hnonpos, max_eq_left hnonneg, zero_sub]
    field_simp

private lemma telescoping_rho_sum {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (K : ℕ) (g : ℕ → ℝ) (hgK : g K = 0)
    (hstep : ∀ k < K, 0 ≤ rho * g k - g (k + 1)) :
    rho ^ K * g 0 ≤ ∑ k ∈ Finset.range K, (rho * g k - g (k + 1)) := by
  have h1 : ∑ k ∈ Finset.range K, rho ^ (K - 1 - k) * (rho * g k - g (k + 1)) =
      rho ^ K * g 0 := by
    have hcongr : ∑ k ∈ Finset.range K, rho ^ (K - 1 - k) * (rho * g k - g (k + 1)) =
        ∑ k ∈ Finset.range K, (rho ^ (K - k) * g k - rho ^ (K - (k + 1)) * g (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk1 : K - k = (K - 1 - k) + 1 := by omega
      have hk2 : K - (k + 1) = K - 1 - k := by omega
      rw [hk1, hk2, pow_succ']
      ring
    rw [hcongr, Finset.sum_range_sub' (fun k ↦ rho ^ (K - k) * g k) K]
    simp [hgK]
  rw [← h1]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact mul_le_of_le_one_left (hstep k hk) (pow_le_one₀ hrho0 hrho1)

private noncomputable def dischargeCouplingState (dev : Device) {K : ℕ} (y : Schedule K)
    (sHigh : ℝ) : ℕ → ℝ
  | 0 => sHigh
  | k + 1 =>
    if h : k < K then
      max (y.state ⟨k + 1, Nat.succ_lt_succ h⟩)
        (dev.rho * dischargeCouplingState dev y sHigh k -
          (dev.dt / dev.etaDischarge) * dev.pDischargeMax)
    else 0

private lemma netRate_bounds_of_isFeasibleFrom {dev : Device} (hdev : dev.Valid)
    {s0 : ℝ} {K : ℕ} {y : Schedule K} (hy : IsFeasibleFrom dev s0 K y) (k : Fin K) :
    -dev.pDischargeMax / dev.etaDischarge ≤
      dev.etaCharge * y.pCharge k - (1 / dev.etaDischarge) * y.pDischarge k ∧
    dev.etaCharge * y.pCharge k - (1 / dev.etaDischarge) * y.pDischarge k ≤
      dev.etaCharge * dev.pChargeMax := by
  have hc1 := mul_nonneg hdev.etaCharge_pos.le (hy.pCharge_nonneg k)
  have hc2 := mul_le_mul_of_nonneg_left (hy.pCharge_le_max k) hdev.etaCharge_pos.le
  have hd1 := mul_nonneg (one_div_nonneg.mpr hdev.etaDischarge_pos.le) (hy.pDischarge_nonneg k)
  have hd2 := mul_le_mul_of_nonneg_left (hy.pDischarge_le_max k)
    (one_div_nonneg.mpr hdev.etaDischarge_pos.le)
  have hd_eq : (1 / dev.etaDischarge) * dev.pDischargeMax =
      dev.pDischargeMax / dev.etaDischarge := one_div_mul_eq_div _ _
  rw [neg_div]
  exact ⟨by linarith, by linarith⟩

private lemma discharge_coupling {dev : Device} (hdev : dev.Valid) (K : ℕ)
    {sY sHigh : ℝ} (hsY : dev.sMin ≤ sY) (hYH : sY ≤ sHigh) (hHsMax : sHigh ≤ dev.sMax)
    (hreach : minReachableFrom dev sHigh K ≤ dev.sMin)
    {y : Schedule K} (hy : IsFeasibleFrom dev sY K y) :
    ∃ w : Schedule K, IsFeasibleFrom dev sHigh K w ∧
      w.state (Fin.last K) = y.state (Fin.last K) ∧
      (∀ k : Fin K, y.pDischarge k - y.pCharge k ≤ w.pDischarge k - w.pCharge k) ∧
      dev.etaDischarge * dev.rho ^ K * (sHigh - sY) ≤
        dev.dt * ∑ k : Fin K,
          ((w.pDischarge k - w.pCharge k) - (y.pDischarge k - y.pCharge k)) := by
  let S := dischargeCouplingState dev y sHigh
  have hS_bounds : ∀ k (hk : k ≤ K),
      y.state ⟨k, Nat.lt_succ_of_le hk⟩ ≤ S k ∧ S k ≤ dev.sMax := by
    intro k hk
    induction k with
    | zero =>
      change y.state 0 ≤ sHigh ∧ sHigh ≤ dev.sMax
      rw [hy.state_zero]
      exact ⟨hYH, hHsMax⟩
    | succ k ih =>
      have hk' : k < K := hk
      obtain ⟨_, ih2⟩ := ih hk'.le
      simp only [S, dischargeCouplingState, hk', ↓reduceDIte]
      refine ⟨le_max_left _ _, max_le (hy.state_le_sMax ⟨k, hk'⟩) ?_⟩
      have hm := mul_le_mul_of_nonneg_left ih2 hdev.rho_pos.le
      linarith [hdev.sMax_maintainable]
  let yNet : Fin K → ℝ := fun k ↦
    dev.etaCharge * y.pCharge k - (1 / dev.etaDischarge) * y.pDischarge k
  have hyNet_bounds : ∀ k : Fin K,
      -dev.pDischargeMax / dev.etaDischarge ≤ yNet k ∧
        yNet k ≤ dev.etaCharge * dev.pChargeMax :=
    fun k ↦ netRate_bounds_of_isFeasibleFrom hdev hy k
  let wNet : Fin K → ℝ := fun k ↦ (S (k.1 + 1) - dev.rho * S k.1) / dev.dt
  have hwNet_bounds : ∀ k : Fin K,
      -dev.pDischargeMax / dev.etaDischarge ≤ wNet k ∧ wNet k ≤ yNet k := by
    intro k
    have hSk : S (k.1 + 1) = max (y.state k.succ)
        (dev.rho * S k.1 - (dev.dt / dev.etaDischarge) * dev.pDischargeMax) := by
      change dischargeCouplingState dev y sHigh (k.1 + 1) = _
      simp [dischargeCouplingState, k.2, S, Fin.succ]
    refine ⟨?_, ?_⟩
    · have hle : dev.rho * S k.1 - (dev.dt / dev.etaDischarge) * dev.pDischargeMax ≤
          S (k.1 + 1) := by rw [hSk]; exact le_max_right _ _
      rw [neg_div, le_div_iff₀ hdev.dt_pos]
      linarith [show -(dev.pDischargeMax / dev.etaDischarge) * dev.dt =
        -((dev.dt / dev.etaDischarge) * dev.pDischargeMax) by ring]
    · rw [div_le_iff₀ hdev.dt_pos]
      have hmax : S (k.1 + 1) ≤ dev.rho * S k.1 + dev.dt * yNet k := by
        rw [hSk]
        refine max_le ?_ ?_
        · have hyk := hy.state_succ k
          have hle_k : y.state k.castSucc ≤ S k.1 := (hS_bounds k.1 k.2.le).1
          have hm := mul_le_mul_of_nonneg_left hle_k hdev.rho_pos.le
          have hyk' : y.state k.succ = dev.rho * y.state k.castSucc + dev.dt * yNet k := hyk
          linarith
        · have h := (hyNet_bounds k).1
          rw [neg_div] at h
          have hdt := mul_le_mul_of_nonneg_left h hdev.dt_pos.le
          linarith [show dev.dt * -(dev.pDischargeMax / dev.etaDischarge) =
            -((dev.dt / dev.etaDischarge) * dev.pDischargeMax) by ring]
      linarith
  let w := Schedule.ofNetRate dev K sHigh wNet
  have hw_state : ∀ k : Fin (K + 1), w.state k = S k.1 := by
    intro k
    induction k using Fin.induction with
    | zero => simp [w, S, dischargeCouplingState]
    | succ k ih =>
      rw [Schedule.ofNetRate_state_succ_of_ne_zero dev hdev.etaCharge_pos.ne'
        hdev.etaDischarge_pos.ne', ih]
      simp only [wNet, Fin.val_succ, Fin.val_castSucc]
      have hdt := hdev.dt_pos.ne'
      field_simp
      ring
  have hw_feas : IsFeasibleFrom dev sHigh K w := by
    refine isFeasibleFrom_ofNetRate hdev sHigh K wNet (fun k ↦ (hwNet_bounds k).1)
      (fun k ↦ (hwNet_bounds k).2.trans (hyNet_bounds k).2) (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [hw_state k.succ]
      exact (hy.sMin_le_state k).trans (hS_bounds (k.1 + 1) k.2).1
    · rw [hw_state k.succ]
      exact (hS_bounds (k.1 + 1) k.2).2
  have hS_dich : ∀ k (hk : k ≤ K), S k = y.state ⟨k, Nat.lt_succ_of_le hk⟩ ∨
      S k = dev.rho ^ k * sHigh - dev.dt * (∑ i ∈ Finset.range k, dev.rho ^ i) *
        (1 / dev.etaDischarge) * dev.pDischargeMax := by
    intro k hk
    induction k with
    | zero => right; simp [S, dischargeCouplingState]
    | succ k ih =>
      have hk' : k < K := hk
      rcases ih hk'.le with heq | hgeom
      · left
        simp only [S, dischargeCouplingState, hk', ↓reduceDIte]
        have hy_succ := hy.state_succ ⟨k, hk'⟩
        have h1 : 0 ≤ dev.etaCharge * y.pCharge ⟨k, hk'⟩ :=
          mul_nonneg hdev.etaCharge_pos.le (hy.pCharge_nonneg _)
        have h2 : (1 / dev.etaDischarge) * y.pDischarge ⟨k, hk'⟩ ≤
            (1 / dev.etaDischarge) * dev.pDischargeMax :=
          mul_le_mul_of_nonneg_left (hy.pDischarge_le_max _)
            (one_div_nonneg.mpr hdev.etaDischarge_pos.le)
        have hle : dev.rho * S k - (dev.dt / dev.etaDischarge) * dev.pDischargeMax ≤
            y.state ⟨k + 1, Nat.succ_lt_succ hk'⟩ := by
          change _ ≤ y.state (⟨k, hk'⟩ : Fin K).succ
          have heq' : S k = y.state (⟨k, hk'⟩ : Fin K).castSucc := heq
          rw [heq', hy_succ]
          have hdt := mul_le_mul_of_nonneg_left (show -(1 / dev.etaDischarge) * dev.pDischargeMax ≤
            dev.etaCharge * y.pCharge ⟨k, hk'⟩ - (1 / dev.etaDischarge) * y.pDischarge ⟨k, hk'⟩ by
              linarith) hdev.dt_pos.le
          linarith [show dev.dt * (-(1 / dev.etaDischarge) * dev.pDischargeMax) =
            -((dev.dt / dev.etaDischarge) * dev.pDischargeMax) by ring]
        exact max_eq_left hle
      · simp only [S, dischargeCouplingState, hk', ↓reduceDIte]
        by_cases hle : dev.rho * S k - (dev.dt / dev.etaDischarge) * dev.pDischargeMax ≤
            y.state ⟨k + 1, Nat.succ_lt_succ hk'⟩
        · left; exact max_eq_left hle
        · right
          rw [max_eq_right (le_of_not_ge hle), hgeom, Finset.sum_range_succ']
          simp_rw [pow_succ', ← Finset.mul_sum]
          ring
  have hw_end : w.state (Fin.last K) = y.state (Fin.last K) := by
    rw [hw_state (Fin.last K)]
    rcases hS_dich K le_rfl with heq | hgeom
    · exact heq
    · have hle1 : S K ≤ dev.sMin := by
        rw [hgeom]
        have hr := hreach
        rw [minReachableFrom_def] at hr
        exact (le_max_right dev.sMin _).trans hr
      have hle2 : dev.sMin ≤ y.state (Fin.last K) := hy.sMin_le_state_all hsY (Fin.last K)
      exact le_antisymm (hle1.trans hle2) (hS_bounds K le_rfl).1
  have hpoint : ∀ k : Fin K,
      dev.etaDischarge * (yNet k - wNet k) ≤
        (w.pDischarge k - w.pCharge k) - (y.pDischarge k - y.pCharge k) := by
    intro k
    have hwk : w.pDischarge k - w.pCharge k =
        dev.etaDischarge * max (-wNet k) 0 - max (wNet k) 0 / dev.etaCharge := by
      simp [w, Schedule.ofNetRate_pCharge, Schedule.ofNetRate_pDischarge]
    have hyk := pDischarge_sub_pCharge_eq_netRate hdev hy k
    rw [hwk, hyk]
    exact netRate_to_diff hdev.etaCharge_pos hdev.roundTripEff_le_one (hwNet_bounds k).2
  refine ⟨w, hw_feas, hw_end, fun k ↦ ?_, ?_⟩
  · have hnn : 0 ≤ dev.etaDischarge * (yNet k - wNet k) :=
      mul_nonneg hdev.etaDischarge_pos.le (sub_nonneg.mpr (hwNet_bounds k).2)
    linarith [hpoint k]
  · let g : ℕ → ℝ := fun k ↦ if h : k ≤ K then S k - y.state ⟨k, Nat.lt_succ_of_le h⟩ else 0
    have hg0 : g 0 = sHigh - sY := by
      simp [g, S, dischargeCouplingState, hy.state_zero]
    have hgK : g K = 0 := by
      have hwK : S K = y.state ⟨K, Nat.lt_succ_self K⟩ := by
        simpa [Fin.last] using (hw_state (Fin.last K)).symm.trans hw_end
      simp [g, hwK]
    have hg_step : ∀ k (hk : k < K),
        dev.rho * g k - g (k + 1) = dev.dt * (yNet ⟨k, hk⟩ - wNet ⟨k, hk⟩) := by
      intro k hk
      simp only [g, hk.le, Nat.succ_le_of_lt hk, ↓reduceDIte, wNet]
      have hdt := hdev.dt_pos.ne'
      have hyk := hy.state_succ ⟨k, hk⟩
      change dev.rho * (S k - y.state (⟨k, hk⟩ : Fin K).castSucc) -
          (S (k + 1) - y.state (⟨k, hk⟩ : Fin K).succ) = _
      rw [hyk]
      field_simp
      ring
    have htel := telescoping_rho_sum hdev.rho_pos.le hdev.rho_le_one K g hgK fun k hk ↦ by
      rw [hg_step k hk]
      exact mul_nonneg hdev.dt_pos.le (sub_nonneg.mpr (hwNet_bounds ⟨k, hk⟩).2)
    rw [hg0] at htel
    have hsum1 : ∑ k ∈ Finset.range K, (dev.rho * g k - g (k + 1)) =
        dev.dt * ∑ k : Fin K, (yNet k - wNet k) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ hg_step k.1 k.2
    rw [hsum1] at htel
    have hmul1 : dev.etaDischarge * (dev.rho ^ K * (sHigh - sY)) ≤
        dev.etaDischarge * (dev.dt * ∑ k : Fin K, (yNet k - wNet k)) :=
      mul_le_mul_of_nonneg_left htel hdev.etaDischarge_pos.le
    have hsum2 : dev.dt * ∑ k : Fin K, (dev.etaDischarge * (yNet k - wNet k)) ≤
        dev.dt * ∑ k : Fin K,
          ((w.pDischarge k - w.pCharge k) - (y.pDischarge k - y.pCharge k)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpoint k) hdev.dt_pos.le
    have heq2 : dev.etaDischarge * (dev.dt * ∑ k : Fin K, (yNet k - wNet k)) =
        dev.dt * ∑ k : Fin K, (dev.etaDischarge * (yNet k - wNet k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith

private noncomputable def chargeCouplingState (dev : Device) {K : ℕ} (y : Schedule K)
    (sLow : ℝ) : ℕ → ℝ
  | 0 => sLow
  | k + 1 =>
    if h : k < K then
      min (y.state ⟨k + 1, Nat.succ_lt_succ h⟩)
        (dev.rho * chargeCouplingState dev y sLow k + dev.dt * dev.etaCharge * dev.pChargeMax)
    else 0

private lemma charge_coupling {dev : Device} (hdev : dev.Valid) (K : ℕ)
    {sLow sY : ℝ} (hsL : dev.sMin ≤ sLow) (hLY : sLow ≤ sY) (hsY : sY ≤ dev.sMax)
    (hreach : dev.sMax ≤ maxReachableFrom dev sLow K)
    {y : Schedule K} (hy : IsFeasibleFrom dev sY K y) :
    ∃ w : Schedule K, IsFeasibleFrom dev sLow K w ∧
      w.state (Fin.last K) = y.state (Fin.last K) ∧
      (∀ k : Fin K, w.pDischarge k - w.pCharge k ≤ y.pDischarge k - y.pCharge k) ∧
      dev.etaDischarge * dev.rho ^ K * (sY - sLow) ≤
        dev.dt * ∑ k : Fin K,
          ((y.pDischarge k - y.pCharge k) - (w.pDischarge k - w.pCharge k)) := by
  let S := chargeCouplingState dev y sLow
  have hS_bounds : ∀ k (hk : k ≤ K),
      dev.sMin ≤ S k ∧ S k ≤ y.state ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k hk
    induction k with
    | zero =>
      change dev.sMin ≤ sLow ∧ sLow ≤ y.state 0
      rw [hy.state_zero]
      exact ⟨hsL, hLY⟩
    | succ k ih =>
      have hk' : k < K := hk
      obtain ⟨ih1, _⟩ := ih hk'.le
      simp only [S, chargeCouplingState, hk', ↓reduceDIte]
      refine ⟨le_min (hy.sMin_le_state ⟨k, hk'⟩) ?_, min_le_left _ _⟩
      have hm := mul_le_mul_of_nonneg_left ih1 hdev.rho_pos.le
      linarith [hdev.sMin_maintainable]
  let yNet : Fin K → ℝ := fun k ↦
    dev.etaCharge * y.pCharge k - (1 / dev.etaDischarge) * y.pDischarge k
  have hyNet_bounds : ∀ k : Fin K,
      -dev.pDischargeMax / dev.etaDischarge ≤ yNet k ∧
        yNet k ≤ dev.etaCharge * dev.pChargeMax :=
    fun k ↦ netRate_bounds_of_isFeasibleFrom hdev hy k
  let wNet : Fin K → ℝ := fun k ↦ (S (k.1 + 1) - dev.rho * S k.1) / dev.dt
  have hwNet_bounds : ∀ k : Fin K,
      yNet k ≤ wNet k ∧ wNet k ≤ dev.etaCharge * dev.pChargeMax := by
    intro k
    have hSk : S (k.1 + 1) = min (y.state k.succ)
        (dev.rho * S k.1 + dev.dt * dev.etaCharge * dev.pChargeMax) := by
      change chargeCouplingState dev y sLow (k.1 + 1) = _
      simp [chargeCouplingState, k.2, S, Fin.succ]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hdev.dt_pos]
      have hmin : dev.rho * S k.1 + dev.dt * yNet k ≤ S (k.1 + 1) := by
        rw [hSk]
        refine le_min ?_ ?_
        · have hyk := hy.state_succ k
          have hle_k : S k.1 ≤ y.state k.castSucc := (hS_bounds k.1 k.2.le).2
          have hm := mul_le_mul_of_nonneg_left hle_k hdev.rho_pos.le
          have hyk' : y.state k.succ = dev.rho * y.state k.castSucc + dev.dt * yNet k := hyk
          linarith
        · have h := (hyNet_bounds k).2
          have hdt := mul_le_mul_of_nonneg_left h hdev.dt_pos.le
          linarith [show dev.dt * (dev.etaCharge * dev.pChargeMax) =
            dev.dt * dev.etaCharge * dev.pChargeMax by ring]
      linarith
    · have hle : S (k.1 + 1) ≤ dev.rho * S k.1 + dev.dt * dev.etaCharge * dev.pChargeMax := by
        rw [hSk]; exact min_le_right _ _
      rw [div_le_iff₀ hdev.dt_pos]
      linarith [show (dev.etaCharge * dev.pChargeMax) * dev.dt =
        dev.dt * dev.etaCharge * dev.pChargeMax by ring]
  let w := Schedule.ofNetRate dev K sLow wNet
  have hw_state : ∀ k : Fin (K + 1), w.state k = S k.1 := by
    intro k
    induction k using Fin.induction with
    | zero => simp [w, S, chargeCouplingState]
    | succ k ih =>
      rw [Schedule.ofNetRate_state_succ_of_ne_zero dev hdev.etaCharge_pos.ne'
        hdev.etaDischarge_pos.ne', ih]
      simp only [wNet, Fin.val_succ, Fin.val_castSucc]
      have hdt := hdev.dt_pos.ne'
      field_simp
      ring
  have hw_feas : IsFeasibleFrom dev sLow K w := by
    refine isFeasibleFrom_ofNetRate hdev sLow K wNet
      (fun k ↦ (hyNet_bounds k).1.trans (hwNet_bounds k).1) (fun k ↦ (hwNet_bounds k).2)
      (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [hw_state k.succ]
      exact (hS_bounds (k.1 + 1) k.2).1
    · rw [hw_state k.succ]
      exact (hS_bounds (k.1 + 1) k.2).2.trans (hy.state_le_sMax k)
  have hS_dich : ∀ k (hk : k ≤ K), S k = y.state ⟨k, Nat.lt_succ_of_le hk⟩ ∨
      S k = dev.rho ^ k * sLow + dev.dt * (∑ i ∈ Finset.range k, dev.rho ^ i) *
        dev.etaCharge * dev.pChargeMax := by
    intro k hk
    induction k with
    | zero => right; simp [S, chargeCouplingState]
    | succ k ih =>
      have hk' : k < K := hk
      rcases ih hk'.le with heq | hgeom
      · left
        simp only [S, chargeCouplingState, hk', ↓reduceDIte]
        have hy_succ := hy.state_succ ⟨k, hk'⟩
        have h1 : 0 ≤ (1 / dev.etaDischarge) * y.pDischarge ⟨k, hk'⟩ :=
          mul_nonneg (one_div_nonneg.mpr hdev.etaDischarge_pos.le) (hy.pDischarge_nonneg _)
        have h2 : dev.etaCharge * y.pCharge ⟨k, hk'⟩ ≤ dev.etaCharge * dev.pChargeMax :=
          mul_le_mul_of_nonneg_left (hy.pCharge_le_max _) hdev.etaCharge_pos.le
        have hle : y.state ⟨k + 1, Nat.succ_lt_succ hk'⟩ ≤
            dev.rho * S k + dev.dt * dev.etaCharge * dev.pChargeMax := by
          change y.state (⟨k, hk'⟩ : Fin K).succ ≤ _
          have heq' : S k = y.state (⟨k, hk'⟩ : Fin K).castSucc := heq
          rw [heq', hy_succ]
          have hdt := mul_le_mul_of_nonneg_left (show dev.etaCharge * y.pCharge ⟨k, hk'⟩ -
            (1 / dev.etaDischarge) * y.pDischarge ⟨k, hk'⟩ ≤ dev.etaCharge * dev.pChargeMax by
              linarith) hdev.dt_pos.le
          linarith [show dev.dt * (dev.etaCharge * dev.pChargeMax) =
            dev.dt * dev.etaCharge * dev.pChargeMax by ring]
        exact min_eq_left hle
      · simp only [S, chargeCouplingState, hk', ↓reduceDIte]
        by_cases hle : y.state ⟨k + 1, Nat.succ_lt_succ hk'⟩ ≤
            dev.rho * S k + dev.dt * dev.etaCharge * dev.pChargeMax
        · left; exact min_eq_left hle
        · right
          rw [min_eq_right (le_of_not_ge hle), hgeom, Finset.sum_range_succ']
          simp_rw [pow_succ', ← Finset.mul_sum]
          ring
  have hw_end : w.state (Fin.last K) = y.state (Fin.last K) := by
    rw [hw_state (Fin.last K)]
    rcases hS_dich K le_rfl with heq | hgeom
    · exact heq
    · have hle1 : dev.sMax ≤ S K := by
        rw [hgeom]
        have hr := hreach
        rw [maxReachableFrom_def] at hr
        exact hr.trans (min_le_right dev.sMax _)
      have hle2 : y.state (Fin.last K) ≤ dev.sMax := hy.state_le_sMax_all hsY (Fin.last K)
      exact le_antisymm (hS_bounds K le_rfl).2 (hle2.trans hle1)
  have hpoint : ∀ k : Fin K,
      dev.etaDischarge * (wNet k - yNet k) ≤
        (y.pDischarge k - y.pCharge k) - (w.pDischarge k - w.pCharge k) := by
    intro k
    have hwk : w.pDischarge k - w.pCharge k =
        dev.etaDischarge * max (-wNet k) 0 - max (wNet k) 0 / dev.etaCharge := by
      simp [w, Schedule.ofNetRate_pCharge, Schedule.ofNetRate_pDischarge]
    have hyk := pDischarge_sub_pCharge_eq_netRate hdev hy k
    rw [hwk, hyk]
    exact netRate_to_diff hdev.etaCharge_pos hdev.roundTripEff_le_one (hwNet_bounds k).1
  refine ⟨w, hw_feas, hw_end, fun k ↦ ?_, ?_⟩
  · have hnn : 0 ≤ dev.etaDischarge * (wNet k - yNet k) :=
      mul_nonneg hdev.etaDischarge_pos.le (sub_nonneg.mpr (hwNet_bounds k).1)
    linarith [hpoint k]
  · let g : ℕ → ℝ := fun k ↦ if h : k ≤ K then y.state ⟨k, Nat.lt_succ_of_le h⟩ - S k else 0
    have hg0 : g 0 = sY - sLow := by
      simp [g, S, chargeCouplingState, hy.state_zero]
    have hgK : g K = 0 := by
      have hwK : S K = y.state ⟨K, Nat.lt_succ_self K⟩ := by
        simpa [Fin.last] using (hw_state (Fin.last K)).symm.trans hw_end
      simp [g, hwK]
    have hg_step : ∀ k (hk : k < K),
        dev.rho * g k - g (k + 1) = dev.dt * (wNet ⟨k, hk⟩ - yNet ⟨k, hk⟩) := by
      intro k hk
      simp only [g, hk.le, Nat.succ_le_of_lt hk, ↓reduceDIte, wNet]
      have hdt := hdev.dt_pos.ne'
      have hyk := hy.state_succ ⟨k, hk⟩
      change dev.rho * (y.state (⟨k, hk⟩ : Fin K).castSucc - S k) -
          (y.state (⟨k, hk⟩ : Fin K).succ - S (k + 1)) = _
      rw [hyk]
      field_simp
      ring
    have htel := telescoping_rho_sum hdev.rho_pos.le hdev.rho_le_one K g hgK fun k hk ↦ by
      rw [hg_step k hk]
      exact mul_nonneg hdev.dt_pos.le (sub_nonneg.mpr (hwNet_bounds ⟨k, hk⟩).1)
    rw [hg0] at htel
    have hsum1 : ∑ k ∈ Finset.range K, (dev.rho * g k - g (k + 1)) =
        dev.dt * ∑ k : Fin K, (wNet k - yNet k) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ hg_step k.1 k.2
    rw [hsum1] at htel
    have hmul1 : dev.etaDischarge * (dev.rho ^ K * (sY - sLow)) ≤
        dev.etaDischarge * (dev.dt * ∑ k : Fin K, (wNet k - yNet k)) :=
      mul_le_mul_of_nonneg_left htel hdev.etaDischarge_pos.le
    have hsum2 : dev.dt * ∑ k : Fin K, (dev.etaDischarge * (wNet k - yNet k)) ≤
        dev.dt * ∑ k : Fin K,
          ((y.pDischarge k - y.pCharge k) - (w.pDischarge k - w.pCharge k)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpoint k) hdev.dt_pos.le
    have heq2 : dev.etaDischarge * (dev.dt * ∑ k : Fin K, (wNet k - yNet k)) =
        dev.dt * ∑ k : Fin K, (dev.etaDischarge * (wNet k - yNet k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith

private lemma exists_min_steps_reach_sMin {dev : Device} (hdev : dev.Valid)
    (hreach : dev.rho = 1 ∨
      -(1 - dev.rho) * dev.sMin < (dev.dt / dev.etaDischarge) * dev.pDischargeMax) :
    ∃ K : ℕ, 1 ≤ K ∧ minReachableFrom dev dev.sMax K ≤ dev.sMin := by
  have hd_pos : 0 < (dev.dt / dev.etaDischarge) * dev.pDischargeMax :=
    mul_pos (div_pos hdev.dt_pos hdev.etaDischarge_pos) hdev.pDischargeMax_pos
  by_cases hrho : dev.rho = 1
  · obtain ⟨N, hN⟩ := exists_nat_ge ((dev.sMax - dev.sMin) /
      ((dev.dt / dev.etaDischarge) * dev.pDischargeMax))
    refine ⟨max 1 N, le_max_left _ _, ?_⟩
    set K := max 1 N
    have hNK : (dev.sMax - dev.sMin) / ((dev.dt / dev.etaDischarge) * dev.pDischargeMax) ≤ K :=
      hN.trans (Nat.cast_le.mpr (le_max_right 1 N))
    have hmul : dev.sMax - dev.sMin ≤ (K : ℝ) * ((dev.dt / dev.etaDischarge) * dev.pDischargeMax) :=
      (div_le_iff₀ hd_pos).mp hNK
    rw [minReachableFrom_def]
    refine max_le le_rfl ?_
    simp only [hrho, one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hrew : dev.dt * (K : ℝ) * (1 / dev.etaDischarge) * dev.pDischargeMax =
        (K : ℝ) * ((dev.dt / dev.etaDischarge) * dev.pDischargeMax) := by ring
    linarith
  · have hlt : -(1 - dev.rho) * dev.sMin < (dev.dt / dev.etaDischarge) * dev.pDischargeMax :=
      hreach.resolve_left hrho
    have hrho_lt : dev.rho < 1 := lt_of_le_of_ne hdev.rho_le_one hrho
    have h1r_pos : 0 < 1 - dev.rho := sub_pos.mpr hrho_lt
    set d := (dev.dt / dev.etaDischarge) * dev.pDischargeMax
    set δ := (1 - dev.rho) * dev.sMin + d
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    set M := |(1 - dev.rho) * dev.sMax + d| + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hM_pos) hrho_lt
    refine ⟨max 1 K, le_max_left _ _, ?_⟩
    set K' := max 1 K
    have hpow : dev.rho ^ K' ≤ dev.rho ^ K := pow_le_pow_of_le_one hdev.rho_pos.le hdev.rho_le_one
      (le_max_right 1 K)
    have hpow_lt : dev.rho ^ K' * M ≤ δ := by
      have h1 : dev.rho ^ K * M < δ := (lt_div_iff₀ hM_pos).mp hK
      have h2 : dev.rho ^ K' * M ≤ dev.rho ^ K * M := mul_le_mul_of_nonneg_right hpow hM_pos.le
      linarith
    have hcoeff : (1 - dev.rho) * dev.sMax + d ≤ M :=
      (le_abs_self _).trans (le_add_of_le_of_nonneg le_rfl zero_le_one)
    have hgeom : (1 - dev.rho) * (∑ t ∈ Finset.range K', dev.rho ^ t) = 1 - dev.rho ^ K' := by
      induction K' with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have hle_mul : (1 - dev.rho) * (dev.rho ^ K' * dev.sMax -
        dev.dt * (∑ t ∈ Finset.range K', dev.rho ^ t) * (1 / dev.etaDischarge) *
          dev.pDischargeMax) ≤ (1 - dev.rho) * dev.sMin := by
      have hrew : (1 - dev.rho) * (dev.rho ^ K' * dev.sMax -
          dev.dt * (∑ t ∈ Finset.range K', dev.rho ^ t) * (1 / dev.etaDischarge) *
            dev.pDischargeMax) =
          dev.rho ^ K' * ((1 - dev.rho) * dev.sMax + d) - d := by
        have h1 : (1 - dev.rho) * (dev.dt * (∑ t ∈ Finset.range K', dev.rho ^ t) *
            (1 / dev.etaDischarge) * dev.pDischargeMax) =
            ((1 - dev.rho) * (∑ t ∈ Finset.range K', dev.rho ^ t)) * d := by
          simp only [d]; ring
        rw [mul_sub, h1, hgeom]
        ring
      rw [hrew]
      have hprod : dev.rho ^ K' * ((1 - dev.rho) * dev.sMax + d) ≤ dev.rho ^ K' * M :=
        mul_le_mul_of_nonneg_left hcoeff (pow_nonneg hdev.rho_pos.le K')
      linarith
    rw [minReachableFrom_def]
    exact max_le le_rfl (le_of_mul_le_mul_left hle_mul h1r_pos)

private lemma exists_min_steps_reach_sMax {dev : Device} (hdev : dev.Valid)
    (hreach : dev.rho = 1 ∨
      (1 - dev.rho) * dev.sMax < dev.dt * dev.etaCharge * dev.pChargeMax) :
    ∃ K : ℕ, 1 ≤ K ∧ dev.sMax ≤ maxReachableFrom dev dev.sMin K := by
  have hc_pos : 0 < dev.dt * dev.etaCharge * dev.pChargeMax :=
    mul_pos (mul_pos hdev.dt_pos hdev.etaCharge_pos) hdev.pChargeMax_pos
  by_cases hrho : dev.rho = 1
  · obtain ⟨N, hN⟩ := exists_nat_ge ((dev.sMax - dev.sMin) /
      (dev.dt * dev.etaCharge * dev.pChargeMax))
    refine ⟨max 1 N, le_max_left _ _, ?_⟩
    set K := max 1 N
    have hNK : (dev.sMax - dev.sMin) / (dev.dt * dev.etaCharge * dev.pChargeMax) ≤ K :=
      hN.trans (Nat.cast_le.mpr (le_max_right 1 N))
    have hmul : dev.sMax - dev.sMin ≤ (K : ℝ) * (dev.dt * dev.etaCharge * dev.pChargeMax) :=
      (div_le_iff₀ hc_pos).mp hNK
    rw [maxReachableFrom_def]
    refine le_min le_rfl ?_
    simp only [hrho, one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hrew : dev.dt * (K : ℝ) * dev.etaCharge * dev.pChargeMax =
        (K : ℝ) * (dev.dt * dev.etaCharge * dev.pChargeMax) := by ring
    linarith
  · have hlt : (1 - dev.rho) * dev.sMax < dev.dt * dev.etaCharge * dev.pChargeMax :=
      hreach.resolve_left hrho
    have hrho_lt : dev.rho < 1 := lt_of_le_of_ne hdev.rho_le_one hrho
    have h1r_pos : 0 < 1 - dev.rho := sub_pos.mpr hrho_lt
    set c := dev.dt * dev.etaCharge * dev.pChargeMax
    set δ := c - (1 - dev.rho) * dev.sMax
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    set M := |c - (1 - dev.rho) * dev.sMin| + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos hM_pos) hrho_lt
    refine ⟨max 1 K, le_max_left _ _, ?_⟩
    set K' := max 1 K
    have hpow : dev.rho ^ K' ≤ dev.rho ^ K := pow_le_pow_of_le_one hdev.rho_pos.le hdev.rho_le_one
      (le_max_right 1 K)
    have hpow_lt : dev.rho ^ K' * M ≤ δ := by
      have h1 : dev.rho ^ K * M < δ := (lt_div_iff₀ hM_pos).mp hK
      have h2 : dev.rho ^ K' * M ≤ dev.rho ^ K * M := mul_le_mul_of_nonneg_right hpow hM_pos.le
      linarith
    have hcoeff : c - (1 - dev.rho) * dev.sMin ≤ M :=
      (le_abs_self _).trans (le_add_of_le_of_nonneg le_rfl zero_le_one)
    have hgeom : (1 - dev.rho) * (∑ t ∈ Finset.range K', dev.rho ^ t) = 1 - dev.rho ^ K' := by
      induction K' with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have hle_mul : (1 - dev.rho) * dev.sMax ≤ (1 - dev.rho) * (dev.rho ^ K' * dev.sMin +
        dev.dt * (∑ t ∈ Finset.range K', dev.rho ^ t) * dev.etaCharge * dev.pChargeMax) := by
      have hrew : (1 - dev.rho) * (dev.rho ^ K' * dev.sMin +
          dev.dt * (∑ t ∈ Finset.range K', dev.rho ^ t) * dev.etaCharge * dev.pChargeMax) =
          c - dev.rho ^ K' * (c - (1 - dev.rho) * dev.sMin) := by
        have h1 : (1 - dev.rho) * (dev.dt * (∑ t ∈ Finset.range K', dev.rho ^ t) *
            dev.etaCharge * dev.pChargeMax) =
            ((1 - dev.rho) * (∑ t ∈ Finset.range K', dev.rho ^ t)) * c := by
          simp only [c]; ring
        rw [mul_add, h1, hgeom]
        ring
      rw [hrew]
      have hprod : dev.rho ^ K' * (c - (1 - dev.rho) * dev.sMin) ≤ dev.rho ^ K' * M :=
        mul_le_mul_of_nonneg_left hcoeff (pow_nonneg hdev.rho_pos.le K')
      linarith
    rw [maxReachableFrom_def]
    exact le_min le_rfl (le_of_mul_le_mul_left hle_mul h1r_pos)

private lemma exists_feasible_restrict_eq_of_approx {dev : Device} (hdev : dev.Valid)
    {H T : ℕ} (hHT : H ≤ T) {z : Schedule H} {sTarget : ℝ}
    {seq : ℕ → Schedule T} (hseq_feas : ∀ n, IsFeasible dev T (seq n))
    (hseq_restr : ∀ n, (seq n).restrict H hHT = z)
    {u : Schedule T} {priceHat : Fin T → ℝ}
    (hu_obj : ∀ n, objective dev T priceHat u ≤ objective dev T priceHat (seq n))
    {c : ℝ} (hc : 0 < c)
    (hs_bound : ∀ n : ℕ, 1 ≤ n →
      |sTarget - (seq n).state (Fin.last T)| ≤
        (objective dev T priceHat (seq n) - objective dev T priceHat u) / ((n : ℝ) * c)) :
    ∃ xStar : Schedule T, IsFeasible dev T xStar ∧
      xStar.state (Fin.last T) = sTarget ∧
      objective dev T priceHat u ≤ objective dev T priceHat xStar ∧
      xStar.restrict H hHT = z := by
  let _ : FirstCountableTopology (Schedule T) :=
    TopologicalSpace.firstCountableTopology_induced (Schedule T) _
      (fun x : Schedule T ↦ (x.pCharge, x.pDischarge, x.state))
  obtain ⟨xStar, hxStar_feas, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_feasibleSet hdev T).tendsto_subseq hseq_feas
  obtain ⟨B, hB⟩ := (isCompact_feasibleSet hdev T).bddAbove_image
    (continuous_objective dev T priceHat).continuousOn
  have hx_cont : Continuous (fun x : Schedule T ↦ (x.pCharge, x.pDischarge, x.state)) :=
    continuous_induced_dom
  have hpC_cont : ∀ t : Fin T, Continuous (fun x : Schedule T ↦ x.pCharge t) := fun t ↦
    (continuous_apply t).comp (continuous_fst.comp hx_cont)
  have hpD_cont : ∀ t : Fin T, Continuous (fun x : Schedule T ↦ x.pDischarge t) := fun t ↦
    (continuous_apply t).comp (continuous_fst.comp (continuous_snd.comp hx_cont))
  have hs_cont : ∀ t : Fin (T + 1), Continuous (fun x : Schedule T ↦ x.state t) := fun t ↦
    (continuous_apply t).comp (continuous_snd.comp (continuous_snd.comp hx_cont))
  have hxStar_restr : xStar.restrict H hHT = z := by
    ext t
    · have hlim := (hpC_cont (Fin.castLE hHT t)).continuousAt.tendsto.comp hφ_lim
      have heq_fn : (fun k ↦ (seq (φ k)).pCharge (Fin.castLE hHT t)) = fun _ ↦ z.pCharge t := by
        ext k
        simpa [Schedule.restrict_pCharge] using congrArg (fun s ↦ s.pCharge t) (hseq_restr (φ k))
      have hconst : Filter.Tendsto (fun k ↦ (seq (φ k)).pCharge (Fin.castLE hHT t))
          Filter.atTop (nhds (z.pCharge t)) := by
        rw [heq_fn]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim hconst
    · have hlim := (hpD_cont (Fin.castLE hHT t)).continuousAt.tendsto.comp hφ_lim
      have heq_fn : (fun k ↦ (seq (φ k)).pDischarge (Fin.castLE hHT t)) =
          fun _ ↦ z.pDischarge t := by
        ext k
        simpa [Schedule.restrict_pDischarge] using
          congrArg (fun s ↦ s.pDischarge t) (hseq_restr (φ k))
      have hconst : Filter.Tendsto (fun k ↦ (seq (φ k)).pDischarge (Fin.castLE hHT t))
          Filter.atTop (nhds (z.pDischarge t)) := by
        rw [heq_fn]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim hconst
    · have hlim :=
        (hs_cont (Fin.castLE (Nat.add_le_add_right hHT 1) t)).continuousAt.tendsto.comp hφ_lim
      have heq_fn : (fun k ↦ (seq (φ k)).state (Fin.castLE (Nat.add_le_add_right hHT 1) t)) =
          fun _ ↦ z.state t := by
        ext k
        simpa [Schedule.restrict_state] using congrArg (fun s ↦ s.state t) (hseq_restr (φ k))
      have hconst : Filter.Tendsto
          (fun k ↦ (seq (φ k)).state (Fin.castLE (Nat.add_le_add_right hHT 1) t))
          Filter.atTop (nhds (z.state t)) := by
        rw [heq_fn]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim hconst
  have hxStar_obj : objective dev T priceHat u ≤ objective dev T priceHat xStar :=
    ge_of_tendsto' ((continuous_objective dev T priceHat).continuousAt.tendsto.comp hφ_lim)
      (fun k ↦ hu_obj (φ k))
  have hxStar_end : xStar.state (Fin.last T) = sTarget := by
    let num := B - objective dev T priceHat u
    have hlim_abs : Filter.Tendsto
        (fun k ↦ |sTarget - (seq (φ k)).state (Fin.last T)|)
        Filter.atTop (nhds |sTarget - xStar.state (Fin.last T)|) :=
      ((continuous_const.sub (hs_cont (Fin.last T))).abs).continuousAt.tendsto.comp hφ_lim
    have hlim_rhs : Filter.Tendsto (fun k : ℕ ↦ (num / c) / (k : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (num / c)
    have hle_zero : |sTarget - xStar.state (Fin.last T)| ≤ 0 := by
      refine le_of_tendsto_of_tendsto hlim_abs hlim_rhs
        (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
      have h1k : (1 : ℕ) ≤ φ k := hk.trans (hφ_mono.id_le k)
      have hB_seq : objective dev T priceHat (seq (φ k)) ≤ B := hB ⟨seq (φ k), hseq_feas _, rfl⟩
      have hnum_nn : 0 ≤ B - objective dev T priceHat u := by
        linarith [hu_obj (φ k)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hkc_pos : 0 < (k : ℝ) * c := mul_pos hk_pos hc
      have hfk_le : (k : ℝ) * c ≤ (φ k : ℝ) * c :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hφ_mono.id_le k)) hc.le
      have hfrac : (objective dev T priceHat (seq (φ k)) - objective dev T priceHat u) /
          ((φ k : ℝ) * c) ≤ (num / c) / (k : ℝ) := by
        have h1 : (objective dev T priceHat (seq (φ k)) - objective dev T priceHat u) /
            ((φ k : ℝ) * c) ≤ num / ((φ k : ℝ) * c) :=
          div_le_div_of_nonneg_right (by dsimp [num]; linarith) (by positivity)
        have h2 : num / ((φ k : ℝ) * c) ≤ num / ((k : ℝ) * c) :=
          div_le_div_of_nonneg_left hnum_nn hkc_pos hfk_le
        linarith [show num / ((k : ℝ) * c) = (num / c) / (k : ℝ) by ring]
      exact (hs_bound (φ k) h1k).trans hfrac
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp hle_zero)).symm
  exact ⟨xStar, hxStar_feas, hxStar_end, hxStar_obj, hxStar_restr⟩

private lemma exists_maxEndOpt_restrict_eq {dev : Device} (hdev : dev.Valid)
    {H T : ℕ} (hHT : H ≤ T) {priceHat : Fin T → ℝ} {z : Schedule H}
    (hz_inf : ∀ price : ℕ → ℝ, Summable (fun t ↦ |price t|) →
      (∀ t : Fin T, price t.1 = priceHat t) → z ∈ infiniteOptDecisionSet dev H price)
    (hreach_lb : dev.rho = 1 ∨
      -(1 - dev.rho) * dev.sMin < (dev.dt / dev.etaDischarge) * dev.pDischargeMax) :
    ∃ xHigh ∈ maxEndOptSet dev T priceHat, xHigh.restrict H hHT = z := by
  classical
  obtain ⟨u, hu⟩ := exists_mem_maxEndOptSet dev hdev T priceHat
  rw [mem_maxEndOptSet_iff, mem_fixedEndOptSet_iff] at hu
  rcases hu with ⟨hu_feas, hu_end, hu_max⟩
  obtain ⟨K, _, hK⟩ := exists_min_steps_reach_sMin hdev hreach_lb
  have hreach_high : minReachableFrom dev (maxReachable dev T) K ≤ dev.sMin :=
    (minReachableFrom_mono_s0 hdev.rho_pos.le (maxReachableFrom_le_sMax dev dev.sInit T) K).trans hK
  let price_n : ℕ → ℕ → ℝ := fun n t ↦
    if h : t < T then priceHat ⟨t, h⟩ else if t < T + K then (n : ℝ) else 0
  have hsum_n : ∀ n : ℕ, Summable (fun t ↦ |price_n n t|) := fun n ↦ by
    refine summable_of_ne_finset_zero (s := Finset.range (T + K)) fun t ht ↦ ?_
    have hnt : ¬ t < T + K := by simpa [Finset.mem_range] using ht
    have hnt0 : ¬ t < T := by omega
    simp [price_n, hnt0, hnt]
  have hext_n : ∀ n : ℕ, ∀ t : Fin T, price_n n t.1 = priceHat t := fun n t ↦ by
    simp [price_n, t.2]
  have hy_choose : ∀ n : ℕ, ∃ y : InfiniteSchedule,
      y ∈ infiniteOptSet dev (price_n n) ∧ y.trunc H = z :=
    fun n ↦ mem_infiniteOptDecisionSet_iff.mp (hz_inf (price_n n) (hsum_n n) (hext_n n))
  let seqInf : ℕ → InfiniteSchedule := fun n ↦ (hy_choose n).choose
  have hseqInf_mem : ∀ n : ℕ, seqInf n ∈ infiniteOptSet dev (price_n n) :=
    fun n ↦ (hy_choose n).choose_spec.1
  have hseqInf_trunc : ∀ n : ℕ, (seqInf n).trunc H = z :=
    fun n ↦ (hy_choose n).choose_spec.2
  let seq : ℕ → Schedule T := fun n ↦ (seqInf n).trunc T
  have hseq_feas : ∀ n : ℕ, IsFeasible dev T (seq n) :=
    fun n ↦ (mem_infiniteOptSet_iff.mp (hseqInf_mem n)).1.trunc T
  have hseq_restr : ∀ n : ℕ, (seq n).restrict H hHT = z := fun n ↦ by
    rw [InfiniteSchedule.restrict_trunc, hseqInf_trunc n]
  have hcouple_n : ∀ n : ℕ, objective dev T priceHat u +
      (n : ℝ) * (dev.etaDischarge * dev.rho ^ K) *
        (maxReachable dev T - (seq n).state (Fin.last T)) ≤
      objective dev T priceHat (seq n) := by
    intro n
    have hy_mem := mem_infiniteOptSet_iff.mp (hseqInf_mem n)
    have htail_feas : IsFeasibleFrom dev ((seq n).state (Fin.last T)) K
        (((seqInf n).trunc (T + K)).suffix T K) := by
      simpa [seq, Fin.last] using
        ((hy_mem.1.trunc (T + K)).suffix :
          IsFeasibleFrom dev (((seqInf n).trunc (T + K)).state ⟨T, by omega⟩) K _)
    have hsY_ge : dev.sMin ≤ (seq n).state (Fin.last T) :=
      (hseq_feas n).sMin_le_state_all hdev.sMin_le_sInit (Fin.last T)
    have hsY_le : (seq n).state (Fin.last T) ≤ maxReachable dev T :=
      state_last_le_maxReachable hdev (hseq_feas n)
    have hHigh_le : maxReachable dev T ≤ dev.sMax := maxReachableFrom_le_sMax dev dev.sInit T
    obtain ⟨w, hw_feas, hw_end, _, hw_sum⟩ :=
      discharge_coupling hdev K hsY_ge hsY_le hHigh_le hreach_high htail_feas
    let uw := u.splice w
    have hmatch_u : u.state (Fin.last T) = w.state 0 := hu_end.trans hw_feas.state_zero.symm
    have huw_feas : IsFeasible dev (T + K) uw := isFeasibleFrom_splice hu_feas (hu_end ▸ hw_feas)
      hmatch_u
    have huw_end : uw.state (Fin.last (T + K)) = (seqInf n).state (T + K) := by
      have h1 : uw.state (Fin.last (T + K)) = w.state (Fin.last K) := by
        rw [show Fin.last (T + K) = ⟨T + (Fin.last K).1, by omega⟩ from Fin.ext (by simp),
          Schedule.splice_state_add u w hmatch_u (Fin.last K)]
      rw [h1, hw_end, Schedule.suffix_state]
      simp [Fin.last]
    let uwInf := spliceInfSchedule uw (seqInf n)
    have huwInf_feas : IsInfiniteFeasible dev uwInf :=
      isInfiniteFeasible_spliceInfSchedule huw_feas hy_mem.1 huw_end
    have hopt : infiniteSeriesObj dev (price_n n) uwInf ≤
        infiniteSeriesObj dev (price_n n) (seqInf n) := hy_mem.2 huwInf_feas
    have hdiff := infiniteSeriesObj_spliceInfSchedule_sub (hsum_n n) huw_feas hy_mem.1 huw_end
    have hobj_sub : objective dev (T + K) (fun t : Fin (T + K) ↦ price_n n t.1) uw -
        objective dev (T + K) (fun t : Fin (T + K) ↦ price_n n t.1)
          ((seqInf n).trunc (T + K)) ≤ 0 := by
      change infiniteSeriesObj dev (price_n n) (spliceInfSchedule uw (seqInf n)) ≤ _ at hopt
      linarith
    have hp_left : (fun t : Fin T ↦ price_n n (Fin.castAdd K t).1) = priceHat := by
      ext t; simp [price_n, t.2]
    have hp_right : (fun t : Fin K ↦ price_n n (Fin.natAdd T t).1) = fun _ ↦ (n : ℝ) := by
      ext t
      have hnt : ¬ T + t.1 < T := by omega
      have hlt : T + t.1 < T + K := by omega
      simp [price_n, hnt, hlt]
    have htr_eq : (seqInf n).trunc (T + K) =
        (((seqInf n).trunc (T + K)).restrict T (Nat.le_add_right T K)).splice
          (((seqInf n).trunc (T + K)).suffix T K) :=
      (Schedule.restrict_splice_suffix T K _).symm
    have htr_left : ((seqInf n).trunc (T + K)).restrict T (Nat.le_add_right T K) = seq n := by
      simp [seq]
    change objective dev (T + K) (fun t ↦ price_n n t.1) (u.splice w) - _ ≤ 0 at hobj_sub
    rw [objective_splice, hp_left, hp_right] at hobj_sub
    have htr_obj : objective dev (T + K) (fun t : Fin (T + K) ↦ price_n n t.1)
        ((seqInf n).trunc (T + K)) =
        objective dev T priceHat (seq n) +
          objective dev K (fun _ ↦ (n : ℝ)) (((seqInf n).trunc (T + K)).suffix T K) := by
      conv_lhs => rw [htr_eq]
      rw [objective_splice, hp_left, hp_right, htr_left]
    rw [htr_obj] at hobj_sub
    have hK_diff : objective dev K (fun _ ↦ (n : ℝ)) w -
        objective dev K (fun _ ↦ (n : ℝ)) (((seqInf n).trunc (T + K)).suffix T K) =
        (n : ℝ) * (dev.dt * ∑ k : Fin K, ((w.pDischarge k - w.pCharge k) -
          ((((seqInf n).trunc (T + K)).suffix T K).pDischarge k -
            (((seqInf n).trunc (T + K)).suffix T K).pCharge k))) := by
      simp only [objective_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hmul_sum := mul_le_mul_of_nonneg_left hw_sum hn_nonneg
    linarith
  have hc_pos : 0 < dev.etaDischarge * dev.rho ^ K :=
    mul_pos hdev.etaDischarge_pos (pow_pos hdev.rho_pos K)
  obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_obj, hxStar_restr⟩ :=
    exists_feasible_restrict_eq_of_approx hdev hHT hseq_feas hseq_restr (u := u)
      (priceHat := priceHat)
      (fun n ↦ by
        have h := hcouple_n n
        have hs := state_last_le_maxReachable hdev (hseq_feas n)
        have hnn : 0 ≤ (n : ℝ) * (dev.etaDischarge * dev.rho ^ K) *
            (maxReachable dev T - (seq n).state (Fin.last T)) := by
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hc_pos.le) (sub_nonneg.mpr hs)
        linarith)
      hc_pos
      (fun n hn ↦ by
        have h := hcouple_n n
        have hs := state_last_le_maxReachable hdev (hseq_feas n)
        have hnc : 0 < (n : ℝ) * (dev.etaDischarge * dev.rho ^ K) :=
          mul_pos (Nat.cast_pos.mpr hn) hc_pos
        rw [abs_of_nonneg (sub_nonneg.mpr hs), le_div_iff₀ hnc]
        linarith)
  refine ⟨xStar, mem_maxEndOptSet_iff.mpr (mem_fixedEndOptSet_iff.mpr
    ⟨hxStar_feas, hxStar_end, fun y hy ↦ (hu_max hy).trans hxStar_obj⟩), hxStar_restr⟩

private lemma exists_minEndOpt_restrict_eq {dev : Device} (hdev : dev.Valid)
    {H T : ℕ} (hHT : H ≤ T) {priceHat : Fin T → ℝ} {z : Schedule H}
    (hz_inf : ∀ price : ℕ → ℝ, Summable (fun t ↦ |price t|) →
      (∀ t : Fin T, price t.1 = priceHat t) → z ∈ infiniteOptDecisionSet dev H price)
    (hreach_ub : dev.rho = 1 ∨
      (1 - dev.rho) * dev.sMax < dev.dt * dev.etaCharge * dev.pChargeMax) :
    ∃ xLow ∈ minEndOptSet dev T priceHat, xLow.restrict H hHT = z := by
  classical
  obtain ⟨u, hu⟩ := exists_mem_minEndOptSet dev hdev T priceHat
  rw [mem_minEndOptSet_iff, mem_fixedEndOptSet_iff] at hu
  rcases hu with ⟨hu_feas, hu_end, hu_max⟩
  obtain ⟨K, _, hK⟩ := exists_min_steps_reach_sMax hdev hreach_ub
  have hreach_low : dev.sMax ≤ maxReachableFrom dev (minReachable dev T) K :=
    hK.trans (maxReachableFrom_mono_s0 hdev.rho_pos.le (sMin_le_minReachableFrom dev dev.sInit T) K)
  let price_n : ℕ → ℕ → ℝ := fun n t ↦
    if h : t < T then priceHat ⟨t, h⟩ else if t < T + K then -(n : ℝ) else 0
  have hsum_n : ∀ n : ℕ, Summable (fun t ↦ |price_n n t|) := fun n ↦ by
    refine summable_of_ne_finset_zero (s := Finset.range (T + K)) fun t ht ↦ ?_
    have hnt : ¬ t < T + K := by simpa [Finset.mem_range] using ht
    have hnt0 : ¬ t < T := by omega
    simp [price_n, hnt0, hnt]
  have hext_n : ∀ n : ℕ, ∀ t : Fin T, price_n n t.1 = priceHat t := fun n t ↦ by
    simp [price_n, t.2]
  have hy_choose : ∀ n : ℕ, ∃ y : InfiniteSchedule,
      y ∈ infiniteOptSet dev (price_n n) ∧ y.trunc H = z :=
    fun n ↦ mem_infiniteOptDecisionSet_iff.mp (hz_inf (price_n n) (hsum_n n) (hext_n n))
  let seqInf : ℕ → InfiniteSchedule := fun n ↦ (hy_choose n).choose
  have hseqInf_mem : ∀ n : ℕ, seqInf n ∈ infiniteOptSet dev (price_n n) :=
    fun n ↦ (hy_choose n).choose_spec.1
  have hseqInf_trunc : ∀ n : ℕ, (seqInf n).trunc H = z :=
    fun n ↦ (hy_choose n).choose_spec.2
  let seq : ℕ → Schedule T := fun n ↦ (seqInf n).trunc T
  have hseq_feas : ∀ n : ℕ, IsFeasible dev T (seq n) :=
    fun n ↦ (mem_infiniteOptSet_iff.mp (hseqInf_mem n)).1.trunc T
  have hseq_restr : ∀ n : ℕ, (seq n).restrict H hHT = z := fun n ↦ by
    rw [InfiniteSchedule.restrict_trunc, hseqInf_trunc n]
  have hcouple_n : ∀ n : ℕ, objective dev T priceHat u +
      (n : ℝ) * (dev.etaDischarge * dev.rho ^ K) *
        ((seq n).state (Fin.last T) - minReachable dev T) ≤
      objective dev T priceHat (seq n) := by
    intro n
    have hy_mem := mem_infiniteOptSet_iff.mp (hseqInf_mem n)
    have htail_feas : IsFeasibleFrom dev ((seq n).state (Fin.last T)) K
        (((seqInf n).trunc (T + K)).suffix T K) := by
      simpa [seq, Fin.last] using
        ((hy_mem.1.trunc (T + K)).suffix :
          IsFeasibleFrom dev (((seqInf n).trunc (T + K)).state ⟨T, by omega⟩) K _)
    have hsL_ge : dev.sMin ≤ minReachable dev T := sMin_le_minReachableFrom dev dev.sInit T
    have hLY : minReachable dev T ≤ (seq n).state (Fin.last T) :=
      minReachable_le_state_last hdev (hseq_feas n)
    have hsY_le : (seq n).state (Fin.last T) ≤ dev.sMax :=
      (hseq_feas n).state_le_sMax_all hdev.sInit_le_sMax (Fin.last T)
    obtain ⟨w, hw_feas, hw_end, _, hw_sum⟩ :=
      charge_coupling hdev K hsL_ge hLY hsY_le hreach_low htail_feas
    let uw := u.splice w
    have hmatch_u : u.state (Fin.last T) = w.state 0 := hu_end.trans hw_feas.state_zero.symm
    have huw_feas : IsFeasible dev (T + K) uw := isFeasibleFrom_splice hu_feas (hu_end ▸ hw_feas)
      hmatch_u
    have huw_end : uw.state (Fin.last (T + K)) = (seqInf n).state (T + K) := by
      have h1 : uw.state (Fin.last (T + K)) = w.state (Fin.last K) := by
        rw [show Fin.last (T + K) = ⟨T + (Fin.last K).1, by omega⟩ from Fin.ext (by simp),
          Schedule.splice_state_add u w hmatch_u (Fin.last K)]
      rw [h1, hw_end, Schedule.suffix_state]
      simp [Fin.last]
    let uwInf := spliceInfSchedule uw (seqInf n)
    have huwInf_feas : IsInfiniteFeasible dev uwInf :=
      isInfiniteFeasible_spliceInfSchedule huw_feas hy_mem.1 huw_end
    have hopt : infiniteSeriesObj dev (price_n n) uwInf ≤
        infiniteSeriesObj dev (price_n n) (seqInf n) := hy_mem.2 huwInf_feas
    have hdiff := infiniteSeriesObj_spliceInfSchedule_sub (hsum_n n) huw_feas hy_mem.1 huw_end
    have hobj_sub : objective dev (T + K) (fun t : Fin (T + K) ↦ price_n n t.1) uw -
        objective dev (T + K) (fun t : Fin (T + K) ↦ price_n n t.1)
          ((seqInf n).trunc (T + K)) ≤ 0 := by
      change infiniteSeriesObj dev (price_n n) (spliceInfSchedule uw (seqInf n)) ≤ _ at hopt
      linarith
    have hp_left : (fun t : Fin T ↦ price_n n (Fin.castAdd K t).1) = priceHat := by
      ext t; simp [price_n, t.2]
    have hp_right : (fun t : Fin K ↦ price_n n (Fin.natAdd T t).1) = fun _ ↦ -(n : ℝ) := by
      ext t
      have hnt : ¬ T + t.1 < T := by omega
      have hlt : T + t.1 < T + K := by omega
      simp [price_n, hnt, hlt]
    have htr_eq : (seqInf n).trunc (T + K) =
        (((seqInf n).trunc (T + K)).restrict T (Nat.le_add_right T K)).splice
          (((seqInf n).trunc (T + K)).suffix T K) :=
      (Schedule.restrict_splice_suffix T K _).symm
    have htr_left : ((seqInf n).trunc (T + K)).restrict T (Nat.le_add_right T K) = seq n := by
      simp [seq]
    change objective dev (T + K) (fun t ↦ price_n n t.1) (u.splice w) - _ ≤ 0 at hobj_sub
    rw [objective_splice, hp_left, hp_right] at hobj_sub
    have htr_obj : objective dev (T + K) (fun t : Fin (T + K) ↦ price_n n t.1)
        ((seqInf n).trunc (T + K)) =
        objective dev T priceHat (seq n) +
          objective dev K (fun _ ↦ -(n : ℝ)) (((seqInf n).trunc (T + K)).suffix T K) := by
      conv_lhs => rw [htr_eq]
      rw [objective_splice, hp_left, hp_right, htr_left]
    rw [htr_obj] at hobj_sub
    have hK_diff : objective dev K (fun _ ↦ -(n : ℝ)) w -
        objective dev K (fun _ ↦ -(n : ℝ)) (((seqInf n).trunc (T + K)).suffix T K) =
        (n : ℝ) * (dev.dt * ∑ k : Fin K,
          (((((seqInf n).trunc (T + K)).suffix T K).pDischarge k -
            (((seqInf n).trunc (T + K)).suffix T K).pCharge k) -
            (w.pDischarge k - w.pCharge k))) := by
      simp only [objective_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hmul_sum := mul_le_mul_of_nonneg_left hw_sum hn_nonneg
    linarith
  have hc_pos : 0 < dev.etaDischarge * dev.rho ^ K :=
    mul_pos hdev.etaDischarge_pos (pow_pos hdev.rho_pos K)
  obtain ⟨xStar, hxStar_feas, hxStar_end, hxStar_obj, hxStar_restr⟩ :=
    exists_feasible_restrict_eq_of_approx hdev hHT hseq_feas hseq_restr (u := u)
      (priceHat := priceHat)
      (fun n ↦ by
        have h := hcouple_n n
        have hs := minReachable_le_state_last hdev (hseq_feas n)
        have hnn : 0 ≤ (n : ℝ) * (dev.etaDischarge * dev.rho ^ K) *
            ((seq n).state (Fin.last T) - minReachable dev T) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hc_pos.le) (sub_nonneg.mpr hs)
        linarith)
      hc_pos
      (fun n hn ↦ by
        have h := hcouple_n n
        have hs := minReachable_le_state_last hdev (hseq_feas n)
        have hnc : 0 < (n : ℝ) * (dev.etaDischarge * dev.rho ^ K) :=
          mul_pos (Nat.cast_pos.mpr hn) hc_pos
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs), le_div_iff₀ hnc]
        linarith)
  refine ⟨xStar, mem_minEndOptSet_iff.mpr (mem_fixedEndOptSet_iff.mpr
    ⟨hxStar_feas, hxStar_end, fun y hy ↦ (hu_max hy).trans hxStar_obj⟩), hxStar_restr⟩

/-- Necessary condition for forecast horizons (converse): when both storage capacity bounds remain
finite-horizon reachable from any state (in particular whenever `dev.rho = 1`, or under the strict
steady-state reachability conditions
`(1 - dev.rho) * dev.sMax < dev.dt * dev.etaCharge * dev.pChargeMax` and
`-(1 - dev.rho) * dev.sMin < (dev.dt / dev.etaDischarge) * dev.pDischargeMax`), any forecast
horizon `T ≥ H` admits `xLow ∈ minEndOptSet dev T priceHat` and
`xHigh ∈ maxEndOptSet dev T priceHat` satisfying `xLow.state H = xHigh.state H`. -/
theorem theorem1_converse {dev : Device} (hdev : dev.Valid) {H T : ℕ} (hHT : H ≤ T)
    {priceHat : Fin T → ℝ}
    (hreach_ub : dev.rho = 1 ∨
      (1 - dev.rho) * dev.sMax < dev.dt * dev.etaCharge * dev.pChargeMax)
    (hreach_lb : dev.rho = 1 ∨
      -(1 - dev.rho) * dev.sMin < (dev.dt / dev.etaDischarge) * dev.pDischargeMax)
    (hfh : IsForecastHorizon dev H T hHT priceHat) :
    ∃ xLow ∈ minEndOptSet dev T priceHat, ∃ xHigh ∈ maxEndOptSet dev T priceHat,
      xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩ = xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩ := by
  rw [isForecastHorizon_iff] at hfh
  obtain ⟨z, _, hz_inf⟩ := hfh
  obtain ⟨xLow, hxLow, hxLow_restr⟩ := exists_minEndOpt_restrict_eq hdev hHT hz_inf hreach_ub
  obtain ⟨xHigh, hxHigh, hxHigh_restr⟩ := exists_maxEndOpt_restrict_eq hdev hHT hz_inf hreach_lb
  refine ⟨xLow, hxLow, xHigh, hxHigh, ?_⟩
  have h1 : xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩ = z.state (Fin.last H) := by
    simpa [Schedule.restrict_state, Fin.last] using congrArg (fun s ↦ s.state (Fin.last H))
      hxLow_restr
  have h2 : xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩ = z.state (Fin.last H) := by
    simpa [Schedule.restrict_state, Fin.last] using congrArg (fun s ↦ s.state (Fin.last H))
      hxHigh_restr
  exact h1.trans h2.symm

/-- Equivalence characterization of forecast horizons: under nonnegative forecast prices or
lossless conversion together with steady-state bound reachability, `T ≥ H` is a forecast horizon
for `priceHat` if and only if `minEndOptSet dev T priceHat` and `maxEndOptSet dev T priceHat`
contain solutions with equal state at time `H`. -/
theorem theorem1_iff {dev : Device} (hdev : dev.Valid) {H T : ℕ} (hHT : H ≤ T)
    {priceHat : Fin T → ℝ}
    (hprice : (∀ t : Fin T, 0 ≤ priceHat t) ∨ dev.roundTripEff = 1)
    (hreach_ub : dev.rho = 1 ∨
      (1 - dev.rho) * dev.sMax < dev.dt * dev.etaCharge * dev.pChargeMax)
    (hreach_lb : dev.rho = 1 ∨
      -(1 - dev.rho) * dev.sMin < (dev.dt / dev.etaDischarge) * dev.pDischargeMax) :
    IsForecastHorizon dev H T hHT priceHat ↔
      ∃ xLow ∈ minEndOptSet dev T priceHat, ∃ xHigh ∈ maxEndOptSet dev T priceHat,
        xLow.state ⟨H, Nat.lt_succ_of_le hHT⟩ = xHigh.state ⟨H, Nat.lt_succ_of_le hHT⟩ :=
  ⟨theorem1_converse hdev hHT hreach_ub hreach_lb, theorem1_sufficiency hdev hHT hprice⟩

end Papers.arxiv_2411_17463
