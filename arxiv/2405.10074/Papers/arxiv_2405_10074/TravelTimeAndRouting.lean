module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Schmidt, Anita Schöbel, "Planning and
   Optimizing Transit Lines", arXiv:2405.10074, https://arxiv.org/abs/2405.10074v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2405_10074.AggregationAndCapacity
public import Papers.arxiv_2405_10074.CostAndFrequencies
public import Papers.arxiv_2405_10074.Defs
public import TauCeti.Combinatorics.Network.Excess

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Travel-Time Estimation, Passenger Routing, and Mode Choice (`arXiv:2405.10074`, Sections 3.3–3.5)

This module formalizes Sections 3.3, 3.4, and 3.5 of Schmidt and Schöbel, *Planning and Optimizing
Transit Lines* (`arXiv:2405.10074`) under standard Lean axioms:

- **Travel-time estimation (Section 3.3)**:
  - Frequency-based expected transfer/adaption time `expectedTransferTime` (`T / (2 * f)`) and its
    binary indicator linearization `indicatorTransferTime`.
  - Exact equivalence `expectedTransferTime_eq_indicatorTransferTime` when one positive frequency in
    `Φ` (`0 ∉ Φ`) is selected (`∑ φ ∈ Φ, z φ = 1`).
  - Comparison against irregular un-synchronized departure waiting time
    `irregularExpectedWait` (`T / (k + 1)`): weak inequality
    `expectedTransferTime_le_irregularExpectedWait` for `k ≥ 1` and strict improvement
    `expectedTransferTime_lt_irregularExpectedWait` for `k ≥ 2`.
  - Low-frequency 5-minute threshold characterization `expectedTransferTime_60_ge_five_iff`
    (`5 ≤ 60 / (2 * k) ↔ k ≤ 6` for `k > 0`).
- **Multi-commodity network flows and route choice (Section 3.4)**:
  - Single-commodity OD flow conservation `IsODFlow` via `TauCeti.excessAt` and zero total excess
    `sum_excessAt_eq_zero_of_isODFlow`.
  - Walk-to-flow construction `walkFlow`, nonnegativity `walkFlow_nonneg`, OD flow conservation
    `walkFlow_isODFlow`, and exact path-indicator formula `walkFlow_isPath_apply`.
  - Multi-commodity flow aggregation `multiCommodityArcFlow` and total excess theorem
    `multiCommodity_totalExcess` via `TauCeti.excessHom`, plus path-combination OD flows
    `pathCombinationFlow`.
  - Uncapacitated bilevel-to-single-level equivalence (`uncapacitated_socialOptimum_isUserOptimal`,
    `uncapacitated_bilevel_eq_singleLevel`) and headway-based common-lines strategy optimization
    (`commonLineProb`, `sum_commonLineProb_eq_one`, `commonLineExpectedTravelTime`,
    `commonLineExpectedTravelTime_insert_lt_iff`).
  - Bilevel shortest-path vs. system-optimum capacity paradox (`ParadoxArc`, `paradoxPTN`,
    `paradoxLinePool`): proving that a planner-assigned split CGN routing is feasible
    (`paradox_split_line_feasible`), whereas routing all passengers along the unique shortest path
    violates line capacity (`paradox_shortest_path_line_infeasible`,
    `paradox_any_shortest_cgnRoute_infeasible`).
- **Mode choice (Section 3.5)**:
  - All-or-nothing transit coverage `allOrNothingTransitCoverage` and antitonicity
    `allOrNothingTransitCoverage_anti` in transit travel time.
  - Multinomial/binary logit transit share `logitTransitShare` with positivity, upper bound `< 1`,
    and complementary share identity `logitTransitShare β tTransit tAlt + ... = 1`.

## Main declarations

- `Papers.arxiv_2405_10074.expectedTransferTime`,
  `Papers.arxiv_2405_10074.indicatorTransferTime`,
  `Papers.arxiv_2405_10074.expectedTransferTime_eq_indicatorTransferTime`,
  `Papers.arxiv_2405_10074.irregularExpectedWait`,
  `Papers.arxiv_2405_10074.expectedTransferTime_le_irregularExpectedWait`,
  `Papers.arxiv_2405_10074.expectedTransferTime_lt_irregularExpectedWait`,
  `Papers.arxiv_2405_10074.expectedTransferTime_60_ge_five_iff`
- `Papers.arxiv_2405_10074.IsODFlow`,
  `Papers.arxiv_2405_10074.sum_excessAt_eq_zero_of_isODFlow`,
  `Papers.arxiv_2405_10074.walkFlow`,
  `Papers.arxiv_2405_10074.walkFlow_nonneg`,
  `Papers.arxiv_2405_10074.walkFlow_isODFlow`,
  `Papers.arxiv_2405_10074.walkFlow_isPath_apply`,
  `Papers.arxiv_2405_10074.multiCommodityArcFlow`,
  `Papers.arxiv_2405_10074.multiCommodity_totalExcess`,
  `Papers.arxiv_2405_10074.socialRouteCost`,
  `Papers.arxiv_2405_10074.uncapacitated_socialOptimum_isUserOptimal`,
  `Papers.arxiv_2405_10074.uncapacitated_bilevel_eq_singleLevel`,
  `Papers.arxiv_2405_10074.commonLineProb`,
  `Papers.arxiv_2405_10074.sum_commonLineProb_eq_one`,
  `Papers.arxiv_2405_10074.commonLineExpectedTravelTime`,
  `Papers.arxiv_2405_10074.commonLineExpectedTravelTime_insert_lt_iff`
- `Papers.arxiv_2405_10074.ParadoxArc`,
  `Papers.arxiv_2405_10074.paradox_split_line_feasible`,
  `Papers.arxiv_2405_10074.paradox_shortest_path_line_infeasible`,
  `Papers.arxiv_2405_10074.paradox_any_shortest_cgnRoute_infeasible`
- `Papers.arxiv_2405_10074.allOrNothingTransitCoverage`,
  `Papers.arxiv_2405_10074.allOrNothingTransitCoverage_anti`,
  `Papers.arxiv_2405_10074.logitTransitShare`

## Source correspondence

- `transit.tex`:
  - Section 3.3 (`\label{sec-traveltime}`, equation `\eqref{transfertime}`)
  - Section 3.4 (`\label{sec-demand}`, equation `\eqref{eq-ptnflow}`)
  - Section 3.5

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_10074

open Finset

universe u v w

/-! ### Section 3.3: Estimating passengers' travel time -/

section TravelTimeEstimation

/-- Average expected transfer or adaption time `T / (2 * f)` for a regular transit line with
frequency `f` in a planning period of duration `T` (`\eqref{transfertime}`). -/
noncomputable def expectedTransferTime (T : ℝ) (f : ℕ) : ℝ :=
  T / (2 * (f : ℝ))

theorem expectedTransferTime_def (T : ℝ) (f : ℕ) :
    expectedTransferTime T f = T / (2 * (f : ℝ)) :=
  rfl

/-- Average expected transfer or adaption time is nonnegative when `0 ≤ T` and `0 < f`. -/
theorem expectedTransferTime_nonneg {T : ℝ} (hT : 0 ≤ T) {f : ℕ} (hf : 0 < f) :
    0 ≤ expectedTransferTime T f := by
  rw [expectedTransferTime_def]
  positivity

/-- Average expected transfer or adaption time is strictly positive when `0 < T` and `0 < f`. -/
theorem expectedTransferTime_pos {T : ℝ} (hT : 0 < T) {f : ℕ} (hf : 0 < f) :
    0 < expectedTransferTime T f := by
  rw [expectedTransferTime_def]
  positivity

/-- Binary frequency-indicator linearization `∑ φ ∈ Φ, (T / (2 * φ)) * z φ` of expected transfer
or adaption time over candidate frequencies `Φ`. -/
noncomputable def indicatorTransferTime (T : ℝ) (Φ : Finset ℕ) (z : ℕ → ℕ) : ℝ :=
  ∑ φ ∈ Φ, (T / (2 * (φ : ℝ))) * (z φ : ℝ)

theorem indicatorTransferTime_def (T : ℝ) (Φ : Finset ℕ) (z : ℕ → ℕ) :
    indicatorTransferTime T Φ z = ∑ φ ∈ Φ, (T / (2 * (φ : ℝ))) * (z φ : ℝ) :=
  rfl

private theorem exists_active_of_binary_sum_eq_one {Φ : Finset ℕ} {z : ℕ → ℕ}
    (hz : ∀ φ ∈ Φ, z φ = 0 ∨ z φ = 1) (hsum : ∑ φ ∈ Φ, z φ = 1) :
    ∃ φ₀ ∈ Φ, z φ₀ = 1 ∧ ∀ φ ∈ Φ.erase φ₀, z φ = 0 := by
  have hne0 : ¬ ∀ φ ∈ Φ, z φ = 0 := by
    intro hall0
    have hzero : ∑ φ ∈ Φ, z φ = 0 := Finset.sum_eq_zero fun φ hφ ↦ hall0 φ hφ
    omega
  push Not at hne0
  rcases hne0 with ⟨φ₀, hφ₀, hzne⟩
  have hz1 : z φ₀ = 1 := (hz φ₀ hφ₀).resolve_left hzne
  have herase : ∑ φ ∈ Φ.erase φ₀, z φ = 0 := by
    have hsplit := Finset.add_sum_erase Φ z hφ₀
    omega
  exact ⟨φ₀, hφ₀, hz1, fun φ hφ ↦ (Finset.sum_eq_zero_iff.mp herase) φ hφ⟩

/-- Equivalence between frequency-based expected transfer time `T / (2 * f)` and its binary
indicator representation `∑ φ ∈ Φ, (T / (2 * φ)) * z φ` when exactly one positive frequency in
`Φ` (`0 ∉ Φ`) is selected. Also certifies `0 < f`. -/
theorem expectedTransferTime_eq_indicatorTransferTime (T : ℝ) {Φ : Finset ℕ} {z : ℕ → ℕ}
    {f : ℕ} (hz : ∀ φ ∈ Φ, z φ = 0 ∨ z φ = 1) (hsum : ∑ φ ∈ Φ, z φ = 1)
    (h0 : 0 ∉ Φ) (hf : f = ∑ φ ∈ Φ, φ * z φ) :
    expectedTransferTime T f = indicatorTransferTime T Φ z ∧ 0 < f := by
  obtain ⟨φ₀, hφ₀, hz1, hrest⟩ := exists_active_of_binary_sum_eq_one hz hsum
  have hf_eq : f = φ₀ := by
    rw [hf, ← Finset.add_sum_erase Φ (fun φ ↦ φ * z φ) hφ₀]
    have hzero : ∑ φ ∈ Φ.erase φ₀, φ * z φ = 0 :=
      Finset.sum_eq_zero fun φ hφ ↦ by simp [hrest φ hφ]
    rw [hz1, mul_one, hzero, add_zero]
  have hpos : 0 < f := by
    rw [hf_eq]
    exact Nat.pos_of_ne_zero fun hzero ↦ h0 (hzero ▸ hφ₀)
  refine ⟨?_, hpos⟩
  rw [expectedTransferTime_def, indicatorTransferTime_def, hf_eq,
    ← Finset.add_sum_erase Φ (fun φ ↦ (T / (2 * (φ : ℝ))) * (z φ : ℝ)) hφ₀]
  have hzeroR : ∑ φ ∈ Φ.erase φ₀, (T / (2 * (φ : ℝ))) * (z φ : ℝ) = 0 :=
    Finset.sum_eq_zero fun φ hφ ↦ by simp [hrest φ hφ]
  rw [hz1, Nat.cast_one, mul_one, hzeroR, add_zero]

/-- Specialization of `expectedTransferTime_eq_indicatorTransferTime` to a binary frequency
configuration `IsBinaryFrequencyConfig Φ z` from `CostAndFrequencies`. -/
theorem expectedTransferTime_freqFromBinaryConfig {L : Type w} (T : ℝ) {Φ : Finset ℕ}
    {z : L → ℕ → ℕ} (hz : IsBinaryFrequencyConfig Φ z) (h0 : 0 ∉ Φ) (l : L)
    (hsum : ∑ φ ∈ Φ, z l φ = 1) :
    expectedTransferTime T (freqFromBinaryConfig Φ z l) = indicatorTransferTime T Φ (z l) ∧
      0 < freqFromBinaryConfig Φ z l :=
  expectedTransferTime_eq_indicatorTransferTime T (hz l).1 hsum h0 rfl

/-- Expected adaption or waiting time `T / (k + 1)` for `k` periodically scheduled but
un-synchronized (irregular) departures in a period `T`. -/
noncomputable def irregularExpectedWait (T : ℝ) (k : ℕ) : ℝ :=
  T / ((k : ℝ) + 1)

theorem irregularExpectedWait_def (T : ℝ) (k : ℕ) :
    irregularExpectedWait T k = T / ((k : ℝ) + 1) :=
  rfl

/-- For any positive frequency `k > 0` and nonnegative period `0 ≤ T`, the regular headway transfer
estimate `T / (2 * k)` is at most the irregular expected wait `T / (k + 1)` (with equality at
`k = 1`). -/
theorem expectedTransferTime_le_irregularExpectedWait {T : ℝ} (hT : 0 ≤ T)
    {k : ℕ} (hk : 0 < k) :
    expectedTransferTime T k ≤ irregularExpectedWait T k := by
  rw [expectedTransferTime_def, irregularExpectedWait_def]
  refine div_le_div_of_nonneg_left hT (by positivity) ?_
  exact_mod_cast (by omega : k + 1 ≤ 2 * k)

/-- For `k ≥ 2` departures and positive period `0 < T`, regular headway synchronization strictly
reduces expected waiting time compared to irregular departures: `T / (2 * k) < T / (k + 1)`. -/
theorem expectedTransferTime_lt_irregularExpectedWait {T : ℝ} (hT : 0 < T)
    {k : ℕ} (hk : 2 ≤ k) :
    expectedTransferTime T k < irregularExpectedWait T k := by
  rw [expectedTransferTime_def, irregularExpectedWait_def]
  refine div_lt_div_of_pos_left hT (by positivity) ?_
  exact_mod_cast (by omega : k + 1 < 2 * k)

/-- Low-frequency 5-minute threshold in an hourly period (`T = 60`): for `k > 0`, the unadjusted
transfer time `60 / (2 * k)` is at least `5` minutes if and only if `k ≤ 6` (whereas frequencies
above `6` per hour yield `< 5` minutes). -/
theorem expectedTransferTime_60_ge_five_iff {k : ℕ} (hk : 0 < k) :
    5 ≤ expectedTransferTime 60 k ↔ k ≤ 6 := by
  rw [expectedTransferTime_def, le_div_iff₀ (by positivity)]
  constructor <;> intro h
  · have hnat : 5 * (2 * k) ≤ 60 := by exact_mod_cast h
    omega
  · have hnat : 5 * (2 * k) ≤ 60 := by omega
    exact_mod_cast hnat

end TravelTimeEstimation

/-! ### Section 3.4: Modeling passengers' route choice -/

section PassengerRouting

variable {V : Type u} {Arc : V → V → Type v}

/-- Single-commodity OD flow conservation (`\eqref{eq-ptnflow}`): `x` is a nonnegative arc
assignment whose net excess at every vertex `v` is `q` at the destination `t`, `-q` at the origin
`s` (canceling to `0` when `s = t`), and `0` at all intermediate vertices. -/
def IsODFlow [Fintype V] [∀ u v, Fintype (Arc u v)]
    (x : TauCeti.Assignment Arc ℝ) (s t : V) (q : ℝ) : Prop := by
  classical
  exact (∀ u v (e : Arc u v), 0 ≤ x e) ∧
    ∀ v, TauCeti.excessAt x v = (if v = t then q else 0) - (if v = s then q else 0)

theorem isODFlow_iff [Fintype V] [DecidableEq V] [∀ u v, Fintype (Arc u v)]
    (x : TauCeti.Assignment Arc ℝ) (s t : V) (q : ℝ) :
    IsODFlow x s t q ↔
      (∀ u v (e : Arc u v), 0 ≤ x e) ∧
        ∀ v, TauCeti.excessAt x v = (if v = t then q else 0) - (if v = s then q else 0) := by
  classical
  simp only [IsODFlow]
  refine and_congr Iff.rfl ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · convert h v
  · convert h v

theorem isODFlow_nonneg [Fintype V] [∀ u v, Fintype (Arc u v)]
    {x : TauCeti.Assignment Arc ℝ} {s t : V} {q : ℝ} (hx : IsODFlow x s t q) :
    ∀ u v (e : Arc u v), 0 ≤ x e := by
  classical
  exact hx.1

theorem isODFlow_excessAt [Fintype V] [DecidableEq V] [∀ u v, Fintype (Arc u v)]
    {x : TauCeti.Assignment Arc ℝ} {s t : V} {q : ℝ} (hx : IsODFlow x s t q) (v : V) :
    TauCeti.excessAt x v = (if v = t then q else 0) - (if v = s then q else 0) := by
  classical
  convert hx.2 v

/-- Global flow conservation across all vertices for any OD flow `x`: the sum of vertex excesses
vanishes (`∑ v, excessAt x v = 0`). -/
theorem sum_excessAt_eq_zero_of_isODFlow [Fintype V] [∀ u v, Fintype (Arc u v)]
    {x : TauCeti.Assignment Arc ℝ} {s t : V} {q : ℝ} (hx : IsODFlow x s t q) :
    ∑ v, TauCeti.excessAt x v = 0 := by
  classical
  have hcons : ∑ v, TauCeti.excessAt x v =
      ∑ v, ((if v = t then q else 0) - (if v = s then q else 0)) :=
    Finset.sum_congr rfl fun v _ ↦ hx.2 v
  calc
    ∑ v, TauCeti.excessAt x v
        = ∑ v, ((if v = t then q else 0) - (if v = s then q else 0)) := hcons
    _ = ∑ v, TauCeti.excessAt x v := hcons.symm
    _ = 0 := TauCeti.sum_excessAt x

/-- Arc assignment induced by sending `q` units of flow along every arrow traversed by a directed
walk `p` from `s` to `t`. -/
noncomputable def walkFlow [DecidableEq V] [∀ u v, DecidableEq (Arc u v)]
    {s : V} : ∀ {t : V}, TauCeti.ArrowWalk Arc s t → ℝ → TauCeti.Assignment Arc ℝ
  | _, @Quiver.Path.nil _ .(_) _, _ => 0
  | _, @Quiver.Path.cons _ .(_) _ _ _ p' e, q =>
      walkFlow p' q + TauCeti.Assignment.single e q

@[simp]
theorem walkFlow_nil [DecidableEq V] [∀ u v, DecidableEq (Arc u v)]
    (s : V) (q : ℝ) :
    walkFlow (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk Arc s s) q = 0 :=
  rfl

@[simp]
theorem walkFlow_cons [DecidableEq V] [∀ u v, DecidableEq (Arc u v)]
    {s y t : V} (p : TauCeti.ArrowWalk Arc s y) (e : Arc y t) (q : ℝ) :
    walkFlow (p.cons e) q = walkFlow p q + TauCeti.Assignment.single e q :=
  rfl

/-- Sending nonnegative flow `0 ≤ q` along a directed walk produces a nonnegative arc assignment. -/
theorem walkFlow_nonneg [DecidableEq V] [∀ u v, DecidableEq (Arc u v)]
    {s t : V} (p : TauCeti.ArrowWalk Arc s t) {q : ℝ} (hq : 0 ≤ q)
    {u v : V} (e : Arc u v) :
    0 ≤ walkFlow p q e := by
  induction p with
  | nil =>
    change 0 ≤ walkFlow (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk Arc s s) q e
    rw [walkFlow_nil]
    exact le_rfl
  | @cons y z p' e' ih =>
    let qWalk : TauCeti.ArrowWalk Arc s y := p'
    change 0 ≤ walkFlow (qWalk.cons e') q e
    rw [walkFlow_cons]
    change 0 ≤ walkFlow qWalk q e + TauCeti.Assignment.single e' q e
    rw [TauCeti.Assignment.single_apply]
    refine add_nonneg ih ?_
    split_ifs <;> linarith

/-- Sending nonnegative flow `0 ≤ q` along any directed walk `p` from `s` to `t` yields a valid
single-commodity OD flow `IsODFlow (walkFlow p q) s t q`. -/
theorem walkFlow_isODFlow [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Arc u v)] [∀ u v, DecidableEq (Arc u v)]
    {s t : V} (p : TauCeti.ArrowWalk Arc s t) {q : ℝ} (hq : 0 ≤ q) :
    IsODFlow (walkFlow p q) s t q := by
  rw [isODFlow_iff]
  refine ⟨fun u v e ↦ walkFlow_nonneg p hq e, fun v ↦ ?_⟩
  induction p with
  | nil =>
    change TauCeti.excessAt (walkFlow (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk Arc s s) q) v =
      (if v = s then q else 0) - (if v = s then q else 0)
    rw [walkFlow_nil, TauCeti.excessAt_zero, sub_self]
  | @cons y z p' e' ih =>
    let qWalk : TauCeti.ArrowWalk Arc s y := p'
    change TauCeti.excessAt (walkFlow (qWalk.cons e') q) v =
      (if v = z then q else 0) - (if v = s then q else 0)
    rw [walkFlow_cons, TauCeti.excessAt_add, ih, TauCeti.excessAt_single]
    ring

private theorem walkFlow_apply_of_nodup [DecidableEq V] [∀ u v, DecidableEq (Arc u v)]
    {s t : V} (p : TauCeti.ArrowWalk Arc s t) (hnodup : p.arrows.Nodup) (q : ℝ)
    {u v : V} (e : Arc u v) :
    walkFlow p q e = if (⟨u, v, e⟩ : PTNArc Arc) ∈ p.arrows then q else 0 := by
  induction p with
  | nil =>
    change walkFlow (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk Arc s s) q e =
      if (⟨u, v, e⟩ : PTNArc Arc) ∈
        (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk Arc s s).arrows then q else 0
    simp [walkFlow_nil]
  | @cons y z p' e' ih =>
    let qWalk : TauCeti.ArrowWalk Arc s y := p'
    have hcons_arrows : (qWalk.cons e').arrows = qWalk.arrows ++ [⟨y, z, e'⟩] :=
      TauCeti.ArrowWalk.arrows_cons qWalk e'
    have hnodup' : (qWalk.arrows ++ [(⟨y, z, e'⟩ : PTNArc Arc)]).Nodup := by
      simpa [hcons_arrows] using hnodup
    have hnotMem : (⟨y, z, e'⟩ : PTNArc Arc) ∉ qWalk.arrows := by
      intro hmem
      have hdisj := (List.nodup_append.mp hnodup').2.2
      exact hdisj ⟨y, z, e'⟩ hmem ⟨y, z, e'⟩ (List.mem_singleton_self _) rfl
    have ih' : walkFlow qWalk q e =
        if (⟨u, v, e⟩ : PTNArc Arc) ∈ qWalk.arrows then q else 0 :=
      ih (List.Nodup.of_append_left hnodup')
    change walkFlow (qWalk.cons e') q e =
      if (⟨u, v, e⟩ : PTNArc Arc) ∈ (qWalk.cons e').arrows then q else 0
    rw [walkFlow_cons]
    change walkFlow qWalk q e + TauCeti.Assignment.single e' q e =
      if (⟨u, v, e⟩ : PTNArc Arc) ∈ (qWalk.cons e').arrows then q else 0
    rw [ih', TauCeti.Assignment.single_apply, hcons_arrows]
    by_cases heq : (⟨u, v, e⟩ : PTNArc Arc) = ⟨y, z, e'⟩
    · rw [heq]
      simp only [hnotMem, ↓reduceIte, List.mem_append, List.mem_singleton, or_true, zero_add]
    · simp only [heq, ↓reduceIte, List.mem_append, List.mem_singleton, or_false, add_zero]

/-- On a vertex-simple path `p` (`p.IsPath`), `walkFlow p q` places flow `q` on every link
traversed by `p` and `0` on every other link. -/
theorem walkFlow_isPath_apply [DecidableEq V] [∀ u v, DecidableEq (Arc u v)]
    {s t : V} {p : TauCeti.ArrowWalk Arc s t} (hp : p.IsPath) (q : ℝ)
    {u v : V} (e : Arc u v) :
    walkFlow p q e = if (⟨u, v, e⟩ : PTNArc Arc) ∈ p.arrows then q else 0 :=
  walkFlow_apply_of_nodup p (TauCeti.ArrowWalk.IsPath.nodup_arrows hp) q e

/-- Total multi-commodity arc flow `∑ (s, t) ∈ OD, x^{s, t}_a` aggregating single-commodity OD
flows across all active OD pairs. -/
noncomputable def multiCommodityArcFlow [Fintype V]
    (x : V → V → TauCeti.Assignment Arc ℝ) (od : ODMatrix V ℝ) :
    TauCeti.Assignment Arc ℝ :=
  fun _ _ e ↦ ∑ p ∈ od.activePairs, x p.1 p.2 e

@[simp]
theorem multiCommodityArcFlow_apply [Fintype V]
    (x : V → V → TauCeti.Assignment Arc ℝ) (od : ODMatrix V ℝ)
    {u v : V} (e : Arc u v) :
    multiCommodityArcFlow x od e = ∑ p ∈ od.activePairs, x p.1 p.2 e :=
  rfl

/-- Nonnegativity of the aggregated multi-commodity flow when each active OD commodity is a valid
OD flow. -/
theorem multiCommodityArcFlow_nonneg [Fintype V] [∀ u v, Fintype (Arc u v)]
    {x : V → V → TauCeti.Assignment Arc ℝ} {od : ODMatrix V ℝ}
    (hx : ∀ p ∈ od.activePairs, IsODFlow (x p.1 p.2) p.1 p.2 (od.demand p.1 p.2))
    {u v : V} (e : Arc u v) :
    0 ≤ multiCommodityArcFlow x od e := by
  rw [multiCommodityArcFlow_apply]
  exact Finset.sum_nonneg fun p hp ↦ isODFlow_nonneg (hx p hp) u v e

private theorem sum_assignment_apply {ι : Type*}
    (s : Finset ι) (f : ι → TauCeti.Assignment Arc ℝ) {u v : V} (e : Arc u v) :
    (∑ i ∈ s, f i) e = ∑ i ∈ s, f i e := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change f i e + (∑ j ∈ s, f j) e = f i e + ∑ j ∈ s, f j e
    rw [ih]

/-- Total net excess of the aggregated multi-commodity flow at any station `v`: equals the sum of
destination inflows minus origin outflows across all active OD pairs. -/
theorem multiCommodity_totalExcess [Fintype V] [DecidableEq V] [∀ u v, Fintype (Arc u v)]
    {x : V → V → TauCeti.Assignment Arc ℝ} {od : ODMatrix V ℝ}
    (hx : ∀ p ∈ od.activePairs, IsODFlow (x p.1 p.2) p.1 p.2 (od.demand p.1 p.2))
    (v : V) :
    TauCeti.excessAt (multiCommodityArcFlow x od) v =
      ∑ p ∈ od.activePairs,
        ((if v = p.2 then od.demand p.1 p.2 else 0) -
         (if v = p.1 then od.demand p.1 p.2 else 0)) := by
  have hflow : multiCommodityArcFlow x od = ∑ p ∈ od.activePairs, x p.1 p.2 := by
    funext u v e
    exact (sum_assignment_apply od.activePairs (fun p : V × V ↦ x p.1 p.2) e).symm
  rw [hflow, ← TauCeti.excessHom_apply, map_sum]
  have hsum_apply :
      (∑ p ∈ od.activePairs, TauCeti.excessHom Arc ℝ (x p.1 p.2)) v =
        ∑ p ∈ od.activePairs, TauCeti.excessHom Arc ℝ (x p.1 p.2) v :=
    Finset.sum_apply v od.activePairs (fun p ↦ TauCeti.excessHom Arc ℝ (x p.1 p.2))
  rw [hsum_apply]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [TauCeti.excessHom_apply]
  exact isODFlow_excessAt (hx p hp) v

/-- Path-based passenger flow assignment (Section 3.4, node 2.1.2): distributing OD demand `q`
across a finite candidate path set `{walk i : i ∈ univ}` with path flow weights `w i` yields an
arc assignment `∑ i, walkFlow (walk i) (w i)`. -/
noncomputable def pathCombinationFlow [DecidableEq V] [∀ u v, DecidableEq (Arc u v)]
    {P : Type*} [Fintype P] {s t : V}
    (walk : P → TauCeti.ArrowWalk Arc s t) (w : P → ℝ) :
    TauCeti.Assignment Arc ℝ :=
  fun _ _ e ↦ ∑ i : P, walkFlow (walk i) (w i) e

/-- A convex/nonnegative combination of candidate path flows with `∑ i, w i = q` induces a valid
single-commodity OD flow of total volume `q`. -/
theorem pathCombinationFlow_isODFlow [Fintype V] [DecidableEq V]
    [∀ u v, Fintype (Arc u v)] [∀ u v, DecidableEq (Arc u v)]
    {P : Type*} [Fintype P] {s t : V}
    (walk : P → TauCeti.ArrowWalk Arc s t) {w : P → ℝ} (hw : ∀ i, 0 ≤ w i)
    {q : ℝ} (hsum : ∑ i : P, w i = q) :
    IsODFlow (pathCombinationFlow walk w) s t q := by
  rw [isODFlow_iff]
  refine ⟨fun u v e ↦ Finset.sum_nonneg fun i _ ↦ walkFlow_nonneg (walk i) (hw i) e, fun v ↦ ?_⟩
  have hflow : pathCombinationFlow walk w = ∑ i : P, walkFlow (walk i) (w i) := by
    funext u v e
    exact (sum_assignment_apply Finset.univ (fun i ↦ walkFlow (walk i) (w i)) e).symm
  rw [hflow, ← TauCeti.excessHom_apply, map_sum,
    Finset.sum_apply v Finset.univ (fun i ↦ TauCeti.excessHom Arc ℝ (walkFlow (walk i) (w i)))]
  have hterm :
      ∑ i : P, TauCeti.excessHom Arc ℝ (walkFlow (walk i) (w i)) v =
        ∑ i : P, ((if v = t then w i else 0) - (if v = s then w i else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.excessHom_apply]
    exact isODFlow_excessAt (walkFlow_isODFlow (walk i) (hw i)) v
  rw [hterm, Finset.sum_sub_distrib]
  by_cases hvt : v = t <;> by_cases hvs : v = s <;> simp [hvt, hvs, hsum]

/-! ### Bilevel Shortest-Path vs. System-Optimum Capacity Paradox (Section 3.4, lines 1090–1095) -/

/-- Directed links of the 3-station paradox network (`Fin 3`): direct link `0 → 2` (weight `1`)
and two-hop alternative `0 → 1 → 2` (weights `2 + 2 = 4`). -/
inductive ParadoxArc : Fin 3 → Fin 3 → Type
  | arc02 : ParadoxArc 0 2
  | arc01 : ParadoxArc 0 1
  | arc12 : ParadoxArc 1 2
  deriving DecidableEq

/-- Finite enumeration of `ParadoxArc u v` for each pair of stations `u, v : Fin 3`. -/
instance instFintypeParadoxArc (u v : Fin 3) : Fintype (ParadoxArc u v) :=
  match u, v with
  | 0, 2 => ⟨{.arc02}, fun e ↦ by cases e; exact Finset.mem_singleton_self _⟩
  | 0, 1 => ⟨{.arc01}, fun e ↦ by cases e; exact Finset.mem_singleton_self _⟩
  | 1, 2 => ⟨{.arc12}, fun e ↦ by cases e; exact Finset.mem_singleton_self _⟩
  | 0, 0 => ⟨∅, fun e ↦ by cases e⟩
  | 1, 0 => ⟨∅, fun e ↦ by cases e⟩
  | 1, 1 => ⟨∅, fun e ↦ by cases e⟩
  | 2, 0 => ⟨∅, fun e ↦ by cases e⟩
  | 2, 1 => ⟨∅, fun e ↦ by cases e⟩
  | 2, 2 => ⟨∅, fun e ↦ by cases e⟩

/-- Direct link `0 → 2` of weight `1` in the paradox network. -/
def paradoxArc02 : PTNArc ParadoxArc := ⟨0, 2, .arc02⟩

/-- First link `0 → 1` of weight `2` on the two-hop path in the paradox network. -/
def paradoxArc01 : PTNArc ParadoxArc := ⟨0, 1, .arc01⟩

/-- Second link `1 → 2` of weight `2` on the two-hop path in the paradox network. -/
def paradoxArc12 : PTNArc ParadoxArc := ⟨1, 2, .arc12⟩

/-- Public transportation network on `Fin 3` with direct travel time `1` on `0 → 2` and two-hop
travel time `2 + 2 = 4` on `0 → 1 → 2`. -/
def paradoxPTN : PublicTransportNetwork (Fin 3) ParadoxArc where
  linkWeight
    | _, _, .arc02 => 1
    | _, _, .arc01 => 2
    | _, _, .arc12 => 2

/-- Every link in `paradoxPTN` has strictly positive travel time. -/
theorem paradoxPTN_posWeights : paradoxPTN.PosWeights := by
  intro u v e
  cases e <;> simp [paradoxPTN]

/-- Candidate line pool `{l_fast, l_slow}` on `Fin 3`:
- `0` (`l_fast`): direct line `0 → 2` (length `1`),
- `1` (`l_slow`): two-hop line `0 → 1 → 2` (length `4`). -/
def paradoxLinePool : LinePool (Fin 3) ParadoxArc (Fin 2) where
  line
    | 0 =>
      { origin := 0
        destination := 2
        walk := (TauCeti.ArrowWalk.nil 0).cons .arc02 }
    | 1 =>
      { origin := 0
        destination := 2
        walk := ((TauCeti.ArrowWalk.nil 0).cons .arc01).cons .arc12 }

/-- Every candidate line in `paradoxLinePool` is vertex-simple. -/
theorem paradoxLinePool_isSimple : paradoxLinePool.IsSimple := by
  intro l
  fin_cases l <;>
    simp [TransitLine.isSimple_def, TauCeti.ArrowWalk.isPath_def, paradoxLinePool]

/-- Total travel time of the fast direct line `paradoxLinePool.line 0` equals `1`. -/
theorem paradoxLine_fast_length : (paradoxLinePool.line 0).length paradoxPTN = 1 := by
  simp [TransitLine.length_def, paradoxLinePool, paradoxPTN]

/-- Total travel time of the slower two-hop line `paradoxLinePool.line 1` equals `4`. -/
theorem paradoxLine_slow_length : (paradoxLinePool.line 1).length paradoxPTN = 4 := by
  simp [TransitLine.length_def, paradoxLinePool, paradoxPTN]
  norm_num

/-- Vehicle capacities in the paradox network: `l_fast` (`0`) has capacity `10`, while `l_slow`
(`1`) has capacity `20`. -/
def paradoxCap : Fin 2 → ℝ
  | 0 => 10
  | 1 => 20

/-- Unit line frequencies `f = (1, 1)` in the paradox network. -/
def paradoxFreq : Fin 2 → ℕ
  | _ => 1

/-- Total OD demand of `15` passengers from station `0` to station `2`. -/
def paradoxOD : ODMatrix (Fin 3) ℝ where
  demand
    | 0, 2 => 15
    | _, _ => 0

/-- Planner-assigned split OD demand: `10` passengers on `l_fast` (group `0`) and `5` passengers
on `l_slow` (group `1`). -/
def paradoxSplitOD : Fin 2 → ODMatrix (Fin 3) ℝ
  | 0 =>
    { demand
        | 0, 2 => 10
        | _, _ => 0 }
  | 1 =>
    { demand
        | 0, 2 => 5
        | _, _ => 0 }

/-- Split OD demands in `paradoxSplitOD` sum entrywise to `paradoxOD`. -/
theorem paradoxSplitOD_sum (s t : Fin 3) :
    (paradoxSplitOD 0).demand s t + (paradoxSplitOD 1).demand s t = paradoxOD.demand s t := by
  fin_cases s <;> fin_cases t <;> simp [paradoxSplitOD, paradoxOD]
  norm_num

/-- Active OD pairs of `paradoxOD` equal the singleton `{(0, 2)}`. -/
theorem paradoxOD_activePairs_eq : paradoxOD.activePairs = {(0, 2)} := by
  ext ⟨s, t⟩
  rw [ODMatrix.mem_activePairs_iff, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases s <;> fin_cases t <;> simp [paradoxOD]

/-- Active OD pairs of `paradoxSplitOD i` equal the singleton `{(0, 2)}`. -/
theorem paradoxSplitOD_activePairs_eq (i : Fin 2) :
    (paradoxSplitOD i).activePairs = {(0, 2)} := by
  ext ⟨s, t⟩
  rw [ODMatrix.mem_activePairs_iff, Finset.mem_singleton, Prod.mk.injEq]
  fin_cases i <;> fin_cases s <;> fin_cases t <;> simp [paradoxSplitOD]

private theorem sum_attach_singleton {α : Type*} {β : Type*} [AddCommMonoid β]
    {s : Finset α} {a : α} (hs : s = {a}) (g : {x : α // x ∈ s} → β) :
    ∑ x ∈ s.attach, g x = g ⟨a, hs ▸ Finset.mem_singleton_self a⟩ := by
  subst hs
  let a0 : {x : α // x ∈ ({a} : Finset α)} := ⟨a, Finset.mem_singleton_self a⟩
  exact Finset.sum_eq_single a0
    (fun ⟨x, hx⟩ _ hne ↦ by
      rw [Finset.mem_singleton] at hx
      subst hx
      exact absurd rfl hne)
    (fun h ↦ absurd (Finset.mem_attach ({a} : Finset α) a0) h)

theorem paradoxLine_containsStation (l : Fin 2) (v : Fin 3)
    (hv : v ∈ (paradoxLinePool.line l).walk.vertices) :
    (paradoxLinePool.line l).ContainsStation v :=
  (TransitLine.containsStation_def _ _).mpr hv

theorem paradoxLine_containsArc (l : Fin 2) (a : PTNArc ParadoxArc)
    (ha : a ∈ (paradoxLinePool.line l).walk.arrows) :
    (paradoxLinePool.line l).ContainsArc a :=
  (TransitLine.containsArc_def _ _).mpr ha

/-- CGN walk from `0` to `2` using the fast direct line `l_fast` (`0 : Fin 2`). -/
def paradoxFastCGNWalk :
    TauCeti.ArrowWalk (CGNArc paradoxLinePool) (.terminal 0) (.terminal 2) :=
  (((TauCeti.ArrowWalk.nil (.terminal 0)).cons
    (CGNArc.board 0 0 (paradoxLine_containsStation 0 0 (by simp [paradoxLinePool])))).cons
    (CGNArc.drive 0 .arc02
      (paradoxLine_containsArc 0 paradoxArc02 (by simp [paradoxLinePool, paradoxArc02])))).cons
    (CGNArc.alight 2 0 (paradoxLine_containsStation 0 2 (by simp [paradoxLinePool])))

/-- CGN walk from `0` to `2` using the slower two-hop line `l_slow` (`1 : Fin 2`). -/
def paradoxSlowCGNWalk :
    TauCeti.ArrowWalk (CGNArc paradoxLinePool) (.terminal 0) (.terminal 2) :=
  ((((TauCeti.ArrowWalk.nil (.terminal 0)).cons
    (CGNArc.board 0 1 (paradoxLine_containsStation 1 0 (by simp [paradoxLinePool])))).cons
    (CGNArc.drive 1 .arc01
      (paradoxLine_containsArc 1 paradoxArc01 (by simp [paradoxLinePool, paradoxArc01])))).cons
    (CGNArc.drive 1 .arc12
      (paradoxLine_containsArc 1 paradoxArc12 (by simp [paradoxLinePool, paradoxArc12])))).cons
    (CGNArc.alight 2 1 (paradoxLine_containsStation 1 2 (by simp [paradoxLinePool])))

@[simp]
theorem cgnDriveArcs_paradoxFastCGNWalk :
    cgnDriveArcs paradoxFastCGNWalk = [(paradoxArc02, 0)] :=
  rfl

@[simp]
theorem cgnDriveArcs_paradoxSlowCGNWalk :
    cgnDriveArcs paradoxSlowCGNWalk = [(paradoxArc01, 1), (paradoxArc12, 1)] :=
  rfl

/-- Planner-assigned split CGN routing: `10` passengers on `l_fast` and `5` on `l_slow`. -/
def paradoxSplitCGNRoute :
    ∀ i : Fin 2, ∀ s t : Fin 3, (s, t) ∈ (paradoxSplitOD i).activePairs →
      TauCeti.ArrowWalk (CGNArc paradoxLinePool) (.terminal s) (.terminal t)
  | 0, s, t, h => by
    rw [paradoxSplitOD_activePairs_eq 0, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact paradoxFastCGNWalk
  | 1, s, t, h => by
    rw [paradoxSplitOD_activePairs_eq 1, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact paradoxSlowCGNWalk

/-- Shortest-path user-equilibrium CGN routing assigning all `15` passengers of `(0, 2)` to the
unique shortest line `l_fast`. -/
def paradoxShortestCGNRoute (s t : Fin 3) (h : (s, t) ∈ paradoxOD.activePairs) :
    TauCeti.ArrowWalk (CGNArc paradoxLinePool) (.terminal s) (.terminal t) := by
  rw [paradoxOD_activePairs_eq, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact paradoxFastCGNWalk

/-- Planner-assigned split CGN routing (`10` on `l_fast`, `5` on `l_slow`) is line-capacity
feasible (`10 ≤ 1 * 10` on `l_fast` and `5 ≤ 1 * 20` on `l_slow`). -/
theorem paradox_split_line_feasible :
    IsSplitLineCapacityFeasible paradoxLinePool paradoxCap paradoxFreq
      paradoxSplitOD paradoxSplitCGNRoute := by
  intro ⟨x, y, e⟩ l
  rw [Fin.sum_univ_two, sum_attach_singleton (paradoxSplitOD_activePairs_eq 0),
    sum_attach_singleton (paradoxSplitOD_activePairs_eq 1)]
  cases e <;> fin_cases l
  all_goals
    simp [paradoxFreq, paradoxCap, paradoxSplitOD, paradoxSplitCGNRoute,
      paradoxArc02, paradoxArc01, paradoxArc12]
  all_goals norm_num

/-- Routing all `15` passengers along the unique shortest path `l_fast` violates line capacity
(`f_{l_fast} * Q_{l_fast} = 10 < 15`). -/
theorem paradox_shortest_path_line_infeasible :
    ¬ IsLineCapacityFeasible paradoxLinePool paradoxCap paradoxFreq
      paradoxOD paradoxShortestCGNRoute := by
  intro hFeas
  have hbound := hFeas paradoxArc02 0
  rw [sum_attach_singleton paradoxOD_activePairs_eq] at hbound
  simp [paradoxFreq, paradoxCap, paradoxOD, paradoxShortestCGNRoute] at hbound
  norm_num at hbound

private theorem paradoxWalk_target_zero :
    ∀ {s : Fin 3} (w : TauCeti.ArrowWalk ParadoxArc s 0),
      s = 0 ∧ HEq w (TauCeti.ArrowWalk.nil 0 : TauCeti.ArrowWalk ParadoxArc 0 0)
  | _, @Quiver.Path.nil _ .(_) _ => ⟨rfl, HEq.rfl⟩
  | _, @Quiver.Path.cons _ .(_) _ _ _ _ e => by cases e

private theorem paradoxWalk_target_one :
    ∀ {s : Fin 3} (w : TauCeti.ArrowWalk ParadoxArc s 1),
      (s = 1 ∧ HEq w (TauCeti.ArrowWalk.nil 1 : TauCeti.ArrowWalk ParadoxArc 1 1)) ∨
      (s = 0 ∧ HEq w ((TauCeti.ArrowWalk.nil 0).cons .arc01 :
        TauCeti.ArrowWalk ParadoxArc 0 1))
  | _, @Quiver.Path.nil _ .(_) _ => Or.inl ⟨rfl, HEq.rfl⟩
  | _, @Quiver.Path.cons _ .(_) _ _ _ w' e => by
      cases e with
      | arc01 =>
        obtain ⟨rfl, hw'⟩ := paradoxWalk_target_zero w'
        cases hw'
        exact Or.inr ⟨rfl, HEq.rfl⟩

private theorem paradoxWalk_zero_two (w : TauCeti.ArrowWalk ParadoxArc 0 2) :
    w = (TauCeti.ArrowWalk.nil 0).cons .arc02 ∨
    w = ((TauCeti.ArrowWalk.nil 0).cons .arc01).cons .arc12 := by
  cases w with
  | cons w' e =>
    cases e with
    | arc02 =>
      obtain ⟨_, hw'⟩ := paradoxWalk_target_zero w'
      cases hw'
      exact Or.inl rfl
    | arc12 =>
      rcases paradoxWalk_target_one w' with ⟨h, _⟩ | ⟨_, hw'⟩
      · exact absurd h (by decide)
      · cases hw'
        exact Or.inr rfl

/-- Uniqueness of the shortest PTN walk from `0` to `2` in `paradoxPTN`: any walk `w` has weight
`1` iff `w` is the single-hop walk `(nil 0).cons .arc02` (otherwise its weight is `4`). -/
theorem paradoxWalk_zero_two_length_eq_one_iff (w : TauCeti.ArrowWalk ParadoxArc 0 2) :
    (w.arrows.map fun a ↦ paradoxPTN.linkWeight a.2.2).sum = 1 ↔
      w = (TauCeti.ArrowWalk.nil 0).cons .arc02 := by
  rcases paradoxWalk_zero_two w with rfl | rfl
  · simp [paradoxPTN]
  · simp [paradoxPTN]
    norm_num

/-- Every CGN routing whose PTN projection on `(0, 2)` achieves the minimum PTN travel time `1`
must route all `15` passengers on `l_fast` and therefore violates line capacity. -/
theorem paradox_any_shortest_cgnRoute_infeasible
    (cgnRoute : ∀ s t : Fin 3, (s, t) ∈ paradoxOD.activePairs →
      TauCeti.ArrowWalk (CGNArc paradoxLinePool) (.terminal s) (.terminal t))
    (hshort : ∀ h02 : (0, 2) ∈ paradoxOD.activePairs,
      ((cgnWalkToPTN (cgnRoute 0 2 h02)).arrows.map fun a ↦ paradoxPTN.linkWeight a.2.2).sum = 1) :
    ¬ IsLineCapacityFeasible paradoxLinePool paradoxCap paradoxFreq paradoxOD cgnRoute := by
  intro hFeas
  have h02 : (0, 2) ∈ paradoxOD.activePairs :=
    paradoxOD_activePairs_eq ▸ Finset.mem_singleton_self (0, 2)
  have hwalk : cgnWalkToPTN (cgnRoute 0 2 h02) = (TauCeti.ArrowWalk.nil 0).cons .arc02 :=
    (paradoxWalk_zero_two_length_eq_one_iff _).mp (hshort h02)
  have harcs : (cgnDriveArcs (cgnRoute 0 2 h02)).map Prod.fst = [paradoxArc02] := by
    rw [← cgnWalkToPTN_arrows, hwalk]
    simp [paradoxArc02]
  have hmem02 : paradoxArc02 ∈ (cgnDriveArcs (cgnRoute 0 2 h02)).map Prod.fst := by
    rw [harcs]
    exact List.mem_singleton_self _
  rcases List.mem_map.mp hmem02 with ⟨⟨a', l⟩, hal, ha_eq⟩
  dsimp only at ha_eq
  subst ha_eq
  have hl_mem : (paradoxLinePool.line l).ContainsArc paradoxArc02 :=
    containsArc_of_mem_cgnDriveArcs hal
  have hl0 : l = 0 := by
    fin_cases l
    · rfl
    · simp [TransitLine.containsArc_def, paradoxLinePool, paradoxArc02] at hl_mem
  subst hl0
  have hbound := hFeas paradoxArc02 0
  rw [sum_attach_singleton paradoxOD_activePairs_eq] at hbound
  simp [hal, paradoxFreq, paradoxCap, paradoxOD] at hbound
  norm_num at hbound

/-- Single-commodity OD flow realization of the paradox split: `10` units along `0 → 2` and `5`
units along `0 → 1 → 2` sum to a valid OD flow of volume `15` from `0` to `2`. -/
theorem paradox_split_walkFlow_isODFlow :
    IsODFlow
      (walkFlow ((TauCeti.ArrowWalk.nil 0).cons .arc02 : TauCeti.ArrowWalk ParadoxArc 0 2) 10 +
        walkFlow (((TauCeti.ArrowWalk.nil 0).cons .arc01).cons .arc12 :
          TauCeti.ArrowWalk ParadoxArc 0 2) 5)
      0 2 15 := by
  let wFast : TauCeti.ArrowWalk ParadoxArc 0 2 := (TauCeti.ArrowWalk.nil 0).cons .arc02
  let wSlow : TauCeti.ArrowWalk ParadoxArc 0 2 :=
    ((TauCeti.ArrowWalk.nil 0).cons .arc01).cons .arc12
  let walk : Fin 2 → TauCeti.ArrowWalk ParadoxArc 0 2
    | 0 => wFast
    | 1 => wSlow
  let w : Fin 2 → ℝ
    | 0 => 10
    | 1 => 5
  have hcomb := pathCombinationFlow_isODFlow walk
    (fun i ↦ by fin_cases i <;> norm_num [w])
    (by simp [Fin.sum_univ_two, w]; norm_num : ∑ i : Fin 2, w i = 15)
  have heq : pathCombinationFlow walk w = walkFlow wFast 10 + walkFlow wSlow 5 := by
    funext u v e
    simp [pathCombinationFlow, Fin.sum_univ_two, walk, w]
  rwa [heq] at hcomb

/-! ### Uncapacitated Bilevel Reduction and Common-Lines Strategies (Section 3.4) -/

/-- Social travel-time objective `∑ p ∈ od.activePairs, od.demand p.1 p.2 * routeCost x p (r p)`
for an upper-level line concept `x` and OD route assignment `r`. -/
noncomputable def socialRouteCost {X Route : Type*} [Fintype V]
    (od : ODMatrix V ℝ) (routeCost : X → (V × V) → Route → ℝ)
    (x : X) (r : (V × V) → Route) : ℝ :=
  ∑ p ∈ od.activePairs, od.demand p.1 p.2 * routeCost x p (r p)

/-- **Uncapacitated Social-Optimum User-Optimality Theorem (Section 3.4, Node 2.2.1.1)**:
any planner route assignment `r` minimizing `socialRouteCost od routeCost x` over all admissible
route selections `{r' | ∀ p, r' p ∈ admissible x p}` assigns every active OD pair `p` to an
individually optimal route (`IsMinOn (routeCost x p) (admissible x p) (r p)`). -/
theorem uncapacitated_socialOptimum_isUserOptimal {X Route : Type*} [Fintype V]
    (od : ODMatrix V ℝ) (routeCost : X → (V × V) → Route → ℝ)
    (admissible : X → (V × V) → Set Route) (x : X) {r : (V × V) → Route}
    (hr : ∀ p, r p ∈ admissible x p)
    (hmin : IsMinOn (socialRouteCost od routeCost x)
      {r' | ∀ p, r' p ∈ admissible x p} r) :
    ∀ p ∈ od.activePairs, IsMinOn (routeCost x p) (admissible x p) (r p) := by
  classical
  intro p hp rAlt hrAlt
  by_contra hlt
  simp only [Set.mem_ofPred_eq, not_le] at hlt
  let r' : (V × V) → Route := fun q ↦ if q = p then rAlt else r q
  have hr' : r' ∈ {r'' | ∀ q, r'' q ∈ admissible x q} := by
    intro q
    dsimp only [r']
    split_ifs with hq
    · exact hq ▸ hrAlt
    · exact hr q
  have hsocial : socialRouteCost od routeCost x r ≤ socialRouteCost od routeCost x r' :=
    hmin hr'
  have hdiff : socialRouteCost od routeCost x r' < socialRouteCost od routeCost x r := by
    rw [socialRouteCost, socialRouteCost, ← Finset.add_sum_erase od.activePairs _ hp,
      ← Finset.add_sum_erase od.activePairs _ hp]
    have hrest :
        ∑ q ∈ od.activePairs.erase p, od.demand q.1 q.2 * routeCost x q (r' q) =
          ∑ q ∈ od.activePairs.erase p, od.demand q.1 q.2 * routeCost x q (r q) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne : q ≠ p := (Finset.mem_erase.mp hq).1
      simp [r', hne]
    have hdem : 0 < od.demand p.1 p.2 := (od.mem_activePairs_iff p.1 p.2).mp hp
    have hp_lt : od.demand p.1 p.2 * routeCost x p (r' p) <
        od.demand p.1 p.2 * routeCost x p (r p) := by
      simpa [r'] using mul_lt_mul_of_pos_left hlt hdem
    linarith
  linarith

private theorem sInf_eq_of_subset_and_dominates {S₁ S₂ : Set ℝ}
    (hsub : S₂ ⊆ S₁) (hdom : ∀ y₁ ∈ S₁, ∃ y₂ ∈ S₂, y₂ ≤ y₁) :
    sInf S₁ = sInf S₂ := by
  by_cases hne₁ : S₁.Nonempty
  · have hne₂ : S₂.Nonempty :=
      let ⟨y₁, hy₁⟩ := hne₁
      let ⟨y₂, hy₂, _⟩ := hdom y₁ hy₁
      ⟨y₂, hy₂⟩
    by_cases hbdd₁ : BddBelow S₁
    · have hbdd₂ : BddBelow S₂ := hbdd₁.mono hsub
      refine le_antisymm (csInf_le_csInf hbdd₁ hne₂ hsub) ?_
      refine le_csInf hne₁ fun y₁ hy₁ ↦ ?_
      obtain ⟨y₂, hy₂, hle⟩ := hdom y₁ hy₁
      exact (csInf_le hbdd₂ hy₂).trans hle
    · have hbdd₂ : ¬ BddBelow S₂ := by
        rintro ⟨m, hm⟩
        refine hbdd₁ ⟨m, fun y₁ hy₁ ↦ ?_⟩
        obtain ⟨y₂, hy₂, hle⟩ := hdom y₁ hy₁
        exact (hm hy₂).trans hle
      rw [Real.sInf_of_not_bddBelow hbdd₁, Real.sInf_of_not_bddBelow hbdd₂]
  · have hne₂ : ¬ S₂.Nonempty := fun ⟨y₂, hy₂⟩ ↦ hne₁ ⟨y₂, hsub hy₂⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne₁, Set.not_nonempty_iff_eq_empty.mp hne₂]

/-- **Uncapacitated Bilevel-to-Single-Level Equivalence (Section 3.4, Node 2.2.1.1)**:
without coupling capacity constraints, minimizing `upperCost x + socialRouteCost od routeCost x r`
over all admissible `(x, r)` achieves the exact same optimal value as restricting `r` to
lower-level user-optimal routes (`∀ p ∈ od.activePairs, IsMinOn (routeCost x p) ...`). -/
theorem uncapacitated_bilevel_eq_singleLevel {X Route : Type*} [Fintype V]
    (XSet : Set X) (upperCost : X → ℝ) (od : ODMatrix V ℝ)
    (routeCost : X → (V × V) → Route → ℝ) (admissible : X → (V × V) → Set Route)
    (hbest : ∀ x ∈ XSet, ∀ p, ∃ rStar ∈ admissible x p,
      IsMinOn (routeCost x p) (admissible x p) rStar) :
    sInf ((fun xr : X × ((V × V) → Route) ↦
        upperCost xr.1 + socialRouteCost od routeCost xr.1 xr.2) ''
        {xr | xr.1 ∈ XSet ∧ ∀ p, xr.2 p ∈ admissible xr.1 p}) =
      sInf ((fun xr : X × ((V × V) → Route) ↦
        upperCost xr.1 + socialRouteCost od routeCost xr.1 xr.2) ''
        {xr | xr.1 ∈ XSet ∧ (∀ p, xr.2 p ∈ admissible xr.1 p) ∧
          ∀ p ∈ od.activePairs, IsMinOn (routeCost xr.1 p) (admissible xr.1 p) (xr.2 p)}) := by
  classical
  refine sInf_eq_of_subset_and_dominates ?_ ?_
  · rintro _ ⟨⟨x, r⟩, ⟨hx, hr, _⟩, rfl⟩
    exact ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩
  · rintro _ ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩
    choose rStar hrStar_mem hrStar_min using hbest x hx
    refine ⟨upperCost x + socialRouteCost od routeCost x rStar,
      ⟨⟨x, rStar⟩, ⟨hx, hrStar_mem, fun p _ ↦ hrStar_min p⟩, rfl⟩, ?_⟩
    refine add_le_add_right ?_ _
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hdem : 0 ≤ od.demand p.1 p.2 := le_of_lt ((od.mem_activePairs_iff p.1 p.2).mp hp)
    exact mul_le_mul_of_nonneg_left (hrStar_min p (hr p)) hdem

/-- Combined frequency `∑ l ∈ A, f l` of an attractive line subset `A : Finset L`. -/
def commonLineTotalFreq {L : Type w} (f : L → ℕ) (A : Finset L) : ℕ :=
  ∑ l ∈ A, f l

/-- Boarding probability `f l / ∑ l' ∈ A, f l'` of line `l` in an attractive strategy set `A`
under headway-based common-lines routing. -/
noncomputable def commonLineProb {L : Type w} [DecidableEq L]
    (f : L → ℕ) (A : Finset L) (l : L) : ℝ :=
  if l ∈ A then (f l : ℝ) / ((commonLineTotalFreq f A : ℕ) : ℝ) else 0

/-- Boarding probabilities in a common-lines strategy are nonnegative. -/
theorem commonLineProb_nonneg {L : Type w} [DecidableEq L]
    (f : L → ℕ) (A : Finset L) (l : L) :
    0 ≤ commonLineProb f A l := by
  rw [commonLineProb]
  split_ifs <;> positivity

/-- Boarding probabilities across any attractive line set `A` with positive combined frequency
sum to `1`. -/
theorem sum_commonLineProb_eq_one {L : Type w} [DecidableEq L]
    {f : L → ℕ} {A : Finset L} (hpos : 0 < commonLineTotalFreq f A) :
    ∑ l ∈ A, commonLineProb f A l = 1 := by
  have hcongr : ∑ l ∈ A, commonLineProb f A l =
      ∑ l ∈ A, (f l : ℝ) * (((commonLineTotalFreq f A : ℕ) : ℝ)⁻¹) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [commonLineProb, hl, ↓reduceIte, div_eq_mul_inv]
  rw [hcongr, ← Finset.sum_mul, ← Nat.cast_sum, ← commonLineTotalFreq, ← div_eq_mul_inv]
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

/-- Expected waiting/adaption time `T / (2 * ∑ l ∈ A, f l)` of a common-lines strategy `A`. -/
noncomputable def commonLineWaitTime {L : Type w} (T : ℝ) (f : L → ℕ) (A : Finset L) : ℝ :=
  T / (2 * ((commonLineTotalFreq f A : ℕ) : ℝ))

/-- Expected in-vehicle travel time `∑ l ∈ A, commonLineProb f A l * rideTime l` of a
common-lines strategy `A`. -/
noncomputable def commonLineInVehicleTime {L : Type w} [DecidableEq L]
    (f : L → ℕ) (A : Finset L) (rideTime : L → ℝ) : ℝ :=
  ∑ l ∈ A, commonLineProb f A l * rideTime l

/-- Total expected travel time `commonLineWaitTime T f A + commonLineInVehicleTime f A rideTime`
of a common-lines hyperpath strategy `A`. -/
noncomputable def commonLineExpectedTravelTime {L : Type w} [DecidableEq L]
    (T : ℝ) (f : L → ℕ) (A : Finset L) (rideTime : L → ℝ) : ℝ :=
  commonLineWaitTime T f A + commonLineInVehicleTime f A rideTime

private theorem commonLineExpectedTravelTime_eq_div {L : Type w} [DecidableEq L]
    (T : ℝ) (f : L → ℕ) (A : Finset L) (rideTime : L → ℝ) :
    commonLineExpectedTravelTime T f A rideTime =
      (T / 2 + ∑ l ∈ A, (f l : ℝ) * rideTime l) / ((commonLineTotalFreq f A : ℕ) : ℝ) := by
  rw [commonLineExpectedTravelTime, commonLineWaitTime, commonLineInVehicleTime]
  have hin : ∑ l ∈ A, commonLineProb f A l * rideTime l =
      (∑ l ∈ A, (f l : ℝ) * rideTime l) / ((commonLineTotalFreq f A : ℕ) : ℝ) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [commonLineProb, hl, ↓reduceIte, div_eq_mul_inv]
    ring
  have hwait : T / (2 * ((commonLineTotalFreq f A : ℕ) : ℝ)) =
      (T / 2) / ((commonLineTotalFreq f A : ℕ) : ℝ) := by
    ring
  rw [hin, hwait, ← add_div]

/-- **Chriqui--Robillard Attractive-Set Improvement Theorem (Section 3.4, Node 2.2.1.2)**:
adding a candidate line `l₀ ∉ A` with positive frequency `0 < f l₀` to an attractive set `A`
(`0 < commonLineTotalFreq f A`) strictly decreases expected strategy travel time if and only if
`rideTime l₀ < commonLineExpectedTravelTime T f A rideTime`. -/
theorem commonLineExpectedTravelTime_insert_lt_iff {L : Type w} [DecidableEq L]
    (T : ℝ) {f : L → ℕ} {A : Finset L} {l₀ : L} (hl₀ : l₀ ∉ A)
    (hFA : 0 < commonLineTotalFreq f A) (hf₀ : 0 < f l₀) (rideTime : L → ℝ) :
    commonLineExpectedTravelTime T f (insert l₀ A) rideTime <
        commonLineExpectedTravelTime T f A rideTime ↔
      rideTime l₀ < commonLineExpectedTravelTime T f A rideTime := by
  rw [commonLineExpectedTravelTime_eq_div, commonLineExpectedTravelTime_eq_div]
  have hF_nat : commonLineTotalFreq f (insert l₀ A) = commonLineTotalFreq f A + f l₀ := by
    rw [commonLineTotalFreq, Finset.sum_insert hl₀, add_comm, commonLineTotalFreq]
  have hW : ∑ l ∈ insert l₀ A, (f l : ℝ) * rideTime l =
      (∑ l ∈ A, (f l : ℝ) * rideTime l) + (f l₀ : ℝ) * rideTime l₀ := by
    rw [Finset.sum_insert hl₀, add_comm]
  set F : ℝ := ((commonLineTotalFreq f A : ℕ) : ℝ)
  set f₀ : ℝ := (f l₀ : ℝ)
  set W : ℝ := ∑ l ∈ A, (f l : ℝ) * rideTime l
  have hF_pos : 0 < F := Nat.cast_pos.mpr hFA
  have hf₀_pos : 0 < f₀ := Nat.cast_pos.mpr hf₀
  have hF'_eq : ((commonLineTotalFreq f (insert l₀ A) : ℕ) : ℝ) = F + f₀ := by
    rw [hF_nat, Nat.cast_add]
  rw [hF'_eq, hW, div_lt_div_iff₀ (by positivity) hF_pos, lt_div_iff₀ hF_pos]
  constructor <;> intro h <;> nlinarith

end PassengerRouting

/-! ### Section 3.5: Mode choice -/

section ModeChoice

variable {V : Type u}

/-- All-or-nothing transit demand coverage (Section 3.5): total OD demand across active OD pairs
for which the offered transit travel time `tTransit s t` is strictly smaller than the alternative
mode travel time `tAlt s t`. -/
noncomputable def allOrNothingTransitCoverage [Fintype V]
    (od : ODMatrix V ℝ) (tTransit tAlt : V → V → ℝ) : ℝ := by
  classical
  exact ∑ p ∈ od.activePairs,
    if tTransit p.1 p.2 < tAlt p.1 p.2 then od.demand p.1 p.2 else 0

theorem allOrNothingTransitCoverage_def [Fintype V]
    (od : ODMatrix V ℝ) (tTransit tAlt : V → V → ℝ) :
    allOrNothingTransitCoverage od tTransit tAlt =
      ∑ p ∈ od.activePairs,
        by classical exact if tTransit p.1 p.2 < tAlt p.1 p.2 then od.demand p.1 p.2 else 0 :=
  rfl

/-- All-or-nothing transit coverage is antitone in the offered transit travel time: reducing
transit travel times (`tTransit₁ s t ≤ tTransit₂ s t`) never decreases captured transit demand. -/
theorem allOrNothingTransitCoverage_anti [Fintype V]
    (od : ODMatrix V ℝ) (hnonneg : ∀ s t, 0 ≤ od.demand s t)
    {tTransit₁ tTransit₂ : V → V → ℝ} (ht : ∀ s t, tTransit₁ s t ≤ tTransit₂ s t)
    (tAlt : V → V → ℝ) :
    allOrNothingTransitCoverage od tTransit₂ tAlt ≤
      allOrNothingTransitCoverage od tTransit₁ tAlt := by
  classical
  simp only [allOrNothingTransitCoverage]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt (ht p.1 p.2) h2) h1
  · exact hnonneg p.1 p.2
  · exact le_rfl

/-- All-or-nothing transit coverage is bounded above by the total OD demand whenever all OD
entries are nonnegative. -/
theorem allOrNothingTransitCoverage_le_totalDemand [Fintype V]
    (od : ODMatrix V ℝ) (hnonneg : ∀ s t, 0 ≤ od.demand s t)
    (tTransit tAlt : V → V → ℝ) :
    allOrNothingTransitCoverage od tTransit tAlt ≤ od.totalDemand := by
  classical
  rw [allOrNothingTransitCoverage_def, od.totalDemand_eq_sum_activePairs hnonneg]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hnonneg p.1 p.2

/-- Binary logit mode-choice share `exp(-β * tTransit) / (exp(-β * tTransit) + exp(-β * tAlt))`
assigning the fraction of passengers choosing public transit over an alternative mode with travel
time `tAlt` at sensitivity parameter `β`. -/
noncomputable def logitTransitShare (β tTransit tAlt : ℝ) : ℝ :=
  Real.exp (-β * tTransit) / (Real.exp (-β * tTransit) + Real.exp (-β * tAlt))

theorem logitTransitShare_def (β tTransit tAlt : ℝ) :
    logitTransitShare β tTransit tAlt =
      Real.exp (-β * tTransit) / (Real.exp (-β * tTransit) + Real.exp (-β * tAlt)) :=
  rfl

/-- Every logit mode-choice share is strictly positive. -/
theorem logitTransitShare_pos (β tTransit tAlt : ℝ) :
    0 < logitTransitShare β tTransit tAlt := by
  rw [logitTransitShare_def]
  exact div_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (Real.exp_pos _))

/-- Every logit mode-choice share is strictly less than `1`. -/
theorem logitTransitShare_lt_one (β tTransit tAlt : ℝ) :
    logitTransitShare β tTransit tAlt < 1 := by
  rw [logitTransitShare_def, div_lt_one (add_pos (Real.exp_pos _) (Real.exp_pos _))]
  linarith [Real.exp_pos (-β * tAlt)]

/-- Complementary mode-choice shares across public transit and the alternative mode sum to `1`. -/
theorem logitTransitShare_add_symm (β tTransit tAlt : ℝ) :
    logitTransitShare β tTransit tAlt + logitTransitShare β tAlt tTransit = 1 := by
  rw [logitTransitShare_def, logitTransitShare_def]
  have hpos : 0 < Real.exp (-β * tTransit) + Real.exp (-β * tAlt) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [add_comm (Real.exp (-β * tAlt)) (Real.exp (-β * tTransit)), ← add_div, div_self hpos.ne']

/-- For positive travel-time sensitivity `0 < β`, the logit transit share is strictly decreasing in
the transit travel time `tTransit`. -/
theorem logitTransitShare_strictAnti {β : ℝ} (hβ : 0 < β)
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) (tAlt : ℝ) :
    logitTransitShare β t₂ tAlt < logitTransitShare β t₁ tAlt := by
  rw [logitTransitShare_def, logitTransitShare_def]
  have hexp : Real.exp (-β * t₂) < Real.exp (-β * t₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hden₂ : 0 < Real.exp (-β * t₂) + Real.exp (-β * tAlt) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hden₁ : 0 < Real.exp (-β * t₁) + Real.exp (-β * tAlt) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [div_lt_div_iff₀ hden₂ hden₁]
  have hb : 0 < Real.exp (-β * tAlt) := Real.exp_pos _
  nlinarith

end ModeChoice

end Papers.arxiv_2405_10074
