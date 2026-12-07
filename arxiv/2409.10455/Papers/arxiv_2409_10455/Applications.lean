module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Khojaste, Geoffrey Pritchard, and
   Golbon Zakeri, "Quantile Fourier regressions for decision making under uncertainty",
   arXiv:2409.10455 (v1), https://arxiv.org/abs/2409.10455. Original paper copyright (c) 2024
   Arash Khojaste, Geoffrey Pritchard, and Golbon Zakeri, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs formalized in Lean 4 (Apache-2.0); no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10455.PeriodicMDPAdmissible

/-!
# Hydro-Thermal Reservoir Management and Offshore Wind Thermal Backup MDPs

This module formalizes Section 5 ("Application: reservoir management", lines
469–604) and Section 6 ("Application: thermal backup of offshore wind",
lines 607–846, excluding the uncompiled `\begin{comment}...\end{comment}` block on lines 716–779)
of Arash Khojaste, Geoffrey Pritchard, and Golbon Zakeri, *"Quantile Fourier regressions for
decision making under uncertainty"*, `arXiv:2409.10455v1`, under standard Lean axioms:

1. **Within-state quantile-interval inflow normalizations (Section 5, lines 581–595)**:
   - Interior state affine normalization $x \mapsto (x - q_{\mathrm{low}}) / (q_{\mathrm{high}} -
     q_{\mathrm{low}})$ (`interiorInflowNorm`) and its affine inverse `interiorInflowUnnorm`, with
     strict monotonicity, two-sided inverse identities, and order-preserving bijections onto
     $[0, 1]$ and $[0, 1)$ when $q_{\mathrm{low}} < q_{\mathrm{high}}$.
   - Extreme state endpoint-division normalization $x \mapsto x / q_{\mathrm{end}}$
     (`endpointInflowNorm`), mapping $(-\infty, q_{\mathrm{end}}]$ onto $(-\infty, 1]$,
     $[0, q_{\mathrm{end}}]$ onto $[0, 1]$, and $[q_{\mathrm{end}}, \infty)$ onto $[1, \infty)$
     when $0 < q_{\mathrm{end}}$.
2. **Discretized hydro-thermal reservoir management MDP and Waitaki River instantiation
   (Section 5, lines 475–510, 542–551)**:
   - General reservoir state space `ReservoirState m Cmax := Fin m × Fin (Cmax + 1)` and thermal
     dispatch action space `ReservoirAction Kmax := Fin (Kmax + 1)`, exact block dispatch balance
     (`hydroDispatch`, `unservedDemandBlocks`, `nextStorageLevel`), periodic transition kernel
     `reservoirTransition` (`isPeriodicMDPTransition_reservoirTransition`), and expected thermal
     plus value-of-lost-load step cost `reservoirCost`.
   - Waitaki River specialization (`WaitakiState`, `WaitakiAction`, `52`-week cycle, `1400` MW
     demand, `1500` MW hydro capacity, `800` MW non-hydro capacity, `840` GWh = `50 * 16.8` GWh
     storage), proving `Fintype.card WaitakiState = 204`, `Fintype.card WaitakiAction = 9`,
     `Fintype.card (WaitakiState × WaitakiAction × ZMod 52) = 95472`, and unconditional
     existence of an optimal `52`-week cyclostationary policy
     (`exists_waitaki_optimal_cyclostationary_policy`).
3. **Offshore wind thermal backup 14-CCGT ramp MDP and seasonal vs diurnal-only plans
   (Section 6, lines 781–846)**:
   - Three-action ramp label space `RampAction` (`rampDown`, `stay`, `rampUp`), state space
     `CCGTState m Gmax := Fin m × Fin (Gmax + 1)` (`14 * 2000 = 28000` MW total capacity, `60`
     states for `m = 4, Gmax = 14`), state-dependent admissible action predicate
     `IsAdmissibleRampAction` (`rampDown` admissible iff `1 ≤ g.1` / `≥ 2000` MW; `rampUp`
     admissible iff `g.1 < Gmax` / `≤ 26000` MW when `Gmax = 14`), un-clamped transition
     `nextCCGTLevel` (returning `none` on inadmissible boundary ramps) and
     `nextCCGTLevelAdmissible` with unit step bound `|g' - g| ≤ 1`, and
     `ccgtTransition` (`isPeriodicMDPTransition_ccgtTransition`,
     `exists_ccgt_optimal_cyclostationary_policy`).
   - Universal domination of admissible diurnal-only (`H`-periodic) CCGT plans by optimal
     admissible seasonal (`(D * H)`-periodic) plans (`ccgt_seasonal_opt_le_diurnal_only`), plus a
     concrete 60-state `CCGTState 4 14` seasonal net-demand model
     (`exists_ccgt_seasonal_strictly_beats_diurnal`) where the optimal seasonal policy achieves
     cycle cost `1` while every admissible diurnal-only policy incurs cycle cost at least `2`.

## Main declarations

- `interiorInflowNorm`, `interiorInflowUnnorm`, `bijOn_interiorInflowNorm_Icc`,
  `endpointInflowNorm`, `bijOn_endpointInflowNorm_Iic`, `bijOn_endpointInflowNorm_Ici`.
- `ReservoirState`, `ReservoirAction`, `hydroDispatch`, `unservedDemandBlocks`,
  `nextStorageLevel`, `reservoirTransition`, `isPeriodicMDPTransition_reservoirTransition`,
  `reservoirCost`.
- `WaitakiState`, `WaitakiAction`, `card_waitakiState`, `card_waitakiAction`,
  `card_waitakiLPVariables`, `exists_waitaki_optimal_cyclostationary_policy`.
- `RampAction`, `IsAdmissibleRampAction`, `ccgtAdmissibleActions`, `AdmissibleRampAction`,
  `CCGTState`, `nextCCGTLevel`, `nextCCGTLevelAdmissible`, `ccgtTransition`,
  `isPeriodicMDPTransition_ccgtTransition`,
  `exists_ccgt_optimal_cyclostationary_policy`, `ccgt_seasonal_opt_le_diurnal_only`,
  `exists_ccgt_seasonal_strictly_beats_diurnal`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.10455v1`):
- Section 5, lines 581–595 (within-state inflow normalizations): `interiorInflowNorm`,
  `interiorInflowUnnorm`, `strictMono_interiorInflowNorm`, `bijOn_interiorInflowNorm_Icc`,
  `bijOn_interiorInflowNorm_Ico`, `endpointInflowNorm`, `strictMono_endpointInflowNorm`,
  `bijOn_endpointInflowNorm_Iic`, `bijOn_endpointInflowNorm_Icc`, `bijOn_endpointInflowNorm_Ici`.
- Section 5, lines 475–510 & 542–551 (Waitaki River reservoir management MDP):
  `ReservoirState`, `ReservoirAction`, `hydroDispatch`, `unservedDemandBlocks`, `nextStorageLevel`,
  `reservoirTransition`, `isPeriodicMDPTransition_reservoirTransition`, `reservoirCost`,
  `WaitakiState`, `WaitakiAction`, `waitaki_unit_consistency`, `card_waitakiState`,
  `card_waitakiAction`, `card_waitakiLPVariables`, `exists_waitaki_optimal_cyclostationary_policy`.
- Section 6, lines 781–846 (14-CCGT offshore wind thermal backup MDP and seasonal vs diurnal-only
  comparison): `RampAction`, `IsAdmissibleRampAction`, `ccgtAdmissibleActions`,
  `AdmissibleRampAction`, `CCGTState`, `nextCCGTLevel`, `nextCCGTLevelAdmissible`,
  `abs_sub_nextCCGTLevel_le_one`, `ccgtTransition`,
  `isPeriodicMDPTransition_ccgtTransition`,
  `exists_ccgt_optimal_cyclostationary_policy`, `ccgt_seasonal_opt_le_diurnal_only`,
  `exists_ccgt_seasonal_strictly_beats_diurnal`.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2409_10455

/-! ### 1. Section 5: Within-State Quantile-Interval Inflow Normalizations -/

section InflowNormalizations

/-- Affine normalization $x \mapsto (x - q_{\mathrm{low}}) / (q_{\mathrm{high}} - q_{\mathrm{low}})$
mapping an interior quantile interval $[q_{p_{i-1}}(t), q_{p_i}(t)]$ onto $[0, 1]$
(Section 5, lines 582–589). -/
@[expose] noncomputable def interiorInflowNorm (qLow qHigh x : ℝ) : ℝ :=
  (x - qLow) / (qHigh - qLow)

/-- Definitional unfolding of `interiorInflowNorm`. -/
theorem interiorInflowNorm_def (qLow qHigh x : ℝ) :
    interiorInflowNorm qLow qHigh x = (x - qLow) / (qHigh - qLow) := rfl

/-- Affine inverse $u \mapsto q_{\mathrm{low}} + u (q_{\mathrm{high}} - q_{\mathrm{low}})$ of
`interiorInflowNorm`. -/
@[expose] def interiorInflowUnnorm (qLow qHigh u : ℝ) : ℝ :=
  qLow + u * (qHigh - qLow)

/-- Definitional unfolding of `interiorInflowUnnorm`. -/
theorem interiorInflowUnnorm_def (qLow qHigh u : ℝ) :
    interiorInflowUnnorm qLow qHigh u = qLow + u * (qHigh - qLow) := rfl

@[simp, grind =]
theorem interiorInflowNorm_left (qLow qHigh : ℝ) :
    interiorInflowNorm qLow qHigh qLow = 0 := by
  simp [interiorInflowNorm_def]

/-- Evaluating `interiorInflowNorm` at the upper endpoint `qHigh` gives `1` when
`qLow < qHigh`. -/
theorem interiorInflowNorm_right {qLow qHigh : ℝ} (hq : qLow < qHigh) :
    interiorInflowNorm qLow qHigh qHigh = 1 :=
  div_self (sub_ne_zero.mpr hq.ne')

@[simp, grind =]
theorem interiorInflowUnnorm_zero (qLow qHigh : ℝ) :
    interiorInflowUnnorm qLow qHigh 0 = qLow := by
  simp [interiorInflowUnnorm_def]

@[simp, grind =]
theorem interiorInflowUnnorm_one (qLow qHigh : ℝ) :
    interiorInflowUnnorm qLow qHigh 1 = qHigh := by
  rw [interiorInflowUnnorm_def]; ring

/-- Strict monotonicity of `interiorInflowNorm qLow qHigh` when `qLow < qHigh`. -/
theorem strictMono_interiorInflowNorm {qLow qHigh : ℝ} (hq : qLow < qHigh) :
    StrictMono (interiorInflowNorm qLow qHigh) := fun _ _ hxy ↦
  div_lt_div_of_pos_right (sub_lt_sub_right hxy qLow) (sub_pos.mpr hq)

/-- Left-inverse identity `interiorInflowUnnorm ∘ interiorInflowNorm = id` when `qLow < qHigh`. -/
theorem interiorInflowUnnorm_interiorInflowNorm {qLow qHigh : ℝ} (hq : qLow < qHigh) (x : ℝ) :
    interiorInflowUnnorm qLow qHigh (interiorInflowNorm qLow qHigh x) = x := by
  have hne : qHigh - qLow ≠ 0 := sub_ne_zero.mpr hq.ne'
  rw [interiorInflowUnnorm_def, interiorInflowNorm_def, div_mul_cancel₀ _ hne]
  ring

/-- Right-inverse identity `interiorInflowNorm ∘ interiorInflowUnnorm = id` when `qLow < qHigh`. -/
theorem interiorInflowNorm_interiorInflowUnnorm {qLow qHigh : ℝ} (hq : qLow < qHigh) (u : ℝ) :
    interiorInflowNorm qLow qHigh (interiorInflowUnnorm qLow qHigh u) = u := by
  have hne : qHigh - qLow ≠ 0 := sub_ne_zero.mpr hq.ne'
  rw [interiorInflowNorm_def, interiorInflowUnnorm_def, add_sub_cancel_left,
    mul_div_cancel_right₀ u hne]

/-- For `qLow < qHigh`, `interiorInflowNorm qLow qHigh` maps `[qLow, qHigh]` bijectively onto
`[0, 1]`. -/
theorem bijOn_interiorInflowNorm_Icc {qLow qHigh : ℝ} (hq : qLow < qHigh) :
    Set.BijOn (interiorInflowNorm qLow qHigh) (Set.Icc qLow qHigh) (Set.Icc 0 1) := by
  have hpos : 0 < qHigh - qLow := sub_pos.mpr hq
  refine ⟨fun x hx ↦ ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le,
    (div_le_one hpos).mpr (sub_le_sub_right hx.2 qLow)⟩,
    (StrictMono.injective (strictMono_interiorInflowNorm hq)).injOn, fun u hu ↦ ?_⟩
  refine ⟨interiorInflowUnnorm qLow qHigh u, ⟨?_, ?_⟩,
    interiorInflowNorm_interiorInflowUnnorm hq u⟩
  · rw [interiorInflowUnnorm_def]; linarith [mul_nonneg hu.1 hpos.le]
  · rw [interiorInflowUnnorm_def]; nlinarith [hu.2]

/-- For `qLow < qHigh`, `interiorInflowNorm qLow qHigh` maps the half-open quantile state interval
`[qLow, qHigh)` bijectively onto `[0, 1)`. -/
theorem bijOn_interiorInflowNorm_Ico {qLow qHigh : ℝ} (hq : qLow < qHigh) :
    Set.BijOn (interiorInflowNorm qLow qHigh) (Set.Ico qLow qHigh) (Set.Ico 0 1) := by
  have hpos : 0 < qHigh - qLow := sub_pos.mpr hq
  refine ⟨fun x hx ↦ ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le,
    (div_lt_one hpos).mpr (sub_lt_sub_right hx.2 qLow)⟩,
    (StrictMono.injective (strictMono_interiorInflowNorm hq)).injOn, fun u hu ↦ ?_⟩
  refine ⟨interiorInflowUnnorm qLow qHigh u, ⟨?_, ?_⟩,
    interiorInflowNorm_interiorInflowUnnorm hq u⟩
  · rw [interiorInflowUnnorm_def]; linarith [mul_nonneg hu.1 hpos.le]
  · rw [interiorInflowUnnorm_def]; nlinarith [hu.2]

/-- Endpoint-division normalization $x \mapsto x / q_{\mathrm{end}}$ for the lowest and highest
semi-infinite quantile states $(-\infty, q_{p_1}(t)]$ and $[q_{p_{m-1}}(t), \infty)$
(Section 5, lines 592–595). -/
@[expose] noncomputable def endpointInflowNorm (qEnd x : ℝ) : ℝ :=
  x / qEnd

/-- Definitional unfolding of `endpointInflowNorm`. -/
theorem endpointInflowNorm_def (qEnd x : ℝ) :
    endpointInflowNorm qEnd x = x / qEnd := rfl

@[simp, grind =]
theorem endpointInflowNorm_zero (qEnd : ℝ) :
    endpointInflowNorm qEnd 0 = 0 := by
  simp [endpointInflowNorm_def]

/-- Evaluating `endpointInflowNorm` at a positive endpoint `qEnd` gives `1`. -/
theorem endpointInflowNorm_self {qEnd : ℝ} (hq : 0 < qEnd) :
    endpointInflowNorm qEnd qEnd = 1 :=
  div_self hq.ne'

/-- Strict monotonicity of `endpointInflowNorm qEnd` when `0 < qEnd`. -/
theorem strictMono_endpointInflowNorm {qEnd : ℝ} (hq : 0 < qEnd) :
    StrictMono (endpointInflowNorm qEnd) := fun _ _ hxy ↦
  div_lt_div_of_pos_right hxy hq

/-- For `0 < qEnd`, `endpointInflowNorm qEnd` maps the lowest semi-infinite state interval
`(-∞, qEnd]` bijectively onto `(-∞, 1]`. -/
theorem bijOn_endpointInflowNorm_Iic {qEnd : ℝ} (hq : 0 < qEnd) :
    Set.BijOn (endpointInflowNorm qEnd) (Set.Iic qEnd) (Set.Iic 1) := by
  refine ⟨fun x (hx : x ≤ qEnd) ↦ (div_le_one hq).mpr hx,
    (StrictMono.injective (strictMono_endpointInflowNorm hq)).injOn, fun u (hu : u ≤ 1) ↦ ?_⟩
  refine ⟨u * qEnd, Set.mem_Iic.mpr ?_, mul_div_cancel_right₀ u hq.ne'⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hu hq.le

/-- For `0 < qEnd`, `endpointInflowNorm qEnd` maps nonnegative lowest-state inflows `[0, qEnd]`
bijectively onto `[0, 1]`. -/
theorem bijOn_endpointInflowNorm_Icc {qEnd : ℝ} (hq : 0 < qEnd) :
    Set.BijOn (endpointInflowNorm qEnd) (Set.Icc 0 qEnd) (Set.Icc 0 1) := by
  refine ⟨fun x hx ↦ ⟨div_nonneg hx.1 hq.le, (div_le_one hq).mpr hx.2⟩,
    (StrictMono.injective (strictMono_endpointInflowNorm hq)).injOn, fun u hu ↦ ?_⟩
  refine ⟨u * qEnd, ⟨mul_nonneg hu.1 hq.le, ?_⟩, mul_div_cancel_right₀ u hq.ne'⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2 hq.le

/-- For `0 < qEnd`, `endpointInflowNorm qEnd` maps the highest semi-infinite state interval
`[qEnd, ∞)` bijectively onto `[1, ∞)`. -/
theorem bijOn_endpointInflowNorm_Ici {qEnd : ℝ} (hq : 0 < qEnd) :
    Set.BijOn (endpointInflowNorm qEnd) (Set.Ici qEnd) (Set.Ici 1) := by
  refine ⟨fun x (hx : qEnd ≤ x) ↦ (one_le_div hq).mpr hx,
    (StrictMono.injective (strictMono_endpointInflowNorm hq)).injOn, fun u (hu : 1 ≤ u) ↦ ?_⟩
  refine ⟨u * qEnd, Set.mem_Ici.mpr ?_, mul_div_cancel_right₀ u hq.ne'⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hu hq.le

end InflowNormalizations

/-! ### 2. Section 5: Discretized Reservoir Management MDP and Waitaki River Model -/

section ReservoirMDP

/-- State space `(q, l)` of a discretized hydro-thermal reservoir MDP with `m` Markov inflow
quantile states and storage capacity `Cmax` energy blocks (`Cmax + 1` levels `0, …, Cmax`,
Section 4 line 408 & Section 5 lines 496–500). -/
abbrev ReservoirState (m Cmax : ℕ) : Type :=
  Fin m × Fin (Cmax + 1)

/-- Action space `0, …, Kmax` of discretized non-hydro generation blocks
(Section 4 lines 413–416 & Section 5 lines 505–507). -/
abbrev ReservoirAction (Kmax : ℕ) : Type :=
  Fin (Kmax + 1)

/-- Hydropower energy blocks dispatched to meet residual demand `D - k.1`, capped by hydro
generation capacity `Hmax` and available water `l.1 + w` (Section 4 line 416 & Section 5 lines
480–483). -/
@[expose] def hydroDispatch {Cmax Kmax : ℕ} (l : Fin (Cmax + 1)) (w : ℕ) (k : Fin (Kmax + 1))
    (D Hmax : ℕ) : ℕ :=
  min (D - k.1) (min Hmax (l.1 + w))

/-- Definitional unfolding of `hydroDispatch`. -/
theorem hydroDispatch_def {Cmax Kmax : ℕ} (l : Fin (Cmax + 1)) (w : ℕ) (k : Fin (Kmax + 1))
    (D Hmax : ℕ) :
    hydroDispatch l w k D Hmax = min (D - k.1) (min Hmax (l.1 + w)) := rfl

/-- `hydroDispatch` never exceeds available water `l.1 + w`. -/
theorem hydroDispatch_le_avail {Cmax Kmax : ℕ} (l : Fin (Cmax + 1)) (w : ℕ) (k : Fin (Kmax + 1))
    (D Hmax : ℕ) : hydroDispatch l w k D Hmax ≤ l.1 + w :=
  (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)

/-- `hydroDispatch` never exceeds hydro generation capacity `Hmax`. -/
theorem hydroDispatch_le_cap {Cmax Kmax : ℕ} (l : Fin (Cmax + 1)) (w : ℕ) (k : Fin (Kmax + 1))
    (D Hmax : ℕ) : hydroDispatch l w k D Hmax ≤ Hmax :=
  (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)

/-- Residual demand shortfall `(D - k.1)` coincides in `ℝ` with `max ((D : ℝ) - k.1) 0`. -/
theorem cast_shortfall_eq_max {Kmax : ℕ} (k : Fin (Kmax + 1)) (D : ℕ) :
    ((D - k.1 : ℕ) : ℝ) = max ((D : ℝ) - (k.1 : ℝ)) 0 := by
  by_cases hk : k.1 ≤ D
  · rw [Nat.cast_sub hk, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hk))]
  · have hle : D ≤ k.1 := Nat.le_of_not_ge hk
    rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hle))]

/-- Unserved demand blocks (curtailment) remaining after non-hydro dispatch `k` and hydro dispatch
(Section 4 lines 425–427 & Section 5 lines 481–483). -/
@[expose] def unservedDemandBlocks {Cmax Kmax : ℕ} (l : Fin (Cmax + 1)) (w : ℕ) (k : Fin (Kmax + 1))
    (D Hmax : ℕ) : ℕ :=
  (D - k.1) - hydroDispatch l w k D Hmax

/-- Definitional unfolding of `unservedDemandBlocks`. -/
theorem unservedDemandBlocks_def {Cmax Kmax : ℕ} (l : Fin (Cmax + 1)) (w : ℕ)
    (k : Fin (Kmax + 1)) (D Hmax : ℕ) :
    unservedDemandBlocks l w k D Hmax = (D - k.1) - hydroDispatch l w k D Hmax := rfl

/-- Exact block dispatch balance: non-hydro dispatch plus hydro dispatch plus unserved demand
equals `max D k.1` (and equals `D` whenever `k.1 ≤ D`). -/
theorem dispatch_add_hydro_add_unserved_eq_max {Cmax Kmax : ℕ} (l : Fin (Cmax + 1)) (w : ℕ)
    (k : Fin (Kmax + 1)) (D Hmax : ℕ) :
    k.1 + hydroDispatch l w k D Hmax + unservedDemandBlocks l w k D Hmax = max D k.1 := by
  unfold unservedDemandBlocks hydroDispatch
  omega

/-- When non-hydro dispatch does not exceed demand (`k.1 ≤ D`), non-hydro dispatch, hydro dispatch,
and unserved demand sum to `D`. -/
theorem dispatch_add_hydro_add_unserved_eq_of_le {Cmax Kmax : ℕ} (l : Fin (Cmax + 1)) (w : ℕ)
    (k : Fin (Kmax + 1)) {D : ℕ} (Hmax : ℕ) (hk : k.1 ≤ D) :
    k.1 + hydroDispatch l w k D Hmax + unservedDemandBlocks l w k D Hmax = D := by
  rw [dispatch_add_hydro_add_unserved_eq_max, max_eq_left hk]

/-- Unserved demand is strictly positive if and only if total demand `D` strictly exceeds non-hydro
dispatch `k.1` plus available hydro `min Hmax (l.1 + w)`. -/
theorem unservedDemandBlocks_pos_iff {Cmax Kmax : ℕ} (l : Fin (Cmax + 1)) (w : ℕ)
    (k : Fin (Kmax + 1)) (D Hmax : ℕ) :
    0 < unservedDemandBlocks l w k D Hmax ↔ k.1 + min Hmax (l.1 + w) < D := by
  unfold unservedDemandBlocks hydroDispatch
  omega

/-- Next reservoir storage level in `Fin (Cmax + 1)` after adding inflow `w`, subtracting
`hydroDispatch`, and clamping overflows at storage capacity `Cmax` (Section 5, lines 493–499). -/
@[expose] def nextStorageLevel (Cmax : ℕ) {Kmax : ℕ} (l : Fin (Cmax + 1)) (w : ℕ)
    (k : Fin (Kmax + 1)) (D Hmax : ℕ) : Fin (Cmax + 1) :=
  ⟨min Cmax (l.1 + w - hydroDispatch l w k D Hmax), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- Definitional unfolding of `nextStorageLevel`. -/
theorem nextStorageLevel_def (Cmax : ℕ) {Kmax : ℕ} (l : Fin (Cmax + 1)) (w : ℕ)
    (k : Fin (Kmax + 1)) (D Hmax : ℕ) :
    nextStorageLevel Cmax l w k D Hmax =
      ⟨min Cmax (l.1 + w - hydroDispatch l w k D Hmax),
        Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ := rfl

@[simp, grind =]
theorem val_nextStorageLevel (Cmax : ℕ) {Kmax : ℕ} (l : Fin (Cmax + 1)) (w : ℕ)
    (k : Fin (Kmax + 1)) (D Hmax : ℕ) :
    (nextStorageLevel Cmax l w k D Hmax).1 = min Cmax (l.1 + w - hydroDispatch l w k D Hmax) := rfl

/-- Exact real water-balance guard: pre-spill post-dispatch water `l.1 + w - hydroDispatch` never
underflows in `ℕ` and equals `(l.1 : ℝ) + w - hydroDispatch`. -/
theorem cast_avail_sub_hydroDispatch {Cmax Kmax : ℕ} (l : Fin (Cmax + 1)) (w : ℕ)
    (k : Fin (Kmax + 1)) (D Hmax : ℕ) :
    ((l.1 + w - hydroDispatch l w k D Hmax : ℕ) : ℝ) =
      (l.1 : ℝ) + (w : ℝ) - (hydroDispatch l w k D Hmax : ℝ) := by
  rw [Nat.cast_sub (hydroDispatch_le_avail l w k D Hmax), Nat.cast_add]

/-- Periodic reservoir MDP transition probabilities derived from a periodic Markov inflow chain
`Pin` and conditional block-inflow distribution `inflowDist` chosen independently given `(q, t)`
(Section 4 lines 429–433 & Section 5 lines 542–551). -/
@[expose] def reservoirTransition {m Kmax Wmax T : ℕ} (Cmax D Hmax : ℕ)
    (Pin : Fin m → Fin m → ZMod T → ℝ)
    (inflowDist : Fin m → ZMod T → Fin (Wmax + 1) → ℝ)
    (s s' : ReservoirState m Cmax) (t : ZMod T) (k : ReservoirAction Kmax) : ℝ :=
  Pin s.1 s'.1 t *
    ∑ w : Fin (Wmax + 1),
      if nextStorageLevel Cmax s.2 w.1 k D Hmax = s'.2 then inflowDist s.1 t w else 0

/-- Definitional unfolding of `reservoirTransition`. -/
theorem reservoirTransition_def {m Kmax Wmax T : ℕ} (Cmax D Hmax : ℕ)
    (Pin : Fin m → Fin m → ZMod T → ℝ)
    (inflowDist : Fin m → ZMod T → Fin (Wmax + 1) → ℝ)
    (s s' : ReservoirState m Cmax) (t : ZMod T) (k : ReservoirAction Kmax) :
    reservoirTransition Cmax D Hmax Pin inflowDist s s' t k =
      Pin s.1 s'.1 t *
        ∑ w : Fin (Wmax + 1),
          if nextStorageLevel Cmax s.2 w.1 k D Hmax = s'.2 then inflowDist s.1 t w else 0 := rfl

/-- Whenever `Pin` is a periodic row-stochastic Markov kernel on `Fin m` and `inflowDist` is a
conditional probability distribution on `Fin (Wmax + 1)`, `reservoirTransition` satisfies
`IsPeriodicMDPTransition`. -/
theorem isPeriodicMDPTransition_reservoirTransition {m Kmax Wmax T : ℕ} (Cmax D Hmax : ℕ)
    {Pin : Fin m → Fin m → ZMod T → ℝ}
    {inflowDist : Fin m → ZMod T → Fin (Wmax + 1) → ℝ}
    (hPin_nn : ∀ q q' t, 0 ≤ Pin q q' t)
    (hPin_sum : ∀ q t, ∑ q' : Fin m, Pin q q' t = 1)
    (hW_nn : ∀ q t w, 0 ≤ inflowDist q t w)
    (hW_sum : ∀ q t, ∑ w : Fin (Wmax + 1), inflowDist q t w = 1) :
    IsPeriodicMDPTransition T
      (reservoirTransition (Kmax := Kmax) Cmax D Hmax Pin inflowDist) := by
  rw [isPeriodicMDPTransition_iff]
  refine ⟨fun s s' t k ↦ mul_nonneg (hPin_nn s.1 s'.1 t)
    (Finset.sum_nonneg fun w _ ↦ by split_ifs <;> [exact hW_nn s.1 t w; norm_num]),
    fun s t k ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  have hinner : ∀ q' : Fin m,
      (∑ l' : Fin (Cmax + 1),
        reservoirTransition Cmax D Hmax Pin inflowDist s (q', l') t k) = Pin s.1 q' t := fun q' ↦ by
    simp only [reservoirTransition_def, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hW_sum s.1 t, mul_one]
  simp_rw [hinner]
  exact hPin_sum s.1 t

/-- Expected single-step reservoir cost combining linear non-hydro dispatch cost `cThermal` per
block and expected unserved-demand curtailment cost `cVOLL` per block
(Section 4 lines 421–427 & Section 5 lines 481–483). -/
@[expose] def reservoirCost {m Kmax Wmax T : ℕ} (Cmax D Hmax : ℕ) (cThermal cVOLL : ℝ)
    (inflowDist : Fin m → ZMod T → Fin (Wmax + 1) → ℝ)
    (s : ReservoirState m Cmax) (k : ReservoirAction Kmax) (t : ZMod T) : ℝ :=
  cThermal * (k.1 : ℝ) +
    cVOLL * ∑ w : Fin (Wmax + 1), inflowDist s.1 t w * (unservedDemandBlocks s.2 w.1 k D Hmax : ℝ)

/-- Definitional unfolding of `reservoirCost`. -/
theorem reservoirCost_def {m Kmax Wmax T : ℕ} (Cmax D Hmax : ℕ) (cThermal cVOLL : ℝ)
    (inflowDist : Fin m → ZMod T → Fin (Wmax + 1) → ℝ)
    (s : ReservoirState m Cmax) (k : ReservoirAction Kmax) (t : ZMod T) :
    reservoirCost Cmax D Hmax cThermal cVOLL inflowDist s k t =
      cThermal * (k.1 : ℝ) +
        cVOLL * ∑ w : Fin (Wmax + 1),
          inflowDist s.1 t w * (unservedDemandBlocks s.2 w.1 k D Hmax : ℝ) := rfl

/-- Nonnegativity of `reservoirCost` under nonnegative unit costs and inflow probabilities. -/
theorem reservoirCost_nonneg {m Kmax Wmax T : ℕ} (Cmax D Hmax : ℕ) {cThermal cVOLL : ℝ}
    {inflowDist : Fin m → ZMod T → Fin (Wmax + 1) → ℝ}
    (hcT : 0 ≤ cThermal) (hcV : 0 ≤ cVOLL) (hW_nn : ∀ q t w, 0 ≤ inflowDist q t w)
    (s : ReservoirState m Cmax) (k : ReservoirAction Kmax) (t : ZMod T) :
    0 ≤ reservoirCost Cmax D Hmax cThermal cVOLL inflowDist s k t :=
  add_nonneg (mul_nonneg hcT (Nat.cast_nonneg _))
    (mul_nonneg hcV (Finset.sum_nonneg fun w _ ↦
      mul_nonneg (hW_nn s.1 t w) (Nat.cast_nonneg _)))

/-- Strict positivity of `reservoirCost` whenever `0 < cVOLL` and a positive-probability inflow
block `w` leaves demand strictly above `k.1 + min Hmax (s.2.1 + w.1)`. -/
theorem reservoirCost_pos_of_curtailment {m Kmax Wmax T : ℕ} (Cmax D Hmax : ℕ)
    {cThermal cVOLL : ℝ} {inflowDist : Fin m → ZMod T → Fin (Wmax + 1) → ℝ}
    (hcT : 0 ≤ cThermal) (hcV : 0 < cVOLL) (hW_nn : ∀ q t w, 0 ≤ inflowDist q t w)
    (s : ReservoirState m Cmax) (k : ReservoirAction Kmax) (t : ZMod T)
    {w : Fin (Wmax + 1)} (hw_pos : 0 < inflowDist s.1 t w)
    (hshort : k.1 + min Hmax (s.2.1 + w.1) < D) :
    0 < reservoirCost Cmax D Hmax cThermal cVOLL inflowDist s k t := by
  rw [reservoirCost_def]
  have huns : 0 < (unservedDemandBlocks s.2 w.1 k D Hmax : ℝ) :=
    Nat.cast_pos.mpr ((unservedDemandBlocks_pos_iff s.2 w.1 k D Hmax).mpr hshort)
  have hsum_pos : 0 < ∑ w' : Fin (Wmax + 1),
      inflowDist s.1 t w' * (unservedDemandBlocks s.2 w'.1 k D Hmax : ℝ) :=
    lt_of_lt_of_le (mul_pos hw_pos huns)
      (Finset.single_le_sum
        (f := fun w' : Fin (Wmax + 1) ↦
          inflowDist s.1 t w' * (unservedDemandBlocks s.2 w'.1 k D Hmax : ℝ))
        (fun w' _ ↦ mul_nonneg (hW_nn s.1 t w') (Nat.cast_nonneg _))
        (Finset.mem_univ w))
  exact add_pos_of_nonneg_of_pos (mul_nonneg hcT (Nat.cast_nonneg _)) (mul_pos hcV hsum_pos)

/-- State space of the Waitaki River reservoir MDP: `4` inflow quantile states and `51` storage
states `0, …, 50` (Section 5, lines 485–500). -/
abbrev WaitakiState : Type :=
  ReservoirState 4 50

/-- Action space of the Waitaki River reservoir MDP: `9` non-hydro dispatch levels `0, …, 8` in
`100` MW blocks up to `800` MW (Section 5, lines 505–507). -/
abbrev WaitakiAction : Type :=
  ReservoirAction 8

/-- Annual period of the Waitaki River model in weekly time steps (`52` weeks, line 503). -/
def waitakiPeriod : ℕ := 52

/-- Constant electricity demand `1400` MW expressed in `100` MW blocks (`14` blocks, line 476). -/
def waitakiDemandBlocks : ℕ := 14

/-- Hydropower generation capacity `1500` MW expressed in `100` MW blocks (`15` blocks,
line 480). -/
def waitakiHydroCapBlocks : ℕ := 15

/-- Power block unit (`100` MW) of the Waitaki discretization (line 498). -/
def waitakiBlockMW : ℝ := 100

/-- Duration of one weekly time step in hours (`7 * 24 = 168` hours, line 497). -/
def waitakiHoursPerWeek : ℝ := 168

/-- Energy block size (`16.8` GWh) of the Waitaki storage discretization (line 497). -/
noncomputable def waitakiBlockEnergyGWh : ℝ := 16.8

/-- Waitaki energy-unit consistency: `100` MW over a `168`-hour week equals `16.8` GWh, and `50`
blocks equal the `840` GWh downsized storage capacity (Section 5, lines 493–499). -/
theorem waitaki_unit_consistency :
    waitakiBlockMW * waitakiHoursPerWeek / 1000 = waitakiBlockEnergyGWh ∧
      50 * waitakiBlockEnergyGWh = 840 := by
  norm_num [waitakiBlockMW, waitakiHoursPerWeek, waitakiBlockEnergyGWh]

/-- Exact state-space cardinality `4 * 51 = 204` of the Waitaki River MDP (Section 5, line 500). -/
theorem card_waitakiState : Fintype.card WaitakiState = 204 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Exact action-space cardinality `9` of the Waitaki River MDP (Section 5, line 507). -/
theorem card_waitakiAction : Fintype.card WaitakiAction = 9 :=
  Fintype.card_fin 9

/-- Exact LP decision-variable count `204 * 9 * 52 = 95472` in Eq. (9) for the Waitaki
River model (Section 5, lines 508–509). -/
theorem card_waitakiLPVariables :
    Fintype.card (WaitakiState × WaitakiAction × ZMod 52) = 95472 := by
  simp [Fintype.card_prod, ZMod.card]

/-- Product discrete measurable space instance on `ReservoirState m Cmax × ReservoirAction Kmax`. -/
scoped instance instDiscreteMeasurableSpaceReservoirStateProd (m Cmax Kmax : ℕ) :
    DiscreteMeasurableSpace (ReservoirState m Cmax × ReservoirAction Kmax) :=
  @MeasurableSingletonClass.toDiscreteMeasurableSpace _ _ inferInstance Finite.to_countable

/-- For any periodic `4`-state Markov inflow kernel `Pin` and conditional block-inflow distribution
`inflowDist`, the `204`-state, `9`-action, `52`-week Waitaki reservoir MDP admits an optimal LP
solution `y*` generating a `52`-periodic cyclostationary state-action process (Section 5,
lines 502–509). -/
theorem exists_waitaki_optimal_cyclostationary_policy {Wmax : ℕ}
    {Pin : Fin 4 → Fin 4 → ZMod 52 → ℝ}
    {inflowDist : Fin 4 → ZMod 52 → Fin (Wmax + 1) → ℝ}
    (hPin_nn : ∀ q q' t, 0 ≤ Pin q q' t)
    (hPin_sum : ∀ q t, ∑ q' : Fin 4, Pin q q' t = 1)
    (hW_nn : ∀ q t w, 0 ≤ inflowDist q t w)
    (hW_sum : ∀ q t, ∑ w : Fin (Wmax + 1), inflowDist q t w = 1)
    (cThermal cVOLL : ℝ) :
    ∃ (y : WaitakiState → WaitakiAction → ZMod 52 → ℝ)
      (hP : IsPeriodicMDPTransition 52
        (reservoirTransition (Kmax := 8) 50 waitakiDemandBlocks waitakiHydroCapBlocks
          Pin inflowDist))
      (hy : IsMDPLPFeasible
        (reservoirTransition (Kmax := 8) 50 waitakiDemandBlocks waitakiHydroCapBlocks
          Pin inflowDist) y),
      IsMDPLPOptimal
        (reservoirTransition (Kmax := 8) 50 waitakiDemandBlocks waitakiHydroCapBlocks
          Pin inflowDist)
        (reservoirCost 50 waitakiDemandBlocks waitakiHydroCapBlocks cThermal cVOLL inflowDist) y ∧
      IsCyclostationary
        (fun t (ω : ℕ → WaitakiState × WaitakiAction) ↦ ω t)
        (mdpTrajectoryLaw (0 : WaitakiAction)
          (reservoirTransition (Kmax := 8) 50 waitakiDemandBlocks waitakiHydroCapBlocks
            Pin inflowDist)
          y hP hy) 52 := by
  have hP := isPeriodicMDPTransition_reservoirTransition (Kmax := 8) 50
    waitakiDemandBlocks waitakiHydroCapBlocks hPin_nn hPin_sum hW_nn hW_sum
  obtain ⟨y, hy_opt⟩ := exists_isMDPLPOptimal hP
    (reservoirCost 50 waitakiDemandBlocks waitakiHydroCapBlocks cThermal cVOLL inflowDist)
  have hy : IsMDPLPFeasible _ y := (isMDPLPOptimal_iff.mp hy_opt).1
  exact ⟨y, hP, hy, hy_opt, isCyclostationary_mdpTrajectoryLaw (0 : WaitakiAction) hP hy⟩

end ReservoirMDP

/-! ### 3. Section 6: Offshore Wind 14-CCGT Ramp MDP and Seasonal vs Diurnal-Only Plans -/

section OffshoreWindCCGT

/-- Three-action thermal ramping control space for the stylized CCGT fleet: decrease generation by
one `2000` MW unit (`rampDown`), maintain current generation (`stay`), or increase generation by
one `2000` MW unit (`rampUp`) (Section 6, lines 790–794). -/
inductive RampAction : Type
  | rampDown
  | stay
  | rampUp
  deriving DecidableEq, Repr

/-- Default status-quo action `stay` on `RampAction`. -/
instance instInhabitedRampAction : Inhabited RampAction := ⟨.stay⟩

/-- Explicit three-element `Fintype` structure on `RampAction`. -/
instance instFintypeRampAction : Fintype RampAction where
  elems := {.rampDown, .stay, .rampUp}
  complete a := by cases a <;> simp

/-- Discrete measurable space on `RampAction`. -/
instance instMeasurableSpaceRampAction : MeasurableSpace RampAction := ⊤

/-- Discrete measurability of all subsets of `RampAction`. -/
instance instDiscreteMeasurableSpaceRampAction : DiscreteMeasurableSpace RampAction :=
  ⟨fun _ ↦ trivial⟩

/-- Exact cardinality `3` of `RampAction`. -/
theorem card_rampAction : Fintype.card RampAction = 3 := rfl

/-- State space `(q, g)` of the offshore wind thermal backup MDP: `m` Markov net-demand states and
`Gmax + 1` active CCGT generation levels `0, …, Gmax` (Section 6, lines 781–794). -/
abbrev CCGTState (m Gmax : ℕ) : Type :=
  Fin m × Fin (Gmax + 1)

/-- Number of CCGT units in the stylized New England backup fleet (`14` units, line 788). -/
def ccgtMaxUnits : ℕ := 14

/-- Generation step per CCGT unit (`2000` MW, lines 790–794). -/
def ccgtUnitMW : ℕ := 2000

/-- Total thermal capacity `14 * 2000 = 28000` MW and state count `4 * 15 = 60` of the stylized
offshore wind backup model (Section 6, lines 781–789). -/
theorem ccgt_calibration_identities :
    ccgtMaxUnits * ccgtUnitMW = 28000 ∧ Fintype.card (CCGTState 4 14) = 60 := by
  refine ⟨by norm_num [ccgtMaxUnits, ccgtUnitMW], ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- State-dependent admissibility predicate for CCGT ramping actions (Section 6, lines 790–793):
`rampDown` is admissible iff at least one CCGT unit is active (`1 ≤ g.1`, i.e., `≥ 2000` MW),
`stay` is always admissible, and `rampUp` is admissible iff current generation is strictly below
`Gmax` (`g.1 < Gmax`, i.e., `≤ 26000` MW when `Gmax = 14`). -/
@[expose] def IsAdmissibleRampAction {Gmax : ℕ} (g : Fin (Gmax + 1)) : RampAction → Prop
  | .rampDown => 1 ≤ g.1
  | .stay => True
  | .rampUp => g.1 < Gmax

instance instDecidableIsAdmissibleRampAction {Gmax : ℕ} (g : Fin (Gmax + 1)) (a : RampAction) :
    Decidable (IsAdmissibleRampAction g a) := by
  cases a <;> simp only [IsAdmissibleRampAction] <;> infer_instance

/-- Status-quo action `stay` is admissible at every CCGT generation level `g`. -/
@[simp]
theorem isAdmissibleRampAction_stay {Gmax : ℕ} (g : Fin (Gmax + 1)) :
    IsAdmissibleRampAction g .stay := trivial

/-- State-dependent admissible action predicate on `CCGTState m Gmax`. -/
@[expose] def ccgtAdmissibleActions (m Gmax : ℕ) (s : CCGTState m Gmax) (a : RampAction) : Prop :=
  IsAdmissibleRampAction s.2 a

/-- Exact megawatt calibration of `IsAdmissibleRampAction` for the `14`-unit, `2000`-MW-per-unit
CCGT fleet (Section 6, lines 790–793): `rampUp` is admissible iff `g * 2000 ≤ 26000` and
`rampDown` is admissible iff `2000 ≤ g * 2000`. -/
theorem isAdmissibleRampAction_ccgt_iff (g : Fin 15) :
    (IsAdmissibleRampAction g .rampUp ↔ g.1 * ccgtUnitMW ≤ 26000) ∧
      (IsAdmissibleRampAction g .rampDown ↔ 2000 ≤ g.1 * ccgtUnitMW) := by
  simp [IsAdmissibleRampAction, ccgtUnitMW]
  omega

/-- State-dependent subtype of admissible ramp actions at generation level `g`. -/
abbrev AdmissibleRampAction {Gmax : ℕ} (g : Fin (Gmax + 1)) : Type :=
  {a : RampAction // IsAdmissibleRampAction g a}

/-- Exact, un-clamped deterministic thermal level transition on admissible CCGT ramp actions
`AdmissibleRampAction g`: `rampDown` decreases active units by `1` (`1 ≤ g.1`), `stay` preserves
`g`, and `rampUp` increases active units by `1` (`g.1 < Gmax`) (Section 6, lines 790–794). -/
@[expose] def nextCCGTLevelAdmissible {Gmax : ℕ} (g : Fin (Gmax + 1)) :
    AdmissibleRampAction g → Fin (Gmax + 1)
  | ⟨.rampDown, h⟩ => ⟨g.1 - 1, by simp only [IsAdmissibleRampAction] at h; omega⟩
  | ⟨.stay, _⟩ => g
  | ⟨.rampUp, h⟩ => ⟨g.1 + 1, by simp only [IsAdmissibleRampAction] at h; omega⟩

@[simp, grind =]
theorem nextCCGTLevelAdmissible_stay {Gmax : ℕ} (g : Fin (Gmax + 1)) :
    nextCCGTLevelAdmissible g ⟨.stay, trivial⟩ = g := rfl

/-- On an admissible `rampUp` (`g.1 < Gmax`), `nextCCGTLevelAdmissible` increases active units by
exact integer `+1`. -/
theorem val_nextCCGTLevelAdmissible_rampUp {Gmax : ℕ} {g : Fin (Gmax + 1)}
    (ha : IsAdmissibleRampAction g .rampUp) :
    (nextCCGTLevelAdmissible g ⟨.rampUp, ha⟩).1 = g.1 + 1 := rfl

/-- On an admissible `rampDown` (`1 ≤ g.1`), `nextCCGTLevelAdmissible` decreases active units by
exact integer `-1`. -/
theorem cast_val_nextCCGTLevelAdmissible_rampDown {Gmax : ℕ} {g : Fin (Gmax + 1)}
    (ha : IsAdmissibleRampAction g .rampDown) :
    ((nextCCGTLevelAdmissible g ⟨.rampDown, ha⟩).1 : ℤ) = (g.1 : ℤ) - 1 := by
  simp only [IsAdmissibleRampAction] at ha
  simp only [nextCCGTLevelAdmissible]
  omega

/-- Single-unit ramp bound: every admissible action changes the active CCGT unit count by at most
`1` (`2000` MW per period, lines 790–794). -/
theorem abs_sub_nextCCGTLevelAdmissible_le_one {Gmax : ℕ} (g : Fin (Gmax + 1))
    (a : AdmissibleRampAction g) :
    |((nextCCGTLevelAdmissible g a).1 : ℤ) - (g.1 : ℤ)| ≤ 1 := by
  rcases a with ⟨a, ha⟩
  cases a
  · simp only [IsAdmissibleRampAction] at ha
    simp only [nextCCGTLevelAdmissible]
    exact abs_le.mpr ⟨by omega, by omega⟩
  · simp [nextCCGTLevelAdmissible]
  · simp only [IsAdmissibleRampAction] at ha
    simp only [nextCCGTLevelAdmissible]
    exact abs_le.mpr ⟨by omega, by omega⟩

/-- Exact un-clamped deterministic thermal level partial transition on `RampAction`: returns
`some (g - 1)` for `rampDown` when `1 ≤ g.1` (`≥ 2000` MW), `some g` for `stay`, `some (g + 1)`
for `rampUp` when `g.1 < Gmax` (`≤ 26000` MW when `Gmax = 14`), and `none` for inadmissible
boundary ramps (Section 6, lines 790–794). -/
@[expose] def nextCCGTLevel {Gmax : ℕ} (g : Fin (Gmax + 1)) :
    RampAction → Option (Fin (Gmax + 1))
  | .rampDown => if h : 1 ≤ g.1 then some ⟨g.1 - 1, by omega⟩ else none
  | .stay => some g
  | .rampUp => if h : g.1 < Gmax then some ⟨g.1 + 1, by omega⟩ else none

@[simp, grind =]
theorem nextCCGTLevel_stay {Gmax : ℕ} (g : Fin (Gmax + 1)) :
    nextCCGTLevel g .stay = some g := rfl

/-- Below maximum capacity (`g.1 < Gmax`), `rampUp` produces `some g'` with `g'.1 = g.1 + 1`. -/
theorem val_nextCCGTLevel_rampUp_of_lt {Gmax : ℕ} {g : Fin (Gmax + 1)} (hg : g.1 < Gmax) :
    ∃ g', nextCCGTLevel g .rampUp = some g' ∧ g'.1 = g.1 + 1 :=
  ⟨⟨g.1 + 1, by omega⟩, by simp [nextCCGTLevel, hg], rfl⟩

/-- At maximum capacity (`g.1 = Gmax`), `rampUp` is inadmissible and returns `none`. -/
theorem nextCCGTLevel_rampUp_of_eq {Gmax : ℕ} {g : Fin (Gmax + 1)} (hg : g.1 = Gmax) :
    nextCCGTLevel g .rampUp = none := by
  simp [nextCCGTLevel, hg]

/-- When at least one CCGT unit is active (`1 ≤ g.1`), `rampDown` produces `some g'` with exact
integer difference `-1`. -/
theorem cast_val_nextCCGTLevel_rampDown_of_pos {Gmax : ℕ} {g : Fin (Gmax + 1)} (hg : 1 ≤ g.1) :
    ∃ g', nextCCGTLevel g .rampDown = some g' ∧ (g'.1 : ℤ) = (g.1 : ℤ) - 1 :=
  ⟨⟨g.1 - 1, by omega⟩, by simp [nextCCGTLevel, hg], by dsimp; omega⟩

/-- At zero thermal generation (`g.1 = 0`), `rampDown` is inadmissible and returns `none`. -/
theorem nextCCGTLevel_rampDown_of_zero {Gmax : ℕ} {g : Fin (Gmax + 1)} (hg : g.1 = 0) :
    nextCCGTLevel g .rampDown = none := by
  simp [nextCCGTLevel, hg]

/-- Single-unit ramp bound: every valid transition `nextCCGTLevel g a = some g'` changes the
active CCGT unit count by at most `1` (`2000` MW per period, lines 790–794). -/
theorem abs_sub_nextCCGTLevel_le_one {Gmax : ℕ} (g : Fin (Gmax + 1)) (a : RampAction)
    {g' : Fin (Gmax + 1)} (h : nextCCGTLevel g a = some g') :
    |(g'.1 : ℤ) - (g.1 : ℤ)| ≤ 1 := by
  cases a <;> simp only [nextCCGTLevel] at h
  · split_ifs at h with hg
    · simp only [Option.some.injEq] at h; subst h; simp only
      exact abs_le.mpr ⟨by omega, by omega⟩
  · simp only [Option.some.injEq] at h; subst h; simp
  · split_ifs at h with hg
    · simp only [Option.some.injEq] at h; subst h; simp only
      exact abs_le.mpr ⟨by omega, by omega⟩

/-- Equivalence between `nextCCGTLevel g a = some g'` and admissibility with
`nextCCGTLevelAdmissible`. -/
theorem nextCCGTLevel_eq_some_iff {Gmax : ℕ} (g : Fin (Gmax + 1)) (a : RampAction)
    (g' : Fin (Gmax + 1)) :
    nextCCGTLevel g a = some g' ↔
      ∃ h : IsAdmissibleRampAction g a, nextCCGTLevelAdmissible g ⟨a, h⟩ = g' := by
  cases a <;> simp only [nextCCGTLevel, IsAdmissibleRampAction, nextCCGTLevelAdmissible]
  · split_ifs with h
    · constructor
      · intro heq; cases heq; exact ⟨h, rfl⟩
      · rintro ⟨_, rfl⟩; rfl
    · constructor
      · intro heq; cases heq
      · rintro ⟨h', _⟩; exact absurd h' h
  · constructor
    · intro heq; cases heq; exact ⟨trivial, rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  · split_ifs with h
    · constructor
      · intro heq; cases heq; exact ⟨h, rfl⟩
      · rintro ⟨_, rfl⟩; rfl
    · constructor
      · intro heq; cases heq
      · rintro ⟨h', _⟩; exact absurd h' h

/-- Induced periodic MDP transition kernel on `CCGTState m Gmax` driven by a periodic net-demand
Markov chain `Pnet` and un-clamped partial thermal ramp `nextCCGTLevel` (returning `0` on
forbidden boundary ramp actions). -/
@[expose] def ccgtTransition {m Gmax T : ℕ} (Pnet : Fin m → Fin m → ZMod T → ℝ)
    (s s' : CCGTState m Gmax) (t : ZMod T) (a : RampAction) : ℝ :=
  if nextCCGTLevel s.2 a = some s'.2 then Pnet s.1 s'.1 t else 0

/-- Definitional unfolding of `ccgtTransition`. -/
theorem ccgtTransition_def {m Gmax T : ℕ} (Pnet : Fin m → Fin m → ZMod T → ℝ)
    (s s' : CCGTState m Gmax) (t : ZMod T) (a : RampAction) :
    ccgtTransition Pnet s s' t a =
      if nextCCGTLevel s.2 a = some s'.2 then Pnet s.1 s'.1 t else 0 := rfl

private theorem ccgtTransition_of_admissible {m Gmax T : ℕ} (Pnet : Fin m → Fin m → ZMod T → ℝ)
    (s s' : CCGTState m Gmax) (t : ZMod T) (a : RampAction)
    (h : IsAdmissibleRampAction s.2 a) :
    ccgtTransition Pnet s s' t a =
      if s'.2 = nextCCGTLevelAdmissible s.2 ⟨a, h⟩ then Pnet s.1 s'.1 t else 0 := by
  rw [ccgtTransition_def]
  split_ifs with heq hs hs
  · rfl
  · obtain ⟨_, heq'⟩ := (nextCCGTLevel_eq_some_iff s.2 a s'.2).mp heq
    exact absurd heq'.symm hs
  · exact absurd ((nextCCGTLevel_eq_some_iff s.2 a s'.2).mpr ⟨h, hs.symm⟩) heq
  · rfl

private theorem ccgtTransition_of_not_admissible {m Gmax T : ℕ}
    (Pnet : Fin m → Fin m → ZMod T → ℝ) (s s' : CCGTState m Gmax) (t : ZMod T) (a : RampAction)
    (h : ¬ IsAdmissibleRampAction s.2 a) :
    ccgtTransition Pnet s s' t a = 0 := by
  rw [ccgtTransition_def]
  split_ifs with heq
  · obtain ⟨hadm, _⟩ := (nextCCGTLevel_eq_some_iff s.2 a s'.2).mp heq
    exact absurd hadm h
  · rfl

/-- Whenever `Pnet` is a periodic row-stochastic Markov kernel on `Fin m`, `ccgtTransition Pnet`
satisfies `IsAdmissiblePeriodicMDPTransition (ccgtAdmissibleActions m Gmax) T`. -/
theorem isPeriodicMDPTransition_ccgtTransition {m Gmax T : ℕ}
    {Pnet : Fin m → Fin m → ZMod T → ℝ}
    (hP_nn : ∀ q q' t, 0 ≤ Pnet q q' t)
    (hP_sum : ∀ q t, ∑ q' : Fin m, Pnet q q' t = 1) :
    IsAdmissiblePeriodicMDPTransition (ccgtAdmissibleActions m Gmax) T
      (ccgtTransition (Gmax := Gmax) Pnet) := by
  refine ⟨fun s s' t a ha ↦ ?_, fun s t a ha ↦ ?_⟩
  · rw [ccgtTransition_of_admissible _ _ _ _ _ ha]
    split_ifs <;> [exact hP_nn _ _ _; norm_num]
  · rw [Fintype.sum_prod_type]
    simp only [ccgtTransition_of_admissible _ _ _ _ _ ha, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact hP_sum s.1 t

/-- Product discrete measurable space instance on `CCGTState m Gmax × RampAction`. -/
scoped instance instDiscreteMeasurableSpaceCCGTStateProd (m Gmax : ℕ) :
    DiscreteMeasurableSpace (CCGTState m Gmax × RampAction) :=
  @MeasurableSingletonClass.toDiscreteMeasurableSpace _ _ inferInstance Finite.to_countable

/-- Unconditional existence of an optimal admissible LP occupation measure and
`T`-cyclostationary admissible trajectory law for any `m`-state, `Gmax`-unit CCGT backup MDP
(`[NeZero m] [NeZero T]`). -/
theorem exists_ccgt_optimal_cyclostationary_policy {m Gmax T : ℕ} [NeZero m] [NeZero T]
    {Pnet : Fin m → Fin m → ZMod T → ℝ}
    (hP_nn : ∀ q q' t, 0 ≤ Pnet q q' t)
    (hP_sum : ∀ q t, ∑ q' : Fin m, Pnet q q' t = 1)
    (c : CCGTState m Gmax → RampAction → ZMod T → ℝ) :
    ∃ (y : CCGTState m Gmax → RampAction → ZMod T → ℝ)
      (hP : IsAdmissiblePeriodicMDPTransition (ccgtAdmissibleActions m Gmax) T
        (ccgtTransition (Gmax := Gmax) Pnet))
      (hy : IsAdmissibleMDPLPFeasible (ccgtAdmissibleActions m Gmax)
        (ccgtTransition (Gmax := Gmax) Pnet) y),
      IsAdmissibleMDPLPOptimal (ccgtAdmissibleActions m Gmax)
        (ccgtTransition (Gmax := Gmax) Pnet) c y ∧
      let Q := admissibleMdpTrajectoryLaw (ccgtAdmissibleActions m Gmax) (fun _ ↦ RampAction.stay)
        (fun _ ↦ trivial) (ccgtTransition (Gmax := Gmax) Pnet) y hP hy
      IsCyclostationary (fun t (ω : ℕ → CCGTState m Gmax × RampAction) ↦ ω t) Q T ∧
        Q {ω | ∀ n, IsAdmissibleRampAction (ω n).1.2 (ω n).2} = 1 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  have hP := isPeriodicMDPTransition_ccgtTransition (Gmax := Gmax) hP_nn hP_sum
  obtain ⟨y, hy_opt⟩ :=
    exists_isAdmissibleMDPLPOptimal hP (k₀ := fun _ ↦ RampAction.stay) (fun _ ↦ trivial) c
  have hy : IsAdmissibleMDPLPFeasible (ccgtAdmissibleActions m Gmax)
      (ccgtTransition (Gmax := Gmax) Pnet) y := hy_opt.1
  have htraj := isCyclostationary_admissibleMdpTrajectoryLaw
    (fun _ ↦ RampAction.stay) (fun _ ↦ trivial) hP hy
  exact ⟨y, hP, hy, hy_opt, htraj.2.1, htraj.2.2⟩

/-- Seasonal (`(D * H)`-periodic) optimal admissible CCGT policies universally achieve cycle cost at
most that of any admissible diurnal-only (`H`-periodic) operation plan `liftSubperiodPolicy d₀`
across `D` days of `H` diurnal steps (Section 6, lines 798–845, Figures 6–7 & Table 1). -/
theorem ccgt_seasonal_opt_le_diurnal_only {m Gmax D H : ℕ} [NeZero D] [NeZero H]
    {Pnet : Fin m → Fin m → ZMod (D * H) → ℝ}
    {c : CCGTState m Gmax → RampAction → ZMod (D * H) → ℝ}
    {y : CCGTState m Gmax → RampAction → ZMod (D * H) → ℝ}
    (hy : IsAdmissibleMDPLPOptimal (ccgtAdmissibleActions m Gmax) (ccgtTransition Pnet) c y)
    {d₀ : CCGTState m Gmax → RampAction → ZMod H → ℝ}
    (hd₀ : IsAdmissiblePeriodicPolicy (ccgtAdmissibleActions m Gmax) H d₀)
    {μ : ZMod (D * H) → CCGTState m Gmax → ℝ}
    (hμ : IsCycleStationary
      (policyTransition (ccgtTransition Pnet) (liftSubperiodPolicy (T := D * H) d₀)) μ) :
    (∀ s a (n : ℕ),
        liftSubperiodPolicy (T := D * H) d₀ s a (n : ZMod (D * H)) = d₀ s a (n : ZMod H)) ∧
      mdpCycleCost c y ≤
        ∑ t : ZMod (D * H), ∑ s : CCGTState m Gmax,
          μ t s * policyStepCost c (liftSubperiodPolicy (T := D * H) d₀) t s :=
  mdpCycleCost_le_liftSubperiodPolicy_admissible (dvd_mul_left H D) hy hd₀ hμ

/-- Concrete seasonal `4`-state Markov net-demand transition kernel over `D = 2` seasons
(winter `t ∈ {0, 1}`, summer `t ∈ {2, 3}`) and `H = 2` diurnal phases (morning, afternoon):
summer morning (`t = 2`) transitions to peak afternoon net-demand state `3`, while all other steps
transition to baseline net-demand state `0` (modeling Section 6, lines 805–810). -/
def ccgtSeasonalPnet : Fin 4 → Fin 4 → ZMod 4 → ℝ :=
  fun _ q' t ↦ if t = 2 then (if q' = 3 then 1 else 0) else (if q' = 0 then 1 else 0)

/-- Physical state cost on `CCGTState 4 14`: unit fuel cost `g` per active `2000` MW CCGT plus
unserved peak-demand penalty `10` when net demand is at peak (`q = 3`) with `0` active thermal
backup (`g = 0`). -/
def ccgtSeasonalCost (s : CCGTState 4 14) (_a : RampAction) (_t : ZMod 4) : ℝ :=
  (s.2.1 : ℝ) + if s.1 = 3 ∧ s.2.1 = 0 then 10 else 0

/-- Benchmark `4`-periodic seasonal occupation trajectory on `CCGTState 4 14`: stays at `(0, 0)`
during winter (`t = 0, 1`), ramps up to `1` CCGT unit on summer morning (`t = 2`) to cover the
summer afternoon peak (`t = 3`), and ramps back down at `t = 3`. -/
def ccgtSeasonalPlanY (s : CCGTState 4 14) (a : RampAction) (t : ZMod 4) : ℝ :=
  if t = 0 then (if s = (0, 0) ∧ a = .stay then 1 else 0)
  else if t = 1 then (if s = (0, 0) ∧ a = .stay then 1 else 0)
  else if t = 2 then (if s = (0, 0) ∧ a = .rampUp then 1 else 0)
  else if s = (3, 1) ∧ a = .rampDown then 1 else 0

private theorem isAdmissiblePeriodicMDPTransition_ccgtSeasonalPnet :
    IsAdmissiblePeriodicMDPTransition (ccgtAdmissibleActions 4 14) 4
      (ccgtTransition (Gmax := 14) ccgtSeasonalPnet) := by
  refine isPeriodicMDPTransition_ccgtTransition (Gmax := 14)
    (fun _ _ _ ↦ by dsimp [ccgtSeasonalPnet]; split_ifs <;> norm_num) (fun _ t ↦ ?_)
  by_cases ht : t = 2 <;> simp [ccgtSeasonalPnet, ht]

private theorem isAdmissibleMDPLPFeasible_ccgtSeasonalPlanY :
    IsAdmissibleMDPLPFeasible (ccgtAdmissibleActions 4 14)
      (ccgtTransition (Gmax := 14) ccgtSeasonalPnet) ccgtSeasonalPlanY := by
  have ht4 : ∀ t : ZMod 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := fun t ↦ by
    fin_cases t
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hadm : ∀ s a t, ¬ ccgtAdmissibleActions 4 14 s a → ccgtSeasonalPlanY s a t = 0 := by
    intro s a t ha
    rcases ht4 t with rfl | rfl | rfl | rfl
    · simp only [ccgtSeasonalPlanY, ↓reduceIte]
      split_ifs with hs <;> [exact absurd (by rcases hs with ⟨_, rfl⟩; trivial) ha; rfl]
    · simp only [ccgtSeasonalPlanY, show (1 : ZMod 4) ≠ 0 by decide, ↓reduceIte]
      split_ifs with hs <;> [exact absurd (by rcases hs with ⟨_, rfl⟩; trivial) ha; rfl]
    · simp only [ccgtSeasonalPlanY, show (2 : ZMod 4) ≠ 0 by decide,
        show (2 : ZMod 4) ≠ 1 by decide, ↓reduceIte]
      split_ifs with hs
      · exact absurd (by
          rcases hs with ⟨hs, rfl⟩
          simp [hs, ccgtAdmissibleActions, IsAdmissibleRampAction]) ha
      · rfl
    · simp only [ccgtSeasonalPlanY, show (3 : ZMod 4) ≠ 0 by decide,
        show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide, ↓reduceIte]
      split_ifs with hs
      · exact absurd (by
          rcases hs with ⟨hs, rfl⟩
          simp [hs, ccgtAdmissibleActions, IsAdmissibleRampAction]) ha
      · rfl
  refine ⟨?_, hadm⟩
  rw [isMDPLPFeasible_iff]
  have sum_pair : ∀ (s₀ : CCGTState 4 14) (a₀ : RampAction),
      (∑ s : CCGTState 4 14, ∑ a : RampAction,
        if s = s₀ ∧ a = a₀ then (1 : ℝ) else 0) = 1 := fun s₀ a₀ ↦ by
    rw [Finset.sum_eq_single s₀]
    · rw [Finset.sum_eq_single a₀]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro s _ hs; exact Finset.sum_eq_zero fun a _ ↦ by simp [hs]
    · simp
  have sum_flow : ∀ (s₀ s' : CCGTState 4 14) (a₀ : RampAction) (t : ZMod 4),
      (∑ s : CCGTState 4 14, ∑ a : RampAction,
        (if s = s₀ ∧ a = a₀ then (1 : ℝ) else 0) * ccgtTransition ccgtSeasonalPnet s s' t a) =
        ccgtTransition ccgtSeasonalPnet s₀ s' t a₀ := fun s₀ s' a₀ t ↦ by
    rw [Finset.sum_eq_single s₀]
    · rw [Finset.sum_eq_single a₀]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro s _ hs; exact Finset.sum_eq_zero fun a _ ↦ by simp [hs]
    · simp
  have sum_act : ∀ (s₀ j : CCGTState 4 14) (a₀ : RampAction),
      (∑ a : RampAction, if j = s₀ ∧ a = a₀ then (1 : ℝ) else 0) =
        if j = s₀ then 1 else 0 := fun s₀ j a₀ ↦ by
    by_cases hj : j = s₀
    · subst hj
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · simp only [hj, false_and, ↓reduceIte, Finset.sum_const_zero]
  refine ⟨fun s a t ↦ by dsimp [ccgtSeasonalPlanY]; split_ifs <;> norm_num, fun t ↦ ?_,
    fun t j ↦ ?_⟩
  · rcases ht4 t with rfl | rfl | rfl | rfl
    · simpa [ccgtSeasonalPlanY] using sum_pair (0, 0) .stay
    · simpa [ccgtSeasonalPlanY, show (1 : ZMod 4) ≠ 0 by decide] using sum_pair (0, 0) .stay
    · simpa [ccgtSeasonalPlanY, show (2 : ZMod 4) ≠ 0 by decide,
        show (2 : ZMod 4) ≠ 1 by decide] using sum_pair (0, 0) .rampUp
    · simpa [ccgtSeasonalPlanY, show (3 : ZMod 4) ≠ 0 by decide,
        show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide] using
        sum_pair (3, 1) .rampDown
  · rcases ht4 t with rfl | rfl | rfl | rfl
    · have hL : (∑ a : RampAction, ccgtSeasonalPlanY j a (0 + 1)) =
          if j = (0, 0) then 1 else 0 := by
        simpa [ccgtSeasonalPlanY, show (1 : ZMod 4) ≠ 0 by decide] using sum_act (0, 0) j .stay
      have hR : (∑ s : CCGTState 4 14, ∑ a : RampAction,
          ccgtSeasonalPlanY s a 0 * ccgtTransition ccgtSeasonalPnet s j 0 a) =
          ccgtTransition ccgtSeasonalPnet (0, 0) j 0 .stay := by
        simpa [ccgtSeasonalPlanY] using sum_flow (0, 0) j .stay 0
      rw [hL, hR, ccgtTransition_of_admissible _ _ _ _ _ (isAdmissibleRampAction_stay _),
        nextCCGTLevelAdmissible_stay, ccgtSeasonalPnet]
      rcases j with ⟨q, g⟩
      simp only [Prod.mk.injEq, show (0 : ZMod 4) ≠ 2 by decide, ↓reduceIte]
      by_cases hq : q = 0 <;> by_cases hg : g = 0 <;> simp [hq, hg]
    · have hL : (∑ a : RampAction, ccgtSeasonalPlanY j a (1 + 1)) =
          if j = (0, 0) then 1 else 0 := by
        simpa [ccgtSeasonalPlanY, show (1 + 1 : ZMod 4) = 2 by decide,
          show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide] using
          sum_act (0, 0) j .rampUp
      have hR : (∑ s : CCGTState 4 14, ∑ a : RampAction,
          ccgtSeasonalPlanY s a 1 * ccgtTransition ccgtSeasonalPnet s j 1 a) =
          ccgtTransition ccgtSeasonalPnet (0, 0) j 1 .stay := by
        simpa [ccgtSeasonalPlanY, show (1 : ZMod 4) ≠ 0 by decide] using sum_flow (0, 0) j .stay 1
      rw [hL, hR, ccgtTransition_of_admissible _ _ _ _ _ (isAdmissibleRampAction_stay _),
        nextCCGTLevelAdmissible_stay, ccgtSeasonalPnet]
      rcases j with ⟨q, g⟩
      simp only [Prod.mk.injEq, show (1 : ZMod 4) ≠ 2 by decide, ↓reduceIte]
      by_cases hq : q = 0 <;> by_cases hg : g = 0 <;> simp [hq, hg]
    · have hL : (∑ a : RampAction, ccgtSeasonalPlanY j a (2 + 1)) =
          if j = (3, 1) then 1 else 0 := by
        simpa [ccgtSeasonalPlanY, show (2 + 1 : ZMod 4) = 3 by decide,
          show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
          show (3 : ZMod 4) ≠ 2 by decide] using sum_act (3, 1) j .rampDown
      have hR : (∑ s : CCGTState 4 14, ∑ a : RampAction,
          ccgtSeasonalPlanY s a 2 * ccgtTransition ccgtSeasonalPnet s j 2 a) =
          ccgtTransition ccgtSeasonalPnet (0, 0) j 2 .rampUp := by
        simpa [ccgtSeasonalPlanY, show (2 : ZMod 4) ≠ 0 by decide,
          show (2 : ZMod 4) ≠ 1 by decide] using sum_flow (0, 0) j .rampUp 2
      have hadm : IsAdmissibleRampAction (0 : Fin 15) .rampUp := by decide
      have hup : nextCCGTLevelAdmissible (0 : Fin 15) ⟨.rampUp, hadm⟩ = 1 := rfl
      rw [hL, hR, ccgtTransition_of_admissible _ _ _ _ _ hadm, hup, ccgtSeasonalPnet]
      rcases j with ⟨q, g⟩
      simp only [Prod.mk.injEq, ↓reduceIte]
      by_cases hq : q = 3 <;> by_cases hg : g = 1 <;> simp [hq, hg]
    · have hL : (∑ a : RampAction, ccgtSeasonalPlanY j a (3 + 1)) =
          if j = (0, 0) then 1 else 0 := by
        simpa [ccgtSeasonalPlanY, show (3 + 1 : ZMod 4) = 0 by decide] using sum_act (0, 0) j .stay
      have hR : (∑ s : CCGTState 4 14, ∑ a : RampAction,
          ccgtSeasonalPlanY s a 3 * ccgtTransition ccgtSeasonalPnet s j 3 a) =
          ccgtTransition ccgtSeasonalPnet (3, 1) j 3 .rampDown := by
        simpa [ccgtSeasonalPlanY, show (3 : ZMod 4) ≠ 0 by decide,
          show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide] using
          sum_flow (3, 1) j .rampDown 3
      have hadm : IsAdmissibleRampAction (1 : Fin 15) .rampDown := by decide
      have hdn : nextCCGTLevelAdmissible (1 : Fin 15) ⟨.rampDown, hadm⟩ = 0 := rfl
      rw [hL, hR, ccgtTransition_of_admissible _ _ _ _ _ hadm, hdn, ccgtSeasonalPnet]
      rcases j with ⟨q, g⟩
      simp only [Prod.mk.injEq, show (3 : ZMod 4) ≠ 2 by decide, ↓reduceIte]
      by_cases hq : q = 0 <;> by_cases hg : g = 0 <;> simp [hq, hg]

private theorem mdpCycleCost_ccgtSeasonalPlanY :
    mdpCycleCost ccgtSeasonalCost ccgtSeasonalPlanY = 1 := by
  have huniv4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have sum_pt : ∀ (s₀ : CCGTState 4 14) (a₀ : RampAction) (t : ZMod 4),
      (∑ s : CCGTState 4 14, ∑ a : RampAction,
        ccgtSeasonalCost s a t * (if s = s₀ ∧ a = a₀ then (1 : ℝ) else 0)) =
        ccgtSeasonalCost s₀ a₀ t := fun s₀ a₀ t ↦ by
    rw [Finset.sum_eq_single s₀]
    · rw [Finset.sum_eq_single a₀]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · intro s _ hs; exact Finset.sum_eq_zero fun a _ ↦ by simp [hs]
    · simp
  rw [mdpCycleCost_def, huniv4]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 : (∑ s, ∑ a, ccgtSeasonalCost s a 0 * ccgtSeasonalPlanY s a 0) = 0 := by
    simpa [ccgtSeasonalPlanY, ccgtSeasonalCost] using sum_pt (0, 0) .stay 0
  have h1 : (∑ s, ∑ a, ccgtSeasonalCost s a 1 * ccgtSeasonalPlanY s a 1) = 0 := by
    simpa [ccgtSeasonalPlanY, ccgtSeasonalCost, show (1 : ZMod 4) ≠ 0 by decide] using
      sum_pt (0, 0) .stay 1
  have h2 : (∑ s, ∑ a, ccgtSeasonalCost s a 2 * ccgtSeasonalPlanY s a 2) = 0 := by
    simpa [ccgtSeasonalPlanY, ccgtSeasonalCost, show (2 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 1 by decide] using sum_pt (0, 0) .rampUp 2
  have h3 : (∑ s, ∑ a, ccgtSeasonalCost s a 3 * ccgtSeasonalPlanY s a 3) = 1 := by
    simpa [ccgtSeasonalPlanY, ccgtSeasonalCost, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide] using
      sum_pt (3, 1) .rampDown 3
  linarith

/-- Non-degenerate intended-domain separation theorem on the `60`-state, `14`-CCGT backup model
`CCGTState 4 14` (`D = 2` seasons, `H = 2` diurnal phases, `T = 4`, Section 6, lines 798–845 &
Table 1): there exists an optimal `4`-periodic admissible seasonal CCGT policy achieving expected
cycle cost `1`, whereas *every* admissible diurnal-only (`2`-periodic) policy `d₀` under *every*
cycle-stationary law `μ` incurs expected cycle cost at least `2 > 1`. -/
theorem exists_ccgt_seasonal_strictly_beats_diurnal :
    ∃ y : CCGTState 4 14 → RampAction → ZMod 4 → ℝ,
      IsAdmissibleMDPLPOptimal (ccgtAdmissibleActions 4 14)
        (ccgtTransition ccgtSeasonalPnet) ccgtSeasonalCost y ∧
      mdpCycleCost ccgtSeasonalCost y = 1 ∧
      ∀ (d₀ : CCGTState 4 14 → RampAction → ZMod 2 → ℝ)
        (μ : ZMod 4 → CCGTState 4 14 → ℝ),
        IsAdmissiblePeriodicPolicy (ccgtAdmissibleActions 4 14) 2 d₀ →
        IsCycleStationary
          (policyTransition (ccgtTransition ccgtSeasonalPnet) (liftSubperiodPolicy (T := 4) d₀))
          μ →
          mdpCycleCost ccgtSeasonalCost y <
            ∑ t : ZMod 4, ∑ s : CCGTState 4 14,
              μ t s * policyStepCost ccgtSeasonalCost (liftSubperiodPolicy (T := 4) d₀) t s ∧
          2 ≤ ∑ t : ZMod 4, ∑ s : CCGTState 4 14,
              μ t s * policyStepCost ccgtSeasonalCost (liftSubperiodPolicy (T := 4) d₀) t s := by
  have hP := isAdmissiblePeriodicMDPTransition_ccgtSeasonalPnet
  obtain ⟨y, hy_opt⟩ := exists_isAdmissibleMDPLPOptimal hP (k₀ := fun _ ↦ RampAction.stay)
    (fun _ ↦ trivial) ccgtSeasonalCost
  have hy_feas : IsMDPLPFeasible (ccgtTransition ccgtSeasonalPnet) y := hy_opt.1.1
  have hy_le : mdpCycleCost ccgtSeasonalCost y ≤ 1 :=
    mdpCycleCost_ccgtSeasonalPlanY ▸
      hy_opt.2 ccgtSeasonalPlanY isAdmissibleMDPLPFeasible_ccgtSeasonalPlanY
  have hy_ge : 1 ≤ mdpCycleCost ccgtSeasonalCost y := by
    have hy_nn := (isMDPLPFeasible_iff.mp hy_feas).1
    have hy_sum3 := (isMDPLPFeasible_iff.mp hy_feas).2.1 3
    have hy_flow2 := (isMDPLPFeasible_iff.mp hy_feas).2.2 2
    have hq3 : ∀ (s : CCGTState 4 14), s.1 ≠ 3 → ∑ a : RampAction, y s a 3 = 0 := fun s hs ↦ by
      have hf := sub_eq_zero.mp (hy_flow2 s)
      rw [show (2 + 1 : ZMod 4) = 3 by decide] at hf
      rw [hf]
      exact Finset.sum_eq_zero fun s₀ _ ↦ Finset.sum_eq_zero fun a _ ↦ by
        rw [ccgtTransition_def]
        split_ifs <;> simp [ccgtSeasonalPnet, hs]
    have h1_le_c3 : ∀ (s : CCGTState 4 14) (a : RampAction), s.1 = 3 →
        1 ≤ ccgtSeasonalCost s a 3 := fun s a hs ↦ by
      rw [ccgtSeasonalCost]
      by_cases hg : s.2.1 = 0
      · simp [hs, hg]
      · have hpos : (1 : ℝ) ≤ (s.2.1 : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hg)
        split_ifs <;> linarith
    have hc_nn : ∀ (t : ZMod 4) (s : CCGTState 4 14) (a : RampAction),
        0 ≤ ccgtSeasonalCost s a t * y s a t := fun t s a ↦
      mul_nonneg (by dsimp [ccgtSeasonalCost]; split_ifs <;> positivity) (hy_nn s a t)
    have h3_le : ∑ s : CCGTState 4 14, ∑ a : RampAction, ccgtSeasonalCost s a 3 * y s a 3 ≤
        mdpCycleCost ccgtSeasonalCost y := by
      rw [mdpCycleCost_def]
      exact Finset.single_le_sum
        (fun t _ ↦ Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ hc_nn t s a)
        (Finset.mem_univ 3)
    have hsum3_le : (1 : ℝ) ≤
        ∑ s : CCGTState 4 14, ∑ a : RampAction, ccgtSeasonalCost s a 3 * y s a 3 := by
      rw [← hy_sum3]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      by_cases hs : s.1 = 3
      · exact Finset.sum_le_sum fun a _ ↦
          by simpa only [one_mul] using mul_le_mul_of_nonneg_right (h1_le_c3 s a hs) (hy_nn s a 3)
      · have hz := hq3 s hs
        have ha0 : ∀ a : RampAction, y s a 3 = 0 := fun a ↦
          le_antisymm (hz ▸ Finset.single_le_sum (fun b _ ↦ hy_nn s b 3) (Finset.mem_univ a))
            (hy_nn s a 3)
        simp [ha0]
    exact hsum3_le.trans h3_le
  have hy_eq : mdpCycleCost ccgtSeasonalCost y = 1 := le_antisymm hy_le hy_ge
  refine ⟨y, hy_opt, hy_eq, fun d₀ μ hd₀ hμ ↦ ?_⟩
  let d := liftSubperiodPolicy (T := 4) d₀
  have hd : IsAdmissiblePeriodicPolicy (ccgtAdmissibleActions 4 14) 4 d :=
    isAdmissiblePeriodicPolicy_liftSubperiodPolicy hd₀
  have hd_nn := (isPeriodicPolicy_iff.mp hd.1).1
  have hd_sum := (isPeriodicPolicy_iff.mp hd.1).2
  have hμ_nn := (isCycleStationary_iff.mp hμ).1
  have hμ_sum := (isCycleStationary_iff.mp hμ).2.1
  have hμ_step := (isCycleStationary_iff.mp hμ).2.2
  have hP_nn : ∀ s s' t a, 0 ≤ ccgtTransition (Gmax := 14) ccgtSeasonalPnet s s' t a := by
    intro s s' t a
    rw [ccgtTransition_def, ccgtSeasonalPnet]
    split_ifs <;> norm_num
  suffices hge2 : 2 ≤
      ∑ t : ZMod 4, ∑ s : CCGTState 4 14, μ t s * policyStepCost ccgtSeasonalCost d t s by
    exact ⟨by linarith, hge2⟩
  have hstep_cost : ∀ (t : ZMod 4) (s : CCGTState 4 14),
      policyStepCost ccgtSeasonalCost d t s = ccgtSeasonalCost s .stay 0 := fun t s ↦ by
    rw [policyStepCost_apply]
    have hc_const : ∀ a : RampAction, ccgtSeasonalCost s a t = ccgtSeasonalCost s .stay 0 :=
      fun _ ↦ rfl
    simp_rw [hc_const, ← Finset.sum_mul, hd_sum s t, one_mul]
  simp_rw [hstep_cost]
  have hμ0_zero : ∀ s : CCGTState 4 14, s.1 ≠ 0 → μ 0 s = 0 := fun s hs ↦ by
    have h := hμ_step 3 s
    rw [show (3 + 1 : ZMod 4) = 0 by decide] at h
    rw [h]
    exact Finset.sum_eq_zero fun s₀ _ ↦ by
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)
      rw [ccgtTransition_def]
      split_ifs <;> simp [ccgtSeasonalPnet, show (3 : ZMod 4) ≠ 2 by decide, hs]
  have hμ2_zero : ∀ s : CCGTState 4 14, s.1 ≠ 0 → μ 2 s = 0 := fun s hs ↦ by
    have h := hμ_step 1 s
    rw [show (1 + 1 : ZMod 4) = 2 by decide] at h
    rw [h]
    exact Finset.sum_eq_zero fun s₀ _ ↦ by
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)
      rw [ccgtTransition_def]
      split_ifs <;> simp [ccgtSeasonalPnet, show (1 : ZMod 4) ≠ 2 by decide, hs]
  have hμ3_zero : ∀ s : CCGTState 4 14, s.1 ≠ 3 → μ 3 s = 0 := fun s hs ↦ by
    have h := hμ_step 2 s
    rw [show (2 + 1 : ZMod 4) = 3 by decide] at h
    rw [h]
    exact Finset.sum_eq_zero fun s₀ _ ↦ by
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)
      rw [ccgtTransition_def]
      split_ifs <;> simp [ccgtSeasonalPnet, hs]
  let z : ZMod 4 → ℝ := fun t ↦ ∑ q : Fin 4, μ t (q, 0)
  have hz_nn : ∀ t, 0 ≤ z t := fun t ↦ Finset.sum_nonneg fun q _ ↦ hμ_nn t (q, 0)
  have hz_le : ∀ t, z t ≤ 1 := fun t ↦ by
    rw [← hμ_sum t, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun q _ ↦
      Finset.single_le_sum (fun g _ ↦ hμ_nn t (q, g)) (Finset.mem_univ 0)
  have hz0_eq : z 0 = μ 0 (0, 0) := by
    dsimp [z]; rw [Finset.sum_eq_single 0]
    · intro q _ hq; exact hμ0_zero (q, 0) hq
    · simp
  have hz2_eq : z 2 = μ 2 (0, 0) := by
    dsimp [z]; rw [Finset.sum_eq_single 0]
    · intro q _ hq; exact hμ2_zero (q, 0) hq
    · simp
  have hz3_eq : z 3 = μ 3 (3, 0) := by
    dsimp [z]; rw [Finset.sum_eq_single 3]
    · intro q _ hq; exact hμ3_zero (q, 0) hq
    · simp
  have h1_sub_z : ∀ t : ZMod 4,
      (∑ s : CCGTState 4 14, μ t s * (if s.2 = 0 then (0 : ℝ) else 1)) = 1 - z t := fun t ↦ by
    have htot := hμ_sum t
    rw [Fintype.sum_prod_type] at htot ⊢
    nth_rw 2 [← htot]
    dsimp [z]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ
        (fun g : Fin 15 ↦ μ t (q, g) * (if g = 0 then (0 : ℝ) else 1)) (Finset.mem_univ 0),
      ← Finset.add_sum_erase Finset.univ (fun g : Fin 15 ↦ μ t (q, g)) (Finset.mem_univ 0)]
    have hdiff : (∑ g ∈ Finset.univ.erase (0 : Fin 15),
        μ t (q, g) * (if g = 0 then (0 : ℝ) else 1)) =
        ∑ g ∈ Finset.univ.erase (0 : Fin 15), μ t (q, g) :=
      Finset.sum_congr rfl fun g hg ↦ by simp [Finset.ne_of_mem_erase hg]
    rw [hdiff]
    simp
  have hcost_ge : ∀ t : ZMod 4,
      1 - z t ≤ ∑ s : CCGTState 4 14, μ t s * ccgtSeasonalCost s .stay 0 := fun t ↦ by
    rw [← h1_sub_z t]
    refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ_nn t s)
    rw [ccgtSeasonalCost]
    by_cases hg : s.2 = 0
    · simp only [hg]; split_ifs <;> norm_num
    · have hpos : (1 : ℝ) ≤ (s.2.1 : ℝ) :=
        Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hg))
      simp only [hg, ↓reduceIte]; split_ifs <;> linarith
  have hcost3_ge :
      1 + 9 * z 3 ≤ ∑ s : CCGTState 4 14, μ 3 s * ccgtSeasonalCost s .stay 0 := by
    have h1 := h1_sub_z 3
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ((3 : Fin 4), (0 : Fin 15)))] at h1
    simp only [↓reduceIte, mul_zero, zero_add] at h1
    have hsplit : 1 + 9 * z 3 =
        μ 3 (3, 0) * 10 + ∑ s ∈ Finset.univ.erase ((3 : Fin 4), (0 : Fin 15)),
          μ 3 s * (if s.2 = 0 then (0 : ℝ) else 1) := by
      rw [h1, hz3_eq]; ring
    rw [hsplit, ← Finset.add_sum_erase Finset.univ _
      (Finset.mem_univ ((3 : Fin 4), (0 : Fin 15)))]
    refine add_le_add (by simp [ccgtSeasonalCost]) (Finset.sum_le_sum fun s _ ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hμ_nn 3 s)
    rw [ccgtSeasonalCost]
    by_cases hg : s.2 = 0
    · simp only [hg]; split_ifs <;> norm_num
    · have hpos : (1 : ℝ) ≤ (s.2.1 : ℝ) :=
        Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hg))
      simp only [hg, ↓reduceIte]; split_ifs <;> linarith
  let α : ℝ := d₀ (0, 0) .rampUp 0
  have hα_nn : 0 ≤ α := (isPeriodicPolicy_iff.mp hd₀.1).1 (0, 0) .rampUp 0
  have hα_le : α ≤ 1 := by
    have hsum := (isPeriodicPolicy_iff.mp hd₀.1).2 (0, 0) 0
    rw [← hsum]
    exact Finset.single_le_sum (fun a _ ↦ (isPeriodicPolicy_iff.mp hd₀.1).1 (0, 0) a 0)
      (Finset.mem_univ RampAction.rampUp)
  have hd0_eq : ∀ a : RampAction, d (0, 0) a 0 = d₀ (0, 0) a 0 := fun a ↦ by
    simp [d, liftSubperiodPolicy_apply]
  have hd2_eq : ∀ a : RampAction, d (0, 0) a 2 = d₀ (0, 0) a 0 := fun a ↦ by
    have hv : ((2 : ZMod 4).val : ZMod 2) = 0 := by decide
    simp [d, liftSubperiodPolicy_apply, hv]
  have hz1_bound : z 0 * α ≤ 1 - z 1 := by
    have h1 : μ 1 (0, 1) ≤ 1 - z 1 := by
      rw [← h1_sub_z 1]
      have hterm : μ 1 (0, 1) = μ 1 (0, 1) * (if (1 : Fin 15) = 0 then (0 : ℝ) else 1) := by
        simp [show (1 : Fin 15) ≠ 0 by decide]
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun s : CCGTState 4 14 ↦ μ 1 s * (if s.2 = 0 then (0 : ℝ) else 1))
        (fun s _ ↦ mul_nonneg (hμ_nn 1 s) (by split_ifs <;> norm_num))
        (Finset.mem_univ ((0 : Fin 4), (1 : Fin 15)))
    have h2 : z 0 * α ≤ μ 1 (0, 1) := by
      have hst := hμ_step 0 (0, 1)
      rw [zero_add] at hst
      rw [hst, hz0_eq]
      refine le_trans ?_ (Finset.single_le_sum
        (fun s₀ _ ↦ mul_nonneg (hμ_nn 0 s₀)
          (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hd_nn s₀ a 0) (hP_nn s₀ (0, 1) 0 a)))
        (Finset.mem_univ ((0 : Fin 4), (0 : Fin 15))))
      refine mul_le_mul_of_nonneg_left ?_ (hμ_nn 0 (0, 0))
      refine le_trans ?_ (Finset.single_le_sum
        (fun a _ ↦ mul_nonneg (hd_nn (0, 0) a 0) (hP_nn (0, 0) (0, 1) 0 a))
        (Finset.mem_univ RampAction.rampUp))
      have hadm : IsAdmissibleRampAction (0 : Fin 15) .rampUp := by decide
      have hup : nextCCGTLevelAdmissible (0 : Fin 15) ⟨.rampUp, hadm⟩ = 1 := rfl
      simp [hd0_eq, α, ccgtTransition_of_admissible _ (0, 0) (0, 1) 0 .rampUp hadm, hup,
        ccgtSeasonalPnet, show (0 : ZMod 4) ≠ 2 by decide]
    exact h2.trans h1
  have hz3_bound : z 2 * (1 - α) ≤ z 3 := by
    rw [hz3_eq, hz2_eq]
    have hst := hμ_step 2 (3, 0)
    rw [show (2 + 1 : ZMod 4) = 3 by decide] at hst
    rw [hst]
    refine le_trans ?_ (Finset.single_le_sum
      (fun s₀ _ ↦ mul_nonneg (hμ_nn 2 s₀)
        (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hd_nn s₀ a 2) (hP_nn s₀ (3, 0) 2 a)))
      (Finset.mem_univ ((0 : Fin 4), (0 : Fin 15))))
    refine mul_le_mul_of_nonneg_left ?_ (hμ_nn 2 (0, 0))
    have hunivA : (Finset.univ : Finset RampAction) = {.rampDown, .stay, .rampUp} := rfl
    have hact_sum : d₀ (0, 0) .rampDown 0 + d₀ (0, 0) .stay 0 + d₀ (0, 0) .rampUp 0 = 1 := by
      have hs := (isPeriodicPolicy_iff.mp hd₀.1).2 (0, 0) 0
      rw [hunivA, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton] at hs
      linarith
    have hd_dn : d₀ (0, 0) .rampDown 0 = 0 :=
      hd₀.2 (0, 0) .rampDown 0 (by simp [ccgtAdmissibleActions, IsAdmissibleRampAction])
    change 1 - α ≤
      ∑ a : RampAction, d (0, 0) a 2 * ccgtTransition ccgtSeasonalPnet (0, 0) (3, 0) 2 a
    rw [hunivA, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hnot_dn : ¬ IsAdmissibleRampAction (0 : Fin 15) .rampDown := by
      simp [IsAdmissibleRampAction]
    have hadm_up : IsAdmissibleRampAction (0 : Fin 15) .rampUp := by decide
    have hup : nextCCGTLevelAdmissible (0 : Fin 15) ⟨.rampUp, hadm_up⟩ = 1 := rfl
    simp only [hd2_eq,
      ccgtTransition_of_not_admissible _ (0, 0) (3, 0) 2 .rampDown hnot_dn,
      ccgtTransition_of_admissible _ (0, 0) (3, 0) 2 .stay (isAdmissibleRampAction_stay _),
      ccgtTransition_of_admissible _ (0, 0) (3, 0) 2 .rampUp hadm_up,
      nextCCGTLevelAdmissible_stay, hup, show (0 : Fin 15) ≠ 1 by decide, ↓reduceIte,
      ccgtSeasonalPnet, mul_one, mul_zero, add_zero, zero_add]
    linarith [show α = d₀ (0, 0) .rampUp 0 from rfl]
  have huniv4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc0 := hcost_ge 0
  have hc1 := hz1_bound.trans (hcost_ge 1)
  have hc2 := hcost_ge 2
  have hc3 := hcost3_ge
  have hz0_nn := hz_nn 0
  have hz0_le := hz_le 0
  have hz2_nn := hz_nn 2
  have hz2_le := hz_le 2
  have hpoly : 2 ≤ (1 - z 0) + z 0 * α + (1 - z 2) + (1 + 9 * (z 2 * (1 - α))) := by
    have hid : (1 - z 0) + z 0 * α + (1 - z 2) + (1 + 9 * (z 2 * (1 - α))) - 2 =
        (1 - z 0) * (1 - α) + (1 - z 2) * α + 8 * z 2 * (1 - α) := by ring
    have hp1 : 0 ≤ (1 - z 0) * (1 - α) := mul_nonneg (by linarith) (by linarith)
    have hp2 : 0 ≤ (1 - z 2) * α := mul_nonneg (by linarith) hα_nn
    have hp3 : 0 ≤ 8 * z 2 * (1 - α) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

end OffshoreWindCCGT

end Papers.arxiv_2409_10455
