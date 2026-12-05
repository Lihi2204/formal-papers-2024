module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio-Mario Daza-Escorcia and
   David Álvarez-Martínez, "A Matheuristic Multi-Start Algorithm for a Novel Static
   Repositioning Problem in Public Bike-Sharing Systems", arXiv:2407.17635 (v1),
   https://arxiv.org/abs/2407.17635v1 (DOI: 10.1007/978-3-031-62922-8_13).
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17635.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Phase I Randomized Multi-Start Single-Vehicle Construction (`arXiv:2407.17635v1`)

Formalization of Section `\label{sec:Randomized_Multi-Start_Algorithm}` and the single-vehicle
construction loop of Algorithm 2 of Julio-Mario Daza-Escorcia and David
Álvarez-Martínez (`arXiv:2407.17635v1`, `MIC2024-JMD.tex`):
partial station, depot, and vehicle state tracking (`\bar{d}_v`, `\bar{a}_v`, `\bar{p}^l`,
`\bar{a}^l`, `\bar{k}^l`, `\bar{p}^l_0`, `\bar{t}^l`), loading-instruction lists and retroactive
depot operative withdrawals (`MIC2024-JMD.tex:241`), feasible candidate sets $F$, lookahead move
quantities $\beta_v$ and $\alpha_v$, greedy
attraction ratios $\rho_v$, restricted candidate list (RCL) threshold
$\epsilon \rho_{\max} \le \rho_v \le \rho_{\max}$, and single-step transitions (`stepStation`,
`stepDepot`, `closeRoute`, `closeLoading`; the
terminating inner `WHILE |F| ≠ ∅` loop is in `Papers.arxiv_2407_17635.RMSLoop`, and
fleet-level `FOR ALL l ∈ L` folding is in `Papers.arxiv_2407_17635.RMSConstruct`).

## Main declarations

- **Partial RMS state and residual station sets**:
  `Papers.arxiv_2407_17635.RMSState`, `Papers.arxiv_2407_17635.RMSState.init`,
  `Papers.arxiv_2407_17635.RMSState.startInstance`,
  `Papers.arxiv_2407_17635.RMSState.IsValidState`,
  `Papers.arxiv_2407_17635.RMSState.isValidState_init`,
  `Papers.arxiv_2407_17635.RMSState.remDeficitStations`,
  `Papers.arxiv_2407_17635.RMSState.remSurplusStations`,
  `Papers.arxiv_2407_17635.RMSState.remBalancedStations`,
  `Papers.arxiv_2407_17635.RMSState.remDamagedStations`.
- **Candidate sets, move formulas, and ratios**:
  `Papers.arxiv_2407_17635.RMSState.rawStationCandidates`,
  `Papers.arxiv_2407_17635.RMSState.rawCandidates`,
  `Papers.arxiv_2407_17635.RMSState.moveOper`,
  `Papers.arxiv_2407_17635.RMSState.literalMoveDam`,
  `Papers.arxiv_2407_17635.RMSState.moveDam`,
  `Papers.arxiv_2407_17635.RMSState.filteredCandidates`,
  `Papers.arxiv_2407_17635.RMSState.ratio`, `Papers.arxiv_2407_17635.RMSState.maxRatio`,
  `Papers.arxiv_2407_17635.RMSState.rclCandidates`,
  `Papers.arxiv_2407_17635.RMSState.literalMoveDam_exceeds_vehicleCap_witness`,
  `Papers.arxiv_2407_17635.RMSState.rclCandidates_nonempty_of_filtered_nonempty`.
- **Route step, closing, loading invariants, and terminating `WHILE |F| ≠ ∅` loop**:
  `Papers.arxiv_2407_17635.RMSState.stepStation`, `Papers.arxiv_2407_17635.RMSState.stepDepot`,
  `Papers.arxiv_2407_17635.RMSState.closeRoute`,
  `Papers.arxiv_2407_17635.RMSState.closeLoading`,
  `Papers.arxiv_2407_17635.RMSState.stepStation_isValidState`,
  `Papers.arxiv_2407_17635.RMSState.stepDepot_isValidState`,
  `Papers.arxiv_2407_17635.RMSState.closeRoute_isClosed_and_feasible`,
  (loop invariants and `rmsVehicleLoop` live in `Papers.arxiv_2407_17635.RMSLoop`).

## Source correspondence

Corresponds to `MIC2024-JMD.tex` (`arXiv:2407.17635v1`),
Section `\label{sec:Randomized_Multi-Start_Algorithm}`:

- Partial construction state $(\bar{d}_v, \bar{a}_v, \bar{p}^l_0, \bar{p}^l, \bar{a}^l, \bar{t}^l,
  \bar{k}^l)$, loading instructions $y^l$, and residual station sets $\bar{V}_{def}, \bar{V}_{spl},
  \bar{V}_{bal}, \bar{V}_{dam}$: `RMSState`, `remDeficitStations`, `remSurplusStations`,
  `remBalancedStations`, `remDamagedStations`.
- Candidate set $F$,
  RCL $\epsilon \rho_{\max} \le \rho_v \le \rho_{\max}$, retroactive depot withdrawal at line 241,
  and inner `WHILE |F| ≠ ∅` loop of Algorithm `\label{alg.RMS}`:
  `rawCandidates`, `moveOper`, `literalMoveDam`, `moveDam`, `filteredCandidates`, `ratio`,
  `rclCandidates`, `stepStation`, `stepDepot`, `closeRoute`, `closeLoading`,
  `selectNextCandidate`, `rmsVehicleLoop`.

## Formalization Notes

In Equation `\label{eq:a_candidate}`, when $v \in F \cap \bar{V}_{def}$ with $|\bar{d}_v| >
\bar{p}^l$ and $\min\{\bar{p}^l_0, \bar{k}^l\} > 0$, the algorithm retroactively withdraws
$\Delta = \beta_v - \bar{p}^l > 0$ operative bikes at the last depot stop and unloads all
$\bar{p}^l + \Delta = \beta_v$ operative bikes at $v$, leaving $0$ operative bikes (not
$\bar{p}^l - \beta_v < 0$) on the vehicle. Using $k^l - \bar{p}^l - \bar{a}^l + \beta_v$ instead of
$k^l - \bar{p}^l - \bar{a}^l + \min\{\bar{p}^l, \beta_v\}$ overestimates remaining capacity by
$\Delta$ and allows $\bar{a}^l + \alpha_v > k^l$ (`literalMoveDam_exceeds_vehicleCap_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2407_17635

/-- Partial route and loading-instruction construction state for a vehicle `l : L` currently
stationed at stop `currentNode : Option V`. Tracks both the partial stop sequence `partialStops`
and the partial operative/damaged loading instructions (`partialOper`, `partialDam`), together with
the index `lastDepotIdx` of the most recent depot visit (where retroactive operative withdrawals
are added when serving deficit stations) and total depot operative bikes `depotUsed` reserved by
vehicle `l` so far. -/
@[ext]
structure RMSState {V L : Type*} (I : SSBRPInstance V L) where
  /-- Current active vehicle $l \in L$. -/
  vehicle : L
  /-- Last inserted node $u \in V_o$ on the current partial route. -/
  currentNode : Option V
  /-- Partial stop list built so far for vehicle `vehicle`. -/
  partialStops : List (Option V)
  /-- Partial operative loading instructions $B^l$ along `partialStops`. -/
  partialOper : List ℤ
  /-- Partial damaged loading instructions $A^l$ along `partialStops`. -/
  partialDam : List ℤ
  /-- Stop index in `partialStops` of the most recent visit to the depot `none`. -/
  lastDepotIdx : ℕ
  /-- Cumulative operative bikes withdrawn from the depot by `vehicle` so far. -/
  depotUsed : ℕ
  /-- Remaining station operative imbalance $\bar{d}_v$. -/
  remImbalance : V → ℤ
  /-- Remaining station damaged bike count $\bar{a}_v$. -/
  remDamaged : V → ℕ
  /-- Remaining depot operative bikes $\bar{p}^l_0$ available to vehicle `vehicle`. -/
  remDepotOper : ℕ
  /-- Current operative bikes $\bar{p}^l$ on vehicle `vehicle`. -/
  vehOper : ℕ
  /-- Current damaged bikes $\bar{a}^l$ on vehicle `vehicle`. -/
  vehDam : ℕ
  /-- Elapsed travel time $\bar{t}^l$ along `partialStops`. -/
  elapsedTime : ℝ
  /-- Minimum free lockers $\bar{k}^l$ on the leg since the last visit to the depot. -/
  minFreeSinceDepot : ℕ

namespace RMSState

variable {V L : Type*} {I : SSBRPInstance V L}

/-- Initial state for vehicle `l` starting at the depot `none` with empty load and initial
zero loading instruction `(0, 0)`, given remaining station imbalances `remImb`, remaining damaged
counts `remDam`, and remaining depot operative stock `remDepot`. -/
def init (I : SSBRPInstance V L) (l : L) (remImb : V → ℤ) (remDam : V → ℕ) (remDepot : ℕ) :
    RMSState I :=
  { vehicle := l, currentNode := none, partialStops := [none], partialOper := [0],
    partialDam := [0], lastDepotIdx := 0, depotUsed := 0, remImbalance := remImb,
    remDamaged := remDam, remDepotOper := remDepot, vehOper := 0, vehDam := 0,
    elapsedTime := 0, minFreeSinceDepot := I.vehicleCap l }

/-- Definitional formula for `RMSState.init`. -/
theorem init_def (I : SSBRPInstance V L) (l : L) (remImb : V → ℤ) (remDam : V → ℕ) (remDepot : ℕ) :
    init I l remImb remDam remDepot =
      { vehicle := l, currentNode := none, partialStops := [none], partialOper := [0],
        partialDam := [0], lastDepotIdx := 0, depotUsed := 0, remImbalance := remImb,
        remDamaged := remDam, remDepotOper := remDepot, vehOper := 0, vehDam := 0,
        elapsedTime := 0, minFreeSinceDepot := I.vehicleCap l } := rfl

/-- Initial state at the very start of RMS (`vehicle = l`, instance initial values). -/
def startInstance (I : SSBRPInstance V L) (l : L) : RMSState I :=
  init I l I.initImbalance I.stationInitDam I.depotInitOper

/-- Definitional formula for `RMSState.startInstance`. -/
theorem startInstance_def (I : SSBRPInstance V L) (l : L) :
    startInstance I l = init I l I.initImbalance I.stationInitDam I.depotInitOper := rfl

/-- Invariant capturing route, time, and load validity of an `RMSState` at vehicle `s.vehicle`:
the stop list is nonempty ending at `s.currentNode`, begins at `none`, its elapsed time equals
`listTravelTime`, $\bar{t}^l + t_{u,0} \le T$, vehicle load is within capacity $k^l$, and
$\bar{k}^l \le k^l - \bar{p}^l - \bar{a}^l$. -/
def IsValidState (s : RMSState I) : Prop :=
  s.partialStops.head? = some none ∧ s.partialStops.getLast? = some s.currentNode ∧
  s.elapsedTime = listTravelTime I.travelTime s.partialStops ∧
  s.elapsedTime + I.travelTime s.currentNode none ≤ I.maxTime ∧
  s.vehOper + s.vehDam ≤ I.vehicleCap s.vehicle ∧
  s.minFreeSinceDepot ≤ I.vehicleCap s.vehicle - s.vehOper - s.vehDam

/-- Definitional formula for `RMSState.IsValidState`. -/
theorem isValidState_def (s : RMSState I) :
    s.IsValidState =
      (s.partialStops.head? = some none ∧ s.partialStops.getLast? = some s.currentNode ∧
      s.elapsedTime = listTravelTime I.travelTime s.partialStops ∧
      s.elapsedTime + I.travelTime s.currentNode none ≤ I.maxTime ∧
      s.vehOper + s.vehDam ≤ I.vehicleCap s.vehicle ∧
      s.minFreeSinceDepot ≤ I.vehicleCap s.vehicle - s.vehOper - s.vehDam) := rfl

@[simp, grind =]
theorem isValidState_iff (s : RMSState I) :
    s.IsValidState ↔
      s.partialStops.head? = some none ∧ s.partialStops.getLast? = some s.currentNode ∧
      s.elapsedTime = listTravelTime I.travelTime s.partialStops ∧
      s.elapsedTime + I.travelTime s.currentNode none ≤ I.maxTime ∧
      s.vehOper + s.vehDam ≤ I.vehicleCap s.vehicle ∧
      s.minFreeSinceDepot ≤ I.vehicleCap s.vehicle - s.vehOper - s.vehDam := Iff.rfl

/-- `init` satisfies `IsValidState` whenever `I.IsWellPosed`. -/
theorem isValidState_init (hI : I.IsWellPosed) (l : L) (remImb : V → ℤ) (remDam : V → ℕ)
    (remDepot : ℕ) : (init I l remImb remDam remDepot).IsValidState :=
  ⟨rfl, rfl, by simp [init], by simpa [init, hI.travelTime_self] using hI.maxTime_pos.le,
    by simp [init], by simp [init]⟩

/-- Maximum operative bikes $\beta_v$ moved when inserting station `v` after `s.currentNode`. -/
def moveOper (s : RMSState I) (v : V) : ℕ :=
  if 0 ≤ s.remImbalance v then
    min (I.vehicleCap s.vehicle - s.vehOper - s.vehDam) (s.remImbalance v).toNat
  else
    min (s.vehOper + min s.remDepotOper s.minFreeSinceDepot) (- s.remImbalance v).toNat

/-- Definitional formula for `moveOper`. -/
theorem moveOper_def (s : RMSState I) (v : V) :
    s.moveOper v =
      if 0 ≤ s.remImbalance v then
        min (I.vehicleCap s.vehicle - s.vehOper - s.vehDam) (s.remImbalance v).toNat
      else
        min (s.vehOper + min s.remDepotOper s.minFreeSinceDepot)
          (- s.remImbalance v).toNat := rfl

/-- Unclamped damaged-bike lookahead formula adding `moveOper s v` on deficit stations
(`remImbalance v < 0`) without clamping by `s.vehOper`, which can exceed vehicle capacity when
`moveOper s v > s.vehOper`. -/
def literalMoveDam (s : RMSState I) (v : V) : ℕ :=
  let beta := s.moveOper v
  if 0 ≤ s.remImbalance v then
    min (I.vehicleCap s.vehicle - s.vehOper - s.vehDam - beta) (s.remDamaged v)
  else
    min (I.vehicleCap s.vehicle - s.vehOper - s.vehDam + beta) (s.remDamaged v)

/-- Definitional formula for `literalMoveDam`. -/
theorem literalMoveDam_def (s : RMSState I) (v : V) :
    s.literalMoveDam v =
      let beta := s.moveOper v
      if 0 ≤ s.remImbalance v then
        min (I.vehicleCap s.vehicle - s.vehOper - s.vehDam - beta) (s.remDamaged v)
      else
        min (I.vehicleCap s.vehicle - s.vehOper - s.vehDam + beta) (s.remDamaged v) := rfl

/-- Capacity-safe damaged-bike lookahead $\alpha_v$: on deficit stations, unloading
`beta = moveOper s v` frees `min s.vehOper beta` already-occupied slots on the current vehicle
(since any excess `beta - s.vehOper` was drawn retroactively at the last depot stop and unloaded
at `v`). -/
def moveDam (s : RMSState I) (v : V) : ℕ :=
  let beta := s.moveOper v
  if 0 ≤ s.remImbalance v then
    min (I.vehicleCap s.vehicle - s.vehOper - s.vehDam - beta) (s.remDamaged v)
  else
    min (I.vehicleCap s.vehicle - s.vehOper - s.vehDam + min s.vehOper beta) (s.remDamaged v)

/-- Definitional formula for `moveDam`. -/
theorem moveDam_def (s : RMSState I) (v : V) :
    s.moveDam v =
      let beta := s.moveOper v
      if 0 ≤ s.remImbalance v then
        min (I.vehicleCap s.vehicle - s.vehOper - s.vehDam - beta) (s.remDamaged v)
      else
        min (I.vehicleCap s.vehicle - s.vehOper - s.vehDam + min s.vehOper beta)
          (s.remDamaged v) := rfl

/-- When no retroactive depot withdrawal occurs (`s.moveOper v ≤ s.vehOper`), `literalMoveDam` and
`moveDam` coincide identically. -/
theorem literalMoveDam_eq_moveDam_of_le (s : RMSState I) {v : V}
    (hle : s.moveOper v ≤ s.vehOper) :
    s.literalMoveDam v = s.moveDam v := by
  simp only [literalMoveDam, moveDam]
  split_ifs
  · rfl
  · rw [min_eq_right hle]

/-- Capacity exceedance counterexample for `literalMoveDam` on a well-posed 3-station,
heterogeneous 2-vehicle instance (`Fin 3`, `Fin 2`, capacities `5` and `3`, strictly positive
off-diagonal travel times `sampleTravelTime`): at vehicle `0` (`k^0 = 5`, `\bar{p}^0 = 0`,
`\bar{a}^0 = 0`, `\bar{k}^0 = 5`, `\bar{p}^0_0 = 2`) and deficit station `1` (`\bar{d}_1 = -4`,
`\bar{a}_1 = 6`, `c_1 = 12`), `literalMoveDam` assigns $\alpha_1 = 6 > 5 = k^0$ damaged bikes,
whereas `moveDam` assigns $\alpha_1 = 5 \le k^0$. -/
theorem literalMoveDam_exceeds_vehicleCap_witness :
    ∃ (I : SSBRPInstance (Fin 3) (Fin 2)) (s : RMSState I),
      I.IsWellPosed ∧
      (∀ u w : Option (Fin 3), u ≠ w → 0 < I.travelTime u w) ∧
      I.vehicleCap 0 ≠ I.vehicleCap 1 ∧
      s.IsValidState ∧ s.remImbalance 1 < 0 ∧
      I.vehicleCap s.vehicle < s.vehDam + s.literalMoveDam 1 ∧
      s.vehDam + s.moveDam 1 ≤ I.vehicleCap s.vehicle := by
  let I : SSBRPInstance (Fin 3) (Fin 2) :=
    { sampleInstance with
      stationInitDam := fun
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => 6
        | ⟨2, _⟩ => 2 }
  have hwp := sampleInstance_isWellPosed
  have hI : I.IsWellPosed := by
    refine ⟨hwp.1, hwp.2.1, hwp.2.2.1, hwp.2.2.2.1, ?_, hwp.2.2.2.2.2.1,
      hwp.2.2.2.2.2.2.1, hwp.2.2.2.2.2.2.2.1, hwp.2.2.2.2.2.2.2.2.1,
      hwp.2.2.2.2.2.2.2.2.2.1, hwp.2.2.2.2.2.2.2.2.2.2.1, hwp.2.2.2.2.2.2.2.2.2.2.2⟩
    intro v; fin_cases v <;> decide
  let s := RMSState.startInstance I 0
  have hs : s.IsValidState := isValidState_init hI 0 _ _ _
  refine ⟨I, s, hI, fun u w h ↦ sampleInstance_travelTime_pos h, by decide, hs, ?_, ?_, ?_⟩
  · simp [s, startInstance, init, SSBRPInstance.initImbalance_def, I]
  · simp [s, startInstance, init, literalMoveDam, moveOper, SSBRPInstance.initImbalance_def, I]
  · simp [s, startInstance, init, moveDam, moveOper, SSBRPInstance.initImbalance_def, I]

/-- Candidate attraction ratio $\rho_v$ for tuning parameters `theta : ℝ` and `mu : ℝ`:
- for a station $v \in V$: $\frac{(\alpha_v + \beta_v)^\theta}{t_{u,v}} w_v$;
- for the depot $v = 0$: $\frac{\bar{a}^l}{t_{u,0}} \mu$. -/
noncomputable def ratio (s : RMSState I) (theta mu : ℝ) : Option V → ℝ
  | some v =>
      (((s.moveDam v + s.moveOper v : ℕ) : ℝ) ^ theta) /
        I.travelTime s.currentNode (some v) * I.stationWeight v
  | none =>
      (s.vehDam : ℝ) / I.travelTime s.currentNode none * mu

/-- Definitional formula for `ratio` at a station. -/
theorem ratio_some_def (s : RMSState I) (theta mu : ℝ) (v : V) :
    s.ratio theta mu (some v) =
      (((s.moveDam v + s.moveOper v : ℕ) : ℝ) ^ theta) /
        I.travelTime s.currentNode (some v) * I.stationWeight v := rfl

/-- Definitional formula for `ratio` at the depot. -/
theorem ratio_none_def (s : RMSState I) (theta mu : ℝ) :
    s.ratio theta mu none = (s.vehDam : ℝ) / I.travelTime s.currentNode none * mu := rfl

section CandidateSets

variable [Fintype V]

/-- Residual deficit stations $\bar{V}_{def} = \{v \in V \mid \bar{d}_v < 0\}$. -/
def remDeficitStations (s : RMSState I) : Finset V :=
  Finset.univ.filter fun v ↦ s.remImbalance v < 0

/-- Residual surplus stations $\bar{V}_{spl} = \{v \in V \mid \bar{d}_v > 0\}$. -/
def remSurplusStations (s : RMSState I) : Finset V :=
  Finset.univ.filter fun v ↦ 0 < s.remImbalance v

/-- Residual balanced stations $\bar{V}_{bal} = \{v \in V \mid \bar{d}_v = 0\}$. -/
def remBalancedStations (s : RMSState I) : Finset V :=
  Finset.univ.filter fun v ↦ s.remImbalance v = 0

/-- Residual damaged stations $\bar{V}_{dam} = \{v \in V \mid \bar{a}_v > 0\}$. -/
def remDamagedStations (s : RMSState I) : Finset V :=
  Finset.univ.filter fun v ↦ 0 < s.remDamaged v

@[simp, grind =]
theorem mem_remDeficitStations_iff (s : RMSState I) (v : V) :
    v ∈ s.remDeficitStations ↔ s.remImbalance v < 0 := by simp [remDeficitStations]

@[simp, grind =]
theorem mem_remSurplusStations_iff (s : RMSState I) (v : V) :
    v ∈ s.remSurplusStations ↔ 0 < s.remImbalance v := by simp [remSurplusStations]

@[simp, grind =]
theorem mem_remBalancedStations_iff (s : RMSState I) (v : V) :
    v ∈ s.remBalancedStations ↔ s.remImbalance v = 0 := by simp [remBalancedStations]

@[simp, grind =]
theorem mem_remDamagedStations_iff (s : RMSState I) (v : V) :
    v ∈ s.remDamagedStations ↔ 0 < s.remDamaged v := by simp [remDamagedStations]

/-- Station candidates reachable from `s.currentNode` and able to return to depot within
`I.maxTime`, with nonzero imbalance or damaged bikes and distinct from `s.currentNode`. -/
noncomputable def rawStationCandidates (s : RMSState I) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    (some v ≠ s.currentNode) ∧
    (v ∈ s.remDeficitStations ∨ v ∈ s.remSurplusStations ∨ v ∈ s.remDamagedStations) ∧
    s.elapsedTime + I.travelTime s.currentNode (some v) + I.travelTime (some v) none ≤
      I.maxTime

@[simp, grind =]
theorem mem_rawStationCandidates_iff (s : RMSState I) (v : V) :
    v ∈ s.rawStationCandidates ↔
      (some v ≠ s.currentNode) ∧
      (v ∈ s.remDeficitStations ∨ v ∈ s.remSurplusStations ∨ v ∈ s.remDamagedStations) ∧
      s.elapsedTime + I.travelTime s.currentNode (some v) + I.travelTime (some v) none ≤
        I.maxTime := by
  classical simp [rawStationCandidates]

/-- Full raw candidate set $F \subseteq V_o$ (stations from `rawStationCandidates` plus depot `none`
when `s.currentNode ≠ none` and `0 < s.vehDam`). -/
noncomputable def rawCandidates (s : RMSState I) : Finset (Option V) := by
  classical
  exact (s.rawStationCandidates.image some) ∪
    (if s.currentNode ≠ none ∧ 0 < s.vehDam then {none} else ∅)

@[simp, grind =]
theorem mem_rawCandidates_iff (s : RMSState I) (u : Option V) :
    u ∈ s.rawCandidates ↔
      match u with
      | none => s.currentNode ≠ none ∧ 0 < s.vehDam
      | some v => v ∈ s.rawStationCandidates := by
  classical
  cases u with
  | none =>
    simp only [rawCandidates, Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false,
      exists_false, false_or]
    split_ifs <;> simp [*]
  | some v =>
    simp only [rawCandidates, Finset.mem_union, Finset.mem_image, Option.some.injEq,
      exists_eq_right]
    split_ifs <;> simp

/-- Filtered candidate set obtained by excluding stations $v \in F \cap V$ with
$\beta_v + \alpha_v = 0$. -/
noncomputable def filteredCandidates (s : RMSState I) : Finset (Option V) := by
  classical
  exact s.rawCandidates.filter fun u ↦
    match u with
    | none => True
    | some v => 0 < s.moveOper v + s.moveDam v

@[simp, grind =]
theorem mem_filteredCandidates_iff (s : RMSState I) (u : Option V) :
    u ∈ s.filteredCandidates ↔
      u ∈ s.rawCandidates ∧
        match u with
        | none => True
        | some v => 0 < s.moveOper v + s.moveDam v := by
  classical simp [filteredCandidates]

/-- Under `I.IsWellPosed` and positive tuning parameters (`0 < mu`), `ratio` is strictly positive
on every candidate in `filteredCandidates` whenever distinct nodes have strictly positive travel
times. -/
theorem ratio_pos_of_mem_filteredCandidates (hI : I.IsWellPosed)
    (ht_pos : ∀ u w : Option V, u ≠ w → 0 < I.travelTime u w)
    {s : RMSState I} {theta mu : ℝ} (hmu : 0 < mu) {u : Option V}
    (hu : u ∈ s.filteredCandidates) :
    0 < s.ratio theta mu u := by
  rw [mem_filteredCandidates_iff] at hu
  rcases hu with ⟨hraw, hnonzero⟩
  cases u with
  | none =>
    rw [mem_rawCandidates_iff] at hraw; dsimp only at hraw
    rw [ratio_none_def]
    refine mul_pos (div_pos (Nat.cast_pos.mpr hraw.2) ?_) hmu
    exact ht_pos s.currentNode none hraw.1
  | some v =>
    rw [mem_rawCandidates_iff] at hraw; dsimp only at hraw
    rw [mem_rawStationCandidates_iff] at hraw
    have hpos_int : 0 < s.moveOper v + s.moveDam v := hnonzero
    have hpos_sum : 0 < ((s.moveDam v + s.moveOper v : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < s.moveDam v + s.moveOper v)
    rw [ratio_some_def]
    refine mul_pos (div_pos (Real.rpow_pos_of_pos hpos_sum theta) ?_) (hI.stationWeight_pos v)
    exact ht_pos s.currentNode (some v) hraw.1.symm

/-- Maximum ratio $\rho_{\max} = \max_{v \in F} \rho_v$ over a nonempty filtered candidate set. -/
noncomputable def maxRatio (s : RMSState I) (theta mu : ℝ)
    (hne : s.filteredCandidates.Nonempty) : ℝ :=
  (s.filteredCandidates.image (s.ratio theta mu)).max' (Finset.Nonempty.image hne _)

/-- Definitional formula for `maxRatio`. -/
theorem maxRatio_def (s : RMSState I) (theta mu : ℝ) (hne : s.filteredCandidates.Nonempty) :
    s.maxRatio theta mu hne =
      (s.filteredCandidates.image (s.ratio theta mu)).max' (Finset.Nonempty.image hne _) := rfl

/-- Restricted Candidate List (RCL) of filtered candidate nodes $v \in F$ satisfying
$\epsilon \cdot \rho_{\max} \le \rho_v \le \rho_{\max}$. -/
noncomputable def rclCandidates (s : RMSState I) (theta mu eps : ℝ)
    (hne : s.filteredCandidates.Nonempty) : Finset (Option V) := by
  classical
  exact s.filteredCandidates.filter fun u ↦
    eps * s.maxRatio theta mu hne ≤ s.ratio theta mu u ∧
      s.ratio theta mu u ≤ s.maxRatio theta mu hne

@[simp, grind =]
theorem mem_rclCandidates_iff (s : RMSState I) (theta mu eps : ℝ)
    (hne : s.filteredCandidates.Nonempty) (u : Option V) :
    u ∈ s.rclCandidates theta mu eps hne ↔
      u ∈ s.filteredCandidates ∧
      eps * s.maxRatio theta mu hne ≤ s.ratio theta mu u ∧
      s.ratio theta mu u ≤ s.maxRatio theta mu hne := by
  classical simp [rclCandidates]

/-- Any maximizer attaining `maxRatio` belongs to `rclCandidates` whenever `eps ≤ 1` and
`0 < mu`: hence `rclCandidates` is nonempty whenever `filteredCandidates` is nonempty. -/
theorem rclCandidates_nonempty_of_filtered_nonempty (hI : I.IsWellPosed)
    (ht_pos : ∀ u w : Option V, u ≠ w → 0 < I.travelTime u w)
    {s : RMSState I} {theta mu eps : ℝ} (hmu : 0 < mu) (heps : eps ≤ 1)
    (hne : s.filteredCandidates.Nonempty) :
    (s.rclCandidates theta mu eps hne).Nonempty := by
  classical
  let img := s.filteredCandidates.image (s.ratio theta mu)
  have himg : img.Nonempty := Finset.Nonempty.image hne _
  have hmem_img : s.maxRatio theta mu hne ∈ img := Finset.max'_mem img himg
  obtain ⟨u, hu_mem, hu_eq⟩ := Finset.mem_image.mp hmem_img
  refine ⟨u, (mem_rclCandidates_iff _ _ _ _ _ _).mpr ⟨hu_mem, ?_, le_of_eq hu_eq⟩⟩
  have hpos : 0 < s.maxRatio theta mu hne := by
    rw [← hu_eq]
    exact ratio_pos_of_mem_filteredCandidates hI ht_pos hmu hu_mem
  nlinarith

end CandidateSets

/-! ### Route Insertion, Retroactive Depot Adjustment, and Closing Transitions -/

/-- Insert station `v` into vehicle `s.vehicle`'s partial route and loading instructions:
- on surplus/balanced stations (`0 ≤ s.remImbalance v`), loads `+beta` operative bikes and `+alpha`
  damaged bikes;
- on deficit stations (`s.remImbalance v < 0`), retroactively adds `extraDepot = beta - s.vehOper`
  operative bikes at `s.lastDepotIdx` (`MIC2024-JMD.tex:241`), unloads `-beta` operative bikes at
  `v`, and loads `+alpha` damaged bikes at `v`;
updates remaining station imbalance, damaged bikes, depot stock, vehicle loads, elapsed travel
time, and minimum free lockers since the last depot stop. -/
noncomputable def stepStation (s : RMSState I) (v : V) : RMSState I := by
  classical
  exact
    let beta := s.moveOper v
    let alpha := s.moveDam v
    let extraDepot := if 0 ≤ s.remImbalance v then 0 else beta - s.vehOper
    let baseOper :=
      if 0 ≤ s.remImbalance v then s.partialOper
      else s.partialOper.set s.lastDepotIdx (s.partialOper.getD s.lastDepotIdx 0 + (extraDepot : ℤ))
    let stepOper : ℤ := if 0 ≤ s.remImbalance v then (beta : ℤ) else -(beta : ℤ)
    let newVehOper :=
      if 0 ≤ s.remImbalance v then s.vehOper + beta else s.vehOper - min s.vehOper beta
    let newMinFree :=
      if 0 ≤ s.remImbalance v then
        min s.minFreeSinceDepot (I.vehicleCap s.vehicle - newVehOper - (s.vehDam + alpha))
      else
        min (s.minFreeSinceDepot - extraDepot)
          (I.vehicleCap s.vehicle - newVehOper - (s.vehDam + alpha))
    { vehicle := s.vehicle, currentNode := some v, partialStops := s.partialStops ++ [some v],
      partialOper := baseOper ++ [stepOper], partialDam := s.partialDam ++ [(alpha : ℤ)],
      lastDepotIdx := s.lastDepotIdx, depotUsed := s.depotUsed + extraDepot,
      remImbalance := fun w ↦ if w = v then
          if 0 ≤ s.remImbalance v then s.remImbalance v - beta else s.remImbalance v + beta
        else s.remImbalance w,
      remDamaged := fun w ↦ if w = v then s.remDamaged v - alpha else s.remDamaged w,
      remDepotOper := s.remDepotOper - extraDepot, vehOper := newVehOper,
      vehDam := s.vehDam + alpha,
      elapsedTime := s.elapsedTime + I.travelTime s.currentNode (some v),
      minFreeSinceDepot := newMinFree }

/-- Definitional formula for `stepStation`. -/
theorem stepStation_def [DecidableEq V] (s : RMSState I) (v : V) :
    s.stepStation v =
      let beta := s.moveOper v
      let alpha := s.moveDam v
      let extraDepot := if 0 ≤ s.remImbalance v then 0 else beta - s.vehOper
      let baseOper :=
        if 0 ≤ s.remImbalance v then s.partialOper
        else s.partialOper.set s.lastDepotIdx
          (s.partialOper.getD s.lastDepotIdx 0 + (extraDepot : ℤ))
      let stepOper : ℤ := if 0 ≤ s.remImbalance v then (beta : ℤ) else -(beta : ℤ)
      let newVehOper :=
        if 0 ≤ s.remImbalance v then s.vehOper + beta else s.vehOper - min s.vehOper beta
      let newMinFree :=
        if 0 ≤ s.remImbalance v then
          min s.minFreeSinceDepot (I.vehicleCap s.vehicle - newVehOper - (s.vehDam + alpha))
        else
          min (s.minFreeSinceDepot - extraDepot)
            (I.vehicleCap s.vehicle - newVehOper - (s.vehDam + alpha))
      { vehicle := s.vehicle, currentNode := some v, partialStops := s.partialStops ++ [some v],
        partialOper := baseOper ++ [stepOper], partialDam := s.partialDam ++ [(alpha : ℤ)],
        lastDepotIdx := s.lastDepotIdx, depotUsed := s.depotUsed + extraDepot,
        remImbalance := fun w ↦ if w = v then
            if 0 ≤ s.remImbalance v then s.remImbalance v - beta else s.remImbalance v + beta
          else s.remImbalance w,
        remDamaged := fun w ↦ if w = v then s.remDamaged v - alpha else s.remDamaged w,
        remDepotOper := s.remDepotOper - extraDepot, vehOper := newVehOper,
        vehDam := s.vehDam + alpha,
        elapsedTime := s.elapsedTime + I.travelTime s.currentNode (some v),
        minFreeSinceDepot := newMinFree } := by
  ext <;> simp only [stepStation] <;> split_ifs <;> rfl

@[simp, grind =]
theorem stepStation_vehicle (s : RMSState I) (v : V) : (s.stepStation v).vehicle = s.vehicle := rfl
@[simp, grind =]
theorem stepStation_currentNode (s : RMSState I) (v : V) :
    (s.stepStation v).currentNode = some v := rfl
/-- Definitional formula for `stepStation` on `partialStops`. -/
@[simp, grind =]
theorem stepStation_partialStops (s : RMSState I) (v : V) :
    (s.stepStation v).partialStops = s.partialStops ++ [some v] := rfl

@[simp, grind =]
theorem stepStation_remImbalance [DecidableEq V] (s : RMSState I) (v w : V) :
    (s.stepStation v).remImbalance w =
      if w = v then
        if 0 ≤ s.remImbalance v then s.remImbalance v - s.moveOper v
        else s.remImbalance v + s.moveOper v
      else s.remImbalance w := by
  simp only [stepStation]; split_ifs <;> rfl

@[simp, grind =]
theorem stepStation_remDamaged [DecidableEq V] (s : RMSState I) (v w : V) :
    (s.stepStation v).remDamaged w =
      if w = v then s.remDamaged v - s.moveDam v else s.remDamaged w := by
  simp only [stepStation]; split_ifs <;> rfl

@[simp, grind =]
theorem stepStation_remDepotOper (s : RMSState I) (v : V) :
    (s.stepStation v).remDepotOper =
      s.remDepotOper - (if 0 ≤ s.remImbalance v then 0 else s.moveOper v - s.vehOper) := rfl
@[simp, grind =]
theorem stepStation_vehOper (s : RMSState I) (v : V) :
    (s.stepStation v).vehOper =
      if 0 ≤ s.remImbalance v then s.vehOper + s.moveOper v
      else s.vehOper - min s.vehOper (s.moveOper v) := rfl
@[simp, grind =]
theorem stepStation_vehDam (s : RMSState I) (v : V) :
    (s.stepStation v).vehDam = s.vehDam + s.moveDam v := rfl
@[simp, grind =]
theorem stepStation_elapsedTime (s : RMSState I) (v : V) :
    (s.stepStation v).elapsedTime = s.elapsedTime + I.travelTime s.currentNode (some v) := rfl
@[simp, grind =]
theorem stepStation_minFreeSinceDepot (s : RMSState I) (v : V) :
    (s.stepStation v).minFreeSinceDepot =
      let beta := s.moveOper v; let alpha := s.moveDam v
      if 0 ≤ s.remImbalance v then
        min s.minFreeSinceDepot (I.vehicleCap s.vehicle - (s.vehOper + beta) - (s.vehDam + alpha))
      else
        min (s.minFreeSinceDepot - (beta - s.vehOper))
          (I.vehicleCap s.vehicle - (s.vehOper - min s.vehOper beta) - (s.vehDam + alpha)) := by
  simp only [stepStation]; split_ifs <;> rfl

/-- Insert an intermediate depot stop `none` into vehicle `s.vehicle`'s partial route, unloading
all damaged bikes `-(s.vehDam : ℤ)` currently on board, recording `lastDepotIdx` at the newly
appended depot stop, and resetting `minFreeSinceDepot`. -/
def stepDepot (s : RMSState I) : RMSState I :=
  { s with
    currentNode := none, partialStops := s.partialStops ++ [none],
    partialOper := s.partialOper ++ [0], partialDam := s.partialDam ++ [-(s.vehDam : ℤ)],
    lastDepotIdx := s.partialStops.length, vehDam := 0,
    elapsedTime := s.elapsedTime + I.travelTime s.currentNode none,
    minFreeSinceDepot := I.vehicleCap s.vehicle - s.vehOper }

/-- Definitional formula for `stepDepot`. -/
theorem stepDepot_def (s : RMSState I) :
    s.stepDepot =
      { s with currentNode := none, partialStops := s.partialStops ++ [none],
               partialOper := s.partialOper ++ [0], partialDam := s.partialDam ++ [-(s.vehDam : ℤ)],
               lastDepotIdx := s.partialStops.length, vehDam := 0,
               elapsedTime := s.elapsedTime + I.travelTime s.currentNode none,
               minFreeSinceDepot := I.vehicleCap s.vehicle - s.vehOper } := rfl

/-- Close the partial route by returning to the depot `none`. -/
def closeRoute (s : RMSState I) : VehicleRoute V := ⟨s.partialStops ++ [none]⟩

/-- Definitional formula for `closeRoute`. -/
theorem closeRoute_def (s : RMSState I) : s.closeRoute = ⟨s.partialStops ++ [none]⟩ := rfl

@[simp, grind =]
theorem closeRoute_stops (s : RMSState I) : s.closeRoute.stops = s.partialStops ++ [none] := rfl

/-- Close the partial loading instructions by unloading all remaining operative bikes `-s.vehOper`
and damaged bikes `-s.vehDam` at the final depot stop. -/
def closeLoading (s : RMSState I) : VehicleLoading s.closeRoute.stops.length where
  oper i := (s.partialOper ++ [-(s.vehOper : ℤ)]).getD i.1 0
  dam i := (s.partialDam ++ [-(s.vehDam : ℤ)]).getD i.1 0

/-- Definitional formula for `closeLoading`. -/
theorem closeLoading_def (s : RMSState I) :
    s.closeLoading = ⟨fun i ↦ (s.partialOper ++ [-(s.vehOper : ℤ)]).getD i.1 0,
      fun i ↦ (s.partialDam ++ [-(s.vehDam : ℤ)]).getD i.1 0⟩ := rfl

/-- For any valid state `s` and station candidate `v ∈ s.rawStationCandidates`, `stepStation s v`
preserves `IsValidState` (route structure, travel-time feasibility $\le T$, capacity bound
$\bar{p}^l + \bar{a}^l \le k^l$, and $\bar{k}^l$ invariant). -/
theorem stepStation_isValidState [Fintype V]
    {s : RMSState I} (hs : s.IsValidState) {v : V} (hv : v ∈ s.rawStationCandidates) :
    (s.stepStation v).IsValidState := by
  rcases hs with ⟨hhead, hlast, htime, _, hcap, _⟩
  have hne : s.partialStops ≠ [] := fun hempty ↦ by rw [hempty] at hhead; simp at hhead
  have hv' := (mem_rawStationCandidates_iff s v).mp hv
  have hhead' : (s.stepStation v).partialStops.head? = some none := by
    simp only [stepStation]; cases hps : s.partialStops with
    | nil => contradiction
    | cons a rest => simpa [hps] using hhead
  have htime' : (s.stepStation v).elapsedTime =
      listTravelTime I.travelTime (s.stepStation v).partialStops := by
    simp only [stepStation]; rw [listTravelTime_concat_of_ne_nil I.travelTime hne (some v), ← htime]
    have hl : s.partialStops.getLast hne = s.currentNode :=
      (Option.some.inj (hlast ▸ List.getLast?_eq_some_getLast hne)).symm
    rw [hl]
  have hcap' : (s.stepStation v).vehOper + (s.stepStation v).vehDam ≤ I.vehicleCap s.vehicle := by
    simp only [stepStation, moveDam, moveOper]; split_ifs <;> omega
  have hk' : (s.stepStation v).minFreeSinceDepot ≤
      I.vehicleCap s.vehicle - (s.stepStation v).vehOper - (s.stepStation v).vehDam := by
    simp only [stepStation]; split_ifs <;> exact min_le_right _ _
  exact ⟨hhead', by simp [stepStation], htime', hv'.2.2, hcap', hk'⟩

/-- Inserting an intermediate depot visit via `stepDepot` preserves `IsValidState` (unloading
all damaged bikes and resetting `minFreeSinceDepot` to `I.vehicleCap s.vehicle - s.vehOper`). -/
theorem stepDepot_isValidState (hI : I.IsWellPosed) {s : RMSState I} (hs : s.IsValidState) :
    s.stepDepot.IsValidState := by
  rcases hs with ⟨hhead, hlast, htime, hret, hcap, _⟩
  have hne : s.partialStops ≠ [] := fun hempty ↦ by rw [hempty] at hhead; simp at hhead
  have hhead' : s.stepDepot.partialStops.head? = some none := by
    simp only [stepDepot]; cases hps : s.partialStops with
    | nil => contradiction
    | cons a rest => simpa [hps] using hhead
  have htime' : s.stepDepot.elapsedTime = listTravelTime I.travelTime s.stepDepot.partialStops := by
    simp only [stepDepot]; rw [listTravelTime_concat_of_ne_nil I.travelTime hne none, ← htime]
    have hl : s.partialStops.getLast hne = s.currentNode :=
      (Option.some.inj (hlast ▸ List.getLast?_eq_some_getLast hne)).symm
    rw [hl]
  have hret' : s.stepDepot.elapsedTime + I.travelTime s.stepDepot.currentNode none ≤ I.maxTime := by
    simpa [stepDepot, hI.travelTime_self] using hret
  exact ⟨hhead', by simp [stepDepot], htime', hret', by simp only [stepDepot, add_zero]; omega,
    by simp [stepDepot]⟩

/-- Closing any valid state `s` produces a closed route satisfying the route time limit
`I.maxTime`. -/
theorem closeRoute_isClosed_and_feasible {s : RMSState I} (hs : s.IsValidState) :
    s.closeRoute.IsClosed ∧ s.closeRoute.travelTime I ≤ I.maxTime := by
  rcases hs with ⟨hhead, hlast, htime, hret, _, _⟩
  have hne : s.partialStops ≠ [] := fun hempty ↦ by rw [hempty] at hhead; simp at hhead
  have hlen1 : 1 ≤ s.partialStops.length := List.length_pos_of_ne_nil hne
  refine ⟨⟨by simp; omega, ?_, by simp⟩, ?_⟩
  · simp only [closeRoute]
    cases hps : s.partialStops with
    | nil => contradiction
    | cons a rest => simpa [hps] using hhead
  · simp only [closeRoute, VehicleRoute.travelTime_def]
    rw [listTravelTime_concat_of_ne_nil I.travelTime hne none, ← htime]
    have hl : s.partialStops.getLast hne = s.currentNode :=
      (Option.some.inj (hlast ▸ List.getLast?_eq_some_getLast hne)).symm
    rwa [hl]


end RMSState

end Papers.arxiv_2407_17635
