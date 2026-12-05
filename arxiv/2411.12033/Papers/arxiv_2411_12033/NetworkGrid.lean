module

/- Source paper attribution (adapted work):
   Title: GO Competition Challenge 3: Problem, Solvers, and Solution Analysis
   Authors: Jesse T. Holzer, Stephen Elbert, Hans Mittelmann, Richard O'Neill, HyungSeon Oh
   Source: https://arxiv.org/abs/2411.12033 (arXiv:2411.12033, 2024-11-18)
   Copyright (c) 2024 the authors, retained under CC BY 4.0.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Distributed without warranties (CC BY 4.0 Section 5).
   This Lean 4 module is an AI-generated adapted formalization derived from the source paper.
   No endorsement by the original authors or licensors is implied. -/

public import PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus
public import Mathlib.Basic.Complex.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Power Grid Network Data Structures, Device Partitions, and Graph Laplacian Solvability

This module formalizes the static network topology, device classification, parameter structure,
contingency connectivity graphs, and weighted-graph Poisson/Fredholm solvability underlying the
ARPA-E GO Competition Challenge 3 security-constrained AC optimal power flow and unit commitment
formulation in Jesse T. Holzer, Stephen Elbert, Hans Mittelmann, Richard O'Neill, and HyungSeon Oh,
*GO Competition Challenge 3: Problem, Solvers, and Solution Analysis* (`arXiv:2411.12033`).

## Main declarations

- **Time-step indexing**: `Papers.arxiv_2411_12033.prevOrInit`, `prevOrInit_zero`,
  `prevOrInit_succ`, `prevOrInit_apply_zero`, `prevOrInit_apply_pos`.
- **Network model and device partitions**: `Papers.arxiv_2411_12033.DeviceKind`,
  `Papers.arxiv_2411_12033.GridNetwork`, partitioned device sets (`GridNetwork.prDevs`,
  `GridNetwork.csDevs`, `GridNetwork.shDevs`, `GridNetwork.acDevs`, `GridNetwork.dcDevs`,
  `GridNetwork.nonBranchDevs`, `GridNetwork.branchDevs`, `GridNetwork.busDevs`,
  `GridNetwork.fromBranches`, `GridNetwork.toBranches`, `GridNetwork.inServiceDevs`,
  `GridNetwork.prInZone`, `GridNetwork.prCsInZone`), pairwise disjointness, union coverage
  `nonBranchDevs_union_branchDevs`, and sum-reindexing identities
  (`sum_busDevs_inter_eq_sum_nonBranch`, `sum_fromBranches_inter_eq_sum_branch`,
  `sum_toBranches_inter_eq_sum_branch`, `sum_busDevs_eq_sum_nonBranch`,
  `sum_fromBranches_eq_sum_branch`, `sum_toBranches_eq_sum_branch`).
- **Standing network predicates**: `Papers.arxiv_2411_12033.uniformSlackFactor`,
  `Papers.arxiv_2411_12033.IsUniformSlack`, `Papers.arxiv_2411_12033.IsConsistentSusceptance`,
  `Papers.arxiv_2411_12033.IsBranchOutage`, `Papers.arxiv_2411_12033.IsPositiveDurations`,
  `Papers.arxiv_2411_12033.IsPassiveNetwork`, `sum_slackFactor_eq_one_of_isUniformSlack`.
- **Active connectivity graphs and AC weights**: `Papers.arxiv_2411_12033.baseActiveGraph`,
  `Papers.arxiv_2411_12033.ctgActiveGraph`, `Papers.arxiv_2411_12033.ctgActiveACGraph`,
  `Papers.arxiv_2411_12033.ctgACWeight`, `isGraphWeight_ctgACWeight`,
  `supportGraph_ctgACWeight_eq_ctgActiveACGraph`.
- **Weighted-graph Poisson/Fredholm theorem and finite witnesses**:
  `Papers.arxiv_2411_12033.WeightedGraph.range_graphLaplacianCLM_eq_zeroSumSubmodule`,
  `Papers.arxiv_2411_12033.WeightedGraph.exists_graphLaplacian_eq_iff_sum_eq_zero`,
  `Papers.arxiv_2411_12033.WeightedGraph.existsUniqueShift_graphLaplacian_eq`,
  `Papers.arxiv_2411_12033.WeightedGraph.existsUniqueShift_fin3_weightedPath_witness`,
  `Papers.arxiv_2411_12033.exists_fin3_gridNetwork_ctgLaplacian_witness`.

## Source correspondence

Corresponds to `main.tex`:
- Section 5.1 (Nomenclature, lines 236–385) and Section 5.2 (Sets and indices, lines 387–390):
  `DeviceKind`, `GridNetwork`, partitioned device finsets, and standing predicates.
- Sections 5.4, 5.6, and 5.11 (Time transitions, lines 437, 491, 652, 655, 693): `prevOrInit`.
- Section 5.8 (Security constraints, lines 562–586) and Section 5.9 (Connectivity constraints,
  lines 588–590): `baseActiveGraph`, `ctgActiveGraph`, `ctgActiveACGraph`, `ctgACWeight`,
  `Papers.arxiv_2411_12033.WeightedGraph.range_graphLaplacianCLM_eq_zeroSumSubmodule`,
  `Papers.arxiv_2411_12033.WeightedGraph.existsUniqueShift_graphLaplacian_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2411_12033

/-! ### Time-Step Previous-or-Initial Helper -/

section TimeIndexing

/-- Value of a time-indexed sequence `x : Fin nTime → α` at the previous time interval `t - 1`
when `0 < (t : ℕ)`, or the pre-horizon initial value `x0` when `(t : ℕ) = 0`. -/
def prevOrInit {α : Type*} {nTime : ℕ} (x : Fin nTime → α) (x0 : α) (t : Fin nTime) : α :=
  if 0 < (t : ℕ) then x ⟨t.1 - 1, by omega⟩ else x0

lemma prevOrInit_def {α : Type*} {nTime : ℕ} (x : Fin nTime → α) (x0 : α) (t : Fin nTime) :
    prevOrInit x x0 t = if 0 < (t : ℕ) then x ⟨t.1 - 1, by omega⟩ else x0 := rfl

@[simp] theorem prevOrInit_zero {α : Type*} {nTime : ℕ} (x : Fin nTime → α) (x0 : α)
    (ht : 0 < nTime) :
    prevOrInit x x0 ⟨0, ht⟩ = x0 := by
  simp [prevOrInit_def]

@[simp] theorem prevOrInit_succ {α : Type*} {nTime : ℕ} (x : Fin nTime → α) (x0 : α) (k : ℕ)
    (hk : k + 1 < nTime) :
    prevOrInit x x0 ⟨k + 1, hk⟩ = x ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp [prevOrInit_def]

/-- Evaluation of `prevOrInit` at the initial time index `(t : ℕ) = 0`. -/
theorem prevOrInit_apply_zero {α : Type*} {nTime : ℕ} (x : Fin nTime → α) (x0 : α)
    {t : Fin nTime} (ht : (t : ℕ) = 0) :
    prevOrInit x x0 t = x0 := by
  simp [prevOrInit_def, ht]

/-- Evaluation of `prevOrInit` at any positive time index `0 < (t : ℕ)`. -/
theorem prevOrInit_apply_pos {α : Type*} {nTime : ℕ} (x : Fin nTime → α) (x0 : α)
    {t : Fin nTime} (ht : 0 < (t : ℕ)) :
    prevOrInit x x0 t = x ⟨t.1 - 1, by omega⟩ := by
  simp [prevOrInit_def, ht]

end TimeIndexing

/-! ### Device Classification and Grid Network Structure -/

/-- Partition of grid-connected devices $J$ into producers $J^{pr}$, consumers $J^{cs}$,
shunts $J^{sh}$, AC branches $J^{ac}$, and DC branches $J^{dc}$. -/
inductive DeviceKind
  /-- Producing device $j \in J^{pr}$ (e.g., generator). -/
  | producer
  /-- Consuming device $j \in J^{cs}$ (e.g., load). -/
  | consumer
  /-- Shunt device $j \in J^{sh}$. -/
  | shunt
  /-- AC transmission branch $j \in J^{ac}$. -/
  | acBranch
  /-- DC transmission branch $j \in J^{dc}$. -/
  | dcBranch
  deriving DecidableEq, Repr

/-- Complete static network topology, device classification, scheduling windows, technical limits,
admittances, and cost parameters of a security-constrained AC unit commitment instance over
`nTime` intervals. -/
@[ext]
structure GridNetwork (Bus Device Contingency Zone Constraint : Type*) (nTime : ℕ) where
  /-- Device kind partitioning $J$ into $J^{pr}, J^{cs}, J^{sh}, J^{ac}, J^{dc}$. -/
  deviceKind : Device → DeviceKind
  /-- Connection bus $i_j \in I$ of non-branch device $j$. -/
  busOf : Device → Bus
  /-- From bus $i^{fr}_j \in I$ of branch $j$. -/
  fromBus : Device → Bus
  /-- To bus $i^{to}_j \in I$ of branch $j$. -/
  toBus : Device → Bus
  /-- Single branch $j^{out}_k \in J$ outaged in contingency $k$. -/
  outagedBranch : Contingency → Device
  /-- Devices $J_n \subset J$ contributing to reserve zone $n$. -/
  inZoneDevs : Zone → Finset Device
  /-- Must-run time intervals $T^{on}_j \subset T$ for producing or consuming device $j$. -/
  mustRun : Device → Finset (Fin nTime)
  /-- Forced-outage intervals $T^{off}_j \subset T$ for producing or consuming device $j$. -/
  forcedOutage : Device → Finset (Fin nTime)
  /-- Minimum-downtime lookback window $T^{su}_{jt} \subset T$. -/
  downtimeWindow : Device → Fin nTime → Finset (Fin nTime)
  /-- Minimum-uptime lookback window $T^{sd}_{jt} \subset T$. -/
  uptimeWindow : Device → Fin nTime → Finset (Fin nTime)
  /-- Maximum-startups constraints $E^{su}_j \subset E$ on device $j$. -/
  suConstraints : Device → Finset Constraint
  /-- Maximum-shutdowns constraints $E^{sd}_j \subset E$ on device $j$. -/
  sdConstraints : Device → Finset Constraint
  /-- Multi-interval total energy constraints $E^{en}_j \subset E$ on device $j$. -/
  enConstraints : Device → Finset Constraint
  /-- Startup-count window $T^{su}_e \subset T$ for constraint $e$. -/
  suWindow : Constraint → Finset (Fin nTime)
  /-- Shutdown-count window $T^{sd}_e \subset T$ for constraint $e$. -/
  sdWindow : Constraint → Finset (Fin nTime)
  /-- Initial discrete status $U^0_j \in \mathbb{Z}$ prior to the horizon. -/
  initStatus : Device → ℤ
  /-- Minimum activated step count $U^{min}_j \in \mathbb{Z}$ for shunt $j$. -/
  shuntMin : Device → ℤ
  /-- Maximum activated step count $U^{max}_j \in \mathbb{Z}$ for shunt $j$. -/
  shuntMax : Device → ℤ
  /-- Minimum winding ratio $\tau^{min}_j$ of AC branch $j$. -/
  tauMin : Device → ℝ
  /-- Maximum winding ratio $\tau^{max}_j$ of AC branch $j$. -/
  tauMax : Device → ℝ
  /-- Minimum phase-angle shift $\theta^{min}_j$ of AC branch $j$. -/
  phiMin : Device → ℝ
  /-- Maximum phase-angle shift $\theta^{max}_j$ of AC branch $j$. -/
  phiMax : Device → ℝ
  /-- Maximum bidirectional real power flow $P^{max}_j$ on DC branch $j$. -/
  dcPMax : Device → ℝ
  /-- Minimum reactive power flow $Q^{min,fr}_j$ into DC branch $j$ at the from bus. -/
  dcQMinFr : Device → ℝ
  /-- Maximum reactive power flow $Q^{max,fr}_j$ into DC branch $j$ at the from bus. -/
  dcQMaxFr : Device → ℝ
  /-- Minimum reactive power flow $Q^{min,to}_j$ into DC branch $j$ at the to bus. -/
  dcQMinTo : Device → ℝ
  /-- Maximum reactive power flow $Q^{max,to}_j$ into DC branch $j$ at the to bus. -/
  dcQMaxTo : Device → ℝ
  /-- Minimum voltage magnitude $V^{min}_i$ at bus $i$. -/
  vMin : Bus → ℝ
  /-- Maximum voltage magnitude $V^{max}_i$ at bus $i$. -/
  vMax : Bus → ℝ
  /-- Maximum startups $U^{su,max}_{je}$ allowed by constraint $e$ for device $j$. -/
  suMax : Device → Constraint → ℤ
  /-- Maximum shutdowns $U^{sd,max}_{je}$ allowed by constraint $e$ for device $j$. -/
  sdMax : Device → Constraint → ℤ
  /-- Minimum real power $P^{min}_{jt}$ when device $j$ is online in interval $t$. -/
  pMin : Device → Fin nTime → ℝ
  /-- Maximum real power $P^{max}_{jt}$ when device $j$ is online in interval $t$. -/
  pMax : Device → Fin nTime → ℝ
  /-- Minimum reactive power $Q^{min}_{jt}$ when device $j$ is online in interval $t$. -/
  qMin : Device → Fin nTime → ℝ
  /-- Maximum reactive power $Q^{max}_{jt}$ when device $j$ is online in interval $t$. -/
  qMax : Device → Fin nTime → ℝ
  /-- Maximum reserve provision $P^{rsv,max}_{jt}$ of device $j$ in interval $t$. -/
  rsvMax : Device → Fin nTime → ℝ
  /-- Initial pre-horizon real power $P^0_j$ of device $j$. -/
  initPower : Device → ℝ
  /-- Online ramp-up rate $P^{ru}_j$ of device $j$. -/
  rampUp : Device → ℝ
  /-- Online ramp-down rate $P^{rd}_j$ of device $j$. -/
  rampDown : Device → ℝ
  /-- Startup ramp-up rate $P^{su}_j$ of device $j$. -/
  rampSu : Device → ℝ
  /-- Shutdown ramp-down rate $P^{sd}_j$ of device $j$. -/
  rampSd : Device → ℝ
  /-- Step complex admittance to ground $Y^{sh}_j$ of shunt $j$. -/
  yShunt : Device → ℂ
  /-- Series complex admittance $Y^{sr}_j$ of AC branch $j$. -/
  ySeries : Device → ℂ
  /-- Complex admittance to ground $Y^{fr}_j$ at the from bus of AC branch $j$. -/
  yFrom : Device → ℂ
  /-- Complex admittance to ground $Y^{to}_j$ at the to bus of AC branch $j$. -/
  yTo : Device → ℂ
  /-- Series susceptance $B^{sr}_j$ of AC branch $j$. -/
  bSeries : Device → ℝ
  /-- Post-contingency real-power slack distribution factor $\alpha_i$ at bus $i$. -/
  slackFactor : Bus → ℝ
  /-- Duration $D_t$ of time interval $t$. -/
  duration : Fin nTime → ℝ
  /-- Marginal reserve cost $C^{rsv}_j$ of device $j$. -/
  rsvCost : Device → ℝ
  /-- Fixed startup cost $C^{su}_j$ of device $j$. -/
  suCost : Device → ℝ
  /-- Fixed shutdown cost $C^{sd}_j$ of device $j$. -/
  sdCost : Device → ℝ
  /-- Fixed commitment (no-load) cost $C^{on}_j$ of device $j$. -/
  onCost : Device → ℝ
  /-- Real power imbalance penalty coefficient $C^p$. -/
  pPenalty : ℝ
  /-- Reactive power imbalance penalty coefficient $C^q$. -/
  qPenalty : ℝ
  /-- AC branch overload penalty coefficient $C^s$. -/
  sPenalty : ℝ
  /-- AC branch switching cost coefficient $C^{sw}$. -/
  swCost : ℝ
  /-- Multi-interval energy constraint violation penalty coefficient $C^{en}$. -/
  enPenalty : ℝ
  /-- Reserve shortage penalty coefficient $C^{rsv}_n$ for reserve zone $n$. -/
  zoneRsvPenalty : Zone → ℝ
  /-- Spinning reserve requirement multiplier $\sigma_n$ for reserve zone $n$. -/
  reserveFactor : Zone → ℝ
  /-- Base-case apparent power limit $S^{max}_j$ on AC branch $j$. -/
  sMax : Device → ℝ
  /-- Post-contingency apparent power limit $S^{max,ctg}_j$ on AC branch $j$. -/
  sMaxCtg : Device → ℝ
  /-- Constant term $A^{en0}_{je}$ in multi-interval energy constraint $e$ for device $j$. -/
  enConst : Device → Constraint → ℝ
  /-- Linear power coefficient $A^{en}_{jet}$ in multi-interval energy constraint $e$. -/
  enCoeff : Device → Constraint → Fin nTime → ℝ
  /-- Piecewise linear energy cost (producer) or value (consumer) function $C^{en}_{jt}(p)$. -/
  energyFn : Device → Fin nTime → ℝ → ℝ
  /-- Lower domain bound for the energy function $C^{en}_{jt}$. -/
  energyDomMin : Device → Fin nTime → ℝ
  /-- Upper domain bound for the energy function $C^{en}_{jt}$. -/
  energyDomMax : Device → Fin nTime → ℝ

/-! ### Partitioned Device Finsets and Sum-Reindexing Identities -/

section DevicePartitions

section KindFinsets

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device]

section Defs
variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)

/-- Producing devices $J^{pr} \subset J$. -/
def GridNetwork.prDevs : Finset Device :=
  Finset.univ.filter fun j ↦ G.deviceKind j = .producer

/-- Consuming devices $J^{cs} \subset J$. -/
def GridNetwork.csDevs : Finset Device :=
  Finset.univ.filter fun j ↦ G.deviceKind j = .consumer

/-- Shunt devices $J^{sh} \subset J$. -/
def GridNetwork.shDevs : Finset Device :=
  Finset.univ.filter fun j ↦ G.deviceKind j = .shunt

/-- AC branch devices $J^{ac} \subset J$. -/
def GridNetwork.acDevs : Finset Device :=
  Finset.univ.filter fun j ↦ G.deviceKind j = .acBranch

/-- DC branch devices $J^{dc} \subset J$. -/
def GridNetwork.dcDevs : Finset Device :=
  Finset.univ.filter fun j ↦ G.deviceKind j = .dcBranch

end Defs

section Mem
variable {G : GridNetwork Bus Device Contingency Zone Constraint nTime}

@[simp] theorem mem_prDevs {j : Device} : j ∈ G.prDevs ↔ G.deviceKind j = .producer := by
  simp [GridNetwork.prDevs]

@[simp] theorem mem_csDevs {j : Device} : j ∈ G.csDevs ↔ G.deviceKind j = .consumer := by
  simp [GridNetwork.csDevs]

@[simp] theorem mem_shDevs {j : Device} : j ∈ G.shDevs ↔ G.deviceKind j = .shunt := by
  simp [GridNetwork.shDevs]

@[simp] theorem mem_acDevs {j : Device} : j ∈ G.acDevs ↔ G.deviceKind j = .acBranch := by
  simp [GridNetwork.acDevs]

@[simp] theorem mem_dcDevs {j : Device} : j ∈ G.dcDevs ↔ G.deviceKind j = .dcBranch := by
  simp [GridNetwork.dcDevs]

end Mem

variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)

private lemma disjoint_deviceKind_filter (k₁ k₂ : DeviceKind) (hne : k₁ ≠ k₂) :
    Disjoint (Finset.univ.filter fun j ↦ G.deviceKind j = k₁)
      (Finset.univ.filter fun j ↦ G.deviceKind j = k₂) :=
  Finset.disjoint_left.mpr fun _ hj₁ hj₂ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hne (hj₁.symm.trans hj₂)

/-- Producing and consuming devices are disjoint. -/
theorem disjoint_prDevs_csDevs : Disjoint G.prDevs G.csDevs :=
  disjoint_deviceKind_filter G .producer .consumer (by decide)

/-- Producing and shunt devices are disjoint. -/
theorem disjoint_prDevs_shDevs : Disjoint G.prDevs G.shDevs :=
  disjoint_deviceKind_filter G .producer .shunt (by decide)

/-- Producing devices and AC branches are disjoint. -/
theorem disjoint_prDevs_acDevs : Disjoint G.prDevs G.acDevs :=
  disjoint_deviceKind_filter G .producer .acBranch (by decide)

/-- Producing devices and DC branches are disjoint. -/
theorem disjoint_prDevs_dcDevs : Disjoint G.prDevs G.dcDevs :=
  disjoint_deviceKind_filter G .producer .dcBranch (by decide)

/-- Consuming and shunt devices are disjoint. -/
theorem disjoint_csDevs_shDevs : Disjoint G.csDevs G.shDevs :=
  disjoint_deviceKind_filter G .consumer .shunt (by decide)

/-- Consuming devices and AC branches are disjoint. -/
theorem disjoint_csDevs_acDevs : Disjoint G.csDevs G.acDevs :=
  disjoint_deviceKind_filter G .consumer .acBranch (by decide)

/-- Consuming devices and DC branches are disjoint. -/
theorem disjoint_csDevs_dcDevs : Disjoint G.csDevs G.dcDevs :=
  disjoint_deviceKind_filter G .consumer .dcBranch (by decide)

/-- Shunt devices and AC branches are disjoint. -/
theorem disjoint_shDevs_acDevs : Disjoint G.shDevs G.acDevs :=
  disjoint_deviceKind_filter G .shunt .acBranch (by decide)

/-- Shunt devices and DC branches are disjoint. -/
theorem disjoint_shDevs_dcDevs : Disjoint G.shDevs G.dcDevs :=
  disjoint_deviceKind_filter G .shunt .dcBranch (by decide)

/-- AC branches and DC branches are disjoint. -/
theorem disjoint_acDevs_dcDevs : Disjoint G.acDevs G.dcDevs :=
  disjoint_deviceKind_filter G .acBranch .dcBranch (by decide)

end KindFinsets

section UnionFinsets

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [Fintype Device] [DecidableEq Device]

section Defs
variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)

/-- All non-branch devices $J^{pr} \cup J^{cs} \cup J^{sh}$. -/
def GridNetwork.nonBranchDevs : Finset Device := G.prDevs ∪ G.csDevs ∪ G.shDevs

/-- All branch devices $J^{ac} \cup J^{dc}$. -/
def GridNetwork.branchDevs : Finset Device := G.acDevs ∪ G.dcDevs

/-- Devices remaining in service under contingency $k$, $J_k = J \setminus \{j^{out}_k\}$. -/
def GridNetwork.inServiceDevs (k : Contingency) : Finset Device :=
  Finset.univ.erase (G.outagedBranch k)

/-- Producing devices contributing to reserve zone $n$, $J^{pr} \cap J_n$. -/
def GridNetwork.prInZone (n : Zone) : Finset Device := G.prDevs ∩ G.inZoneDevs n

/-- Producing and consuming devices contributing to reserve zone $n$,
$(J^{pr} \cup J^{cs}) \cap J_n$. -/
def GridNetwork.prCsInZone (n : Zone) : Finset Device := (G.prDevs ∪ G.csDevs) ∩ G.inZoneDevs n

end Defs

section Mem
variable {G : GridNetwork Bus Device Contingency Zone Constraint nTime}

@[simp] theorem mem_nonBranchDevs {j : Device} :
    j ∈ G.nonBranchDevs ↔
      G.deviceKind j = .producer ∨ G.deviceKind j = .consumer ∨ G.deviceKind j = .shunt := by
  simp [GridNetwork.nonBranchDevs]

@[simp] theorem mem_branchDevs {j : Device} :
    j ∈ G.branchDevs ↔ G.deviceKind j = .acBranch ∨ G.deviceKind j = .dcBranch := by
  simp [GridNetwork.branchDevs]

@[simp] theorem mem_inServiceDevs {k : Contingency} {j : Device} :
    j ∈ G.inServiceDevs k ↔ j ≠ G.outagedBranch k := by
  simp [GridNetwork.inServiceDevs]

@[simp] theorem mem_prInZone {n : Zone} {j : Device} :
    j ∈ G.prInZone n ↔ G.deviceKind j = .producer ∧ j ∈ G.inZoneDevs n := by
  simp [GridNetwork.prInZone]

@[simp] theorem mem_prCsInZone {n : Zone} {j : Device} :
    j ∈ G.prCsInZone n ↔
      (G.deviceKind j = .producer ∨ G.deviceKind j = .consumer) ∧ j ∈ G.inZoneDevs n := by
  simp [GridNetwork.prCsInZone]

end Mem

variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)

/-- Non-branch devices and branch devices are disjoint. -/
theorem disjoint_nonBranchDevs_branchDevs : Disjoint G.nonBranchDevs G.branchDevs :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rw [mem_nonBranchDevs] at h₁
    rw [mem_branchDevs] at h₂
    rcases h₁ with h | h | h <;> rcases h₂ with h' | h' <;> cases h.symm.trans h'

/-- Every grid-connected device is either a non-branch device or a branch device. -/
theorem nonBranchDevs_union_branchDevs : G.nonBranchDevs ∪ G.branchDevs = Finset.univ := by
  ext j
  simp only [Finset.mem_union, mem_nonBranchDevs, mem_branchDevs, Finset.mem_univ, iff_true]
  cases G.deviceKind j <;> simp

/-- Summing any additive quantity over non-branch and branch devices recovers the sum over all
devices. -/
theorem sum_nonBranch_add_sum_branch {M : Type*} [AddCommMonoid M] (f : Device → M) :
    (∑ j ∈ G.nonBranchDevs, f j) + ∑ j ∈ G.branchDevs, f j = ∑ j : Device, f j := by
  rw [← Finset.sum_union (disjoint_nonBranchDevs_branchDevs G), nonBranchDevs_union_branchDevs G]

end UnionFinsets

private lemma sum_inter_filter_eq {Bus Device M : Type*} [Fintype Bus] [DecidableEq Bus]
    [DecidableEq Device] [AddCommMonoid M] (s A : Finset Device) (π : Device → Bus)
    (f : Device → M) :
    ∑ i : Bus, ∑ j ∈ s ∩ (A.filter fun j ↦ π j = i), f j = ∑ j ∈ s ∩ A, f j := by
  have heq : ∀ i : Bus, s ∩ (A.filter fun j ↦ π j = i) = (s ∩ A).filter fun j ↦ π j = i := by
    intro i; ext j; simp [and_assoc]
  simp_rw [heq]
  exact Finset.sum_fiberwise (s ∩ A) π f

private lemma sum_filter_inter_eq {Bus Device M : Type*} [Fintype Bus] [DecidableEq Bus]
    [DecidableEq Device] [AddCommMonoid M] (s A : Finset Device) (π : Device → Bus)
    (f : Device → M) :
    ∑ i : Bus, ∑ j ∈ (A.filter fun j ↦ π j = i) ∩ s, f j = ∑ j ∈ A ∩ s, f j := by
  simp_rw [Finset.inter_comm _ s]
  exact sum_inter_filter_eq s A π f

section BusIncidence

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [DecidableEq Bus] [Fintype Device] [DecidableEq Device]

section Defs
variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)

/-- Non-branch devices connected at bus $i$, $J_i = \{j \in J^{pr} \cup J^{cs} \cup J^{sh} :
i_j = i\}$. -/
def GridNetwork.busDevs (i : Bus) : Finset Device :=
  G.nonBranchDevs.filter fun j ↦ G.busOf j = i

/-- Branches originating at bus $i$, $J^{fr}_i = \{j \in J^{ac} \cup J^{dc} :
i^{fr}_j = i\}$. -/
def GridNetwork.fromBranches (i : Bus) : Finset Device :=
  G.branchDevs.filter fun j ↦ G.fromBus j = i

/-- Branches terminating at bus $i$, $J^{to}_i = \{j \in J^{ac} \cup J^{dc} :
i^{to}_j = i\}$. -/
def GridNetwork.toBranches (i : Bus) : Finset Device :=
  G.branchDevs.filter fun j ↦ G.toBus j = i

end Defs

section Mem
variable {G : GridNetwork Bus Device Contingency Zone Constraint nTime}

@[simp] theorem mem_busDevs {i : Bus} {j : Device} :
    j ∈ G.busDevs i ↔
      (G.deviceKind j = .producer ∨ G.deviceKind j = .consumer ∨ G.deviceKind j = .shunt) ∧
        G.busOf j = i := by
  simp [GridNetwork.busDevs]

@[simp] theorem mem_fromBranches {i : Bus} {j : Device} :
    j ∈ G.fromBranches i ↔
      (G.deviceKind j = .acBranch ∨ G.deviceKind j = .dcBranch) ∧ G.fromBus j = i := by
  simp [GridNetwork.fromBranches]

@[simp] theorem mem_toBranches {i : Bus} {j : Device} :
    j ∈ G.toBranches i ↔
      (G.deviceKind j = .acBranch ∨ G.deviceKind j = .dcBranch) ∧ G.toBus j = i := by
  simp [GridNetwork.toBranches]

end Mem

variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)

/-- Double-sum reindexing of `s ∩ G.busDevs i` over all buses `i`. -/
theorem sum_busDevs_inter_eq_sum_nonBranch {M : Type*} [Fintype Bus] [AddCommMonoid M]
    (s : Finset Device) (f : Device → M) :
    ∑ i : Bus, ∑ j ∈ s ∩ G.busDevs i, f j = ∑ j ∈ s ∩ G.nonBranchDevs, f j :=
  sum_inter_filter_eq s G.nonBranchDevs G.busOf f

/-- Double-sum reindexing of `G.busDevs i ∩ s` over all buses `i`. -/
theorem sum_inter_busDevs_eq_sum_nonBranch {M : Type*} [Fintype Bus] [AddCommMonoid M]
    (s : Finset Device) (f : Device → M) :
    ∑ i : Bus, ∑ j ∈ G.busDevs i ∩ s, f j = ∑ j ∈ G.nonBranchDevs ∩ s, f j :=
  sum_filter_inter_eq s G.nonBranchDevs G.busOf f

/-- Double-sum reindexing of `s ∩ G.fromBranches i` over all buses `i`. -/
theorem sum_fromBranches_inter_eq_sum_branch {M : Type*} [Fintype Bus] [AddCommMonoid M]
    (s : Finset Device) (f : Device → M) :
    ∑ i : Bus, ∑ j ∈ s ∩ G.fromBranches i, f j = ∑ j ∈ s ∩ G.branchDevs, f j :=
  sum_inter_filter_eq s G.branchDevs G.fromBus f

/-- Double-sum reindexing of `G.fromBranches i ∩ s` over all buses `i`. -/
theorem sum_inter_fromBranches_eq_sum_branch {M : Type*} [Fintype Bus] [AddCommMonoid M]
    (s : Finset Device) (f : Device → M) :
    ∑ i : Bus, ∑ j ∈ G.fromBranches i ∩ s, f j = ∑ j ∈ G.branchDevs ∩ s, f j :=
  sum_filter_inter_eq s G.branchDevs G.fromBus f

/-- Double-sum reindexing of `s ∩ G.toBranches i` over all buses `i`. -/
theorem sum_toBranches_inter_eq_sum_branch {M : Type*} [Fintype Bus] [AddCommMonoid M]
    (s : Finset Device) (f : Device → M) :
    ∑ i : Bus, ∑ j ∈ s ∩ G.toBranches i, f j = ∑ j ∈ s ∩ G.branchDevs, f j :=
  sum_inter_filter_eq s G.branchDevs G.toBus f

/-- Double-sum reindexing of `G.toBranches i ∩ s` over all buses `i`. -/
theorem sum_inter_toBranches_eq_sum_branch {M : Type*} [Fintype Bus] [AddCommMonoid M]
    (s : Finset Device) (f : Device → M) :
    ∑ i : Bus, ∑ j ∈ G.toBranches i ∩ s, f j = ∑ j ∈ G.branchDevs ∩ s, f j :=
  sum_filter_inter_eq s G.branchDevs G.toBus f

/-- Double-sum reindexing of `G.busDevs i` over all buses `i`. -/
theorem sum_busDevs_eq_sum_nonBranch {M : Type*} [Fintype Bus] [AddCommMonoid M]
    (f : Device → M) :
    ∑ i : Bus, ∑ j ∈ G.busDevs i, f j = ∑ j ∈ G.nonBranchDevs, f j := by
  simpa using sum_busDevs_inter_eq_sum_nonBranch G Finset.univ f

/-- Double-sum reindexing of `G.fromBranches i` over all buses `i`. -/
theorem sum_fromBranches_eq_sum_branch {M : Type*} [Fintype Bus] [AddCommMonoid M]
    (f : Device → M) :
    ∑ i : Bus, ∑ j ∈ G.fromBranches i, f j = ∑ j ∈ G.branchDevs, f j := by
  simpa using sum_fromBranches_inter_eq_sum_branch G Finset.univ f

/-- Double-sum reindexing of `G.toBranches i` over all buses `i`. -/
theorem sum_toBranches_eq_sum_branch {M : Type*} [Fintype Bus] [AddCommMonoid M]
    (f : Device → M) :
    ∑ i : Bus, ∑ j ∈ G.toBranches i, f j = ∑ j ∈ G.branchDevs, f j := by
  simpa using sum_toBranches_inter_eq_sum_branch G Finset.univ f

end BusIncidence

end DevicePartitions

/-! ### Standing Grid Structure Predicates -/

section GridPredicates

/-- Uniform post-contingency slack distribution factor $\alpha_i = 1 / |I|$ across all buses. -/
noncomputable def uniformSlackFactor (Bus : Type*) [Fintype Bus] (_ : Bus) : ℝ :=
  (Fintype.card Bus : ℝ)⁻¹

lemma uniformSlackFactor_def (Bus : Type*) [Fintype Bus] (i : Bus) :
    uniformSlackFactor Bus i = (Fintype.card Bus : ℝ)⁻¹ := rfl

section Predicates

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}

/-- The network slack distribution factors match the uniform distribution $\alpha_i = 1 / |I|$. -/
def IsUniformSlack [Fintype Bus]
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) : Prop :=
  ∀ i : Bus, G.slackFactor i = uniformSlackFactor Bus i

lemma isUniformSlack_def [Fintype Bus]
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsUniformSlack G = ∀ i : Bus, G.slackFactor i = uniformSlackFactor Bus i := rfl

@[simp, grind =] theorem isUniformSlack_iff [Fintype Bus]
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsUniformSlack G ↔ ∀ i : Bus, G.slackFactor i = uniformSlackFactor Bus i := Iff.rfl

/-- Every AC branch series susceptance $B^{sr}_j$ equals the imaginary part of its series
admittance $Y^{sr}_j$. -/
def IsConsistentSusceptance
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) : Prop :=
  ∀ j : Device, G.deviceKind j = .acBranch → G.bSeries j = (G.ySeries j).im

lemma isConsistentSusceptance_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsConsistentSusceptance G =
      ∀ j : Device, G.deviceKind j = .acBranch → G.bSeries j = (G.ySeries j).im := rfl

@[simp, grind =] theorem isConsistentSusceptance_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsConsistentSusceptance G ↔
      ∀ j : Device, G.deviceKind j = .acBranch → G.bSeries j = (G.ySeries j).im := Iff.rfl

/-- Every contingency outages a branch device (either an AC branch or a DC branch). -/
def IsBranchOutage
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) : Prop :=
  ∀ k : Contingency,
    G.deviceKind (G.outagedBranch k) = .acBranch ∨ G.deviceKind (G.outagedBranch k) = .dcBranch

lemma isBranchOutage_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsBranchOutage G =
      ∀ k : Contingency,
        G.deviceKind (G.outagedBranch k) = .acBranch ∨
          G.deviceKind (G.outagedBranch k) = .dcBranch := rfl

@[simp, grind =] theorem isBranchOutage_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsBranchOutage G ↔
      ∀ k : Contingency,
        G.deviceKind (G.outagedBranch k) = .acBranch ∨
          G.deviceKind (G.outagedBranch k) = .dcBranch := Iff.rfl

/-- Every time interval has strictly positive duration $D_t > 0$. -/
def IsPositiveDurations
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) : Prop :=
  ∀ t : Fin nTime, 0 < G.duration t

lemma isPositiveDurations_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsPositiveDurations G = ∀ t : Fin nTime, 0 < G.duration t := rfl

@[simp, grind =] theorem isPositiveDurations_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsPositiveDurations G ↔ ∀ t : Fin nTime, 0 < G.duration t := Iff.rfl

/-- All shunt and AC-branch admittances have nonnegative real conductance parts. -/
def IsPassiveNetwork
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) : Prop :=
  (∀ j : Device, G.deviceKind j = .shunt → 0 ≤ (G.yShunt j).re) ∧
    ∀ j : Device, G.deviceKind j = .acBranch →
      0 ≤ (G.ySeries j).re ∧ 0 ≤ (G.yFrom j).re ∧ 0 ≤ (G.yTo j).re

lemma isPassiveNetwork_def
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsPassiveNetwork G =
      ((∀ j : Device, G.deviceKind j = .shunt → 0 ≤ (G.yShunt j).re) ∧
        ∀ j : Device, G.deviceKind j = .acBranch →
          0 ≤ (G.ySeries j).re ∧ 0 ≤ (G.yFrom j).re ∧ 0 ≤ (G.yTo j).re) := rfl

@[simp, grind =] theorem isPassiveNetwork_iff
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime) :
    IsPassiveNetwork G ↔
      (∀ j : Device, G.deviceKind j = .shunt → 0 ≤ (G.yShunt j).re) ∧
        ∀ j : Device, G.deviceKind j = .acBranch →
          0 ≤ (G.ySeries j).re ∧ 0 ≤ (G.yFrom j).re ∧ 0 ≤ (G.yTo j).re := Iff.rfl

/-- On a nonempty finite bus set, uniform slack distribution factors sum to $1$. -/
theorem sum_slackFactor_eq_one_of_isUniformSlack [Fintype Bus] [Nonempty Bus]
    (G : GridNetwork Bus Device Contingency Zone Constraint nTime)
    (hslack : IsUniformSlack G) :
    ∑ i : Bus, G.slackFactor i = 1 := by
  have hcard : (Fintype.card Bus : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    ∑ i : Bus, G.slackFactor i = ∑ _i : Bus, (Fintype.card Bus : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun i _ ↦ hslack i
    _ = (Fintype.card Bus : ℝ) * (Fintype.card Bus : ℝ)⁻¹ := by simp
    _ = 1 := mul_inv_cancel₀ hcard

end Predicates

end GridPredicates

/-! ### Active Connectivity Graphs and Symmetric AC Conductance Weight -/

section ConnectivityGraphs

section GraphDefs

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)

/-- Base-case active connectivity graph at interval `t`, whose edges connect distinct buses linked
by a DC branch or a closed AC branch ($u_{jt} = 1$). -/
def baseActiveGraph (u : Device → Fin nTime → ℤ) (t : Fin nTime) : SimpleGraph Bus where
  Adj a b := a ≠ b ∧ ∃ j : Device,
    (G.deviceKind j = .dcBranch ∨ (G.deviceKind j = .acBranch ∧ u j t = 1)) ∧
      s(G.fromBus j, G.toBus j) = s(a, b)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hj ↦ ⟨hj.1, hj.2.trans Sym2.eq_swap⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Characterization of adjacency in the base-case active connectivity graph `baseActiveGraph`. -/
theorem baseActiveGraph_adj (u : Device → Fin nTime → ℤ) (t : Fin nTime) (a b : Bus) :
    (baseActiveGraph G u t).Adj a b ↔
      a ≠ b ∧ ∃ j : Device,
        (G.deviceKind j = .dcBranch ∨ (G.deviceKind j = .acBranch ∧ u j t = 1)) ∧
          s(G.fromBus j, G.toBus j) = s(a, b) := Iff.rfl

/-- Post-contingency active connectivity graph at interval `t` under contingency `k`, restricting
`baseActiveGraph` to branches remaining in service ($j \neq j^{out}_k$). -/
def ctgActiveGraph (u : Device → Fin nTime → ℤ) (t : Fin nTime) (k : Contingency) :
    SimpleGraph Bus where
  Adj a b := a ≠ b ∧ ∃ j : Device,
    (G.deviceKind j = .dcBranch ∨ (G.deviceKind j = .acBranch ∧ u j t = 1)) ∧
      j ≠ G.outagedBranch k ∧ s(G.fromBus j, G.toBus j) = s(a, b)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hj ↦ ⟨hj.1, hj.2.1, hj.2.2.trans Sym2.eq_swap⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Characterization of adjacency in the post-contingency active graph `ctgActiveGraph`. -/
theorem ctgActiveGraph_adj (u : Device → Fin nTime → ℤ) (t : Fin nTime)
    (k : Contingency) (a b : Bus) :
    (ctgActiveGraph G u t k).Adj a b ↔
      a ≠ b ∧ ∃ j : Device,
        (G.deviceKind j = .dcBranch ∨ (G.deviceKind j = .acBranch ∧ u j t = 1)) ∧
          j ≠ G.outagedBranch k ∧ s(G.fromBus j, G.toBus j) = s(a, b) := Iff.rfl

/-- Post-contingency active AC connectivity graph at interval `t` under contingency `k`, whose
edges connect distinct buses linked by a closed in-service AC branch with nonzero series
susceptance ($B^{sr}_j \neq 0$). -/
def ctgActiveACGraph (u : Device → Fin nTime → ℤ) (t : Fin nTime) (k : Contingency) :
    SimpleGraph Bus where
  Adj a b := a ≠ b ∧ ∃ j : Device,
    G.deviceKind j = .acBranch ∧ j ≠ G.outagedBranch k ∧ u j t = 1 ∧
      G.bSeries j ≠ 0 ∧ s(G.fromBus j, G.toBus j) = s(a, b)
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.imp fun _ hj ↦ ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1,
      hj.2.2.2.2.trans Sym2.eq_swap⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Characterization of adjacency in the post-contingency active AC graph `ctgActiveACGraph`. -/
theorem ctgActiveACGraph_adj (u : Device → Fin nTime → ℤ) (t : Fin nTime)
    (k : Contingency) (a b : Bus) :
    (ctgActiveACGraph G u t k).Adj a b ↔
      a ≠ b ∧ ∃ j : Device,
        G.deviceKind j = .acBranch ∧ j ≠ G.outagedBranch k ∧ u j t = 1 ∧
          G.bSeries j ≠ 0 ∧ s(G.fromBus j, G.toBus j) = s(a, b) := Iff.rfl

end GraphDefs

section WeightDefs

variable {Bus Device Contingency Zone Constraint : Type*} {nTime : ℕ}
variable [DecidableEq Bus] [Fintype Device] [DecidableEq Device]
variable (G : GridNetwork Bus Device Contingency Zone Constraint nTime)

/-- Symmetric post-contingency AC edge weight summing `sgn * (-G.bSeries j)` over all closed
in-service AC branches connecting distinct buses `a ≠ b`. -/
noncomputable def ctgACWeight (u : Device → Fin nTime → ℤ) (t : Fin nTime) (k : Contingency)
    (sgn : ℝ) (a b : Bus) : ℝ :=
  if a ≠ b then
    ∑ j ∈ (G.acDevs ∩ G.inServiceDevs k).filter
        (fun j ↦ u j t = 1 ∧ s(G.fromBus j, G.toBus j) = s(a, b)),
      sgn * (-G.bSeries j)
  else 0

lemma ctgACWeight_def (u : Device → Fin nTime → ℤ) (t : Fin nTime) (k : Contingency)
    (sgn : ℝ) (a b : Bus) :
    ctgACWeight G u t k sgn a b =
      if a ≠ b then
        ∑ j ∈ (G.acDevs ∩ G.inServiceDevs k).filter
            (fun j ↦ u j t = 1 ∧ s(G.fromBus j, G.toBus j) = s(a, b)),
          sgn * (-G.bSeries j)
      else 0 := rfl

/-- Explicit formula for `ctgACWeight G u t k sgn a b` on distinct buses `a ≠ b`. -/
lemma ctgACWeight_of_ne (u : Device → Fin nTime → ℤ) (t : Fin nTime) (k : Contingency)
    (sgn : ℝ) {a b : Bus} (hab : a ≠ b) :
    ctgACWeight G u t k sgn a b =
      ∑ j ∈ (G.acDevs ∩ G.inServiceDevs k).filter
          (fun j ↦ u j t = 1 ∧ s(G.fromBus j, G.toBus j) = s(a, b)),
        sgn * (-G.bSeries j) := by
  simp [ctgACWeight_def, hab]

@[simp] theorem ctgACWeight_self (u : Device → Fin nTime → ℤ) (t : Fin nTime) (k : Contingency)
    (sgn : ℝ) (a : Bus) :
    ctgACWeight G u t k sgn a a = 0 := by
  simp [ctgACWeight_def]

/-- Symmetry of the post-contingency AC edge weight `ctgACWeight G u t k sgn`. -/
theorem ctgACWeight_symm (u : Device → Fin nTime → ℤ) (t : Fin nTime) (k : Contingency)
    (sgn : ℝ) (a b : Bus) :
    ctgACWeight G u t k sgn a b = ctgACWeight G u t k sgn b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · simp [ctgACWeight_of_ne, hab, Ne.symm hab, Sym2.eq_swap]

/-- Whenever `0 ≤ sgn * (-G.bSeries j)` on every closed in-service AC branch, `ctgACWeight G` is
a valid locally summable graph weight. -/
theorem isGraphWeight_ctgACWeight (u : Device → Fin nTime → ℤ) (t : Fin nTime)
    (k : Contingency) (sgn : ℝ)
    (hnonneg : ∀ j ∈ G.acDevs ∩ G.inServiceDevs k, u j t = 1 → 0 ≤ sgn * (-G.bSeries j)) :
    WeightedGraph.IsGraphWeight (ctgACWeight G u t k sgn) := by
  rw [WeightedGraph.isGraphWeight_iff]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ctgACWeight_symm G u t k sgn a b,
    fun a ↦ ctgACWeight_self G u t k sgn a, fun a ↦ ?_⟩
  · by_cases hab : a = b
    · subst hab; simp
    · rw [ctgACWeight_of_ne G u t k sgn hab]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      simp only [Finset.mem_filter] at hj
      exact hnonneg j hj.1 hj.2.1
  · refine summable_of_ne_finset_zero
      (s := (G.acDevs ∩ G.inServiceDevs k).biUnion fun j ↦ {G.fromBus j, G.toBus j})
      fun b hb ↦ ?_
    by_cases hab : a = b
    · subst hab; simp
    · rw [ctgACWeight_of_ne G u t k sgn hab]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter] at hj
      have hmem : b ∈ ({G.fromBus j, G.toBus j} : Finset Bus) := by
        have hsym : b ∈ s(G.fromBus j, G.toBus j) := by
          rw [hj.2.2]
          exact Sym2.mem_mk_right a b
        simpa [Sym2.mem_iff] using hsym
      exfalso
      exact hb (Finset.mem_biUnion.mpr ⟨j, hj.1, hmem⟩)

/-- Whenever `0 < sgn * (-G.bSeries j)` on every closed in-service AC branch with nonzero
susceptance, the support graph of `ctgACWeight G` coincides with `ctgActiveACGraph G`. -/
theorem supportGraph_ctgACWeight_eq_ctgActiveACGraph
    (u : Device → Fin nTime → ℤ) (t : Fin nTime) (k : Contingency) (sgn : ℝ)
    (hpos : ∀ j ∈ G.acDevs ∩ G.inServiceDevs k,
      u j t = 1 → G.bSeries j ≠ 0 → 0 < sgn * (-G.bSeries j))
    {hω : WeightedGraph.IsGraphWeight (ctgACWeight G u t k sgn)} :
    WeightedGraph.supportGraph (ctgACWeight G u t k sgn) hω = ctgActiveACGraph G u t k := by
  have hnonneg : ∀ j ∈ G.acDevs ∩ G.inServiceDevs k, u j t = 1 → 0 ≤ sgn * (-G.bSeries j) := by
    intro j hj hu
    by_cases hb : G.bSeries j = 0
    · simp [hb]
    · exact (hpos j hj hu hb).le
  ext a b
  rw [WeightedGraph.supportGraph_adj, ctgActiveACGraph_adj]
  by_cases hab : a = b
  · subst hab; simp
  · rw [ctgACWeight_of_ne G u t k sgn hab]
    constructor
    · intro hsum
      refine ⟨hab, ?_⟩
      have hne : ∃ j ∈ (G.acDevs ∩ G.inServiceDevs k).filter
          (fun j ↦ u j t = 1 ∧ s(G.fromBus j, G.toBus j) = s(a, b)),
          sgn * (-G.bSeries j) ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have hzero : ∑ j ∈ (G.acDevs ∩ G.inServiceDevs k).filter
            (fun j ↦ u j t = 1 ∧ s(G.fromBus j, G.toBus j) = s(a, b)),
            sgn * (-G.bSeries j) = 0 :=
          Finset.sum_eq_zero hnone
        linarith
      rcases hne with ⟨j, hj, hjnz⟩
      simp only [Finset.mem_filter, Finset.mem_inter, mem_acDevs, mem_inServiceDevs] at hj
      have hbnz : G.bSeries j ≠ 0 := fun hb0 ↦ hjnz (by simp [hb0])
      exact ⟨j, hj.1.1, hj.1.2, hj.2.1, hbnz, hj.2.2⟩
    · rintro ⟨-, j, hac, hserv, hu, hbnz, heq⟩
      let S : Finset Device := (G.acDevs ∩ G.inServiceDevs k).filter
        fun j ↦ u j t = 1 ∧ s(G.fromBus j, G.toBus j) = s(a, b)
      have hjS : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨mem_acDevs.mpr hac, mem_inServiceDevs.mpr hserv⟩, hu, heq⟩
      have hterm_pos : 0 < sgn * (-G.bSeries j) := by
        apply hpos j _ hu hbnz
        simp [hac, hserv]
      have hle : sgn * (-G.bSeries j) ≤ ∑ j' ∈ S, sgn * (-G.bSeries j') := by
        refine Finset.single_le_sum (f := fun j' ↦ sgn * (-G.bSeries j')) (fun j' hj' ↦ ?_) hjS
        simp only [S, Finset.mem_filter] at hj'
        exact hnonneg j' hj'.1 hj'.2.1
      exact lt_of_lt_of_le hterm_pos hle

end WeightDefs

end ConnectivityGraphs

end Papers.arxiv_2411_12033

/-! ### Finite Connected Weighted-Graph Poisson / Fredholm Solvability -/

namespace Papers.arxiv_2411_12033.WeightedGraph

open _root_.WeightedGraph

section PoissonFredholm

/-- On a finite nonempty connected weighted graph $(V, \omega)$, the range of the graph Laplacian
`graphLaplacianCLM ω` equals the zero-sum tangent subspace `zeroSumSubmodule V`. -/
theorem range_graphLaplacianCLM_eq_zeroSumSubmodule {V : Type*} [Fintype V] [Nonempty V]
    {ω : V → V → ℝ} (hω : IsGraphWeight ω) (hconn : (supportGraph ω hω).Connected) :
    LinearMap.range (graphLaplacianCLM ω).toLinearMap = zeroSumSubmodule V := by
  classical
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := (graphLaplacianCLM ω).toLinearMap
  have hle : LinearMap.range L ≤ zeroSumSubmodule V := by
    rintro _ ⟨v, rfl⟩
    exact graphLaplacianCLM_mem_zeroSumSubmodule hω.symm v
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)
  have hones_ne : ones ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    intro h0
    have hi := congrArg (fun u : EuclideanSpace ℝ V ↦ u i₀) h0
    simp [ones] at hi
  have hker_eq : LinearMap.ker L = Submodule.span ℝ {ones} := by
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    have hv0 : L v = 0 ↔ graphLaplacian ω v = 0 := by
      constructor
      · intro hv
        ext i
        have hi := congrArg (fun u : EuclideanSpace ℝ V ↦ u i) hv
        simpa [L, graphLaplacianCLM_apply] using hi
      · intro hv
        ext i
        have hi : graphLaplacian ω v i = 0 := congrFun hv i
        simpa [L, graphLaplacianCLM_apply] using hi
    rw [hv0, graphLaplacian_eq_zero_iff_exists_const hω hconn]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      ext i
      simp [ones, hc i]
    · rintro ⟨c, hc⟩
      refine ⟨c, fun i ↦ ?_⟩
      have hi := congrArg (fun u : EuclideanSpace ℝ V ↦ u i) hc
      simpa [ones] using hi.symm
  have hker_dim : Module.finrank ℝ (LinearMap.ker L) = 1 := by
    rw [hker_eq, finrank_span_singleton hones_ne]
  have hrk_L := LinearMap.finrank_range_add_finrank_ker L
  rw [hker_dim] at hrk_L
  let sumLin : EuclideanSpace ℝ V →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ i : V, v i
      map_add' := fun v w ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [← Finset.mul_sum] }
  have hsum_ker : LinearMap.ker sumLin = zeroSumSubmodule V := by
    ext v
    simp [sumLin, mem_zeroSumSubmodule_iff]
  have hsum_range : LinearMap.range sumLin = ⊤ := by
    rw [eq_top_iff]
    rintro r -
    obtain ⟨i₀⟩ := ‹Nonempty V›
    refine ⟨EuclideanSpace.single i₀ r, ?_⟩
    simp [sumLin]
  have hsum_range_dim : Module.finrank ℝ (LinearMap.range sumLin) = 1 := by
    rw [hsum_range, finrank_top, Module.finrank_self]
  have hrk_sum := LinearMap.finrank_range_add_finrank_ker sumLin
  rw [hsum_range_dim, hsum_ker] at hrk_sum
  have hfin_eq :
      Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ (zeroSumSubmodule V) := by
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq

/-- Discrete Poisson solvability criterion on a finite nonempty connected weighted graph:
$\Delta_G v = b$ has a solution $v : V \to \mathbb{R}$ if and only if $\sum_i b_i = 0$. -/
theorem exists_graphLaplacian_eq_iff_sum_eq_zero {V : Type*} [Fintype V] [Nonempty V]
    {ω : V → V → ℝ} (hω : IsGraphWeight ω) (hconn : (supportGraph ω hω).Connected)
    (b : V → ℝ) :
    (∃ v : V → ℝ, graphLaplacian ω v = b) ↔ ∑ i : V, b i = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact sum_graphLaplacian_eq_zero hω.symm v
  · intro hsum
    let bE : EuclideanSpace ℝ V := WithLp.toLp 2 b
    have hb_mem : bE ∈ zeroSumSubmodule V := by
      rw [mem_zeroSumSubmodule_iff]
      exact hsum
    rw [← range_graphLaplacianCLM_eq_zeroSumSubmodule hω hconn] at hb_mem
    rcases hb_mem with ⟨vE, hvE⟩
    refine ⟨fun i ↦ vE i, ?_⟩
    ext i
    have hi := congrArg (fun u : EuclideanSpace ℝ V ↦ u i) hvE
    simpa [graphLaplacianCLM_apply, bE] using hi

/-- Uniqueness up to a global additive shift for the discrete Poisson equation on a finite nonempty
connected weighted graph: when $\sum_i b_i = 0$, there exists $v : V \to \mathbb{R}$ solving
$\Delta_G v = b$, and any other solution $v'$ satisfies $v'_i = v_i + c$ for a constant
$c \in \mathbb{R}$. -/
theorem existsUniqueShift_graphLaplacian_eq {V : Type*} [Fintype V] [Nonempty V]
    {ω : V → V → ℝ} (hω : IsGraphWeight ω) (hconn : (supportGraph ω hω).Connected)
    {b : V → ℝ} (hb : ∑ i : V, b i = 0) :
    ∃ v : V → ℝ, graphLaplacian ω v = b ∧
      ∀ v' : V → ℝ, graphLaplacian ω v' = b → ∃ c : ℝ, ∀ i : V, v' i = v i + c := by
  obtain ⟨v, hv⟩ := (exists_graphLaplacian_eq_iff_sum_eq_zero hω hconn b).mpr hb
  refine ⟨v, hv, fun v' hv' ↦ ?_⟩
  have hdiff : graphLaplacian ω (v' - v) = 0 := by
    rw [graphLaplacian_sub, hv', hv, sub_self]
  obtain ⟨c, hc⟩ := (graphLaplacian_eq_zero_iff_exists_const hω hconn (v' - v)).mp hdiff
  refine ⟨c, fun i ↦ ?_⟩
  have hci : v' i - v i = c := hc i
  linarith

end PoissonFredholm

/-! ### Non-Degenerate Finite Witnesses -/

section Witnesses

private def fin3PathWeight (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 3
  else 0

/-- Non-degenerate `Fin 3` weighted-path sanity check exercising
`existsUniqueShift_graphLaplacian_eq` on a nonzero zero-sum right-hand side `![2, 1, -3]`. -/
theorem existsUniqueShift_fin3_weightedPath_witness :
    ∃ (ω : Fin 3 → Fin 3 → ℝ) (hω : IsGraphWeight ω),
      (supportGraph ω hω).Connected ∧
      ∃ (b : Fin 3 → ℝ), b ≠ 0 ∧ ∑ i : Fin 3, b i = 0 ∧
        ∃ v : Fin 3 → ℝ, graphLaplacian ω v = b ∧
          ∀ v' : Fin 3 → ℝ, graphLaplacian ω v' = b → ∃ c : ℝ, ∀ i : Fin 3, v' i = v i + c := by
  have hω : IsGraphWeight fin3PathWeight := by
    rw [isGraphWeight_finite_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [fin3PathWeight]; split_ifs <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [fin3PathWeight]
    · fin_cases i <;> simp [fin3PathWeight]
  have hconn : (supportGraph fin3PathWeight hω).Connected := by
    have h01 : (supportGraph fin3PathWeight hω).Adj 0 1 :=
      (supportGraph_adj _ hω 0 1).mpr (by simp [fin3PathWeight])
    have h12 : (supportGraph fin3PathWeight hω).Adj 1 2 :=
      (supportGraph_adj _ hω 1 2).mpr (by simp [fin3PathWeight])
    refine ⟨fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact SimpleGraph.Reachable.refl 2
  let b : Fin 3 → ℝ := ![2, 1, -3]
  have hb_ne : b ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [b] at h0
  have hb_sum : ∑ i : Fin 3, b i = 0 := by
    norm_num [Fin.sum_univ_three, b]
  exact ⟨fin3PathWeight, hω, hconn, b, hb_ne, hb_sum,
    existsUniqueShift_graphLaplacian_eq hω hconn hb_sum⟩

end Witnesses

end Papers.arxiv_2411_12033.WeightedGraph

namespace Papers.arxiv_2411_12033

section NetworkWitness

private def witnessKind (j : Fin 7) : DeviceKind :=
  match j with
  | 0 => .producer
  | 1 => .consumer
  | 2 => .shunt
  | 3 => .acBranch
  | 4 => .acBranch
  | 5 => .acBranch
  | 6 => .dcBranch

private def witnessFromBus (j : Fin 7) : Fin 3 :=
  match j with
  | 3 => 0
  | 4 => 1
  | 5 => 0
  | 6 => 0
  | _ => 0

private def witnessToBus (j : Fin 7) : Fin 3 :=
  match j with
  | 3 => 1
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | _ => 1

private noncomputable def fin3WitnessGrid :
    GridNetwork (Fin 3) (Fin 7) (Fin 1) (Fin 1) (Fin 1) 2 where
  deviceKind := witnessKind
  busOf := fun j ↦ match j with | 0 => 0 | 1 => 2 | _ => 1
  fromBus := witnessFromBus
  toBus := witnessToBus
  outagedBranch := fun _ ↦ 5
  inZoneDevs := fun _ ↦ {0, 1}
  mustRun := fun _ ↦ {0}
  forcedOutage := fun _ ↦ ∅
  downtimeWindow := fun _ _ ↦ ∅
  uptimeWindow := fun _ _ ↦ ∅
  suConstraints := fun _ ↦ {0}
  sdConstraints := fun _ ↦ {0}
  enConstraints := fun _ ↦ {0}
  suWindow := fun _ ↦ Finset.univ
  sdWindow := fun _ ↦ Finset.univ
  initStatus := fun _ ↦ 1
  shuntMin := fun _ ↦ 0
  shuntMax := fun _ ↦ 2
  tauMin := fun _ ↦ 0.9
  tauMax := fun _ ↦ 1.1
  phiMin := fun _ ↦ -0.2
  phiMax := fun _ ↦ 0.2
  dcPMax := fun _ ↦ 50
  dcQMinFr := fun _ ↦ -10
  dcQMaxFr := fun _ ↦ 10
  dcQMinTo := fun _ ↦ -10
  dcQMaxTo := fun _ ↦ 10
  vMin := fun _ ↦ 0.95
  vMax := fun _ ↦ 1.05
  suMax := fun _ _ ↦ 2
  sdMax := fun _ _ ↦ 2
  pMin := fun _ _ ↦ 0
  pMax := fun _ _ ↦ 100
  qMin := fun _ _ ↦ -30
  qMax := fun _ _ ↦ 30
  rsvMax := fun _ _ ↦ 20
  initPower := fun _ ↦ 10
  rampUp := fun _ ↦ 30
  rampDown := fun _ ↦ 30
  rampSu := fun _ ↦ 25
  rampSd := fun _ ↦ 25
  yShunt := fun _ ↦ (0.1 : ℂ) + (-0.5 : ℂ) * Complex.I
  ySeries := fun j ↦
    if j = 3 then (1 : ℂ) + (-2 : ℂ) * Complex.I
    else if j = 4 then (1 : ℂ) + (-3 : ℂ) * Complex.I
    else (1 : ℂ) + (-4 : ℂ) * Complex.I
  yFrom := fun _ ↦ (0.05 : ℂ) + (0.1 : ℂ) * Complex.I
  yTo := fun _ ↦ (0.05 : ℂ) + (0.1 : ℂ) * Complex.I
  bSeries := fun j ↦ if j = 3 then -2 else if j = 4 then -3 else -4
  slackFactor := uniformSlackFactor (Fin 3)
  duration := fun _ ↦ 1
  rsvCost := fun _ ↦ 5
  suCost := fun _ ↦ 100
  sdCost := fun _ ↦ 50
  onCost := fun _ ↦ 10
  pPenalty := 1000
  qPenalty := 1000
  sPenalty := 1000
  swCost := 25
  enPenalty := 500
  zoneRsvPenalty := fun _ ↦ 500
  reserveFactor := fun _ ↦ 0.1
  sMax := fun _ ↦ 100
  sMaxCtg := fun _ ↦ 120
  enConst := fun _ _ ↦ 0
  enCoeff := fun _ _ _ ↦ 1
  energyFn := fun _ _ p ↦ 20 * p
  energyDomMin := fun _ _ ↦ 0
  energyDomMax := fun _ _ ↦ 100

/-- Non-degenerate 3-bus AC/DC grid witness verifying joint satisfiability of all standing grid
predicates, post-contingency AC graph weight compatibility, and unique-up-to-shift Poisson
solvability on the surviving AC subnetwork under an outaged AC branch. -/
theorem exists_fin3_gridNetwork_ctgLaplacian_witness :
    ∃ (G : GridNetwork (Fin 3) (Fin 7) (Fin 1) (Fin 1) (Fin 1) 2)
      (u : Fin 7 → Fin 2 → ℤ),
      IsUniformSlack G ∧ IsConsistentSusceptance G ∧ IsBranchOutage G ∧
      IsPositiveDurations G ∧ IsPassiveNetwork G ∧
      ∃ hω : WeightedGraph.IsGraphWeight (ctgACWeight G u 0 0 1),
        WeightedGraph.supportGraph (ctgACWeight G u 0 0 1) hω = ctgActiveACGraph G u 0 0 ∧
        (ctgActiveACGraph G u 0 0).Connected ∧
        ∀ b : Fin 3 → ℝ, ∑ i : Fin 3, b i = 0 →
          ∃ θ : Fin 3 → ℝ, WeightedGraph.graphLaplacian (ctgACWeight G u 0 0 1) θ = b ∧
            ∀ θ' : Fin 3 → ℝ,
              WeightedGraph.graphLaplacian (ctgACWeight G u 0 0 1) θ' = b →
                ∃ c : ℝ, ∀ i : Fin 3, θ' i = θ i + c := by
  let u : Fin 7 → Fin 2 → ℤ := fun _ _ ↦ 1
  have hslack : IsUniformSlack fin3WitnessGrid := fun _ ↦ rfl
  have hsusc : IsConsistentSusceptance fin3WitnessGrid := by
    intro j _
    fin_cases j <;> simp [fin3WitnessGrid]
  have hout : IsBranchOutage fin3WitnessGrid := fun _ ↦ by
    left; rfl
  have hdur : IsPositiveDurations fin3WitnessGrid := fun _ ↦ by
    dsimp [fin3WitnessGrid]; norm_num
  have hpass : IsPassiveNetwork fin3WitnessGrid := by
    refine ⟨fun j _ ↦ ?_, fun j _ ↦ ⟨?_, ?_, ?_⟩⟩
    · dsimp [fin3WitnessGrid]; norm_num
    · fin_cases j <;> simp [fin3WitnessGrid]
    · dsimp [fin3WitnessGrid]; norm_num
    · dsimp [fin3WitnessGrid]; norm_num
  have hpos : ∀ j ∈ fin3WitnessGrid.acDevs ∩ fin3WitnessGrid.inServiceDevs 0,
      u j 0 = 1 → fin3WitnessGrid.bSeries j ≠ 0 → 0 < 1 * (-fin3WitnessGrid.bSeries j) := by
    intro j _ _ _
    fin_cases j <;> simp [fin3WitnessGrid]
  have hnonneg : ∀ j ∈ fin3WitnessGrid.acDevs ∩ fin3WitnessGrid.inServiceDevs 0,
      u j 0 = 1 → 0 ≤ 1 * (-fin3WitnessGrid.bSeries j) := by
    intro j hj hu
    by_cases hb : fin3WitnessGrid.bSeries j = 0
    · simp [hb]
    · exact (hpos j hj hu hb).le
  have hω : WeightedGraph.IsGraphWeight (ctgACWeight fin3WitnessGrid u 0 0 1) :=
    isGraphWeight_ctgACWeight fin3WitnessGrid u 0 0 1 hnonneg
  have hsupp : WeightedGraph.supportGraph (ctgACWeight fin3WitnessGrid u 0 0 1) hω =
      ctgActiveACGraph fin3WitnessGrid u 0 0 :=
    supportGraph_ctgACWeight_eq_ctgActiveACGraph fin3WitnessGrid u 0 0 1 hpos
  have hconn_ac : (ctgActiveACGraph fin3WitnessGrid u 0 0).Connected := by
    have h01 : (ctgActiveACGraph fin3WitnessGrid u 0 0).Adj 0 1 := by
      rw [ctgActiveACGraph_adj]
      refine ⟨by decide, 3, rfl, by decide, rfl, ?_, rfl⟩
      simp [fin3WitnessGrid]
    have h12 : (ctgActiveACGraph fin3WitnessGrid u 0 0).Adj 1 2 := by
      rw [ctgActiveACGraph_adj]
      refine ⟨by decide, 4, rfl, by decide, rfl, ?_, rfl⟩
      simp [fin3WitnessGrid]
    refine ⟨fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl 1
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact SimpleGraph.Reachable.refl 2
  have hconn_supp :
      (WeightedGraph.supportGraph (ctgACWeight fin3WitnessGrid u 0 0 1) hω).Connected := by
    rw [hsupp]
    exact hconn_ac
  refine ⟨fin3WitnessGrid, u, hslack, hsusc, hout, hdur, hpass, hω, hsupp, hconn_ac,
    fun b hb ↦ WeightedGraph.existsUniqueShift_graphLaplacian_eq hω hconn_supp hb⟩

end NetworkWitness

end Papers.arxiv_2411_12033
