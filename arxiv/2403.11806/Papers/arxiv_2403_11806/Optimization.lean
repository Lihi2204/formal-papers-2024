module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiping Zuo, Jiajia Guo, Biyun Sheng, Chen
   Dai, Fu Xiao, Shi Jin, "Fluid Antenna for Mobile Edge Computing", arXiv:2403.11806 (v1),
   https://arxiv.org/abs/2403.11806v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2403_11806.SystemModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Function

/-!
# Optimization Formulation, Relaxation, Decomposition, and PSO Operators

Formalizes the optimization problem `P1` (`equ:P1`), its continuous relaxation `P2` (`equ:P2`),
the alternating subproblems `P2-1` (`equ:P2-1`) and `P2-2` (`equ:P2-2`), and the particle swarm
optimization operators (`equ:ximyim`, `equ:w_linerdecrease`, `equ:PenaltyFunction`,
`equ:FitnessFunction`) from Section 3 (`sec:ProblemFormulation`) of `arXiv:2403.11806v1`
(`MA_MEC.tex`), proved under standard Lean axioms.

## Main declarations

- `InAntennaRegion`, `IsBinaryOffload`, `InUnitOffload`, `WithinCpuBudget`, `AntennaSeparated`,
  `WithinLatencyBound`: constraints `C1`--`C5` and relaxed `C2'` (`equ:P1`, `equ:P2`).
- `userRate`, `NonzeroChannels`: uplink rate under `equ:TransmissionRate_Rn_v2` and nonzero
  channel regularity for `equ:wn_zf`.
- `feasibleSetP1`, `feasibleSetP2`, `feasibleSetP2_1`, `feasibleSetP2_2`, `objectiveJoint`,
  `objectiveP2_1`, `objectiveP2_2`: problem domains and objectives.
- `feasibleSetP1_subset_feasibleSetP2`, `sInf_P2_le_sInf_P1`, `mem_feasibleSetP2_iff_P2_1`,
  `mem_feasibleSetP2_iff_P2_2`: relaxation and decomposition equivalences.
- `convex_inUnitOffload`, `convex_withinCpuBudget`, `convex_inUnitOffload_prod_withinCpuBudget`:
  convexity of `C2'` and `C3`.
- `clampCoord`, `clampAntenna`, `psoVelocityUpdate`, `psoPositionUpdate`, `inertiaWeight`,
  `separationViolations`, `penaltyFn`, `fitnessFn`, `penaltyFn_eq_zero_iff`,
  `fitnessFn_eq_objectiveP2_2_of_mem`: boundary projection, PSO updates, inertia schedule, and
  penalty/fitness functions for `P2-2`.

## Source correspondence

- `MA_MEC.tex:114-155` (`sec:ProblemFormulation`, `equ:P1`, `Relaxation_Betan`, `equ:P2`,
  `equ:P2-1`, `equ:P2-2`).
- `MA_MEC.tex:177-214`, `MA_MEC.tex:225-242` (`equ:ximyim`, `equ:ViDi`, `equ:w_linerdecrease`,
  `equ:PenaltyFunction`, `equ:FitnessFunction`, `Algorithm_IPPSO` PSO inner loop).

## Formalization Notes

- In `MA_MEC.tex:138`, the prose describes `P2` as "equivalent" to `P1`; mathematically `P2` is
  a continuous relaxation (`feasibleSetP1_subset_feasibleSetP2`, `sInf_P2_le_sInf_P1`).
- In `MA_MEC.tex:194` (`equ:ViDi`), the right-hand side writes `v_i(t + 1)` instead of `v_i(t)`;
  `psoVelocityUpdate` takes the previous velocity `v` as input.
- Subproblem `P2-1` global convexity (`Theorem:p2-1`) and Algorithm 2 Step 4's convex
  interior-point optimality claim are false and refuted in `ConvexityAnalysis.lean` and
  `Counterexample.lean`.
-/

public section

namespace Papers.arxiv_2403_11806

/-! ### Constraints and Problem Formulations (`equ:P1`--`equ:P2-2`) -/

/-- Antenna positioning constraint `C1`: each FA position lies in `[-A, A] × [-A, A]`. -/
def InAntennaRegion {M : ℕ} (A : ℝ) (d : Fin M → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ m : Fin M, d m ∈ rectDomain A

@[simp]
theorem inAntennaRegion_iff {M : ℕ} (A : ℝ) (d : Fin M → EuclideanSpace ℝ (Fin 2)) :
    InAntennaRegion A d ↔ ∀ m : Fin M, d m ∈ rectDomain A := by
  rfl

/-- Binary offloading constraint `C2`: `β_n ∈ {0, 1}` for every user `n`. -/
def IsBinaryOffload {N : ℕ} (β : Fin N → ℝ) : Prop :=
  ∀ n : Fin N, β n = 0 ∨ β n = 1

@[simp]
theorem isBinaryOffload_iff {N : ℕ} (β : Fin N → ℝ) :
    IsBinaryOffload β ↔ ∀ n : Fin N, β n = 0 ∨ β n = 1 := by
  rfl

/-- Continuously relaxed offloading constraint `C2'`: `0 ≤ β_n ≤ 1` for every user `n`. -/
def InUnitOffload {N : ℕ} (β : Fin N → ℝ) : Prop :=
  ∀ n : Fin N, 0 ≤ β n ∧ β n ≤ 1

@[simp]
theorem inUnitOffload_iff {N : ℕ} (β : Fin N → ℝ) :
    InUnitOffload β ↔ ∀ n : Fin N, 0 ≤ β n ∧ β n ≤ 1 := by
  rfl

/-- Binary offloading ratios satisfy the relaxed unit-interval constraint `C2'`. -/
theorem IsBinaryOffload.inUnitOffload {N : ℕ} {β : Fin N → ℝ} (h : IsBinaryOffload β) :
    InUnitOffload β := by
  intro n
  rcases (isBinaryOffload_iff β).mp h n with h0 | h1
  · simp [h0]
  · simp [h1]

/-- MEC server CPU frequency allocation constraint `C3`: `0 < f_n^M` and `∑ n, f_n^M ≤ f̄_M`. -/
def WithinCpuBudget {N : ℕ} (fMax : ℝ) (fM : Fin N → ℝ) : Prop :=
  (∀ n : Fin N, 0 < fM n) ∧ ∑ n : Fin N, fM n ≤ fMax

@[simp]
theorem withinCpuBudget_iff {N : ℕ} (fMax : ℝ) (fM : Fin N → ℝ) :
    WithinCpuBudget fMax fM ↔ (∀ n : Fin N, 0 < fM n) ∧ ∑ n : Fin N, fM n ≤ fMax := by
  rfl

/-- Minimum inter-antenna separation constraint `C4`: `‖d_m - d_k‖ ≥ d₀` for `m ≠ k`. -/
def AntennaSeparated {M : ℕ} (d0 : ℝ) (d : Fin M → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ m k : Fin M, m ≠ k → d0 ≤ ‖d m - d k‖

@[simp]
theorem antennaSeparated_iff {M : ℕ} (d0 : ℝ) (d : Fin M → EuclideanSpace ℝ (Fin 2)) :
    AntennaSeparated d0 d ↔ ∀ m k : Fin M, m ≠ k → d0 ≤ ‖d m - d k‖ := by
  rfl

/-- Regularity condition ensuring `h_n(d) ≠ 0` so `equ:wn_zf` is well-defined and rates are
positive. -/
def NonzeroChannels {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (d : Fin M → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ n : Fin N, channelVector lam (ch n) d ≠ 0

@[simp]
theorem nonzeroChannels_iff {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (d : Fin M → EuclideanSpace ℝ (Fin 2)) :
    NonzeroChannels lam L ch d ↔ ∀ n : Fin N, channelVector lam (ch n) d ≠ 0 := by
  rfl

/-- Uplink transmission rate `R_n(d)` of user `n` via `equ:wn_zf` and
`equ:TransmissionRate_Rn_v2`. -/
noncomputable def userRate {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (n : Fin N) : ℝ :=
  zfRate (zfCombinerVec (channelVector lam (ch n) d)) (u n).txPower sigmaSq

theorem userRate_def {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    userRate lam L ch u sigmaSq d n =
      zfRate (zfCombinerVec (channelVector lam (ch n) d)) (u n).txPower sigmaSq := by
  rfl

/-- Under nonzero channels and positive transmit/noise parameters, every user rate is strictly
positive. -/
theorem userRate_pos {N M : ℕ} {lam : ℝ} {L : Fin N → ℕ}
    {ch : ∀ n, ChannelPaths (L n)} {u : Fin N → UserTask} {sigmaSq : ℝ}
    {d : Fin M → EuclideanSpace ℝ (Fin 2)} (hd : NonzeroChannels lam L ch d)
    (hu : ∀ n, (u n).IsPositive) (hσ : 0 < sigmaSq) (n : Fin N) :
    0 < userRate lam L ch u sigmaSq d n := by
  rw [userRate_def]
  have hw := zfCombinerVec_ne_zero (hd n)
  rcases (UserTask.isPositive_iff (u n)).mp (hu n) with ⟨-, -, -, -, -, -, hp, -⟩
  exact zfRate_pos hw hp hσ

/-- Per-user latency constraint `C5`: `T_n ≤ T̄_n` for every user `n`. -/
def WithinLatencyBound {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (β fM : Fin N → ℝ) : Prop :=
  ∀ n : Fin N,
    userLatency srv (u n) (userRate lam L ch u sigmaSq d n) (β n) (fM n) ≤
      (u n).maxLatency

@[simp]
theorem withinLatencyBound_iff {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (β fM : Fin N → ℝ) :
    WithinLatencyBound lam L ch srv u sigmaSq d β fM ↔
      ∀ n : Fin N,
        userLatency srv (u n) (userRate lam L ch u sigmaSq d n) (β n) (fM n) ≤
          (u n).maxLatency := by
  rfl

/-- Feasible set of the original mixed-integer optimization problem `P1` (`equ:P1`). -/
def feasibleSetP1 {N : ℕ} (M : ℕ) (lam A d0 : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ) :
    Set ((Fin M → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) × (Fin N → ℝ)) :=
  {x | InAntennaRegion A x.1 ∧ IsBinaryOffload x.2.1 ∧ WithinCpuBudget srv.maxCpuFreq x.2.2 ∧
    AntennaSeparated d0 x.1 ∧ NonzeroChannels lam L ch x.1 ∧
    WithinLatencyBound lam L ch srv u sigmaSq x.1 x.2.1 x.2.2}

@[simp]
theorem mem_feasibleSetP1 {N M : ℕ} {lam A d0 : ℝ} {L : Fin N → ℕ}
    {ch : ∀ n, ChannelPaths (L n)} {srv : MECServer} {u : Fin N → UserTask} {sigmaSq : ℝ}
    {x : (Fin M → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) × (Fin N → ℝ)} :
    x ∈ feasibleSetP1 M lam A d0 L ch srv u sigmaSq ↔
      InAntennaRegion A x.1 ∧ IsBinaryOffload x.2.1 ∧ WithinCpuBudget srv.maxCpuFreq x.2.2 ∧
        AntennaSeparated d0 x.1 ∧ NonzeroChannels lam L ch x.1 ∧
        WithinLatencyBound lam L ch srv u sigmaSq x.1 x.2.1 x.2.2 := by
  rfl

/-- Feasible set of the continuously relaxed problem `P2` (`equ:P2`). -/
def feasibleSetP2 {N : ℕ} (M : ℕ) (lam A d0 : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ) :
    Set ((Fin M → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) × (Fin N → ℝ)) :=
  {x | InAntennaRegion A x.1 ∧ InUnitOffload x.2.1 ∧ WithinCpuBudget srv.maxCpuFreq x.2.2 ∧
    AntennaSeparated d0 x.1 ∧ NonzeroChannels lam L ch x.1 ∧
    WithinLatencyBound lam L ch srv u sigmaSq x.1 x.2.1 x.2.2}

@[simp]
theorem mem_feasibleSetP2 {N M : ℕ} {lam A d0 : ℝ} {L : Fin N → ℕ}
    {ch : ∀ n, ChannelPaths (L n)} {srv : MECServer} {u : Fin N → UserTask} {sigmaSq : ℝ}
    {x : (Fin M → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) × (Fin N → ℝ)} :
    x ∈ feasibleSetP2 M lam A d0 L ch srv u sigmaSq ↔
      InAntennaRegion A x.1 ∧ InUnitOffload x.2.1 ∧ WithinCpuBudget srv.maxCpuFreq x.2.2 ∧
        AntennaSeparated d0 x.1 ∧ NonzeroChannels lam L ch x.1 ∧
        WithinLatencyBound lam L ch srv u sigmaSq x.1 x.2.1 x.2.2 := by
  rfl

/-- Joint objective function `T(d, β, f^M)` of problems `P1` and `P2`. -/
noncomputable def objectiveJoint {N : ℕ} (M : ℕ) (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (x : (Fin M → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) × (Fin N → ℝ)) : ℝ :=
  totalLatency srv u (userRate lam L ch u sigmaSq x.1) x.2.1 x.2.2

theorem objectiveJoint_def {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (x : (Fin M → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) × (Fin N → ℝ)) :
    objectiveJoint M lam L ch srv u sigmaSq x =
      totalLatency srv u (userRate lam L ch u sigmaSq x.1) x.2.1 x.2.2 := by
  rfl

/-- Feasible set of subproblem `P2-1` (`equ:P2-1`) over `(β, f^M)` for fixed antenna
positions `d`. -/
def feasibleSetP2_1 {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
  {y | InUnitOffload y.1 ∧ WithinCpuBudget srv.maxCpuFreq y.2 ∧
    WithinLatencyBound lam L ch srv u sigmaSq d y.1 y.2}

@[simp]
theorem mem_feasibleSetP2_1 {N M : ℕ} {lam : ℝ} {L : Fin N → ℕ}
    {ch : ∀ n, ChannelPaths (L n)} {srv : MECServer} {u : Fin N → UserTask} {sigmaSq : ℝ}
    {d : Fin M → EuclideanSpace ℝ (Fin 2)} {y : (Fin N → ℝ) × (Fin N → ℝ)} :
    y ∈ feasibleSetP2_1 lam L ch srv u sigmaSq d ↔
      InUnitOffload y.1 ∧ WithinCpuBudget srv.maxCpuFreq y.2 ∧
        WithinLatencyBound lam L ch srv u sigmaSq d y.1 y.2 := by
  rfl

/-- Objective function `T` of subproblem `P2-1` as a function of `(β, f^M)` for fixed `d`. -/
noncomputable def objectiveP2_1 {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (y : (Fin N → ℝ) × (Fin N → ℝ)) : ℝ :=
  totalLatency srv u (userRate lam L ch u sigmaSq d) y.1 y.2

theorem objectiveP2_1_def {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (y : (Fin N → ℝ) × (Fin N → ℝ)) :
    objectiveP2_1 lam L ch srv u sigmaSq d y =
      totalLatency srv u (userRate lam L ch u sigmaSq d) y.1 y.2 := by
  rfl

/-- Objective function `T` of subproblem `P2-2` (`equ:P2-2`) as a function of antenna positions
`d` for fixed `(β, f^M)`. -/
noncomputable def objectiveP2_2 {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (β fM : Fin N → ℝ) (d : Fin M → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  totalLatency srv u (userRate lam L ch u sigmaSq d) β fM

theorem objectiveP2_2_def {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (β fM : Fin N → ℝ) (d : Fin M → EuclideanSpace ℝ (Fin 2)) :
    objectiveP2_2 lam L ch srv u sigmaSq β fM d =
      totalLatency srv u (userRate lam L ch u sigmaSq d) β fM := by
  rfl

/-- Feasible set of subproblem `P2-2` (`equ:P2-2`) over antenna positions `d` for fixed
`(β, f^M)`. -/
def feasibleSetP2_2 {N : ℕ} (M : ℕ) (lam A d0 : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (β fM : Fin N → ℝ) : Set (Fin M → EuclideanSpace ℝ (Fin 2)) :=
  {d | InAntennaRegion A d ∧ AntennaSeparated d0 d ∧ NonzeroChannels lam L ch d ∧
    WithinLatencyBound lam L ch srv u sigmaSq d β fM}

@[simp]
theorem mem_feasibleSetP2_2 {N M : ℕ} {lam A d0 : ℝ} {L : Fin N → ℕ}
    {ch : ∀ n, ChannelPaths (L n)} {srv : MECServer} {u : Fin N → UserTask} {sigmaSq : ℝ}
    {β fM : Fin N → ℝ} {d : Fin M → EuclideanSpace ℝ (Fin 2)} :
    d ∈ feasibleSetP2_2 M lam A d0 L ch srv u sigmaSq β fM ↔
      InAntennaRegion A d ∧ AntennaSeparated d0 d ∧ NonzeroChannels lam L ch d ∧
        WithinLatencyBound lam L ch srv u sigmaSq d β fM := by
  rfl

/-! ### Relaxation, Decomposition, and Constraint Convexity -/

/-- Every feasible point of `P1` is feasible for its continuous relaxation `P2`. -/
theorem feasibleSetP1_subset_feasibleSetP2 {N : ℕ} (M : ℕ) (lam A d0 : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ) :
    feasibleSetP1 M lam A d0 L ch srv u sigmaSq ⊆
      feasibleSetP2 M lam A d0 L ch srv u sigmaSq := by
  intro x hx
  rcases (mem_feasibleSetP1).mp hx with ⟨hC1, hC2, hC3, hC4, hCh, hC5⟩
  exact ⟨hC1, hC2.inUnitOffload, hC3, hC4, hCh, hC5⟩

/-- The optimal value of the relaxed problem `P2` bounds that of `P1` from below. -/
theorem sInf_P2_le_sInf_P1 {N : ℕ} (M : ℕ) (lam A d0 : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (hne : (feasibleSetP1 M lam A d0 L ch srv u sigmaSq).Nonempty)
    (hbdd : BddBelow (objectiveJoint M lam L ch srv u sigmaSq ''
      feasibleSetP2 M lam A d0 L ch srv u sigmaSq)) :
    sInf (objectiveJoint M lam L ch srv u sigmaSq ''
        feasibleSetP2 M lam A d0 L ch srv u sigmaSq) ≤
      sInf (objectiveJoint M lam L ch srv u sigmaSq ''
        feasibleSetP1 M lam A d0 L ch srv u sigmaSq) := by
  refine csInf_le_csInf hbdd (hne.image _) ?_
  exact Set.image_mono (feasibleSetP1_subset_feasibleSetP2 M lam A d0 L ch srv u sigmaSq)

/-- Exact characterization of `P2` feasibility in terms of `P2-1`. -/
theorem mem_feasibleSetP2_iff_P2_1 {N M : ℕ} {lam A d0 : ℝ} {L : Fin N → ℕ}
    {ch : ∀ n, ChannelPaths (L n)} {srv : MECServer} {u : Fin N → UserTask} {sigmaSq : ℝ}
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (β fM : Fin N → ℝ) :
    (d, β, fM) ∈ feasibleSetP2 M lam A d0 L ch srv u sigmaSq ↔
      InAntennaRegion A d ∧ AntennaSeparated d0 d ∧ NonzeroChannels lam L ch d ∧
        (β, fM) ∈ feasibleSetP2_1 lam L ch srv u sigmaSq d := by
  simp only [mem_feasibleSetP2, mem_feasibleSetP2_1]
  tauto

/-- Exact characterization of `P2` feasibility in terms of `P2-2`. -/
theorem mem_feasibleSetP2_iff_P2_2 {N M : ℕ} {lam A d0 : ℝ} {L : Fin N → ℕ}
    {ch : ∀ n, ChannelPaths (L n)} {srv : MECServer} {u : Fin N → UserTask} {sigmaSq : ℝ}
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (β fM : Fin N → ℝ) :
    (d, β, fM) ∈ feasibleSetP2 M lam A d0 L ch srv u sigmaSq ↔
      InUnitOffload β ∧ WithinCpuBudget srv.maxCpuFreq fM ∧
        d ∈ feasibleSetP2_2 M lam A d0 L ch srv u sigmaSq β fM := by
  simp only [mem_feasibleSetP2, mem_feasibleSetP2_2]
  tauto

/-- The relaxed offloading constraint set `C2'` is convex. -/
theorem convex_inUnitOffload (N : ℕ) :
    Convex ℝ {β : Fin N → ℝ | InUnitOffload β} := by
  intro x hx y hy a b ha hb hab n
  have hx0 := (hx n).1
  have hx1 := (hx n).2
  have hy0 := (hy n).1
  have hy1 := (hy n).2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith⟩

/-- The CPU frequency allocation constraint set `C3` is convex. -/
theorem convex_withinCpuBudget (N : ℕ) (fMax : ℝ) :
    Convex ℝ {fM : Fin N → ℝ | WithinCpuBudget fMax fM} := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hxPos, hxSum⟩
  rcases hy with ⟨hyPos, hySum⟩
  refine ⟨fun n ↦ ?_, ?_⟩
  · by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hyPos n
    · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : 0 < a * x n := mul_pos haPos (hxPos n)
      have h2 : 0 ≤ b * y n := mul_nonneg hb (hyPos n).le
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using add_pos_of_pos_of_nonneg h1 h2
  · have hsum : ∑ n : Fin N, (a • x + b • y) n =
        a * ∑ n : Fin N, x n + b * ∑ n : Fin N, y n := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
    have ha_sum : a * ∑ n : Fin N, x n ≤ a * fMax := mul_le_mul_of_nonneg_left hxSum ha
    have hb_sum : b * ∑ n : Fin N, y n ≤ b * fMax := mul_le_mul_of_nonneg_left hySum hb
    rw [hsum]
    calc a * ∑ n : Fin N, x n + b * ∑ n : Fin N, y n
      _ ≤ a * fMax + b * fMax := add_le_add ha_sum hb_sum
      _ = (a + b) * fMax := by ring
      _ = fMax := by rw [hab, one_mul]

/-- The joint constraint set `C2' × C3` (without `C5`) is convex. -/
theorem convex_inUnitOffload_prod_withinCpuBudget (N : ℕ) (fMax : ℝ) :
    Convex ℝ {y : (Fin N → ℝ) × (Fin N → ℝ) | InUnitOffload y.1 ∧ WithinCpuBudget fMax y.2} := by
  change Convex ℝ ({β : Fin N → ℝ | InUnitOffload β} ×ˢ
    {fM : Fin N → ℝ | WithinCpuBudget fMax fM})
  exact (convex_inUnitOffload N).prod (convex_withinCpuBudget N fMax)

/-! ### PSO Operators for `P2-2` (`equ:ximyim`, `equ:w_linerdecrease`, `equ:PenaltyFunction`) -/

/-- Coordinatewise clamping onto `[-A, A]` from `equ:ximyim`. -/
def clampCoord (A x : ℝ) : ℝ := max (min x A) (-A)

theorem clampCoord_def (A x : ℝ) : clampCoord A x = max (min x A) (-A) := by
  rfl

/-- Clamping maps every real coordinate into `[-A, A]` when `0 ≤ A`. -/
theorem clampCoord_mem_Icc {A : ℝ} (hA : 0 ≤ A) (x : ℝ) :
    clampCoord A x ∈ Set.Icc (-A) A := by
  rw [clampCoord_def, Set.mem_Icc]
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

/-- Coordinatewise clamping is idempotent when `0 ≤ A`. -/
theorem clampCoord_idem {A : ℝ} (hA : 0 ≤ A) (x : ℝ) :
    clampCoord A (clampCoord A x) = clampCoord A x := by
  have hi := clampCoord_mem_Icc hA x
  simp only [Set.mem_Icc] at hi
  rw [clampCoord_def (x := clampCoord A x), min_eq_left hi.2, max_eq_left hi.1]

/-- Boundary projection onto the square domain `[-A, A] × [-A, A]` from `equ:ximyim`. -/
def clampAntenna (A : ℝ) (d : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ clampCoord A (d i)

@[simp]
theorem clampAntenna_apply (A : ℝ) (d : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    clampAntenna A d i = clampCoord A (d i) := by
  rfl

/-- Boundary projection maps every antenna position into `rectDomain A` when `0 ≤ A`. -/
theorem clampAntenna_mem_rectDomain {A : ℝ} (hA : 0 ≤ A) (d : EuclideanSpace ℝ (Fin 2)) :
    clampAntenna A d ∈ rectDomain A := by
  rw [mem_rectDomain]
  have h0 := clampCoord_mem_Icc hA (d 0)
  have h1 := clampCoord_mem_Icc hA (d 1)
  simp only [Set.mem_Icc] at h0 h1
  exact ⟨abs_le.mpr ⟨h0.1, h0.2⟩, abs_le.mpr ⟨h1.1, h1.2⟩⟩

/-- Boundary projection onto `rectDomain A` is idempotent when `0 ≤ A`. -/
theorem clampAntenna_idem {A : ℝ} (hA : 0 ≤ A) (d : EuclideanSpace ℝ (Fin 2)) :
    clampAntenna A (clampAntenna A d) = clampAntenna A d := by
  ext i
  simp [clampCoord_idem hA]

/-- Particle swarm velocity update `v_i(t + 1) = w v_i(t) + c₁ r₁ (d_popt - d_i(t)) +
c₂ r₂ (d_gopt - d_i(t))` from `equ:ViDi` (with previous-step velocity `v` correcting the
`v_i(t+1)` RHS index typo in `MA_MEC.tex:194`). -/
noncomputable def psoVelocityUpdate {M : ℕ} (w c₁ r₁ c₂ r₂ : ℝ)
    (v d dPopt dGopt : Fin M → EuclideanSpace ℝ (Fin 2))
    (m : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  w • v m + (c₁ * r₁) • (dPopt m - d m) + (c₂ * r₂) • (dGopt m - d m)

theorem psoVelocityUpdate_def {M : ℕ} (w c₁ r₁ c₂ r₂ : ℝ)
    (v d dPopt dGopt : Fin M → EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    psoVelocityUpdate w c₁ r₁ c₂ r₂ v d dPopt dGopt m =
      w • v m + (c₁ * r₁) • (dPopt m - d m) + (c₂ * r₂) • (dGopt m - d m) := by
  rfl

/-- Clamped particle swarm position update `d_i(t + 1) = Π_{[-A,A]^2}(d_i(t) + v_i(t + 1))`
combining `equ:ViDi` and `equ:ximyim`. -/
noncomputable def psoPositionUpdate {M : ℕ} (A w c₁ r₁ c₂ r₂ : ℝ)
    (v d dPopt dGopt : Fin M → EuclideanSpace ℝ (Fin 2))
    (m : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  clampAntenna A (d m + psoVelocityUpdate w c₁ r₁ c₂ r₂ v d dPopt dGopt m)

theorem psoPositionUpdate_def {M : ℕ} (A w c₁ r₁ c₂ r₂ : ℝ)
    (v d dPopt dGopt : Fin M → EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    psoPositionUpdate A w c₁ r₁ c₂ r₂ v d dPopt dGopt m =
      clampAntenna A (d m + psoVelocityUpdate w c₁ r₁ c₂ r₂ v d dPopt dGopt m) := by
  rfl

/-- Every clamped PSO position update preserves the antenna domain constraint `C1` when `0 ≤ A`. -/
theorem inAntennaRegion_psoPositionUpdate {M : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (w c₁ r₁ c₂ r₂ : ℝ) (v d dPopt dGopt : Fin M → EuclideanSpace ℝ (Fin 2)) :
    InAntennaRegion A (psoPositionUpdate A w c₁ r₁ c₂ r₂ v d dPopt dGopt) := by
  intro m
  exact clampAntenna_mem_rectDomain hA _

/-- Linearly decreasing PSO inertia weight `w(t) = w_max - (w_max - w_min) t / T` from
`equ:w_linerdecrease`. -/
noncomputable def inertiaWeight (wMax wMin : ℝ) (T t : ℕ) : ℝ :=
  wMax - (wMax - wMin) * (t : ℝ) / (T : ℝ)

theorem inertiaWeight_def (wMax wMin : ℝ) (T t : ℕ) :
    inertiaWeight wMax wMin T t = wMax - (wMax - wMin) * (t : ℝ) / (T : ℝ) := by
  rfl

/-- For `t ≤ T` and `0 < T`, the PSO inertia weight lies in `[w_min, w_max]`. -/
theorem inertiaWeight_mem_Icc {wMax wMin : ℝ} (hw : wMin ≤ wMax) {T t : ℕ}
    (hT : 0 < T) (ht : t ≤ T) :
    inertiaWeight wMax wMin T t ∈ Set.Icc wMin wMax := by
  rw [inertiaWeight_def, Set.mem_Icc]
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
  have hdiff : 0 ≤ wMax - wMin := sub_nonneg.mpr hw
  have hdiv0 : 0 ≤ (t : ℝ) / (T : ℝ) := div_nonneg ht0 hTR.le
  have hdiv1 : (t : ℝ) / (T : ℝ) ≤ 1 := (div_le_one hTR).mpr htT
  have hmul0 : 0 ≤ (wMax - wMin) * ((t : ℝ) / (T : ℝ)) := mul_nonneg hdiff hdiv0
  have hmul1 : (wMax - wMin) * ((t : ℝ) / (T : ℝ)) ≤ wMax - wMin := by
    nlinarith
  rw [mul_div_assoc]
  exact ⟨by linarith, by linarith⟩

/-- The PSO inertia weight is monotone nonincreasing in the iteration index `t`. -/
theorem inertiaWeight_antitone {wMax wMin : ℝ} (hw : wMin ≤ wMax) {T : ℕ} (hT : 0 < T)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    inertiaWeight wMax wMin T t₂ ≤ inertiaWeight wMax wMin T t₁ := by
  rw [inertiaWeight_def, inertiaWeight_def]
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdiff : 0 ≤ wMax - wMin := sub_nonneg.mpr hw
  have htR : (t₁ : ℝ) ≤ (t₂ : ℝ) := Nat.cast_le.mpr ht
  have hnum : (wMax - wMin) * (t₁ : ℝ) ≤ (wMax - wMin) * (t₂ : ℝ) :=
    mul_le_mul_of_nonneg_left htR hdiff
  linarith [div_le_div_of_nonneg_right hnum hTR.le]

/-- Number `N_d` of antenna pairs `(m, k)` with `m < k` violating `‖d_m - d_k‖ ≥ d₀`
(`equ:PenaltyFunction`). -/
noncomputable def separationViolations {M : ℕ} (d0 : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) : ℕ :=
  ∑ m : Fin M, ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ m < k),
    if ‖d m - d k‖ < d0 then 1 else 0

/-- There are zero antenna separation violations iff constraint `C4` holds. -/
theorem separationViolations_eq_zero_iff {M : ℕ} (d0 : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) :
    separationViolations d0 d = 0 ↔ AntennaSeparated d0 d := by
  classical
  unfold separationViolations
  simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    Finset.mem_filter, true_and, ite_eq_right_iff, one_ne_zero, imp_false, not_lt]
  constructor
  · intro h m k hmk
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · exact h m k hlt
    · simpa [norm_sub_rev] using h k m hgt
  · intro h m k hlt
    exact h m k hlt.ne

/-- Squared latency violation penalty sum for constraint `C5` (`equ:PenaltyFunction`). -/
noncomputable def latencyViolationSum {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (β fM : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N,
    (max 0 (userLatency srv (u n) (userRate lam L ch u sigmaSq d n) (β n) (fM n) -
      (u n).maxLatency)) ^ 2

/-- The squared latency violation sum is always nonnegative. -/
theorem latencyViolationSum_nonneg {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (β fM : Fin N → ℝ) :
    0 ≤ latencyViolationSum lam L ch srv u sigmaSq d β fM := by
  refine Finset.sum_nonneg fun n _ ↦ sq_nonneg _

/-- The latency violation sum vanishes iff every user meets latency constraint `C5`. -/
theorem latencyViolationSum_eq_zero_iff {N M : ℕ} (lam : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (β fM : Fin N → ℝ) :
    latencyViolationSum lam L ch srv u sigmaSq d β fM = 0 ↔
      WithinLatencyBound lam L ch srv u sigmaSq d β fM := by
  unfold latencyViolationSum
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ sq_nonneg _)]
  simp [withinLatencyBound_iff]

/-- Penalty function `P(d)` combining `C5` and `C4` violations (`equ:PenaltyFunction`). -/
noncomputable def penaltyFn {N M : ℕ} (lam d0 τ₁ τ₂ : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (β fM : Fin N → ℝ) : ℝ :=
  τ₁ * latencyViolationSum lam L ch srv u sigmaSq d β fM +
    τ₂ * (separationViolations d0 d : ℝ)

/-- The penalty function is nonnegative for nonnegative penalty weights. -/
theorem penaltyFn_nonneg {N M : ℕ} (lam d0 : ℝ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (L : Fin N → ℕ) (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask)
    (sigmaSq : ℝ) (d : Fin M → EuclideanSpace ℝ (Fin 2)) (β fM : Fin N → ℝ) :
    0 ≤ penaltyFn lam d0 τ₁ τ₂ L ch srv u sigmaSq d β fM := by
  unfold penaltyFn
  have h1 := mul_nonneg hτ₁ (latencyViolationSum_nonneg lam L ch srv u sigmaSq d β fM)
  have h2 : 0 ≤ τ₂ * (separationViolations d0 d : ℝ) := mul_nonneg hτ₂ (Nat.cast_nonneg _)
  exact add_nonneg h1 h2

/-- For strictly positive penalty weights, the penalty vanishes iff both `C4` and `C5` hold. -/
theorem penaltyFn_eq_zero_iff {N M : ℕ} (lam d0 : ℝ) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (L : Fin N → ℕ) (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask)
    (sigmaSq : ℝ) (d : Fin M → EuclideanSpace ℝ (Fin 2)) (β fM : Fin N → ℝ) :
    penaltyFn lam d0 τ₁ τ₂ L ch srv u sigmaSq d β fM = 0 ↔
      AntennaSeparated d0 d ∧ WithinLatencyBound lam L ch srv u sigmaSq d β fM := by
  unfold penaltyFn
  have h1 : 0 ≤ τ₁ * latencyViolationSum lam L ch srv u sigmaSq d β fM :=
    mul_nonneg hτ₁.le (latencyViolationSum_nonneg lam L ch srv u sigmaSq d β fM)
  have h2 : 0 ≤ τ₂ * (separationViolations d0 d : ℝ) := mul_nonneg hτ₂.le (Nat.cast_nonneg _)
  rw [add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, mul_eq_zero,
    or_iff_right hτ₁.ne', or_iff_right hτ₂.ne',
    Nat.cast_eq_zero, separationViolations_eq_zero_iff, latencyViolationSum_eq_zero_iff]
  exact and_comm

/-- Fitness function `F(d) = T(d) + P(d)` for `P2-2` (`equ:FitnessFunction`). -/
noncomputable def fitnessFn {N M : ℕ} (lam d0 τ₁ τ₂ : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (β fM : Fin N → ℝ) : ℝ :=
  totalLatency srv u (userRate lam L ch u sigmaSq d) β fM +
    penaltyFn lam d0 τ₁ τ₂ L ch srv u sigmaSq d β fM

theorem fitnessFn_def {N M : ℕ} (lam d0 τ₁ τ₂ : ℝ) (L : Fin N → ℕ)
    (ch : ∀ n, ChannelPaths (L n)) (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (β fM : Fin N → ℝ) :
    fitnessFn lam d0 τ₁ τ₂ L ch srv u sigmaSq d β fM =
      totalLatency srv u (userRate lam L ch u sigmaSq d) β fM +
        penaltyFn lam d0 τ₁ τ₂ L ch srv u sigmaSq d β fM := by
  rfl

/-- With nonnegative penalty weights, the PSO fitness function upper-bounds total latency. -/
theorem totalLatency_le_fitnessFn {N M : ℕ} (lam d0 : ℝ) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) (L : Fin N → ℕ) (ch : ∀ n, ChannelPaths (L n))
    (srv : MECServer) (u : Fin N → UserTask) (sigmaSq : ℝ)
    (d : Fin M → EuclideanSpace ℝ (Fin 2)) (β fM : Fin N → ℝ) :
    totalLatency srv u (userRate lam L ch u sigmaSq d) β fM ≤
      fitnessFn lam d0 τ₁ τ₂ L ch srv u sigmaSq d β fM := by
  rw [fitnessFn_def]
  exact le_add_of_nonneg_right
    (penaltyFn_nonneg lam d0 hτ₁ hτ₂ L ch srv u sigmaSq d β fM)

/-- For any `P2-2` feasible antenna configuration `d`, the penalty vanishes and the PSO fitness
function coincides with the `P2-2` objective `T(d)`. -/
theorem fitnessFn_eq_objectiveP2_2_of_mem {N M : ℕ} {lam A d0 : ℝ} (τ₁ τ₂ : ℝ)
    {L : Fin N → ℕ} {ch : ∀ n, ChannelPaths (L n)} {srv : MECServer} {u : Fin N → UserTask}
    {sigmaSq : ℝ} {β fM : Fin N → ℝ} {d : Fin M → EuclideanSpace ℝ (Fin 2)}
    (hd : d ∈ feasibleSetP2_2 M lam A d0 L ch srv u sigmaSq β fM) :
    fitnessFn lam d0 τ₁ τ₂ L ch srv u sigmaSq d β fM =
      objectiveP2_2 lam L ch srv u sigmaSq β fM d := by
  have hd' := (mem_feasibleSetP2_2).mp hd
  have hzero : penaltyFn lam d0 τ₁ τ₂ L ch srv u sigmaSq d β fM = 0 := by
    unfold penaltyFn
    have h1 : latencyViolationSum lam L ch srv u sigmaSq d β fM = 0 :=
      (latencyViolationSum_eq_zero_iff lam L ch srv u sigmaSq d β fM).mpr hd'.2.2.2
    have h2 : separationViolations d0 d = 0 :=
      (separationViolations_eq_zero_iff d0 d).mpr hd'.2.1
    rw [h1, h2]
    simp
  rw [fitnessFn_def, objectiveP2_2_def, hzero, add_zero]

end Papers.arxiv_2403_11806
