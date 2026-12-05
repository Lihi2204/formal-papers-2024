module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Brodskyi, Vitaliy Gyrya, Anatoly
   Zlotnik, "Simulation of Gas Mixture Dynamics in a Pipeline Network using Explicit
   Staggered-Grid Discretization", arXiv:2404.04451 (v1), https://arxiv.org/abs/2404.04451v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2404_04451.Compressibility
public import Papers.arxiv_2404_04451.NodalBoundary
public import Papers.arxiv_2404_04451.SinglePipeBenchmark
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five-Node Pipeline Network Benchmarks, Transient Schedules, and EOS Comparisons

This module formalizes the five-node, five-pipe, three-compressor gas transmission network
benchmarks, 24-hour periodic boundary schedules, single-gas staggered-grid reduction, smooth
hyperbolic-tangent hydrogen blending profile, and ideal versus non-ideal equation-of-state (EOS)
comparisons under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_04451.testNet_edgeFinset_eq`,
  `Papers.arxiv_2404_04451.testNet_edgeFinset_card`,
  `Papers.arxiv_2404_04451.testNet_adj_lt`,
  `Papers.arxiv_2404_04451.testNet_has_undirected_diamond_cycle`,
  `Papers.arxiv_2404_04451.benchmarkPipeGeometry_isPhysical_and_total_length`: five-edge topology,
  directed acyclicity, undirected diamond cycle witness, and `240` km total pipe length on
  `benchmarkPipeGeometry`.
* `Papers.arxiv_2404_04451.testNetInitMu1`, `Papers.arxiv_2404_04451.testNetInitMu2`,
  `Papers.arxiv_2404_04451.testNetInitMu3`,
  `Papers.arxiv_2404_04451.testNetInitCompression`,
  `Papers.arxiv_2404_04451.testNetSlackPressureN1`,
  `Papers.arxiv_2404_04451.testNetInitWithdrawal`,
  `Papers.arxiv_2404_04451.testNetSteadyFlowExact`,
  `Papers.arxiv_2404_04451.testNetSteadyFlowTabulated`,
  `Papers.arxiv_2404_04451.testNet_steadyFlowExact_excessAt`,
  `Papers.arxiv_2404_04451.testNet_compressor_discharge_consistency`: initial nodal and pipe
  steady-state data, exact Kirchhoff balance, and compressor discharge verification.
* `Papers.arxiv_2404_04451.testNetPeriod`, `Papers.arxiv_2404_04451.testNetModPeriod`,
  `Papers.arxiv_2404_04451.testNetWithdrawalN3`,
  `Papers.arxiv_2404_04451.testNetWithdrawalN5Base`,
  `Papers.arxiv_2404_04451.testNetWithdrawalN5`,
  `Papers.arxiv_2404_04451.testNetWithdrawalN5PrintedBase`,
  `Papers.arxiv_2404_04451.testNetBoostC1`,
  `Papers.arxiv_2404_04451.testNetBoostC2Base`,
  `Papers.arxiv_2404_04451.testNetBoostC2`,
  `Papers.arxiv_2404_04451.testNetBoostC3`: 24-hour periodic withdrawal and compressor schedules
  with knot exactness, continuity, periodicity, and physical bounds.
* `Papers.arxiv_2404_04451.testNetDtFine`,
  `Papers.arxiv_2404_04451.testNet_pureNG_upwindComponentFlux`,
  `Papers.arxiv_2404_04451.testNet_pureNG_stepCellDensity`,
  `Papers.arxiv_2404_04451.testNet_pureNG_nodal_reduction`,
  `Papers.arxiv_2404_04451.testNetHydrogenSupply`,
  `Papers.arxiv_2404_04451.testNet_strictMono_hydrogenSupply`,
  `Papers.arxiv_2404_04451.testNet_tendsto_hydrogenSupply_atTop`: homogeneous natural-gas
  scheme reduction and analytical properties of the smooth `tanh` hydrogen supply profile.
* `Papers.arxiv_2404_04451.testNetDtCoarse`, `Papers.arxiv_2404_04451.testNetSimSlopes`,
  `Papers.arxiv_2404_04451.testNet_pureNG_nonIdeal_lt_ideal`,
  `Papers.arxiv_2404_04451.testNet_pureH2_ideal_lt_nonIdeal`,
  `Papers.arxiv_2404_04451.testNet_pipeline_regime_eos_pressure_gap`,
  `Papers.arxiv_2404_04451.testNet_nodalPressureExplicit_N5_gap`,
  `Papers.arxiv_2404_04451.testNet_discrete_mass_conservation_fine`,
  `Papers.arxiv_2404_04451.testNet_discrete_mass_conservation_coarse`: ideal vs. non-ideal EOS
  pressure inequalities, MPa-scale pipeline pressure gap, and zero exact-arithmetic global mass
  discrepancy at `Δt = 0.02` s and `Δt = 0.1` s.

## Source correspondence

* Section 5.2 (`\label{sec:testnetwork_example}`, lines 697–700 of
  `main.tex`, `arXiv:2404.04451v1`) and Section 5.2.1
  (`\label{sec:testnetwork_def}`, lines 701–826, Figure 7 `\label{fig:network}`, Tables 1–4
  `\label{tab:pipe_physical_parameters}`,
  Eqs. (48)–(49)): topology, diamond loop, initial conditions, and 24-hour boundary schedules.
* Section 5.2.2 (`\label{sec:testnetwork_onegas}`, lines 836–839, Figure 8 `\label{fig:one gas}`):
  homogeneous single-gas staggered-grid reduction and fine-step (`Δt = 0.02`) mass conservation.
* Section 5.2.3 (`\label{sec:testnetwork_mixture}`, lines 849–856, Figure 9
  `\label{fig:comparison_with_lumped_elements}`, Eq. (50) `\label{eq:hydrogen_condition_example}`):
  smooth `tanh` hydrogen supply concentration at slack node `N1`.
* Section 5.2.4 (`\label{sec:testnetwork_eos}`, lines 857–875, Figure 10
  `\label{fig:ideal_nonideal}`): ideal vs. linear-compressibility non-ideal EOS pressure shifts and
  coarse-step (`Δt = 0.1`) global discrete mass conservation.

## Formalization Notes

* In `arXiv:2404.04451v1`, Section 5.2.1 (`\label{sec:testnetwork_def}`, Eq. (49), line 807 vs.
  line 811), the fourth branch (`48000 < t ≤ 51600`) of `F_5^d(t)` prints
  `193 / 50 - 5 t / 90000` (`3.86`), whereas line 811 specifies linear interpolation between
  `(48000, 180)` and `(51600, 150)`, which has exact intercept `58 / 15`
  (`testNetWithdrawalN5Base`). Rounding `58 / 15` to `193 / 50` introduces a `1` kg/s discrepancy on
  `(48000, 51600]` (`testNetWithdrawalN5_printed_discrepancy_le_one`). Both formulas are formalized
  and compared.
-/

public section

namespace Papers.arxiv_2404_04451

open scoped Topology

/-! ### 1. Five-Node Topology, Undirected Diamond Loop, and Pipe Geometry -/

section TopologyAndGeometry

/-- Explicit enumeration of the five directed edges of `benchmarkDigraph`. -/
theorem testNet_edgeFinset_eq :
    edgeFinset benchmarkDigraph = {(0, 1), (1, 2), (2, 3), (1, 3), (3, 4)} := by
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp

/-- The five-node benchmark network has exactly five directed pipes. -/
@[simp]
theorem testNet_edgeFinset_card : (edgeFinset benchmarkDigraph).card = 5 := by
  rw [testNet_edgeFinset_eq]; decide

/-- Incoming pipe finset at each node `q : Fin 5` of `benchmarkDigraph`. -/
theorem testNet_incomingEdges_eq (q : Fin 5) :
    incomingEdges benchmarkDigraph q =
      if q = 0 then ∅
      else if q = 1 then {(0, 1)}
      else if q = 2 then {(1, 2)}
      else if q = 3 then {(2, 3), (1, 3)}
      else {(3, 4)} := by
  fin_cases q <;> (ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp)

/-- Outgoing pipe finset at each node `q : Fin 5` of `benchmarkDigraph`. -/
theorem testNet_outgoingEdges_eq (q : Fin 5) :
    outgoingEdges benchmarkDigraph q =
      if q = 0 then {(0, 1)}
      else if q = 1 then {(1, 2), (1, 3)}
      else if q = 2 then {(2, 3)}
      else if q = 3 then {(3, 4)}
      else ∅ := by
  fin_cases q <;> (ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp)

/-- Incident pipe finset at each node `q : Fin 5` of `benchmarkDigraph`. -/
theorem testNet_incidentEdges_eq (q : Fin 5) :
    incidentEdges benchmarkDigraph q =
      if q = 0 then {(0, 1)}
      else if q = 1 then {(1, 2), (1, 3), (0, 1)}
      else if q = 2 then {(2, 3), (1, 2)}
      else if q = 3 then {(3, 4), (2, 3), (1, 3)}
      else {(3, 4)} := by
  fin_cases q <;> (ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp)

/-- Strict topological vertex ordering of `benchmarkDigraph`: `benchmarkDigraph.Adj u v → u < v`. -/
theorem testNet_adj_lt {u v : Fin 5} (h : benchmarkDigraph.Adj u v) : u < v := by
  fin_cases u <;> fin_cases v <;> simp at h ⊢

/-- Looplessness of `benchmarkDigraph`. -/
theorem testNet_not_adj_self (u : Fin 5) : ¬ benchmarkDigraph.Adj u u :=
  fun h ↦ lt_irrefl u (testNet_adj_lt h)

private lemma testNet_transGen_lt {u v : Fin 5}
    (h : Relation.TransGen benchmarkDigraph.Adj u v) : u < v := by
  induction h with
  | single hadj => exact testNet_adj_lt hadj
  | tail _ hadj ih => exact ih.trans (testNet_adj_lt hadj)

/-- Directed acyclicity of `benchmarkDigraph`: no nonempty directed walk returns to its start. -/
theorem testNet_directed_acyclic (u : Fin 5) : ¬ Relation.TransGen benchmarkDigraph.Adj u u :=
  fun h ↦ lt_irrefl u (testNet_transGen_lt h)

private lemma testNet_uadj_12 : (pipelineUnderlyingGraph benchmarkDigraph).Adj 1 2 :=
  pipelineUnderlyingGraph_adj_of_adj (by decide) (by simp)

private lemma testNet_uadj_23 : (pipelineUnderlyingGraph benchmarkDigraph).Adj 2 3 :=
  pipelineUnderlyingGraph_adj_of_adj (by decide) (by simp)

private lemma testNet_uadj_13 : (pipelineUnderlyingGraph benchmarkDigraph).Adj 1 3 :=
  pipelineUnderlyingGraph_adj_of_adj (by decide) (by simp)

/-- Two-edge undirected path `1 → 2 → 3` along the upper diamond branch between `N2` and `N4`. -/
def testNetUpperDiamondWalk : (pipelineUnderlyingGraph benchmarkDigraph).Walk 1 3 :=
  SimpleGraph.Walk.cons testNet_uadj_12
    (SimpleGraph.Walk.cons testNet_uadj_23 SimpleGraph.Walk.nil)

/-- Single-edge undirected path `1 → 3` along the lower parallel branch between `N2` and `N4`. -/
def testNetLowerDiamondWalk : (pipelineUnderlyingGraph benchmarkDigraph).Walk 1 3 :=
  SimpleGraph.Walk.cons testNet_uadj_13 SimpleGraph.Walk.nil

/-- Closed three-edge undirected cycle `1 → 2 → 3 → 1` in `pipelineUnderlyingGraph benchmarkDigraph`
witnessing the looped diamond topology. -/
def testNetDiamondCycle : (pipelineUnderlyingGraph benchmarkDigraph).Walk 1 1 :=
  SimpleGraph.Walk.cons testNet_uadj_12
    (SimpleGraph.Walk.cons testNet_uadj_23
      (SimpleGraph.Walk.cons testNet_uadj_13.symm SimpleGraph.Walk.nil))

/-- **Undirected Diamond Cycle Witness**: `pipelineUnderlyingGraph benchmarkDigraph` admits two
distinct simple paths (`1 → 2 → 3` and `1 → 3`) between nodes `1` and `3` and a 3-cycle
`testNetDiamondCycle`, so it is neither acyclic nor a tree. -/
theorem testNet_has_undirected_diamond_cycle :
    testNetUpperDiamondWalk.IsPath ∧
      testNetLowerDiamondWalk.IsPath ∧
      testNetUpperDiamondWalk ≠ testNetLowerDiamondWalk ∧
      testNetDiamondCycle.IsCycle ∧
      ¬ (pipelineUnderlyingGraph benchmarkDigraph).IsAcyclic ∧
      ¬ (pipelineUnderlyingGraph benchmarkDigraph).IsTree := by
  have hp1 : testNetUpperDiamondWalk.IsPath := SimpleGraph.Walk.IsPath.mk' (by decide)
  have hp2 : testNetLowerDiamondWalk.IsPath := SimpleGraph.Walk.IsPath.mk' (by decide)
  have hne : testNetUpperDiamondWalk ≠ testNetLowerDiamondWalk := fun h ↦ by
    have hlen := congrArg SimpleGraph.Walk.length h
    simp [testNetUpperDiamondWalk, testNetLowerDiamondWalk] at hlen
  have hcyc : testNetDiamondCycle.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    exact ⟨by decide, by simp [testNetDiamondCycle], by decide⟩
  have hnot_acyc : ¬ (pipelineUnderlyingGraph benchmarkDigraph).IsAcyclic := fun h ↦ h _ hcyc
  exact ⟨hp1, hp2, hne, hcyc, hnot_acyc, fun htree ↦ hnot_acyc htree.isAcyclic⟩

/-- Physical admissibility and `240,000` m (`240` km) total length of `benchmarkPipeGeometry`. -/
theorem benchmarkPipeGeometry_isPhysical_and_total_length :
    (∀ k : Fin 5 × Fin 5, (benchmarkPipeGeometry k).IsPhysical) ∧
      ∑ k ∈ edgeFinset benchmarkDigraph, (benchmarkPipeGeometry k).length = 240000 := by
  refine ⟨benchmarkPipeGeometry_isPhysical, ?_⟩
  rw [testNet_edgeFinset_eq]
  simp [Finset.sum_insert, benchmarkPipeGeometry_01, benchmarkPipeGeometry_12,
    benchmarkPipeGeometry_23, benchmarkPipeGeometry_13, benchmarkPipeGeometry_34]
  norm_num

/-- Positivity of area and spatial step size on `benchmarkPipeGeometry` for positive cell counts. -/
theorem testNet_benchmarkPipeGeometry_pos (k : Fin 5 × Fin 5) {m : ℕ} (hm : 0 < m) :
    0 < (benchmarkPipeGeometry k).area ∧
      0 < pipeStepSize (benchmarkPipeGeometry k).length m :=
  ⟨PipeGeometry.area_pos (benchmarkPipeGeometry_isPhysical k),
    pipeStepSize_pos ((PipeGeometry.isPhysical_iff _).mp (benchmarkPipeGeometry_isPhysical k)).1 hm⟩

end TopologyAndGeometry

/-! ### 2. Compressor Locations, Nodal Boundary Data, and Steady-State Initial Conditions -/

section SteadyInitialData

/-- Initial boost ratio `μ₁(0) = 1.5290113` of compressor `C1` at `N1` into `(0, 1)`. -/
noncomputable def testNetInitMu1 : ℝ := 1.5290113

lemma testNetInitMu1_def : testNetInitMu1 = 1.5290113 := by rfl

@[simp] lemma testNetInitMu1_gt_one : 1 < testNetInitMu1 := by norm_num [testNetInitMu1_def]
@[simp] lemma testNetInitMu1_pos : 0 < testNetInitMu1 := by linarith [testNetInitMu1_gt_one]

/-- Initial boost ratio `μ₂(0) = 1.1128863` of compressor `C2` at `N2` into `(1, 2)`. -/
noncomputable def testNetInitMu2 : ℝ := 1.1128863

lemma testNetInitMu2_def : testNetInitMu2 = 1.1128863 := by rfl

@[simp] lemma testNetInitMu2_gt_one : 1 < testNetInitMu2 := by norm_num [testNetInitMu2_def]
@[simp] lemma testNetInitMu2_pos : 0 < testNetInitMu2 := by linarith [testNetInitMu2_gt_one]

/-- Initial boost ratio `μ₃(0) = 1.2242249` of compressor `C3` at `N4` into `(3, 4)`. -/
noncomputable def testNetInitMu3 : ℝ := 1.2242249

lemma testNetInitMu3_def : testNetInitMu3 = 1.2242249 := by rfl

@[simp] lemma testNetInitMu3_gt_one : 1 < testNetInitMu3 := by norm_num [testNetInitMu3_def]
@[simp] lemma testNetInitMu3_pos : 0 < testNetInitMu3 := by linarith [testNetInitMu3_gt_one]

/-- Initial edge compression ratios across the network (`1` on uncompressed pipes). -/
noncomputable def testNetInitCompression (k : Fin 5 × Fin 5) : ℝ :=
  if k = (0, 1) then testNetInitMu1
  else if k = (1, 2) then testNetInitMu2
  else if k = (3, 4) then testNetInitMu3
  else 1

lemma testNetInitCompression_def (k : Fin 5 × Fin 5) :
    testNetInitCompression k =
      if k = (0, 1) then testNetInitMu1
      else if k = (1, 2) then testNetInitMu2
      else if k = (3, 4) then testNetInitMu3
      else 1 := by rfl

/-- Every edge has compression `≥ 1`, with strict boost `> 1` iff `k` is one of the three
compressor pipes `(0, 1)`, `(1, 2)`, or `(3, 4)`. -/
theorem testNet_initCompression_bounds_and_support :
    (∀ k ∈ edgeFinset benchmarkDigraph, 1 ≤ testNetInitCompression k) ∧
      ∀ k : Fin 5 × Fin 5, 1 < testNetInitCompression k ↔
        k = (0, 1) ∨ k = (1, 2) ∨ k = (3, 4) := by
  refine ⟨fun k _ ↦ ?_, fun k ↦ ?_⟩
  · rw [testNetInitCompression_def]
    split_ifs <;> linarith [testNetInitMu1_gt_one, testNetInitMu2_gt_one, testNetInitMu3_gt_one]
  · rw [testNetInitCompression_def]
    split_ifs with h01 h12 h34
    · simp [h01]
    · simp [h12]
    · simp [h34]
    · simp [h01, h12, h34]

/-- Prescribed slack-node pressure `3.447378645 × 10⁶` Pa (`3.447378645` MPa) at node `0`. -/
noncomputable def testNetSlackPressureN1 : ℝ := 3.447378645e6

lemma testNetSlackPressureN1_def : testNetSlackPressureN1 = 3.447378645e6 := by rfl

@[simp] lemma testNetSlackPressureN1_pos : 0 < testNetSlackPressureN1 := by
  norm_num [testNetSlackPressureN1_def]

/-- Initial nodal mass withdrawal rates `![0, 0, 150, 0, 150]` (kg/s). -/
noncomputable def testNetInitWithdrawal : Fin 5 → ℝ := ![0, 0, 150, 0, 150]

lemma testNetInitWithdrawal_def : testNetInitWithdrawal = ![0, 0, 150, 0, 150] := by rfl

/-- Initial nodal mass supply rates `![300, 0, 0, 0, 0]` (kg/s) at slack node `0`. -/
noncomputable def testNetInitSupply : Fin 5 → ℝ := ![300, 0, 0, 0, 0]

lemma testNetInitSupply_def : testNetInitSupply = ![300, 0, 0, 0, 0] := by rfl

/-- Complementarity and global `300` kg/s balance of initial nodal withdrawals and supplies. -/
theorem testNet_initFlow_complementary_and_balanced :
    (∀ q : Fin 5, IsComplementaryNodalFlow (testNetInitWithdrawal q) (testNetInitSupply q)) ∧
      (∑ q : Fin 5, testNetInitWithdrawal q) = 300 ∧
      (∑ q : Fin 5, testNetInitSupply q) = 300 := by
  refine ⟨fun q ↦ ?_, ?_, ?_⟩
  · rw [isComplementaryNodalFlow_iff, testNetInitWithdrawal_def, testNetInitSupply_def]
    fin_cases q <;> norm_num
  · simp [testNetInitWithdrawal_def, Fin.sum_univ_five]; norm_num
  · simp [testNetInitSupply_def, Fin.sum_univ_five]

/-- Exact rational steady-state pipe mass flows (`300`, `700 / 3`, `250 / 3`, `200 / 3`, `150`
kg/s) at `t = 0`. -/
noncomputable def testNetSteadyFlowExact (k : Fin 5 × Fin 5) : ℝ :=
  if k = (0, 1) then 300
  else if k = (1, 2) then 700 / 3
  else if k = (2, 3) then 250 / 3
  else if k = (1, 3) then 200 / 3
  else if k = (3, 4) then 150
  else 0

lemma testNetSteadyFlowExact_def (k : Fin 5 × Fin 5) :
    testNetSteadyFlowExact k =
      if k = (0, 1) then 300
      else if k = (1, 2) then 700 / 3
      else if k = (2, 3) then 250 / 3
      else if k = (1, 3) then 200 / 3
      else if k = (3, 4) then 150
      else 0 := by rfl

/-- Tabulated 4-significant-figure steady pipe mass flows (`300.0`, `233.3`, `83.33`, `66.66`,
`150.0` kg/s) at `t = 0`. -/
noncomputable def testNetSteadyFlowTabulated (k : Fin 5 × Fin 5) : ℝ :=
  if k = (0, 1) then 300.0
  else if k = (1, 2) then 233.3
  else if k = (2, 3) then 83.33
  else if k = (1, 3) then 66.66
  else if k = (3, 4) then 150.0
  else 0

lemma testNetSteadyFlowTabulated_def (k : Fin 5 × Fin 5) :
    testNetSteadyFlowTabulated k =
      if k = (0, 1) then 300.0
      else if k = (1, 2) then 233.3
      else if k = (2, 3) then 83.33
      else if k = (1, 3) then 66.66
      else if k = (3, 4) then 150.0
      else 0 := by rfl

private lemma testNet_incoming_sub_outgoing_eq (Q : Fin 5 × Fin 5 → ℝ) (q : Fin 5) :
    (∑ k ∈ incomingEdges benchmarkDigraph q, Q k) -
        (∑ k ∈ outgoingEdges benchmarkDigraph q, Q k) =
      if q = 0 then -Q (0, 1)
      else if q = 1 then Q (0, 1) - (Q (1, 2) + Q (1, 3))
      else if q = 2 then Q (1, 2) - Q (2, 3)
      else if q = 3 then (Q (2, 3) + Q (1, 3)) - Q (3, 4)
      else Q (3, 4) := by
  rw [testNet_incomingEdges_eq, testNet_outgoingEdges_eq]
  fin_cases q <;> simp

/-- **Exact Kirchhoff Steady Mass Balance**: `testNetSteadyFlowExact` satisfies exact nodal flow
conservation via `TauCeti.excessAt` across all five nodes, while `testNetSteadyFlowTabulated`
agrees within `< 0.04` kg/s per pipe and `< 0.05` kg/s per junction. -/
theorem testNet_steadyFlowExact_excessAt (q : Fin 5) :
    TauCeti.excessAt (Q := benchmarkDigraph.AdjHom)
        (fun v w _ ↦ testNetSteadyFlowExact (v, w)) q =
      netNodalWithdrawal (testNetInitWithdrawal q) (testNetInitSupply q) ∧
    (∑ k ∈ incomingEdges benchmarkDigraph q, testNetSteadyFlowExact k) -
        (∑ k ∈ outgoingEdges benchmarkDigraph q, testNetSteadyFlowExact k) =
      netNodalWithdrawal (testNetInitWithdrawal q) (testNetInitSupply q) ∧
    (∀ k ∈ edgeFinset benchmarkDigraph,
      |testNetSteadyFlowTabulated k - testNetSteadyFlowExact k| < 0.04) ∧
    |(∑ k ∈ incomingEdges benchmarkDigraph q, testNetSteadyFlowTabulated k) -
        (∑ k ∈ outgoingEdges benchmarkDigraph q, testNetSteadyFlowTabulated k) -
        netNodalWithdrawal (testNetInitWithdrawal q) (testNetInitSupply q)| < 0.05 := by
  rw [← steady_nodal_balance_eq_excessAt]
  have hex : (∑ k ∈ incomingEdges benchmarkDigraph q, testNetSteadyFlowExact k) -
      (∑ k ∈ outgoingEdges benchmarkDigraph q, testNetSteadyFlowExact k) =
      netNodalWithdrawal (testNetInitWithdrawal q) (testNetInitSupply q) := by
    rw [testNet_incoming_sub_outgoing_eq, netNodalWithdrawal_def,
      testNetInitWithdrawal_def, testNetInitSupply_def]
    fin_cases q <;> norm_num [testNetSteadyFlowExact_def]
  have hedge : ∀ k ∈ edgeFinset benchmarkDigraph,
      |testNetSteadyFlowTabulated k - testNetSteadyFlowExact k| < 0.04 := by
    rw [testNet_edgeFinset_eq]; intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [testNetSteadyFlowTabulated_def, testNetSteadyFlowExact_def]
  have htab : |(∑ k ∈ incomingEdges benchmarkDigraph q, testNetSteadyFlowTabulated k) -
      (∑ k ∈ outgoingEdges benchmarkDigraph q, testNetSteadyFlowTabulated k) -
      netNodalWithdrawal (testNetInitWithdrawal q) (testNetInitSupply q)| < 0.05 := by
    rw [testNet_incoming_sub_outgoing_eq, netNodalWithdrawal_def,
      testNetInitWithdrawal_def, testNetInitSupply_def]
    fin_cases q <;> norm_num [testNetSteadyFlowTabulated_def]
  exact ⟨hex, hex, hedge, htab⟩

/-- Initial nodal suction pressures (MPa) across `Fin 5` at `t = 0`. -/
noncomputable def testNetInitNodePressureMPa : Fin 5 → ℝ :=
  ![3.447378645, 4.6112053, 3.5400783, 3.5043953, 3.4473786]

lemma testNetInitNodePressureMPa_def :
    testNetInitNodePressureMPa =
      ![3.447378645, 4.6112053, 3.5400783, 3.5043953, 3.4473786] := by rfl

/-- Initial pipe inlet pressures (MPa) at `t = 0`. -/
noncomputable def testNetInitPipeInPressureMPa (k : Fin 5 × Fin 5) : ℝ :=
  if k = (0, 1) then 5.2710811
  else if k = (1, 2) then 5.1317472
  else if k = (2, 3) then 3.5400783
  else if k = (1, 3) then 4.6112053
  else if k = (3, 4) then 4.2901680
  else 0

lemma testNetInitPipeInPressureMPa_def (k : Fin 5 × Fin 5) :
    testNetInitPipeInPressureMPa k =
      if k = (0, 1) then 5.2710811
      else if k = (1, 2) then 5.1317472
      else if k = (2, 3) then 3.5400783
      else if k = (1, 3) then 4.6112053
      else if k = (3, 4) then 4.2901680
      else 0 := by rfl

/-- Initial pipe outlet pressures (MPa) at `t = 0`. -/
noncomputable def testNetInitPipeOutPressureMPa (k : Fin 5 × Fin 5) : ℝ :=
  if k = (0, 1) then 4.6112053
  else if k = (1, 2) then 3.5400783
  else if k = (2, 3) then 3.5043953
  else if k = (1, 3) then 3.5043953
  else if k = (3, 4) then 3.4473786
  else 0

lemma testNetInitPipeOutPressureMPa_def (k : Fin 5 × Fin 5) :
    testNetInitPipeOutPressureMPa k =
      if k = (0, 1) then 4.6112053
      else if k = (1, 2) then 3.5400783
      else if k = (2, 3) then 3.5043953
      else if k = (1, 3) then 3.5043953
      else if k = (3, 4) then 3.4473786
      else 0 := by rfl

/-- **Initial Compressor Discharge Consistency & Junction Pressure Continuity**: at `t = 0`, all
three compressor discharge products match pipe inlet pressures within `< 10⁻⁶` MPa, uncompressed
junctions `N3` and `N4` satisfy exact pressure continuity, and every pipe has strict inlet-to-outlet
pressure drop. -/
theorem testNet_compressor_discharge_consistency :
    |testNetInitMu1 * 3.447378645 - 5.2710811| < 1e-6 ∧
      |testNetInitMu2 * 4.6112053 - 5.1317472| < 1e-6 ∧
      |testNetInitMu3 * 3.5043953 - 4.2901680| < 1e-6 ∧
      (∀ k ∈ edgeFinset benchmarkDigraph,
        |testNetInitCompression k * testNetInitNodePressureMPa k.1 -
          testNetInitPipeInPressureMPa k| < 1e-6) ∧
      testNetInitPipeOutPressureMPa (1, 2) = testNetInitPipeInPressureMPa (2, 3) ∧
      testNetInitPipeOutPressureMPa (2, 3) = testNetInitPipeOutPressureMPa (1, 3) ∧
      (∀ q : Fin 5, ∀ k ∈ incomingEdges benchmarkDigraph q,
        testNetInitPipeOutPressureMPa k = testNetInitNodePressureMPa q) ∧
      ∀ k ∈ edgeFinset benchmarkDigraph,
        testNetInitPipeOutPressureMPa k < testNetInitPipeInPressureMPa k := by
  refine ⟨by norm_num [testNetInitMu1_def], by norm_num [testNetInitMu2_def],
    by norm_num [testNetInitMu3_def], ?_,
    by norm_num [testNetInitPipeOutPressureMPa_def, testNetInitPipeInPressureMPa_def],
    by norm_num [testNetInitPipeOutPressureMPa_def], ?_, ?_⟩
  · rw [testNet_edgeFinset_eq]; intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [testNetInitCompression_def, testNetInitMu1_def, testNetInitMu2_def,
        testNetInitMu3_def, testNetInitNodePressureMPa_def, testNetInitPipeInPressureMPa_def]
  · rintro q ⟨i, j⟩ hk
    rw [mem_incomingEdges] at hk
    rcases hk with ⟨hadj, rfl⟩
    fin_cases i <;> fin_cases j <;> simp at hadj <;>
      norm_num [testNetInitPipeOutPressureMPa_def, testNetInitNodePressureMPa_def]
  · rw [testNet_edgeFinset_eq]; intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [testNetInitPipeOutPressureMPa_def, testNetInitPipeInPressureMPa_def]

end SteadyInitialData

/-! ### 3. Transient 24-Hour Periodic Withdrawal and Compressor Schedules -/

section TransientSchedules

/-- 24-hour boundary schedule period `T = 86400` s. -/
noncomputable def testNetPeriod : ℝ := 86400

lemma testNetPeriod_def : testNetPeriod = 86400 := by rfl

@[simp] lemma testNetPeriod_pos : 0 < testNetPeriod := by norm_num [testNetPeriod_def]
@[simp] lemma testNetPeriod_ne_zero : testNetPeriod ≠ 0 := testNetPeriod_pos.ne'

/-- Periodic time reduction `Int.fract (t / testNetPeriod) * testNetPeriod` onto `[0, T)`. -/
noncomputable def testNetModPeriod (t : ℝ) : ℝ :=
  Int.fract (t / testNetPeriod) * testNetPeriod

lemma testNetModPeriod_def (t : ℝ) :
    testNetModPeriod t = Int.fract (t / testNetPeriod) * testNetPeriod := by rfl

@[simp] lemma testNetModPeriod_zero : testNetModPeriod 0 = 0 := by simp [testNetModPeriod_def]

/-- Periodicity, `[0, T)` range, and fundamental-domain identity for `testNetModPeriod`. -/
theorem testNetModPeriod_properties (t : ℝ) :
    testNetModPeriod (t + testNetPeriod) = testNetModPeriod t ∧
      testNetModPeriod t ∈ Set.Ico 0 testNetPeriod ∧
      (t ∈ Set.Ico 0 testNetPeriod → testNetModPeriod t = t) := by
  refine ⟨?_, ?_, fun ht ↦ ?_⟩
  · rw [testNetModPeriod_def, testNetModPeriod_def, add_div, div_self testNetPeriod_ne_zero,
      Int.fract_add_one]
  · rw [testNetModPeriod_def]
    refine ⟨mul_nonneg (Int.fract_nonneg _) testNetPeriod_pos.le, ?_⟩
    simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one (t / testNetPeriod)) testNetPeriod_pos
  · rw [testNetModPeriod_def, Int.fract_eq_self.mpr
      ⟨div_nonneg ht.1 testNetPeriod_pos.le, (div_lt_one testNetPeriod_pos).mpr ht.2⟩,
      div_mul_cancel₀ t testNetPeriod_ne_zero]

/-- Sinusoidal transient mass withdrawal rate `F₃^d(t)` (kg/s) at node `2`. -/
noncomputable def testNetWithdrawalN3 (t : ℝ) : ℝ :=
  150 * (1 - (1 / 10) * (1 - Real.cos (2 * Real.pi * t / testNetPeriod)))

lemma testNetWithdrawalN3_def (t : ℝ) :
    testNetWithdrawalN3 t =
      150 * (1 - (1 / 10) * (1 - Real.cos (2 * Real.pi * t / testNetPeriod))) := by rfl

@[simp] theorem testNetWithdrawalN3_zero : testNetWithdrawalN3 0 = 150 := by
  simp [testNetWithdrawalN3_def]

/-- Continuity, `T`-periodicity, modulo-`T` invariance, and `[120, 150]` kg/s bounds for
`testNetWithdrawalN3`. -/
theorem testNetWithdrawalN3_properties (t : ℝ) :
    Continuous testNetWithdrawalN3 ∧
      testNetWithdrawalN3 (t + testNetPeriod) = testNetWithdrawalN3 t ∧
      testNetWithdrawalN3 (testNetModPeriod t) = testNetWithdrawalN3 t ∧
      testNetWithdrawalN3 t ∈ Set.Icc 120 150 := by
  have hcont : Continuous testNetWithdrawalN3 := by
    rw [funext testNetWithdrawalN3_def]
    exact continuous_const.mul (continuous_const.sub (continuous_const.mul
      (continuous_const.sub (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).div_const _)))))
  have hper : testNetWithdrawalN3 (t + testNetPeriod) = testNetWithdrawalN3 t := by
    rw [testNetWithdrawalN3_def, testNetWithdrawalN3_def]
    have harg : 2 * Real.pi * (t + testNetPeriod) / testNetPeriod =
        2 * Real.pi * t / testNetPeriod + (1 : ℤ) * (2 * Real.pi) := by
      field_simp [testNetPeriod_ne_zero]; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hmod : testNetWithdrawalN3 (testNetModPeriod t) = testNetWithdrawalN3 t := by
    rw [testNetWithdrawalN3_def, testNetWithdrawalN3_def, testNetModPeriod_def]
    have harg : 2 * Real.pi * (Int.fract (t / testNetPeriod) * testNetPeriod) / testNetPeriod =
        2 * Real.pi * t / testNetPeriod - (⌊t / testNetPeriod⌋ : ℤ) * (2 * Real.pi) := by
      rw [Int.fract]; field_simp [testNetPeriod_ne_zero]
    rw [harg, Real.cos_sub_int_mul_two_pi]
  have hcos := Real.cos_mem_Icc (2 * Real.pi * t / testNetPeriod)
  exact ⟨hcont, hper, hmod, by rw [testNetWithdrawalN3_def]; linarith [hcos.1],
    by rw [testNetWithdrawalN3_def]; linarith [hcos.2]⟩

/-- Continuous piecewise-linear withdrawal profile `F₅^d(t)` (kg/s) on `[0, testNetPeriod]`
interpolating `(0, 150)`, `(12000, 150)`, `(15600, 180)`, `(48000, 180)`, `(51600, 150)`, and
`(86400, 150)` with exact fourth-piece intercept `58 / 15`. -/
noncomputable def testNetWithdrawalN5Base (t : ℝ) : ℝ :=
  150 *
    if t ≤ 12000 then 1
    else if t ≤ 15600 then 1 / 3 + 5 * t / 90000
    else if t ≤ 48000 then 1.2
    else if t ≤ 51600 then 58 / 15 - 5 * t / 90000
    else 1

lemma testNetWithdrawalN5Base_def (t : ℝ) :
    testNetWithdrawalN5Base t =
      150 *
        if t ≤ 12000 then 1
        else if t ≤ 15600 then 1 / 3 + 5 * t / 90000
        else if t ≤ 48000 then 1.2
        else if t ≤ 51600 then 58 / 15 - 5 * t / 90000
        else 1 := by rfl

/-- Periodic extension of `testNetWithdrawalN5Base` across `ℝ`. -/
noncomputable def testNetWithdrawalN5 (t : ℝ) : ℝ :=
  testNetWithdrawalN5Base (testNetModPeriod t)

lemma testNetWithdrawalN5_def (t : ℝ) :
    testNetWithdrawalN5 t = testNetWithdrawalN5Base (testNetModPeriod t) := by rfl

/-- Printed piecewise withdrawal formula at node `4` using `193 / 50` in place of `58 / 15`. -/
noncomputable def testNetWithdrawalN5PrintedBase (t : ℝ) : ℝ :=
  150 *
    if t ≤ 12000 then 1
    else if t ≤ 15600 then 1 / 3 + 5 * t / 90000
    else if t ≤ 48000 then 1.2
    else if t ≤ 51600 then 193 / 50 - 5 * t / 90000
    else 1

lemma testNetWithdrawalN5PrintedBase_def (t : ℝ) :
    testNetWithdrawalN5PrintedBase t =
      150 *
        if t ≤ 12000 then 1
        else if t ≤ 15600 then 1 / 3 + 5 * t / 90000
        else if t ≤ 48000 then 1.2
        else if t ≤ 51600 then 193 / 50 - 5 * t / 90000
        else 1 := by rfl

private lemma testNet_trapezoid_eq_min_max (a b c d lo hi x : ℝ)
    (hbc : b < c) (hlh : lo < hi) (l₁ l₂ : ℝ → ℝ)
    (hl1_le : ∀ t ≤ a, l₁ t ≤ lo) (hl1_ab : ∀ t, a < t → t ≤ b → lo ≤ l₁ t ∧ l₁ t ≤ hi)
    (hl1_ge : ∀ t, b < t → hi ≤ l₁ t)
    (hl2_ge : ∀ t ≤ c, hi ≤ l₂ t) (hl2_cd : ∀ t, c < t → t ≤ d → lo ≤ l₂ t ∧ l₂ t ≤ hi)
    (hl2_le : ∀ t, d < t → l₂ t ≤ lo) :
    (if x ≤ a then lo else if x ≤ b then l₁ x else if x ≤ c then hi
      else if x ≤ d then l₂ x else lo) =
      min hi (max lo (min (l₁ x) (l₂ x))) := by
  split_ifs with h1 h2 h3 h4
  · rw [max_eq_left ((min_le_left _ _).trans (hl1_le x h1)), min_eq_right hlh.le]
  · have hb_le_c : x ≤ c := h2.trans hbc.le
    have hbd := hl1_ab x (lt_of_not_ge h1) h2
    rw [min_eq_left (hbd.2.trans (hl2_ge x hb_le_c)), max_eq_right hbd.1, min_eq_right hbd.2]
  · have hmin : hi ≤ min (l₁ x) (l₂ x) := le_min (hl1_ge x (lt_of_not_ge h2)) (hl2_ge x h3)
    rw [max_eq_right (hlh.le.trans hmin), min_eq_left hmin]
  · have hb_lt : b < x := hbc.trans (lt_of_not_ge h3)
    have hbd := hl2_cd x (lt_of_not_ge h3) h4
    rw [min_eq_right (hbd.2.trans (hl1_ge x hb_lt)), max_eq_right hbd.1, min_eq_right hbd.2]
  · rw [max_eq_left ((min_le_right _ _).trans (hl2_le x (lt_of_not_ge h4))), min_eq_right hlh.le]

/-- Closed-form `min`/`max` representation of `testNetWithdrawalN5Base`. -/
theorem testNetWithdrawalN5Base_eq_min_max (t : ℝ) :
    testNetWithdrawalN5Base t =
      150 * min 1.2 (max 1 (min (1 / 3 + 5 * t / 90000) (58 / 15 - 5 * t / 90000))) := by
  rw [testNetWithdrawalN5Base_def]; congr 1
  exact testNet_trapezoid_eq_min_max 12000 15600 48000 51600 1 1.2 t (by norm_num) (by norm_num)
    (fun s ↦ 1 / 3 + 5 * s / 90000) (fun s ↦ 58 / 15 - 5 * s / 90000)
    (fun s hs ↦ by linarith) (fun s hs1 hs2 ↦ ⟨by linarith, by linarith⟩)
    (fun s hs ↦ by linarith) (fun s hs ↦ by linarith)
    (fun s hs1 hs2 ↦ ⟨by linarith, by linarith⟩) (fun s hs ↦ by linarith)

/-- Continuity, six-knot exactness, `T`-periodicity, and `[150, 180]` kg/s bounds for
`testNetWithdrawalN5Base` and `testNetWithdrawalN5`. -/
theorem testNetWithdrawalN5_properties (t : ℝ) :
    Continuous testNetWithdrawalN5Base ∧
      testNetWithdrawalN5Base 0 = 150 ∧
      testNetWithdrawalN5Base 12000 = 150 ∧
      testNetWithdrawalN5Base 15600 = 180 ∧
      testNetWithdrawalN5Base 48000 = 180 ∧
      testNetWithdrawalN5Base 51600 = 150 ∧
      testNetWithdrawalN5Base 86400 = 150 ∧
      testNetWithdrawalN5 0 = 150 ∧
      testNetWithdrawalN5 (t + testNetPeriod) = testNetWithdrawalN5 t ∧
      testNetWithdrawalN5 t ∈ Set.Icc 150 180 := by
  have hcont : Continuous testNetWithdrawalN5Base := by
    rw [funext testNetWithdrawalN5Base_eq_min_max]
    exact continuous_const.mul (continuous_const.min (continuous_const.max
      ((continuous_const.add ((continuous_const.mul continuous_id).div_const _)).min
        (continuous_const.sub ((continuous_const.mul continuous_id).div_const _)))))
  have hk0 : testNetWithdrawalN5Base 0 = 150 := by norm_num [testNetWithdrawalN5Base_def]
  refine ⟨hcont, hk0, by norm_num [testNetWithdrawalN5Base_def],
    by norm_num [testNetWithdrawalN5Base_def], by norm_num [testNetWithdrawalN5Base_def],
    by norm_num [testNetWithdrawalN5Base_def], by norm_num [testNetWithdrawalN5Base_def],
    by rw [testNetWithdrawalN5_def, testNetModPeriod_zero, hk0],
    by rw [testNetWithdrawalN5_def, testNetWithdrawalN5_def, (testNetModPeriod_properties t).1],
    ?_⟩
  rw [testNetWithdrawalN5_def, testNetWithdrawalN5Base_eq_min_max]
  set s := min (1 / 3 + 5 * testNetModPeriod t / 90000) (58 / 15 - 5 * testNetModPeriod t / 90000)
  exact ⟨by linarith [le_min (by norm_num : (1 : ℝ) ≤ 1.2) (le_max_left 1 s)],
    by linarith [min_le_left (1.2 : ℝ) (max 1 s)]⟩

/-- Uniform `≤ 1` kg/s discrepancy between `testNetWithdrawalN5Base` and
`testNetWithdrawalN5PrintedBase`, with `testNetWithdrawalN5PrintedBase 51600 = 149`. -/
theorem testNetWithdrawalN5_printed_discrepancy_le_one (t : ℝ) :
    |testNetWithdrawalN5Base t - testNetWithdrawalN5PrintedBase t| ≤ 1 ∧
      testNetWithdrawalN5PrintedBase 51600 = 149 := by
  refine ⟨?_, by norm_num [testNetWithdrawalN5PrintedBase_def]⟩
  rw [testNetWithdrawalN5Base_def, testNetWithdrawalN5PrintedBase_def]
  split_ifs <;> norm_num
  have heq : 150 * (58 / 15 - 5 * t / 90000) - 150 * (193 / 50 - 5 * t / 90000) = 1 := by ring
  rw [heq]; norm_num

/-- Sinusoidal compression boost schedule `μ₁(t)` of compressor `C1` on `(0, 1)`. -/
noncomputable def testNetBoostC1 (t : ℝ) : ℝ :=
  testNetInitMu1 * (1 - (1 / 10) * (1 - Real.cos (2 * Real.pi * t / testNetPeriod)))

lemma testNetBoostC1_def (t : ℝ) :
    testNetBoostC1 t =
      testNetInitMu1 * (1 - (1 / 10) * (1 - Real.cos (2 * Real.pi * t / testNetPeriod))) := by rfl

@[simp] theorem testNetBoostC1_zero : testNetBoostC1 0 = testNetInitMu1 := by
  simp [testNetBoostC1_def]

/-- Continuity, `T`-periodicity, `[0.8 μ₁(0), μ₁(0)]` bounds, and `1.22 < testNetBoostC1 t`. -/
theorem testNetBoostC1_properties (t : ℝ) :
    Continuous testNetBoostC1 ∧
      testNetBoostC1 (t + testNetPeriod) = testNetBoostC1 t ∧
      testNetBoostC1 t ∈ Set.Icc (0.8 * testNetInitMu1) testNetInitMu1 ∧
      1.22 < testNetBoostC1 t := by
  have hcont : Continuous testNetBoostC1 := by
    rw [funext testNetBoostC1_def]
    exact continuous_const.mul (continuous_const.sub (continuous_const.mul
      (continuous_const.sub (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).div_const _)))))
  have hper : testNetBoostC1 (t + testNetPeriod) = testNetBoostC1 t := by
    rw [testNetBoostC1_def, testNetBoostC1_def]
    have harg : 2 * Real.pi * (t + testNetPeriod) / testNetPeriod =
        2 * Real.pi * t / testNetPeriod + (1 : ℤ) * (2 * Real.pi) := by
      field_simp [testNetPeriod_ne_zero]; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hcos := Real.cos_mem_Icc (2 * Real.pi * t / testNetPeriod)
  have hmu := testNetInitMu1_pos
  have hmem : testNetBoostC1 t ∈ Set.Icc (0.8 * testNetInitMu1) testNetInitMu1 := by
    rw [testNetBoostC1_def]; exact ⟨by nlinarith [hcos.1], by nlinarith [hcos.2]⟩
  exact ⟨hcont, hper, hmem,
    lt_of_lt_of_le (by norm_num [testNetInitMu1_def] : (1.22 : ℝ) < 0.8 * testNetInitMu1) hmem.1⟩

/-- Piecewise-linear compression boost schedule `μ₂(t)` on `[0, testNetPeriod]` for `C2`. -/
noncomputable def testNetBoostC2Base (t : ℝ) : ℝ :=
  testNetInitMu2 *
    if t ≤ 21600 then 1
    else if t ≤ 25200 then -1.4 + t / 9000
    else if t ≤ 64800 then 1.4
    else if t ≤ 68400 then 8.6 - t / 9000
    else 1

lemma testNetBoostC2Base_def (t : ℝ) :
    testNetBoostC2Base t =
      testNetInitMu2 *
        if t ≤ 21600 then 1
        else if t ≤ 25200 then -1.4 + t / 9000
        else if t ≤ 64800 then 1.4
        else if t ≤ 68400 then 8.6 - t / 9000
        else 1 := by rfl

/-- Periodic extension of `testNetBoostC2Base` across `ℝ`. -/
noncomputable def testNetBoostC2 (t : ℝ) : ℝ :=
  testNetBoostC2Base (testNetModPeriod t)

lemma testNetBoostC2_def (t : ℝ) :
    testNetBoostC2 t = testNetBoostC2Base (testNetModPeriod t) := by rfl

/-- Closed-form `min`/`max` representation of `testNetBoostC2Base`. -/
theorem testNetBoostC2Base_eq_min_max (t : ℝ) :
    testNetBoostC2Base t =
      testNetInitMu2 * min 1.4 (max 1 (min (-1.4 + t / 9000) (8.6 - t / 9000))) := by
  rw [testNetBoostC2Base_def]; congr 1
  exact testNet_trapezoid_eq_min_max 21600 25200 64800 68400 1 1.4 t (by norm_num) (by norm_num)
    (fun s ↦ -1.4 + s / 9000) (fun s ↦ 8.6 - s / 9000)
    (fun s hs ↦ by linarith) (fun s hs1 hs2 ↦ ⟨by linarith, by linarith⟩)
    (fun s hs ↦ by linarith) (fun s hs ↦ by linarith)
    (fun s hs1 hs2 ↦ ⟨by linarith, by linarith⟩) (fun s hs ↦ by linarith)

/-- Continuity on `[0, testNetPeriod]`, six-knot exactness `(0, 21600, 25200, 64800, 68400, 86400)`,
`T`-periodicity, `[μ₂(0), 1.4 μ₂(0)]` bounds, and `1.11 < testNetBoostC2 t`. -/
theorem testNetBoostC2_properties (t : ℝ) :
    Continuous testNetBoostC2Base ∧
      ContinuousOn testNetBoostC2Base (Set.Icc 0 testNetPeriod) ∧
      testNetBoostC2Base 0 = testNetInitMu2 ∧
      testNetBoostC2Base 21600 = testNetInitMu2 ∧
      testNetBoostC2Base 25200 = 1.4 * testNetInitMu2 ∧
      testNetBoostC2Base 64800 = 1.4 * testNetInitMu2 ∧
      testNetBoostC2Base 68400 = testNetInitMu2 ∧
      testNetBoostC2Base 86400 = testNetInitMu2 ∧
      testNetBoostC2Base t ∈ Set.Icc testNetInitMu2 (1.4 * testNetInitMu2) ∧
      testNetBoostC2 0 = testNetInitMu2 ∧
      testNetBoostC2 (t + testNetPeriod) = testNetBoostC2 t ∧
      testNetBoostC2 t ∈ Set.Icc testNetInitMu2 (1.4 * testNetInitMu2) ∧
      1.11 < testNetBoostC2 t := by
  have hcont : Continuous testNetBoostC2Base := by
    rw [funext testNetBoostC2Base_eq_min_max]
    exact continuous_const.mul (continuous_const.min (continuous_const.max
      ((continuous_const.add (continuous_id.div_const _)).min
        (continuous_const.sub (continuous_id.div_const _)))))
  have hbnd : ∀ s : ℝ, testNetBoostC2Base s ∈ Set.Icc testNetInitMu2 (1.4 * testNetInitMu2) := by
    intro s; rw [testNetBoostC2Base_eq_min_max]
    set u := min (-1.4 + s / 9000) (8.6 - s / 9000)
    have hlo : (1 : ℝ) ≤ min 1.4 (max 1 u) := le_min (by norm_num) (le_max_left 1 u)
    have hhi : min 1.4 (max 1 u) ≤ 1.4 := min_le_left 1.4 (max 1 u)
    have hmu := testNetInitMu2_pos
    exact ⟨by nlinarith, by nlinarith⟩
  have hk0 : testNetBoostC2Base 0 = testNetInitMu2 := by
    norm_num [testNetBoostC2Base_def, testNetInitMu2_def]
  refine ⟨hcont, hcont.continuousOn, hk0,
    by norm_num [testNetBoostC2Base_def, testNetInitMu2_def],
    by norm_num [testNetBoostC2Base_def, testNetInitMu2_def],
    by norm_num [testNetBoostC2Base_def, testNetInitMu2_def],
    by norm_num [testNetBoostC2Base_def, testNetInitMu2_def],
    by norm_num [testNetBoostC2Base_def, testNetInitMu2_def],
    hbnd t, by rw [testNetBoostC2_def, testNetModPeriod_zero, hk0],
    by rw [testNetBoostC2_def, testNetBoostC2_def, (testNetModPeriod_properties t).1],
    hbnd (testNetModPeriod t),
    lt_of_lt_of_le (by norm_num [testNetInitMu2_def] : (1.11 : ℝ) < testNetInitMu2)
      (hbnd (testNetModPeriod t)).1⟩

/-- Three-cycle sinusoidal compression boost schedule `μ₃(t)` of compressor `C3` on `(3, 4)`. -/
noncomputable def testNetBoostC3 (t : ℝ) : ℝ :=
  testNetInitMu3 * (1 + (1 / 4) * (1 - Real.cos (6 * Real.pi * t / testNetPeriod)))

lemma testNetBoostC3_def (t : ℝ) :
    testNetBoostC3 t =
      testNetInitMu3 * (1 + (1 / 4) * (1 - Real.cos (6 * Real.pi * t / testNetPeriod))) := by rfl

@[simp] theorem testNetBoostC3_zero : testNetBoostC3 0 = testNetInitMu3 := by
  simp [testNetBoostC3_def]

/-- Continuity, `T`-periodicity, `[μ₃(0), 1.5 μ₃(0)]` bounds, and `1.22 < testNetBoostC3 t`. -/
theorem testNetBoostC3_properties (t : ℝ) :
    Continuous testNetBoostC3 ∧
      testNetBoostC3 (t + testNetPeriod) = testNetBoostC3 t ∧
      testNetBoostC3 t ∈ Set.Icc testNetInitMu3 (1.5 * testNetInitMu3) ∧
      1.22 < testNetBoostC3 t := by
  have hcont : Continuous testNetBoostC3 := by
    rw [funext testNetBoostC3_def]
    exact continuous_const.mul (continuous_const.add (continuous_const.mul
      (continuous_const.sub (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).div_const _)))))
  have hper : testNetBoostC3 (t + testNetPeriod) = testNetBoostC3 t := by
    rw [testNetBoostC3_def, testNetBoostC3_def]
    have harg : 6 * Real.pi * (t + testNetPeriod) / testNetPeriod =
        6 * Real.pi * t / testNetPeriod + (3 : ℤ) * (2 * Real.pi) := by
      field_simp [testNetPeriod_ne_zero]; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hcos := Real.cos_mem_Icc (6 * Real.pi * t / testNetPeriod)
  have hmu := testNetInitMu3_pos
  have hmem : testNetBoostC3 t ∈ Set.Icc testNetInitMu3 (1.5 * testNetInitMu3) := by
    rw [testNetBoostC3_def]; exact ⟨by nlinarith [hcos.2], by nlinarith [hcos.1]⟩
  exact ⟨hcont, hper, hmem,
    lt_of_lt_of_le (by norm_num [testNetInitMu3_def] : (1.22 : ℝ) < testNetInitMu3) hmem.1⟩

/-- Time-dependent edge compression schedule across the five-node network. -/
noncomputable def testNetCompression (k : Fin 5 × Fin 5) (t : ℝ) : ℝ :=
  if k = (0, 1) then testNetBoostC1 t
  else if k = (1, 2) then testNetBoostC2 t
  else if k = (3, 4) then testNetBoostC3 t
  else 1

lemma testNetCompression_def (k : Fin 5 × Fin 5) (t : ℝ) :
    testNetCompression k t =
      if k = (0, 1) then testNetBoostC1 t
      else if k = (1, 2) then testNetBoostC2 t
      else if k = (3, 4) then testNetBoostC3 t
      else 1 := by rfl

/-- Time-dependent nodal mass withdrawal schedule across the five-node network. -/
noncomputable def testNetWithdrawal (q : Fin 5) (t : ℝ) : ℝ :=
  if q = 2 then testNetWithdrawalN3 t
  else if q = 4 then testNetWithdrawalN5 t
  else 0

lemma testNetWithdrawal_def (q : Fin 5) (t : ℝ) :
    testNetWithdrawal q t =
      if q = 2 then testNetWithdrawalN3 t
      else if q = 4 then testNetWithdrawalN5 t
      else 0 := by rfl

/-- Initial-boundary compatibility at `t = 0`, `T`-periodicity, and `1 ≤ testNetCompression k t`.
-/
theorem testNet_network_schedules_compatibility (k : Fin 5 × Fin 5) (q : Fin 5) (t : ℝ) :
    testNetCompression k 0 = testNetInitCompression k ∧
      testNetWithdrawal q 0 = testNetInitWithdrawal q ∧
      testNetCompression k (t + testNetPeriod) = testNetCompression k t ∧
      testNetWithdrawal q (t + testNetPeriod) = testNetWithdrawal q t ∧
      1 ≤ testNetCompression k t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [testNetCompression_def, testNetInitCompression_def, testNetBoostC1_zero,
      (testNetBoostC2_properties 0).2.2.2.2.2.2.2.2.2.1, testNetBoostC3_zero]
  · rw [testNetWithdrawal_def, testNetInitWithdrawal_def]
    fin_cases q <;> simp [testNetWithdrawalN3_zero,
      (testNetWithdrawalN5_properties 0).2.2.2.2.2.2.2.1]
  · rw [testNetCompression_def, testNetCompression_def, (testNetBoostC1_properties t).2.1,
      (testNetBoostC2_properties t).2.2.2.2.2.2.2.2.2.2.1, (testNetBoostC3_properties t).2.1]
  · rw [testNetWithdrawal_def, testNetWithdrawal_def, (testNetWithdrawalN3_properties t).2.1,
      (testNetWithdrawalN5_properties t).2.2.2.2.2.2.2.2.1]
  · rw [testNetCompression_def]
    split_ifs <;> linarith [(testNetBoostC1_properties t).2.2.2,
      (testNetBoostC2_properties t).2.2.2.2.2.2.2.2.2.2.2.2, (testNetBoostC3_properties t).2.2.2]

end TransientSchedules

/-! ### 4. Homogeneous Single-Gas Reduction and Smooth `tanh` Hydrogen Blending Profile -/

section SingleGasAndHydrogenSupply

/-- Fine time discretization step `Δt = 0.02` s. -/
noncomputable def testNetDtFine : ℝ := 0.02

lemma testNetDtFine_def : testNetDtFine = 0.02 := by rfl

@[simp] lemma testNetDtFine_pos : 0 < testNetDtFine := by norm_num [testNetDtFine_def]
@[simp] lemma testNetDtFine_ne_zero : testNetDtFine ≠ 0 := testNetDtFine_pos.ne'

private lemma testNet_pureNG_massFractions {d : Fin 2 → ℝ} (hd0 : d 0 = 0) (hd1 : d 1 ≠ 0) :
    totalDensity d = d 1 ∧ massFraction d 0 = 0 ∧ massFraction d 1 = 1 := by
  have htot : totalDensity d = d 1 := by rw [totalDensity_def, Fin.sum_univ_two, hd0, zero_add]
  rw [massFraction_def, massFraction_def, htot, hd0, zero_div, div_self hd1]
  exact ⟨rfl, rfl, rfl⟩

/-- **Single-Gas Upwind Flux Reduction**: when adjacent cells carry pure natural gas (`dLeft 0 = 0`,
`dRight 0 = 0`, `dLeft 1 ≠ 0`, `dRight 1 ≠ 0`), `upwindComponentFlux` vanishes on hydrogen and
equals `phi` on natural gas. -/
theorem testNet_pureNG_upwindComponentFlux (phi : ℝ) {dLeft dRight : Fin 2 → ℝ}
    (hL0 : dLeft 0 = 0) (hR0 : dRight 0 = 0) (hL1 : dLeft 1 ≠ 0) (hR1 : dRight 1 ≠ 0) :
    upwindComponentFlux phi dLeft dRight 0 = 0 ∧
      upwindComponentFlux phi dLeft dRight 1 = phi := by
  rw [upwindComponentFlux_def, upwindComponentFlux_def]
  have hL := testNet_pureNG_massFractions hL0 hL1
  have hR := testNet_pureNG_massFractions hR0 hR1
  split_ifs <;> simp [hL.2.1, hL.2.2, hR.2.1, hR.2.2]

/-- **Single-Gas Cell & Boundary Density Update Reduction**: for pure natural-gas states, both
`stepCellDensity` (with `upwindComponentFlux`) and `stepBoundaryFirstCellDensity` preserve zero
hydrogen identically (`d_next 0 = 0`) and reduce on index `1` to the homogeneous 1-gas update. -/
theorem testNet_pureNG_stepCellDensity (dt dx phiR phiL phiFirst phiStart : ℝ)
    {dLeft dCurr dRight dFirstCell dNode : Fin 2 → ℝ}
    (hL0 : dLeft 0 = 0) (hC0 : dCurr 0 = 0) (hR0 : dRight 0 = 0)
    (hL1 : dLeft 1 ≠ 0) (hC1 : dCurr 1 ≠ 0) (hR1 : dRight 1 ≠ 0)
    (hF0 : dFirstCell 0 = 0) (hN0 : dNode 0 = 0)
    (hF1 : dFirstCell 1 ≠ 0) (hN1 : dNode 1 ≠ 0) :
    stepCellDensity dt dx (dCurr 0) (upwindComponentFlux phiR dCurr dRight 0)
        (upwindComponentFlux phiL dLeft dCurr 0) = 0 ∧
      stepCellDensity dt dx (dCurr 1) (upwindComponentFlux phiR dCurr dRight 1)
        (upwindComponentFlux phiL dLeft dCurr 1) = stepCellDensity dt dx (dCurr 1) phiR phiL ∧
      stepBoundaryFirstCellDensity dt dx phiFirst phiStart dFirstCell dNode 0 = 0 ∧
      stepBoundaryFirstCellDensity dt dx phiFirst phiStart dFirstCell dNode 1 =
        stepCellDensity dt dx (dFirstCell 1) phiFirst phiStart := by
  have hupR := testNet_pureNG_upwindComponentFlux phiR hC0 hR0 hC1 hR1
  have hupL := testNet_pureNG_upwindComponentFlux phiL hL0 hC0 hL1 hC1
  have hF := testNet_pureNG_massFractions hF0 hF1
  have hN := testNet_pureNG_massFractions hN0 hN1
  rw [hupR.1, hupL.1, hupR.2, hupL.2, hC0, stepCellDensity_same_flux,
    stepBoundaryFirstCellDensity_def, stepBoundaryFirstCellDensity_def, hF0, hF.2.1, hN.2.1,
    hF.2.2, hN.2.2]
  exact ⟨rfl, rfl, by ring, by rw [stepCellDensity_def]; ring⟩

/-- **Single-Gas EOS, Interior Momentum, and Nodal Reduction**: when hydrogen partial density and
nodal supply vanish (`dHalf k 0 = 0`, `A 0 = 0`), `idealMixturePressure`, `linearMixturePressure`,
`stepInteriorFluxNonIdeal`, `nodalPressureExplicitIdeal`, and `nodalPressureExplicitNonIdeal`
coincide identically with the `Fin 1` single-gas scheme, and `nodalComponentDensityNonIdeal`
preserves zero nodal hydrogen density. -/
theorem testNet_pureNG_nodal_reduction {V : Type*} [Fintype V]
    (G : Digraph V) (q : V) (dt dx lam0 D0 phiCurr : ℝ) (S lam D mu phiPrev : V × V → ℝ)
    (R a : Fin 2 → ℝ) (T Fs Fd pNode : ℝ)
    {d dRight dLeft : Fin 2 → ℝ} (hd0 : d 0 = 0) (hR0 : dRight 0 = 0) (hL0 : dLeft 0 = 0)
    {dHalf : V × V → Fin 2 → ℝ} (hdHalf : ∀ k, dHalf k 0 = 0)
    {A : Fin 2 → ℝ} (hA0 : A 0 = 0) :
    linearMixturePressure R a T d = linearMixturePressure ![R 1] ![a 1] T ![d 1] ∧
      stepInteriorFluxNonIdeal dt dx lam0 D0 R a T phiCurr dRight dLeft =
        stepInteriorFluxNonIdeal dt dx lam0 D0 ![R 1] ![a 1] T phiCurr ![dRight 1] ![dLeft 1] ∧
      nodalPressureExplicitIdeal G q dt dx S lam D mu phiPrev R T dHalf Fs Fd =
        nodalPressureExplicitIdeal G q dt dx S lam D mu phiPrev ![R 1] T
          (fun k ↦ ![dHalf k 1]) Fs Fd ∧
      nodalPressureExplicitNonIdeal G q dt dx S lam D mu phiPrev R a T dHalf Fs Fd =
        nodalPressureExplicitNonIdeal G q dt dx S lam D mu phiPrev ![R 1] ![a 1] T
          (fun k ↦ ![dHalf k 1]) Fs Fd ∧
      nodalComponentDensityNonIdeal R a T A pNode 0 = 0 := by
  have hideal : ∀ v : Fin 2 → ℝ, v 0 = 0 →
      idealMixturePressure R T v = idealMixturePressure ![R 1] T ![v 1] := fun v hv0 ↦ by
    rw [idealMixturePressure_def, idealMixturePressure_def, Fin.sum_univ_two, Fin.sum_univ_one,
      hv0]; simp
  have hlin : ∀ v : Fin 2 → ℝ, v 0 = 0 →
      linearMixturePressure R a T v = linearMixturePressure ![R 1] ![a 1] T ![v 1] := fun v hv0 ↦ by
    rw [linearMixturePressure_def, linearMixturePressure_def, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one, hv0]; simp
  have htot : ∀ v : Fin 2 → ℝ, v 0 = 0 → totalDensity v = totalDensity ![v 1] := fun v hv0 ↦ by
    rw [totalDensity_def, totalDensity_def, Fin.sum_univ_two, Fin.sum_univ_one, hv0]; simp
  refine ⟨hlin d hd0, ?_, ?_, ?_, ?_⟩
  · rw [stepInteriorFluxNonIdeal_def, stepInteriorFluxNonIdeal_def, hlin dRight hR0, hlin dLeft hL0,
      htot dRight hR0, htot dLeft hL0]
  · rw [nodalPressureExplicitIdeal_def, nodalPressureExplicitIdeal_def,
      funext fun k ↦ hideal (dHalf k) (hdHalf k), funext fun k ↦ htot (dHalf k) (hdHalf k)]
  · rw [nodalPressureExplicitNonIdeal_def, nodalPressureExplicitNonIdeal_def,
      funext fun k ↦ hlin (dHalf k) (hdHalf k), funext fun k ↦ htot (dHalf k) (hdHalf k)]
  · rw [nodalComponentDensityNonIdeal_def, hA0, zero_div, mul_zero]

/-- Smooth `tanh` hydrogen supply concentration profile
`c₁^H(t) = 0.01 · (1 + tanh(0.0005 · (t - T / 3)))` at slack node `0`. -/
noncomputable def testNetHydrogenSupply (t : ℝ) : ℝ :=
  0.01 * (1 + Real.tanh (0.0005 * (t - testNetPeriod / 3)))

lemma testNetHydrogenSupply_def (t : ℝ) :
    testNetHydrogenSupply t = 0.01 * (1 + Real.tanh (0.0005 * (t - testNetPeriod / 3))) := by rfl

private lemma testNet_tanh_eq_one_sub_div (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq, Real.exp_neg]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hexp_ne : Real.exp x ≠ 0 := hexp_pos.ne'
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add, two_mul]
  have hden1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := (add_pos hexp_pos (inv_pos.mpr hexp_pos)).ne'
  have hden2 : Real.exp (2 * x) + 1 ≠ 0 := (add_pos (Real.exp_pos (2 * x)) zero_lt_one).ne'
  rw [h2x]; field_simp [hexp_ne, hden1, hden2]; ring

/-- Strict monotonicity of `testNetHydrogenSupply` across `ℝ`. -/
theorem testNet_strictMono_hydrogenSupply : StrictMono testNetHydrogenSupply := by
  intro t₁ t₂ ht
  rw [testNetHydrogenSupply_def, testNetHydrogenSupply_def]
  set x₁ := 0.0005 * (t₁ - testNetPeriod / 3)
  set x₂ := 0.0005 * (t₂ - testNetPeriod / 3)
  have hx : 2 * x₁ < 2 * x₂ := by dsimp [x₁, x₂]; linarith
  have hexp : Real.exp (2 * x₁) + 1 < Real.exp (2 * x₂) + 1 := by linarith [Real.exp_lt_exp.mpr hx]
  have hdiv : 2 / (Real.exp (2 * x₂) + 1) < 2 / (Real.exp (2 * x₁) + 1) :=
    div_lt_div_of_pos_left zero_lt_two (add_pos (Real.exp_pos _) zero_lt_one) hexp
  rw [testNet_tanh_eq_one_sub_div, testNet_tanh_eq_one_sub_div]
  linarith

/-- Continuity, `(0, 0.02)` open-interval range, inflection midpoint `(T / 3, 0.01)`, and odd
symmetry of `testNetHydrogenSupply`. -/
theorem testNet_hydrogenSupply_properties (t s : ℝ) :
    Continuous testNetHydrogenSupply ∧
      testNetHydrogenSupply t ∈ Set.Ioo 0 0.02 ∧
      testNetHydrogenSupply (testNetPeriod / 3) = 0.01 ∧
      testNetHydrogenSupply (testNetPeriod / 3 + s) +
        testNetHydrogenSupply (testNetPeriod / 3 - s) = 0.02 := by
  have hcont : Continuous testNetHydrogenSupply := by
    have hfun : testNetHydrogenSupply = fun u ↦
        0.01 * (1 + (1 - 2 / (Real.exp (2 * (0.0005 * (u - testNetPeriod / 3))) + 1))) :=
      funext fun u ↦ by rw [testNetHydrogenSupply_def, testNet_tanh_eq_one_sub_div]
    rw [hfun]
    have hexp : Continuous (fun u : ℝ ↦ Real.exp (2 * (0.0005 * (u - testNetPeriod / 3))) + 1) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul (continuous_id.sub continuous_const)))).add
        continuous_const
    exact continuous_const.mul (continuous_const.add (continuous_const.sub
      (continuous_const.div hexp fun _ ↦ (add_pos (Real.exp_pos _) zero_lt_one).ne')))
  have hlo := Real.neg_one_lt_tanh (0.0005 * (t - testNetPeriod / 3))
  have hhi := Real.tanh_lt_one (0.0005 * (t - testNetPeriod / 3))
  refine ⟨hcont, ⟨by rw [testNetHydrogenSupply_def]; linarith,
      by rw [testNetHydrogenSupply_def]; linarith⟩,
    by rw [testNetHydrogenSupply_def, sub_self, mul_zero, Real.tanh_zero]; norm_num, ?_⟩
  rw [testNetHydrogenSupply_def, testNetHydrogenSupply_def]
  have h1 : 0.0005 * (testNetPeriod / 3 + s - testNetPeriod / 3) = 0.0005 * s := by ring
  have h2 : 0.0005 * (testNetPeriod / 3 - s - testNetPeriod / 3) = -(0.0005 * s) := by ring
  rw [h1, h2, Real.tanh_neg]; ring

/-- Asymptotic limit `lim_{t → -∞} testNetHydrogenSupply t = 0`. -/
theorem testNet_tendsto_hydrogenSupply_atBot :
    Filter.Tendsto testNetHydrogenSupply Filter.atBot (𝓝 0) := by
  have hfun : testNetHydrogenSupply = fun t ↦
      0.01 * (1 + (1 - 2 / (Real.exp (0.001 * t - 0.001 * (testNetPeriod / 3)) + 1))) :=
    funext fun t ↦ by
      have harg : 2 * (0.0005 * (t - testNetPeriod / 3)) =
          0.001 * t - 0.001 * (testNetPeriod / 3) := by ring
      rw [testNetHydrogenSupply_def, testNet_tanh_eq_one_sub_div, harg]
  rw [hfun]
  have hlin : Filter.Tendsto (fun t : ℝ ↦ 0.001 * t - 0.001 * (testNetPeriod / 3))
      Filter.atBot Filter.atBot :=
    Filter.Tendsto.atBot_add
      (Filter.tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 0.001)) tendsto_const_nhds
  have hexp0 : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (0.001 * t - 0.001 * (testNetPeriod / 3)) + 1)
      Filter.atBot (𝓝 (0 + 1)) :=
    (Real.tendsto_exp_atBot.comp hlin).add tendsto_const_nhds
  have hlim := (tendsto_const_nhds (x := (0.01 : ℝ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div hexp0 (by norm_num))))
  have hval : (0.01 : ℝ) * (1 + (1 - 2 / (0 + 1))) = 0 := by norm_num
  rwa [hval] at hlim

/-- Asymptotic limit `lim_{t → +∞} testNetHydrogenSupply t = 0.02`. -/
theorem testNet_tendsto_hydrogenSupply_atTop :
    Filter.Tendsto testNetHydrogenSupply Filter.atTop (𝓝 0.02) := by
  have hfun : testNetHydrogenSupply = fun t ↦
      0.01 * (1 + (1 - 2 * (Real.exp (0.001 * t - 0.001 * (testNetPeriod / 3)) + 1)⁻¹)) :=
    funext fun t ↦ by
      have harg : 2 * (0.0005 * (t - testNetPeriod / 3)) =
          0.001 * t - 0.001 * (testNetPeriod / 3) := by ring
      rw [testNetHydrogenSupply_def, testNet_tanh_eq_one_sub_div, div_eq_mul_inv, harg]
  rw [hfun]
  have hlin : Filter.Tendsto (fun t : ℝ ↦ 0.001 * t - 0.001 * (testNetPeriod / 3))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add
      (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 0.001)) tendsto_const_nhds
  have hexp_top : Filter.Tendsto
      (fun t : ℝ ↦ Real.exp (0.001 * t - 0.001 * (testNetPeriod / 3)) + 1)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add (Real.tendsto_exp_atTop.comp hlin) tendsto_const_nhds
  have hlim := (tendsto_const_nhds (x := (0.01 : ℝ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hexp_top.inv_tendsto_atTop)))
  have hval : (0.01 : ℝ) * (1 + (1 - 2 * 0)) = 0.02 := by norm_num
  rwa [hval] at hlim

end SingleGasAndHydrogenSupply

/-! ### 5. Ideal vs. Non-Ideal EOS Comparison and Exact Network Mass Conservation -/

section EOSComparisonAndMassConservation

/-- Coarse time discretization step `Δt = 0.1` s. -/
noncomputable def testNetDtCoarse : ℝ := 0.1

lemma testNetDtCoarse_def : testNetDtCoarse = 0.1 := by rfl

@[simp] lemma testNetDtCoarse_pos : 0 < testNetDtCoarse := by norm_num [testNetDtCoarse_def]
@[simp] lemma testNetDtCoarse_ne_zero : testNetDtCoarse ≠ 0 := testNetDtCoarse_pos.ne'

/-- Two-species linear compressibility slope vector `![simHydrogenSlope, simNaturalGasSlope]`. -/
noncomputable def testNetSimSlopes : Fin 2 → ℝ := ![simHydrogenSlope, simNaturalGasSlope]

lemma testNetSimSlopes_def : testNetSimSlopes = ![simHydrogenSlope, simNaturalGasSlope] := by rfl

/-- Benchmark specific gas constants `![R_H2, R_NG]` calibrated at `standardRefTempKelvin`. -/
noncomputable def testNetGasConstants : Fin 2 → ℝ :=
  ![singlePipeRT_H2 / standardRefTempKelvin, singlePipeRT_NG / standardRefTempKelvin]

lemma testNetGasConstants_def :
    testNetGasConstants =
      ![singlePipeRT_H2 / standardRefTempKelvin, singlePipeRT_NG / standardRefTempKelvin] := by rfl

/-- Connection between `testNetSimSlopes` and `simHydrogenZ` / `simNaturalGasZ`. -/
theorem testNet_linearCompressibility_simSlopes (p : ℝ) :
    linearCompressibility (testNetSimSlopes 0) p = simHydrogenZ p ∧
      linearCompressibility (testNetSimSlopes 1) p = simNaturalGasZ p := by
  rw [testNetSimSlopes_def, simHydrogenZ_eq_linearCompressibility,
    simNaturalGasZ_eq_linearCompressibility]
  exact ⟨rfl, rfl⟩

/-- **Sub-Ideal Pressure Reduction for Pure Natural Gas**: since `simNaturalGasSlope < 0`, for
`0 < R 1`, `0 < T`, and `0 < dNG`, `0 < linearMixturePressure R ![simHydrogenSlope,
simNaturalGasSlope] T ![0, dNG] < idealMixturePressure R T ![0, dNG]`. -/
theorem testNet_pureNG_nonIdeal_lt_ideal {R : Fin 2 → ℝ} {T dNG : ℝ}
    (hR1 : 0 < R 1) (hT : 0 < T) (hdNG : 0 < dNG) :
    0 < linearMixturePressure R ![simHydrogenSlope, simNaturalGasSlope] T ![0, dNG] ∧
      linearMixturePressure R ![simHydrogenSlope, simNaturalGasSlope] T ![0, dNG] <
        idealMixturePressure R T ![0, dNG] := by
  rw [linearMixturePressure_def, idealMixturePressure_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
  have hp : 0 < dNG * R 1 * T := mul_pos (mul_pos hdNG hR1) hT
  have hprod_neg : dNG * R 1 * T * simNaturalGasSlope < 0 :=
    mul_neg_of_pos_of_neg hp simNaturalGasSlope_neg
  exact ⟨div_pos hp (by linarith), div_lt_self hp (by linarith)⟩

/-- **Super-Ideal Pressure Elevation for Pure Hydrogen**: since `0 < simHydrogenSlope`, for
`0 < R 0`, `0 < T`, `0 < dH`, and `dH * R 0 * T * simHydrogenSlope < 1`,
`idealMixturePressure R T ![dH, 0] < linearMixturePressure R ![simHydrogenSlope,
simNaturalGasSlope] T ![dH, 0]`. -/
theorem testNet_pureH2_ideal_lt_nonIdeal {R : Fin 2 → ℝ} {T dH : ℝ}
    (hR0 : 0 < R 0) (hT : 0 < T) (hdH : 0 < dH)
    (hdom : dH * R 0 * T * simHydrogenSlope < 1) :
    idealMixturePressure R T ![dH, 0] <
      linearMixturePressure R ![simHydrogenSlope, simNaturalGasSlope] T ![dH, 0] := by
  rw [idealMixturePressure_def, linearMixturePressure_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
  have hp : 0 < dH * R 0 * T := mul_pos (mul_pos hdH hR0) hT
  have hprod_pos : 0 < dH * R 0 * T * simHydrogenSlope := mul_pos hp simHydrogenSlope_pos
  exact (lt_div_iff₀ (by linarith)).mpr (by nlinarith)

/-- **Quantitative MPa-Scale Pipeline Regime EOS Pressure Gap**: in the `5` MPa pipeline regime
(`dNG = 35` kg/m³ pure natural gas and `![0.7, 34.3]` kg/m³ `2%` hydrogen blend), non-ideal EOS
modeling lowers mixture pressure by `> 0.55` MPa (`> 0.3` MPa) and `> 0.45` MPa (`> 0.3` MPa)
respectively, while raising pure hydrogen pressure at `dH = 2.87` kg/m³ by `> 0.14` MPa. -/
theorem testNet_pipeline_regime_eos_pressure_gap :
    let R := testNetGasConstants
    let a := ![simHydrogenSlope, simNaturalGasSlope]
    let T := standardRefTempKelvin
    5e6 < idealMixturePressure R T ![0, 35] ∧
      linearMixturePressure R a T ![0, 35] < 4.45e6 ∧
      0.55e6 < idealMixturePressure R T ![0, 35] - linearMixturePressure R a T ![0, 35] ∧
      0.3e6 < idealMixturePressure R T ![0, 35] - linearMixturePressure R a T ![0, 35] ∧
      0.45e6 < idealMixturePressure R T ![0.7, 34.3] -
        linearMixturePressure R a T ![0.7, 34.3] ∧
      0.14e6 < linearMixturePressure R a T ![2.87, 0] -
        idealMixturePressure R T ![2.87, 0] := by
  dsimp only
  rw [testNetGasConstants_def]
  simp only [idealMixturePressure_def, linearMixturePressure_def, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [singlePipeRT_H2_def, singlePipeWaveSpeedH2_def, singlePipeRT_NG_def,
    singlePipeWaveSpeedNG_def, standardRefTempKelvin_def, simHydrogenSlope_def,
    simNaturalGasSlope_def]
  norm_num

/-- **Explicit Nodal Pressure EOS Shift Formula**: for `dt ≠ 0` and `dx ≠ 0`,
`nodalPressureExplicitNonIdeal - nodalPressureExplicitIdeal` equals the `S k`-weighted average of
`(linearMixturePressure - idealMixturePressure)` divided by `∑ k ∈ incidentEdges G q, S k * mu k`.
-/
theorem testNet_nodalPressureExplicit_nonIdeal_sub_ideal {V : Type*} [Fintype V] {n : ℕ}
    (G : Digraph V) (q : V) {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (S lam D mu phiPrev : V × V → ℝ) (R a : Fin n → ℝ) (T : ℝ)
    (dHalf : V × V → Fin n → ℝ) (Fs Fd : ℝ) :
    nodalPressureExplicitNonIdeal G q dt dx S lam D mu phiPrev R a T dHalf Fs Fd -
        nodalPressureExplicitIdeal G q dt dx S lam D mu phiPrev R T dHalf Fs Fd =
      (∑ k ∈ incidentEdges G q,
          S k * (linearMixturePressure R a T (dHalf k) - idealMixturePressure R T (dHalf k))) /
        (∑ k ∈ incidentEdges G q, S k * mu k) := by
  rw [nodalPressureExplicitNonIdeal_def, nodalPressureExplicitIdeal_def,
    nodalPressureExplicit_def, nodalPressureExplicit_def, ← mul_sub, ← sub_div]
  set Den := ∑ k ∈ incidentEdges G q, S k * mu k
  have hnum : (Fs - Fd - ∑ k ∈ incidentEdges G q, S k * (phiPrev k -
        (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / totalDensity (dHalf k)) -
        (dt / dx) * linearMixturePressure R a T (dHalf k))) -
      (Fs - Fd - ∑ k ∈ incidentEdges G q, S k * (phiPrev k -
        (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / totalDensity (dHalf k)) -
        (dt / dx) * idealMixturePressure R T (dHalf k))) =
      (dt / dx) * ∑ k ∈ incidentEdges G q,
        S k * (linearMixturePressure R a T (dHalf k) - idealMixturePressure R T (dHalf k)) := by
    have hsub : (∑ k ∈ incidentEdges G q, S k * (phiPrev k -
          (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / totalDensity (dHalf k)) -
          (dt / dx) * idealMixturePressure R T (dHalf k))) -
        (∑ k ∈ incidentEdges G q, S k * (phiPrev k -
          (dt * lam k / (2 * D k)) * (phiPrev k * |phiPrev k| / totalDensity (dHalf k)) -
          (dt / dx) * linearMixturePressure R a T (dHalf k))) =
        (dt / dx) * ∑ k ∈ incidentEdges G q,
          S k * (linearMixturePressure R a T (dHalf k) - idealMixturePressure R T (dHalf k)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  rw [hnum]
  by_cases hDen : Den = 0
  · rw [hDen]; simp
  · field_simp [hdt, hdx, hDen]

/-- **Terminal Node `N5` Explicit Pressure EOS Gap**: at delivery node `4` (`N5`, incoming pipe
`(3, 4)` with local `mu (3, 4) = 1`) on `benchmarkDigraph` with `benchmarkPipeGeometry` and
`testNetDtCoarse`, a `2%` hydrogen blend `![0.7, 34.3]` kg/m³ yields explicit nodal pressure
`> 0.45` MPa (`> 0.3` MPa) lower under non-ideal EOS modeling than under ideal-gas modeling. -/
theorem testNet_nodalPressureExplicit_N5_gap
    {dx : ℝ} (hdx : dx ≠ 0) (lam D mu phiPrev : Fin 5 × Fin 5 → ℝ)
    (hmu34 : mu (3, 4) = 1) (Fs Fd : ℝ)
    (dHalf : Fin 5 × Fin 5 → Fin 2 → ℝ) (hd34 : dHalf (3, 4) = ![0.7, 34.3]) :
    let S := fun k ↦ (benchmarkPipeGeometry k).area
    0.45e6 <
      nodalPressureExplicitIdeal benchmarkDigraph 4 testNetDtCoarse dx S lam D mu phiPrev
          testNetGasConstants standardRefTempKelvin dHalf Fs Fd -
        nodalPressureExplicitNonIdeal benchmarkDigraph 4 testNetDtCoarse dx S lam D mu phiPrev
          testNetGasConstants ![simHydrogenSlope, simNaturalGasSlope]
          standardRefTempKelvin dHalf Fs Fd := by
  intro S
  have hdiff := testNet_nodalPressureExplicit_nonIdeal_sub_ideal benchmarkDigraph 4
    testNetDtCoarse_ne_zero hdx S lam D mu phiPrev testNetGasConstants
    ![simHydrogenSlope, simNaturalGasSlope] standardRefTempKelvin dHalf Fs Fd
  have hinc4 : incidentEdges benchmarkDigraph 4 = {(3, 4)} := by
    simpa using testNet_incidentEdges_eq 4
  have hS34_ne : S (3, 4) ≠ 0 := (testNet_benchmarkPipeGeometry_pos (3, 4) zero_lt_one).1.ne'
  rw [hinc4, Finset.sum_singleton, Finset.sum_singleton, hmu34, mul_one,
    mul_div_cancel_left₀ _ hS34_ne, hd34] at hdiff
  linarith [testNet_pipeline_regime_eos_pressure_gap.2.2.2.2.1]

private theorem testNet_discrete_mass_discrepancy_eq_zero
    (N : Fin 5 × Fin 5 → ℕ) (hN : ∀ k ∈ edgeFinset benchmarkDigraph, 0 < N k) (dt : ℝ)
    (dCurr : (k : Fin 5 × Fin 5) → Fin (N k) → Fin 2 → ℝ)
    (F : (k : Fin 5 × Fin 5) → Fin (N k + 1) → Fin 2 → ℝ)
    (Fqd Fqs : Fin 5 → Fin 2 → ℝ) (Fd Fs : Fin 5 → ℝ)
    (hbal : ∀ q : Fin 5, SatisfiesDiscreteNodalBalance benchmarkDigraph q
      (fun k ↦ (benchmarkPipeGeometry k).area)
      (fun k ↦ F k 0) (fun k ↦ F k (Fin.last (N k))) (Fqd q) (Fqs q))
    (hFqd : ∀ q : Fin 5, ∑ α, Fqd q α = Fd q)
    (hFqs : ∀ q : Fin 5, ∑ α, Fqs q α = Fs q) :
    let S := fun k ↦ (benchmarkPipeGeometry k).area
    let dx := fun k ↦ pipeStepSize (benchmarkPipeGeometry k).length (N k)
    (∀ α : Fin 2,
      (∑ k ∈ edgeFinset benchmarkDigraph, S k *
          (dx k * (∑ r : Fin (N k),
            stepCellDensity dt (dx k) (dCurr k r α) (F k r.succ α) (F k r.castSucc α)) -
          dx k * (∑ r : Fin (N k), dCurr k r α))) -
        dt * ∑ q : Fin 5, (Fqs q α - Fqd q α) = 0) ∧
    ((∑ k ∈ edgeFinset benchmarkDigraph, S k *
        (dx k * (∑ r : Fin (N k), totalDensity (fun α ↦
          stepCellDensity dt (dx k) (dCurr k r α) (F k r.succ α) (F k r.castSucc α))) -
        dx k * (∑ r : Fin (N k), totalDensity (dCurr k r)))) -
      dt * ∑ q : Fin 5, (Fs q - Fd q) = 0) := by
  intro S dx
  have hdx : ∀ k ∈ edgeFinset benchmarkDigraph, dx k ≠ 0 :=
    fun k hk ↦ (testNet_benchmarkPipeGeometry_pos k (hN k hk)).2.ne'
  exact ⟨fun α ↦ sub_eq_zero.mpr (discrete_network_component_mass_conservation
      benchmarkDigraph N S dx dt hdx dCurr F Fqd Fqs hbal α),
    sub_eq_zero.mpr (discrete_network_total_mass_conservation
      benchmarkDigraph N S dx dt hdx dCurr F Fqd Fqs Fd Fs hbal hFqd hFqs)⟩

/-- **Exact Network Mass Conservation at Fine Step `Δt = 0.02` s**: constituent and total mixture
mass-balance discrepancies vanish identically (`= 0`) across `benchmarkDigraph` with
`benchmarkPipeGeometry`. -/
theorem testNet_discrete_mass_conservation_fine
    (N : Fin 5 × Fin 5 → ℕ) (hN : ∀ k ∈ edgeFinset benchmarkDigraph, 0 < N k)
    (dCurr : (k : Fin 5 × Fin 5) → Fin (N k) → Fin 2 → ℝ)
    (F : (k : Fin 5 × Fin 5) → Fin (N k + 1) → Fin 2 → ℝ)
    (Fqd Fqs : Fin 5 → Fin 2 → ℝ) (Fd Fs : Fin 5 → ℝ)
    (hbal : ∀ q : Fin 5, SatisfiesDiscreteNodalBalance benchmarkDigraph q
      (fun k ↦ (benchmarkPipeGeometry k).area)
      (fun k ↦ F k 0) (fun k ↦ F k (Fin.last (N k))) (Fqd q) (Fqs q))
    (hFqd : ∀ q : Fin 5, ∑ α, Fqd q α = Fd q)
    (hFqs : ∀ q : Fin 5, ∑ α, Fqs q α = Fs q) :
    let S := fun k ↦ (benchmarkPipeGeometry k).area
    let dx := fun k ↦ pipeStepSize (benchmarkPipeGeometry k).length (N k)
    (∀ α : Fin 2,
      (∑ k ∈ edgeFinset benchmarkDigraph, S k *
          (dx k * (∑ r : Fin (N k), stepCellDensity testNetDtFine (dx k)
            (dCurr k r α) (F k r.succ α) (F k r.castSucc α)) -
          dx k * (∑ r : Fin (N k), dCurr k r α))) -
        testNetDtFine * ∑ q : Fin 5, (Fqs q α - Fqd q α) = 0) ∧
    ((∑ k ∈ edgeFinset benchmarkDigraph, S k *
        (dx k * (∑ r : Fin (N k), totalDensity (fun α ↦ stepCellDensity testNetDtFine (dx k)
          (dCurr k r α) (F k r.succ α) (F k r.castSucc α))) -
        dx k * (∑ r : Fin (N k), totalDensity (dCurr k r)))) -
      testNetDtFine * ∑ q : Fin 5, (Fs q - Fd q) = 0) :=
  testNet_discrete_mass_discrepancy_eq_zero N hN testNetDtFine dCurr F Fqd Fqs Fd Fs hbal hFqd hFqs

/-- **Exact Network Mass Conservation at Coarse Step `Δt = 0.1` s**: constituent and total mixture
mass-balance discrepancies vanish identically (`= 0`) across `benchmarkDigraph` with
`benchmarkPipeGeometry`. -/
theorem testNet_discrete_mass_conservation_coarse
    (N : Fin 5 × Fin 5 → ℕ) (hN : ∀ k ∈ edgeFinset benchmarkDigraph, 0 < N k)
    (dCurr : (k : Fin 5 × Fin 5) → Fin (N k) → Fin 2 → ℝ)
    (F : (k : Fin 5 × Fin 5) → Fin (N k + 1) → Fin 2 → ℝ)
    (Fqd Fqs : Fin 5 → Fin 2 → ℝ) (Fd Fs : Fin 5 → ℝ)
    (hbal : ∀ q : Fin 5, SatisfiesDiscreteNodalBalance benchmarkDigraph q
      (fun k ↦ (benchmarkPipeGeometry k).area)
      (fun k ↦ F k 0) (fun k ↦ F k (Fin.last (N k))) (Fqd q) (Fqs q))
    (hFqd : ∀ q : Fin 5, ∑ α, Fqd q α = Fd q)
    (hFqs : ∀ q : Fin 5, ∑ α, Fqs q α = Fs q) :
    let S := fun k ↦ (benchmarkPipeGeometry k).area
    let dx := fun k ↦ pipeStepSize (benchmarkPipeGeometry k).length (N k)
    (∀ α : Fin 2,
      (∑ k ∈ edgeFinset benchmarkDigraph, S k *
          (dx k * (∑ r : Fin (N k), stepCellDensity testNetDtCoarse (dx k)
            (dCurr k r α) (F k r.succ α) (F k r.castSucc α)) -
          dx k * (∑ r : Fin (N k), dCurr k r α))) -
        testNetDtCoarse * ∑ q : Fin 5, (Fqs q α - Fqd q α) = 0) ∧
    ((∑ k ∈ edgeFinset benchmarkDigraph, S k *
        (dx k * (∑ r : Fin (N k), totalDensity (fun α ↦ stepCellDensity testNetDtCoarse (dx k)
          (dCurr k r α) (F k r.succ α) (F k r.castSucc α))) -
        dx k * (∑ r : Fin (N k), totalDensity (dCurr k r)))) -
      testNetDtCoarse * ∑ q : Fin 5, (Fs q - Fd q) = 0) :=
  testNet_discrete_mass_discrepancy_eq_zero N hN testNetDtCoarse dCurr F Fqd Fqs Fd Fs hbal hFqd
    hFqs

end EOSComparisonAndMassConservation

end Papers.arxiv_2404_04451
