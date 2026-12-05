module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Vieira Fernandes, Nicolas Christin,
   Soummya Kar, "Peer-to-Peer (P2P) Electricity Markets for Low Voltage Networks",
   arXiv:2407.21403, https://arxiv.org/abs/2407.21403. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Peer-to-Peer Electricity Market Clearance and DC Power Flow Formulation

Formalization of the single-time-block Peer-to-Peer (P2P) electricity market clearance and
settlement optimization model with Direct Current (DC) power flow constraints from Section 3 of
Fernandes, Christin, and Kar (`arXiv:2407.21403`).

## Main declarations

- **Carriers and network constructors**: `P2PGrid`, `P2PBranch`, `P2PContract`, `P2PMarket`,
  `P2PSchedule`, `P2PGrid.ofResistorNetwork`, `P2PGrid.toResistorNetwork`, `P2PGrid.ofBranches`,
  and `P2PGrid.ofP2PBranches`.
- **Flows, balances, and constraints**: `P2PGrid.lineFlow`, `P2PGrid.nodalDCFlow`, `angleLimit`,
  `P2PMarket.adjustedGen`, `P2PMarket.adjustedLoad`, `P2PMarket.netInjection`,
  `P2PMarket.computedSlackPower`, `P2PMarket.tradeVolume`, `P2PMarket.IsGenBounded`,
  `P2PMarket.IsLoadBounded`, `P2PMarket.IsNodalBalanced`, `P2PGrid.IsLineCapBounded`,
  `IsAllPairAngleBounded`, `P2PGrid.IsAdjAngleBounded`, `P2PMarket.IsSlackFeasible`,
  `P2PMarket.IsP2PFeasible`, `P2PMarket.IsBinaryP2PFeasible`, `P2PMarket.IsP2POptimal`, and
  `P2PMarket.IsBinaryP2POptimal`.
- **Bridges, conservation, slack sign, and optimality**:
  `busSusceptanceMatrix_mulVec_eq_sum_susceptance`, `P2PGrid.nodalDCFlow_ofResistorNetwork`,
  `P2PMarket.adjustedGen_eq_baseGen_add_assignmentMatrix_mulVec`,
  `P2PMarket.adjustedLoad_eq_baseLoad_add_assignmentMatrix_mulVec`,
  `P2PMarket.lineSusceptanceMatrix_eq_slackReducedPTDF_of_isNodalBalanced`,
  `P2PMarket.sum_adjustedGen_eq`, `P2PMarket.sum_adjustedLoad_eq`,
  `P2PMarket.sum_netInjection_eq`, `P2PGrid.sum_nodalDCFlow_eq_zero`,
  `P2PMarket.computedSlackPower_eq_nodalDCFlow`, `P2PMarket.computedSlackPower_pos_iff`,
  `P2PMarket.computedSlackPower_neg_iff`, `P2PMarket.slack_injection_balance`,
  `P2PMarket.IsBinaryP2PFeasible.isP2PFeasible`, `P2PMarket.isP2PFeasible_convex_comb`,
  `P2PMarket.binary_tradeVolume_le_lp_optimal`, `P2PMarket.isBinaryP2POptimal_of_isP2POptimal`,
  and `P2PMarket.exists_isBinaryP2POptimal_of_nonempty`.
- **Concrete witnesses**: `twoBusMarket`, `twoBusDeficitMarket`, and `threeBusPathGrid`.

## Source correspondence

Section 3 (`sec:formulation`) of `formulation.tex` and the binary
relaxation note in Section 4 (`implementation.tex`):
- Trade execution bounds (`0 ≤ x_t ≤ 1`): `eq:xt_2`, `UnitCommitment.IsUnitBoxVec`
  (and `UnitCommitment.IsBinaryVec` for unrelaxed binary trades).
- Adjusted generation and load, bounds, and nodal DC balance: `eq:gen_2`, `eq:load_2`,
  `eq:g_bounds`, `eq:rho_bounds`, `eq:pb`, `eq:balance_bus_2`.
- Line capacity, phase-angle limits, slack reference, mismatch, and objective: `eq:capacity_2`,
  `eq:angles_2`, `eq:anglesref_2`, `eq:slack_mismatch_2`, `eq:slack-constraint_2`, `eq:objective_2`.

## Formalization Notes

In `formulation.tex`, prose describing the slack-bus power sign states that negative
`P_{i_\mathrm{ref}}` means acting as a load and positive means acting as a generator. Under the
defining equation `P_{i_\mathrm{ref}} = ∑_{i ∈ N \ {i_\mathrm{ref}}} (g_i - ρ_i)` and nodal DC
balance, the signs are reversed: `0 < P_{i_\mathrm{ref}}` means non-slack generation exceeds load
and the slack bus absorbs excess power (`nodalDCFlow θ slack < 0`), while
`P_{i_\mathrm{ref}} < 0` means non-slack load exceeds generation and the slack bus supplies
deficit power (`0 < nodalDCFlow θ slack`). Proved in `P2PMarket.computedSlackPower_pos_iff`,
`P2PMarket.computedSlackPower_neg_iff`, `P2PMarket.slack_injection_balance`, and demonstrated
explicitly by `twoBusDeficitMarket`.
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2407_21403

/-! ### 1. Grid, Branch, Contract, Market, and Schedule Carriers -/

/-- A low-voltage DC power grid on bus set `V`. -/
@[ext]
structure P2PGrid (V : Type*) where
  /-- Undirected line adjacency relation between buses. -/
  graph : SimpleGraph V
  /-- Symmetric line susceptance matrix `B_{ij}`. -/
  susceptance : Matrix V V ℝ
  /-- Susceptance symmetry (`B_{ij} = B_{ji}`). -/
  susceptance_symm : susceptance.IsSymm
  /-- Susceptances vanish between non-adjacent bus pairs (including on the diagonal). -/
  susceptance_eq_zero_of_not_adj : ∀ {i j : V}, ¬ graph.Adj i j → susceptance i j = 0
  /-- Maximum absolute active power capacity `\overline{P}_{ij}` of line `(i, j)`. -/
  lineCap : V → V → ℝ
  /-- Designated slack (reference) bus `i_{\mathrm{ref}}`. -/
  slackBus : V
  /-- Maximum allowed absolute slack bus power mismatch `P^{\mathrm{ref\,max}}`. -/
  slackMaxPower : ℝ

/-- A directed electrical branch connecting `fromBus` to `toBus`. -/
@[ext]
structure P2PBranch (V : Type*) where
  /-- Sending-end bus of the branch. -/
  fromBus : V
  /-- Receiving-end bus of the branch. -/
  toBus : V
  /-- Branch susceptance `B`. -/
  susceptance : ℝ
  /-- Maximum absolute power flow capacity `\overline{P}`. -/
  capacity : ℝ

/-- A proposed bilateral peer-to-peer trade `t = (s_t, d_t, q_t)`. -/
@[ext]
structure P2PContract (V : Type*) where
  /-- Seller (source) bus `s_t`. -/
  seller : V
  /-- Buyer (destination) bus `d_t`. -/
  buyer : V
  /-- Proposed trade energy/power quantity `q_t`. -/
  quantity : ℝ

/-- A single-time-block P2P electricity market instance on bus set `V` and trade set `T`. -/
@[ext]
structure P2PMarket (V T : Type*) where
  /-- Underlying DC power grid. -/
  grid : P2PGrid V
  /-- Proposed P2P contracts indexed by `T`. -/
  trades : T → P2PContract V
  /-- Inflexible baseline generation `g^0_i` at each bus. -/
  baseGen : V → ℝ
  /-- Inflexible baseline load `\rho^0_i` at each bus. -/
  baseLoad : V → ℝ
  /-- Minimum generation limit `\underline{g}_i` at each bus. -/
  genMin : V → ℝ
  /-- Maximum generation limit `\overline{g}_i` at each bus. -/
  genMax : V → ℝ
  /-- Minimum load limit `\underline{\rho}_i` at each bus. -/
  loadMin : V → ℝ
  /-- Maximum load limit `\overline{\rho}_i` at each bus. -/
  loadMax : V → ℝ

/-- Decision variables `(x, \theta, P_{i_{\mathrm{ref}}})` for P2P market clearing. -/
@[ext]
structure P2PSchedule (V T : Type*) where
  /-- Trade execution fractions `x_t` for `t \in T`. -/
  exec : T → ℝ
  /-- Nodal voltage phase angles `\theta_i` for `i \in V`. -/
  angle : V → ℝ
  /-- Slack bus active power mismatch `P_{i_{\mathrm{ref}}}`. -/
  slackPower : ℝ

namespace P2PGrid

section Basic

variable {V : Type*}

/-- Symmetry of `grid.susceptance` in coordinate form (`B_{ij} = B_{ji}`). -/
theorem susceptance_comm (grid : P2PGrid V) (i j : V) :
    grid.susceptance i j = grid.susceptance j i := by
  simpa [Matrix.transpose_apply] using congrFun (congrFun grid.susceptance_symm j) i

/-- Diagonal entries of `grid.susceptance` vanish by looplessness of `grid.graph`. -/
@[simp, grind =]
theorem susceptance_diag (grid : P2PGrid V) (i : V) : grid.susceptance i i = 0 :=
  grid.susceptance_eq_zero_of_not_adj (grid.graph.loopless.irrefl i)

/-- DC active power flow `P_{ij} = B_{ij}(\theta_i - \theta_j)` from bus `i` to bus `j`. -/
def lineFlow (grid : P2PGrid V) (θ : V → ℝ) (i j : V) : ℝ :=
  grid.susceptance i j * (θ i - θ j)

theorem lineFlow_def (grid : P2PGrid V) (θ : V → ℝ) (i j : V) :
    grid.lineFlow θ i j = grid.susceptance i j * (θ i - θ j) := rfl

@[simp, grind =]
theorem lineFlow_apply (grid : P2PGrid V) (θ : V → ℝ) (i j : V) :
    grid.lineFlow θ i j = grid.susceptance i j * (θ i - θ j) := rfl

/-- Line flows are antisymmetric (`P_{ij} = -P_{ji}`). -/
theorem lineFlow_skew (grid : P2PGrid V) (θ : V → ℝ) (i j : V) :
    grid.lineFlow θ i j = -grid.lineFlow θ j i := by
  simp only [lineFlow_apply, grid.susceptance_comm i j]; ring

/-- Self-line flow vanishes identically. -/
theorem lineFlow_self (grid : P2PGrid V) (θ : V → ℝ) (i : V) : grid.lineFlow θ i i = 0 := by
  simp [lineFlow_apply]

/-- Line flow vanishes between non-adjacent buses. -/
theorem lineFlow_eq_zero_of_not_adj (grid : P2PGrid V) (θ : V → ℝ) {i j : V}
    (hnot : ¬ grid.graph.Adj i j) : grid.lineFlow θ i j = 0 := by
  simp [lineFlow_apply, grid.susceptance_eq_zero_of_not_adj hnot]

/-- Uniformly shifting all phase angles leaves every line flow invariant. -/
theorem lineFlow_add_const (grid : P2PGrid V) (θ : V → ℝ) (c : ℝ) (i j : V) :
    grid.lineFlow (fun k ↦ θ k + c) i j = grid.lineFlow θ i j := by
  simp only [lineFlow_apply]; ring

/-- Constant phase angles induce zero flow on every line. -/
theorem lineFlow_const (grid : P2PGrid V) (c : ℝ) (i j : V) :
    grid.lineFlow (fun _ ↦ c) i j = 0 := by simp [lineFlow_apply]

/-- Net outgoing DC active power flow `\sum_j B_{ij} (\theta_i - \theta_j)` at bus `i`. -/
def nodalDCFlow [Fintype V] (grid : P2PGrid V) (θ : V → ℝ) (i : V) : ℝ :=
  ∑ j : V, grid.susceptance i j * (θ i - θ j)

theorem nodalDCFlow_def [Fintype V] (grid : P2PGrid V) (θ : V → ℝ) (i : V) :
    grid.nodalDCFlow θ i = ∑ j : V, grid.susceptance i j * (θ i - θ j) := rfl

@[simp, grind =]
theorem nodalDCFlow_apply [Fintype V] (grid : P2PGrid V) (θ : V → ℝ) (i : V) :
    grid.nodalDCFlow θ i = ∑ j : V, grid.susceptance i j * (θ i - θ j) := rfl

/-- Nodal DC flow equals the sum of outgoing `lineFlow` values across all buses. -/
theorem nodalDCFlow_eq_sum_lineFlow [Fintype V] (grid : P2PGrid V) (θ : V → ℝ) (i : V) :
    grid.nodalDCFlow θ i = ∑ j : V, grid.lineFlow θ i j := rfl

/-- Nodal DC flow restricts to the adjacent neighborhood `Adj(i)` as a filtered sum. -/
theorem nodalDCFlow_eq_sum_adj [Fintype V] (grid : P2PGrid V) (θ : V → ℝ) (i : V)
    [DecidablePred (grid.graph.Adj i)] :
    grid.nodalDCFlow θ i =
      ∑ j ∈ Finset.univ.filter (grid.graph.Adj i), grid.susceptance i j * (θ i - θ j) := by
  rw [nodalDCFlow_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (grid.graph.Adj i)
    (fun j ↦ grid.susceptance i j * (θ i - θ j))]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ grid.graph.Adj i j),
      grid.susceptance i j * (θ i - θ j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [grid.susceptance_eq_zero_of_not_adj (Finset.mem_filter.mp hj).2, zero_mul]
  rw [hzero, add_zero]

/-- Nodal DC flow restricts to `grid.graph.neighborFinset i`. -/
theorem nodalDCFlow_eq_sum_neighborFinset [Fintype V] (grid : P2PGrid V) (i : V)
    [Fintype (grid.graph.neighborSet i)] (θ : V → ℝ) :
    grid.nodalDCFlow θ i =
      ∑ j ∈ grid.graph.neighborFinset i, grid.susceptance i j * (θ i - θ j) := by
  rw [nodalDCFlow_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  rw [SimpleGraph.mem_neighborFinset] at hj
  rw [grid.susceptance_eq_zero_of_not_adj hj, zero_mul]

/-- Uniformly shifting all phase angles leaves every nodal DC flow invariant. -/
theorem nodalDCFlow_add_const [Fintype V] (grid : P2PGrid V) (θ : V → ℝ) (c : ℝ) (i : V) :
    grid.nodalDCFlow (fun k ↦ θ k + c) i = grid.nodalDCFlow θ i := by
  simp only [nodalDCFlow_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Constant phase angles induce zero nodal DC flow at every bus. -/
theorem nodalDCFlow_const [Fintype V] (grid : P2PGrid V) (c : ℝ) (i : V) :
    grid.nodalDCFlow (fun _ ↦ c) i = 0 := by simp [nodalDCFlow_apply]

/-- Scaling phase angles scales nodal DC flow linearly. -/
theorem nodalDCFlow_smul [Fintype V] (grid : P2PGrid V) (c : ℝ) (θ : V → ℝ) (i : V) :
    grid.nodalDCFlow (fun k ↦ c * θ k) i = c * grid.nodalDCFlow θ i := by
  simp only [nodalDCFlow_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nodal DC flow is additive in the phase-angle vector. -/
theorem nodalDCFlow_add [Fintype V] (grid : P2PGrid V) (θ₁ θ₂ : V → ℝ) (i : V) :
    grid.nodalDCFlow (θ₁ + θ₂) i = grid.nodalDCFlow θ₁ i + grid.nodalDCFlow θ₂ i := by
  simp only [nodalDCFlow_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Discrete Kirchhoff current conservation: total nodal DC flow sums to zero across all buses. -/
theorem sum_nodalDCFlow_eq_zero [Fintype V] (grid : P2PGrid V) (θ : V → ℝ) :
    ∑ i : V, grid.nodalDCFlow θ i = 0 := by
  change ∑ i : V, ElectricalNetwork.flowDivergence (grid.lineFlow θ) i = 0
  exact ElectricalNetwork.sum_flowDivergence_eq_zero (grid.lineFlow_skew θ)

/-- Line capacity constraint `|P_{ij}| \le \overline{P}_{ij}` across all bus pairs. -/
def IsLineCapBounded (grid : P2PGrid V) (θ : V → ℝ) : Prop :=
  ∀ i j : V, |grid.lineFlow θ i j| ≤ grid.lineCap i j

theorem isLineCapBounded_def (grid : P2PGrid V) (θ : V → ℝ) :
    grid.IsLineCapBounded θ = (∀ i j : V, |grid.lineFlow θ i j| ≤ grid.lineCap i j) := rfl

@[simp, grind =]
theorem isLineCapBounded_iff (grid : P2PGrid V) (θ : V → ℝ) :
    grid.IsLineCapBounded θ ↔ ∀ i j : V, |grid.lineFlow θ i j| ≤ grid.lineCap i j := Iff.rfl

/-- When non-adjacent pairs have nonnegative capacity bounds, checking line capacities on adjacent
pairs suffices for all pairs. -/
theorem isLineCapBounded_iff_adj (grid : P2PGrid V) (θ : V → ℝ)
    (hnonneg : ∀ i j : V, ¬ grid.graph.Adj i j → 0 ≤ grid.lineCap i j) :
    grid.IsLineCapBounded θ ↔
      ∀ i j : V, grid.graph.Adj i j → |grid.lineFlow θ i j| ≤ grid.lineCap i j := by
  refine ⟨fun h i j _ ↦ h i j, fun h i j ↦ ?_⟩
  by_cases hadj : grid.graph.Adj i j
  · exact h i j hadj
  · rw [grid.lineFlow_eq_zero_of_not_adj θ hadj, abs_zero]; exact hnonneg i j hadj

end Basic

/-! ### 2. Bridges to `ElectricalNetwork.ResistorNetwork` and `SusceptancePTDF` -/

section NetworkBridges

/-- Construct a `P2PGrid` directly from a `ResistorNetwork` on `V`. -/
def ofResistorNetwork {V : Type*} (N : ElectricalNetwork.ResistorNetwork V)
    (lineCap : V → V → ℝ) (slackBus : V) (slackMaxPower : ℝ) : P2PGrid V where
  graph := N.supportGraph
  susceptance := Matrix.of N.conductance
  susceptance_symm := by ext i j; exact N.conductance_symm j i
  susceptance_eq_zero_of_not_adj := fun {i j} hnot ↦ by
    rw [N.supportGraph_adj] at hnot
    exact le_antisymm (not_lt.mp hnot) (N.conductance_nonneg i j)
  lineCap := lineCap
  slackBus := slackBus
  slackMaxPower := slackMaxPower

@[simp, grind =]
theorem ofResistorNetwork_susceptance_apply {V : Type*}
    (N : ElectricalNetwork.ResistorNetwork V) (lineCap : V → V → ℝ) (slackBus : V)
    (slackMaxPower : ℝ) (i j : V) :
    (ofResistorNetwork N lineCap slackBus slackMaxPower).susceptance i j = N.conductance i j := rfl

@[simp, grind =]
theorem ofResistorNetwork_slackBus {V : Type*} (N : ElectricalNetwork.ResistorNetwork V)
    (lineCap : V → V → ℝ) (slackBus : V) (slackMaxPower : ℝ) :
    (ofResistorNetwork N lineCap slackBus slackMaxPower).slackBus = slackBus := rfl

/-- Line flow on `ofResistorNetwork` equals the Ohm current of `N`. -/
theorem lineFlow_ofResistorNetwork {V : Type*} (N : ElectricalNetwork.ResistorNetwork V)
    (lineCap : V → V → ℝ) (slackBus : V) (slackMaxPower : ℝ) (θ : V → ℝ) (i j : V) :
    (ofResistorNetwork N lineCap slackBus slackMaxPower).lineFlow θ i j = N.ohmCurrent θ i j := rfl

/-- Nodal DC flow on `ofResistorNetwork` coincides with `ResistorNetwork.netCurrent`. -/
theorem nodalDCFlow_ofResistorNetwork {V : Type*} [Fintype V]
    (N : ElectricalNetwork.ResistorNetwork V) (lineCap : V → V → ℝ) (slackBus : V)
    (slackMaxPower : ℝ) (θ : V → ℝ) (i : V) :
    (ofResistorNetwork N lineCap slackBus slackMaxPower).nodalDCFlow θ i = N.netCurrent θ i := by
  simp [nodalDCFlow_apply, ElectricalNetwork.ResistorNetwork.netCurrent_apply]

/-- Convert a `P2PGrid` with nonnegative susceptances into a `ResistorNetwork`. -/
def toResistorNetwork {V : Type*} (grid : P2PGrid V)
    (hb : ∀ i j : V, 0 ≤ grid.susceptance i j) : ElectricalNetwork.ResistorNetwork V where
  conductance := grid.susceptance
  conductance_nonneg := hb
  conductance_symm := grid.susceptance_comm
  conductance_self := grid.susceptance_diag

/-- The net current on `grid.toResistorNetwork hb` agrees with `grid.nodalDCFlow`. -/
theorem toResistorNetwork_netCurrent {V : Type*} [Fintype V] (grid : P2PGrid V)
    (hb : ∀ i j : V, 0 ≤ grid.susceptance i j) (θ : V → ℝ) (i : V) :
    (grid.toResistorNetwork hb).netCurrent θ i = grid.nodalDCFlow θ i := by
  simp [ElectricalNetwork.ResistorNetwork.netCurrent_apply, nodalDCFlow_apply]; rfl

private lemma busSusceptanceMatrix_apply_of_ne {V E : Type*} [Fintype E] [DecidableEq V]
    [DecidableEq E] (fromNode toNode : E → V) (b : E → ℝ) {i j : V} (hij : i ≠ j) :
    ElectricalNetwork.busSusceptanceMatrix fromNode toNode b i j =
      -(∑ l : E,
        if (fromNode l = i ∧ toNode l = j) ∨ (fromNode l = j ∧ toNode l = i) then b l else 0) := by
  rw [ElectricalNetwork.busSusceptanceMatrix_eq_incidence_mul, Matrix.mul_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hdiag :
      (ElectricalNetwork.directedIncidenceMatrix fromNode toNode * Matrix.diagonal b) i l =
        ElectricalNetwork.directedIncidenceMatrix fromNode toNode i l * b l := by
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hdiag, Matrix.transpose_apply, ElectricalNetwork.directedIncidenceMatrix_apply,
    ElectricalNetwork.directedIncidenceMatrix_apply]
  simp only [eq_comm (a := i), eq_comm (a := j)]
  by_cases hfi : fromNode l = i <;> by_cases hti : toNode l = i <;>
    by_cases hfj : fromNode l = j <;> by_cases htj : toNode l = j <;>
    simp_all [Ne.symm hij]

/-- Construct a `P2PGrid` from directed branches `(fromNode, toNode, b)` via the off-diagonal
negation of `ElectricalNetwork.busSusceptanceMatrix`. -/
def ofBranches {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) (b : E → ℝ) (lineCap : V → V → ℝ)
    (slackBus : V) (slackMaxPower : ℝ) : P2PGrid V where
  graph :=
    { Adj := fun i j ↦ i ≠ j ∧ ∃ l : E,
        (fromNode l = i ∧ toNode l = j) ∨ (fromNode l = j ∧ toNode l = i)
      symm := ⟨fun _ _ ⟨hne, l, hl⟩ ↦ ⟨hne.symm, l, hl.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  susceptance := Matrix.of fun i j ↦
    if i = j then 0 else -(ElectricalNetwork.busSusceptanceMatrix fromNode toNode b i j)
  susceptance_symm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hsym := congrFun (congrFun
        (ElectricalNetwork.busSusceptanceMatrix_transpose fromNode toNode b) i) j
      simp only [Matrix.transpose_apply] at hsym
      simp [hij, Ne.symm hij, hsym]
  susceptance_eq_zero_of_not_adj := fun {i j} hnot ↦ by
    simp only [Matrix.of_apply]
    split_ifs with hij
    · rfl
    · rw [busSusceptanceMatrix_apply_of_ne fromNode toNode b hij, neg_neg]
      exact Finset.sum_eq_zero fun l _ ↦ by
        split_ifs with hconn
        · exact (hnot ⟨hij, l, hconn⟩).elim
        · rfl
  lineCap := lineCap
  slackBus := slackBus
  slackMaxPower := slackMaxPower

/-- Construct a `P2PGrid` from a family of `P2PBranch` records, summing parallel branch
susceptances and capacities on each undirected bus pair. -/
def ofP2PBranches {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (branches : E → P2PBranch V) (slackBus : V) (slackMaxPower : ℝ) : P2PGrid V :=
  ofBranches (fun l ↦ (branches l).fromBus) (fun l ↦ (branches l).toBus)
    (fun l ↦ (branches l).susceptance)
    (fun i j ↦ ∑ l : E,
      if ((branches l).fromBus = i ∧ (branches l).toBus = j) ∨
        ((branches l).fromBus = j ∧ (branches l).toBus = i) then (branches l).capacity else 0)
    slackBus slackMaxPower

@[simp, grind =]
theorem ofBranches_slackBus {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) (b : E → ℝ) (lineCap : V → V → ℝ)
    (slackBus : V) (slackMaxPower : ℝ) :
    (ofBranches fromNode toNode b lineCap slackBus slackMaxPower).slackBus = slackBus := rfl

@[simp, grind =]
theorem ofBranches_slackMaxPower {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) (b : E → ℝ) (lineCap : V → V → ℝ)
    (slackBus : V) (slackMaxPower : ℝ) :
    (ofBranches fromNode toNode b lineCap slackBus slackMaxPower).slackMaxPower =
      slackMaxPower := rfl

@[simp, grind =]
theorem ofBranches_lineCap {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) (b : E → ℝ) (lineCap : V → V → ℝ)
    (slackBus : V) (slackMaxPower : ℝ) :
    (ofBranches fromNode toNode b lineCap slackBus slackMaxPower).lineCap = lineCap := rfl

/-- Off-diagonal susceptance entries of `ofBranches` equal the negation of
`ElectricalNetwork.busSusceptanceMatrix`. -/
theorem ofBranches_susceptance_apply_ne {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) (b : E → ℝ) (lineCap : V → V → ℝ)
    (slackBus : V) (slackMaxPower : ℝ) {i j : V} (hij : i ≠ j) :
    (ofBranches fromNode toNode b lineCap slackBus slackMaxPower).susceptance i j =
      -(ElectricalNetwork.busSusceptanceMatrix fromNode toNode b i j) := by
  simp [ofBranches, hij]

/-- Off-diagonal susceptance entries of `ofBranches` sum the susceptances of all branches
connecting `i` and `j`. -/
theorem ofBranches_susceptance_eq_sum {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]
    (fromNode toNode : E → V) (b : E → ℝ) (lineCap : V → V → ℝ)
    (slackBus : V) (slackMaxPower : ℝ) {i j : V} (hij : i ≠ j) :
    (ofBranches fromNode toNode b lineCap slackBus slackMaxPower).susceptance i j =
      ∑ l : E,
        if (fromNode l = i ∧ toNode l = j) ∨ (fromNode l = j ∧ toNode l = i) then b l else 0 := by
  rw [ofBranches_susceptance_apply_ne _ _ _ _ _ _ hij,
    busSusceptanceMatrix_apply_of_ne fromNode toNode b hij, neg_neg]

end NetworkBridges

end P2PGrid

/-- Exact matrix-to-nodal-sum bridge: `ElectricalNetwork.busSusceptanceMatrix *ᵥ θ` coincides at
every bus with `P2PGrid.nodalDCFlow` on `P2PGrid.ofBranches`. -/
theorem busSusceptanceMatrix_mulVec_eq_sum_susceptance {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (fromNode toNode : E → V) (b : E → ℝ)
    (lineCap : V → V → ℝ) (slackBus : V) (slackMaxPower : ℝ) (θ : V → ℝ) (i : V) :
    (ElectricalNetwork.busSusceptanceMatrix fromNode toNode b *ᵥ θ) i =
      (P2PGrid.ofBranches fromNode toNode b lineCap slackBus slackMaxPower).nodalDCFlow θ i := by
  rw [P2PGrid.nodalDCFlow_apply]
  calc
    (ElectricalNetwork.busSusceptanceMatrix fromNode toNode b *ᵥ θ) i
        = (∑ j : V, ElectricalNetwork.busSusceptanceMatrix fromNode toNode b i j * θ j) -
            (∑ j : V, ElectricalNetwork.busSusceptanceMatrix fromNode toNode b i j) * θ i := by
          rw [ElectricalNetwork.sum_busSusceptanceMatrix_row, zero_mul, sub_zero]; rfl
    _ = ∑ j : V, (-(ElectricalNetwork.busSusceptanceMatrix fromNode toNode b i j)) *
          (θ i - θ j) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j : V,
          (P2PGrid.ofBranches fromNode toNode b lineCap slackBus slackMaxPower).susceptance i j *
            (θ i - θ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [P2PGrid.ofBranches]
        · rw [P2PGrid.ofBranches_susceptance_apply_ne _ _ _ _ _ _ hij]

/-- General matrix-to-nodal-sum bridge: any `P2PGrid` whose off-diagonal susceptances match
incident branch susceptance sums has nodal DC flow equal to `busSusceptanceMatrix *ᵥ θ`. -/
theorem nodalDCFlow_eq_busSusceptanceMatrix_mulVec {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (grid : P2PGrid V) (fromNode toNode : E → V) (b : E → ℝ)
    (hB : ∀ {i j : V}, i ≠ j → grid.susceptance i j = ∑ l : E,
      if (fromNode l = i ∧ toNode l = j) ∨ (fromNode l = j ∧ toNode l = i) then b l else 0)
    (θ : V → ℝ) (i : V) :
    grid.nodalDCFlow θ i = (ElectricalNetwork.busSusceptanceMatrix fromNode toNode b *ᵥ θ) i := by
  rw [busSusceptanceMatrix_mulVec_eq_sum_susceptance fromNode toNode b grid.lineCap grid.slackBus
    grid.slackMaxPower θ i, P2PGrid.nodalDCFlow_apply, P2PGrid.nodalDCFlow_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [hB hij, P2PGrid.ofBranches_susceptance_eq_sum _ _ _ _ _ _ hij]

/-! ### 3. Phase-Angle Stability Bounds -/

/-- Steady-state phase-angle difference bound `\pi / 6`. -/
noncomputable def angleLimit : ℝ := Real.pi / 6

theorem angleLimit_def : angleLimit = Real.pi / 6 := rfl

theorem angleLimit_pos : 0 < angleLimit := by
  rw [angleLimit_def]; exact div_pos Real.pi_pos (by norm_num)

/-- All-pairs phase-angle difference constraint `|\theta_i - \theta_j| \le \pi / 6`. -/
def IsAllPairAngleBounded {V : Type*} (θ : V → ℝ) : Prop := ∀ i j : V, |θ i - θ j| ≤ angleLimit

theorem isAllPairAngleBounded_def {V : Type*} (θ : V → ℝ) :
    IsAllPairAngleBounded θ = (∀ i j : V, |θ i - θ j| ≤ angleLimit) := rfl

@[simp, grind =]
theorem isAllPairAngleBounded_iff {V : Type*} (θ : V → ℝ) :
    IsAllPairAngleBounded θ ↔ ∀ i j : V, |θ i - θ j| ≤ angleLimit := Iff.rfl

/-- Adjacent-bus phase-angle difference constraint `|\theta_i - \theta_j| \le \pi / 6`. -/
def P2PGrid.IsAdjAngleBounded {V : Type*} (grid : P2PGrid V) (θ : V → ℝ) : Prop :=
  ∀ i j : V, grid.graph.Adj i j → |θ i - θ j| ≤ angleLimit

theorem P2PGrid.isAdjAngleBounded_def {V : Type*} (grid : P2PGrid V) (θ : V → ℝ) :
    grid.IsAdjAngleBounded θ = (∀ i j : V, grid.graph.Adj i j → |θ i - θ j| ≤ angleLimit) := rfl

@[simp, grind =]
theorem P2PGrid.isAdjAngleBounded_iff {V : Type*} (grid : P2PGrid V) (θ : V → ℝ) :
    grid.IsAdjAngleBounded θ ↔ ∀ i j : V, grid.graph.Adj i j → |θ i - θ j| ≤ angleLimit :=
  Iff.rfl

/-- Every all-pairs angle-bounded profile satisfies the adjacent-pairs angle bound. -/
theorem IsAllPairAngleBounded.isAdjAngleBounded {V : Type*} {grid : P2PGrid V} {θ : V → ℝ}
    (h : IsAllPairAngleBounded θ) : grid.IsAdjAngleBounded θ := fun i j _ ↦ h i j

/-- Uniform phase shifts preserve `IsAllPairAngleBounded`. -/
theorem IsAllPairAngleBounded.add_const {V : Type*} {θ : V → ℝ}
    (h : IsAllPairAngleBounded θ) (c : ℝ) : IsAllPairAngleBounded (fun i ↦ θ i + c) := by
  intro i j; simpa [add_sub_add_right_eq_sub] using h i j

/-- Constant phase angles satisfy `IsAllPairAngleBounded`. -/
theorem isAllPairAngleBounded_const {V : Type*} (c : ℝ) :
    IsAllPairAngleBounded (fun _ : V ↦ c) := fun _ _ ↦ by simpa using angleLimit_pos.le

/-- If every bus angle lies within `angleLimit / 2` of zero, all pairwise differences lie within
`angleLimit`. -/
theorem IsAllPairAngleBounded.of_abs_le_half {V : Type*} {θ : V → ℝ}
    (h : ∀ i : V, |θ i| ≤ angleLimit / 2) : IsAllPairAngleBounded θ := fun i j ↦
  calc
    |θ i - θ j| = |θ i + (-θ j)| := by ring_nf
    _ ≤ |θ i| + |-θ j| := abs_add_le _ _
    _ = |θ i| + |θ j| := by rw [abs_neg]
    _ ≤ angleLimit / 2 + angleLimit / 2 := add_le_add (h i) (h j)
    _ = angleLimit := add_halves angleLimit

/-! ### 4. Trade Adjustments, Power Balances, Objective, and Constraints -/

namespace P2PMarket

section Definitions

variable {V T : Type*}

/-- Trade-adjusted generation `g_i = g^0_i + \sum_{t \in T} x_t q_t \mathbf{1}_{\{s_t = i\}`. -/
def adjustedGen [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) (i : V) : ℝ :=
  mkt.baseGen i + ∑ t : T, if (mkt.trades t).seller = i then x t * (mkt.trades t).quantity else 0

theorem adjustedGen_def [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) (i : V) :
    mkt.adjustedGen x i = mkt.baseGen i +
      ∑ t : T, if (mkt.trades t).seller = i then x t * (mkt.trades t).quantity else 0 := rfl

@[simp, grind =]
theorem adjustedGen_apply [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) (i : V) :
    mkt.adjustedGen x i = mkt.baseGen i +
      ∑ t : T, if (mkt.trades t).seller = i then x t * (mkt.trades t).quantity else 0 := rfl

/-- Trade-adjusted load `\rho_i = \rho^0_i + \sum_{t \in T} x_t q_t \mathbf{1}_{\{d_t = i\}`. -/
def adjustedLoad [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) (i : V) : ℝ :=
  mkt.baseLoad i + ∑ t : T, if (mkt.trades t).buyer = i then x t * (mkt.trades t).quantity else 0

theorem adjustedLoad_def [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) (i : V) :
    mkt.adjustedLoad x i = mkt.baseLoad i +
      ∑ t : T, if (mkt.trades t).buyer = i then x t * (mkt.trades t).quantity else 0 := rfl

@[simp, grind =]
theorem adjustedLoad_apply [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) (i : V) :
    mkt.adjustedLoad x i = mkt.baseLoad i +
      ∑ t : T, if (mkt.trades t).buyer = i then x t * (mkt.trades t).quantity else 0 := rfl

/-- Net active power injection `g_i - \rho_i` at bus `i`. -/
def netInjection [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) (i : V) : ℝ :=
  mkt.adjustedGen x i - mkt.adjustedLoad x i

theorem netInjection_def [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) (i : V) :
    mkt.netInjection x i = mkt.adjustedGen x i - mkt.adjustedLoad x i := rfl

@[simp, grind =]
theorem netInjection_apply [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) (i : V) :
    mkt.netInjection x i = mkt.adjustedGen x i - mkt.adjustedLoad x i := rfl

/-- Non-slack net injection sum `\sum_{i \in V \setminus \{i_{\mathrm{ref}}\}} (g_i - \rho_i)`.
-/
def computedSlackPower [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.netInjection x i

theorem computedSlackPower_def [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) : mkt.computedSlackPower x =
      ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.netInjection x i := rfl

@[simp, grind =]
theorem computedSlackPower_apply [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) : mkt.computedSlackPower x =
      ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.netInjection x i := rfl

/-- Total executed P2P trade volume `\sum_{t \in T} x_t q_t`. -/
def tradeVolume [Fintype T] (mkt : P2PMarket V T) (x : T → ℝ) : ℝ :=
  ∑ t : T, x t * (mkt.trades t).quantity

theorem tradeVolume_def [Fintype T] (mkt : P2PMarket V T) (x : T → ℝ) :
    mkt.tradeVolume x = ∑ t : T, x t * (mkt.trades t).quantity := rfl

@[simp, grind =]
theorem tradeVolume_apply [Fintype T] (mkt : P2PMarket V T) (x : T → ℝ) :
    mkt.tradeVolume x = ∑ t : T, x t * (mkt.trades t).quantity := rfl

/-- Generation bounds `\underline{g}_i \le g_i \le \overline{g}_i` on non-slack buses. -/
def IsGenBounded [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) : Prop :=
  ∀ i : V, i ≠ mkt.grid.slackBus →
    mkt.genMin i ≤ mkt.adjustedGen x i ∧ mkt.adjustedGen x i ≤ mkt.genMax i

theorem isGenBounded_def [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) :
    mkt.IsGenBounded x = (∀ i : V, i ≠ mkt.grid.slackBus →
      mkt.genMin i ≤ mkt.adjustedGen x i ∧ mkt.adjustedGen x i ≤ mkt.genMax i) := rfl

@[simp, grind =]
theorem isGenBounded_iff [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) :
    mkt.IsGenBounded x ↔ ∀ i : V, i ≠ mkt.grid.slackBus →
      mkt.genMin i ≤ mkt.adjustedGen x i ∧ mkt.adjustedGen x i ≤ mkt.genMax i := Iff.rfl

/-- Load bounds `\underline{\rho}_i \le \rho_i \le \overline{\rho}_i` on non-slack buses. -/
def IsLoadBounded [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) : Prop :=
  ∀ i : V, i ≠ mkt.grid.slackBus →
    mkt.loadMin i ≤ mkt.adjustedLoad x i ∧ mkt.adjustedLoad x i ≤ mkt.loadMax i

theorem isLoadBounded_def [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) :
    mkt.IsLoadBounded x = (∀ i : V, i ≠ mkt.grid.slackBus →
      mkt.loadMin i ≤ mkt.adjustedLoad x i ∧ mkt.adjustedLoad x i ≤ mkt.loadMax i) := rfl

@[simp, grind =]
theorem isLoadBounded_iff [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (x : T → ℝ) :
    mkt.IsLoadBounded x ↔ ∀ i : V, i ≠ mkt.grid.slackBus →
      mkt.loadMin i ≤ mkt.adjustedLoad x i ∧ mkt.adjustedLoad x i ≤ mkt.loadMax i := Iff.rfl

/-- Nodal DC power balance `g_i - \rho_i = \sum_j B_{ij}(\theta_i - \theta_j)` on non-slack
buses. -/
def IsNodalBalanced [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) (θ : V → ℝ) : Prop :=
  ∀ i : V, i ≠ mkt.grid.slackBus → mkt.netInjection x i = mkt.grid.nodalDCFlow θ i

theorem isNodalBalanced_def [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) (θ : V → ℝ) : mkt.IsNodalBalanced x θ =
      (∀ i : V, i ≠ mkt.grid.slackBus → mkt.netInjection x i = mkt.grid.nodalDCFlow θ i) := rfl

@[simp, grind =]
theorem isNodalBalanced_iff [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) (θ : V → ℝ) : mkt.IsNodalBalanced x θ ↔
      ∀ i : V, i ≠ mkt.grid.slackBus → mkt.netInjection x i = mkt.grid.nodalDCFlow θ i := Iff.rfl

/-- Slack-bus reference angle, mismatch identity, and short-circuit capacity bound. -/
def IsSlackFeasible [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : Prop :=
  sched.angle mkt.grid.slackBus = 0 ∧ sched.slackPower = mkt.computedSlackPower sched.exec ∧
    |sched.slackPower| ≤ mkt.grid.slackMaxPower

theorem isSlackFeasible_def [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : mkt.IsSlackFeasible sched =
      (sched.angle mkt.grid.slackBus = 0 ∧ sched.slackPower = mkt.computedSlackPower sched.exec ∧
        |sched.slackPower| ≤ mkt.grid.slackMaxPower) := rfl

@[simp, grind =]
theorem isSlackFeasible_iff [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : mkt.IsSlackFeasible sched ↔
      (sched.angle mkt.grid.slackBus = 0 ∧ sched.slackPower = mkt.computedSlackPower sched.exec ∧
        |sched.slackPower| ≤ mkt.grid.slackMaxPower) := Iff.rfl

/-- LP-relaxed feasibility of a P2P schedule `sched` (`x_t \in [0, 1]`). -/
def IsP2PFeasible [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : Prop :=
  UnitCommitment.IsUnitBoxVec sched.exec ∧ mkt.IsGenBounded sched.exec ∧
    mkt.IsLoadBounded sched.exec ∧ mkt.IsNodalBalanced sched.exec sched.angle ∧
    mkt.grid.IsLineCapBounded sched.angle ∧ IsAllPairAngleBounded sched.angle ∧
    mkt.IsSlackFeasible sched

theorem isP2PFeasible_def [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : mkt.IsP2PFeasible sched =
      (UnitCommitment.IsUnitBoxVec sched.exec ∧ mkt.IsGenBounded sched.exec ∧
        mkt.IsLoadBounded sched.exec ∧ mkt.IsNodalBalanced sched.exec sched.angle ∧
        mkt.grid.IsLineCapBounded sched.angle ∧ IsAllPairAngleBounded sched.angle ∧
        mkt.IsSlackFeasible sched) := rfl

@[simp, grind =]
theorem isP2PFeasible_iff [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : mkt.IsP2PFeasible sched ↔
      (UnitCommitment.IsUnitBoxVec sched.exec ∧ mkt.IsGenBounded sched.exec ∧
        mkt.IsLoadBounded sched.exec ∧ mkt.IsNodalBalanced sched.exec sched.angle ∧
        mkt.grid.IsLineCapBounded sched.angle ∧ IsAllPairAngleBounded sched.angle ∧
        mkt.IsSlackFeasible sched) := Iff.rfl

/-- Unrelaxed binary feasibility of a P2P schedule `sched` (`x_t \in \{0, 1\}`). -/
def IsBinaryP2PFeasible [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : Prop :=
  UnitCommitment.IsBinaryVec sched.exec ∧ mkt.IsGenBounded sched.exec ∧
    mkt.IsLoadBounded sched.exec ∧ mkt.IsNodalBalanced sched.exec sched.angle ∧
    mkt.grid.IsLineCapBounded sched.angle ∧ IsAllPairAngleBounded sched.angle ∧
    mkt.IsSlackFeasible sched

theorem isBinaryP2PFeasible_def [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : mkt.IsBinaryP2PFeasible sched =
      (UnitCommitment.IsBinaryVec sched.exec ∧ mkt.IsGenBounded sched.exec ∧
        mkt.IsLoadBounded sched.exec ∧ mkt.IsNodalBalanced sched.exec sched.angle ∧
        mkt.grid.IsLineCapBounded sched.angle ∧ IsAllPairAngleBounded sched.angle ∧
        mkt.IsSlackFeasible sched) := rfl

@[simp, grind =]
theorem isBinaryP2PFeasible_iff [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : mkt.IsBinaryP2PFeasible sched ↔
      (UnitCommitment.IsBinaryVec sched.exec ∧ mkt.IsGenBounded sched.exec ∧
        mkt.IsLoadBounded sched.exec ∧ mkt.IsNodalBalanced sched.exec sched.angle ∧
        mkt.grid.IsLineCapBounded sched.angle ∧ IsAllPairAngleBounded sched.angle ∧
        mkt.IsSlackFeasible sched) := Iff.rfl

/-- Global optimality of `sched` for the LP-relaxed P2P market clearing problem. -/
def IsP2POptimal [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : Prop :=
  mkt.IsP2PFeasible sched ∧ ∀ sched' : P2PSchedule V T, mkt.IsP2PFeasible sched' →
    mkt.tradeVolume sched'.exec ≤ mkt.tradeVolume sched.exec

theorem isP2POptimal_def [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : mkt.IsP2POptimal sched =
      (mkt.IsP2PFeasible sched ∧ ∀ sched' : P2PSchedule V T, mkt.IsP2PFeasible sched' →
        mkt.tradeVolume sched'.exec ≤ mkt.tradeVolume sched.exec) := rfl

@[simp, grind =]
theorem isP2POptimal_iff [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : mkt.IsP2POptimal sched ↔
      (mkt.IsP2PFeasible sched ∧ ∀ sched' : P2PSchedule V T, mkt.IsP2PFeasible sched' →
        mkt.tradeVolume sched'.exec ≤ mkt.tradeVolume sched.exec) := Iff.rfl

/-- Global optimality of `sched` for the binary P2P market clearing problem. -/
def IsBinaryP2POptimal [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : Prop :=
  mkt.IsBinaryP2PFeasible sched ∧ ∀ sched' : P2PSchedule V T, mkt.IsBinaryP2PFeasible sched' →
    mkt.tradeVolume sched'.exec ≤ mkt.tradeVolume sched.exec

theorem isBinaryP2POptimal_def [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : mkt.IsBinaryP2POptimal sched =
      (mkt.IsBinaryP2PFeasible sched ∧ ∀ sched' : P2PSchedule V T, mkt.IsBinaryP2PFeasible sched' →
        mkt.tradeVolume sched'.exec ≤ mkt.tradeVolume sched.exec) := rfl

@[simp, grind =]
theorem isBinaryP2POptimal_iff [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (sched : P2PSchedule V T) : mkt.IsBinaryP2POptimal sched ↔
      (mkt.IsBinaryP2PFeasible sched ∧ ∀ sched' : P2PSchedule V T, mkt.IsBinaryP2PFeasible sched' →
        mkt.tradeVolume sched'.exec ≤ mkt.tradeVolume sched.exec) := Iff.rfl

end Definitions

/-! ### 5. Algebraic Bridges, Conservation Laws, and Slack Sign Theorems -/

section ConservationAndAlgebra

variable {V T : Type*}

private lemma sum_ite_eq_assignmentMatrix_mulVec [Fintype T] [DecidableEq V]
    (loc : T → V) (w : T → ℝ) (i : V) :
    (∑ t : T, if loc t = i then w t else 0) =
      (ElectricalNetwork.assignmentMatrix loc *ᵥ w) i := by
  simp only [Matrix.mulVec, dotProduct, ElectricalNetwork.assignmentMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma sum_ite_affine_comb [Fintype T] [DecidableEq V]
    (loc : T → V) (x₁ x₂ q : T → ℝ) (a b : ℝ) (i : V) :
    (∑ t : T, if loc t = i then (a * x₁ t + b * x₂ t) * q t else 0) =
      a * (∑ t : T, if loc t = i then x₁ t * q t else 0) +
        b * (∑ t : T, if loc t = i then x₂ t * q t else 0) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Matrix assignment representation of trade-adjusted generation using
`ElectricalNetwork.assignmentMatrix`. -/
theorem adjustedGen_eq_baseGen_add_assignmentMatrix_mulVec [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) (i : V) :
    mkt.adjustedGen x i = mkt.baseGen i +
      (ElectricalNetwork.assignmentMatrix (fun t ↦ (mkt.trades t).seller) *ᵥ
        (fun t ↦ x t * (mkt.trades t).quantity)) i := by
  rw [adjustedGen_apply, sum_ite_eq_assignmentMatrix_mulVec]

/-- Matrix assignment representation of trade-adjusted load using
`ElectricalNetwork.assignmentMatrix`. -/
theorem adjustedLoad_eq_baseLoad_add_assignmentMatrix_mulVec [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) (i : V) :
    mkt.adjustedLoad x i = mkt.baseLoad i +
      (ElectricalNetwork.assignmentMatrix (fun t ↦ (mkt.trades t).buyer) *ᵥ
        (fun t ↦ x t * (mkt.trades t).quantity)) i := by
  rw [adjustedLoad_apply, sum_ite_eq_assignmentMatrix_mulVec]

/-- Zero trade execution leaves adjusted generation equal to baseline generation. -/
theorem adjustedGen_zero [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (i : V) :
    mkt.adjustedGen 0 i = mkt.baseGen i := by simp [adjustedGen_apply]

/-- Zero trade execution leaves adjusted load equal to baseline load. -/
theorem adjustedLoad_zero [Fintype T] [DecidableEq V] (mkt : P2PMarket V T) (i : V) :
    mkt.adjustedLoad 0 i = mkt.baseLoad i := by simp [adjustedLoad_apply]

/-- Zero trade execution produces zero trade volume. -/
theorem tradeVolume_zero [Fintype T] (mkt : P2PMarket V T) : mkt.tradeVolume 0 = 0 := by
  simp [tradeVolume_apply]

/-- Total trade volume is linear in `x` (convex combination formula). -/
theorem tradeVolume_convex_comb [Fintype T] (mkt : P2PMarket V T) (x₁ x₂ : T → ℝ) (a b : ℝ) :
    mkt.tradeVolume (a • x₁ + b • x₂) = a * mkt.tradeVolume x₁ + b * mkt.tradeVolume x₂ := by
  simp only [tradeVolume_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Adjusted generation respects affine combinations (`a + b = 1`). -/
theorem adjustedGen_affine_comb [Fintype T] [DecidableEq V] (mkt : P2PMarket V T)
    {x₁ x₂ : T → ℝ} {a b : ℝ} (hab : a + b = 1) (i : V) :
    mkt.adjustedGen (a • x₁ + b • x₂) i =
      a * mkt.adjustedGen x₁ i + b * mkt.adjustedGen x₂ i := by
  have hbase : mkt.baseGen i = a * mkt.baseGen i + b * mkt.baseGen i := by
    rw [← add_mul, hab, one_mul]
  simp only [adjustedGen_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sum_ite_affine_comb (fun t ↦ (mkt.trades t).seller) x₁ x₂ (fun t ↦ (mkt.trades t).quantity)]
  linarith

/-- Adjusted load respects affine combinations (`a + b = 1`). -/
theorem adjustedLoad_affine_comb [Fintype T] [DecidableEq V] (mkt : P2PMarket V T)
    {x₁ x₂ : T → ℝ} {a b : ℝ} (hab : a + b = 1) (i : V) :
    mkt.adjustedLoad (a • x₁ + b • x₂) i =
      a * mkt.adjustedLoad x₁ i + b * mkt.adjustedLoad x₂ i := by
  have hbase : mkt.baseLoad i = a * mkt.baseLoad i + b * mkt.baseLoad i := by
    rw [← add_mul, hab, one_mul]
  simp only [adjustedLoad_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sum_ite_affine_comb (fun t ↦ (mkt.trades t).buyer) x₁ x₂ (fun t ↦ (mkt.trades t).quantity)]
  linarith

/-- Net injection respects affine combinations (`a + b = 1`). -/
theorem netInjection_affine_comb [Fintype T] [DecidableEq V] (mkt : P2PMarket V T)
    {x₁ x₂ : T → ℝ} {a b : ℝ} (hab : a + b = 1) (i : V) :
    mkt.netInjection (a • x₁ + b • x₂) i =
      a * mkt.netInjection x₁ i + b * mkt.netInjection x₂ i := by
  simp only [netInjection_apply, adjustedGen_affine_comb mkt hab, adjustedLoad_affine_comb mkt hab]
  ring

/-- Total trade-adjusted generation equals total baseline generation plus trade volume. -/
theorem sum_adjustedGen_eq [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) :
    ∑ i : V, mkt.adjustedGen x i = ∑ i : V, mkt.baseGen i + mkt.tradeVolume x := by
  simp_rw [adjustedGen_eq_baseGen_add_assignmentMatrix_mulVec]
  rw [Finset.sum_add_distrib, ElectricalNetwork.sum_assignmentMatrix_mulVec, tradeVolume_apply]

/-- Total trade-adjusted load equals total baseline load plus trade volume. -/
theorem sum_adjustedLoad_eq [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) :
    ∑ i : V, mkt.adjustedLoad x i = ∑ i : V, mkt.baseLoad i + mkt.tradeVolume x := by
  simp_rw [adjustedLoad_eq_baseLoad_add_assignmentMatrix_mulVec]
  rw [Finset.sum_add_distrib, ElectricalNetwork.sum_assignmentMatrix_mulVec, tradeVolume_apply]

/-- P2P trade cancellation: total system net injection is independent of `x`. -/
theorem sum_netInjection_eq [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) :
    ∑ i : V, mkt.netInjection x i = ∑ i : V, (mkt.baseGen i - mkt.baseLoad i) := by
  simp only [netInjection_apply]
  rw [Finset.sum_sub_distrib, sum_adjustedGen_eq, sum_adjustedLoad_eq, Finset.sum_sub_distrib]
  ring

/-- Expanding `computedSlackPower` as total non-slack generation minus total non-slack load. -/
theorem computedSlackPower_eq_sum_gen_sub_load [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) : mkt.computedSlackPower x =
      (∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.adjustedGen x i) -
        (∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.adjustedLoad x i) := by
  simp only [computedSlackPower_apply, netInjection_apply, Finset.sum_sub_distrib]

/-- Slack power mismatch respects affine combinations (`a + b = 1`). -/
theorem computedSlackPower_affine_comb [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) {x₁ x₂ : T → ℝ} {a b : ℝ} (hab : a + b = 1) :
    mkt.computedSlackPower (a • x₁ + b • x₂) =
      a * mkt.computedSlackPower x₁ + b * mkt.computedSlackPower x₂ := by
  simp only [computedSlackPower_apply]
  simp_rw [netInjection_affine_comb mkt hab, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- When no P2P trade involves the slack bus, `computedSlackPower` is independent of `x`. -/
theorem computedSlackPower_eq_base_of_internal_trades [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (hx : ∀ t : T, (mkt.trades t).seller ≠ mkt.grid.slackBus ∧
      (mkt.trades t).buyer ≠ mkt.grid.slackBus) (x : T → ℝ) :
    mkt.computedSlackPower x =
      ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, (mkt.baseGen i - mkt.baseLoad i) := by
  have hsum : ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.netInjection x i =
      (∑ i : V, mkt.netInjection x i) - mkt.netInjection x mkt.grid.slackBus := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ mkt.grid.slackBus)]; ring
  have hbase : ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, (mkt.baseGen i - mkt.baseLoad i) =
      (∑ i : V, (mkt.baseGen i - mkt.baseLoad i)) -
        (mkt.baseGen mkt.grid.slackBus - mkt.baseLoad mkt.grid.slackBus) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ mkt.baseGen i - mkt.baseLoad i)
      (Finset.mem_univ mkt.grid.slackBus)]; ring
  have hslack : mkt.netInjection x mkt.grid.slackBus =
      mkt.baseGen mkt.grid.slackBus - mkt.baseLoad mkt.grid.slackBus := by
    simp [netInjection_apply, adjustedGen_apply, adjustedLoad_apply,
      fun t ↦ (hx t).1, fun t ↦ (hx t).2]
  rw [computedSlackPower_apply, hsum, sum_netInjection_eq, hslack, hbase]

/-- Under nodal DC balance at all non-slack buses, `computedSlackPower x` equals the negative
outgoing nodal DC flow at the slack bus (power entering the slack bus from the network). -/
theorem computedSlackPower_eq_nodalDCFlow [Fintype V] [Fintype T] [DecidableEq V]
    {mkt : P2PMarket V T} {x : T → ℝ} {θ : V → ℝ} (hbal : mkt.IsNodalBalanced x θ) :
    mkt.computedSlackPower x = -mkt.grid.nodalDCFlow θ mkt.grid.slackBus ∧
      mkt.computedSlackPower x =
        ∑ j : V, mkt.grid.susceptance mkt.grid.slackBus j * (θ j - θ mkt.grid.slackBus) := by
  have hcons := mkt.grid.sum_nodalDCFlow_eq_zero θ
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ mkt.grid.slackBus)] at hcons
  have hsub : ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.grid.nodalDCFlow θ i =
      mkt.computedSlackPower x :=
    Finset.sum_congr rfl fun i hi ↦ (hbal i (Finset.mem_erase.mp hi).1).symm
  have hneg : mkt.computedSlackPower x = -mkt.grid.nodalDCFlow θ mkt.grid.slackBus := by linarith
  refine ⟨hneg, ?_⟩
  rw [hneg, P2PGrid.nodalDCFlow_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact sign characterization: `0 < P_{i_{\mathrm{ref}}}` iff total non-slack generation
strictly exceeds total non-slack load. -/
theorem computedSlackPower_pos_iff [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) : 0 < mkt.computedSlackPower x ↔
      ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.adjustedLoad x i <
        ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.adjustedGen x i := by
  rw [computedSlackPower_eq_sum_gen_sub_load, sub_pos]

/-- Exact sign characterization: `P_{i_{\mathrm{ref}}} < 0` iff total non-slack load strictly
exceeds total non-slack generation. -/
theorem computedSlackPower_neg_iff [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (x : T → ℝ) : mkt.computedSlackPower x < 0 ↔
      ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.adjustedGen x i <
        ∑ i ∈ Finset.univ.erase mkt.grid.slackBus, mkt.adjustedLoad x i := by
  rw [computedSlackPower_eq_sum_gen_sub_load, sub_neg]

/-- Slack bus injection balance: the slack bus injects positive power into the grid iff
`sched.slackPower < 0`, and absorbs positive power from the grid iff `0 < sched.slackPower`. -/
theorem slack_injection_balance [Fintype V] [Fintype T] [DecidableEq V]
    {mkt : P2PMarket V T} {sched : P2PSchedule V T}
    (hbal : mkt.IsNodalBalanced sched.exec sched.angle) (hsf : mkt.IsSlackFeasible sched) :
    mkt.grid.nodalDCFlow sched.angle mkt.grid.slackBus = -sched.slackPower ∧
      (0 < mkt.grid.nodalDCFlow sched.angle mkt.grid.slackBus ↔ sched.slackPower < 0) ∧
      (mkt.grid.nodalDCFlow sched.angle mkt.grid.slackBus < 0 ↔ 0 < sched.slackPower) := by
  have heq : mkt.grid.nodalDCFlow sched.angle mkt.grid.slackBus = -sched.slackPower := by
    linarith [(computedSlackPower_eq_nodalDCFlow hbal).1, hsf.2.1]
  refine ⟨heq, ?_, ?_⟩ <;> (rw [heq]; constructor <;> intro h <;> linarith)

/-- Under nodal DC balance on `P2PGrid.ofBranches` with nonsingular slack-reduced susceptance
matrix, both slack-grounded phase angles and directed branch flows are recovered via
`ElectricalNetwork.slackLiftMatrix` and `ElectricalNetwork.slackReducedPTDF`. -/
theorem lineSusceptanceMatrix_eq_slackReducedPTDF_of_isNodalBalanced
    {V E T : Type*} [Fintype V] [Fintype E] [Fintype T] [DecidableEq V] [DecidableEq E]
    (mkt : P2PMarket V T) (fromNode toNode : E → V) (b : E → ℝ)
    (hgrid : mkt.grid = P2PGrid.ofBranches fromNode toNode b mkt.grid.lineCap mkt.grid.slackBus
      mkt.grid.slackMaxPower)
    (hdet : IsUnit (ElectricalNetwork.slackReducedMatrix
      (ElectricalNetwork.busSusceptanceMatrix fromNode toNode b) mkt.grid.slackBus).det)
    {x : T → ℝ} {θ : V → ℝ} (hbal : mkt.IsNodalBalanced x θ)
    (hground : θ mkt.grid.slackBus = 0) :
    θ = ElectricalNetwork.slackLiftMatrix mkt.grid.slackBus
        (ElectricalNetwork.slackReducedMatrix
          (ElectricalNetwork.busSusceptanceMatrix fromNode toNode b) mkt.grid.slackBus)⁻¹ *ᵥ
        Function.update (mkt.netInjection x) mkt.grid.slackBus (-mkt.computedSlackPower x) ∧
      ElectricalNetwork.lineSusceptanceMatrix fromNode toNode b *ᵥ θ =
        ElectricalNetwork.slackReducedPTDF fromNode toNode b mkt.grid.slackBus *ᵥ
          mkt.netInjection x := by
  have hBθ : ElectricalNetwork.busSusceptanceMatrix fromNode toNode b *ᵥ θ =
      Function.update (mkt.netInjection x) mkt.grid.slackBus (-mkt.computedSlackPower x) := by
    ext i
    rw [busSusceptanceMatrix_mulVec_eq_sum_susceptance fromNode toNode b mkt.grid.lineCap
      mkt.grid.slackBus mkt.grid.slackMaxPower θ i, ← hgrid]
    by_cases hi : i = mkt.grid.slackBus
    · subst hi; rw [Function.update_self]; linarith [(computedSlackPower_eq_nodalDCFlow hbal).1]
    · rw [Function.update_of_ne hi, hbal i hi]
  have hθ_rec := ElectricalNetwork.slackLiftMatrix_inv_mulVec_busSusceptanceMatrix hdet θ
  rw [show (fun n ↦ θ n - θ mkt.grid.slackBus) = θ from funext fun n ↦ by simp [hground],
    hBθ] at hθ_rec
  refine ⟨hθ_rec.symm, ?_⟩
  rw [← ElectricalNetwork.slackReducedPTDF_mulVec_busSusceptanceMatrix hdet θ, hBθ]
  ext l; simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v = mkt.grid.slackBus
  · subst hv; simp [ElectricalNetwork.slackReducedPTDF_col_slack]
  · simp [Function.update_of_ne hv]

end ConservationAndAlgebra

/-! ### 6. LP Relaxation, Convexity, and Binary Optimality Bounds -/

section Optimization

variable {V T : Type*}

/-- Every binary feasible P2P schedule is LP-feasible. -/
theorem IsBinaryP2PFeasible.isP2PFeasible [Fintype V] [Fintype T] [DecidableEq V]
    {mkt : P2PMarket V T} {sched : P2PSchedule V T} (h : mkt.IsBinaryP2PFeasible sched) :
    mkt.IsP2PFeasible sched :=
  ⟨h.1.isUnitBoxVec, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

private lemma abs_convex_le {a b u v m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : |u| ≤ m) (hv : |v| ≤ m) : |a * u + b * v| ≤ m := by
  calc
    |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
    _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * m + b * m :=
      add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = m := by rw [← add_mul, hab, one_mul]

/-- Convexity of the LP-relaxed feasible region `{sched | mkt.IsP2PFeasible sched}`. -/
theorem isP2PFeasible_convex_comb [Fintype V] [Fintype T] [DecidableEq V]
    {mkt : P2PMarket V T} {s₁ s₂ : P2PSchedule V T}
    (hs₁ : mkt.IsP2PFeasible s₁) (hs₂ : mkt.IsP2PFeasible s₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    mkt.IsP2PFeasible
      { exec := a • s₁.exec + b • s₂.exec
        angle := a • s₁.angle + b • s₂.angle
        slackPower := a * s₁.slackPower + b * s₂.slackPower } := by
  refine ⟨UnitCommitment.convex_isUnitBoxVec hs₁.1 hs₂.1 ha hb hab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [adjustedGen_affine_comb mkt hab]
    exact convex_Icc (mkt.genMin i) (mkt.genMax i) (hs₁.2.1 i hi) (hs₂.2.1 i hi) ha hb hab
  · intro i hi; rw [adjustedLoad_affine_comb mkt hab]
    exact convex_Icc (mkt.loadMin i) (mkt.loadMax i) (hs₁.2.2.1 i hi) (hs₂.2.2.1 i hi) ha hb hab
  · intro i hi
    rw [netInjection_affine_comb mkt hab,
      show a • s₁.angle + b • s₂.angle = (fun k ↦ a * s₁.angle k) + (fun k ↦ b * s₂.angle k)
        from rfl,
      P2PGrid.nodalDCFlow_add, P2PGrid.nodalDCFlow_smul, P2PGrid.nodalDCFlow_smul,
      hs₁.2.2.2.1 i hi, hs₂.2.2.2.1 i hi]
  · intro i j
    rw [show mkt.grid.lineFlow (a • s₁.angle + b • s₂.angle) i j =
        a * mkt.grid.lineFlow s₁.angle i j + b * mkt.grid.lineFlow s₂.angle i j from by
      simp only [P2PGrid.lineFlow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
    exact abs_convex_le ha hb hab (hs₁.2.2.2.2.1 i j) (hs₂.2.2.2.2.1 i j)
  · intro i j
    rw [show (a • s₁.angle + b • s₂.angle) i - (a • s₁.angle + b • s₂.angle) j =
        a * (s₁.angle i - s₁.angle j) + b * (s₂.angle i - s₂.angle j) from by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
    exact abs_convex_le ha hb hab (hs₁.2.2.2.2.2.1 i j) (hs₂.2.2.2.2.2.1 i j)
  · refine ⟨by simp [hs₁.2.2.2.2.2.2.1, hs₂.2.2.2.2.2.2.1], ?_,
      abs_convex_le ha hb hab hs₁.2.2.2.2.2.2.2.2 hs₂.2.2.2.2.2.2.2.2⟩
    simp only [computedSlackPower_affine_comb mkt hab, hs₁.2.2.2.2.2.2.2.1, hs₂.2.2.2.2.2.2.2.1]

/-- Any binary feasible schedule has trade volume bounded above by an LP-optimal schedule. -/
theorem binary_tradeVolume_le_lp_optimal [Fintype V] [Fintype T] [DecidableEq V]
    {mkt : P2PMarket V T} {schedRel sched : P2PSchedule V T}
    (hopt : mkt.IsP2POptimal schedRel) (hbin : mkt.IsBinaryP2PFeasible sched) :
    mkt.tradeVolume sched.exec ≤ mkt.tradeVolume schedRel.exec :=
  hopt.2 sched hbin.isP2PFeasible

/-- If an LP-optimal schedule is binary, it is globally optimal for the binary problem. -/
theorem isBinaryP2POptimal_of_isP2POptimal [Fintype V] [Fintype T] [DecidableEq V]
    {mkt : P2PMarket V T} {schedRel : P2PSchedule V T}
    (hopt : mkt.IsP2POptimal schedRel) (hbin : UnitCommitment.IsBinaryVec schedRel.exec) :
    mkt.IsBinaryP2POptimal schedRel :=
  ⟨⟨hbin, hopt.1.2.1, hopt.1.2.2.1, hopt.1.2.2.2.1, hopt.1.2.2.2.2.1,
    hopt.1.2.2.2.2.2.1, hopt.1.2.2.2.2.2.2⟩,
   fun sched' hs' ↦ hopt.2 sched' hs'.isP2PFeasible⟩

/-- Every nonempty binary feasible P2P market admits a globally optimal binary schedule. -/
theorem exists_isBinaryP2POptimal_of_nonempty [Fintype V] [Fintype T] [DecidableEq V]
    (mkt : P2PMarket V T) (hne : ∃ sched₀ : P2PSchedule V T, mkt.IsBinaryP2PFeasible sched₀) :
    ∃ schedStar : P2PSchedule V T, mkt.IsBinaryP2POptimal schedStar := by
  classical
  let feasibleExec : Set (T → ℝ) := {x | ∃ θ P_ref, mkt.IsBinaryP2PFeasible ⟨x, θ, P_ref⟩}
  have hfin : feasibleExec.Finite :=
    UnitCommitment.finite_isBinaryVec.subset fun x ⟨_, _, hfeas⟩ ↦ hfeas.1
  obtain ⟨sched₀, hsched₀⟩ := hne
  obtain ⟨xStar, hxStar, hmax⟩ := Finset.exists_max_image hfin.toFinset mkt.tradeVolume
    (hfin.toFinset_nonempty.mpr ⟨sched₀.exec, sched₀.angle, sched₀.slackPower, hsched₀⟩)
  obtain ⟨θStar, P_refStar, hfeasStar⟩ := hfin.mem_toFinset.mp hxStar
  exact ⟨⟨xStar, θStar, P_refStar⟩, hfeasStar, fun sched' hs' ↦
    hmax sched'.exec (hfin.mem_toFinset.mpr ⟨sched'.angle, sched'.slackPower, hs'⟩)⟩

/-- Upper bound on trade volume for any execution vector `x \in [0, 1]^T`. -/
theorem tradeVolume_le_sum_max_zero [Fintype T] (mkt : P2PMarket V T)
    {x : T → ℝ} (hx : UnitCommitment.IsUnitBoxVec x) :
    mkt.tradeVolume x ≤ ∑ t : T, max (mkt.trades t).quantity 0 := by
  rw [tradeVolume_apply]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  calc
    x t * (mkt.trades t).quantity ≤ x t * max (mkt.trades t).quantity 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (hx t).1
    _ ≤ 1 * max (mkt.trades t).quantity 0 :=
      mul_le_mul_of_nonneg_right (hx t).2 (le_max_right _ _)
    _ = max (mkt.trades t).quantity 0 := one_mul _

/-- When all trade quantities are nonnegative, `tradeVolume` over `[0, 1]^T` is bounded above by
total proposed trade quantity. -/
theorem tradeVolume_le_sum_quantity [Fintype T] (mkt : P2PMarket V T)
    {x : T → ℝ} (hx : UnitCommitment.IsUnitBoxVec x) (hq : ∀ t : T, 0 ≤ (mkt.trades t).quantity) :
    mkt.tradeVolume x ≤ ∑ t : T, (mkt.trades t).quantity :=
  (mkt.tradeVolume_le_sum_max_zero hx).trans_eq <| Finset.sum_congr rfl fun t _ ↦ max_eq_left (hq t)

end Optimization

end P2PMarket

/-! ### 7. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Two-bus DC grid (`0` slack, `1` prosumer) with susceptance `10`, line capacity `5`, and
slack limit `5`, built via `P2PGrid.ofBranches`. -/
noncomputable def twoBusGrid : P2PGrid (Fin 2) :=
  P2PGrid.ofBranches (fun _ : Fin 1 ↦ (1 : Fin 2)) (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (10 : ℝ))
    (fun _ _ ↦ 5) 0 5

/-- Two-bus P2P market with one proposed trade of quantity `2` from bus `1` to slack bus `0`. -/
noncomputable def twoBusMarket : P2PMarket (Fin 2) (Fin 1) where
  grid := twoBusGrid
  trades := fun _ ↦ ⟨1, 0, 2⟩
  baseGen := fun _ ↦ 0
  baseLoad := fun _ ↦ 0
  genMin := fun _ ↦ 0
  genMax := fun _ ↦ 3
  loadMin := fun _ ↦ 0
  loadMax := fun _ ↦ 1

/-- Optimal binary and LP-relaxed schedule for `twoBusMarket` executing the full trade. -/
noncomputable def twoBusOptSchedule : P2PSchedule (Fin 2) (Fin 1) where
  exec := fun _ ↦ 1
  angle := ![0, 1 / 5]
  slackPower := 2

private lemma twoBusGrid_susceptance (i j : Fin 2) :
    twoBusGrid.susceptance i j = if i = j then 0 else 10 := by
  fin_cases i <;> fin_cases j <;> simp [twoBusGrid, P2PGrid.ofBranches_susceptance_eq_sum]

private lemma twoBusGrid_lineCap_and_angle (θ : Fin 2 → ℝ) (h0 : θ 0 = 0)
    (h1 : θ 1 = 1 / 5 ∨ θ 1 = -1 / 5) :
    twoBusGrid.IsLineCapBounded θ ∧ IsAllPairAngleBounded θ := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [P2PGrid.lineFlow_apply, twoBusGrid_susceptance] <;>
      simp only [twoBusGrid, P2PGrid.ofBranches_lineCap] <;>
      rcases h1 with h1 | h1 <;> simp [h0, h1] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> rcases h1 with h1 | h1 <;>
      simp [h0, h1, angleLimit_def] <;> linarith [Real.pi_gt_three]

/-- Concrete non-vacuity and optimality witness: `twoBusOptSchedule` is globally optimal for both
the LP-relaxed and binary P2P formulations on `twoBusMarket`, with `P_{i_{\mathrm{ref}}} = 2 > 0`
and the slack bus absorbing power (`nodalDCFlow < 0`). -/
theorem twoBusMarket_optimal_witness :
    twoBusMarket.IsBinaryP2POptimal twoBusOptSchedule ∧
      twoBusMarket.IsP2POptimal twoBusOptSchedule ∧
      twoBusOptSchedule.slackPower = 2 ∧
      twoBusGrid.nodalDCFlow twoBusOptSchedule.angle 0 = -2 := by
  have ⟨hcap, hang⟩ := twoBusGrid_lineCap_and_angle twoBusOptSchedule.angle
    (by simp [twoBusOptSchedule]) (Or.inl (by simp [twoBusOptSchedule]))
  have hbal : twoBusMarket.IsNodalBalanced twoBusOptSchedule.exec twoBusOptSchedule.angle := by
    intro i hi; fin_cases i
    · exact absurd rfl hi
    · simp [twoBusMarket, twoBusOptSchedule, P2PMarket.netInjection_apply,
        P2PGrid.nodalDCFlow_apply, Fin.sum_univ_two, twoBusGrid_susceptance]; norm_num
  have hslack : twoBusMarket.IsSlackFeasible twoBusOptSchedule := by
    have huniv : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    refine ⟨by simp [twoBusMarket, twoBusOptSchedule, twoBusGrid], ?_,
      by simp [twoBusMarket, twoBusOptSchedule, twoBusGrid]; norm_num⟩
    simp [P2PMarket.computedSlackPower_apply, twoBusMarket, twoBusOptSchedule, twoBusGrid, huniv,
      P2PMarket.netInjection_apply]
  have hbin : twoBusMarket.IsBinaryP2PFeasible twoBusOptSchedule := by
    refine ⟨fun _ ↦ Or.inr rfl, ?_, ?_, hbal, hcap, hang, hslack⟩
    · intro i hi; fin_cases i
      · exact absurd rfl hi
      · simp [twoBusMarket, twoBusOptSchedule]; norm_num
    · intro i hi; fin_cases i
      · exact absurd rfl hi
      · simp [twoBusMarket, twoBusOptSchedule]
  have hopt_lp : twoBusMarket.IsP2POptimal twoBusOptSchedule := by
    refine ⟨hbin.isP2PFeasible, fun sched' hs' ↦ ?_⟩
    simpa [P2PMarket.tradeVolume_apply, twoBusMarket, twoBusOptSchedule] using
      twoBusMarket.tradeVolume_le_sum_quantity hs'.1 (fun _ ↦ by simp [twoBusMarket])
  have hdc0 : twoBusGrid.nodalDCFlow twoBusOptSchedule.angle 0 = -2 := by
    simp [P2PGrid.nodalDCFlow_apply, Fin.sum_univ_two, twoBusGrid_susceptance, twoBusOptSchedule]
    norm_num
  exact ⟨P2PMarket.isBinaryP2POptimal_of_isP2POptimal hopt_lp hbin.1, hopt_lp, rfl, hdc0⟩

/-- Two-bus deficit market (`baseLoad 1 = 2`, no trades) demonstrating negative slack power
`P_{i_{\mathrm{ref}}} = -2` when non-slack load exceeds non-slack generation. -/
noncomputable def twoBusDeficitMarket : P2PMarket (Fin 2) Empty where
  grid := twoBusGrid
  trades := Empty.elim
  baseGen := fun _ ↦ 0
  baseLoad := ![0, 2]
  genMin := fun _ ↦ 0
  genMax := fun _ ↦ 3
  loadMin := fun _ ↦ 0
  loadMax := fun _ ↦ 3

/-- Feasible schedule for `twoBusDeficitMarket` where the slack bus supplies `+2` into the grid
while `P_{i_{\mathrm{ref}}} = -2 < 0`. -/
noncomputable def twoBusDeficitSchedule : P2PSchedule (Fin 2) Empty where
  exec := Empty.elim
  angle := ![0, -1 / 5]
  slackPower := -2

/-- Concrete deficit-slack witness verifying feasibility of `twoBusDeficitSchedule` with
`P_{i_{\mathrm{ref}}} = -2 < 0` and positive injection `nodalDCFlow θ 0 = 2 > 0` from the slack
bus into the network. -/
theorem twoBusDeficitMarket_witness :
    twoBusDeficitMarket.IsP2PFeasible twoBusDeficitSchedule ∧
      twoBusDeficitSchedule.slackPower = -2 ∧
      twoBusDeficitMarket.adjustedGen twoBusDeficitSchedule.exec 1 <
        twoBusDeficitMarket.adjustedLoad twoBusDeficitSchedule.exec 1 ∧
      twoBusGrid.nodalDCFlow twoBusDeficitSchedule.angle 0 = 2 := by
  have ⟨hcap, hang⟩ := twoBusGrid_lineCap_and_angle twoBusDeficitSchedule.angle
    (by simp [twoBusDeficitSchedule]) (Or.inr (by simp [twoBusDeficitSchedule]))
  have hbal : twoBusDeficitMarket.IsNodalBalanced
      twoBusDeficitSchedule.exec twoBusDeficitSchedule.angle := by
    intro i hi; fin_cases i
    · exact absurd rfl hi
    · simp [twoBusDeficitMarket, twoBusDeficitSchedule, P2PMarket.netInjection_apply,
        P2PGrid.nodalDCFlow_apply, Fin.sum_univ_two, twoBusGrid_susceptance]; norm_num
  have hslack : twoBusDeficitMarket.IsSlackFeasible twoBusDeficitSchedule := by
    have huniv : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    refine ⟨by simp [twoBusDeficitMarket, twoBusDeficitSchedule, twoBusGrid], ?_,
      by simp [twoBusDeficitMarket, twoBusDeficitSchedule, twoBusGrid]; norm_num⟩
    simp [P2PMarket.computedSlackPower_apply, twoBusDeficitMarket, twoBusDeficitSchedule,
      twoBusGrid, huniv, P2PMarket.netInjection_apply]
  have hfeas : twoBusDeficitMarket.IsP2PFeasible twoBusDeficitSchedule := by
    refine ⟨fun t ↦ Empty.elim t, ?_, ?_, hbal, hcap, hang, hslack⟩
    · intro i hi; fin_cases i
      · exact absurd rfl hi
      · simp [twoBusDeficitMarket, twoBusDeficitSchedule]
    · intro i hi; fin_cases i
      · exact absurd rfl hi
      · simp [twoBusDeficitMarket, twoBusDeficitSchedule]; norm_num
  have hlt : twoBusDeficitMarket.adjustedGen twoBusDeficitSchedule.exec 1 <
      twoBusDeficitMarket.adjustedLoad twoBusDeficitSchedule.exec 1 := by
    simp [twoBusDeficitMarket, twoBusDeficitSchedule]
  have hdc0 : twoBusGrid.nodalDCFlow twoBusDeficitSchedule.angle 0 = 2 := by
    simp [P2PGrid.nodalDCFlow_apply, Fin.sum_univ_two, twoBusGrid_susceptance,
      twoBusDeficitSchedule]
    norm_num
  exact ⟨hfeas, rfl, hlt, hdc0⟩

/-- Three-bus path graph (`0 — 1 — 2`) constructed via `P2PGrid.ofBranches`. -/
noncomputable def threeBusPathGrid : P2PGrid (Fin 3) :=
  P2PGrid.ofBranches (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) (fun _ ↦ 1)
    (fun _ _ ↦ 10) 0 10

/-- Separation witness on `threeBusPathGrid`: adjacent phase differences can satisfy
`|\theta_i - \theta_j| \le \pi / 6` while the non-adjacent pair `(0, 2)` violates
`IsAllPairAngleBounded`. -/
theorem threeBusPathGrid_adjAngle_not_allPairAngle :
    let θ : Fin 3 → ℝ := ![0, Real.pi / 6, Real.pi / 3]
    threeBusPathGrid.IsAdjAngleBounded θ ∧ ¬ IsAllPairAngleBounded θ := by
  intro θ
  have hadj : threeBusPathGrid.IsAdjAngleBounded θ := by
    intro i j ⟨_, l, hl⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp at hl
    all_goals
      rw [abs_le]
      constructor <;> simp [θ, angleLimit_def] <;> linarith [Real.pi_pos]
  refine ⟨hadj, fun hall ↦ ?_⟩
  have h02 := hall 0 2
  rw [angleLimit_def] at h02
  have hval : |θ 0 - θ 2| = Real.pi / 3 := by
    simp only [θ, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, zero_sub, abs_neg]
    exact abs_of_pos (div_pos Real.pi_pos (by norm_num))
  rw [hval] at h02
  linarith [Real.pi_pos]

end Witnesses

end Papers.arxiv_2407_21403
