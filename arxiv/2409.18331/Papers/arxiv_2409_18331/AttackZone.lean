module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Mohammadreza Iranpour and Mohammad Rasoul Narimani, "Designing Sparse AC False Data Injection
   Attack", arXiv:2409.18331 (2024-09-26), https://arxiv.org/abs/2409.18331v1. Original paper
   copyright (c) 2024 Mohammadreza Iranpour and Mohammad Rasoul Narimani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   constraints, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Optimization.Nonconvex.PolarPowerFlow
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Attack-Zone Topology, Boundary Invariance, and Post-Attack Injection Updates

Topological structure, boundary-locking invariance properties, zonal power-balance identities, and
post-attack nodal power-injection update equations for alternating-current false data injection
(AC FDI) attacks on $\Pi$-circuit electrical networks:

1. **Undirected grid graph and attack-zone decomposition**: `gridGraph` associates an undirected
   `SimpleGraph Bus` to any `PiCircuitGrid Bus Branch`, and `AttackZone` packages the attack-zone
   bus set $\mathcal{B}_A$, fixed boundary bus set $\partial \mathcal{B}_A$, internal zero-injection
   bus set $\mathcal{B}_{A,0}$, and internal attack-zone branch set $\mathcal{L}_A$, together with
   interior buses $\mathcal{B}_A \setminus \partial \mathcal{B}_A$, non-zero injection buses
   $\mathcal{B}_A \setminus \mathcal{B}_{A,0}$, contiguity `AttackZone.IsContiguous`, and
   topological boundary separation `AttackZone.IsWellFormed`.
2. **Exterior/boundary state locking, normal-area invariance, and tie-line equivalence**: when
   states outside `zone.interiorBuses` remain fixed (`IsOutsideInteriorFixed`), all branches outside
   `zone.zoneBranches` retain identical active and reactive flows in both directions, all buses
   outside `zone.zoneBuses` retain identical nodal active, reactive, and complex injections, and
   inter-regional tie-line transfers (`interRegionalActiveTransfer`,
   `interRegionalReactiveTransfer`) remain invariant.
3. **Zonal active-power balance and lossless sum conservation**: combining tie-line transfer
   invariance with the $\Pi$-circuit zonal cut-flow decomposition proves that the post-attack minus
   pre-attack sum of nodal active injections across `zone.zoneBuses` equals the change in interior
   shunt dissipation plus internal branch Ohmic losses (`sum_zoneBuses_nodalActiveInj_sub`),
   vanishing when `gShunt = 0` on `zone.interiorBuses` and `g = 0` on `zone.zoneBranches`
   (`sum_zoneBuses_nodalActiveInj_eq_of_lossless`).
4. **Post-attack non-zero injection update formulas and shunt characterization**: defines incident
   zonal branch-flow increments (`zoneBranchActiveDelta`, `zoneBranchReactiveDelta`), literal
   branch-delta updates (`literalPostAttackActiveInj`, `literalPostAttackReactiveInj`), and
   shunt-complete updates (`repairedPostAttackActiveInj`, `repairedPostAttackReactiveInj`), proves
   unconditional AC exactness of the shunt-complete formulas, characterizes coincidence of the
   literal formulas via `gShunt m * (vTilde m ^ 2 - vFix m ^ 2) = 0` and
   `bShunt m * (vTilde m ^ 2 - vFix m ^ 2) = 0`, and provides concrete passive $\Pi$-circuit
   counterexample and zero-injection witnesses satisfying all standing operational assumptions.

## Main declarations

- `Papers.arxiv_2409_18331.gridGraph`, `Papers.arxiv_2409_18331.AttackZone`,
  `Papers.arxiv_2409_18331.AttackZone.interiorBuses`,
  `Papers.arxiv_2409_18331.AttackZone.nonZeroInjBuses`,
  `Papers.arxiv_2409_18331.AttackZone.IsContiguous`,
  `Papers.arxiv_2409_18331.AttackZone.IsWellFormed`.
- `Papers.arxiv_2409_18331.IsOutsideInteriorFixed`,
  `Papers.arxiv_2409_18331.branchActiveFrom_eq_of_notMem_zoneBranches`,
  `Papers.arxiv_2409_18331.branchActiveTo_eq_of_notMem_zoneBranches`,
  `Papers.arxiv_2409_18331.branchReactiveFrom_eq_of_notMem_zoneBranches`,
  `Papers.arxiv_2409_18331.branchReactiveTo_eq_of_notMem_zoneBranches`,
  `Papers.arxiv_2409_18331.nodalActiveInj_eq_outside_zone`,
  `Papers.arxiv_2409_18331.nodalReactiveInj_eq_outside_zone`,
  `Papers.arxiv_2409_18331.interRegionalActiveTransfer`,
  `Papers.arxiv_2409_18331.interRegionalReactiveTransfer`,
  `Papers.arxiv_2409_18331.interRegionalActiveTransfer_eq`,
  `Papers.arxiv_2409_18331.interRegionalReactiveTransfer_eq`,
  `Papers.arxiv_2409_18331.sum_zoneBuses_nodalActiveInj_sub`,
  `Papers.arxiv_2409_18331.sum_zoneBuses_nodalActiveInj_eq_of_lossless`.
- `Papers.arxiv_2409_18331.zoneBranchActiveDelta`,
  `Papers.arxiv_2409_18331.zoneBranchReactiveDelta`,
  `Papers.arxiv_2409_18331.literalPostAttackActiveInj`,
  `Papers.arxiv_2409_18331.literalPostAttackReactiveInj`,
  `Papers.arxiv_2409_18331.repairedPostAttackActiveInj`,
  `Papers.arxiv_2409_18331.repairedPostAttackReactiveInj`,
  `Papers.arxiv_2409_18331.repairedPostAttackActiveInj_eq_nodalActiveInj`,
  `Papers.arxiv_2409_18331.repairedPostAttackReactiveInj_eq_nodalReactiveInj`,
  `Papers.arxiv_2409_18331.literalPostAttackActiveInj_eq_nodalActiveInj_iff`,
  `Papers.arxiv_2409_18331.literalPostAttackReactiveInj_eq_nodalReactiveInj_iff`.
- `Papers.arxiv_2409_18331.shuntCounterexampleGrid`,
  `Papers.arxiv_2409_18331.shuntCounterexampleZone`,
  `Papers.arxiv_2409_18331.erratum3_literal_eq3_shunt_counterexample`,
  `Papers.arxiv_2409_18331.sum_zoneBuses_nodalActiveInj_ne_on_shuntCounterexample`,
  `Papers.arxiv_2409_18331.zeroInjBenchmarkGrid`,
  `Papers.arxiv_2409_18331.zeroInjBenchmarkZone`,
  `Papers.arxiv_2409_18331.zeroInjBenchmark_witness`.

## Source correspondence

Anchored to Mohammadreza Iranpour and Mohammad Rasoul Narimani, *"Designing Sparse AC False Data
Injection Attack"*, `arXiv:2409.18331` (`main.tex`):
- Section II (`\label{sec:AC design}`, line 175) and Section III (`\label{sec:sparse AC design}`,
  lines 189–190): contiguous attack zone $\mathcal{B}_A$, boundary buses $\partial \mathcal{B}_A$,
  zero-injection buses $\mathcal{B}_{A,0}$, attack-zone lines $\mathcal{L}_A$, boundary/exterior
  state locking, normal-area invariance, inter-regional power transfer equivalence, and zonal active
  power balance (`gridGraph`, `AttackZone`, `AttackZone.IsContiguous`, `AttackZone.IsWellFormed`,
  `IsOutsideInteriorFixed`, `interRegionalActiveTransfer_eq`, `interRegionalReactiveTransfer_eq`,
  `sum_zoneBuses_nodalActiveInj_sub`, `sum_zoneBuses_nodalActiveInj_eq_of_lossless`).
- Section III, Eq. (3a)–(3b) (`\label{eq:non_zero_injection}`, lines 260–267): post-attack active
  and reactive nodal power-injection update for non-zero injection buses inside $\mathcal{B}_A$
  (`zoneBranchActiveDelta`, `zoneBranchReactiveDelta`, `literalPostAttackActiveInj`,
  `literalPostAttackReactiveInj`, `repairedPostAttackActiveInj`, `repairedPostAttackReactiveInj`,
  `repairedPostAttackActiveInj_eq_nodalActiveInj`,
  `repairedPostAttackReactiveInj_eq_nodalReactiveInj`,
  `literalPostAttackActiveInj_eq_nodalActiveInj_iff`,
  `literalPostAttackReactiveInj_eq_nodalReactiveInj_iff`,
  `erratum3_literal_eq3_shunt_counterexample`).
- Section IV (`\label{sec:results}`, line 308): invariance of nodal active and reactive power
  injection measurements outside $\mathcal{B}_A$ and preservation of zero-injection buses inside
  $\mathcal{B}_A$ (`nodalActiveInj_eq_outside_zone`, `nodalReactiveInj_eq_outside_zone`,
  `zeroInjBenchmark_witness`).

## Formalization Notes

1. **Nodal shunt admittance increment in Eq. (3a)–(3b) (`\label{eq:non_zero_injection}`, lines
   260–267)**: Eq. (2e)–(2f) (`\label{eq:active_injection}`, lines
   218–220) include nodal shunt terms $g_{\mathrm{sh},i} \tilde{V}_i^2$ and
   $-b_{\mathrm{sh},i} \tilde{V}_i^2$, whereas Eq. (3a)–(3b) omit
   $g_{\mathrm{sh},m}(\tilde{V}_m^2 - V_{m,\mathrm{fix}}^2)$ and
   $-b_{\mathrm{sh},m}(\tilde{V}_m^2 - V_{m,\mathrm{fix}}^2)$. At an interior bus with nonzero
   nodal shunt and altered voltage magnitude (such as shunt-capacitor bus 25 of IEEE 57-bus in
   Tables I and II), literal Eq. (3b) diverges from the exact AC nodal reactive injection
   (`erratum3_literal_eq3_shunt_counterexample`), while `repairedPostAttackActiveInj` and
   `repairedPostAttackReactiveInj` satisfy exact AC balance unconditionally.
2. **Zonal active-power sum conservation vs. internal Ohmic losses (Section II, line 175)**: under
   fixed exterior and boundary states, tie-line transfers remain invariant
   (`interRegionalActiveTransfer_eq`), so the change in $\sum_{i \in \mathcal{B}_A} P_i$ equals the
   change in interior shunt dissipation plus internal branch Ohmic losses
   (`sum_zoneBuses_nodalActiveInj_sub`), vanishing in the lossless regime
   (`sum_zoneBuses_nodalActiveInj_eq_of_lossless`) and strictly nonzero on lossy witnesses
   (`sum_zoneBuses_nodalActiveInj_ne_on_shuntCounterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2409_18331

open Optimization.PolarPowerFlow

/-! ### 1. Network adjacency graph and attack-zone topology -/

section GridGraphAndZone

variable {Bus Branch : Type*}

/-- Undirected network adjacency graph associated with `grid : PiCircuitGrid Bus Branch`. -/
def gridGraph (grid : PiCircuitGrid Bus Branch) : SimpleGraph Bus where
  Adj u w :=
    u ≠ w ∧ ∃ e : Branch, (grid.src e = u ∧ grid.dst e = w) ∨ (grid.src e = w ∧ grid.dst e = u)
  symm := ⟨fun _ _ ⟨hne, e, h⟩ ↦ ⟨hne.symm, e, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
@[simp, grind =] lemma gridGraph_adj (grid : PiCircuitGrid Bus Branch) (u w : Bus) :
    (gridGraph grid).Adj u w ↔
      u ≠ w ∧ ∃ e : Branch, (grid.src e = u ∧ grid.dst e = w) ∨ (grid.src e = w ∧ grid.dst e = u) :=
  Iff.rfl

/-- Topological decomposition of an AC false data injection attack zone over `Bus` and `Branch`. -/
@[ext]
structure AttackZone (Bus Branch : Type*) where
  /-- Set of all buses belonging to the attack zone ($\mathcal{B}_A$). -/
  zoneBuses : Finset Bus
  /-- Set of boundary buses surrounding the attack zone whose states remain fixed
  ($\partial \mathcal{B}_A$). -/
  boundaryBuses : Finset Bus
  /-- Set of zero-injection buses inside the attack zone ($\mathcal{B}_{A,0}$). -/
  zeroInjBuses : Finset Bus
  /-- Set of internal branches belonging to the attack zone ($\mathcal{L}_A$). -/
  zoneBranches : Finset Branch

namespace AttackZone

section DerivedSets

variable [DecidableEq Bus]

/-- Interior (flexible candidate) buses `zone.zoneBuses \ zone.boundaryBuses`
($\mathcal{B}_A \setminus \partial \mathcal{B}_A$). -/
def interiorBuses (zone : AttackZone Bus Branch) : Finset Bus := zone.zoneBuses \ zone.boundaryBuses
lemma interiorBuses_def (zone : AttackZone Bus Branch) :
    zone.interiorBuses = zone.zoneBuses \ zone.boundaryBuses := rfl
@[simp, grind =] lemma mem_interiorBuses_iff {zone : AttackZone Bus Branch} {i : Bus} :
    i ∈ zone.interiorBuses ↔ i ∈ zone.zoneBuses ∧ i ∉ zone.boundaryBuses := Finset.mem_sdiff

/-- Every interior bus of `zone` belongs to `zone.zoneBuses`. -/
theorem interiorBuses_subset_zoneBuses (zone : AttackZone Bus Branch) :
    zone.interiorBuses ⊆ zone.zoneBuses := Finset.sdiff_subset

/-- The interior bus set and boundary bus set of `zone` are disjoint. -/
theorem disjoint_interiorBuses_boundaryBuses (zone : AttackZone Bus Branch) :
    Disjoint zone.interiorBuses zone.boundaryBuses := Finset.sdiff_disjoint

/-- Cardinality partition `|interiorBuses| + |boundaryBuses| = |zoneBuses|` when
`zone.boundaryBuses ⊆ zone.zoneBuses`. -/
theorem card_interiorBuses_add_card_boundaryBuses {zone : AttackZone Bus Branch}
    (hSub : zone.boundaryBuses ⊆ zone.zoneBuses) :
    zone.interiorBuses.card + zone.boundaryBuses.card = zone.zoneBuses.card := by
  rw [← Finset.card_union_of_disjoint zone.disjoint_interiorBuses_boundaryBuses,
    interiorBuses_def, Finset.sdiff_union_of_subset hSub]

/-- Non-zero injection buses `zone.zoneBuses \ zone.zeroInjBuses`
($\mathcal{B}_A \setminus \mathcal{B}_{A,0}$). -/
def nonZeroInjBuses (zone : AttackZone Bus Branch) : Finset Bus :=
  zone.zoneBuses \ zone.zeroInjBuses
lemma nonZeroInjBuses_def (zone : AttackZone Bus Branch) :
    zone.nonZeroInjBuses = zone.zoneBuses \ zone.zeroInjBuses := rfl
@[simp, grind =] lemma mem_nonZeroInjBuses_iff {zone : AttackZone Bus Branch} {i : Bus} :
    i ∈ zone.nonZeroInjBuses ↔ i ∈ zone.zoneBuses ∧ i ∉ zone.zeroInjBuses := Finset.mem_sdiff

/-- Every non-zero injection bus of `zone` belongs to `zone.zoneBuses`. -/
theorem nonZeroInjBuses_subset_zoneBuses (zone : AttackZone Bus Branch) :
    zone.nonZeroInjBuses ⊆ zone.zoneBuses := Finset.sdiff_subset

/-- The non-zero injection bus set and zero-injection bus set of `zone` are disjoint. -/
theorem disjoint_nonZeroInjBuses_zeroInjBuses (zone : AttackZone Bus Branch) :
    Disjoint zone.nonZeroInjBuses zone.zeroInjBuses := Finset.sdiff_disjoint

end DerivedSets

section ContiguityAndBoundary

/-- An attack zone `zone` is contiguous in `grid` when the subgraph of `gridGraph grid` induced on
`zone.zoneBuses` is connected. -/
def IsContiguous (zone : AttackZone Bus Branch) (grid : PiCircuitGrid Bus Branch) : Prop :=
  ((gridGraph grid).induce (zone.zoneBuses : Set Bus)).Connected
lemma isContiguous_def (zone : AttackZone Bus Branch) (grid : PiCircuitGrid Bus Branch) :
    zone.IsContiguous grid = ((gridGraph grid).induce (zone.zoneBuses : Set Bus)).Connected := rfl
@[simp, grind =] lemma isContiguous_iff (zone : AttackZone Bus Branch)
    (grid : PiCircuitGrid Bus Branch) :
    zone.IsContiguous grid ↔ ((gridGraph grid).induce (zone.zoneBuses : Set Bus)).Connected :=
  Iff.rfl

/-- Every contiguous attack zone contains at least one bus. -/
theorem IsContiguous.zoneBuses_nonempty {zone : AttackZone Bus Branch}
    {grid : PiCircuitGrid Bus Branch} (hC : zone.IsContiguous grid) :
    zone.zoneBuses.Nonempty := by
  obtain ⟨⟨i, hi⟩⟩ := hC.nonempty; exact ⟨i, Finset.mem_coe.mp hi⟩

/-- Star-connectivity criterion for `AttackZone.IsContiguous`. -/
theorem IsContiguous.of_exists_hub {zone : AttackZone Bus Branch} {grid : PiCircuitGrid Bus Branch}
    {c : Bus} (hc : c ∈ zone.zoneBuses)
    (hadj : ∀ i ∈ zone.zoneBuses, i ≠ c → (gridGraph grid).Adj c i) :
    zone.IsContiguous grid := by
  rw [isContiguous_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨c, Finset.mem_coe.mpr hc⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  obtain rfl | hne := eq_or_ne i c
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (hadj i (Finset.mem_coe.mp hi) hne)

variable [DecidableEq Bus]

/-- Topological well-formedness of an attack zone `zone` on `grid`: boundary buses lie in
`zone.zoneBuses`, zero-injection buses lie strictly in `zone.interiorBuses`, internal zone branches
have both endpoints in `zone.zoneBuses`, and non-zone branches never touch `zone.interiorBuses`. -/
def IsWellFormed (zone : AttackZone Bus Branch) (grid : PiCircuitGrid Bus Branch) : Prop :=
  zone.boundaryBuses ⊆ zone.zoneBuses ∧
    zone.zeroInjBuses ⊆ zone.interiorBuses ∧
    (∀ e ∈ zone.zoneBranches, grid.src e ∈ zone.zoneBuses ∧ grid.dst e ∈ zone.zoneBuses) ∧
    (∀ e : Branch, e ∉ zone.zoneBranches →
      grid.src e ∉ zone.interiorBuses ∧ grid.dst e ∉ zone.interiorBuses)
lemma isWellFormed_def (zone : AttackZone Bus Branch) (grid : PiCircuitGrid Bus Branch) :
    zone.IsWellFormed grid =
      (zone.boundaryBuses ⊆ zone.zoneBuses ∧ zone.zeroInjBuses ⊆ zone.interiorBuses ∧
        (∀ e ∈ zone.zoneBranches, grid.src e ∈ zone.zoneBuses ∧ grid.dst e ∈ zone.zoneBuses) ∧
        (∀ e : Branch, e ∉ zone.zoneBranches →
          grid.src e ∉ zone.interiorBuses ∧ grid.dst e ∉ zone.interiorBuses)) := rfl
@[simp, grind =] lemma isWellFormed_iff (zone : AttackZone Bus Branch)
    (grid : PiCircuitGrid Bus Branch) :
    zone.IsWellFormed grid ↔
      zone.boundaryBuses ⊆ zone.zoneBuses ∧ zone.zeroInjBuses ⊆ zone.interiorBuses ∧
        (∀ e ∈ zone.zoneBranches, grid.src e ∈ zone.zoneBuses ∧ grid.dst e ∈ zone.zoneBuses) ∧
        (∀ e : Branch, e ∉ zone.zoneBranches →
          grid.src e ∉ zone.interiorBuses ∧ grid.dst e ∉ zone.interiorBuses) := Iff.rfl

/-- Boundary buses of a well-formed attack zone belong to `zone.zoneBuses`. -/
theorem IsWellFormed.boundary_subset {zone : AttackZone Bus Branch}
    {grid : PiCircuitGrid Bus Branch} (hWF : zone.IsWellFormed grid) :
    zone.boundaryBuses ⊆ zone.zoneBuses := hWF.1

/-- Zero-injection buses of a well-formed attack zone lie in `zone.interiorBuses`. -/
theorem IsWellFormed.zeroInj_subset_interior {zone : AttackZone Bus Branch}
    {grid : PiCircuitGrid Bus Branch} (hWF : zone.IsWellFormed grid) :
    zone.zeroInjBuses ⊆ zone.interiorBuses := hWF.2.1

/-- Every boundary bus of a well-formed attack zone belongs to `zone.nonZeroInjBuses`. -/
theorem IsWellFormed.boundary_subset_nonZeroInjBuses {zone : AttackZone Bus Branch}
    {grid : PiCircuitGrid Bus Branch} (hWF : zone.IsWellFormed grid) :
    zone.boundaryBuses ⊆ zone.nonZeroInjBuses := fun _ hi ↦
  mem_nonZeroInjBuses_iff.mpr ⟨hWF.boundary_subset hi,
    fun h0 ↦ (mem_interiorBuses_iff.mp (hWF.zeroInj_subset_interior h0)).2 hi⟩

/-- Sending endpoint of any branch in `zone.zoneBranches` lies in `zone.zoneBuses`. -/
theorem IsWellFormed.src_mem_zoneBuses {zone : AttackZone Bus Branch}
    {grid : PiCircuitGrid Bus Branch} (hWF : zone.IsWellFormed grid)
    {e : Branch} (he : e ∈ zone.zoneBranches) : grid.src e ∈ zone.zoneBuses := (hWF.2.2.1 e he).1

/-- Receiving endpoint of any branch in `zone.zoneBranches` lies in `zone.zoneBuses`. -/
theorem IsWellFormed.dst_mem_zoneBuses {zone : AttackZone Bus Branch}
    {grid : PiCircuitGrid Bus Branch} (hWF : zone.IsWellFormed grid)
    {e : Branch} (he : e ∈ zone.zoneBranches) : grid.dst e ∈ zone.zoneBuses := (hWF.2.2.1 e he).2

/-- Sending endpoint of any branch outside `zone.zoneBranches` lies outside `zone.interiorBuses`. -/
theorem IsWellFormed.src_notMem_interiorBuses {zone : AttackZone Bus Branch}
    {grid : PiCircuitGrid Bus Branch} (hWF : zone.IsWellFormed grid)
    {e : Branch} (he : e ∉ zone.zoneBranches) : grid.src e ∉ zone.interiorBuses :=
  (hWF.2.2.2 e he).1

/-- Receiving endpoint of any branch outside `zone.zoneBranches` lies outside
`zone.interiorBuses`. -/
theorem IsWellFormed.dst_notMem_interiorBuses {zone : AttackZone Bus Branch}
    {grid : PiCircuitGrid Bus Branch} (hWF : zone.IsWellFormed grid)
    {e : Branch} (he : e ∉ zone.zoneBranches) : grid.dst e ∉ zone.interiorBuses :=
  (hWF.2.2.2 e he).2

/-- Outgoing tie lines (`grid.src e ∈ zone.zoneBuses`, `grid.dst e ∉ zone.zoneBuses`) lie outside
`zone.zoneBranches` and attach exclusively at `zone.boundaryBuses`. -/
theorem IsWellFormed.outgoing_tieLine {zone : AttackZone Bus Branch}
    {grid : PiCircuitGrid Bus Branch} (hWF : zone.IsWellFormed grid) {e : Branch}
    (hSrc : grid.src e ∈ zone.zoneBuses) (hDst : grid.dst e ∉ zone.zoneBuses) :
    e ∉ zone.zoneBranches ∧ grid.src e ∈ zone.boundaryBuses := by
  have he : e ∉ zone.zoneBranches := fun h ↦ hDst (hWF.dst_mem_zoneBuses h)
  refine ⟨he, ?_⟩
  by_contra hB
  exact hWF.src_notMem_interiorBuses he (mem_interiorBuses_iff.mpr ⟨hSrc, hB⟩)

/-- Incoming tie lines (`grid.src e ∉ zone.zoneBuses`, `grid.dst e ∈ zone.zoneBuses`) lie outside
`zone.zoneBranches` and attach exclusively at `zone.boundaryBuses`. -/
theorem IsWellFormed.incoming_tieLine {zone : AttackZone Bus Branch}
    {grid : PiCircuitGrid Bus Branch} (hWF : zone.IsWellFormed grid) {e : Branch}
    (hSrc : grid.src e ∉ zone.zoneBuses) (hDst : grid.dst e ∈ zone.zoneBuses) :
    e ∉ zone.zoneBranches ∧ grid.dst e ∈ zone.boundaryBuses := by
  have he : e ∉ zone.zoneBranches := fun h ↦ hSrc (hWF.src_mem_zoneBuses h)
  refine ⟨he, ?_⟩
  by_contra hB
  exact hWF.dst_notMem_interiorBuses he (mem_interiorBuses_iff.mpr ⟨hDst, hB⟩)

end ContiguityAndBoundary

end AttackZone

end GridGraphAndZone

/-! ### 2. Boundary/exterior state locking, normal-area invariance, and tie-line equivalence -/

section ExteriorInvariance

variable {Bus Branch : Type*} [DecidableEq Bus]

/-- Exterior and boundary state-locking predicate: post-attack voltage magnitudes and phase angles
`(vTilde, θTilde)` agree with `(vFix, θFix)` at every bus outside `zone.interiorBuses`. -/
def IsOutsideInteriorFixed (zone : AttackZone Bus Branch)
    (vFix θFix vTilde θTilde : Bus → ℝ) : Prop :=
  ∀ i : Bus, i ∉ zone.interiorBuses → vTilde i = vFix i ∧ θTilde i = θFix i
lemma isOutsideInteriorFixed_def (zone : AttackZone Bus Branch)
    (vFix θFix vTilde θTilde : Bus → ℝ) :
    IsOutsideInteriorFixed zone vFix θFix vTilde θTilde =
      (∀ i : Bus, i ∉ zone.interiorBuses → vTilde i = vFix i ∧ θTilde i = θFix i) := rfl
@[simp, grind =] lemma isOutsideInteriorFixed_iff (zone : AttackZone Bus Branch)
    (vFix θFix vTilde θTilde : Bus → ℝ) :
    IsOutsideInteriorFixed zone vFix θFix vTilde θTilde ↔
      ∀ i : Bus, i ∉ zone.interiorBuses → vTilde i = vFix i ∧ θTilde i = θFix i := Iff.rfl
/-- Reflexivity of `IsOutsideInteriorFixed` when post-attack and pre-attack states agree. -/
theorem isOutsideInteriorFixed_refl (zone : AttackZone Bus Branch) (vFix θFix : Bus → ℝ) :
    IsOutsideInteriorFixed zone vFix θFix vFix θFix := fun _ _ ↦ ⟨rfl, rfl⟩

/-- Every boundary bus `i ∈ zone.boundaryBuses` retains its pre-attack voltage magnitude and phase
angle under `IsOutsideInteriorFixed`. -/
theorem IsOutsideInteriorFixed.eq_on_boundary {zone : AttackZone Bus Branch}
    {vFix θFix vTilde θTilde : Bus → ℝ}
    (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    {i : Bus} (hi : i ∈ zone.boundaryBuses) : vTilde i = vFix i ∧ θTilde i = θFix i :=
  hFix i (fun hInt ↦ (AttackZone.mem_interiorBuses_iff.mp hInt).2 hi)

/-- Every exterior normal bus `i ∉ zone.zoneBuses` retains its pre-attack voltage magnitude and
phase angle under `IsOutsideInteriorFixed`. -/
theorem IsOutsideInteriorFixed.eq_outside_zone {zone : AttackZone Bus Branch}
    {vFix θFix vTilde θTilde : Bus → ℝ}
    (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    {i : Bus} (hi : i ∉ zone.zoneBuses) : vTilde i = vFix i ∧ θTilde i = θFix i :=
  hFix i (fun hInt ↦ hi (zone.interiorBuses_subset_zoneBuses hInt))

private lemma endpoints_eq_of_notMem_zoneBranches {grid : PiCircuitGrid Bus Branch}
    {zone : AttackZone Bus Branch} {vFix θFix vTilde θTilde : Bus → ℝ}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    {e : Branch} (he : e ∉ zone.zoneBranches) :
    vTilde (grid.src e) = vFix (grid.src e) ∧ vTilde (grid.dst e) = vFix (grid.dst e) ∧
      θTilde (grid.src e) = θFix (grid.src e) ∧ θTilde (grid.dst e) = θFix (grid.dst e) :=
  ⟨(hFix _ (hWF.src_notMem_interiorBuses he)).1, (hFix _ (hWF.dst_notMem_interiorBuses he)).1,
    (hFix _ (hWF.src_notMem_interiorBuses he)).2, (hFix _ (hWF.dst_notMem_interiorBuses he)).2⟩

/-- **Normal-branch sending-end active flow invariance** outside `zone.zoneBranches`. -/
theorem branchActiveFrom_eq_of_notMem_zoneBranches {grid : PiCircuitGrid Bus Branch}
    {zone : AttackZone Bus Branch} {vFix θFix vTilde θTilde : Bus → ℝ}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    {e : Branch} (he : e ∉ zone.zoneBranches) :
    grid.branchActiveFrom vTilde θTilde e = grid.branchActiveFrom vFix θFix e := by
  obtain ⟨hvs, hvd, hθs, hθd⟩ := endpoints_eq_of_notMem_zoneBranches hWF hFix he
  exact grid.branchActiveFrom_eq_of_endpoints_eq hvs hvd hθs hθd

/-- **Normal-branch receiving-end active flow invariance** outside `zone.zoneBranches`. -/
theorem branchActiveTo_eq_of_notMem_zoneBranches {grid : PiCircuitGrid Bus Branch}
    {zone : AttackZone Bus Branch} {vFix θFix vTilde θTilde : Bus → ℝ}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    {e : Branch} (he : e ∉ zone.zoneBranches) :
    grid.branchActiveTo vTilde θTilde e = grid.branchActiveTo vFix θFix e := by
  obtain ⟨hvs, hvd, hθs, hθd⟩ := endpoints_eq_of_notMem_zoneBranches hWF hFix he
  exact grid.branchActiveTo_eq_of_endpoints_eq hvs hvd hθs hθd

/-- **Normal-branch sending-end reactive flow invariance** outside `zone.zoneBranches`. -/
theorem branchReactiveFrom_eq_of_notMem_zoneBranches {grid : PiCircuitGrid Bus Branch}
    {zone : AttackZone Bus Branch} {vFix θFix vTilde θTilde : Bus → ℝ}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    {e : Branch} (he : e ∉ zone.zoneBranches) :
    grid.branchReactiveFrom vTilde θTilde e = grid.branchReactiveFrom vFix θFix e := by
  obtain ⟨hvs, hvd, hθs, hθd⟩ := endpoints_eq_of_notMem_zoneBranches hWF hFix he
  exact grid.branchReactiveFrom_eq_of_endpoints_eq hvs hvd hθs hθd

/-- **Normal-branch receiving-end reactive flow invariance** outside `zone.zoneBranches`. -/
theorem branchReactiveTo_eq_of_notMem_zoneBranches {grid : PiCircuitGrid Bus Branch}
    {zone : AttackZone Bus Branch} {vFix θFix vTilde θTilde : Bus → ℝ}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    {e : Branch} (he : e ∉ zone.zoneBranches) :
    grid.branchReactiveTo vTilde θTilde e = grid.branchReactiveTo vFix θFix e := by
  obtain ⟨hvs, hvd, hθs, hθd⟩ := endpoints_eq_of_notMem_zoneBranches hWF hFix he
  exact grid.branchReactiveTo_eq_of_endpoints_eq hvs hvd hθs hθd

end ExteriorInvariance

section NormalBusAndTieLines

variable {Bus Branch : Type*} [Fintype Branch] [DecidableEq Bus]

/-- **Normal-bus active injection invariance**: at every exterior bus `i ∉ zone.zoneBuses`, locking
exterior and boundary states preserves `grid.nodalActiveInj` identically. -/
theorem nodalActiveInj_eq_outside_zone {grid : PiCircuitGrid Bus Branch}
    {zone : AttackZone Bus Branch} {vFix θFix vTilde θTilde : Bus → ℝ}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    {i : Bus} (hi : i ∉ zone.zoneBuses) :
    grid.nodalActiveInj vTilde θTilde i = grid.nodalActiveInj vFix θFix i :=
  grid.nodalActiveInj_eq_of_incident_eq (hFix.eq_outside_zone hi).1 fun _ hinc ↦
    endpoints_eq_of_notMem_zoneBranches hWF hFix (hinc.elim
      (fun h hZ ↦ hi (h ▸ hWF.src_mem_zoneBuses hZ))
      (fun h hZ ↦ hi (h ▸ hWF.dst_mem_zoneBuses hZ)))

/-- **Normal-bus reactive injection invariance**: at every exterior bus `i ∉ zone.zoneBuses`,
locking exterior and boundary states preserves `grid.nodalReactiveInj` identically. -/
theorem nodalReactiveInj_eq_outside_zone {grid : PiCircuitGrid Bus Branch}
    {zone : AttackZone Bus Branch} {vFix θFix vTilde θTilde : Bus → ℝ}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    {i : Bus} (hi : i ∉ zone.zoneBuses) :
    grid.nodalReactiveInj vTilde θTilde i = grid.nodalReactiveInj vFix θFix i :=
  grid.nodalReactiveInj_eq_of_incident_eq (hFix.eq_outside_zone hi).1 fun _ hinc ↦
    endpoints_eq_of_notMem_zoneBranches hWF hFix (hinc.elim
      (fun h hZ ↦ hi (h ▸ hWF.src_mem_zoneBuses hZ))
      (fun h hZ ↦ hi (h ▸ hWF.dst_mem_zoneBuses hZ)))

/-- **Normal-bus complex apparent-power injection invariance** outside `zone.zoneBuses`. -/
theorem nodalComplexInj_eq_outside_zone {grid : PiCircuitGrid Bus Branch}
    {zone : AttackZone Bus Branch} {vFix θFix vTilde θTilde : Bus → ℝ}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    {i : Bus} (hi : i ∉ zone.zoneBuses) :
    grid.nodalComplexInj vTilde θTilde i = grid.nodalComplexInj vFix θFix i := by
  rw [grid.nodalComplexInj_eq, grid.nodalComplexInj_eq,
    nodalActiveInj_eq_outside_zone hWF hFix hi, nodalReactiveInj_eq_outside_zone hWF hFix hi]

/-- Net inter-regional active power transfer leaving `zone.zoneBuses` across all tie lines. -/
noncomputable def interRegionalActiveTransfer (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (v θ : Bus → ℝ) : ℝ :=
  (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∈ zone.zoneBuses ∧ grid.dst e ∉ zone.zoneBuses),
      grid.branchActiveFrom v θ e) +
    (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∉ zone.zoneBuses ∧ grid.dst e ∈ zone.zoneBuses),
      grid.branchActiveTo v θ e)
lemma interRegionalActiveTransfer_def (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) :
    interRegionalActiveTransfer grid zone = fun v θ ↦
      (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∈ zone.zoneBuses ∧ grid.dst e ∉ zone.zoneBuses),
          grid.branchActiveFrom v θ e) +
        ∑ e ∈ Finset.univ.filter
            (fun e ↦ grid.src e ∉ zone.zoneBuses ∧ grid.dst e ∈ zone.zoneBuses),
          grid.branchActiveTo v θ e := rfl
@[simp, grind =] lemma interRegionalActiveTransfer_apply (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (v θ : Bus → ℝ) :
    interRegionalActiveTransfer grid zone v θ =
      (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∈ zone.zoneBuses ∧ grid.dst e ∉ zone.zoneBuses),
          grid.branchActiveFrom v θ e) +
        ∑ e ∈ Finset.univ.filter
            (fun e ↦ grid.src e ∉ zone.zoneBuses ∧ grid.dst e ∈ zone.zoneBuses),
          grid.branchActiveTo v θ e := rfl

/-- Net inter-regional reactive power transfer leaving `zone.zoneBuses` across all tie lines. -/
noncomputable def interRegionalReactiveTransfer (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (v θ : Bus → ℝ) : ℝ :=
  (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∈ zone.zoneBuses ∧ grid.dst e ∉ zone.zoneBuses),
      grid.branchReactiveFrom v θ e) +
    (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∉ zone.zoneBuses ∧ grid.dst e ∈ zone.zoneBuses),
      grid.branchReactiveTo v θ e)
lemma interRegionalReactiveTransfer_def (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) :
    interRegionalReactiveTransfer grid zone = fun v θ ↦
      (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∈ zone.zoneBuses ∧ grid.dst e ∉ zone.zoneBuses),
          grid.branchReactiveFrom v θ e) +
        ∑ e ∈ Finset.univ.filter
            (fun e ↦ grid.src e ∉ zone.zoneBuses ∧ grid.dst e ∈ zone.zoneBuses),
          grid.branchReactiveTo v θ e := rfl
@[simp, grind =] lemma interRegionalReactiveTransfer_apply (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (v θ : Bus → ℝ) :
    interRegionalReactiveTransfer grid zone v θ =
      (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∈ zone.zoneBuses ∧ grid.dst e ∉ zone.zoneBuses),
          grid.branchReactiveFrom v θ e) +
        ∑ e ∈ Finset.univ.filter
            (fun e ↦ grid.src e ∉ zone.zoneBuses ∧ grid.dst e ∈ zone.zoneBuses),
          grid.branchReactiveTo v θ e := rfl

/-- **Inter-regional active power transfer equivalence** under locked exterior/boundary states. -/
theorem interRegionalActiveTransfer_eq (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) {vFix θFix vTilde θTilde : Bus → ℝ}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde) :
    interRegionalActiveTransfer grid zone vTilde θTilde =
      interRegionalActiveTransfer grid zone vFix θFix := by
  rw [interRegionalActiveTransfer_apply, interRegionalActiveTransfer_apply]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun e he ↦ branchActiveFrom_eq_of_notMem_zoneBranches hWF hFix
      (fun hZ ↦ (Finset.mem_filter.mp he).2.2 (hWF.dst_mem_zoneBuses hZ)))
    (Finset.sum_congr rfl fun e he ↦ branchActiveTo_eq_of_notMem_zoneBranches hWF hFix
      (fun hZ ↦ (Finset.mem_filter.mp he).2.1 (hWF.src_mem_zoneBuses hZ)))

/-- **Inter-regional reactive power transfer equivalence** under locked exterior/boundary states. -/
theorem interRegionalReactiveTransfer_eq (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) {vFix θFix vTilde θTilde : Bus → ℝ}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde) :
    interRegionalReactiveTransfer grid zone vTilde θTilde =
      interRegionalReactiveTransfer grid zone vFix θFix := by
  rw [interRegionalReactiveTransfer_apply, interRegionalReactiveTransfer_apply]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun e he ↦ branchReactiveFrom_eq_of_notMem_zoneBranches hWF hFix
      (fun hZ ↦ (Finset.mem_filter.mp he).2.2 (hWF.dst_mem_zoneBuses hZ)))
    (Finset.sum_congr rfl fun e he ↦ branchReactiveTo_eq_of_notMem_zoneBranches hWF hFix
      (fun hZ ↦ (Finset.mem_filter.mp he).2.1 (hWF.src_mem_zoneBuses hZ)))

end NormalBusAndTieLines

/-! ### 3. Zonal active-power balance and lossless sum preservation -/

section ZonalPowerBalance

variable {Bus Branch : Type*} [Fintype Branch] [DecidableEq Bus]

/-- **Zonal active-power sum difference identity**: on a well-formed attack zone with locked
exterior and boundary states, tie-line active transfers cancel and the change in total zonal active
injection across `zone.zoneBuses` equals the change in interior nodal shunt dissipation plus the
change in Ohmic series dissipation across `zone.zoneBranches`. -/
theorem sum_zoneBuses_nodalActiveInj_sub (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) {vFix θFix vTilde θTilde : Bus → ℝ}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde) :
    (∑ i ∈ zone.zoneBuses, grid.nodalActiveInj vTilde θTilde i) -
        (∑ i ∈ zone.zoneBuses, grid.nodalActiveInj vFix θFix i) =
      (∑ i ∈ zone.interiorBuses, grid.gShunt i * (vTilde i ^ 2 - vFix i ^ 2)) +
        ∑ e ∈ zone.zoneBranches, grid.g e *
          (‖polarPhasor (vTilde (grid.src e)) (θTilde (grid.src e)) -
              polarPhasor (vTilde (grid.dst e)) (θTilde (grid.dst e))‖ ^ 2 -
            ‖polarPhasor (vFix (grid.src e)) (θFix (grid.src e)) -
              polarPhasor (vFix (grid.dst e)) (θFix (grid.dst e))‖ ^ 2) := by
  have hDecomp (v θ : Bus → ℝ) : ∑ i ∈ zone.zoneBuses, grid.nodalActiveInj v θ i =
      (∑ i ∈ zone.zoneBuses, grid.gShunt i * v i ^ 2) +
        (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∈ zone.zoneBuses ∧
            grid.dst e ∈ zone.zoneBuses),
          grid.g e * ‖polarPhasor (v (grid.src e)) (θ (grid.src e)) -
            polarPhasor (v (grid.dst e)) (θ (grid.dst e))‖ ^ 2) +
        interRegionalActiveTransfer grid zone v θ := by
    rw [grid.sum_zone_nodalActiveInj_tieLine_decomp zone.zoneBuses v θ,
      interRegionalActiveTransfer_apply, add_assoc]
  rw [hDecomp vTilde θTilde, hDecomp vFix θFix, interRegionalActiveTransfer_eq grid zone hWF hFix]
  have hShunt : (∑ i ∈ zone.zoneBuses, grid.gShunt i * vTilde i ^ 2) -
        (∑ i ∈ zone.zoneBuses, grid.gShunt i * vFix i ^ 2) =
      ∑ i ∈ zone.interiorBuses, grid.gShunt i * (vTilde i ^ 2 - vFix i ^ 2) := by
    rw [← Finset.sum_sub_distrib,
      show (∑ i ∈ zone.zoneBuses, (grid.gShunt i * vTilde i ^ 2 - grid.gShunt i * vFix i ^ 2)) =
        ∑ i ∈ zone.zoneBuses, grid.gShunt i * (vTilde i ^ 2 - vFix i ^ 2) from
        Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (Finset.sum_subset zone.interiorBuses_subset_zoneBuses fun i _ hi ↦ by
      rw [(hFix i hi).1, sub_self, mul_zero]).symm
  have hSeries :
      (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∈ zone.zoneBuses ∧
            grid.dst e ∈ zone.zoneBuses),
          grid.g e * ‖polarPhasor (vTilde (grid.src e)) (θTilde (grid.src e)) -
            polarPhasor (vTilde (grid.dst e)) (θTilde (grid.dst e))‖ ^ 2) -
        (∑ e ∈ Finset.univ.filter (fun e ↦ grid.src e ∈ zone.zoneBuses ∧
            grid.dst e ∈ zone.zoneBuses),
          grid.g e * ‖polarPhasor (vFix (grid.src e)) (θFix (grid.src e)) -
            polarPhasor (vFix (grid.dst e)) (θFix (grid.dst e))‖ ^ 2) =
        ∑ e ∈ zone.zoneBranches, grid.g e *
          (‖polarPhasor (vTilde (grid.src e)) (θTilde (grid.src e)) -
              polarPhasor (vTilde (grid.dst e)) (θTilde (grid.dst e))‖ ^ 2 -
            ‖polarPhasor (vFix (grid.src e)) (θFix (grid.src e)) -
              polarPhasor (vFix (grid.dst e)) (θFix (grid.dst e))‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    have hSub : zone.zoneBranches ⊆ Finset.univ.filter
        (fun e ↦ grid.src e ∈ zone.zoneBuses ∧ grid.dst e ∈ zone.zoneBuses) := fun e he ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, hWF.src_mem_zoneBuses he, hWF.dst_mem_zoneBuses he⟩
    trans ∑ e ∈ Finset.univ.filter
          (fun e ↦ grid.src e ∈ zone.zoneBuses ∧ grid.dst e ∈ zone.zoneBuses),
        grid.g e * (‖polarPhasor (vTilde (grid.src e)) (θTilde (grid.src e)) -
            polarPhasor (vTilde (grid.dst e)) (θTilde (grid.dst e))‖ ^ 2 -
          ‖polarPhasor (vFix (grid.src e)) (θFix (grid.src e)) -
            polarPhasor (vFix (grid.dst e)) (θFix (grid.dst e))‖ ^ 2)
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine (Finset.sum_subset hSub fun e _ heNotZone ↦ ?_).symm
      obtain ⟨hvs, hvd, hθs, hθd⟩ := endpoints_eq_of_notMem_zoneBranches hWF hFix heNotZone
      rw [hvs, hvd, hθs, hθd, sub_self, mul_zero]
  linarith

/-- **Lossless zonal active-power sum conservation** across `zone.zoneBuses`. -/
theorem sum_zoneBuses_nodalActiveInj_eq_of_lossless (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) {vFix θFix vTilde θTilde : Bus → ℝ}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    (hgShunt : ∀ i ∈ zone.interiorBuses, grid.gShunt i = 0)
    (hg : ∀ e ∈ zone.zoneBranches, grid.g e = 0) :
    ∑ i ∈ zone.zoneBuses, grid.nodalActiveInj vTilde θTilde i =
      ∑ i ∈ zone.zoneBuses, grid.nodalActiveInj vFix θFix i := by
  have hSub := sum_zoneBuses_nodalActiveInj_sub grid zone hWF hFix
  have hS0 : ∑ i ∈ zone.interiorBuses, grid.gShunt i * (vTilde i ^ 2 - vFix i ^ 2) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hgShunt i hi, zero_mul]
  have hB0 : ∑ e ∈ zone.zoneBranches, grid.g e *
      (‖polarPhasor (vTilde (grid.src e)) (θTilde (grid.src e)) -
          polarPhasor (vTilde (grid.dst e)) (θTilde (grid.dst e))‖ ^ 2 -
        ‖polarPhasor (vFix (grid.src e)) (θFix (grid.src e)) -
          polarPhasor (vFix (grid.dst e)) (θFix (grid.dst e))‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by rw [hg e he, zero_mul]
  linarith

/-- **Lossless active-power sum conservation restricted to `zone.nonZeroInjBuses`**. -/
theorem sum_nonZeroInjBuses_nodalActiveInj_eq_of_lossless (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) {vFix θFix vTilde θTilde : Bus → ℝ}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    (hgShunt : ∀ i ∈ zone.interiorBuses, grid.gShunt i = 0)
    (hg : ∀ e ∈ zone.zoneBranches, grid.g e = 0)
    (hZeroPre : ∀ i ∈ zone.zeroInjBuses, grid.nodalActiveInj vFix θFix i = 0)
    (hZeroPost : ∀ i ∈ zone.zeroInjBuses, grid.nodalActiveInj vTilde θTilde i = 0) :
    ∑ i ∈ zone.nonZeroInjBuses, grid.nodalActiveInj vTilde θTilde i =
      ∑ i ∈ zone.nonZeroInjBuses, grid.nodalActiveInj vFix θFix i := by
  have hDrop (v θ : Bus → ℝ) (hZ : ∀ i ∈ zone.zeroInjBuses, grid.nodalActiveInj v θ i = 0) :
      ∑ i ∈ zone.nonZeroInjBuses, grid.nodalActiveInj v θ i =
        ∑ i ∈ zone.zoneBuses, grid.nodalActiveInj v θ i :=
    Finset.sum_subset zone.nonZeroInjBuses_subset_zoneBuses fun i hi hNotNZ ↦ hZ i
      (by by_contra hNotZ; exact hNotNZ (AttackZone.mem_nonZeroInjBuses_iff.mpr ⟨hi, hNotZ⟩))
  rw [hDrop vTilde θTilde hZeroPost, hDrop vFix θFix hZeroPre,
    sum_zoneBuses_nodalActiveInj_eq_of_lossless grid zone hWF hFix hgShunt hg]

end ZonalPowerBalance

/-! ### 4. Post-attack non-zero injection update formulas and nodal shunt characterization -/

section PostAttackInjectionUpdate

section Definitions

variable {Bus Branch : Type*} [DecidableEq Bus]

/-- Sum of post-attack minus pre-attack active power-flow changes at bus `m` across incident
branches in `zone.zoneBranches`. -/
noncomputable def zoneBranchActiveDelta (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (vFix θFix vTilde θTilde : Bus → ℝ) (m : Bus) : ℝ :=
  ∑ e ∈ zone.zoneBranches,
    ((if grid.src e = m then
        grid.branchActiveFrom vTilde θTilde e - grid.branchActiveFrom vFix θFix e else 0) +
      (if grid.dst e = m then
        grid.branchActiveTo vTilde θTilde e - grid.branchActiveTo vFix θFix e else 0))
lemma zoneBranchActiveDelta_def (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (vFix θFix vTilde θTilde : Bus → ℝ) :
    zoneBranchActiveDelta grid zone vFix θFix vTilde θTilde = fun m ↦
      ∑ e ∈ zone.zoneBranches,
        ((if grid.src e = m then
            grid.branchActiveFrom vTilde θTilde e - grid.branchActiveFrom vFix θFix e else 0) +
          (if grid.dst e = m then
            grid.branchActiveTo vTilde θTilde e - grid.branchActiveTo vFix θFix e else 0)) := rfl
@[simp, grind =] lemma zoneBranchActiveDelta_apply (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (vFix θFix vTilde θTilde : Bus → ℝ) (m : Bus) :
    zoneBranchActiveDelta grid zone vFix θFix vTilde θTilde m =
      ∑ e ∈ zone.zoneBranches,
        ((if grid.src e = m then
            grid.branchActiveFrom vTilde θTilde e - grid.branchActiveFrom vFix θFix e else 0) +
          (if grid.dst e = m then
            grid.branchActiveTo vTilde θTilde e - grid.branchActiveTo vFix θFix e else 0)) := rfl

/-- Sum of post-attack minus pre-attack reactive power-flow changes at bus `m` across incident
branches in `zone.zoneBranches`. -/
noncomputable def zoneBranchReactiveDelta (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (vFix θFix vTilde θTilde : Bus → ℝ) (m : Bus) : ℝ :=
  ∑ e ∈ zone.zoneBranches,
    ((if grid.src e = m then
        grid.branchReactiveFrom vTilde θTilde e - grid.branchReactiveFrom vFix θFix e else 0) +
      (if grid.dst e = m then
        grid.branchReactiveTo vTilde θTilde e - grid.branchReactiveTo vFix θFix e else 0))
lemma zoneBranchReactiveDelta_def (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (vFix θFix vTilde θTilde : Bus → ℝ) :
    zoneBranchReactiveDelta grid zone vFix θFix vTilde θTilde = fun m ↦
      ∑ e ∈ zone.zoneBranches,
        ((if grid.src e = m then
            grid.branchReactiveFrom vTilde θTilde e - grid.branchReactiveFrom vFix θFix e else 0) +
          (if grid.dst e = m then
            grid.branchReactiveTo vTilde θTilde e - grid.branchReactiveTo vFix θFix e else 0)) :=
  rfl
@[simp, grind =] lemma zoneBranchReactiveDelta_apply (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (vFix θFix vTilde θTilde : Bus → ℝ) (m : Bus) :
    zoneBranchReactiveDelta grid zone vFix θFix vTilde θTilde m =
      ∑ e ∈ zone.zoneBranches,
        ((if grid.src e = m then
            grid.branchReactiveFrom vTilde θTilde e - grid.branchReactiveFrom vFix θFix e else 0) +
          (if grid.dst e = m then
            grid.branchReactiveTo vTilde θTilde e - grid.branchReactiveTo vFix θFix e else 0)) :=
  rfl

/-- Literal branch-only post-attack active power injection update `pPre m + zoneBranchActiveDelta`
omitting `grid.gShunt m * (vTilde m ^ 2 - vFix m ^ 2)`. -/
noncomputable def literalPostAttackActiveInj (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (pPre vFix θFix vTilde θTilde : Bus → ℝ) (m : Bus) : ℝ :=
  pPre m + zoneBranchActiveDelta grid zone vFix θFix vTilde θTilde m
lemma literalPostAttackActiveInj_def (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (pPre vFix θFix vTilde θTilde : Bus → ℝ) :
    literalPostAttackActiveInj grid zone pPre vFix θFix vTilde θTilde = fun m ↦
      pPre m + zoneBranchActiveDelta grid zone vFix θFix vTilde θTilde m := rfl
@[simp, grind =] lemma literalPostAttackActiveInj_apply (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (pPre vFix θFix vTilde θTilde : Bus → ℝ) (m : Bus) :
    literalPostAttackActiveInj grid zone pPre vFix θFix vTilde θTilde m =
      pPre m + zoneBranchActiveDelta grid zone vFix θFix vTilde θTilde m := rfl

/-- Literal branch-only post-attack reactive power injection update
`qPre m + zoneBranchReactiveDelta` omitting `-grid.bShunt m * (vTilde m ^ 2 - vFix m ^ 2)`. -/
noncomputable def literalPostAttackReactiveInj (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (qPre vFix θFix vTilde θTilde : Bus → ℝ) (m : Bus) : ℝ :=
  qPre m + zoneBranchReactiveDelta grid zone vFix θFix vTilde θTilde m
lemma literalPostAttackReactiveInj_def (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (qPre vFix θFix vTilde θTilde : Bus → ℝ) :
    literalPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde = fun m ↦
      qPre m + zoneBranchReactiveDelta grid zone vFix θFix vTilde θTilde m := rfl
@[simp, grind =] lemma literalPostAttackReactiveInj_apply (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (qPre vFix θFix vTilde θTilde : Bus → ℝ) (m : Bus) :
    literalPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde m =
      qPre m + zoneBranchReactiveDelta grid zone vFix θFix vTilde θTilde m := rfl

/-- Shunt-complete post-attack active power injection update incorporating both
`grid.gShunt m * (vTilde m ^ 2 - vFix m ^ 2)` and `zoneBranchActiveDelta`. -/
noncomputable def repairedPostAttackActiveInj (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (pPre vFix θFix vTilde θTilde : Bus → ℝ) (m : Bus) : ℝ :=
  pPre m + grid.gShunt m * (vTilde m ^ 2 - vFix m ^ 2) +
    zoneBranchActiveDelta grid zone vFix θFix vTilde θTilde m
lemma repairedPostAttackActiveInj_def (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (pPre vFix θFix vTilde θTilde : Bus → ℝ) :
    repairedPostAttackActiveInj grid zone pPre vFix θFix vTilde θTilde = fun m ↦
      pPre m + grid.gShunt m * (vTilde m ^ 2 - vFix m ^ 2) +
        zoneBranchActiveDelta grid zone vFix θFix vTilde θTilde m := rfl
@[simp, grind =] lemma repairedPostAttackActiveInj_apply (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (pPre vFix θFix vTilde θTilde : Bus → ℝ) (m : Bus) :
    repairedPostAttackActiveInj grid zone pPre vFix θFix vTilde θTilde m =
      pPre m + grid.gShunt m * (vTilde m ^ 2 - vFix m ^ 2) +
        zoneBranchActiveDelta grid zone vFix θFix vTilde θTilde m := rfl

/-- Shunt-complete post-attack reactive power injection update incorporating both
`-grid.bShunt m * (vTilde m ^ 2 - vFix m ^ 2)` and `zoneBranchReactiveDelta`. -/
noncomputable def repairedPostAttackReactiveInj (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (qPre vFix θFix vTilde θTilde : Bus → ℝ) (m : Bus) : ℝ :=
  qPre m - grid.bShunt m * (vTilde m ^ 2 - vFix m ^ 2) +
    zoneBranchReactiveDelta grid zone vFix θFix vTilde θTilde m
lemma repairedPostAttackReactiveInj_def (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (qPre vFix θFix vTilde θTilde : Bus → ℝ) :
    repairedPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde = fun m ↦
      qPre m - grid.bShunt m * (vTilde m ^ 2 - vFix m ^ 2) +
        zoneBranchReactiveDelta grid zone vFix θFix vTilde θTilde m := rfl
@[simp, grind =] lemma repairedPostAttackReactiveInj_apply (grid : PiCircuitGrid Bus Branch)
    (zone : AttackZone Bus Branch) (qPre vFix θFix vTilde θTilde : Bus → ℝ) (m : Bus) :
    repairedPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde m =
      qPre m - grid.bShunt m * (vTilde m ^ 2 - vFix m ^ 2) +
        zoneBranchReactiveDelta grid zone vFix θFix vTilde θTilde m := rfl

end Definitions

section ExactnessAndSeparation

variable {Bus Branch : Type*} [Fintype Branch] [DecidableEq Bus]

private lemma sum_incident_delta_eq {s : Finset Branch} {src dst : Branch → Bus}
    {fTilde fFix tTilde tFix : Branch → ℝ} {m : Bus}
    (hZero : ∀ e : Branch, e ∉ s → fTilde e = fFix e ∧ tTilde e = tFix e) :
    ∑ e ∈ s, ((if src e = m then fTilde e - fFix e else 0) +
        (if dst e = m then tTilde e - tFix e else 0)) =
      (∑ e : Branch, ((if src e = m then fTilde e else 0) + (if dst e = m then tTilde e else 0))) -
        ∑ e : Branch, ((if src e = m then fFix e else 0) + (if dst e = m then tFix e else 0)) := by
  have hSub : ∑ e ∈ s, ((if src e = m then fTilde e - fFix e else 0) +
        (if dst e = m then tTilde e - tFix e else 0)) =
      ∑ e : Branch, ((if src e = m then fTilde e - fFix e else 0) +
        (if dst e = m then tTilde e - tFix e else 0)) := by
    refine Finset.sum_subset (Finset.subset_univ s) fun e _ he ↦ ?_
    obtain ⟨hf, ht⟩ := hZero e he
    rw [hf, ht, sub_self, sub_self, ite_self, ite_self, add_zero]
  rw [hSub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> ring

/-- **Exact AC balance of `repairedPostAttackActiveInj`** under locked exterior/boundary states. -/
theorem repairedPostAttackActiveInj_eq_nodalActiveInj {grid : PiCircuitGrid Bus Branch}
    {zone : AttackZone Bus Branch} {pPre vFix θFix vTilde θTilde : Bus → ℝ} {m : Bus}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    (hpPre : pPre m = grid.nodalActiveInj vFix θFix m) :
    repairedPostAttackActiveInj grid zone pPre vFix θFix vTilde θTilde m =
      grid.nodalActiveInj vTilde θTilde m := by
  rw [repairedPostAttackActiveInj_apply, hpPre, zoneBranchActiveDelta_apply,
    sum_incident_delta_eq (fun e he ↦ ⟨branchActiveFrom_eq_of_notMem_zoneBranches hWF hFix he,
      branchActiveTo_eq_of_notMem_zoneBranches hWF hFix he⟩),
    grid.nodalActiveInj_apply, grid.nodalActiveInj_apply]
  ring

/-- **Exact AC balance of `repairedPostAttackReactiveInj`** under locked exterior/boundary
states. -/
theorem repairedPostAttackReactiveInj_eq_nodalReactiveInj {grid : PiCircuitGrid Bus Branch}
    {zone : AttackZone Bus Branch} {qPre vFix θFix vTilde θTilde : Bus → ℝ} {m : Bus}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    (hqPre : qPre m = grid.nodalReactiveInj vFix θFix m) :
    repairedPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde m =
      grid.nodalReactiveInj vTilde θTilde m := by
  rw [repairedPostAttackReactiveInj_apply, hqPre, zoneBranchReactiveDelta_apply,
    sum_incident_delta_eq (fun e he ↦ ⟨branchReactiveFrom_eq_of_notMem_zoneBranches hWF hFix he,
      branchReactiveTo_eq_of_notMem_zoneBranches hWF hFix he⟩),
    grid.nodalReactiveInj_apply, grid.nodalReactiveInj_apply]
  ring

/-- **Necessary and sufficient criterion for exactness of `literalPostAttackActiveInj`**. -/
theorem literalPostAttackActiveInj_eq_nodalActiveInj_iff {grid : PiCircuitGrid Bus Branch}
    {zone : AttackZone Bus Branch} {pPre vFix θFix vTilde θTilde : Bus → ℝ} {m : Bus}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    (hpPre : pPre m = grid.nodalActiveInj vFix θFix m) :
    literalPostAttackActiveInj grid zone pPre vFix θFix vTilde θTilde m =
        grid.nodalActiveInj vTilde θTilde m ↔
      grid.gShunt m * (vTilde m ^ 2 - vFix m ^ 2) = 0 := by
  rw [← repairedPostAttackActiveInj_eq_nodalActiveInj hWF hFix hpPre,
    repairedPostAttackActiveInj_apply, literalPostAttackActiveInj_apply]
  constructor <;> intro h <;> linarith

/-- **Necessary and sufficient criterion for exactness of `literalPostAttackReactiveInj`**. -/
theorem literalPostAttackReactiveInj_eq_nodalReactiveInj_iff {grid : PiCircuitGrid Bus Branch}
    {zone : AttackZone Bus Branch} {qPre vFix θFix vTilde θTilde : Bus → ℝ} {m : Bus}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    (hqPre : qPre m = grid.nodalReactiveInj vFix θFix m) :
    literalPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde m =
        grid.nodalReactiveInj vTilde θTilde m ↔
      grid.bShunt m * (vTilde m ^ 2 - vFix m ^ 2) = 0 := by
  rw [← repairedPostAttackReactiveInj_eq_nodalReactiveInj hWF hFix hqPre,
    repairedPostAttackReactiveInj_apply, literalPostAttackReactiveInj_apply]
  constructor <;> intro h <;> linarith

/-- When `grid.gShunt m = 0`, `literalPostAttackActiveInj` equals
`grid.nodalActiveInj vTilde θTilde m`. -/
theorem literalPostAttackActiveInj_eq_nodalActiveInj_of_gShunt_eq_zero
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {pPre vFix θFix vTilde θTilde : Bus → ℝ} {m : Bus}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    (hpPre : pPre m = grid.nodalActiveInj vFix θFix m) (hgShunt : grid.gShunt m = 0) :
    literalPostAttackActiveInj grid zone pPre vFix θFix vTilde θTilde m =
      grid.nodalActiveInj vTilde θTilde m :=
  (literalPostAttackActiveInj_eq_nodalActiveInj_iff hWF hFix hpPre).mpr (by rw [hgShunt, zero_mul])

/-- When `grid.bShunt m = 0`, `literalPostAttackReactiveInj` equals
`grid.nodalReactiveInj vTilde θTilde m`. -/
theorem literalPostAttackReactiveInj_eq_nodalReactiveInj_of_bShunt_eq_zero
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {qPre vFix θFix vTilde θTilde : Bus → ℝ} {m : Bus}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    (hqPre : qPre m = grid.nodalReactiveInj vFix θFix m) (hbShunt : grid.bShunt m = 0) :
    literalPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde m =
      grid.nodalReactiveInj vTilde θTilde m :=
  (literalPostAttackReactiveInj_eq_nodalReactiveInj_iff hWF hFix hqPre).mpr
    (by rw [hbShunt, zero_mul])

/-- At any unselected or fixed-magnitude bus (`vTilde m = vFix m`), `literalPostAttackActiveInj`
equals `grid.nodalActiveInj vTilde θTilde m`. -/
theorem literalPostAttackActiveInj_eq_nodalActiveInj_of_v_eq
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {pPre vFix θFix vTilde θTilde : Bus → ℝ} {m : Bus}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    (hpPre : pPre m = grid.nodalActiveInj vFix θFix m) (hv : vTilde m = vFix m) :
    literalPostAttackActiveInj grid zone pPre vFix θFix vTilde θTilde m =
      grid.nodalActiveInj vTilde θTilde m :=
  (literalPostAttackActiveInj_eq_nodalActiveInj_iff hWF hFix hpPre).mpr
    (by rw [hv, sub_self, mul_zero])

/-- At any unselected or fixed-magnitude bus (`vTilde m = vFix m`), `literalPostAttackReactiveInj`
equals `grid.nodalReactiveInj vTilde θTilde m`. -/
theorem literalPostAttackReactiveInj_eq_nodalReactiveInj_of_v_eq
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {qPre vFix θFix vTilde θTilde : Bus → ℝ} {m : Bus}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    (hqPre : qPre m = grid.nodalReactiveInj vFix θFix m) (hv : vTilde m = vFix m) :
    literalPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde m =
      grid.nodalReactiveInj vTilde θTilde m :=
  (literalPostAttackReactiveInj_eq_nodalReactiveInj_iff hWF hFix hqPre).mpr
    (by rw [hv, sub_self, mul_zero])

/-- At every boundary bus `m ∈ zone.boundaryBuses`, `literalPostAttackActiveInj` equals
`grid.nodalActiveInj vTilde θTilde m`. -/
theorem literalPostAttackActiveInj_eq_nodalActiveInj_of_mem_boundaryBuses
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {pPre vFix θFix vTilde θTilde : Bus → ℝ} {m : Bus}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    (hpPre : pPre m = grid.nodalActiveInj vFix θFix m) (hm : m ∈ zone.boundaryBuses) :
    literalPostAttackActiveInj grid zone pPre vFix θFix vTilde θTilde m =
      grid.nodalActiveInj vTilde θTilde m :=
  literalPostAttackActiveInj_eq_nodalActiveInj_of_v_eq hWF hFix hpPre (hFix.eq_on_boundary hm).1

/-- At every boundary bus `m ∈ zone.boundaryBuses`, `literalPostAttackReactiveInj` equals
`grid.nodalReactiveInj vTilde θTilde m`. -/
theorem literalPostAttackReactiveInj_eq_nodalReactiveInj_of_mem_boundaryBuses
    {grid : PiCircuitGrid Bus Branch} {zone : AttackZone Bus Branch}
    {qPre vFix θFix vTilde θTilde : Bus → ℝ} {m : Bus}
    (hWF : zone.IsWellFormed grid) (hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde)
    (hqPre : qPre m = grid.nodalReactiveInj vFix θFix m) (hm : m ∈ zone.boundaryBuses) :
    literalPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde m =
      grid.nodalReactiveInj vTilde θTilde m :=
  literalPostAttackReactiveInj_eq_nodalReactiveInj_of_v_eq hWF hFix hqPre
    (hFix.eq_on_boundary hm).1

end ExactnessAndSeparation

end PostAttackInjectionUpdate

/-! ### 5. Standing-assumption shunt counterexample and benchmark witnesses -/

section CounterexamplesAndBenchmarks

/-- Concrete three-bus (`Fin 3`), two-branch (`Fin 2`) passive inductive $\Pi$-circuit grid
(`0 → 1 → 2`) with exterior normal bus `0`, fixed boundary bus `1`, and interior non-zero injection
bus `2` carrying a shunt capacitor bank `bShunt 2 = 1 / 2 > 0`. -/
noncomputable def shuntCounterexampleGrid : PiCircuitGrid (Fin 3) (Fin 2) where
  src e := if e = 0 then 0 else 1
  dst e := if e = 0 then 1 else 2
  g _ := 1; b _ := -4; bc _ := 1 / 10; gShunt _ := 0
  bShunt i := if i = 2 then 1 / 2 else 0

/-- Contiguous boundary-surrounded attack zone on `shuntCounterexampleGrid` (`zoneBuses = {1, 2}`,
`boundaryBuses = {1}`, `zeroInjBuses = ∅`, `zoneBranches = {1}`). -/
def shuntCounterexampleZone : AttackZone (Fin 3) (Fin 2) where
  zoneBuses := {1, 2}; boundaryBuses := {1}; zeroInjBuses := ∅; zoneBranches := {1}

/-- Pre-attack flat unit voltage profile `vFix = (1, 1, 1)` on `shuntCounterexampleGrid`. -/
def shuntCounterexampleVFix : Fin 3 → ℝ := fun _ ↦ 1

/-- Pre-attack zero phase-angle profile `θFix = (0, 0, 0)` on `shuntCounterexampleGrid`. -/
def shuntCounterexampleThetaFix : Fin 3 → ℝ := fun _ ↦ 0

/-- Post-attack voltage profile `vTilde = (1, 1, 21 / 20)` altering only interior bus `2`. -/
noncomputable def shuntCounterexampleVTilde : Fin 3 → ℝ := fun i ↦ if i = 2 then 21 / 20 else 1

/-- Post-attack phase-angle profile `θTilde = (0, 0, -π / 12)` altering only interior bus `2`. -/
noncomputable def shuntCounterexampleThetaTilde : Fin 3 → ℝ :=
  fun i ↦ if i = 2 then -(Real.pi / 12) else 0

/-- `shuntCounterexampleZone` is contiguous in `shuntCounterexampleGrid`. -/
theorem shuntCounterexampleZone_isContiguous :
    shuntCounterexampleZone.IsContiguous shuntCounterexampleGrid := by
  refine AttackZone.IsContiguous.of_exists_hub (c := (1 : Fin 3)) (by decide) fun i hi hne ↦ ?_
  fin_cases i
  · exact absurd hi (by decide)
  · exact (hne rfl).elim
  · exact ⟨by decide, 1, Or.inl ⟨rfl, rfl⟩⟩

/-- `shuntCounterexampleZone` satisfies `AttackZone.IsWellFormed` on `shuntCounterexampleGrid`. -/
theorem shuntCounterexampleZone_isWellFormed :
    shuntCounterexampleZone.IsWellFormed shuntCounterexampleGrid := by
  rw [AttackZone.isWellFormed_iff]
  refine ⟨by decide, by decide, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · fin_cases e
    · exact absurd he (by decide)
    · decide
  · fin_cases e
    · decide
    · exact absurd (by decide) he

/-- **Negative contiguity benchmark**: on `shuntCounterexampleGrid` (`0 — 1 — 2`), selecting the
disconnected endpoint pair `{0, 2}` fails `AttackZone.IsContiguous`. -/
theorem not_isContiguous_disconnectedPair_shuntCounterexampleGrid :
    ¬ ({ zoneBuses := {0, 2}, boundaryBuses := {0}, zeroInjBuses := ∅, zoneBranches := ∅ } :
        AttackZone (Fin 3) (Fin 2)).IsContiguous shuntCounterexampleGrid := by
  rw [AttackZone.isContiguous_iff]
  intro hConn
  let u₀ : (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := ⟨0, by decide⟩
  let u₂ : (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := ⟨2, by decide⟩
  have hSub :
      (gridGraph shuntCounterexampleGrid).induce (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) ≤ ⊥ := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hadj
    change (gridGraph shuntCounterexampleGrid).Adj i j at hadj
    rw [gridGraph_adj] at hadj
    obtain ⟨_, e, hEnds⟩ := hadj
    fin_cases e <;> fin_cases i <;> fin_cases j <;>
      simp [shuntCounterexampleGrid] at hi hj hEnds
  exact (by decide : u₀ ≠ u₂)
    (SimpleGraph.reachable_bot.mp ((hConn.preconnected u₀ u₂).mono hSub))

/-- **Standing-assumption shunt counterexample for literal post-attack reactive injection**:
on `shuntCounterexampleGrid` and `shuntCounterexampleZone`, all physical passivity bounds
(`0 < g`, `b < 0`, `0 ≤ bc`, `0 ≤ gShunt`, `bShunt 2 = 1 / 2 > 0`), topological conditions
(`IsContiguous`, `IsWellFormed`, `IsOutsideInteriorFixed`), operational voltage bounds
(`[9 / 10, 11 / 10]`), branch angle-difference bounds (`|Δθ| ≤ π / 6`), and nonzero pre-attack
boundary/interior injections hold, yet `literalPostAttackReactiveInj` at interior bus `2` differs
from `grid.nodalReactiveInj vTilde θTilde 2` (with exact discrepancy `-41 / 800`), whereas
`repairedPostAttackReactiveInj` matches `grid.nodalReactiveInj vTilde θTilde 2` exactly. -/
theorem erratum3_literal_eq3_shunt_counterexample :
    let grid := shuntCounterexampleGrid
    let zone := shuntCounterexampleZone
    let vFix := shuntCounterexampleVFix
    let θFix := shuntCounterexampleThetaFix
    let vTilde := shuntCounterexampleVTilde
    let θTilde := shuntCounterexampleThetaTilde
    let qPre := grid.nodalReactiveInj vFix θFix
    zone.IsContiguous grid ∧ zone.IsWellFormed grid ∧
      IsOutsideInteriorFixed zone vFix θFix vTilde θTilde ∧
      (0 : Fin 3) ∉ zone.zoneBuses ∧ (1 : Fin 3) ∈ zone.boundaryBuses ∧
      (2 : Fin 3) ∈ zone.interiorBuses ∧ (2 : Fin 3) ∈ zone.nonZeroInjBuses ∧
      grid.bShunt 2 = 1 / 2 ∧ qPre 1 ≠ 0 ∧ qPre 2 ≠ 0 ∧
      (∀ e : Fin 2, 0 < grid.g e ∧ grid.b e < 0 ∧ 0 ≤ grid.bc e) ∧
      (∀ i : Fin 3, 0 ≤ grid.gShunt i) ∧
      (∀ i : Fin 3, 9 / 10 ≤ vFix i ∧ vFix i ≤ 11 / 10) ∧
      (∀ i : Fin 3, 9 / 10 ≤ vTilde i ∧ vTilde i ≤ 11 / 10) ∧
      (∀ e : Fin 2, |θFix (grid.src e) - θFix (grid.dst e)| ≤ Real.pi / 6) ∧
      (∀ e : Fin 2, |θTilde (grid.src e) - θTilde (grid.dst e)| ≤ Real.pi / 6) ∧
      repairedPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde 2 =
        grid.nodalReactiveInj vTilde θTilde 2 ∧
      repairedPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde 2 -
          literalPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde 2 = -(41 / 800) ∧
      literalPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde 2 ≠
        grid.nodalReactiveInj vTilde θTilde 2 := by
  intro grid zone vFix θFix vTilde θTilde qPre
  have hWF : zone.IsWellFormed grid := shuntCounterexampleZone_isWellFormed
  have hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde := fun i hi ↦ by
    fin_cases i
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd (by decide) hi
  have hqPre1 : qPre 1 ≠ 0 := by
    simp only [qPre, PiCircuitGrid.nodalReactiveInj_apply, Fin.sum_univ_two,
      PiCircuitGrid.branchReactiveFrom_apply, PiCircuitGrid.branchReactiveTo_apply,
      polarReactiveFlow_def, grid, shuntCounterexampleGrid, vFix, shuntCounterexampleVFix,
      θFix, shuntCounterexampleThetaFix]; norm_num
  have hqPre2 : qPre 2 ≠ 0 := by
    simp only [qPre, PiCircuitGrid.nodalReactiveInj_apply, Fin.sum_univ_two,
      PiCircuitGrid.branchReactiveFrom_apply, PiCircuitGrid.branchReactiveTo_apply,
      polarReactiveFlow_def, grid, shuntCounterexampleGrid, vFix, shuntCounterexampleVFix,
      θFix, shuntCounterexampleThetaFix]; norm_num
  have hRepaired : repairedPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde 2 =
      grid.nodalReactiveInj vTilde θTilde 2 :=
    repairedPostAttackReactiveInj_eq_nodalReactiveInj hWF hFix rfl
  have hGap : repairedPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde 2 -
      literalPostAttackReactiveInj grid zone qPre vFix θFix vTilde θTilde 2 = -(41 / 800) := by
    rw [repairedPostAttackReactiveInj_apply, literalPostAttackReactiveInj_apply]
    have hb2 : grid.bShunt 2 = 1 / 2 := rfl
    have hvT2 : vTilde 2 = 21 / 20 := ite_eq_left rfl
    have hvF2 : vFix 2 = 1 := rfl
    rw [hb2, hvT2, hvF2]; norm_num
  have hPiPos : 0 < Real.pi := Real.pi_pos
  have hPass : ∀ e : Fin 2, 0 < grid.g e ∧ grid.b e < 0 ∧ 0 ≤ grid.bc e := fun _ ↦ by
    simp only [grid, shuntCounterexampleGrid]; norm_num
  have hVFixBds : ∀ i : Fin 3, 9 / 10 ≤ vFix i ∧ vFix i ≤ 11 / 10 := fun _ ↦ by
    simp only [vFix, shuntCounterexampleVFix]; norm_num
  have hVTildeBds : ∀ i : Fin 3, 9 / 10 ≤ vTilde i ∧ vTilde i ≤ 11 / 10 := fun i ↦ by
    fin_cases i <;> simp [vTilde, shuntCounterexampleVTilde] <;> norm_num
  have hAngFix : ∀ e : Fin 2, |θFix (grid.src e) - θFix (grid.dst e)| ≤ Real.pi / 6 := fun _ ↦ by
    simp only [θFix, shuntCounterexampleThetaFix, sub_self, abs_zero]; linarith
  have hAngTilde : ∀ e : Fin 2, |θTilde (grid.src e) - θTilde (grid.dst e)| ≤ Real.pi / 6 := by
    intro e; fin_cases e
    · change |θTilde (grid.src 0) - θTilde (grid.dst 0)| ≤ Real.pi / 6
      simp only [grid, shuntCounterexampleGrid, θTilde, shuntCounterexampleThetaTilde]
      norm_num; linarith
    · change |θTilde (grid.src 1) - θTilde (grid.dst 1)| ≤ Real.pi / 6
      have hDiff : θTilde (grid.src 1) - θTilde (grid.dst 1) = Real.pi / 12 := by
        simp [grid, shuntCounterexampleGrid, θTilde, shuntCounterexampleThetaTilde]
      rw [hDiff, abs_of_pos (by linarith)]; linarith
  exact ⟨shuntCounterexampleZone_isContiguous, hWF, hFix, by decide, by decide, by decide,
    by decide, rfl, hqPre1, hqPre2, hPass, fun _ ↦ le_rfl, hVFixBds, hVTildeBds, hAngFix,
    hAngTilde, hRepaired, hGap, by linarith⟩

/-- **Sharpness of the lossless hypothesis in `sum_zoneBuses_nodalActiveInj_eq_of_lossless`**: on
`shuntCounterexampleGrid` (`g = 1 > 0`), tie-line active transfers remain equal yet post-attack
zonal active injection strictly exceeds pre-attack zonal active injection. -/
theorem sum_zoneBuses_nodalActiveInj_ne_on_shuntCounterexample :
    let grid := shuntCounterexampleGrid
    let zone := shuntCounterexampleZone
    let vFix := shuntCounterexampleVFix
    let θFix := shuntCounterexampleThetaFix
    let vTilde := shuntCounterexampleVTilde
    let θTilde := shuntCounterexampleThetaTilde
    interRegionalActiveTransfer grid zone vTilde θTilde =
        interRegionalActiveTransfer grid zone vFix θFix ∧
      ∑ i ∈ zone.zoneBuses, grid.nodalActiveInj vFix θFix i <
        ∑ i ∈ zone.zoneBuses, grid.nodalActiveInj vTilde θTilde i ∧
      ∑ i ∈ zone.zoneBuses, grid.nodalActiveInj vTilde θTilde i ≠
        ∑ i ∈ zone.zoneBuses, grid.nodalActiveInj vFix θFix i := by
  intro grid zone vFix θFix vTilde θTilde
  have hWF : zone.IsWellFormed grid := shuntCounterexampleZone_isWellFormed
  have hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde := fun i hi ↦ by
    fin_cases i
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd (by decide) hi
  have hTie := interRegionalActiveTransfer_eq grid zone hWF hFix
  have hDiff := sum_zoneBuses_nodalActiveInj_sub grid zone hWF hFix
  have hIntShunt : ∑ i ∈ zone.interiorBuses, grid.gShunt i * (vTilde i ^ 2 - vFix i ^ 2) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [grid, shuntCounterexampleGrid]
  have hNormFix : ‖polarPhasor (vFix (grid.src 1)) (θFix (grid.src 1)) -
      polarPhasor (vFix (grid.dst 1)) (θFix (grid.dst 1))‖ ^ 2 = 0 := by
    simp [vFix, shuntCounterexampleVFix, θFix, shuntCounterexampleThetaFix]
  have hNormPos : 0 < ‖polarPhasor (vTilde (grid.src 1)) (θTilde (grid.src 1)) -
      polarPhasor (vTilde (grid.dst 1)) (θTilde (grid.dst 1))‖ ^ 2 := by
    have hN1 : ‖polarPhasor (vTilde (grid.src 1)) (θTilde (grid.src 1))‖ = 1 := by
      rw [norm_polarPhasor (by simp [grid, shuntCounterexampleGrid, vTilde,
        shuntCounterexampleVTilde])]
      simp [grid, shuntCounterexampleGrid, vTilde, shuntCounterexampleVTilde]
    have hN2 : ‖polarPhasor (vTilde (grid.dst 1)) (θTilde (grid.dst 1))‖ = 21 / 20 := by
      rw [norm_polarPhasor (by simp [grid, shuntCounterexampleGrid, vTilde,
        shuntCounterexampleVTilde]; norm_num)]
      simp [grid, shuntCounterexampleGrid, vTilde, shuntCounterexampleVTilde]
    have hTri := norm_sub_norm_le (polarPhasor (vTilde (grid.dst 1)) (θTilde (grid.dst 1)))
      (polarPhasor (vTilde (grid.src 1)) (θTilde (grid.src 1)))
    rw [norm_sub_rev, hN2, hN1] at hTri
    exact sq_pos_of_pos (by linarith)
  have hBranches : ∑ e ∈ zone.zoneBranches, grid.g e *
      (‖polarPhasor (vTilde (grid.src e)) (θTilde (grid.src e)) -
          polarPhasor (vTilde (grid.dst e)) (θTilde (grid.dst e))‖ ^ 2 -
        ‖polarPhasor (vFix (grid.src e)) (θFix (grid.src e)) -
          polarPhasor (vFix (grid.dst e)) (θFix (grid.dst e))‖ ^ 2) =
      ‖polarPhasor (vTilde (grid.src 1)) (θTilde (grid.src 1)) -
        polarPhasor (vTilde (grid.dst 1)) (θTilde (grid.dst 1))‖ ^ 2 := by
    change ∑ e ∈ ({1} : Finset (Fin 2)), _ = _
    rw [Finset.sum_singleton, hNormFix, sub_zero]; simp [grid, shuntCounterexampleGrid]
  have hStrict : ∑ i ∈ zone.zoneBuses, grid.nodalActiveInj vFix θFix i <
      ∑ i ∈ zone.zoneBuses, grid.nodalActiveInj vTilde θTilde i := by linarith
  exact ⟨hTie, hStrict, hStrict.ne'⟩

/-- Concrete four-bus (`Fin 4`), three-branch (`Fin 3`) lossless inductive $\Pi$-circuit path
(`0 → 1 → 2 → 3`) with exterior normal bus `0`, boundary bus `1`, interior zero-injection transit
bus `2`, and interior non-zero injection bus `3`. -/
noncomputable def zeroInjBenchmarkGrid : PiCircuitGrid (Fin 4) (Fin 3) where
  src e := if e = 0 then 0 else if e = 1 then 1 else 2
  dst e := if e = 0 then 1 else if e = 1 then 2 else 3
  g _ := 0; b _ := -4; bc _ := 0; gShunt _ := 0; bShunt _ := 0

@[simp] lemma zeroInjBenchmarkGrid_src (e : Fin 3) :
    zeroInjBenchmarkGrid.src e = if e = 0 then 0 else if e = 1 then 1 else 2 := rfl
@[simp] lemma zeroInjBenchmarkGrid_dst (e : Fin 3) :
    zeroInjBenchmarkGrid.dst e = if e = 0 then 1 else if e = 1 then 2 else 3 := rfl
@[simp] lemma zeroInjBenchmarkGrid_g (e : Fin 3) : zeroInjBenchmarkGrid.g e = 0 := rfl
@[simp] lemma zeroInjBenchmarkGrid_b (e : Fin 3) : zeroInjBenchmarkGrid.b e = -4 := rfl
@[simp] lemma zeroInjBenchmarkGrid_bc (e : Fin 3) : zeroInjBenchmarkGrid.bc e = 0 := rfl
@[simp] lemma zeroInjBenchmarkGrid_gShunt (i : Fin 4) : zeroInjBenchmarkGrid.gShunt i = 0 := rfl
@[simp] lemma zeroInjBenchmarkGrid_bShunt (i : Fin 4) : zeroInjBenchmarkGrid.bShunt i = 0 := rfl

/-- Attack zone on `zeroInjBenchmarkGrid` with `zoneBuses = {1, 2, 3}`, `boundaryBuses = {1}`,
nonempty interior zero-injection bus set `zeroInjBuses = {2}`, and internal branches `{1, 2}`. -/
def zeroInjBenchmarkZone : AttackZone (Fin 4) (Fin 3) where
  zoneBuses := {1, 2, 3}; boundaryBuses := {1}; zeroInjBuses := {2}; zoneBranches := {1, 2}

/-- **Non-vacuous zero-injection attack-zone benchmark witness**: on `zeroInjBenchmarkGrid` and
`zeroInjBenchmarkZone`, `zeroInjBuses = {2}` is nonempty, `IsContiguous` and `IsWellFormed` hold,
and the post-attack state `vTilde = (1, 1, cos(π / 6), 1)`, `θTilde = (0, 0, -π / 6, -π / 3)` keeps
exterior and boundary states fixed, satisfies `[4 / 5, 6 / 5]` voltage bounds and `|Δθ| ≤ π / 6`
branch angle-difference bounds, preserves exact zero active and reactive nodal injections at
zero-injection bus `2`, induces active flow `√3 > 0` on branch `2`, and preserves the zonal
active-injection sum across `nonZeroInjBuses`. -/
theorem zeroInjBenchmark_witness :
    let grid := zeroInjBenchmarkGrid
    let zone := zeroInjBenchmarkZone
    let vFix : Fin 4 → ℝ := fun _ ↦ 1
    let θFix : Fin 4 → ℝ := fun _ ↦ 0
    let vTilde : Fin 4 → ℝ := fun i ↦ if i = 2 then Real.cos (Real.pi / 6) else 1
    let θTilde : Fin 4 → ℝ :=
      fun i ↦ if i = 2 then -(Real.pi / 6) else if i = 3 then -(Real.pi / 3) else 0
    zone.IsContiguous grid ∧ zone.IsWellFormed grid ∧ zone.zeroInjBuses.Nonempty ∧
      IsOutsideInteriorFixed zone vFix θFix vTilde θTilde ∧
      (∀ i : Fin 4, 4 / 5 ≤ vTilde i ∧ vTilde i ≤ 6 / 5) ∧
      (∀ e : Fin 3, |θTilde (grid.src e) - θTilde (grid.dst e)| ≤ Real.pi / 6) ∧
      (∀ i ∈ zone.zeroInjBuses,
        grid.nodalActiveInj vFix θFix i = 0 ∧ grid.nodalReactiveInj vFix θFix i = 0 ∧
          grid.nodalActiveInj vTilde θTilde i = 0 ∧ grid.nodalReactiveInj vTilde θTilde i = 0) ∧
      grid.branchActiveFrom vTilde θTilde 2 = Real.sqrt 3 ∧
      ∑ i ∈ zone.nonZeroInjBuses, grid.nodalActiveInj vTilde θTilde i =
        ∑ i ∈ zone.nonZeroInjBuses, grid.nodalActiveInj vFix θFix i := by
  intro grid zone vFix θFix vTilde θTilde
  have hContig : zone.IsContiguous grid := by
    refine AttackZone.IsContiguous.of_exists_hub (c := (2 : Fin 4)) (by decide) fun i hi hne ↦ ?_
    fin_cases i
    · exact absurd hi (by decide)
    · exact ⟨by decide, 1, Or.inr ⟨rfl, rfl⟩⟩
    · exact (hne rfl).elim
    · exact ⟨by decide, 2, Or.inl ⟨rfl, rfl⟩⟩
  have hWF : zone.IsWellFormed grid := by
    rw [AttackZone.isWellFormed_iff]
    refine ⟨by decide, by decide, fun e he ↦ ?_, fun e he ↦ ?_⟩
    · fin_cases e
      · exact absurd he (by decide)
      · decide
      · decide
    · fin_cases e
      · decide
      · exact absurd (by decide) he
      · exact absurd (by decide) he
  have hFix : IsOutsideInteriorFixed zone vFix θFix vTilde θTilde := fun i hi ↦ by
    fin_cases i
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd (by decide) hi
    · exact absurd (by decide) hi
  have hZero2 : grid.nodalActiveInj vFix θFix 2 = 0 ∧ grid.nodalReactiveInj vFix θFix 2 = 0 ∧
      grid.nodalActiveInj vTilde θTilde 2 = 0 ∧ grid.nodalReactiveInj vTilde θTilde 2 = 0 := by
    refine ⟨by simp [PiCircuitGrid.nodalActiveInj_apply, grid, zeroInjBenchmarkGrid, vFix, θFix],
      by simp [PiCircuitGrid.nodalReactiveInj_apply, grid, zeroInjBenchmarkGrid, vFix, θFix],
      ?_, ?_⟩
    · simp only [PiCircuitGrid.nodalActiveInj_apply, Fin.sum_univ_three,
        PiCircuitGrid.branchActiveFrom_apply, PiCircuitGrid.branchActiveTo_apply,
        polarActiveFlow_def, grid, zeroInjBenchmarkGrid, vTilde, θTilde]
      norm_num [show -(Real.pi / 6) - 0 = -(Real.pi / 6) by ring,
        show -(Real.pi / 6) - -(Real.pi / 3) = Real.pi / 6 by ring, Real.sin_neg]
    · simp only [PiCircuitGrid.nodalReactiveInj_apply, Fin.sum_univ_three,
        PiCircuitGrid.branchReactiveFrom_apply, PiCircuitGrid.branchReactiveTo_apply,
        polarReactiveFlow_def, grid, zeroInjBenchmarkGrid, vTilde, θTilde]
      norm_num [show -(Real.pi / 6) - 0 = -(Real.pi / 6) by ring,
        show -(Real.pi / 6) - -(Real.pi / 3) = Real.pi / 6 by ring, Real.cos_neg]; ring
  have hZeroAll : ∀ i ∈ zone.zeroInjBuses,
      grid.nodalActiveInj vFix θFix i = 0 ∧ grid.nodalReactiveInj vFix θFix i = 0 ∧
        grid.nodalActiveInj vTilde θTilde i = 0 ∧ grid.nodalReactiveInj vTilde θTilde i = 0 :=
    fun i hi ↦ (Finset.mem_singleton.mp hi) ▸ hZero2
  have hPiPos : 0 < Real.pi := Real.pi_pos
  have hVBds : ∀ i : Fin 4, 4 / 5 ≤ vTilde i ∧ vTilde i ≤ 6 / 5 := by
    have hLo : (8 / 5 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    have hHi : Real.sqrt 3 ≤ 12 / 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    intro i; fin_cases i
    · simp [vTilde]; norm_num
    · simp [vTilde]; norm_num
    · change 4 / 5 ≤ vTilde 2 ∧ vTilde 2 ≤ 6 / 5
      simp only [vTilde, ↓reduceIte, Real.cos_pi_div_six]; exact ⟨by linarith, by linarith⟩
    · simp [vTilde]; norm_num
  have hAngBds : ∀ e : Fin 3, |θTilde (grid.src e) - θTilde (grid.dst e)| ≤ Real.pi / 6 := by
    intro e; fin_cases e
    · change |θTilde (grid.src 0) - θTilde (grid.dst 0)| ≤ Real.pi / 6
      simp only [grid, zeroInjBenchmarkGrid, θTilde]; norm_num; linarith
    · change |θTilde (grid.src 1) - θTilde (grid.dst 1)| ≤ Real.pi / 6
      have h1 : θTilde (grid.src 1) - θTilde (grid.dst 1) = Real.pi / 6 := by
        simp [grid, zeroInjBenchmarkGrid, θTilde]
      rw [h1, abs_of_pos (by linarith)]
    · change |θTilde (grid.src 2) - θTilde (grid.dst 2)| ≤ Real.pi / 6
      have h2 : θTilde (grid.src 2) - θTilde (grid.dst 2) = Real.pi / 6 := by
        simp only [grid, zeroInjBenchmarkGrid, θTilde]; norm_num; ring
      rw [h2, abs_of_pos (by linarith)]
  have hFlow2 : grid.branchActiveFrom vTilde θTilde 2 = Real.sqrt 3 := by
    rw [PiCircuitGrid.branchActiveFrom_apply, polarActiveFlow_def]
    have hSrc : grid.src 2 = 2 := rfl
    have hDst : grid.dst 2 = 3 := rfl
    rw [hSrc, hDst]
    simp only [grid, zeroInjBenchmarkGrid, vTilde, θTilde]; norm_num
    rw [show -(Real.pi / 6) + Real.pi / 3 = Real.pi / 6 by ring, Real.sin_pi_div_six]; ring
  exact ⟨hContig, hWF, ⟨2, by decide⟩, hFix, hVBds, hAngBds, hZeroAll, hFlow2,
    sum_nonZeroInjBuses_nodalActiveInj_eq_of_lossless grid zone hWF hFix (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun i hi ↦ (hZeroAll i hi).1) (fun i hi ↦ (hZeroAll i hi).2.2.1)⟩

end CounterexamplesAndBenchmarks

end Papers.arxiv_2409_18331
