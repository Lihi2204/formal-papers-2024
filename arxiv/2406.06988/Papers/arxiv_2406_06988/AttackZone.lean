module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Iranpour, Mohammad Rasoul
   Narimani, "AC False Data Injection Attacks in Power Systems: Design and Optimization",
   arXiv:2406.06988v2, https://arxiv.org/abs/2406.06988v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06988.PiPowerFlow

/-!
# Attack-Zone Topology, Boundary Confinement, and Nodal Balance Updates

Formalization of Section II of Iranpour and Narimani,
*AC False Data Injection Attacks in Power Systems: Design and Optimization* (`arXiv:2406.06988v2`),
built on `Papers.arxiv_2406_06988.PiPowerFlow` under standard Lean axioms.

## Main declarations

1. **Bad-data-detection residual and stealthy attack characterization (§1)**:
   - `Papers.arxiv_2406_06988.bddResidual`,
     `Papers.arxiv_2406_06988.stealthyAttackResidual_eq`,
     `Papers.arxiv_2406_06988.stealthyAttackResidual_norm_eq`,
     `Papers.arxiv_2406_06988.isResidualWithin_bddAttack_iff`.
   - `Papers.arxiv_2406_06988.vector_a_norm_counterexample`.
2. **Attack-zone enclosure and boundary confinement (§2)**:
   - `Papers.arxiv_2406_06988.IsEnclosedAttackZone`,
     `Papers.arxiv_2406_06988.attackBranches`,
     `Papers.arxiv_2406_06988.IsBoundaryConfined`.
   - External branch invariance (`piFromCurrent_eq_of_notMem_attackBranches`,
     `piToCurrent_eq_of_notMem_attackBranches`, `piFromActive_eq_of_notMem_attackBranches`,
     `piToActive_eq_of_notMem_attackBranches`, `piFromReactive_eq_of_notMem_attackBranches`,
     `piToReactive_eq_of_notMem_attackBranches`).
   - Normal-bus nodal injection invariance (`nodalPiOutCurrent_eq_of_notMem_attackBuses`,
     `nodalPiOutActive_eq_of_notMem_attackBuses`,
     `nodalPiOutReactive_eq_of_notMem_attackBuses`).
3. **Nodal update formulas and zero-injection balance (§3)**:
   - `Papers.arxiv_2406_06988.attackBranchOutActiveDiff`,
     `Papers.arxiv_2406_06988.attackBranchOutReactiveDiff`.
   - `Papers.arxiv_2406_06988.nodalPiOutActive_sub_eq_attackBranches`,
     `Papers.arxiv_2406_06988.nodalPiOutActive_boundary_sub_eq`,
     `Papers.arxiv_2406_06988.nodalPiOutReactive_sub_eq_attackBranches`,
     `Papers.arxiv_2406_06988.nodalPiOutReactive_boundary_sub_eq`.
   - `Papers.arxiv_2406_06988.sum_attackBuses_nodalPiOutActive_sub_eq`,
     `Papers.arxiv_2406_06988.sum_attackBuses_nodalPiOutReactive_sub_eq`,
     `Papers.arxiv_2406_06988.IsZeroInjBalanced`.
4. **Illustrative 6-bus network and source discrepancy witnesses (§4)**:
   - `Papers.arxiv_2406_06988.sixBus_attackZone_witness`,
     `Papers.arxiv_2406_06988.zeroInj_twoWay_sum_counterexample`,
     `Papers.arxiv_2406_06988.nonZeroInj_twoWay_boundary_counterexample`.

## Source correspondence

Anchored to `main.tex` (Section II):
- Eqs. (1)–(2): §1 (`bddResidual`, `stealthyAttackResidual_eq`, `isResidualWithin_bddAttack_iff`).
- Section II-A: §2 (`IsEnclosedAttackZone`, `attackBranches`, `IsBoundaryConfined`, external
  branch and normal-bus invariance theorems).
- Section II-B and Eqs. (13a)–(13b): §3 (`attackBranchOutActiveDiff`,
  `attackBranchOutReactiveDiff`, nodal and boundary update formulas, attack-zone loss conservation,
  and `IsZeroInjBalanced`), together with the 6-bus network of Figure 1 in §4.

## Formalization notes

1. **Eq. (2) (scalar norm vs. vector difference)**: Eq. (2) writes
   `a = ‖h(x_attack) - h(x)‖` (a scalar norm) instead of the vector difference
   `a = h(x_attack) - h(x)` required for cancellation in Eq. (1); witnessed by
   `vector_a_norm_counterexample`.
2. **Section II-B item 1 (two-way sum at zero-injection bus 1)**: the equation sums both sending
   and receiving flows `p~_{1,2} + p~_{2,1} + ...`, which equals total active branch losses and is
   strictly positive under positive series conductances (`0 < g`), rather than the algebraic sum of
   outgoing flows at bus 1; witnessed by `zeroInj_twoWay_sum_counterexample` and repaired by
   `IsZeroInjBalanced` (`nodalPiOutActive = 0`).
3. **Section II-B item 2 (two-way difference at boundary bus 4)**: the update writes
   `P~_4 = P_4 + (p~_{1,4} + p~_{4,1} - p_{1,4} - p_{4,1})`, adding the branch-loss change rather
   than the change in outgoing flow from bus 4 (`attackBranchOutActiveDiff`); witnessed by
   `nonZeroInj_twoWay_boundary_counterexample` and repaired by `nodalPiOutActive_boundary_sub_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06988

open PiPowerFlow

/-! ### 1. BDD Residual and Stealthy Attack Characterization -/

section BddResidual

/-- Measurement residual `z - h x` for observation vector `z`, nonlinear measurement map
`h : X → E`, and state vector `x : X`. -/
def bddResidual {X E : Type*} [Sub E] (h : X → E) (z : E) (x : X) : E :=
  z - h x

theorem bddResidual_def {X E : Type*} [Sub E] (h : X → E) (z : E) (x : X) :
    bddResidual h z x = z - h x := rfl

@[simp, grind =]
theorem bddResidual_apply {X E : Type*} [Sub E] (h : X → E) (z : E) (x : X) :
    bddResidual h z x = z - h x := rfl

/-- In any additive commutative group, the corrupted residual at attacked state `x'` equals the
uncorrupted residual at state `x` if and only if the attack vector satisfies `a = h x' - h x`. -/
theorem stealthyAttackResidual_eq {X E : Type*} [AddCommGroup E] (h : X → E) (z a : E)
    (x x' : X) :
    bddResidual h (z + a) x' = bddResidual h z x ↔ a = h x' - h x := by
  simp only [bddResidual_apply]
  exact residual_under_attack_sub_eq z a (h x') (h x)

/-- Under a state-consistent attack `a = h x' - h x`, the residual norm is preserved identically. -/
theorem stealthyAttackResidual_norm_eq {X E : Type*} [SeminormedAddCommGroup E] (h : X → E)
    (z : E) {a : E} {x x' : X} (ha : a = h x' - h x) :
    ‖bddResidual h (z + a) x'‖ = ‖bddResidual h z x‖ := by
  simp only [bddResidual_apply]
  exact (residual_under_attack_eq z ha).2

/-- Bad-data-detection equivalence for `bddResidual` and `IsResidualWithin`: an attack vector
`a = h x' - h x` passes residual threshold `τ` at `x'` if and only if `z` passes at `x`. -/
theorem isResidualWithin_bddAttack_iff {X E : Type*} [SeminormedAddCommGroup E] (h : X → E)
    (z : E) {a : E} {x x' : X} (ha : a = h x' - h x) (τ : ℝ) :
    IsResidualWithin h (z + a) x' τ ↔ IsResidualWithin h z x τ :=
  isResidualWithin_attack_iff h z ha τ

/-- Counterexample showing that defining the scalar-valued attack `a = ‖h x' - h x‖` fails to
preserve the measurement residual or evade bad-data detection even on `ℝ` with `h = id`. -/
theorem vector_a_norm_counterexample :
    let h : ℝ → ℝ := id
    let z : ℝ := 2
    let x : ℝ := 1
    let x' : ℝ := 0
    let a : ℝ := ‖h x' - h x‖
    let τ : ℝ := 1
    IsResidualWithin h z x τ ∧ ¬ IsResidualWithin h (z + a) x' τ ∧
      bddResidual h (z + a) x' ≠ bddResidual h z x := by
  intro h z x x' a τ
  have ha : a = 1 := by
    simp [a, h, x, x']
  refine ⟨?_, ?_, ?_⟩
  · rw [isResidualWithin_iff]
    norm_num [h, z, x, τ]
  · rw [isResidualWithin_iff]
    rw [ha]
    norm_num [h, z, x', τ]
  · rw [bddResidual_apply, bddResidual_apply, ha]
    norm_num [h, z, x, x']

end BddResidual

/-! ### 2. Attack-Zone Topology and Boundary Confinement -/

section AttackZoneTopology

/-- An attack zone `(attackBuses, boundaryBuses)` is enclosed when `boundaryBuses ⊆ attackBuses`
and every branch incident to an interior bus in `attackBuses \ boundaryBuses` has both endpoints
inside `attackBuses`. -/
def IsEnclosedAttackZone {V E : Type*} [DecidableEq V] (fromNode toNode : E → V)
    (attackBuses boundaryBuses : Finset V) : Prop :=
  boundaryBuses ⊆ attackBuses ∧
    ∀ e : E, (fromNode e ∈ attackBuses \ boundaryBuses ∨ toNode e ∈ attackBuses \ boundaryBuses) →
      fromNode e ∈ attackBuses ∧ toNode e ∈ attackBuses

theorem isEnclosedAttackZone_def {V E : Type*} [DecidableEq V] (fromNode toNode : E → V)
    (attackBuses boundaryBuses : Finset V) :
    IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses =
      (boundaryBuses ⊆ attackBuses ∧
        ∀ e : E,
          (fromNode e ∈ attackBuses \ boundaryBuses ∨ toNode e ∈ attackBuses \ boundaryBuses) →
            fromNode e ∈ attackBuses ∧ toNode e ∈ attackBuses) := rfl

theorem isEnclosedAttackZone_iff {V E : Type*} [DecidableEq V] (fromNode toNode : E → V)
    (attackBuses boundaryBuses : Finset V) :
    IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses ↔
      (boundaryBuses ⊆ attackBuses ∧
        ∀ e : E,
          (fromNode e ∈ attackBuses \ boundaryBuses ∨ toNode e ∈ attackBuses \ boundaryBuses) →
            fromNode e ∈ attackBuses ∧ toNode e ∈ attackBuses) := .rfl

theorem IsEnclosedAttackZone.boundary_subset {V E : Type*} [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses) :
    boundaryBuses ⊆ attackBuses :=
  henc.1

theorem IsEnclosedAttackZone.endpoints_mem {V E : Type*} [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses) {e : E}
    (hmem : fromNode e ∈ attackBuses \ boundaryBuses ∨ toNode e ∈ attackBuses \ boundaryBuses) :
    fromNode e ∈ attackBuses ∧ toNode e ∈ attackBuses :=
  henc.2 e hmem

/-- Branches inside the attack zone: edges with both endpoints in `attackBuses` and at least one
non-boundary endpoint (`∉ boundaryBuses`). -/
def attackBranches {V E : Type*} [Fintype E] [DecidableEq V] (fromNode toNode : E → V)
    (attackBuses boundaryBuses : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦
    (fromNode e ∈ attackBuses ∧ toNode e ∈ attackBuses) ∧
      (fromNode e ∉ boundaryBuses ∨ toNode e ∉ boundaryBuses)

theorem attackBranches_def {V E : Type*} [Fintype E] [DecidableEq V] (fromNode toNode : E → V)
    (attackBuses boundaryBuses : Finset V) :
    attackBranches fromNode toNode attackBuses boundaryBuses =
      Finset.univ.filter fun e ↦
        (fromNode e ∈ attackBuses ∧ toNode e ∈ attackBuses) ∧
          (fromNode e ∉ boundaryBuses ∨ toNode e ∉ boundaryBuses) := rfl

@[simp, grind =]
theorem mem_attackBranches_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (attackBuses boundaryBuses : Finset V) (e : E) :
    e ∈ attackBranches fromNode toNode attackBuses boundaryBuses ↔
      (fromNode e ∈ attackBuses ∧ toNode e ∈ attackBuses) ∧
        (fromNode e ∉ boundaryBuses ∨ toNode e ∉ boundaryBuses) := by
  simp [attackBranches_def]

/-- In an enclosed attack zone, an edge outside `attackBranches` cannot have either endpoint in
the interior `attackBuses \ boundaryBuses`. -/
theorem IsEnclosedAttackZone.not_interior_of_notMem_attackBranches {V E : Type*} [Fintype E]
    [DecidableEq V] {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses) {e : E}
    (he : e ∉ attackBranches fromNode toNode attackBuses boundaryBuses) :
    fromNode e ∉ attackBuses \ boundaryBuses ∧ toNode e ∉ attackBuses \ boundaryBuses := by
  rw [mem_attackBranches_iff] at he
  constructor
  · intro hf
    have hend := henc.endpoints_mem (Or.inl hf)
    have hfnb : fromNode e ∉ boundaryBuses := (Finset.mem_sdiff.mp hf).2
    exact he ⟨hend, Or.inl hfnb⟩
  · intro ht
    have hend := henc.endpoints_mem (Or.inr ht)
    have htnb : toNode e ∉ boundaryBuses := (Finset.mem_sdiff.mp ht).2
    exact he ⟨hend, Or.inr htnb⟩

/-- Boundary confinement condition for voltage magnitudes and angles: all buses outside the
interior `attackBuses \ boundaryBuses` (both normal buses and boundary buses) keep identical
pre- and post-attack states. -/
def IsBoundaryConfined {V : Type*} [DecidableEq V] (attackBuses boundaryBuses : Finset V)
    (v θ v' θ' : V → ℝ) : Prop :=
  ∀ m : V, m ∉ attackBuses \ boundaryBuses → v' m = v m ∧ θ' m = θ m

theorem isBoundaryConfined_def {V : Type*} [DecidableEq V] (attackBuses boundaryBuses : Finset V)
    (v θ v' θ' : V → ℝ) :
    IsBoundaryConfined attackBuses boundaryBuses v θ v' θ' =
      (∀ m : V, m ∉ attackBuses \ boundaryBuses → v' m = v m ∧ θ' m = θ m) := rfl

theorem isBoundaryConfined_iff {V : Type*} [DecidableEq V] (attackBuses boundaryBuses : Finset V)
    (v θ v' θ' : V → ℝ) :
    IsBoundaryConfined attackBuses boundaryBuses v θ v' θ' ↔
      (∀ m : V, m ∉ attackBuses \ boundaryBuses → v' m = v m ∧ θ' m = θ m) := .rfl

theorem IsBoundaryConfined.eq_of_notMem_attackBuses {V : Type*} [DecidableEq V]
    {attackBuses boundaryBuses : Finset V} {v θ v' θ' : V → ℝ}
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {m : V}
    (hm : m ∉ attackBuses) :
    v' m = v m ∧ θ' m = θ m :=
  hconf m fun hmem ↦ hm (Finset.mem_sdiff.mp hmem).1

theorem IsBoundaryConfined.eq_of_mem_boundaryBuses {V : Type*} [DecidableEq V]
    {attackBuses boundaryBuses : Finset V} {v θ v' θ' : V → ℝ}
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {m : V}
    (hm : m ∈ boundaryBuses) :
    v' m = v m ∧ θ' m = θ m :=
  hconf m fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hm

theorem IsBoundaryConfined.polarPhasor_eq {V : Type*} [DecidableEq V]
    {attackBuses boundaryBuses : Finset V} {v θ v' θ' : V → ℝ}
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {m : V}
    (hm : m ∉ attackBuses \ boundaryBuses) :
    polarPhasor (v' m) (θ' m) = polarPhasor (v m) (θ m) := by
  have hvt := hconf m hm
  rw [hvt.1, hvt.2]

private theorem endpoint_states_eq_of_notMem_attackBranches {V E : Type*} [Fintype E]
    [DecidableEq V] {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {e : E}
    (he : e ∉ attackBranches fromNode toNode attackBuses boundaryBuses) :
    (v' (fromNode e) = v (fromNode e) ∧ θ' (fromNode e) = θ (fromNode e)) ∧
      (v' (toNode e) = v (toNode e) ∧ θ' (toNode e) = θ (toNode e)) := by
  have hni := henc.not_interior_of_notMem_attackBranches he
  exact ⟨hconf (fromNode e) hni.1, hconf (toNode e) hni.2⟩

/-- Under zone enclosure and boundary confinement, sending-end complex currents on branches outside
`attackBranches` are unchanged by the attack. -/
theorem piFromCurrent_eq_of_notMem_attackBranches {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V} (g b bc : E → ℝ)
    {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {e : E}
    (he : e ∉ attackBranches fromNode toNode attackBuses boundaryBuses) :
    piFromCurrent (g e) (b e) (bc e)
        (polarPhasor (v' (fromNode e)) (θ' (fromNode e)))
        (polarPhasor (v' (toNode e)) (θ' (toNode e))) =
      piFromCurrent (g e) (b e) (bc e)
        (polarPhasor (v (fromNode e)) (θ (fromNode e)))
        (polarPhasor (v (toNode e)) (θ (toNode e))) := by
  have hst := endpoint_states_eq_of_notMem_attackBranches henc hconf he
  rw [hst.1.1, hst.1.2, hst.2.1, hst.2.2]

/-- Under zone enclosure and boundary confinement, receiving-end complex currents on branches
outside `attackBranches` are unchanged by the attack. -/
theorem piToCurrent_eq_of_notMem_attackBranches {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V} (g b bc : E → ℝ)
    {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {e : E}
    (he : e ∉ attackBranches fromNode toNode attackBuses boundaryBuses) :
    piToCurrent (g e) (b e) (bc e)
        (polarPhasor (v' (fromNode e)) (θ' (fromNode e)))
        (polarPhasor (v' (toNode e)) (θ' (toNode e))) =
      piToCurrent (g e) (b e) (bc e)
        (polarPhasor (v (fromNode e)) (θ (fromNode e)))
        (polarPhasor (v (toNode e)) (θ (toNode e))) := by
  have hst := endpoint_states_eq_of_notMem_attackBranches henc hconf he
  rw [hst.1.1, hst.1.2, hst.2.1, hst.2.2]

/-- Under zone enclosure and boundary confinement, sending-end active power flows on branches
outside `attackBranches` are unchanged by the attack. -/
theorem piFromActive_eq_of_notMem_attackBranches {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V} (g b : E → ℝ)
    {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {e : E}
    (he : e ∉ attackBranches fromNode toNode attackBuses boundaryBuses) :
    piFromActive (g e) (b e) (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) =
      piFromActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e)) := by
  have hst := endpoint_states_eq_of_notMem_attackBranches henc hconf he
  rw [hst.1.1, hst.1.2, hst.2.1, hst.2.2]

/-- Under zone enclosure and boundary confinement, receiving-end active power flows on branches
outside `attackBranches` are unchanged by the attack. -/
theorem piToActive_eq_of_notMem_attackBranches {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V} (g b : E → ℝ)
    {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {e : E}
    (he : e ∉ attackBranches fromNode toNode attackBuses boundaryBuses) :
    piToActive (g e) (b e) (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) =
      piToActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e)) := by
  have hst := endpoint_states_eq_of_notMem_attackBranches henc hconf he
  rw [hst.1.1, hst.1.2, hst.2.1, hst.2.2]

/-- Under zone enclosure and boundary confinement, sending-end reactive power flows on branches
outside `attackBranches` are unchanged by the attack. -/
theorem piFromReactive_eq_of_notMem_attackBranches {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V} (g b bc : E → ℝ)
    {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {e : E}
    (he : e ∉ attackBranches fromNode toNode attackBuses boundaryBuses) :
    piFromReactive (g e) (b e) (bc e)
        (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) =
      piFromReactive (g e) (b e) (bc e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e)) := by
  have hst := endpoint_states_eq_of_notMem_attackBranches henc hconf he
  rw [hst.1.1, hst.1.2, hst.2.1, hst.2.2]

/-- Under zone enclosure and boundary confinement, receiving-end reactive power flows on branches
outside `attackBranches` are unchanged by the attack. -/
theorem piToReactive_eq_of_notMem_attackBranches {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V} (g b bc : E → ℝ)
    {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {e : E}
    (he : e ∉ attackBranches fromNode toNode attackBuses boundaryBuses) :
    piToReactive (g e) (b e) (bc e)
        (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) =
      piToReactive (g e) (b e) (bc e)
        (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e)) := by
  have hst := endpoint_states_eq_of_notMem_attackBranches henc hconf he
  rw [hst.1.1, hst.1.2, hst.2.1, hst.2.2]

private theorem notMem_attackBranches_of_from_notMem {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V} {m : V}
    (hm : m ∉ attackBuses) {e : E} (hf : fromNode e = m) :
    e ∉ attackBranches fromNode toNode attackBuses boundaryBuses := by
  intro he
  rw [mem_attackBranches_iff, hf] at he
  exact hm he.1.1

private theorem notMem_attackBranches_of_to_notMem {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V} {m : V}
    (hm : m ∉ attackBuses) {e : E} (ht : toNode e = m) :
    e ∉ attackBranches fromNode toNode attackBuses boundaryBuses := by
  intro he
  rw [mem_attackBranches_iff, ht] at he
  exact hm he.1.2

private theorem sum_incident_eq_of_node_eq {V E M : Type*} [Fintype E] [DecidableEq V]
    [AddCommMonoid M] (node : E → V) (m : V) (f g : E → M)
    (hfg : ∀ e, node e = m → f e = g e) :
    (∑ e : E, if node e = m then f e else 0) = ∑ e : E, if node e = m then g e else 0 := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs with h
  · exact hfg e h
  · rfl

/-- Under zone enclosure and boundary confinement, net nodal outgoing complex current at every
normal bus `m ∉ attackBuses` is strictly unchanged by the attack. -/
theorem nodalPiOutCurrent_eq_of_notMem_attackBuses {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (gsh bsh : V → ℝ) (g b bc : E → ℝ) {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {m : V}
    (hm : m ∉ attackBuses) :
    nodalPiOutCurrent fromNode toNode gsh bsh g b bc (fun j ↦ polarPhasor (v' j) (θ' j)) m =
      nodalPiOutCurrent fromNode toNode gsh bsh g b bc (fun j ↦ polarPhasor (v j) (θ j)) m := by
  rw [nodalPiOutCurrent_apply, nodalPiOutCurrent_apply]
  have hmvt := hconf.eq_of_notMem_attackBuses hm
  rw [hmvt.1, hmvt.2,
    sum_incident_eq_of_node_eq fromNode m _ _ fun e hf ↦
      piFromCurrent_eq_of_notMem_attackBranches g b bc henc hconf
        (notMem_attackBranches_of_from_notMem hm hf),
    sum_incident_eq_of_node_eq toNode m _ _ fun e ht ↦
      piToCurrent_eq_of_notMem_attackBranches g b bc henc hconf
        (notMem_attackBranches_of_to_notMem hm ht)]

/-- Under zone enclosure and boundary confinement, net nodal active power injection at every normal
bus `m ∉ attackBuses` is strictly unchanged by the attack. -/
theorem nodalPiOutActive_eq_of_notMem_attackBuses {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (gsh : V → ℝ) (g b : E → ℝ) {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {m : V}
    (hm : m ∉ attackBuses) :
    nodalPiOutActive fromNode toNode gsh g b v' θ' m =
      nodalPiOutActive fromNode toNode gsh g b v θ m := by
  rw [nodalPiOutActive_apply, nodalPiOutActive_apply,
    (hconf.eq_of_notMem_attackBuses hm).1,
    sum_incident_eq_of_node_eq fromNode m _ _ fun e hf ↦
      piFromActive_eq_of_notMem_attackBranches g b henc hconf
        (notMem_attackBranches_of_from_notMem hm hf),
    sum_incident_eq_of_node_eq toNode m _ _ fun e ht ↦
      piToActive_eq_of_notMem_attackBranches g b henc hconf
        (notMem_attackBranches_of_to_notMem hm ht)]

/-- Under zone enclosure and boundary confinement, net nodal reactive power injection at every
normal bus `m ∉ attackBuses` is strictly unchanged by the attack. -/
theorem nodalPiOutReactive_eq_of_notMem_attackBuses {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (bsh : V → ℝ) (g b bc : E → ℝ) {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {m : V}
    (hm : m ∉ attackBuses) :
    nodalPiOutReactive fromNode toNode bsh g b bc v' θ' m =
      nodalPiOutReactive fromNode toNode bsh g b bc v θ m := by
  rw [nodalPiOutReactive_apply, nodalPiOutReactive_apply,
    (hconf.eq_of_notMem_attackBuses hm).1,
    sum_incident_eq_of_node_eq fromNode m _ _ fun e hf ↦
      piFromReactive_eq_of_notMem_attackBranches g b bc henc hconf
        (notMem_attackBranches_of_from_notMem hm hf),
    sum_incident_eq_of_node_eq toNode m _ _ fun e ht ↦
      piToReactive_eq_of_notMem_attackBranches g b bc henc hconf
        (notMem_attackBranches_of_to_notMem hm ht)]

end AttackZoneTopology

/-! ### 3. Nodal Update Formulas, Conservation Laws, and Zero-Injection Balance -/

section NodalUpdates

/-- Sum of changes in outgoing active power flows from bus `m` over incident branches belonging to
`attackBranches fromNode toNode attackBuses boundaryBuses`. -/
noncomputable def attackBranchOutActiveDiff {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (attackBuses boundaryBuses : Finset V) (g b : E → ℝ)
    (v θ v' θ' : V → ℝ) (m : V) : ℝ :=
  (∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
    if fromNode e = m then
      piFromActive (g e) (b e) (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e))
        - piFromActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0) +
  (∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
    if toNode e = m then
      piToActive (g e) (b e) (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e))
        - piToActive (g e) (b e) (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0)

theorem attackBranchOutActiveDiff_def {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (attackBuses boundaryBuses : Finset V) (g b : E → ℝ)
    (v θ v' θ' : V → ℝ) :
    attackBranchOutActiveDiff fromNode toNode attackBuses boundaryBuses g b v θ v' θ' = fun m ↦
      (∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if fromNode e = m then
          piFromActive (g e) (b e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piFromActive (g e) (b e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) +
      (∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if toNode e = m then
          piToActive (g e) (b e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piToActive (g e) (b e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) := rfl

@[simp, grind =]
theorem attackBranchOutActiveDiff_apply {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (attackBuses boundaryBuses : Finset V) (g b : E → ℝ)
    (v θ v' θ' : V → ℝ) (m : V) :
    attackBranchOutActiveDiff fromNode toNode attackBuses boundaryBuses g b v θ v' θ' m =
      (∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if fromNode e = m then
          piFromActive (g e) (b e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piFromActive (g e) (b e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) +
      (∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if toNode e = m then
          piToActive (g e) (b e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piToActive (g e) (b e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) := rfl

/-- Sum of changes in outgoing reactive power flows from bus `m` over incident branches belonging
to `attackBranches fromNode toNode attackBuses boundaryBuses`. -/
noncomputable def attackBranchOutReactiveDiff {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (attackBuses boundaryBuses : Finset V) (g b bc : E → ℝ)
    (v θ v' θ' : V → ℝ) (m : V) : ℝ :=
  (∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
    if fromNode e = m then
      piFromReactive (g e) (b e) (bc e)
        (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
        piFromReactive (g e) (b e) (bc e)
          (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0) +
  (∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
    if toNode e = m then
      piToReactive (g e) (b e) (bc e)
        (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
        piToReactive (g e) (b e) (bc e)
          (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
    else 0)

theorem attackBranchOutReactiveDiff_def {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (attackBuses boundaryBuses : Finset V) (g b bc : E → ℝ)
    (v θ v' θ' : V → ℝ) :
    attackBranchOutReactiveDiff fromNode toNode attackBuses boundaryBuses g b bc v θ v' θ' =
      fun m ↦
        (∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
          if fromNode e = m then
            piFromReactive (g e) (b e) (bc e)
              (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
              piFromReactive (g e) (b e) (bc e)
                (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
          else 0) +
        (∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
          if toNode e = m then
            piToReactive (g e) (b e) (bc e)
              (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
              piToReactive (g e) (b e) (bc e)
                (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
          else 0) := rfl

@[simp, grind =]
theorem attackBranchOutReactiveDiff_apply {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (attackBuses boundaryBuses : Finset V) (g b bc : E → ℝ)
    (v θ v' θ' : V → ℝ) (m : V) :
    attackBranchOutReactiveDiff fromNode toNode attackBuses boundaryBuses g b bc v θ v' θ' m =
      (∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if fromNode e = m then
          piFromReactive (g e) (b e) (bc e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piFromReactive (g e) (b e) (bc e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) +
      (∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if toNode e = m then
          piToReactive (g e) (b e) (bc e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piToReactive (g e) (b e) (bc e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) := rfl

/-- Exact nodal active-power injection update formula on any enclosed, boundary-confined attack
zone: the change at bus `m` splits into shunt conductance loss change plus outgoing flow changes on
incident branches in `attackBranches`. -/
theorem nodalPiOutActive_sub_eq_attackBranches {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (gsh : V → ℝ) (g b : E → ℝ) {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') (m : V) :
    nodalPiOutActive fromNode toNode gsh g b v' θ' m -
        nodalPiOutActive fromNode toNode gsh g b v θ m =
      gsh m * ((v' m) ^ 2 - (v m) ^ 2) +
        attackBranchOutActiveDiff fromNode toNode attackBuses boundaryBuses g b v θ v' θ' m := by
  simp only [nodalPiOutActive_apply, attackBranchOutActiveDiff_apply]
  have hfrom :
      (∑ e : E,
        if fromNode e = m then
          piFromActive (g e) (b e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e))
        else 0) -
      (∑ e : E,
        if fromNode e = m then
          piFromActive (g e) (b e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) =
      ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if fromNode e = m then
          piFromActive (g e) (b e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piFromActive (g e) (b e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring)
    split_ifs
    · rw [piFromActive_eq_of_notMem_attackBranches g b henc hconf he, sub_self]
    · exact sub_self 0
  have hto :
      (∑ e : E,
        if toNode e = m then
          piToActive (g e) (b e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e))
        else 0) -
      (∑ e : E,
        if toNode e = m then
          piToActive (g e) (b e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) =
      ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if toNode e = m then
          piToActive (g e) (b e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piToActive (g e) (b e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring)
    split_ifs
    · rw [piToActive_eq_of_notMem_attackBranches g b henc hconf he, sub_self]
    · exact sub_self 0
  linarith

/-- Boundary bus active-power injection update formula: for `m ∈ boundaryBuses`, the shunt term
vanishes because `v' m = v m`, leaving only outgoing flow changes on incident attack branches. -/
theorem nodalPiOutActive_boundary_sub_eq {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (gsh : V → ℝ) (g b : E → ℝ) {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {m : V}
    (hm : m ∈ boundaryBuses) :
    nodalPiOutActive fromNode toNode gsh g b v' θ' m =
      nodalPiOutActive fromNode toNode gsh g b v θ m +
        attackBranchOutActiveDiff fromNode toNode attackBuses boundaryBuses g b v θ v' θ' m := by
  have hsub := nodalPiOutActive_sub_eq_attackBranches gsh g b henc hconf m
  have hvm := (hconf.eq_of_mem_boundaryBuses hm).1
  rw [hvm, sub_self, mul_zero, zero_add] at hsub
  linarith

/-- Exact nodal reactive-power injection update formula on any enclosed, boundary-confined attack
zone: the change at bus `m` splits into shunt susceptance loss change plus outgoing flow changes
on incident branches in `attackBranches`. -/
theorem nodalPiOutReactive_sub_eq_attackBranches {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (bsh : V → ℝ) (g b bc : E → ℝ) {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') (m : V) :
    nodalPiOutReactive fromNode toNode bsh g b bc v' θ' m -
        nodalPiOutReactive fromNode toNode bsh g b bc v θ m =
      -bsh m * ((v' m) ^ 2 - (v m) ^ 2) +
        attackBranchOutReactiveDiff fromNode toNode
          attackBuses boundaryBuses g b bc v θ v' θ' m := by
  simp only [nodalPiOutReactive_apply, attackBranchOutReactiveDiff_apply]
  have hfrom :
      (∑ e : E,
        if fromNode e = m then
          piFromReactive (g e) (b e) (bc e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e))
        else 0) -
      (∑ e : E,
        if fromNode e = m then
          piFromReactive (g e) (b e) (bc e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) =
      ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if fromNode e = m then
          piFromReactive (g e) (b e) (bc e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piFromReactive (g e) (b e) (bc e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring)
    split_ifs
    · rw [piFromReactive_eq_of_notMem_attackBranches g b bc henc hconf he, sub_self]
    · exact sub_self 0
  have hto :
      (∑ e : E,
        if toNode e = m then
          piToReactive (g e) (b e) (bc e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e))
        else 0) -
      (∑ e : E,
        if toNode e = m then
          piToReactive (g e) (b e) (bc e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) =
      ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if toNode e = m then
          piToReactive (g e) (b e) (bc e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piToReactive (g e) (b e) (bc e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring)
    split_ifs
    · rw [piToReactive_eq_of_notMem_attackBranches g b bc henc hconf he, sub_self]
    · exact sub_self 0
  linarith

/-- Boundary bus reactive-power injection update formula: for `m ∈ boundaryBuses`, the shunt
susceptance term vanishes because `v' m = v m`. -/
theorem nodalPiOutReactive_boundary_sub_eq {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (bsh : V → ℝ) (g b bc : E → ℝ) {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {m : V}
    (hm : m ∈ boundaryBuses) :
    nodalPiOutReactive fromNode toNode bsh g b bc v' θ' m =
      nodalPiOutReactive fromNode toNode bsh g b bc v θ m +
        attackBranchOutReactiveDiff fromNode toNode attackBuses boundaryBuses g b bc v θ v' θ' m :=
  by
  have hsub := nodalPiOutReactive_sub_eq_attackBranches bsh g b bc henc hconf m
  have hvm := (hconf.eq_of_mem_boundaryBuses hm).1
  rw [hvm, sub_self, mul_zero, zero_add] at hsub
  linarith

/-- Attack-zone active power conservation: summing the nodal active injection changes over
`attackBuses` cancels all internal and boundary cut transfers and equals the change in attack-zone
shunt losses plus branch resistive losses over `attackBranches`. -/
theorem sum_attackBuses_nodalPiOutActive_sub_eq {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (gsh : V → ℝ) (g b : E → ℝ) {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') :
    ∑ m ∈ attackBuses,
        (nodalPiOutActive fromNode toNode gsh g b v' θ' m -
          nodalPiOutActive fromNode toNode gsh g b v θ m) =
      (∑ m ∈ attackBuses, gsh m * ((v' m) ^ 2 - (v m) ^ 2)) +
        ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
          g e * (‖polarPhasor (v' (fromNode e)) (θ' (fromNode e)) -
              polarPhasor (v' (toNode e)) (θ' (toNode e))‖ ^ 2 -
            ‖polarPhasor (v (fromNode e)) (θ (fromNode e)) -
              polarPhasor (v (toNode e)) (θ (toNode e))‖ ^ 2) := by
  have hcongr :
      ∑ m ∈ attackBuses,
          (nodalPiOutActive fromNode toNode gsh g b v' θ' m -
            nodalPiOutActive fromNode toNode gsh g b v θ m) =
        ∑ m ∈ attackBuses,
          (gsh m * ((v' m) ^ 2 - (v m) ^ 2) +
            attackBranchOutActiveDiff fromNode toNode attackBuses boundaryBuses g b v θ v' θ' m) :=
    Finset.sum_congr rfl fun m _ ↦
      nodalPiOutActive_sub_eq_attackBranches gsh g b henc hconf m
  rw [hcongr, Finset.sum_add_distrib]
  congr 1
  simp only [attackBranchOutActiveDiff_apply, Finset.sum_add_distrib]
  have hfrom :
      (∑ m ∈ attackBuses, ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if fromNode e = m then
          piFromActive (g e) (b e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piFromActive (g e) (b e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) =
      ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        (piFromActive (g e) (b e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
          piFromActive (g e) (b e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hfm : fromNode e ∈ attackBuses := ((mem_attackBranches_iff _ _ _ _ e).mp he).1.1
    rw [Finset.sum_congr rfl fun m _ ↦ if_congr eq_comm rfl rfl, Finset.sum_ite_eq']
    simp [hfm]
  have hto :
      (∑ m ∈ attackBuses, ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if toNode e = m then
          piToActive (g e) (b e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piToActive (g e) (b e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) =
      ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        (piToActive (g e) (b e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
          piToActive (g e) (b e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have htm : toNode e ∈ attackBuses := ((mem_attackBranches_iff _ _ _ _ e).mp he).1.2
    rw [Finset.sum_congr rfl fun m _ ↦ if_congr eq_comm rfl rfl, Finset.sum_ite_eq']
    simp [htm]
  rw [hfrom, hto, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hloss' := piFromActive_add_piToActive_eq_normSq (g e) (b e)
    (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e))
  have hloss := piFromActive_add_piToActive_eq_normSq (g e) (b e)
    (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
  linarith

/-- Attack-zone reactive power balance: summing the nodal reactive injection changes over
`attackBuses` equals the change in attack-zone shunt reactive consumption plus branch series and
shunt charging reactive balance over `attackBranches`. -/
theorem sum_attackBuses_nodalPiOutReactive_sub_eq {V E : Type*} [Fintype E] [DecidableEq V]
    {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (bsh : V → ℝ) (g b bc : E → ℝ) {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') :
    ∑ m ∈ attackBuses,
        (nodalPiOutReactive fromNode toNode bsh g b bc v' θ' m -
          nodalPiOutReactive fromNode toNode bsh g b bc v θ m) =
      -(∑ m ∈ attackBuses, bsh m * ((v' m) ^ 2 - (v m) ^ 2)) +
        ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
          ((-b e * ‖polarPhasor (v' (fromNode e)) (θ' (fromNode e)) -
                polarPhasor (v' (toNode e)) (θ' (toNode e))‖ ^ 2 -
              (bc e / 2) * ((v' (fromNode e)) ^ 2 + (v' (toNode e)) ^ 2)) -
            (-b e * ‖polarPhasor (v (fromNode e)) (θ (fromNode e)) -
                polarPhasor (v (toNode e)) (θ (toNode e))‖ ^ 2 -
              (bc e / 2) * ((v (fromNode e)) ^ 2 + (v (toNode e)) ^ 2))) := by
  have hcongr :
      ∑ m ∈ attackBuses,
          (nodalPiOutReactive fromNode toNode bsh g b bc v' θ' m -
            nodalPiOutReactive fromNode toNode bsh g b bc v θ m) =
        ∑ m ∈ attackBuses,
          (-bsh m * ((v' m) ^ 2 - (v m) ^ 2) +
            attackBranchOutReactiveDiff fromNode toNode attackBuses boundaryBuses
              g b bc v θ v' θ' m) :=
    Finset.sum_congr rfl fun m _ ↦
      nodalPiOutReactive_sub_eq_attackBranches bsh g b bc henc hconf m
  rw [hcongr, Finset.sum_add_distrib]
  simp only [neg_mul, Finset.sum_neg_distrib]
  congr 1
  simp only [attackBranchOutReactiveDiff_apply, Finset.sum_add_distrib]
  have hfrom :
      (∑ m ∈ attackBuses, ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if fromNode e = m then
          piFromReactive (g e) (b e) (bc e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piFromReactive (g e) (b e) (bc e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) =
      ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        (piFromReactive (g e) (b e) (bc e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
          piFromReactive (g e) (b e) (bc e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hfm : fromNode e ∈ attackBuses := ((mem_attackBranches_iff _ _ _ _ e).mp he).1.1
    rw [Finset.sum_congr rfl fun m _ ↦ if_congr eq_comm rfl rfl, Finset.sum_ite_eq']
    simp [hfm]
  have hto :
      (∑ m ∈ attackBuses, ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        if toNode e = m then
          piToReactive (g e) (b e) (bc e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
            piToReactive (g e) (b e) (bc e)
              (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
        else 0) =
      ∑ e ∈ attackBranches fromNode toNode attackBuses boundaryBuses,
        (piToReactive (g e) (b e) (bc e)
            (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e)) -
          piToReactive (g e) (b e) (bc e)
            (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have htm : toNode e ∈ attackBuses := ((mem_attackBranches_iff _ _ _ _ e).mp he).1.2
    rw [Finset.sum_congr rfl fun m _ ↦ if_congr eq_comm rfl rfl, Finset.sum_ite_eq']
    simp [htm]
  rw [hfrom, hto, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hloss' := piFromReactive_add_piToReactive_eq_normSq (g e) (b e) (bc e)
    (v' (fromNode e)) (v' (toNode e)) (θ' (fromNode e)) (θ' (toNode e))
  have hloss := piFromReactive_add_piToReactive_eq_normSq (g e) (b e) (bc e)
    (v (fromNode e)) (v (toNode e)) (θ (fromNode e)) (θ (toNode e))
  linarith

/-- Zero-injection Kirchhoff current law balance predicate: every zero-injection bus
`i ∈ zeroInjBuses` has vanishing net outgoing active and reactive power injection. -/
def IsZeroInjBalanced {V E : Type*} [Fintype E] [DecidableEq V] (fromNode toNode : E → V)
    (gsh bsh : V → ℝ) (g b bc : E → ℝ) (zeroInjBuses : Finset V) (v θ : V → ℝ) : Prop :=
  ∀ i ∈ zeroInjBuses,
    nodalPiOutActive fromNode toNode gsh g b v θ i = 0 ∧
      nodalPiOutReactive fromNode toNode bsh g b bc v θ i = 0

theorem isZeroInjBalanced_def {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh : V → ℝ) (g b bc : E → ℝ) (zeroInjBuses : Finset V)
    (v θ : V → ℝ) :
    IsZeroInjBalanced fromNode toNode gsh bsh g b bc zeroInjBuses v θ =
      (∀ i ∈ zeroInjBuses,
        nodalPiOutActive fromNode toNode gsh g b v θ i = 0 ∧
          nodalPiOutReactive fromNode toNode bsh g b bc v θ i = 0) := rfl

@[simp, grind =]
theorem isZeroInjBalanced_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh : V → ℝ) (g b bc : E → ℝ) (zeroInjBuses : Finset V)
    (v θ : V → ℝ) :
    IsZeroInjBalanced fromNode toNode gsh bsh g b bc zeroInjBuses v θ ↔
      (∀ i ∈ zeroInjBuses,
        nodalPiOutActive fromNode toNode gsh g b v θ i = 0 ∧
          nodalPiOutReactive fromNode toNode bsh g b bc v θ i = 0) := .rfl

end NodalUpdates

/-! ### 4. Concrete Six-Bus Illustrative System and Source Discrepancy Witnesses -/

section SixBusWitnesses

private theorem cons_val_five {α : Type*} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 5 = f := rfl

/-- Sending-end bus map of the illustrative 6-bus network (0-indexed: buses 0..5 correspond to
source buses 1..6; edges 0..4 are attack branches and edge 5 connects boundary buses 2 and 5). -/
def sixBusFromNode : Fin 6 → Fin 6 := ![0, 0, 0, 1, 1, 2]

/-- Receiving-end bus map of the illustrative 6-bus network. -/
def sixBusToNode : Fin 6 → Fin 6 := ![1, 3, 4, 2, 5, 5]

/-- Shunt conductances of the 6-bus network (zero at zero-injection bus 0). -/
noncomputable def sixBusGsh : Fin 6 → ℝ := ![0, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10]

/-- Shunt susceptances of the 6-bus network (zero at zero-injection bus 0). -/
noncomputable def sixBusBsh : Fin 6 → ℝ := ![0, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 1 / 20]

/-- Strictly positive series conductances of the 6-bus network. -/
noncomputable def sixBusG : Fin 6 → ℝ := ![1, 1, 1, 1 / 2, 1 / 3, 1 / 4]

/-- Nonzero series susceptances of the 6-bus network. -/
noncomputable def sixBusB : Fin 6 → ℝ := ![-2, -2, -2, -3, -2, -1]

/-- Branch shunt charging susceptances of the 6-bus network. -/
noncomputable def sixBusBc : Fin 6 → ℝ := ![0, 0, 0, 1 / 5, 1 / 5, 1 / 5]

/-- Attack-zone bus set (`{0, 1, 2, 3, 4, 5}`). -/
def sixBusAttackBuses : Finset (Fin 6) := {0, 1, 2, 3, 4, 5}

/-- Boundary bus set (`{2, 3, 4, 5}`, corresponding to source buses 3, 4, 5, 6). -/
def sixBusBoundaryBuses : Finset (Fin 6) := {2, 3, 4, 5}

/-- Zero-injection bus set (`{0}`, corresponding to source bus 1). -/
def sixBusZeroInjBuses : Finset (Fin 6) := {0}

/-- Pre-attack voltage magnitudes on the 6-bus network. -/
noncomputable def sixBusVPre : Fin 6 → ℝ := ![1, 3, 1, 1, 1, 1]

/-- Pre-attack voltage phase angles on the 6-bus network. -/
noncomputable def sixBusThetaPre : Fin 6 → ℝ := ![0, 0, Real.pi / 2, 0, Real.pi, 0]

/-- Post-attack voltage magnitudes on the 6-bus network (modifying buses 0 and 1). -/
noncomputable def sixBusVPost : Fin 6 → ℝ := ![6 / 5, 18 / 5, 1, 1, 1, 1]

/-- Post-attack voltage phase angles on the 6-bus network (modifying buses 0 and 1). -/
noncomputable def sixBusThetaPost : Fin 6 → ℝ :=
  ![Real.pi / 2, Real.pi / 2, Real.pi / 2, 0, Real.pi, 0]

private theorem sixBus_enclosed :
    IsEnclosedAttackZone sixBusFromNode sixBusToNode sixBusAttackBuses sixBusBoundaryBuses := by
  rw [isEnclosedAttackZone_iff]
  refine ⟨by decide, fun e _ ↦ ⟨by fin_cases e <;> decide, by fin_cases e <;> decide⟩⟩

private theorem sixBus_confined :
    IsBoundaryConfined sixBusAttackBuses sixBusBoundaryBuses
      sixBusVPre sixBusThetaPre sixBusVPost sixBusThetaPost := by
  intro m hm
  fin_cases m
  · exfalso; exact hm (by decide)
  · exfalso; exact hm (by decide)
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem sixBus_edge5_notMem :
    (5 : Fin 6) ∉
      attackBranches sixBusFromNode sixBusToNode sixBusAttackBuses sixBusBoundaryBuses := by
  rw [mem_attackBranches_iff]
  decide

private theorem sixBus_zeroInj_pre :
    IsZeroInjBalanced sixBusFromNode sixBusToNode sixBusGsh sixBusBsh sixBusG sixBusB sixBusBc
      sixBusZeroInjBuses sixBusVPre sixBusThetaPre := by
  intro i hi
  have hi0 : i = 0 := by simpa [sixBusZeroInjBuses] using hi
  subst hi0
  constructor
  · simp only [nodalPiOutActive_apply, Fin.sum_univ_six, sixBusFromNode, sixBusToNode, sixBusGsh,
      sixBusG, sixBusB, sixBusVPre, sixBusThetaPre, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, cons_val_five,
      piFromActive_def, piToActive_def]
    norm_num [Real.cos_pi, Real.sin_pi]
  · simp only [nodalPiOutReactive_apply, Fin.sum_univ_six, sixBusFromNode, sixBusToNode, sixBusBsh,
      sixBusG, sixBusB, sixBusBc, sixBusVPre, sixBusThetaPre, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      cons_val_five, piFromReactive_def, piToReactive_def]
    norm_num [Real.cos_pi, Real.sin_pi]

private theorem sixBus_zeroInj_post :
    IsZeroInjBalanced sixBusFromNode sixBusToNode sixBusGsh sixBusBsh sixBusG sixBusB sixBusBc
      sixBusZeroInjBuses sixBusVPost sixBusThetaPost := by
  intro i hi
  have hi0 : i = 0 := by simpa [sixBusZeroInjBuses] using hi
  subst hi0
  have hcos : Real.cos (Real.pi / 2 - Real.pi) = 0 := by
    rw [show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have hsin : Real.sin (Real.pi / 2 - Real.pi) = -1 := by
    rw [show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  constructor
  · simp only [nodalPiOutActive_apply, Fin.sum_univ_six, sixBusFromNode, sixBusToNode, sixBusGsh,
      sixBusG, sixBusB, sixBusVPost, sixBusThetaPost, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, cons_val_five,
      piFromActive_def, piToActive_def]
    norm_num [hcos, hsin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · simp only [nodalPiOutReactive_apply, Fin.sum_univ_six, sixBusFromNode, sixBusToNode, sixBusBsh,
      sixBusG, sixBusB, sixBusBc, sixBusVPost, sixBusThetaPost, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      cons_val_five, piFromReactive_def, piToReactive_def]
    norm_num [hcos, hsin, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Comprehensive 6-bus network witness verifying strictly positive conductances, nonzero
susceptances, nontrivial attack modifications on buses 0 and 1, zone enclosure, boundary
confinement, zero-injection balance before and after attack, unchanged external flow on branch 5,
and exact boundary update equality at bus 3 (source bus 4). -/
theorem sixBus_attackZone_witness :
    (∀ e : Fin 6, 0 < sixBusG e ∧ sixBusB e ≠ 0) ∧
      (sixBusVPost 0 ≠ sixBusVPre 0 ∧ sixBusThetaPost 0 ≠ sixBusThetaPre 0) ∧
      (sixBusVPost 1 ≠ sixBusVPre 1 ∧ sixBusThetaPost 1 ≠ sixBusThetaPre 1) ∧
      IsEnclosedAttackZone sixBusFromNode sixBusToNode sixBusAttackBuses sixBusBoundaryBuses ∧
      IsBoundaryConfined sixBusAttackBuses sixBusBoundaryBuses
        sixBusVPre sixBusThetaPre sixBusVPost sixBusThetaPost ∧
      IsZeroInjBalanced sixBusFromNode sixBusToNode sixBusGsh sixBusBsh sixBusG sixBusB sixBusBc
        sixBusZeroInjBuses sixBusVPre sixBusThetaPre ∧
      IsZeroInjBalanced sixBusFromNode sixBusToNode sixBusGsh sixBusBsh sixBusG sixBusB sixBusBc
        sixBusZeroInjBuses sixBusVPost sixBusThetaPost ∧
      (piFromActive (sixBusG 5) (sixBusB 5)
          (sixBusVPost (sixBusFromNode 5)) (sixBusVPost (sixBusToNode 5))
          (sixBusThetaPost (sixBusFromNode 5)) (sixBusThetaPost (sixBusToNode 5)) =
        piFromActive (sixBusG 5) (sixBusB 5)
          (sixBusVPre (sixBusFromNode 5)) (sixBusVPre (sixBusToNode 5))
          (sixBusThetaPre (sixBusFromNode 5)) (sixBusThetaPre (sixBusToNode 5))) ∧
      (piToReactive (sixBusG 5) (sixBusB 5) (sixBusBc 5)
          (sixBusVPost (sixBusFromNode 5)) (sixBusVPost (sixBusToNode 5))
          (sixBusThetaPost (sixBusFromNode 5)) (sixBusThetaPost (sixBusToNode 5)) =
        piToReactive (sixBusG 5) (sixBusB 5) (sixBusBc 5)
          (sixBusVPre (sixBusFromNode 5)) (sixBusVPre (sixBusToNode 5))
          (sixBusThetaPre (sixBusFromNode 5)) (sixBusThetaPre (sixBusToNode 5))) ∧
      (nodalPiOutActive sixBusFromNode sixBusToNode sixBusGsh sixBusG sixBusB
          sixBusVPost sixBusThetaPost 3 =
        nodalPiOutActive sixBusFromNode sixBusToNode sixBusGsh sixBusG sixBusB
            sixBusVPre sixBusThetaPre 3 +
          attackBranchOutActiveDiff sixBusFromNode sixBusToNode
            sixBusAttackBuses sixBusBoundaryBuses sixBusG sixBusB
            sixBusVPre sixBusThetaPre sixBusVPost sixBusThetaPost 3) := by
  refine ⟨?_, ?_, ?_, sixBus_enclosed, sixBus_confined, sixBus_zeroInj_pre, sixBus_zeroInj_post,
    ?_, ?_, ?_⟩
  · intro e
    fin_cases e <;> norm_num [sixBusG, sixBusB]
  · refine ⟨by norm_num [sixBusVPre, sixBusVPost], ?_⟩
    simp only [sixBusThetaPost, sixBusThetaPre, Matrix.cons_val_zero]
    exact Real.pi_div_two_pos.ne'
  · refine ⟨by norm_num [sixBusVPre, sixBusVPost], ?_⟩
    simp only [sixBusThetaPost, sixBusThetaPre, Matrix.cons_val_one]
    exact Real.pi_div_two_pos.ne'
  · exact piFromActive_eq_of_notMem_attackBranches sixBusG sixBusB
      sixBus_enclosed sixBus_confined sixBus_edge5_notMem
  · exact piToReactive_eq_of_notMem_attackBranches sixBusG sixBusB sixBusBc
      sixBus_enclosed sixBus_confined sixBus_edge5_notMem
  · exact nodalPiOutActive_boundary_sub_eq sixBusGsh sixBusG sixBusB
      sixBus_enclosed sixBus_confined (by decide)

/-- Counterexample showing that on the genuine zero-injection-balanced 6-bus network, the sum of
two-way branch active flows around bus 0 (`p~_{1,2} + p~_{2,1} + p~_{1,5} + p~_{5,1} + p~_{1,4}
+ p~_{4,1}`) is strictly positive (`> 0`, hence `≠ 0`), whereas `nodalPiOutActive` at bus 0 vanishes
by `IsZeroInjBalanced`. -/
theorem zeroInj_twoWay_sum_counterexample :
    IsZeroInjBalanced sixBusFromNode sixBusToNode sixBusGsh sixBusBsh sixBusG sixBusB sixBusBc
        sixBusZeroInjBuses sixBusVPost sixBusThetaPost ∧
      nodalPiOutActive sixBusFromNode sixBusToNode sixBusGsh sixBusG sixBusB
        sixBusVPost sixBusThetaPost 0 = 0 ∧
      0 <
        (piFromActive (sixBusG 0) (sixBusB 0) (sixBusVPost 0) (sixBusVPost 1)
            (sixBusThetaPost 0) (sixBusThetaPost 1) +
          piToActive (sixBusG 0) (sixBusB 0) (sixBusVPost 0) (sixBusVPost 1)
            (sixBusThetaPost 0) (sixBusThetaPost 1)) +
        (piFromActive (sixBusG 2) (sixBusB 2) (sixBusVPost 0) (sixBusVPost 4)
            (sixBusThetaPost 0) (sixBusThetaPost 4) +
          piToActive (sixBusG 2) (sixBusB 2) (sixBusVPost 0) (sixBusVPost 4)
            (sixBusThetaPost 0) (sixBusThetaPost 4)) +
        (piFromActive (sixBusG 1) (sixBusB 1) (sixBusVPost 0) (sixBusVPost 3)
            (sixBusThetaPost 0) (sixBusThetaPost 3) +
          piToActive (sixBusG 1) (sixBusB 1) (sixBusVPost 0) (sixBusVPost 3)
            (sixBusThetaPost 0) (sixBusThetaPost 3)) := by
  have hbal := sixBus_zeroInj_post
  have hzero : nodalPiOutActive sixBusFromNode sixBusToNode sixBusGsh sixBusG sixBusB
      sixBusVPost sixBusThetaPost 0 = 0 :=
    (hbal 0 (by simp [sixBusZeroInjBuses])).1
  have hpos0 :
      0 < piFromActive (sixBusG 0) (sixBusB 0) (sixBusVPost 0) (sixBusVPost 1)
          (sixBusThetaPost 0) (sixBusThetaPost 1) +
        piToActive (sixBusG 0) (sixBusB 0) (sixBusVPost 0) (sixBusVPost 1)
          (sixBusThetaPost 0) (sixBusThetaPost 1) := by
    refine piFromActive_add_piToActive_pos (by norm_num [sixBusG]) ?_ (sixBusB 0)
    intro heq
    have him := congrArg Complex.im heq
    simp only [polarPhasor_im, sixBusVPost, sixBusThetaPost, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.sin_pi_div_two] at him
    norm_num at him
  have hpos2 :
      0 < piFromActive (sixBusG 2) (sixBusB 2) (sixBusVPost 0) (sixBusVPost 4)
          (sixBusThetaPost 0) (sixBusThetaPost 4) +
        piToActive (sixBusG 2) (sixBusB 2) (sixBusVPost 0) (sixBusVPost 4)
          (sixBusThetaPost 0) (sixBusThetaPost 4) := by
    refine piFromActive_add_piToActive_pos (by norm_num [sixBusG]) ?_ (sixBusB 2)
    intro heq
    have hre := congrArg Complex.re heq
    simp only [polarPhasor_re, sixBusVPost, sixBusThetaPost, Matrix.cons_val_zero,
      Matrix.cons_val_four, Real.cos_pi_div_two] at hre
    norm_num at hre
  have hpos1 :
      0 < piFromActive (sixBusG 1) (sixBusB 1) (sixBusVPost 0) (sixBusVPost 3)
          (sixBusThetaPost 0) (sixBusThetaPost 3) +
        piToActive (sixBusG 1) (sixBusB 1) (sixBusVPost 0) (sixBusVPost 3)
          (sixBusThetaPost 0) (sixBusThetaPost 3) := by
    refine piFromActive_add_piToActive_pos (by norm_num [sixBusG]) ?_ (sixBusB 1)
    intro heq
    have hre := congrArg Complex.re heq
    simp only [polarPhasor_re, sixBusVPost, sixBusThetaPost, Matrix.cons_val_zero,
      Matrix.cons_val_three, Real.cos_pi_div_two] at hre
    norm_num at hre
  exact ⟨hbal, hzero, by linarith⟩

/-- Counterexample showing that at boundary bus 3 (source bus 4) of the genuine 6-bus network,
adding the two-way branch loss change `(p~_{1,4} + p~_{4,1}) - (p_{1,4} + p_{4,1})` fails to equal
the true post-attack nodal injection `P~_4`, which instead equals `P_4` plus the outgoing attack-
branch flow change `attackBranchOutActiveDiff`. -/
theorem nonZeroInj_twoWay_boundary_counterexample :
    IsEnclosedAttackZone sixBusFromNode sixBusToNode sixBusAttackBuses sixBusBoundaryBuses ∧
      IsBoundaryConfined sixBusAttackBuses sixBusBoundaryBuses
        sixBusVPre sixBusThetaPre sixBusVPost sixBusThetaPost ∧
      (nodalPiOutActive sixBusFromNode sixBusToNode sixBusGsh sixBusG sixBusB
          sixBusVPost sixBusThetaPost 3 ≠
        nodalPiOutActive sixBusFromNode sixBusToNode sixBusGsh sixBusG sixBusB
            sixBusVPre sixBusThetaPre 3 +
          ((piFromActive (sixBusG 1) (sixBusB 1) (sixBusVPost 0) (sixBusVPost 3)
              (sixBusThetaPost 0) (sixBusThetaPost 3) +
            piToActive (sixBusG 1) (sixBusB 1) (sixBusVPost 0) (sixBusVPost 3)
              (sixBusThetaPost 0) (sixBusThetaPost 3)) -
           (piFromActive (sixBusG 1) (sixBusB 1) (sixBusVPre 0) (sixBusVPre 3)
              (sixBusThetaPre 0) (sixBusThetaPre 3) +
            piToActive (sixBusG 1) (sixBusB 1) (sixBusVPre 0) (sixBusVPre 3)
              (sixBusThetaPre 0) (sixBusThetaPre 3)))) ∧
      (nodalPiOutActive sixBusFromNode sixBusToNode sixBusGsh sixBusG sixBusB
          sixBusVPost sixBusThetaPost 3 =
        nodalPiOutActive sixBusFromNode sixBusToNode sixBusGsh sixBusG sixBusB
            sixBusVPre sixBusThetaPre 3 +
          attackBranchOutActiveDiff sixBusFromNode sixBusToNode
            sixBusAttackBuses sixBusBoundaryBuses sixBusG sixBusB
            sixBusVPre sixBusThetaPre sixBusVPost sixBusThetaPost 3) := by
  refine ⟨sixBus_enclosed, sixBus_confined, ?_,
    nodalPiOutActive_boundary_sub_eq sixBusGsh sixBusG sixBusB
      sixBus_enclosed sixBus_confined (by decide)⟩
  simp only [nodalPiOutActive_apply, Fin.sum_univ_six, sixBusFromNode, sixBusToNode, sixBusGsh,
    sixBusG, sixBusB, sixBusVPre, sixBusThetaPre, sixBusVPost, sixBusThetaPost,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, cons_val_five, piFromActive_def, piToActive_def]
  norm_num [Real.cos_pi_div_two, Real.sin_pi_div_two]

end SixBusWitnesses

end Papers.arxiv_2406_06988
