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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_06988.AttackZone

/-!
# Optimal Magnitude AC False Data Injection Attacks and Stealthiness Analysis

Formalization of Sections III–IV of Iranpour and Narimani,
*AC False Data Injection Attacks in Power Systems: Design and Optimization* (`arXiv:2406.06988v2`),
built on `Papers.arxiv_2406_06988.AttackZone` and `Papers.arxiv_2406_06988.PiPowerFlow` under
standard Lean axioms.

## Main declarations

1. **State perturbation vector and quadratic attack objective (§1)**:
   - `Papers.arxiv_2406_06988.statePerturbation`,
     `Papers.arxiv_2406_06988.attackStateObjective`,
     `Papers.arxiv_2406_06988.attackStateObjective_nonneg`,
     `Papers.arxiv_2406_06988.attackStateObjective_eq_zero_iff`.
   - `Papers.arxiv_2406_06988.attackStateDeltaL2`,
     `Papers.arxiv_2406_06988.attackStateDeltaL2_norm_sq`.
2. **AC power flow and branch overload feasibility (§2)**:
   - `Papers.arxiv_2406_06988.IsAttackFeasible`,
     `Papers.arxiv_2406_06988.preState_feasible_of_overload_one`,
     `Papers.arxiv_2406_06988.attackStateObjective_zero_optimal_of_overload_one`.
3. **Compiled-source discrepancy witnesses for Section III (§3)**:
   - `Papers.arxiv_2406_06988.piFromActive_eq_fixed_remote_of_boundary`,
     `Papers.arxiv_2406_06988.eq_pki1_fixed_remote_voltage_counterexample`,
     `Papers.arxiv_2406_06988.overload_index_order_counterexample`.
4. **Existence of globally optimal AC FDI attacks (§4)**:
   - `Papers.arxiv_2406_06988.exists_optimal_ac_fdia_attack`.
5. **Full SCADA and PMU attack vector and residual stealthiness (§5)**:
   - `Papers.arxiv_2406_06988.pmuFromCurrents`,
     `Papers.arxiv_2406_06988.pmuToCurrents`,
     `Papers.arxiv_2406_06988.scadaPmuMeasurement`,
     `Papers.arxiv_2406_06988.scadaPmuAttackVector`,
     `Papers.arxiv_2406_06988.scadaPmuAttackVector_isBoundarySupported`,
     `Papers.arxiv_2406_06988.scadaPmuAttackVector_stealthy`,
     `Papers.arxiv_2406_06988.optimalAttack_smaller_objective_than_nonOptimal`,
     `Papers.arxiv_2406_06988.optimalAttack_deltaL2_norm_le`.
6. **IEEE 118-bus partition structure and optimal vs. non-optimal witnesses (§6)**:
   - `Papers.arxiv_2406_06988.attackZone_partition_cards`,
     `Papers.arxiv_2406_06988.ieee118_attackZone_partition_witness`,
     `Papers.arxiv_2406_06988.piCircuit_optimal_vs_nonOptimal_attack_witness`.

## Source correspondence

Anchored to `main.tex` (Sections III–IV):
- Eqs. (3)–(4): §1 (`statePerturbation`, `attackStateObjective`, `attackStateDeltaL2`).
- Eqs. (5)–(12): §2 (`IsAttackFeasible`) and §4 (`exists_optimal_ac_fdia_attack`).
- Eqs. (14a)–(15): §5 (`pmuFromCurrents`, `pmuToCurrents`, `scadaPmuMeasurement`,
  `scadaPmuAttackVector`).
- Section IV: §6 (`attackZone_partition_cards`, `ieee118_attackZone_partition_witness`,
  `piCircuit_optimal_vs_nonOptimal_attack_witness`).

## Formalization notes

1. **Eqs. (7)–(10) (fixed remote bus voltage on interior lines)**: the branch flow formulas fix
   `(V_m, θ_m)` rather than `(V~_m, θ~_m)`, which agrees with `Π`-circuit AC flows when `m` is a
   boundary bus but strictly disagrees on interior branches where `m` varies; witnessed by
   `eq_pki1_fixed_remote_voltage_counterexample`.
2. **Eqs. (11)–(12) (overload index order)**: the constraint equates receiving-end flow `P~_{ml}`
   (`Q~_{ml}`) to scaled sending-end flow `W_{lm} P_{lm}^{PF}` (`W_{lm} Q_{lm}^{PF}`), which fails
   even at the unattacked state (`W_{lm} = 1`) whenever `P_{ml} ≠ P_{lm}`; witnessed by
   `overload_index_order_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06988

open PiPowerFlow

/-! ### 1. State Perturbation Vector and Quadratic Attack Objective -/

section StateObjective

/-- State perturbation vector `c(m) = (vPost m - vPre m, θPost m - θPre m)`. -/
def statePerturbation {V : Type*} (vPre θPre vPost θPost : V → ℝ) : V → ℝ × ℝ :=
  fun m ↦ (vPost m - vPre m, θPost m - θPre m)

theorem statePerturbation_def {V : Type*} (vPre θPre vPost θPost : V → ℝ) :
    statePerturbation vPre θPre vPost θPost =
      fun m ↦ (vPost m - vPre m, θPost m - θPre m) := rfl

@[simp, grind =]
theorem statePerturbation_apply {V : Type*} (vPre θPre vPost θPost : V → ℝ) (m : V) :
    statePerturbation vPre θPre vPost θPost m = (vPost m - vPre m, θPost m - θPre m) := rfl

/-- Quadratic attack magnitude objective summing squared voltage-magnitude and angle deviations
over `attackBuses`. -/
def attackStateObjective {V : Type*} (attackBuses : Finset V) (vPre θPre vPost θPost : V → ℝ) :
    ℝ :=
  ∑ m ∈ attackBuses, ((vPost m - vPre m) ^ 2 + (θPost m - θPre m) ^ 2)

theorem attackStateObjective_def {V : Type*} (attackBuses : Finset V)
    (vPre θPre vPost θPost : V → ℝ) :
    attackStateObjective attackBuses vPre θPre vPost θPost =
      ∑ m ∈ attackBuses, ((vPost m - vPre m) ^ 2 + (θPost m - θPre m) ^ 2) := rfl

@[simp, grind =]
theorem attackStateObjective_apply {V : Type*} (attackBuses : Finset V)
    (vPre θPre vPost θPost : V → ℝ) :
    attackStateObjective attackBuses vPre θPre vPost θPost =
      ∑ m ∈ attackBuses, ((vPost m - vPre m) ^ 2 + (θPost m - θPre m) ^ 2) := rfl

/-- Evaluating `attackStateObjective` at equal pre- and post-attack states yields zero. -/
theorem attackStateObjective_self {V : Type*} (attackBuses : Finset V) (v θ : V → ℝ) :
    attackStateObjective attackBuses v θ v θ = 0 := by
  simp [attackStateObjective_apply]

/-- Nonnegativity of `attackStateObjective`. -/
theorem attackStateObjective_nonneg {V : Type*} (attackBuses : Finset V)
    (vPre θPre vPost θPost : V → ℝ) :
    0 ≤ attackStateObjective attackBuses vPre θPre vPost θPost := by
  rw [attackStateObjective_apply]
  exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `attackStateObjective` vanishes if and only if post- and pre-attack voltage magnitudes and
angles coincide at every bus in `attackBuses`. -/
theorem attackStateObjective_eq_zero_iff {V : Type*} (attackBuses : Finset V)
    (vPre θPre vPost θPost : V → ℝ) :
    attackStateObjective attackBuses vPre θPre vPost θPost = 0 ↔
      ∀ m ∈ attackBuses, vPost m = vPre m ∧ θPost m = θPre m := by
  rw [attackStateObjective_apply, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))]
  refine forall₂_congr fun m _ ↦ ?_
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [sub_eq_zero]

/-- Embedding of the attack-bus voltage magnitude and angle perturbations into the Euclidean `L²`
space `EuclideanSpace ℝ (↥attackBuses ⊕ ↥attackBuses)`. -/
noncomputable def attackStateDeltaL2 {V : Type*} (attackBuses : Finset V)
    (vPre θPre vPost θPost : V → ℝ) :
    EuclideanSpace ℝ (↥attackBuses ⊕ ↥attackBuses) :=
  WithLp.toLp 2 (Sum.elim (fun m : ↥attackBuses ↦ vPost m.1 - vPre m.1)
    (fun m : ↥attackBuses ↦ θPost m.1 - θPre m.1))

theorem attackStateDeltaL2_def {V : Type*} (attackBuses : Finset V)
    (vPre θPre vPost θPost : V → ℝ) :
    attackStateDeltaL2 attackBuses vPre θPre vPost θPost =
      WithLp.toLp 2 (Sum.elim (fun m : ↥attackBuses ↦ vPost m.1 - vPre m.1)
        (fun m : ↥attackBuses ↦ θPost m.1 - θPre m.1)) := rfl

@[simp, grind =]
theorem attackStateDeltaL2_apply_inl {V : Type*} (attackBuses : Finset V)
    (vPre θPre vPost θPost : V → ℝ) (m : ↥attackBuses) :
    attackStateDeltaL2 attackBuses vPre θPre vPost θPost (Sum.inl m) =
      vPost m.1 - vPre m.1 := rfl

@[simp, grind =]
theorem attackStateDeltaL2_apply_inr {V : Type*} (attackBuses : Finset V)
    (vPre θPre vPost θPost : V → ℝ) (m : ↥attackBuses) :
    attackStateDeltaL2 attackBuses vPre θPre vPost θPost (Sum.inr m) =
      θPost m.1 - θPre m.1 := rfl

/-- Squared Euclidean `L²` norm of `attackStateDeltaL2` equals `attackStateObjective`. -/
theorem attackStateDeltaL2_norm_sq {V : Type*} (attackBuses : Finset V)
    (vPre θPre vPost θPost : V → ℝ) :
    ‖attackStateDeltaL2 attackBuses vPre θPre vPost θPost‖ ^ 2 =
      attackStateObjective attackBuses vPre θPre vPost θPost := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, attackStateObjective_apply]
  simp only [attackStateDeltaL2_apply_inl, attackStateDeltaL2_apply_inr, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_coe_sort attackBuses (fun m ↦ (vPost m - vPre m) ^ 2),
    Finset.sum_coe_sort attackBuses (fun m ↦ (θPost m - θPre m) ^ 2),
    ← Finset.sum_add_distrib]

end StateObjective

/-! ### 2. AC Power Flow and Overload Feasibility -/

section AttackFeasibility

/-- Feasibility predicate for the optimal AC FDI attack problem: boundary confinement outside
`attackBuses \ boundaryBuses`, nodal active/reactive power balance on `powerBalBuses`, and
sending-end active/reactive overload scaling by `overloadFactor` on `targetEdge`. -/
def IsAttackFeasible {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh pGen pDem qGen qDem : V → ℝ) (g b bc : E → ℝ)
    (attackBuses boundaryBuses powerBalBuses : Finset V) (targetEdge : E)
    (overloadFactor : ℝ) (vPre θPre vPost θPost : V → ℝ) : Prop :=
  IsBoundaryConfined attackBuses boundaryBuses vPre θPre vPost θPost ∧
    (∀ i ∈ powerBalBuses,
      nodalPiOutActive fromNode toNode gsh g b vPost θPost i = pGen i - pDem i ∧
        nodalPiOutReactive fromNode toNode bsh g b bc vPost θPost i = qGen i - qDem i) ∧
    (piFromActive (g targetEdge) (b targetEdge)
        (vPost (fromNode targetEdge)) (vPost (toNode targetEdge))
        (θPost (fromNode targetEdge)) (θPost (toNode targetEdge)) =
      overloadFactor *
        piFromActive (g targetEdge) (b targetEdge)
          (vPre (fromNode targetEdge)) (vPre (toNode targetEdge))
          (θPre (fromNode targetEdge)) (θPre (toNode targetEdge)) ∧
     piFromReactive (g targetEdge) (b targetEdge) (bc targetEdge)
        (vPost (fromNode targetEdge)) (vPost (toNode targetEdge))
        (θPost (fromNode targetEdge)) (θPost (toNode targetEdge)) =
      overloadFactor *
        piFromReactive (g targetEdge) (b targetEdge) (bc targetEdge)
          (vPre (fromNode targetEdge)) (vPre (toNode targetEdge))
          (θPre (fromNode targetEdge)) (θPre (toNode targetEdge)))

theorem isAttackFeasible_def {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh pGen pDem qGen qDem : V → ℝ) (g b bc : E → ℝ)
    (attackBuses boundaryBuses powerBalBuses : Finset V) (targetEdge : E)
    (overloadFactor : ℝ) (vPre θPre vPost θPost : V → ℝ) :
    IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
        attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor
        vPre θPre vPost θPost =
      (IsBoundaryConfined attackBuses boundaryBuses vPre θPre vPost θPost ∧
        (∀ i ∈ powerBalBuses,
          nodalPiOutActive fromNode toNode gsh g b vPost θPost i = pGen i - pDem i ∧
            nodalPiOutReactive fromNode toNode bsh g b bc vPost θPost i = qGen i - qDem i) ∧
        (piFromActive (g targetEdge) (b targetEdge)
            (vPost (fromNode targetEdge)) (vPost (toNode targetEdge))
            (θPost (fromNode targetEdge)) (θPost (toNode targetEdge)) =
          overloadFactor *
            piFromActive (g targetEdge) (b targetEdge)
              (vPre (fromNode targetEdge)) (vPre (toNode targetEdge))
              (θPre (fromNode targetEdge)) (θPre (toNode targetEdge)) ∧
         piFromReactive (g targetEdge) (b targetEdge) (bc targetEdge)
            (vPost (fromNode targetEdge)) (vPost (toNode targetEdge))
            (θPost (fromNode targetEdge)) (θPost (toNode targetEdge)) =
          overloadFactor *
            piFromReactive (g targetEdge) (b targetEdge) (bc targetEdge)
              (vPre (fromNode targetEdge)) (vPre (toNode targetEdge))
              (θPre (fromNode targetEdge)) (θPre (toNode targetEdge)))) := rfl

theorem isAttackFeasible_iff {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh pGen pDem qGen qDem : V → ℝ) (g b bc : E → ℝ)
    (attackBuses boundaryBuses powerBalBuses : Finset V) (targetEdge : E)
    (overloadFactor : ℝ) (vPre θPre vPost θPost : V → ℝ) :
    IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
        attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor
        vPre θPre vPost θPost ↔
      (IsBoundaryConfined attackBuses boundaryBuses vPre θPre vPost θPost ∧
        (∀ i ∈ powerBalBuses,
          nodalPiOutActive fromNode toNode gsh g b vPost θPost i = pGen i - pDem i ∧
            nodalPiOutReactive fromNode toNode bsh g b bc vPost θPost i = qGen i - qDem i) ∧
        (piFromActive (g targetEdge) (b targetEdge)
            (vPost (fromNode targetEdge)) (vPost (toNode targetEdge))
            (θPost (fromNode targetEdge)) (θPost (toNode targetEdge)) =
          overloadFactor *
            piFromActive (g targetEdge) (b targetEdge)
              (vPre (fromNode targetEdge)) (vPre (toNode targetEdge))
              (θPre (fromNode targetEdge)) (θPre (toNode targetEdge)) ∧
         piFromReactive (g targetEdge) (b targetEdge) (bc targetEdge)
            (vPost (fromNode targetEdge)) (vPost (toNode targetEdge))
            (θPost (fromNode targetEdge)) (θPost (toNode targetEdge)) =
          overloadFactor *
            piFromReactive (g targetEdge) (b targetEdge) (bc targetEdge)
              (vPre (fromNode targetEdge)) (vPre (toNode targetEdge))
              (θPre (fromNode targetEdge)) (θPre (toNode targetEdge)))) := .rfl

/-- When `overloadFactor = 1` and the pre-attack state `(vPre, θPre)` satisfies nodal balance on
`powerBalBuses`, `(vPre, θPre)` itself is attack-feasible. -/
theorem preState_feasible_of_overload_one {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh pGen pDem qGen qDem : V → ℝ) (g b bc : E → ℝ)
    (attackBuses boundaryBuses powerBalBuses : Finset V) (targetEdge : E)
    (vPre θPre : V → ℝ)
    (hbal : ∀ i ∈ powerBalBuses,
      nodalPiOutActive fromNode toNode gsh g b vPre θPre i = pGen i - pDem i ∧
        nodalPiOutReactive fromNode toNode bsh g b bc vPre θPre i = qGen i - qDem i) :
    IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
      attackBuses boundaryBuses powerBalBuses targetEdge 1 vPre θPre vPre θPre := by
  rw [isAttackFeasible_iff]
  refine ⟨fun _ _ ↦ ⟨rfl, rfl⟩, hbal, ?_⟩
  simp [one_mul]

/-- When `overloadFactor = 1` and the pre-attack state satisfies nodal balance on `powerBalBuses`,
the zero attack `(vPre, θPre)` is feasible and globally minimizes `attackStateObjective`. -/
theorem attackStateObjective_zero_optimal_of_overload_one {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh pGen pDem qGen qDem : V → ℝ) (g b bc : E → ℝ)
    (attackBuses boundaryBuses powerBalBuses : Finset V) (targetEdge : E)
    (vPre θPre : V → ℝ)
    (hbal : ∀ i ∈ powerBalBuses,
      nodalPiOutActive fromNode toNode gsh g b vPre θPre i = pGen i - pDem i ∧
        nodalPiOutReactive fromNode toNode bsh g b bc vPre θPre i = qGen i - qDem i) :
    IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
        attackBuses boundaryBuses powerBalBuses targetEdge 1 vPre θPre vPre θPre ∧
      attackStateObjective attackBuses vPre θPre vPre θPre = 0 ∧
      ∀ vPost θPost : V → ℝ,
        IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
          attackBuses boundaryBuses powerBalBuses targetEdge 1 vPre θPre vPost θPost →
        attackStateObjective attackBuses vPre θPre vPre θPre ≤
          attackStateObjective attackBuses vPre θPre vPost θPost := by
  refine ⟨preState_feasible_of_overload_one fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
      attackBuses boundaryBuses powerBalBuses targetEdge vPre θPre hbal,
    attackStateObjective_self attackBuses vPre θPre, fun vPost θPost _ ↦ ?_⟩
  rw [attackStateObjective_self]
  exact attackStateObjective_nonneg attackBuses vPre θPre vPost θPost

end AttackFeasibility

/-! ### 3. Compiled-Source Discrepancy Witnesses for Section III -/

section SectionIIIDiscrepancies

/-- When the receiving bus `toNode e` lies in `boundaryBuses`, boundary confinement fixes its
voltage magnitude and angle so the fixed-remote formula matches the true post-attack sending-end
active power flow. -/
theorem piFromActive_eq_fixed_remote_of_boundary {V E : Type*} [DecidableEq V]
    (fromNode toNode : E → V) (attackBuses boundaryBuses : Finset V) (g b : E → ℝ)
    {vPre θPre vPost θPost : V → ℝ}
    (hconf : IsBoundaryConfined attackBuses boundaryBuses vPre θPre vPost θPost)
    {e : E} (hm : toNode e ∈ boundaryBuses) :
    piFromActive (g e) (b e)
        (vPost (fromNode e)) (vPost (toNode e)) (θPost (fromNode e)) (θPost (toNode e)) =
      piFromActive (g e) (b e)
        (vPost (fromNode e)) (vPre (toNode e)) (θPost (fromNode e)) (θPre (toNode e)) := by
  have hto := hconf.eq_of_mem_boundaryBuses hm
  rw [hto.1, hto.2]

/-- Counterexample on a non-degenerate `3`-bus `\Pi`-circuit network (`0 < g e`, `b e ≠ 0`) with
interior branch `e = 0` (`0 → 1`) where both endpoints are interior attack buses: fixing the
remote bus voltage `(vPre 1, θPre 1)` in the branch flow formula strictly disagrees with the true
post-attack sending-end active power flow `piFromActive`. -/
theorem eq_pki1_fixed_remote_voltage_counterexample :
    let fromNode : Fin 2 → Fin 3 := ![0, 1]
    let toNode : Fin 2 → Fin 3 := ![1, 2]
    let g : Fin 2 → ℝ := ![1, 1]
    let b : Fin 2 → ℝ := ![-2, -2]
    let attackBuses : Finset (Fin 3) := {0, 1, 2}
    let boundaryBuses : Finset (Fin 3) := {2}
    let vPre : Fin 3 → ℝ := ![1, 1, 1]
    let θPre : Fin 3 → ℝ := ![0, 0, 0]
    let vPost : Fin 3 → ℝ := ![6 / 5, 11 / 10, 1]
    let θPost : Fin 3 → ℝ := ![0, 0, 0]
    (∀ e : Fin 2, 0 < g e ∧ b e ≠ 0) ∧
      IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses ∧
      IsBoundaryConfined attackBuses boundaryBuses vPre θPre vPost θPost ∧
      toNode 0 ∉ boundaryBuses ∧
      piFromActive (g 0) (b 0)
          (vPost (fromNode 0)) (vPost (toNode 0)) (θPost (fromNode 0)) (θPost (toNode 0)) ≠
        piFromActive (g 0) (b 0)
          (vPost (fromNode 0)) (vPre (toNode 0)) (θPost (fromNode 0)) (θPre (toNode 0)) := by
  intro fromNode toNode g b attackBuses boundaryBuses vPre θPre vPost θPost
  refine ⟨?_, ?_, ?_, by decide, ?_⟩
  · intro e
    fin_cases e <;> norm_num [g, b]
  · rw [isEnclosedAttackZone_iff]
    refine ⟨by decide, fun e _ ↦ ⟨by fin_cases e <;> decide, by fin_cases e <;> decide⟩⟩
  · intro m hm
    fin_cases m
    · exfalso; exact hm (by decide)
    · exfalso; exact hm (by decide)
    · exact ⟨rfl, rfl⟩
  · simp only [piFromActive_def, fromNode, toNode, g, b, vPre, θPre, vPost, θPost,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, Real.cos_zero, Real.sin_zero]
    norm_num

/-- Counterexample on a non-degenerate `2`-bus `\Pi`-circuit (`0 < g 0`, `b 0 ≠ 0`) demonstrating
that the receiving-end flow `piToActive` differs from `overloadFactor * piFromActive` both at the
unattacked state (`overloadFactor = 1`) and at a post-attack state achieving sending-end overload
`overloadFactor = 3 / 2`. -/
theorem overload_index_order_counterexample :
    let g : ℝ := 1
    let b : ℝ := -1
    let vPre₀ : ℝ := 1
    let vPre₁ : ℝ := 1
    let θPre₀ : ℝ := Real.pi / 2
    let θPre₁ : ℝ := 0
    let vPost₀ : ℝ := 1
    let vPost₁ : ℝ := 2
    let θPost₀ : ℝ := Real.pi / 2
    let θPost₁ : ℝ := 0
    (0 < g ∧ b ≠ 0) ∧
      piToActive g b vPre₀ vPre₁ θPre₀ θPre₁ ≠
        1 * piFromActive g b vPre₀ vPre₁ θPre₀ θPre₁ ∧
      piFromActive g b vPost₀ vPost₁ θPost₀ θPost₁ =
        (3 / 2) * piFromActive g b vPre₀ vPre₁ θPre₀ θPre₁ ∧
      piToActive g b vPost₀ vPost₁ θPost₀ θPost₁ ≠
        (3 / 2) * piFromActive g b vPre₀ vPre₁ θPre₀ θPre₁ := by
  intro g b vPre₀ vPre₁ θPre₀ θPre₁ vPost₀ vPost₁ θPost₀ θPost₁
  refine ⟨⟨by norm_num [g], by norm_num [b]⟩, ?_, ?_, ?_⟩
  · simp only [piToActive_def, piFromActive_def, g, b, vPre₀, vPre₁, θPre₀, θPre₁, sub_zero,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  · simp only [piFromActive_def, g, b, vPre₀, vPre₁, θPre₀, θPre₁, vPost₀, vPost₁, θPost₀, θPost₁,
      sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  · simp only [piToActive_def, piFromActive_def, g, b, vPre₀, vPre₁, θPre₀, θPre₁, vPost₀, vPost₁,
      θPost₀, θPost₁, sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num

end SectionIIIDiscrepancies

/-! ### 4. Existence of Globally Optimal AC FDI Attacks -/

section GlobalMinimizerExistence

private theorem continuous_piFromActive_state {V E : Type*} (fromNode toNode : E → V)
    (g b : E → ℝ) (e : E) :
    Continuous fun p : (V → ℝ) × (V → ℝ) ↦
      piFromActive (g e) (b e)
        (p.1 (fromNode e)) (p.1 (toNode e)) (p.2 (fromNode e)) (p.2 (toNode e)) := by
  simp_rw [piFromActive_def]
  fun_prop

private theorem continuous_piToActive_state {V E : Type*} (fromNode toNode : E → V)
    (g b : E → ℝ) (e : E) :
    Continuous fun p : (V → ℝ) × (V → ℝ) ↦
      piToActive (g e) (b e)
        (p.1 (fromNode e)) (p.1 (toNode e)) (p.2 (fromNode e)) (p.2 (toNode e)) := by
  simp_rw [piToActive_def]
  fun_prop

private theorem continuous_piFromReactive_state {V E : Type*} (fromNode toNode : E → V)
    (g b bc : E → ℝ) (e : E) :
    Continuous fun p : (V → ℝ) × (V → ℝ) ↦
      piFromReactive (g e) (b e) (bc e)
        (p.1 (fromNode e)) (p.1 (toNode e)) (p.2 (fromNode e)) (p.2 (toNode e)) := by
  simp_rw [piFromReactive_def]
  fun_prop

private theorem continuous_piToReactive_state {V E : Type*} (fromNode toNode : E → V)
    (g b bc : E → ℝ) (e : E) :
    Continuous fun p : (V → ℝ) × (V → ℝ) ↦
      piToReactive (g e) (b e) (bc e)
        (p.1 (fromNode e)) (p.1 (toNode e)) (p.2 (fromNode e)) (p.2 (toNode e)) := by
  simp_rw [piToReactive_def]
  fun_prop

private theorem continuous_nodalPiOutActive_state {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh : V → ℝ) (g b : E → ℝ) (i : V) :
    Continuous fun p : (V → ℝ) × (V → ℝ) ↦
      nodalPiOutActive fromNode toNode gsh g b p.1 p.2 i := by
  simp_rw [nodalPiOutActive_apply]
  refine Continuous.add (Continuous.add ?_ ?_) ?_
  · fun_prop
  · refine continuous_finsetSum _ fun e _ ↦ ?_
    split_ifs
    · exact continuous_piFromActive_state fromNode toNode g b e
    · exact continuous_const
  · refine continuous_finsetSum _ fun e _ ↦ ?_
    split_ifs
    · exact continuous_piToActive_state fromNode toNode g b e
    · exact continuous_const

private theorem continuous_nodalPiOutReactive_state {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (bsh : V → ℝ) (g b bc : E → ℝ) (i : V) :
    Continuous fun p : (V → ℝ) × (V → ℝ) ↦
      nodalPiOutReactive fromNode toNode bsh g b bc p.1 p.2 i := by
  simp_rw [nodalPiOutReactive_apply]
  refine Continuous.add (Continuous.add ?_ ?_) ?_
  · fun_prop
  · refine continuous_finsetSum _ fun e _ ↦ ?_
    split_ifs
    · exact continuous_piFromReactive_state fromNode toNode g b bc e
    · exact continuous_const
  · refine continuous_finsetSum _ fun e _ ↦ ?_
    split_ifs
    · exact continuous_piToReactive_state fromNode toNode g b bc e
    · exact continuous_const

private theorem continuous_attackStateObjective_state {V : Type*} (attackBuses : Finset V)
    (vPre θPre : V → ℝ) :
    Continuous fun p : (V → ℝ) × (V → ℝ) ↦
      attackStateObjective attackBuses vPre θPre p.1 p.2 := by
  simp_rw [attackStateObjective_apply]
  refine continuous_finsetSum _ fun m _ ↦ ?_
  fun_prop

private theorem isClosed_isAttackFeasible {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh pGen pDem qGen qDem : V → ℝ) (g b bc : E → ℝ)
    (attackBuses boundaryBuses powerBalBuses : Finset V) (targetEdge : E)
    (overloadFactor : ℝ) (vPre θPre : V → ℝ) :
    IsClosed {p : (V → ℝ) × (V → ℝ) |
      IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
        attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre p.1 p.2} := by
  have h1 : IsClosed {p : (V → ℝ) × (V → ℝ) |
      IsBoundaryConfined attackBuses boundaryBuses vPre θPre p.1 p.2} := by
    have heq :
        {p : (V → ℝ) × (V → ℝ) |
          IsBoundaryConfined attackBuses boundaryBuses vPre θPre p.1 p.2} =
        ⋂ (m : V) (_ : m ∉ attackBuses \ boundaryBuses),
          ({p : (V → ℝ) × (V → ℝ) | p.1 m = vPre m} ∩
            {p : (V → ℝ) × (V → ℝ) | p.2 m = θPre m}) := by
      ext p
      simp [isBoundaryConfined_iff]
    rw [heq]
    refine isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦ ?_
    exact (isClosed_eq ((continuous_apply m).comp continuous_fst) continuous_const).inter
      (isClosed_eq ((continuous_apply m).comp continuous_snd) continuous_const)
  have h2 : IsClosed {p : (V → ℝ) × (V → ℝ) |
      ∀ i ∈ powerBalBuses,
        nodalPiOutActive fromNode toNode gsh g b p.1 p.2 i = pGen i - pDem i ∧
          nodalPiOutReactive fromNode toNode bsh g b bc p.1 p.2 i = qGen i - qDem i} := by
    have heq :
        {p : (V → ℝ) × (V → ℝ) |
          ∀ i ∈ powerBalBuses,
            nodalPiOutActive fromNode toNode gsh g b p.1 p.2 i = pGen i - pDem i ∧
              nodalPiOutReactive fromNode toNode bsh g b bc p.1 p.2 i = qGen i - qDem i} =
        ⋂ (i : V) (_ : i ∈ powerBalBuses),
          ({p : (V → ℝ) × (V → ℝ) |
              nodalPiOutActive fromNode toNode gsh g b p.1 p.2 i = pGen i - pDem i} ∩
            {p : (V → ℝ) × (V → ℝ) |
              nodalPiOutReactive fromNode toNode bsh g b bc p.1 p.2 i = qGen i - qDem i}) := by
      ext p
      simp
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
    exact (isClosed_eq (continuous_nodalPiOutActive_state fromNode toNode gsh g b i)
        continuous_const).inter
      (isClosed_eq (continuous_nodalPiOutReactive_state fromNode toNode bsh g b bc i)
        continuous_const)
  have h3 : IsClosed {p : (V → ℝ) × (V → ℝ) |
      piFromActive (g targetEdge) (b targetEdge)
          (p.1 (fromNode targetEdge)) (p.1 (toNode targetEdge))
          (p.2 (fromNode targetEdge)) (p.2 (toNode targetEdge)) =
        overloadFactor *
          piFromActive (g targetEdge) (b targetEdge)
            (vPre (fromNode targetEdge)) (vPre (toNode targetEdge))
            (θPre (fromNode targetEdge)) (θPre (toNode targetEdge)) ∧
      piFromReactive (g targetEdge) (b targetEdge) (bc targetEdge)
          (p.1 (fromNode targetEdge)) (p.1 (toNode targetEdge))
          (p.2 (fromNode targetEdge)) (p.2 (toNode targetEdge)) =
        overloadFactor *
          piFromReactive (g targetEdge) (b targetEdge) (bc targetEdge)
            (vPre (fromNode targetEdge)) (vPre (toNode targetEdge))
            (θPre (fromNode targetEdge)) (θPre (toNode targetEdge))} :=
    (isClosed_eq (continuous_piFromActive_state fromNode toNode g b targetEdge)
        continuous_const).inter
      (isClosed_eq (continuous_piFromReactive_state fromNode toNode g b bc targetEdge)
        continuous_const)
  have hcomb :
      {p : (V → ℝ) × (V → ℝ) |
        IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
          attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre p.1 p.2} =
      {p : (V → ℝ) × (V → ℝ) |
        IsBoundaryConfined attackBuses boundaryBuses vPre θPre p.1 p.2} ∩
      ({p : (V → ℝ) × (V → ℝ) |
        ∀ i ∈ powerBalBuses,
          nodalPiOutActive fromNode toNode gsh g b p.1 p.2 i = pGen i - pDem i ∧
            nodalPiOutReactive fromNode toNode bsh g b bc p.1 p.2 i = qGen i - qDem i} ∩
      {p : (V → ℝ) × (V → ℝ) |
        piFromActive (g targetEdge) (b targetEdge)
            (p.1 (fromNode targetEdge)) (p.1 (toNode targetEdge))
            (p.2 (fromNode targetEdge)) (p.2 (toNode targetEdge)) =
          overloadFactor *
            piFromActive (g targetEdge) (b targetEdge)
              (vPre (fromNode targetEdge)) (vPre (toNode targetEdge))
              (θPre (fromNode targetEdge)) (θPre (toNode targetEdge)) ∧
        piFromReactive (g targetEdge) (b targetEdge) (bc targetEdge)
            (p.1 (fromNode targetEdge)) (p.1 (toNode targetEdge))
            (p.2 (fromNode targetEdge)) (p.2 (toNode targetEdge)) =
          overloadFactor *
            piFromReactive (g targetEdge) (b targetEdge) (bc targetEdge)
              (vPre (fromNode targetEdge)) (vPre (toNode targetEdge))
              (θPre (fromNode targetEdge)) (θPre (toNode targetEdge))}) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isAttackFeasible_iff]
  rw [hcomb]
  exact h1.inter (h2.inter h3)

private theorem isCompact_attackSublevel {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh pGen pDem qGen qDem : V → ℝ) (g b bc : E → ℝ)
    (attackBuses boundaryBuses powerBalBuses : Finset V) (targetEdge : E)
    (overloadFactor : ℝ) (vPre θPre : V → ℝ) (M : ℝ) (hM : 0 ≤ M) :
    IsCompact {p : (V → ℝ) × (V → ℝ) |
      IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
        attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre p.1 p.2 ∧
      attackStateObjective attackBuses vPre θPre p.1 p.2 ≤ M} := by
  have hR_nonneg : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
  have hR_sq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM
  have hK : IsCompact
      ((Set.univ.pi fun m ↦ Set.Icc (vPre m - Real.sqrt M) (vPre m + Real.sqrt M)) ×ˢ
        (Set.univ.pi fun m ↦ Set.Icc (θPre m - Real.sqrt M) (θPre m + Real.sqrt M))) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hclosed : IsClosed {p : (V → ℝ) × (V → ℝ) |
      IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
        attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre p.1 p.2 ∧
      attackStateObjective attackBuses vPre θPre p.1 p.2 ≤ M} :=
    (isClosed_isAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
      attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre).inter
      (isClosed_le (continuous_attackStateObjective_state attackBuses vPre θPre) continuous_const)
  refine IsCompact.of_isClosed_subset hK hclosed ?_
  rintro ⟨v, θ⟩ ⟨hfeas, hle⟩
  dsimp only at hfeas hle
  refine ⟨fun m _ ↦ ?_, fun m _ ↦ ?_⟩
  · by_cases hm : m ∈ attackBuses
    · have h1 : (v m - vPre m) ^ 2 ≤ (v m - vPre m) ^ 2 + (θ m - θPre m) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg (θ m - θPre m))
      have h2 : (v m - vPre m) ^ 2 + (θ m - θPre m) ^ 2 ≤
          attackStateObjective attackBuses vPre θPre v θ := by
        rw [attackStateObjective_apply]
        exact Finset.single_le_sum
          (fun x _ ↦ add_nonneg (sq_nonneg (v x - vPre x)) (sq_nonneg (θ x - θPre x))) hm
      have hsq : (v m - vPre m) ^ 2 ≤ Real.sqrt M ^ 2 := by linarith
      have habs : |v m - vPre m| ≤ Real.sqrt M := by
        simpa [abs_of_nonneg hR_nonneg] using sq_le_sq.mp hsq
      rw [abs_sub_le_iff] at habs
      exact ⟨by linarith, by linarith⟩
    · rw [isAttackFeasible_iff] at hfeas
      have hvm : v m = vPre m := (hfeas.1.eq_of_notMem_attackBuses hm).1
      change v m ∈ Set.Icc (vPre m - Real.sqrt M) (vPre m + Real.sqrt M)
      rw [hvm]
      exact ⟨by linarith, by linarith⟩
  · by_cases hm : m ∈ attackBuses
    · have h1 : (θ m - θPre m) ^ 2 ≤ (v m - vPre m) ^ 2 + (θ m - θPre m) ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg (v m - vPre m))
      have h2 : (v m - vPre m) ^ 2 + (θ m - θPre m) ^ 2 ≤
          attackStateObjective attackBuses vPre θPre v θ := by
        rw [attackStateObjective_apply]
        exact Finset.single_le_sum
          (fun x _ ↦ add_nonneg (sq_nonneg (v x - vPre x)) (sq_nonneg (θ x - θPre x))) hm
      have hsq : (θ m - θPre m) ^ 2 ≤ Real.sqrt M ^ 2 := by linarith
      have habs : |θ m - θPre m| ≤ Real.sqrt M := by
        simpa [abs_of_nonneg hR_nonneg] using sq_le_sq.mp hsq
      rw [abs_sub_le_iff] at habs
      exact ⟨by linarith, by linarith⟩
    · rw [isAttackFeasible_iff] at hfeas
      have hθm : θ m = θPre m := (hfeas.1.eq_of_notMem_attackBuses hm).2
      change θ m ∈ Set.Icc (θPre m - Real.sqrt M) (θPre m + Real.sqrt M)
      rw [hθm]
      exact ⟨by linarith, by linarith⟩

/-- Existence of a globally optimal AC FDI attack: whenever at least one feasible post-attack state
`(v₀, θ₀)` exists on a finite-branch network, the continuous objective `attackStateObjective`
attains a global minimum over the closed bounded feasible sublevel set. -/
theorem exists_optimal_ac_fdia_attack {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh pGen pDem qGen qDem : V → ℝ) (g b bc : E → ℝ)
    (attackBuses boundaryBuses powerBalBuses : Finset V) (targetEdge : E)
    (overloadFactor : ℝ) (vPre θPre v₀ θ₀ : V → ℝ)
    (h₀ : IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
      attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre v₀ θ₀) :
    ∃ vOpt θOpt : V → ℝ,
      IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
        attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre vOpt θOpt ∧
      ∀ v θ : V → ℝ,
        IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
          attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre v θ →
        attackStateObjective attackBuses vPre θPre vOpt θOpt ≤
          attackStateObjective attackBuses vPre θPre v θ := by
  let M : ℝ := attackStateObjective attackBuses vPre θPre v₀ θ₀
  have hT_compact := isCompact_attackSublevel fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
    attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre
    M (attackStateObjective_nonneg attackBuses vPre θPre v₀ θ₀)
  have hobj_cont := continuous_attackStateObjective_state attackBuses vPre θPre
  have hne : Set.Nonempty {p : (V → ℝ) × (V → ℝ) |
      IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
        attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre p.1 p.2 ∧
      attackStateObjective attackBuses vPre θPre p.1 p.2 ≤ M} :=
    ⟨(v₀, θ₀), h₀, le_rfl⟩
  obtain ⟨⟨vOpt, θOpt⟩, ⟨hOpt_feas, hOpt_le⟩, hOpt_min⟩ :=
    hT_compact.exists_isMinOn hne hobj_cont.continuousOn
  refine ⟨vOpt, θOpt, hOpt_feas, fun v θ hfeas ↦ ?_⟩
  by_cases hle : attackStateObjective attackBuses vPre θPre v θ ≤ M
  · have hmem : (v, θ) ∈ {p : (V → ℝ) × (V → ℝ) |
        IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
          attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre p.1 p.2 ∧
        attackStateObjective attackBuses vPre θPre p.1 p.2 ≤ M} := ⟨hfeas, hle⟩
    exact hOpt_min hmem
  · push Not at hle
    exact hOpt_le.trans hle.le

end GlobalMinimizerExistence

/-! ### 5. Full SCADA and PMU Attack Vector and Residual Stealthiness -/

section ScadaPmuAttack

open Matrix

/-- Sending-end PMU branch current vector `I_f = Y_f *ᵥ V` evaluated at polar voltages `(v, θ)`. -/
noncomputable def pmuFromCurrents {V E : Type*} [Fintype V] [DecidableEq V]
    (fromNode toNode : E → V) (g b bc : E → ℝ) (v θ : V → ℝ) : E → ℂ :=
  branchAdmittanceFromMatrix fromNode toNode g b bc *ᵥ fun m ↦ polarPhasor (v m) (θ m)

/-- Receiving-end PMU branch current vector `I_t = Y_t *ᵥ V` evaluated at polar voltages
`(v, θ)`. -/
noncomputable def pmuToCurrents {V E : Type*} [Fintype V] [DecidableEq V]
    (fromNode toNode : E → V) (g b bc : E → ℝ) (v θ : V → ℝ) : E → ℂ :=
  branchAdmittanceToMatrix fromNode toNode g b bc *ᵥ fun m ↦ polarPhasor (v m) (θ m)

theorem pmuFromCurrents_def {V E : Type*} [Fintype V] [DecidableEq V]
    (fromNode toNode : E → V) (g b bc : E → ℝ) (v θ : V → ℝ) :
    pmuFromCurrents fromNode toNode g b bc v θ =
      branchAdmittanceFromMatrix fromNode toNode g b bc *ᵥ fun m ↦ polarPhasor (v m) (θ m) := rfl

theorem pmuToCurrents_def {V E : Type*} [Fintype V] [DecidableEq V]
    (fromNode toNode : E → V) (g b bc : E → ℝ) (v θ : V → ℝ) :
    pmuToCurrents fromNode toNode g b bc v θ =
      branchAdmittanceToMatrix fromNode toNode g b bc *ᵥ fun m ↦ polarPhasor (v m) (θ m) := rfl

@[simp, grind =]
theorem pmuFromCurrents_apply {V E : Type*} [Fintype V] [DecidableEq V]
    (fromNode toNode : E → V) (g b bc : E → ℝ) (v θ : V → ℝ) (e : E) :
    pmuFromCurrents fromNode toNode g b bc v θ e =
      piFromCurrent (g e) (b e) (bc e)
        (polarPhasor (v (fromNode e)) (θ (fromNode e)))
        (polarPhasor (v (toNode e)) (θ (toNode e))) := by
  rw [pmuFromCurrents_def, branchAdmittanceFromMatrix_mulVec_apply]

@[simp, grind =]
theorem pmuToCurrents_apply {V E : Type*} [Fintype V] [DecidableEq V]
    (fromNode toNode : E → V) (g b bc : E → ℝ) (v θ : V → ℝ) (e : E) :
    pmuToCurrents fromNode toNode g b bc v θ e =
      piToCurrent (g e) (b e) (bc e)
        (polarPhasor (v (fromNode e)) (θ (fromNode e)))
        (polarPhasor (v (toNode e)) (θ (toNode e))) := by
  rw [pmuToCurrents_def, branchAdmittanceToMatrix_mulVec_apply]

/-- Under zone enclosure and boundary confinement, sending-end PMU branch currents on branches
outside `attackBranches` are invariant under the attack. -/
theorem pmuFromCurrents_eq_of_notMem_attackBranches {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (g b bc : E → ℝ) {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {e : E}
    (he : e ∉ attackBranches fromNode toNode attackBuses boundaryBuses) :
    pmuFromCurrents fromNode toNode g b bc v' θ' e =
      pmuFromCurrents fromNode toNode g b bc v θ e := by
  simp only [pmuFromCurrents_apply]
  exact piFromCurrent_eq_of_notMem_attackBranches g b bc henc hconf he

/-- Under zone enclosure and boundary confinement, receiving-end PMU branch currents on branches
outside `attackBranches` are invariant under the attack. -/
theorem pmuToCurrents_eq_of_notMem_attackBranches {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (g b bc : E → ℝ) {v θ v' θ' : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses v θ v' θ') {e : E}
    (he : e ∉ attackBranches fromNode toNode attackBuses boundaryBuses) :
    pmuToCurrents fromNode toNode g b bc v' θ' e =
      pmuToCurrents fromNode toNode g b bc v θ e := by
  simp only [pmuToCurrents_apply]
  exact piToCurrent_eq_of_notMem_attackBranches g b bc henc hconf he

/-- Explicit product codomain for combined SCADA + PMU measurements:
`(fromP, toP, fromQ, toQ)` branch flows, `(nodalP, nodalQ)` nodal injections, complex bus voltage
phasors, `(pmuFromI, pmuToI)` branch currents, and bus voltage angles. -/
abbrev ScadaPmuMeasurementSpace (V E : Type*) :=
  ((E → ℝ) × (E → ℝ) × (E → ℝ) × (E → ℝ)) ×
  ((V → ℝ) × (V → ℝ)) ×
  (V → ℂ) ×
  ((E → ℂ) × (E → ℂ)) ×
  (V → ℝ)

/-- Combined nonlinear SCADA and PMU measurement function `h(v, θ)` mapping bus voltage magnitudes
and angles to branch flows, nodal injections, bus phasors, PMU branch currents, and phase angles. -/
noncomputable def scadaPmuMeasurement {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh : V → ℝ) (g b bc : E → ℝ)
    (x : (V → ℝ) × (V → ℝ)) : ScadaPmuMeasurementSpace V E :=
  ((fun e ↦ piFromActive (g e) (b e)
      (x.1 (fromNode e)) (x.1 (toNode e)) (x.2 (fromNode e)) (x.2 (toNode e)),
    fun e ↦ piToActive (g e) (b e)
      (x.1 (fromNode e)) (x.1 (toNode e)) (x.2 (fromNode e)) (x.2 (toNode e)),
    fun e ↦ piFromReactive (g e) (b e) (bc e)
      (x.1 (fromNode e)) (x.1 (toNode e)) (x.2 (fromNode e)) (x.2 (toNode e)),
    fun e ↦ piToReactive (g e) (b e) (bc e)
      (x.1 (fromNode e)) (x.1 (toNode e)) (x.2 (fromNode e)) (x.2 (toNode e))),
   (nodalPiOutActive fromNode toNode gsh g b x.1 x.2,
    nodalPiOutReactive fromNode toNode bsh g b bc x.1 x.2),
   (fun m ↦ polarPhasor (x.1 m) (x.2 m)),
   (pmuFromCurrents fromNode toNode g b bc x.1 x.2,
    pmuToCurrents fromNode toNode g b bc x.1 x.2),
   x.2)

theorem scadaPmuMeasurement_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh : V → ℝ) (g b bc : E → ℝ)
    (x : (V → ℝ) × (V → ℝ)) :
    scadaPmuMeasurement fromNode toNode gsh bsh g b bc x =
      ((fun e ↦ piFromActive (g e) (b e)
          (x.1 (fromNode e)) (x.1 (toNode e)) (x.2 (fromNode e)) (x.2 (toNode e)),
        fun e ↦ piToActive (g e) (b e)
          (x.1 (fromNode e)) (x.1 (toNode e)) (x.2 (fromNode e)) (x.2 (toNode e)),
        fun e ↦ piFromReactive (g e) (b e) (bc e)
          (x.1 (fromNode e)) (x.1 (toNode e)) (x.2 (fromNode e)) (x.2 (toNode e)),
        fun e ↦ piToReactive (g e) (b e) (bc e)
          (x.1 (fromNode e)) (x.1 (toNode e)) (x.2 (fromNode e)) (x.2 (toNode e))),
       (nodalPiOutActive fromNode toNode gsh g b x.1 x.2,
        nodalPiOutReactive fromNode toNode bsh g b bc x.1 x.2),
       (fun m ↦ polarPhasor (x.1 m) (x.2 m)),
       (pmuFromCurrents fromNode toNode g b bc x.1 x.2,
        pmuToCurrents fromNode toNode g b bc x.1 x.2),
       x.2) := rfl

/-- Full SCADA and PMU false-data-injection attack vector `a = h(vPost, θPost) - h(vPre, θPre)`. -/
noncomputable def scadaPmuAttackVector {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh : V → ℝ) (g b bc : E → ℝ)
    (vPre θPre vPost θPost : V → ℝ) : ScadaPmuMeasurementSpace V E :=
  scadaPmuMeasurement fromNode toNode gsh bsh g b bc (vPost, θPost) -
    scadaPmuMeasurement fromNode toNode gsh bsh g b bc (vPre, θPre)

theorem scadaPmuAttackVector_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh : V → ℝ) (g b bc : E → ℝ)
    (vPre θPre vPost θPost : V → ℝ) :
    scadaPmuAttackVector fromNode toNode gsh bsh g b bc vPre θPre vPost θPost =
      scadaPmuMeasurement fromNode toNode gsh bsh g b bc (vPost, θPost) -
        scadaPmuMeasurement fromNode toNode gsh bsh g b bc (vPre, θPre) := rfl

/-- Under attack-zone enclosure and boundary confinement, every component of `scadaPmuAttackVector`
vanishes outside `attackBranches` and `attackBuses` (with bus phasors and angles vanishing outside
the interior `attackBuses \ boundaryBuses`). -/
theorem scadaPmuAttackVector_isBoundarySupported {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] {fromNode toNode : E → V} {attackBuses boundaryBuses : Finset V}
    (gsh bsh : V → ℝ) (g b bc : E → ℝ) {vPre θPre vPost θPost : V → ℝ}
    (henc : IsEnclosedAttackZone fromNode toNode attackBuses boundaryBuses)
    (hconf : IsBoundaryConfined attackBuses boundaryBuses vPre θPre vPost θPost) :
    let a := scadaPmuAttackVector fromNode toNode gsh bsh g b bc vPre θPre vPost θPost
    (∀ e ∉ attackBranches fromNode toNode attackBuses boundaryBuses,
      a.1.1 e = 0 ∧ a.1.2.1 e = 0 ∧ a.1.2.2.1 e = 0 ∧ a.1.2.2.2 e = 0 ∧
        a.2.2.2.1.1 e = 0 ∧ a.2.2.2.1.2 e = 0) ∧
      (∀ m ∉ attackBuses, a.2.1.1 m = 0 ∧ a.2.1.2 m = 0) ∧
      (∀ m ∉ attackBuses \ boundaryBuses, a.2.2.1 m = 0 ∧ a.2.2.2.2 m = 0) := by
  intro a
  refine ⟨fun e he ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [a, scadaPmuAttackVector_def, scadaPmuMeasurement_def, Prod.fst_sub, Pi.sub_apply,
        sub_eq_zero]
      exact piFromActive_eq_of_notMem_attackBranches g b henc hconf he
    · simp only [a, scadaPmuAttackVector_def, scadaPmuMeasurement_def, Prod.fst_sub, Prod.snd_sub,
        Pi.sub_apply, sub_eq_zero]
      exact piToActive_eq_of_notMem_attackBranches g b henc hconf he
    · simp only [a, scadaPmuAttackVector_def, scadaPmuMeasurement_def, Prod.fst_sub, Prod.snd_sub,
        Pi.sub_apply, sub_eq_zero]
      exact piFromReactive_eq_of_notMem_attackBranches g b bc henc hconf he
    · simp only [a, scadaPmuAttackVector_def, scadaPmuMeasurement_def, Prod.fst_sub, Prod.snd_sub,
        Pi.sub_apply, sub_eq_zero]
      exact piToReactive_eq_of_notMem_attackBranches g b bc henc hconf he
    · simp only [a, scadaPmuAttackVector_def, scadaPmuMeasurement_def, Prod.fst_sub, Prod.snd_sub,
        Pi.sub_apply, sub_eq_zero]
      exact pmuFromCurrents_eq_of_notMem_attackBranches g b bc henc hconf he
    · simp only [a, scadaPmuAttackVector_def, scadaPmuMeasurement_def, Prod.fst_sub, Prod.snd_sub,
        Pi.sub_apply, sub_eq_zero]
      exact pmuToCurrents_eq_of_notMem_attackBranches g b bc henc hconf he
  · refine ⟨?_, ?_⟩
    · simp only [a, scadaPmuAttackVector_def, scadaPmuMeasurement_def, Prod.fst_sub, Prod.snd_sub,
        Pi.sub_apply, sub_eq_zero]
      exact nodalPiOutActive_eq_of_notMem_attackBuses gsh g b henc hconf hm
    · simp only [a, scadaPmuAttackVector_def, scadaPmuMeasurement_def, Prod.fst_sub, Prod.snd_sub,
        Pi.sub_apply, sub_eq_zero]
      exact nodalPiOutReactive_eq_of_notMem_attackBuses bsh g b bc henc hconf hm
  · refine ⟨?_, ?_⟩
    · simp only [a, scadaPmuAttackVector_def, scadaPmuMeasurement_def, Prod.fst_sub, Prod.snd_sub,
        Pi.sub_apply, sub_eq_zero]
      exact hconf.polarPhasor_eq hm
    · simp only [a, scadaPmuAttackVector_def, scadaPmuMeasurement_def, Prod.snd_sub, Pi.sub_apply,
        sub_eq_zero]
      exact (hconf m hm).2

/-- Residual-based bad-data-detection stealthiness of `scadaPmuAttackVector`: adding `a` to
measurement vector `z` yields the exact same detection outcome at `(vPost, θPost)` as `z` had at
the pre-attack state `(vPre, θPre)`. -/
theorem scadaPmuAttackVector_stealthy {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh : V → ℝ) (g b bc : E → ℝ)
    (z : ScadaPmuMeasurementSpace V E) (vPre θPre vPost θPost : V → ℝ) (τ : ℝ) :
    IsResidualWithin (scadaPmuMeasurement fromNode toNode gsh bsh g b bc)
        (z + scadaPmuAttackVector fromNode toNode gsh bsh g b bc vPre θPre vPost θPost)
        (vPost, θPost) τ ↔
      IsResidualWithin (scadaPmuMeasurement fromNode toNode gsh bsh g b bc)
        z (vPre, θPre) τ :=
  isResidualWithin_bddAttack_iff (scadaPmuMeasurement fromNode toNode gsh bsh g b bc) z
    (scadaPmuAttackVector_def fromNode toNode gsh bsh g b bc vPre θPre vPost θPost) τ

/-- Any globally optimal attack `(vOpt, θOpt)` over `IsAttackFeasible` achieves at most the
quadratic state perturbation objective of any feasible attack `(vAlt, θAlt)`. -/
theorem optimalAttack_smaller_objective_than_nonOptimal {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh pGen pDem qGen qDem : V → ℝ) (g b bc : E → ℝ)
    (attackBuses boundaryBuses powerBalBuses : Finset V) (targetEdge : E)
    (overloadFactor : ℝ) (vPre θPre vOpt θOpt vAlt θAlt : V → ℝ)
    (hOptMin : ∀ v θ : V → ℝ,
      IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
        attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre v θ →
      attackStateObjective attackBuses vPre θPre vOpt θOpt ≤
        attackStateObjective attackBuses vPre θPre v θ)
    (hAlt : IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
      attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre vAlt θAlt) :
    attackStateObjective attackBuses vPre θPre vOpt θOpt ≤
      attackStateObjective attackBuses vPre θPre vAlt θAlt :=
  hOptMin vAlt θAlt hAlt

/-- Any globally optimal attack `(vOpt, θOpt)` over `IsAttackFeasible` achieves at most the
Euclidean `L²` state perturbation norm `‖attackStateDeltaL2 ...‖` of any feasible attack
`(vAlt, θAlt)`. -/
theorem optimalAttack_deltaL2_norm_le {V E : Type*} [Fintype E] [DecidableEq V]
    (fromNode toNode : E → V) (gsh bsh pGen pDem qGen qDem : V → ℝ) (g b bc : E → ℝ)
    (attackBuses boundaryBuses powerBalBuses : Finset V) (targetEdge : E)
    (overloadFactor : ℝ) (vPre θPre vOpt θOpt vAlt θAlt : V → ℝ)
    (hOptMin : ∀ v θ : V → ℝ,
      IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
        attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre v θ →
      attackStateObjective attackBuses vPre θPre vOpt θOpt ≤
        attackStateObjective attackBuses vPre θPre v θ)
    (hAlt : IsAttackFeasible fromNode toNode gsh bsh pGen pDem qGen qDem g b bc
      attackBuses boundaryBuses powerBalBuses targetEdge overloadFactor vPre θPre vAlt θAlt) :
    ‖attackStateDeltaL2 attackBuses vPre θPre vOpt θOpt‖ ≤
      ‖attackStateDeltaL2 attackBuses vPre θPre vAlt θAlt‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), attackStateDeltaL2_norm_sq,
    attackStateDeltaL2_norm_sq]
  exact hOptMin vAlt θAlt hAlt

end ScadaPmuAttack

/-! ### 6. IEEE 118-Bus Attack-Zone Partition and Optimal vs. Non-Optimal Attack Witnesses -/

section SectionIVWitnesses

/-- General attack-zone cardinality identity: when `boundaryBuses ⊆ attackBuses` and
`zeroInjBuses ⊆ attackBuses`, removing `boundaryBuses` leaves `|attackBuses| - |boundaryBuses|`
unfixed interior buses and removing `zeroInjBuses` leaves `|attackBuses| - |zeroInjBuses|`
non-zero-injection buses. -/
theorem attackZone_partition_cards {V : Type*} [DecidableEq V]
    (attackBuses boundaryBuses zeroInjBuses : Finset V)
    (hb : boundaryBuses ⊆ attackBuses) (hz : zeroInjBuses ⊆ attackBuses) :
    (attackBuses \ boundaryBuses).card = attackBuses.card - boundaryBuses.card ∧
      (attackBuses \ zeroInjBuses).card = attackBuses.card - zeroInjBuses.card :=
  ⟨Finset.card_sdiff_of_subset hb, Finset.card_sdiff_of_subset hz⟩

/-- Sending-end bus incidence of a `118`-bus (`Fin 118`, 0-indexed `b - 1`) enclosed attack-zone
model with `25` attack branches (`0..24`, where branch `0` connects buses `15` and `19`) and one
external branch (`25`, connecting `11` and `13`). -/
def ieee118FromNode : Fin 26 → Fin 118 :=
  ![14, 12, 13, 14, 14, 15, 16, 17, 18, 18, 19, 20, 21,
    22, 23, 32, 33, 33, 33, 34, 34, 36, 42, 69, 16, 10]

/-- Receiving-end bus incidence of the `118`-bus enclosed attack-zone model (`0`-indexed
`b - 1`). -/
def ieee118ToNode : Fin 26 → Fin 118 :=
  ![18, 14, 14, 16, 32, 16, 17, 18, 19, 33, 20, 21, 22,
    23, 69, 36, 35, 36, 42, 35, 36, 37, 43, 70, 37, 12]

/-- Attack-zone bus set of the `118`-bus partition (`22` buses, 0-indexed `b - 1`). -/
def ieee118AttackBuses : Finset (Fin 118) :=
  {12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
   23, 32, 33, 34, 35, 36, 37, 42, 43, 69, 70}

/-- Seven boundary buses `{13, 14, 17, 23, 70, 37, 44}` in 0-indexed `Fin 118` coordinates. -/
def ieee118BoundaryBuses : Finset (Fin 118) :=
  {12, 13, 16, 22, 69, 36, 43}

/-- Two zero-injection buses inside the attack zone (`22 - 2 = 20` non-zero-injection buses). -/
def ieee118ZeroInjBuses : Finset (Fin 118) := {37, 70}

/-- IEEE 118-bus attack-zone structural witness verifying zone enclosure over `Fin 118`, the exact
partition cardinalities (`22` attack buses, `7` boundary buses `{13, 14, 17, 23, 70, 37, 44}`, `15`
unfixed interior buses, `20` non-zero-injection buses, `25` branches in `attackBranches`), external
branch exclusion, target line connecting buses `15` and `19` (`14` and `18` in `Fin 118`), and
overload factor `3 / 2 = 1.5`. -/
theorem ieee118_attackZone_partition_witness :
    IsEnclosedAttackZone ieee118FromNode ieee118ToNode ieee118AttackBuses ieee118BoundaryBuses ∧
      ieee118AttackBuses.card = 22 ∧
      ieee118BoundaryBuses.card = 7 ∧
      (ieee118AttackBuses \ ieee118BoundaryBuses).card = 15 ∧
      (ieee118AttackBuses \ ieee118ZeroInjBuses).card = 20 ∧
      (attackBranches ieee118FromNode ieee118ToNode
        ieee118AttackBuses ieee118BoundaryBuses).card = 25 ∧
      (ieee118FromNode 0 = 14 ∧ ieee118ToNode 0 = 18) ∧
      (0 : Fin 26) ∈ attackBranches ieee118FromNode ieee118ToNode
        ieee118AttackBuses ieee118BoundaryBuses ∧
      (25 : Fin 26) ∉ attackBranches ieee118FromNode ieee118ToNode
        ieee118AttackBuses ieee118BoundaryBuses ∧
      ((3 : ℝ) / 2 = 1.5) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, ⟨rfl, rfl⟩, ?_, ?_,
    by norm_num⟩
  · rw [isEnclosedAttackZone_iff]
    refine ⟨by decide, fun e he ↦ ?_⟩
    fin_cases e <;> simp only [ieee118FromNode, ieee118ToNode] at he ⊢ <;> revert he <;> decide
  · rw [mem_attackBranches_iff]
    decide
  · rw [mem_attackBranches_iff]
    decide

/-- Sending-end bus map of a `6`-bus (`Fin 6`), `5`-branch (`Fin 5`) resistive-inductive
`\Pi`-circuit network (`0 → 1` target edge, `1` zero-injection interior bus, `4` boundary bus,
`5` external normal bus). -/
def piNetFromNode : Fin 5 → Fin 6 := ![0, 1, 1, 1, 4]

/-- Receiving-end bus map of the `6`-bus `\Pi`-circuit network. -/
def piNetToNode : Fin 5 → Fin 6 := ![1, 2, 3, 4, 5]

/-- Shunt conductances of the `6`-bus `\Pi`-circuit network (zero at zero-injection bus `1`). -/
noncomputable def piNetGsh : Fin 6 → ℝ := ![1 / 10, 0, 1 / 10, 1 / 10, 1 / 10, 1 / 10]

/-- Shunt susceptances of the `6`-bus `\Pi`-circuit network (zero at zero-injection bus `1`). -/
noncomputable def piNetBsh : Fin 6 → ℝ := ![1 / 20, 0, 1 / 20, 1 / 20, 1 / 20, 1 / 20]

/-- Strictly positive series conductances on all `5` branches. -/
noncomputable def piNetG : Fin 5 → ℝ := ![1, 1, 1, 1, 1]

/-- Nonzero series susceptances on all `5` branches. -/
noncomputable def piNetB : Fin 5 → ℝ := ![-1, -2, -4 / 5, -2, -1]

/-- Strictly positive shunt charging susceptances on all `5` branches. -/
noncomputable def piNetBc : Fin 5 → ℝ := ![4, 1 / 5, 1 / 5, 1 / 5, 1 / 5]

/-- Attack-zone bus set `{0, 1, 2, 3, 4}`. -/
def piNetAttackBuses : Finset (Fin 6) := {0, 1, 2, 3, 4}

/-- Boundary bus set `{4}`. -/
def piNetBoundaryBuses : Finset (Fin 6) := {4}

/-- Zero-injection bus set `{1}` (`powerBalBuses`). -/
def piNetZeroInjBuses : Finset (Fin 6) := {1}

/-- Pre-attack voltage magnitudes on the `6`-bus `\Pi`-circuit network. -/
noncomputable def piNetVPre : Fin 6 → ℝ := ![1, 1, 5 / 4, 5 / 4, 1 / 2, 1]

/-- Pre-attack voltage phase angles on the `6`-bus `\Pi`-circuit network. -/
noncomputable def piNetThetaPre : Fin 6 → ℝ := ![Real.pi / 2, 0, 0, 0, 0, 0]

/-- Lower-magnitude feasible post-attack voltage magnitudes achieving `1.5x` overload on branch
`0`. -/
noncomputable def piNetVBetter : Fin 6 → ℝ := ![1, 2, 3 / 2, 5, 1 / 2, 1]

/-- Lower-magnitude feasible post-attack voltage angles achieving `1.5x` overload on branch `0`. -/
noncomputable def piNetThetaBetter : Fin 6 → ℝ := ![Real.pi / 2, 0, 0, 0, 0, 0]

/-- Higher-magnitude (suboptimal) feasible post-attack voltage magnitudes achieving `1.5x` overload
on branch `0`. -/
noncomputable def piNetVSubopt : Fin 6 → ℝ := ![1, 2, 9 / 13, 205 / 26, 1 / 2, 1]

/-- Higher-magnitude (suboptimal) feasible post-attack voltage angles achieving `1.5x` overload on
branch `0`. -/
noncomputable def piNetThetaSubopt : Fin 6 → ℝ := ![Real.pi / 2, 0, -Real.pi / 2, 0, 0, 0]

private theorem piNet_enclosed :
    IsEnclosedAttackZone piNetFromNode piNetToNode piNetAttackBuses piNetBoundaryBuses := by
  rw [isEnclosedAttackZone_iff]
  refine ⟨by decide, fun e he ↦ ?_⟩
  fin_cases e <;> simp only [piNetFromNode, piNetToNode] at he ⊢ <;> revert he <;> decide

private theorem piNet_pre_zeroInj :
    IsZeroInjBalanced piNetFromNode piNetToNode piNetGsh piNetBsh piNetG piNetB piNetBc
      piNetZeroInjBuses piNetVPre piNetThetaPre := by
  intro i hi
  have hi1 : i = 1 := by simpa [piNetZeroInjBuses] using hi
  subst hi1
  constructor
  · simp only [nodalPiOutActive_apply, Fin.sum_univ_five, piNetFromNode, piNetToNode, piNetGsh,
      piNetG, piNetB, piNetVPre, piNetThetaPre, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      piFromActive_def, piToActive_def, sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  · simp only [nodalPiOutReactive_apply, Fin.sum_univ_five, piNetFromNode, piNetToNode, piNetBsh,
      piNetG, piNetB, piNetBc, piNetVPre, piNetThetaPre, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      piFromReactive_def, piToReactive_def, sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num

private theorem piNet_better_feasible :
    IsAttackFeasible piNetFromNode piNetToNode piNetGsh piNetBsh 0 0 0 0
      piNetG piNetB piNetBc piNetAttackBuses piNetBoundaryBuses piNetZeroInjBuses 0 (3 / 2)
      piNetVPre piNetThetaPre piNetVBetter piNetThetaBetter := by
  rw [isAttackFeasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    fin_cases m
    · exfalso; exact hm (by decide)
    · exfalso; exact hm (by decide)
    · exfalso; exact hm (by decide)
    · exfalso; exact hm (by decide)
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · intro i hi
    have hi1 : i = 1 := by simpa [piNetZeroInjBuses] using hi
    subst hi1
    simp only [Pi.zero_apply, sub_self]
    constructor
    · simp only [nodalPiOutActive_apply, Fin.sum_univ_five, piNetFromNode, piNetToNode, piNetGsh,
        piNetG, piNetB, piNetVBetter, piNetThetaBetter, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        piFromActive_def, piToActive_def, sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
    · simp only [nodalPiOutReactive_apply, Fin.sum_univ_five, piNetFromNode, piNetToNode, piNetBsh,
        piNetG, piNetB, piNetBc, piNetVBetter, piNetThetaBetter, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        piFromReactive_def, piToReactive_def, sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
  · constructor
    · simp only [piFromActive_def, piNetFromNode, piNetToNode, piNetG, piNetB, piNetVPre,
        piNetThetaPre, piNetVBetter, piNetThetaBetter, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
    · simp only [piFromReactive_def, piNetFromNode, piNetToNode, piNetG, piNetB, piNetBc,
        piNetVPre, piNetThetaPre, piNetVBetter, piNetThetaBetter, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num

private theorem piNet_subopt_feasible :
    IsAttackFeasible piNetFromNode piNetToNode piNetGsh piNetBsh 0 0 0 0
      piNetG piNetB piNetBc piNetAttackBuses piNetBoundaryBuses piNetZeroInjBuses 0 (3 / 2)
      piNetVPre piNetThetaPre piNetVSubopt piNetThetaSubopt := by
  rw [isAttackFeasible_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    fin_cases m
    · exfalso; exact hm (by decide)
    · exfalso; exact hm (by decide)
    · exfalso; exact hm (by decide)
    · exfalso; exact hm (by decide)
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · intro i hi
    have hi1 : i = 1 := by simpa [piNetZeroInjBuses] using hi
    subst hi1
    simp only [Pi.zero_apply, sub_self]
    constructor
    · simp only [nodalPiOutActive_apply, Fin.sum_univ_five, piNetFromNode, piNetToNode, piNetGsh,
        piNetG, piNetB, piNetVSubopt, piNetThetaSubopt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        piFromActive_def, piToActive_def, zero_sub, sub_zero]
      norm_num [neg_div, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    · simp only [nodalPiOutReactive_apply, Fin.sum_univ_five, piNetFromNode, piNetToNode, piNetBsh,
        piNetG, piNetB, piNetBc, piNetVSubopt, piNetThetaSubopt, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        piFromReactive_def, piToReactive_def, zero_sub, sub_zero]
      norm_num [neg_div, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · constructor
    · simp only [piFromActive_def, piNetFromNode, piNetToNode, piNetG, piNetB, piNetVPre,
        piNetThetaPre, piNetVSubopt, piNetThetaSubopt, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
    · simp only [piFromReactive_def, piNetFromNode, piNetToNode, piNetG, piNetB, piNetBc,
        piNetVPre, piNetThetaPre, piNetVSubopt, piNetThetaSubopt, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num

/-- Concrete non-degenerate `\Pi`-circuit feasibility, global optimality, strict dominance, and
residual stealthiness witness: on the `6`-bus network with `0 < g`, `b ≠ 0`, `bc ≠ 0`, and
zero-injection balance at bus `1`, there exist feasible `1.5x`-overload attacks `(piNetVBetter,
piNetThetaBetter)` and `(piNetVSubopt, piNetThetaSubopt)`, and the global minimizer `(vOpt, θOpt)`
guaranteed by `exists_optimal_ac_fdia_attack` strictly improves both `attackStateObjective` and
`‖attackStateDeltaL2 ...‖` over the non-optimal attack while preserving full SCADA+PMU BDD
stealthiness and vanishing outside `attackBranches` and `attackBuses`. -/
theorem piCircuit_optimal_vs_nonOptimal_attack_witness :
    (∀ e : Fin 5, 0 < piNetG e ∧ piNetB e ≠ 0 ∧ piNetBc e ≠ 0) ∧
      IsEnclosedAttackZone piNetFromNode piNetToNode piNetAttackBuses piNetBoundaryBuses ∧
      IsZeroInjBalanced piNetFromNode piNetToNode piNetGsh piNetBsh piNetG piNetB piNetBc
        piNetZeroInjBuses piNetVPre piNetThetaPre ∧
      IsAttackFeasible piNetFromNode piNetToNode piNetGsh piNetBsh 0 0 0 0
        piNetG piNetB piNetBc piNetAttackBuses piNetBoundaryBuses piNetZeroInjBuses 0 (3 / 2)
        piNetVPre piNetThetaPre piNetVSubopt piNetThetaSubopt ∧
      ∃ vOpt θOpt : Fin 6 → ℝ,
        IsAttackFeasible piNetFromNode piNetToNode piNetGsh piNetBsh 0 0 0 0
          piNetG piNetB piNetBc piNetAttackBuses piNetBoundaryBuses piNetZeroInjBuses 0 (3 / 2)
          piNetVPre piNetThetaPre vOpt θOpt ∧
        attackStateObjective piNetAttackBuses piNetVPre piNetThetaPre vOpt θOpt <
          attackStateObjective piNetAttackBuses piNetVPre piNetThetaPre
            piNetVSubopt piNetThetaSubopt ∧
        ‖attackStateDeltaL2 piNetAttackBuses piNetVPre piNetThetaPre vOpt θOpt‖ <
          ‖attackStateDeltaL2 piNetAttackBuses piNetVPre piNetThetaPre
            piNetVSubopt piNetThetaSubopt‖ ∧
        (∀ z : ScadaPmuMeasurementSpace (Fin 6) (Fin 5), ∀ τ : ℝ,
          (IsResidualWithin (scadaPmuMeasurement piNetFromNode piNetToNode
              piNetGsh piNetBsh piNetG piNetB piNetBc)
              (z + scadaPmuAttackVector piNetFromNode piNetToNode
                piNetGsh piNetBsh piNetG piNetB piNetBc
                piNetVPre piNetThetaPre vOpt θOpt)
              (vOpt, θOpt) τ ↔
            IsResidualWithin (scadaPmuMeasurement piNetFromNode piNetToNode
                piNetGsh piNetBsh piNetG piNetB piNetBc)
              z (piNetVPre, piNetThetaPre) τ) ∧
          (IsResidualWithin (scadaPmuMeasurement piNetFromNode piNetToNode
              piNetGsh piNetBsh piNetG piNetB piNetBc)
              (z + scadaPmuAttackVector piNetFromNode piNetToNode
                piNetGsh piNetBsh piNetG piNetB piNetBc
                piNetVPre piNetThetaPre piNetVSubopt piNetThetaSubopt)
              (piNetVSubopt, piNetThetaSubopt) τ ↔
            IsResidualWithin (scadaPmuMeasurement piNetFromNode piNetToNode
                piNetGsh piNetBsh piNetG piNetB piNetBc)
              z (piNetVPre, piNetThetaPre) τ)) ∧
        (let aOpt := scadaPmuAttackVector piNetFromNode piNetToNode
            piNetGsh piNetBsh piNetG piNetB piNetBc piNetVPre piNetThetaPre vOpt θOpt;
          (aOpt.1.1 4 = 0 ∧ aOpt.2.2.2.1.1 4 = 0) ∧
            (aOpt.2.1.1 5 = 0 ∧ aOpt.2.2.1 5 = 0 ∧ aOpt.2.2.2.2 5 = 0)) := by
  have hnondeg : ∀ e : Fin 5, 0 < piNetG e ∧ piNetB e ≠ 0 ∧ piNetBc e ≠ 0 := by
    intro e
    fin_cases e <;> norm_num [piNetG, piNetB, piNetBc]
  obtain ⟨vOpt, θOpt, hOpt_feas, hOpt_min⟩ := exists_optimal_ac_fdia_attack
    piNetFromNode piNetToNode piNetGsh piNetBsh 0 0 0 0
    piNetG piNetB piNetBc piNetAttackBuses piNetBoundaryBuses piNetZeroInjBuses 0 (3 / 2)
    piNetVPre piNetThetaPre piNetVBetter piNetThetaBetter piNet_better_feasible
  have hOpt_le_better :
      attackStateObjective piNetAttackBuses piNetVPre piNetThetaPre vOpt θOpt ≤
        attackStateObjective piNetAttackBuses piNetVPre piNetThetaPre
          piNetVBetter piNetThetaBetter :=
    optimalAttack_smaller_objective_than_nonOptimal
      piNetFromNode piNetToNode piNetGsh piNetBsh 0 0 0 0
      piNetG piNetB piNetBc piNetAttackBuses piNetBoundaryBuses piNetZeroInjBuses 0 (3 / 2)
      piNetVPre piNetThetaPre vOpt θOpt piNetVBetter piNetThetaBetter hOpt_min
      piNet_better_feasible
  have hbetter_val :
      attackStateObjective piNetAttackBuses piNetVPre piNetThetaPre
          piNetVBetter piNetThetaBetter = 121 / 8 := by
    simp only [attackStateObjective_apply, piNetAttackBuses]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [piNetVPre, piNetThetaPre, piNetVBetter, piNetThetaBetter, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    norm_num
  have hsubopt_gt :
      (121 / 8 : ℝ) <
        attackStateObjective piNetAttackBuses piNetVPre piNetThetaPre
          piNetVSubopt piNetThetaSubopt := by
    simp only [attackStateObjective_apply, piNetAttackBuses]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [piNetVPre, piNetThetaPre, piNetVSubopt, piNetThetaSubopt, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    have hsq : (0 : ℝ) ≤ (-Real.pi / 2 - 0) ^ 2 := sq_nonneg _
    norm_num at hsq ⊢
    linarith
  have hobj_lt :
      attackStateObjective piNetAttackBuses piNetVPre piNetThetaPre vOpt θOpt <
        attackStateObjective piNetAttackBuses piNetVPre piNetThetaPre
          piNetVSubopt piNetThetaSubopt := by
    linarith
  have hnorm_lt :
      ‖attackStateDeltaL2 piNetAttackBuses piNetVPre piNetThetaPre vOpt θOpt‖ <
        ‖attackStateDeltaL2 piNetAttackBuses piNetVPre piNetThetaPre
          piNetVSubopt piNetThetaSubopt‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), attackStateDeltaL2_norm_sq,
      attackStateDeltaL2_norm_sq]
    exact hobj_lt
  have hOpt_conf :
      IsBoundaryConfined piNetAttackBuses piNetBoundaryBuses piNetVPre piNetThetaPre vOpt θOpt := by
    have hOpt_f := hOpt_feas
    rw [isAttackFeasible_iff] at hOpt_f
    exact hOpt_f.1
  have hsupp := scadaPmuAttackVector_isBoundarySupported piNetGsh piNetBsh piNetG piNetB piNetBc
    piNet_enclosed hOpt_conf
  have h4_notMem :
      (4 : Fin 5) ∉
        attackBranches piNetFromNode piNetToNode piNetAttackBuses piNetBoundaryBuses := by
    rw [mem_attackBranches_iff]
    decide
  have h5_notMem_att : (5 : Fin 6) ∉ piNetAttackBuses := by decide
  have h5_notMem_int : (5 : Fin 6) ∉ piNetAttackBuses \ piNetBoundaryBuses := by decide
  have h4 := hsupp.1 4 h4_notMem
  have h5a := hsupp.2.1 5 h5_notMem_att
  have h5b := hsupp.2.2 5 h5_notMem_int
  refine ⟨hnondeg, piNet_enclosed, piNet_pre_zeroInj, piNet_subopt_feasible,
    vOpt, θOpt, hOpt_feas, hobj_lt, hnorm_lt, fun z τ ↦ ⟨?_, ?_⟩,
    ⟨⟨h4.1, h4.2.2.2.2.1⟩, ⟨h5a.1, h5b.1, h5b.2⟩⟩⟩
  · exact scadaPmuAttackVector_stealthy piNetFromNode piNetToNode
      piNetGsh piNetBsh piNetG piNetB piNetBc z piNetVPre piNetThetaPre vOpt θOpt τ
  · exact scadaPmuAttackVector_stealthy piNetFromNode piNetToNode
      piNetGsh piNetBsh piNetG piNetB piNetBc z piNetVPre piNetThetaPre
      piNetVSubopt piNetThetaSubopt τ

end SectionIVWitnesses

end Papers.arxiv_2406_06988
