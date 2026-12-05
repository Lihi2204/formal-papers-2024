module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Fackrell, Hritika Gupta, Peter G.
   Taylor, "Performance Evaluation of Small Call Centres in a Transient Regime",
   arXiv:2403.16399, https://arxiv.org/abs/2403.16399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Two-Level Call Centre Markov Decision Processes and Hierarchical Reservation Policies

This module formalizes the two-level call centre continuous-time and embedded discrete-time Markov
decision processes and the general $\nu$-level hierarchical reservation policy family in Lean with
standard axioms.

## Main declarations

* **Parameters and state space**: `TwoLevelCallCentre`, `HasNonnegParams`, `HasPositiveParams`,
  `table2CallCentre`, `TwoLevelState`, `MemTwoLevelSpace`, `TwoLevelSpace`, `emptyTwoLevelState`,
  `state51120`, `not_memTwoLevelSpace_41120`.
* **Rates, jump probabilities, actions, and generator**: `twoLevelTotalRate`,
  `twoLevelTotalRate_pos`, `probArr1`–`probAb2`, `sum_twoLevelJumpProbs_eq_one`, `TwoLevelAction`,
  `TwoLevelStationaryPolicy`, `TwoLevelNonstationaryPolicy`, `twoLevelPolicyGenerator`,
  `isMarkovGenerator_twoLevelPolicyGenerator`.
* **Finite-horizon Bellman dynamic programming**: `policyStepCost`, `policyHorizonVal`,
  `bellmanVal`, `bellmanVal_le_policyHorizonVal`, `exists_optimal_nonstationaryPolicy`,
  `actionV1`–`actionV4`, `policyStepEval_state51120_actionV1`–`policyStepEval_state51120_actionV4`,
  `bellmanVal_state51120_eq_min`.
* **Discounted continuous-time MDP and damped value iteration**: `integral_exp_holding_discount`,
  `discCondStepVal`, `discBellmanOp`, `discBellmanOp_state51120`, `contractingWith_discBellmanOp`,
  `discOptVal`, `discBellmanOp_discOptVal`, `eq_discOptVal_of_fixedPoint`,
  `discOptVal_le_stationaryPolicyVal`, `exists_stationaryPolicy_eq_discOptVal`,
  `dampedBellmanIter`, `dampedBellmanIter_succ_state51120`, `contractingWith_dampedBellmanStep`,
  `tendsto_dampedBellmanIter`, `dampedBellmanIter_one_eq`.
* **Hierarchical $\nu$-level reservation policies**: `ReservationPolicy`, `zeroReservationPolicy`,
  `completeReservationPolicy`, `ReservationPolicy.assignArrival`,
  `ReservationPolicy.assignCompletion`, `twoLevelReservationPolicy`,
  `literalAtLeastReservation_discrepancy`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.16399`, 2025-12-05),
Sections 2 and 3: Subsections 2.1–2.4 (`\label{DM}`, Table `\label{GenEg1}`, Eqs.
`\label{eq:bellman}`–`\label{eq:bellman_end}`,
`\label{V1}`–`\label{V4}`) and Section 3 (`\label{ch:res}`,
Definition `\label{Def}`).

## Formalization Notes

* Subsection 2.4, line 438 writes $p_{s1} V(4,1,1,2,0)$ at $(5,1,1,2,0)$, whereas
  $(4,1,1,2,0) \notin S_g$ (`not_memTwoLevelSpace_41120`); level 1 completion transitions to
  $(5,1,0,2,0) \in S_g$ (`memTwoLevelSpace_51020`, `discCondStepVal_state51120`).
* Section 3, Definition `\label{Def}` (lines 500, 506) states "at least $\Theta_i$"
  ($\ge \Theta_i$), whereas Section 4 and Appendix A use $> \Theta_i$
  (`literalAtLeastReservation_discrepancy`).
-/
public section
open Filter MeasureTheory
open scoped BigOperators Matrix NNReal Topology
namespace Papers.arxiv_2403_16399
/-! ### 1. Two-level call centre parameters and state space -/

/-- Parameters of a two-level hierarchical call centre. -/
@[ext] structure TwoLevelCallCentre where
  /-- Dedicated level 1 agents (`k₁`). -/ k₁ : ℕ
  /-- Flexible level 2 agents (`k₂`). -/ k₂ : ℕ
  /-- Shared total system capacity (`ℓ`). -/ ℓ : ℕ
  /-- Arrival rate of level 1 callers (`λ₁`). -/ «λ₁» : ℝ
  /-- Arrival rate of level 2 callers (`λ₂`). -/ «λ₂» : ℝ
  /-- Service rate of level 1 callers by level 1 agents (`μ₁`). -/ μ₁ : ℝ
  /-- Service rate of level 1 callers by level 2 agents (`μ₁'`). -/ μ₁' : ℝ
  /-- Service rate of level 2 callers by level 2 agents (`μ₂`). -/ μ₂ : ℝ
  /-- Abandonment rate of queued level 1 callers (`θ₁`). -/ θ₁ : ℝ
  /-- Abandonment rate of queued level 2 callers (`θ₂`). -/ θ₂ : ℝ
  /-- Cost incurred per level 1 abandonment (`γ₁`). -/ γ₁ : ℝ
  /-- Cost incurred per level 2 abandonment (`γ₂`). -/ γ₂ : ℝ
/-- Nonnegativity of all rate and cost parameters of a two-level call centre. -/
def HasNonnegParams (C : TwoLevelCallCentre) : Prop :=
  0 ≤ C.«λ₁» ∧ 0 ≤ C.«λ₂» ∧ 0 ≤ C.μ₁ ∧ 0 ≤ C.μ₁' ∧ 0 ≤ C.μ₂ ∧
    0 ≤ C.θ₁ ∧ 0 ≤ C.θ₂ ∧ 0 ≤ C.γ₁ ∧ 0 ≤ C.γ₂
/-- Definitional expansion of `HasNonnegParams`. -/
theorem hasNonnegParams_def (C : TwoLevelCallCentre) :
    HasNonnegParams C ↔ 0 ≤ C.«λ₁» ∧ 0 ≤ C.«λ₂» ∧ 0 ≤ C.μ₁ ∧ 0 ≤ C.μ₁' ∧ 0 ≤ C.μ₂ ∧
      0 ≤ C.θ₁ ∧ 0 ≤ C.θ₂ ∧ 0 ≤ C.γ₁ ∧ 0 ≤ C.γ₂ := by rfl
@[simp, grind =] theorem hasNonnegParams_iff {C : TwoLevelCallCentre} :
    HasNonnegParams C ↔ 0 ≤ C.«λ₁» ∧ 0 ≤ C.«λ₂» ∧ 0 ≤ C.μ₁ ∧ 0 ≤ C.μ₁' ∧ 0 ≤ C.μ₂ ∧
      0 ≤ C.θ₁ ∧ 0 ≤ C.θ₂ ∧ 0 ≤ C.γ₁ ∧ 0 ≤ C.γ₂ := by rfl
/-- Strict positivity of capacities and transition rates, with nonnegative abandonment costs. -/
def HasPositiveParams (C : TwoLevelCallCentre) : Prop :=
  0 < C.k₁ ∧ 0 < C.k₂ ∧ 0 < C.ℓ ∧ 0 < C.«λ₁» ∧ 0 < C.«λ₂» ∧
    0 < C.μ₁ ∧ 0 < C.μ₁' ∧ 0 < C.μ₂ ∧ 0 < C.θ₁ ∧ 0 < C.θ₂ ∧ 0 ≤ C.γ₁ ∧ 0 ≤ C.γ₂
/-- Definitional expansion of `HasPositiveParams`. -/
theorem hasPositiveParams_def (C : TwoLevelCallCentre) :
    HasPositiveParams C ↔ 0 < C.k₁ ∧ 0 < C.k₂ ∧ 0 < C.ℓ ∧ 0 < C.«λ₁» ∧ 0 < C.«λ₂» ∧
      0 < C.μ₁ ∧ 0 < C.μ₁' ∧ 0 < C.μ₂ ∧ 0 < C.θ₁ ∧ 0 < C.θ₂ ∧ 0 ≤ C.γ₁ ∧ 0 ≤ C.γ₂ := by rfl
@[simp, grind =] theorem hasPositiveParams_iff {C : TwoLevelCallCentre} :
    HasPositiveParams C ↔ 0 < C.k₁ ∧ 0 < C.k₂ ∧ 0 < C.ℓ ∧ 0 < C.«λ₁» ∧ 0 < C.«λ₂» ∧
      0 < C.μ₁ ∧ 0 < C.μ₁' ∧ 0 < C.μ₂ ∧ 0 < C.θ₁ ∧ 0 < C.θ₂ ∧ 0 ≤ C.γ₁ ∧ 0 ≤ C.γ₂ := by rfl
/-- Every `HasPositiveParams` call centre satisfies `HasNonnegParams`. -/
theorem HasPositiveParams.toHasNonnegParams {C : TwoLevelCallCentre} (h : HasPositiveParams C) :
    HasNonnegParams C :=
  ⟨h.2.2.2.1.le, h.2.2.2.2.1.le, h.2.2.2.2.2.1.le, h.2.2.2.2.2.2.1.le, h.2.2.2.2.2.2.2.1.le,
    h.2.2.2.2.2.2.2.2.1.le, h.2.2.2.2.2.2.2.2.2.1.le, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2⟩
/-- Benchmark two-level call centre (`k₁ = k₂ = 5, ℓ = 20, λ = (1,1), μ = 1/4, θ = γ = (1,2)`). -/
noncomputable def table2CallCentre : TwoLevelCallCentre :=
  ⟨5, 5, 20, 1, 1, 1 / 4, 1 / 4, 1 / 4, 1, 2, 1, 2⟩
/-- Definitional expansion of `table2CallCentre`. -/
theorem table2CallCentre_def :
    table2CallCentre = ⟨5, 5, 20, 1, 1, 1 / 4, 1 / 4, 1 / 4, 1, 2, 1, 2⟩ := by rfl
/-- `table2CallCentre` satisfies `HasPositiveParams`. -/
theorem hasPositiveParams_table2CallCentre : HasPositiveParams table2CallCentre := by
  simp [hasPositiveParams_iff, table2CallCentre_def]
/-- `table2CallCentre` satisfies `HasNonnegParams`. -/
theorem hasNonnegParams_table2CallCentre : HasNonnegParams table2CallCentre :=
  hasPositiveParams_table2CallCentre.toHasNonnegParams
/-- Raw occupancy state `(a₁, a₂, aq, b₂, bq)` of a two-level call centre. -/
@[ext] structure TwoLevelState where
  /-- Level 1 callers served by level 1 agents. -/ a₁ : ℕ
  /-- Level 1 callers served by level 2 agents. -/ a₂ : ℕ
  /-- Queued level 1 callers. -/ aq : ℕ
  /-- Level 2 callers served by level 2 agents. -/ b₂ : ℕ
  /-- Queued level 2 callers. -/ bq : ℕ
  deriving DecidableEq, Repr
namespace TwoLevelState
/-- Total number of callers `a₁ + a₂ + aq + b₂ + bq` present in the call centre. -/
def totalCallers (s : TwoLevelState) : ℕ := s.a₁ + s.a₂ + s.aq + s.b₂ + s.bq
/-- Definitional expansion of `TwoLevelState.totalCallers`. -/
theorem totalCallers_def (s : TwoLevelState) :
    s.totalCallers = s.a₁ + s.a₂ + s.aq + s.b₂ + s.bq := by rfl
@[simp, grind =] theorem totalCallers_mk (a₁ a₂ aq b₂ bq : ℕ) :
    (⟨a₁, a₂, aq, b₂, bq⟩ : TwoLevelState).totalCallers = a₁ + a₂ + aq + b₂ + bq := by rfl
end TwoLevelState
/-- Number of unoccupied level 1 agents `k₁ - a₁` in state `s`. -/
def availLevel1 (C : TwoLevelCallCentre) (s : TwoLevelState) : ℕ := C.k₁ - s.a₁
/-- Definitional expansion of `availLevel1`. -/
theorem availLevel1_def (C : TwoLevelCallCentre) (s : TwoLevelState) :
    availLevel1 C s = C.k₁ - s.a₁ := by rfl
@[simp, grind =] theorem availLevel1_apply (C : TwoLevelCallCentre) (s : TwoLevelState) :
    availLevel1 C s = C.k₁ - s.a₁ := by rfl
/-- Number of unoccupied level 2 agents `k₂ - a₂ - b₂` in state `s`. -/
def availLevel2 (C : TwoLevelCallCentre) (s : TwoLevelState) : ℕ := C.k₂ - s.a₂ - s.b₂
/-- Definitional expansion of `availLevel2`. -/
theorem availLevel2_def (C : TwoLevelCallCentre) (s : TwoLevelState) :
    availLevel2 C s = C.k₂ - s.a₂ - s.b₂ := by rfl
@[simp, grind =] theorem availLevel2_apply (C : TwoLevelCallCentre) (s : TwoLevelState) :
    availLevel2 C s = C.k₂ - s.a₂ - s.b₂ := by rfl
/-- Membership predicate defining the admissible two-level state space $S_g$. -/
def MemTwoLevelSpace (C : TwoLevelCallCentre) (s : TwoLevelState) : Prop :=
  s.a₁ ≤ C.k₁ ∧ s.a₂ ≤ C.k₂ ∧ s.b₂ ≤ C.k₂ - s.a₂ ∧ s.totalCallers ≤ C.ℓ ∧
    (s.a₁ < C.k₁ → s.aq = 0) ∧ (s.a₂ + s.b₂ < C.k₂ → s.aq = 0 ∨ s.bq = 0)
/-- Definitional expansion of `MemTwoLevelSpace`. -/
theorem memTwoLevelSpace_def (C : TwoLevelCallCentre) (s : TwoLevelState) :
    MemTwoLevelSpace C s ↔ s.a₁ ≤ C.k₁ ∧ s.a₂ ≤ C.k₂ ∧ s.b₂ ≤ C.k₂ - s.a₂ ∧ s.totalCallers ≤ C.ℓ ∧
      (s.a₁ < C.k₁ → s.aq = 0) ∧ (s.a₂ + s.b₂ < C.k₂ → s.aq = 0 ∨ s.bq = 0) := by rfl
@[simp, grind =] theorem memTwoLevelSpace_iff {C : TwoLevelCallCentre} {s : TwoLevelState} :
    MemTwoLevelSpace C s ↔ s.a₁ ≤ C.k₁ ∧ s.a₂ ≤ C.k₂ ∧ s.b₂ ≤ C.k₂ - s.a₂ ∧ s.totalCallers ≤ C.ℓ ∧
      (s.a₁ < C.k₁ → s.aq = 0) ∧ (s.a₂ + s.b₂ < C.k₂ → s.aq = 0 ∨ s.bq = 0) := by rfl
instance instDecidableMemTwoLevelSpace (C : TwoLevelCallCentre) (s : TwoLevelState) :
    Decidable (MemTwoLevelSpace C s) := by rw [memTwoLevelSpace_def]; infer_instance
/-- The finite admissible state space $S_g$ of a two-level call centre `C`. -/
abbrev TwoLevelSpace (C : TwoLevelCallCentre) : Type := {s : TwoLevelState // MemTwoLevelSpace C s}
noncomputable instance instFintypeTwoLevelSpace (C : TwoLevelCallCentre) :
    Fintype (TwoLevelSpace C) := by
  have hb (s : TwoLevelSpace C) : s.1.a₁ + s.1.a₂ + s.1.aq + s.1.b₂ + s.1.bq ≤ C.ℓ := by
    simpa [TwoLevelState.totalCallers_def] using ((memTwoLevelSpace_def C s.1).mp s.2).2.2.2.1
  refine Fintype.ofInjective (fun s : TwoLevelSpace C ↦
    ((⟨s.1.a₁, by have := hb s; omega⟩, ⟨s.1.a₂, by have := hb s; omega⟩,
      ⟨s.1.aq, by have := hb s; omega⟩, ⟨s.1.b₂, by have := hb s; omega⟩,
      ⟨s.1.bq, by have := hb s; omega⟩) :
      Fin (C.ℓ + 1) × Fin (C.ℓ + 1) × Fin (C.ℓ + 1) × Fin (C.ℓ + 1) × Fin (C.ℓ + 1))) fun s t h ↦ by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    exact Subtype.ext (TwoLevelState.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
/-- The empty call centre state `(0, 0, 0, 0, 0)` belongs to `TwoLevelSpace C` for every `C`. -/
def emptyTwoLevelState (C : TwoLevelCallCentre) : TwoLevelSpace C :=
  ⟨⟨0, 0, 0, 0, 0⟩, by simp [TwoLevelState.totalCallers_def]⟩
/-- Definitional expansion of `emptyTwoLevelState`. -/
theorem emptyTwoLevelState_def (C : TwoLevelCallCentre) :
    (emptyTwoLevelState C).1 = ⟨0, 0, 0, 0, 0⟩ := by rfl
@[simp, grind =] theorem coe_emptyTwoLevelState (C : TwoLevelCallCentre) :
    (emptyTwoLevelState C : TwoLevelState) = ⟨0, 0, 0, 0, 0⟩ := by rfl
instance instInhabitedTwoLevelSpace (C : TwoLevelCallCentre) : Inhabited (TwoLevelSpace C) :=
  ⟨emptyTwoLevelState C⟩
private lemma mem_table2 {a₁ a₂ aq b₂ bq : ℕ} (h : a₁ ≤ 5 ∧ a₂ ≤ 5 ∧ b₂ ≤ 5 - a₂ ∧
    a₁ + a₂ + aq + b₂ + bq ≤ 20 ∧ (a₁ < 5 → aq = 0) ∧ (a₂ + b₂ < 5 → aq = 0 ∨ bq = 0) := by omega) :
    MemTwoLevelSpace table2CallCentre ⟨a₁, a₂, aq, b₂, bq⟩ := by
  simpa [memTwoLevelSpace_iff, table2CallCentre_def] using h
/-- Benchmark state `(5, 1, 1, 2, 0)` in `TwoLevelSpace table2CallCentre`. -/
def state51120 : TwoLevelSpace table2CallCentre := ⟨⟨5, 1, 1, 2, 0⟩, mem_table2⟩
@[simp, grind =] theorem coe_state51120 : (state51120 : TwoLevelState) = ⟨5, 1, 1, 2, 0⟩ := by rfl
/-- Neighbor benchmark state `(5, 2, 1, 2, 0)`. -/
def state52120 : TwoLevelSpace table2CallCentre := ⟨⟨5, 2, 1, 2, 0⟩, mem_table2⟩
/-- Neighbor benchmark state `(5, 1, 2, 2, 0)`. -/
def state51220 : TwoLevelSpace table2CallCentre := ⟨⟨5, 1, 2, 2, 0⟩, mem_table2⟩
/-- Neighbor benchmark state `(5, 1, 1, 3, 0)`. -/
def state51130 : TwoLevelSpace table2CallCentre := ⟨⟨5, 1, 1, 3, 0⟩, mem_table2⟩
/-- Neighbor benchmark state `(5, 1, 0, 2, 0)`. -/
def state51020 : TwoLevelSpace table2CallCentre := ⟨⟨5, 1, 0, 2, 0⟩, mem_table2⟩
/-- Neighbor benchmark state `(5, 2, 0, 1, 0)`. -/
def state52010 : TwoLevelSpace table2CallCentre := ⟨⟨5, 2, 0, 1, 0⟩, mem_table2⟩
/-- Neighbor benchmark state `(5, 0, 1, 2, 0)`. -/
def state50120 : TwoLevelSpace table2CallCentre := ⟨⟨5, 0, 1, 2, 0⟩, mem_table2⟩
/-- Neighbor benchmark state `(5, 1, 1, 1, 0)`. -/
def state51110 : TwoLevelSpace table2CallCentre := ⟨⟨5, 1, 1, 1, 0⟩, mem_table2⟩
/-- Occupancy summary of `state51120`. -/
theorem state51120_occupancy :
    availLevel1 table2CallCentre state51120.1 = 0 ∧
      availLevel2 table2CallCentre state51120.1 = 2 ∧
      state51120.1.totalCallers = 9 ∧
      state51120.1.totalCallers < table2CallCentre.ℓ := by simp [table2CallCentre_def]
/-- Whenever `4 < C.k₁`, `(4, 1, 1, 2, 0)` violates `MemTwoLevelSpace C`. -/
theorem not_memTwoLevelSpace_41120_of_lt {C : TwoLevelCallCentre} (hk₁ : 4 < C.k₁) :
    ¬ MemTwoLevelSpace C ⟨4, 1, 1, 2, 0⟩ := fun h ↦ by have := h.2.2.2.2.1 hk₁; simp at this
/-- On `table2CallCentre` (`k₁ = 5`), `(4, 1, 1, 2, 0)` violates the non-idling queue invariant
and lies outside `MemTwoLevelSpace table2CallCentre`. -/
theorem not_memTwoLevelSpace_41120 : ¬ MemTwoLevelSpace table2CallCentre ⟨4, 1, 1, 2, 0⟩ :=
  not_memTwoLevelSpace_41120_of_lt (by simp [table2CallCentre_def])
/-- Post-service state `(5, 1, 0, 2, 0)` belongs to `MemTwoLevelSpace table2CallCentre`. -/
theorem memTwoLevelSpace_51020 : MemTwoLevelSpace table2CallCentre ⟨5, 1, 0, 2, 0⟩ := state51020.2

/-! ### 2. Transition rates, jump probabilities, actions, and Markov generator -/
/-- Total outgoing transition rate $\kappa(\mathbf{s})$ from state `s`. -/
def twoLevelTotalRate (C : TwoLevelCallCentre) (s : TwoLevelState) : ℝ :=
  (if s.totalCallers < C.ℓ then C.«λ₁» + C.«λ₂» else 0) +
    C.μ₁ * s.a₁ + C.μ₁' * s.a₂ + C.μ₂ * s.b₂ + C.θ₁ * s.aq + C.θ₂ * s.bq
/-- Definitional expansion of `twoLevelTotalRate`. -/
theorem twoLevelTotalRate_def (C : TwoLevelCallCentre) (s : TwoLevelState) :
    twoLevelTotalRate C s = (if s.totalCallers < C.ℓ then C.«λ₁» + C.«λ₂» else 0) +
      C.μ₁ * s.a₁ + C.μ₁' * s.a₂ + C.μ₂ * s.b₂ + C.θ₁ * s.aq + C.θ₂ * s.bq := by rfl
/-- Under `HasNonnegParams`, `twoLevelTotalRate C s` is nonnegative at every raw state `s`. -/
theorem twoLevelTotalRate_nonneg {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    (s : TwoLevelState) : 0 ≤ twoLevelTotalRate C s := by
  rcases hC with ⟨hlam₁, hlam₂, hμ₁, hμ₁', hμ₂, hθ₁, hθ₂, -, -⟩; rw [twoLevelTotalRate_def]
  have : 0 ≤ (if s.totalCallers < C.ℓ then C.«λ₁» + C.«λ₂» else 0) := by split_ifs <;> linarith
  positivity
/-- Under `HasPositiveParams`, `twoLevelTotalRate` is strictly positive on `TwoLevelSpace C`. -/
theorem twoLevelTotalRate_pos {C : TwoLevelCallCentre} (hC : HasPositiveParams C)
    (s : TwoLevelSpace C) : 0 < twoLevelTotalRate C s.1 := by
  rcases hC with ⟨-, -, hℓ, hlam₁, hlam₂, hμ₁, hμ₁', hμ₂, hθ₁, hθ₂, -, -⟩
  rcases s with ⟨⟨a₁, a₂, aq, b₂, bq⟩, -⟩; rw [twoLevelTotalRate_def, TwoLevelState.totalCallers_mk]
  have hnn : 0 ≤ C.μ₁ * a₁ ∧ 0 ≤ C.μ₁' * a₂ ∧ 0 ≤ C.μ₂ * b₂ ∧ 0 ≤ C.θ₁ * aq ∧ 0 ≤ C.θ₂ * bq :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  split_ifs with hcap
  · linarith
  · rcases (show 0 < a₁ ∨ 0 < a₂ ∨ 0 < b₂ ∨ 0 < aq ∨ 0 < bq by omega) with h | h | h | h | h
    · linarith [mul_pos hμ₁ (Nat.cast_pos.mpr h)]
    · linarith [mul_pos hμ₁' (Nat.cast_pos.mpr h)]
    · linarith [mul_pos hμ₂ (Nat.cast_pos.mpr h)]
    · linarith [mul_pos hθ₁ (Nat.cast_pos.mpr h)]
    · linarith [mul_pos hθ₂ (Nat.cast_pos.mpr h)]
/-- Embedded jump probability $p_{a1}$ that the next event is a level 1 arrival. -/
noncomputable def probArr1 (C : TwoLevelCallCentre) (s : TwoLevelState) : ℝ :=
  (if s.totalCallers < C.ℓ then C.«λ₁» else 0) / twoLevelTotalRate C s
/-- Definitional expansion of `probArr1`. -/
theorem probArr1_def (C : TwoLevelCallCentre) (s : TwoLevelState) :
    probArr1 C s = (if s.totalCallers < C.ℓ then C.«λ₁» else 0) / twoLevelTotalRate C s := by rfl
/-- Embedded jump probability $p_{a2}$ that the next event is a level 2 arrival. -/
noncomputable def probArr2 (C : TwoLevelCallCentre) (s : TwoLevelState) : ℝ :=
  (if s.totalCallers < C.ℓ then C.«λ₂» else 0) / twoLevelTotalRate C s
/-- Definitional expansion of `probArr2`. -/
theorem probArr2_def (C : TwoLevelCallCentre) (s : TwoLevelState) :
    probArr2 C s = (if s.totalCallers < C.ℓ then C.«λ₂» else 0) / twoLevelTotalRate C s := by rfl
/-- Embedded jump probability $p_{s1}$ that the next event is service by a level 1 agent. -/
noncomputable def probSrv1 (C : TwoLevelCallCentre) (s : TwoLevelState) : ℝ :=
  (C.μ₁ * s.a₁) / twoLevelTotalRate C s
/-- Definitional expansion of `probSrv1`. -/
theorem probSrv1_def (C : TwoLevelCallCentre) (s : TwoLevelState) :
    probSrv1 C s = (C.μ₁ * s.a₁) / twoLevelTotalRate C s := by rfl
/-- Embedded jump probability $p_{s1}'$ of completion of a level 1 call by a level 2 agent. -/
noncomputable def probSrv1' (C : TwoLevelCallCentre) (s : TwoLevelState) : ℝ :=
  (C.μ₁' * s.a₂) / twoLevelTotalRate C s
/-- Definitional expansion of `probSrv1'`. -/
theorem probSrv1'_def (C : TwoLevelCallCentre) (s : TwoLevelState) :
    probSrv1' C s = (C.μ₁' * s.a₂) / twoLevelTotalRate C s := by rfl
/-- Embedded jump probability $p_{s2}$ of completion of a level 2 call by a level 2 agent. -/
noncomputable def probSrv2 (C : TwoLevelCallCentre) (s : TwoLevelState) : ℝ :=
  (C.μ₂ * s.b₂) / twoLevelTotalRate C s
/-- Definitional expansion of `probSrv2`. -/
theorem probSrv2_def (C : TwoLevelCallCentre) (s : TwoLevelState) :
    probSrv2 C s = (C.μ₂ * s.b₂) / twoLevelTotalRate C s := by rfl
/-- Embedded jump probability $p_{ab1}$ that the next event is a level 1 abandonment. -/
noncomputable def probAb1 (C : TwoLevelCallCentre) (s : TwoLevelState) : ℝ :=
  (C.θ₁ * s.aq) / twoLevelTotalRate C s
/-- Definitional expansion of `probAb1`. -/
theorem probAb1_def (C : TwoLevelCallCentre) (s : TwoLevelState) :
    probAb1 C s = (C.θ₁ * s.aq) / twoLevelTotalRate C s := by rfl
/-- Embedded jump probability $p_{ab2}$ that the next event is a level 2 abandonment. -/
noncomputable def probAb2 (C : TwoLevelCallCentre) (s : TwoLevelState) : ℝ :=
  (C.θ₂ * s.bq) / twoLevelTotalRate C s
/-- Definitional expansion of `probAb2`. -/
theorem probAb2_def (C : TwoLevelCallCentre) (s : TwoLevelState) :
    probAb2 C s = (C.θ₂ * s.bq) / twoLevelTotalRate C s := by rfl
/-- Under `HasNonnegParams`, all seven embedded jump probabilities are nonnegative. -/
theorem twoLevelJumpProbs_nonneg {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    (s : TwoLevelState) :
    0 ≤ probArr1 C s ∧ 0 ≤ probArr2 C s ∧ 0 ≤ probSrv1 C s ∧ 0 ≤ probSrv1' C s ∧
      0 ≤ probSrv2 C s ∧ 0 ≤ probAb1 C s ∧ 0 ≤ probAb2 C s := by
  have hκ := twoLevelTotalRate_nonneg hC s
  rcases hC with ⟨hlam₁, hlam₂, hμ₁, hμ₁', hμ₂, hθ₁, hθ₂, -, -⟩
  exact ⟨div_nonneg (by split_ifs <;> linarith) hκ, div_nonneg (by split_ifs <;> linarith) hκ,
    div_nonneg (by positivity) hκ, div_nonneg (by positivity) hκ, div_nonneg (by positivity) hκ,
    div_nonneg (by positivity) hκ, div_nonneg (by positivity) hκ⟩
/-- Whenever `twoLevelTotalRate C s ≠ 0`, the seven embedded jump probabilities sum to `1`. -/
theorem sum_twoLevelJumpProbs_eq_one_of_ne_zero {C : TwoLevelCallCentre} {s : TwoLevelState}
    (hκ : twoLevelTotalRate C s ≠ 0) :
    probArr1 C s + probArr2 C s + probSrv1 C s + probSrv1' C s +
      probSrv2 C s + probAb1 C s + probAb2 C s = 1 := by
  rw [probArr1_def, probArr2_def, probSrv1_def, probSrv1'_def, probSrv2_def, probAb1_def,
    probAb2_def]
  have hnum : (if s.totalCallers < C.ℓ then C.«λ₁» else 0) +
      (if s.totalCallers < C.ℓ then C.«λ₂» else 0) + C.μ₁ * s.a₁ + C.μ₁' * s.a₂ +
      C.μ₂ * s.b₂ + C.θ₁ * s.aq + C.θ₂ * s.bq = twoLevelTotalRate C s := by
    rw [twoLevelTotalRate_def]; split_ifs <;> ring
  rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_div, hnum, div_self hκ]
/-- Under `HasPositiveParams`, the seven jump probabilities sum to `1` on `TwoLevelSpace C`. -/
theorem sum_twoLevelJumpProbs_eq_one {C : TwoLevelCallCentre} (hC : HasPositiveParams C)
    (s : TwoLevelSpace C) :
    probArr1 C s.1 + probArr2 C s.1 + probSrv1 C s.1 + probSrv1' C s.1 +
      probSrv2 C s.1 + probAb1 C s.1 + probAb2 C s.1 = 1 :=
  sum_twoLevelJumpProbs_eq_one_of_ne_zero (twoLevelTotalRate_pos hC s).ne'
/-- Choice when an arriving call can be queued or assigned to an available level 2 agent. -/
inductive ArrRoute | toQueue | toLevel2 deriving DecidableEq, Repr
instance instFintypeArrRoute : Fintype ArrRoute :=
  ⟨{.toQueue, .toLevel2}, fun x ↦ by cases x <;> simp⟩
instance instInhabitedArrRoute : Inhabited ArrRoute := ⟨.toLevel2⟩
/-- Decision upon level 2 service completion when callers from exactly one level wait in queue. -/
inductive SingleQueueSrv2Action | leaveUnoccupied | serveWaiting deriving DecidableEq, Repr
instance instFintypeSingleQueueSrv2Action : Fintype SingleQueueSrv2Action :=
  ⟨{.leaveUnoccupied, .serveWaiting}, fun x ↦ by cases x <;> simp⟩
instance instInhabitedSingleQueueSrv2Action : Inhabited SingleQueueSrv2Action := ⟨.serveWaiting⟩
/-- Decision upon level 2 service completion when both queues are nonempty (cannot reject both). -/
inductive BothQueuesSrv2Action | serveLevel1 | serveLevel2 deriving DecidableEq, Repr
instance instFintypeBothQueuesSrv2Action : Fintype BothQueuesSrv2Action :=
  ⟨{.serveLevel1, .serveLevel2}, fun x ↦ by cases x <;> simp⟩
instance instInhabitedBothQueuesSrv2Action : Inhabited BothQueuesSrv2Action := ⟨.serveLevel2⟩
/-- Admissible state-dependent decision rule across arrival and level 2 completion events. -/
@[ext] structure TwoLevelAction where
  /-- Routing for arriving level 1 call when `a₁ = k₁, a₂ + b₂ < k₂, bq = 0`. -/ arr1 : ArrRoute
  /-- Routing for arriving level 2 call when `a₂ + b₂ < k₂, aq = 0`. -/ arr2 : ArrRoute
  /-- Action at level 2 completion with one nonempty queue. -/ srv2Single : SingleQueueSrv2Action
  /-- Action at level 2 completion with both queues nonempty. -/ srv2Both : BothQueuesSrv2Action
  deriving DecidableEq, Repr
instance instFintypeTwoLevelAction : Fintype TwoLevelAction :=
  Fintype.ofEquiv (ArrRoute × ArrRoute × SingleQueueSrv2Action × BothQueuesSrv2Action)
    { toFun := fun ⟨x₁, x₂, y₁, y₂⟩ ↦ ⟨x₁, x₂, y₁, y₂⟩
      invFun := fun a ↦ (a.arr1, a.arr2, a.srv2Single, a.srv2Both)
      left_inv := fun ⟨_, _, _, _⟩ ↦ by rfl, right_inv := fun ⟨_, _, _, _⟩ ↦ by rfl }
instance instInhabitedTwoLevelAction : Inhabited TwoLevelAction :=
  ⟨⟨.toLevel2, .toLevel2, .serveWaiting, .serveLevel2⟩⟩
/-- Stationary deterministic policy assigning an admissible action to each state. -/
abbrev TwoLevelStationaryPolicy (C : TwoLevelCallCentre) : Type := TwoLevelSpace C → TwoLevelAction
/-- Non-stationary finite-horizon policy indexed by time step `m : ℕ` and state. -/
abbrev TwoLevelNonstationaryPolicy (C : TwoLevelCallCentre) : Type :=
  ℕ → TwoLevelSpace C → TwoLevelAction
private def rawStepArr1 (C : TwoLevelCallCentre) (s : TwoLevelState) (r : ArrRoute) :
    TwoLevelState :=
  if s.totalCallers < C.ℓ then
    if s.a₁ < C.k₁ then ⟨s.a₁ + 1, s.a₂, s.aq, s.b₂, s.bq⟩
    else if s.a₂ + s.b₂ = C.k₂ then ⟨s.a₁, s.a₂, s.aq + 1, s.b₂, s.bq⟩
    else if 0 < s.bq then ⟨s.a₁, s.a₂ + 1, s.aq, s.b₂, s.bq⟩
    else match r with
      | .toLevel2 => ⟨s.a₁, s.a₂ + 1, s.aq, s.b₂, s.bq⟩
      | .toQueue => ⟨s.a₁, s.a₂, s.aq + 1, s.b₂, s.bq⟩
  else s
private lemma memTwoLevelSpace_rawStepArr1 {C : TwoLevelCallCentre} {s : TwoLevelState}
    (hs : MemTwoLevelSpace C s) (r : ArrRoute) : MemTwoLevelSpace C (rawStepArr1 C s r) := by
  rcases s with ⟨a₁, a₂, aq, b₂, bq⟩
  simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk] at hs
  rcases hs with ⟨hk₁, hk₂, hb₂, htot, hq₁, hq₂⟩; unfold rawStepArr1
  simp only [TwoLevelState.totalCallers_mk]; split_ifs with hcap ha₁ hk₂full hbq
  · have haq0 := hq₁ ha₁; simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk]
    exact ⟨by omega, hk₂, hb₂, by omega, fun _ ↦ haq0, fun _ ↦ Or.inl haq0⟩
  · simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk]
    exact ⟨hk₁, hk₂, hb₂, by omega, fun h ↦ absurd h ha₁, fun h ↦ by omega⟩
  · have haq0 := (hq₂ (by omega)).resolve_right (by omega)
    simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk]
    exact ⟨hk₁, by omega, by omega, by omega, fun h ↦ absurd h ha₁, fun _ ↦ Or.inl haq0⟩
  · have hbq0 : bq = 0 := by omega
    cases r <;> simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk] <;>
      exact ⟨hk₁, by omega, by omega, by omega, fun h ↦ absurd h ha₁, fun _ ↦ Or.inr hbq0⟩
  · simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk]
    exact ⟨hk₁, hk₂, hb₂, htot, hq₁, hq₂⟩
private def rawStepArr2 (C : TwoLevelCallCentre) (s : TwoLevelState) (r : ArrRoute) :
    TwoLevelState :=
  if s.totalCallers < C.ℓ then
    if s.a₂ + s.b₂ = C.k₂ then ⟨s.a₁, s.a₂, s.aq, s.b₂, s.bq + 1⟩
    else if 0 < s.aq then ⟨s.a₁, s.a₂, s.aq, s.b₂ + 1, s.bq⟩
    else match r with
      | .toLevel2 => ⟨s.a₁, s.a₂, s.aq, s.b₂ + 1, s.bq⟩
      | .toQueue => ⟨s.a₁, s.a₂, s.aq, s.b₂, s.bq + 1⟩
  else s
private lemma memTwoLevelSpace_rawStepArr2 {C : TwoLevelCallCentre} {s : TwoLevelState}
    (hs : MemTwoLevelSpace C s) (r : ArrRoute) : MemTwoLevelSpace C (rawStepArr2 C s r) := by
  rcases s with ⟨a₁, a₂, aq, b₂, bq⟩
  simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk] at hs
  rcases hs with ⟨hk₁, hk₂, hb₂, htot, hq₁, hq₂⟩; unfold rawStepArr2
  simp only [TwoLevelState.totalCallers_mk]; split_ifs with hcap hk₂full haq
  · simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk]
    exact ⟨hk₁, hk₂, hb₂, by omega, hq₁, fun h ↦ by omega⟩
  · have hbq0 := (hq₂ (by omega)).resolve_left (by omega)
    simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk]
    exact ⟨hk₁, hk₂, by omega, by omega, hq₁, fun _ ↦ Or.inr hbq0⟩
  · have haq0 : aq = 0 := by omega
    cases r <;> simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk] <;>
      exact ⟨hk₁, hk₂, by omega, by omega, fun _ ↦ haq0, fun _ ↦ Or.inl haq0⟩
  · simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk]
    exact ⟨hk₁, hk₂, hb₂, htot, hq₁, hq₂⟩
private def rawStepAb1 (s : TwoLevelState) : TwoLevelState :=
  if 0 < s.aq then ⟨s.a₁, s.a₂, s.aq - 1, s.b₂, s.bq⟩ else s
private lemma memTwoLevelSpace_rawStepAb1 {C : TwoLevelCallCentre} {s : TwoLevelState}
    (hs : MemTwoLevelSpace C s) : MemTwoLevelSpace C (rawStepAb1 s) := by
  rcases s with ⟨a₁, a₂, aq, b₂, bq⟩
  simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk] at hs
  rcases hs with ⟨hk₁, hk₂, hb₂, htot, hq₁, hq₂⟩; unfold rawStepAb1; dsimp only; split_ifs with haq
  · have ha₁eq : a₁ = C.k₁ := by by_contra hne; exact absurd (hq₁ (by omega)) (by omega)
    simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk]
    exact ⟨hk₁, hk₂, hb₂, by omega, fun _ ↦ by omega,
      fun hlt ↦ Or.inr ((hq₂ hlt).resolve_left (by omega))⟩
  · simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk]
    exact ⟨hk₁, hk₂, hb₂, htot, hq₁, hq₂⟩
private def rawStepSrv1 (s : TwoLevelState) : TwoLevelState :=
  if 0 < s.a₁ then
    if 0 < s.aq then ⟨s.a₁, s.a₂, s.aq - 1, s.b₂, s.bq⟩ else ⟨s.a₁ - 1, s.a₂, s.aq, s.b₂, s.bq⟩
  else s
private lemma memTwoLevelSpace_rawStepSrv1 {C : TwoLevelCallCentre} {s : TwoLevelState}
    (hs : MemTwoLevelSpace C s) : MemTwoLevelSpace C (rawStepSrv1 s) := by
  rcases s with ⟨a₁, a₂, aq, b₂, bq⟩; unfold rawStepSrv1; dsimp only; split_ifs with ha₁ haq
  · simpa [rawStepAb1, haq] using memTwoLevelSpace_rawStepAb1 hs
  · simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk] at hs ⊢
    rcases hs with ⟨hk₁, hk₂, hb₂, htot, -, -⟩; have haq0 : aq = 0 := by omega
    exact ⟨by omega, hk₂, hb₂, by omega, fun _ ↦ haq0, fun _ ↦ Or.inl haq0⟩
  · exact hs
/-- Allocation of a newly freed level 2 agent across waiting queues under action `act`. -/
def allocateFreedLevel2 (s₀ : TwoLevelState) (act : TwoLevelAction) : TwoLevelState :=
  if 0 < s₀.aq then
    if 0 < s₀.bq then match act.srv2Both with
      | .serveLevel1 => ⟨s₀.a₁, s₀.a₂ + 1, s₀.aq - 1, s₀.b₂, s₀.bq⟩
      | .serveLevel2 => ⟨s₀.a₁, s₀.a₂, s₀.aq, s₀.b₂ + 1, s₀.bq - 1⟩
    else match act.srv2Single with
      | .serveWaiting => ⟨s₀.a₁, s₀.a₂ + 1, s₀.aq - 1, s₀.b₂, s₀.bq⟩ | .leaveUnoccupied => s₀
  else if 0 < s₀.bq then match act.srv2Single with
    | .serveWaiting => ⟨s₀.a₁, s₀.a₂, s₀.aq, s₀.b₂ + 1, s₀.bq - 1⟩ | .leaveUnoccupied => s₀
  else s₀
@[simp, grind =] theorem allocateFreedLevel2_apply (s₀ : TwoLevelState) (act : TwoLevelAction) :
    allocateFreedLevel2 s₀ act =
      if 0 < s₀.aq then
        if 0 < s₀.bq then match act.srv2Both with
          | .serveLevel1 => ⟨s₀.a₁, s₀.a₂ + 1, s₀.aq - 1, s₀.b₂, s₀.bq⟩
          | .serveLevel2 => ⟨s₀.a₁, s₀.a₂, s₀.aq, s₀.b₂ + 1, s₀.bq - 1⟩
        else match act.srv2Single with
          | .serveWaiting => ⟨s₀.a₁, s₀.a₂ + 1, s₀.aq - 1, s₀.b₂, s₀.bq⟩ | .leaveUnoccupied => s₀
      else if 0 < s₀.bq then match act.srv2Single with
        | .serveWaiting => ⟨s₀.a₁, s₀.a₂, s₀.aq, s₀.b₂ + 1, s₀.bq - 1⟩ | .leaveUnoccupied => s₀
      else s₀ := by rfl
private lemma totalCallers_allocateFreedLevel2 (s₀ : TwoLevelState) (act : TwoLevelAction) :
    (allocateFreedLevel2 s₀ act).totalCallers = s₀.totalCallers := by
  rcases s₀ with ⟨a₁, a₂, aq, b₂, bq⟩; unfold allocateFreedLevel2; dsimp only
  split_ifs with haq hbq hbq'
  · cases act.srv2Both <;> simp only [TwoLevelState.totalCallers_mk] <;> omega
  · cases act.srv2Single <;> simp only [TwoLevelState.totalCallers_mk]; omega
  · cases act.srv2Single <;> simp only [TwoLevelState.totalCallers_mk]; omega
  · rfl
private lemma memTwoLevelSpace_allocateFreedLevel2 {C : TwoLevelCallCentre} {s₀ : TwoLevelState}
    (hk₁ : s₀.a₁ ≤ C.k₁) (hlt₂ : s₀.a₂ + s₀.b₂ < C.k₂) (htot : s₀.totalCallers ≤ C.ℓ)
    (hq₁ : s₀.a₁ < C.k₁ → s₀.aq = 0) (hq₂ : s₀.a₂ + s₀.b₂ + 1 < C.k₂ → s₀.aq = 0 ∨ s₀.bq = 0)
    (act : TwoLevelAction) : MemTwoLevelSpace C (allocateFreedLevel2 s₀ act) := by
  rcases s₀ with ⟨a₁, a₂, aq, b₂, bq⟩; dsimp only [TwoLevelState.totalCallers] at *
  unfold allocateFreedLevel2; dsimp only; split_ifs with haq hbq hbq'
  · have ha₁eq : a₁ = C.k₁ := by by_contra hne; exact absurd (hq₁ (by omega)) (by omega)
    have hk₂eq : a₂ + b₂ + 1 = C.k₂ := by by_contra hne; rcases hq₂ (by omega) with h | h <;> omega
    cases act.srv2Both <;> simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk] <;>
      exact ⟨hk₁, by omega, by omega, by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
  · have ha₁eq : a₁ = C.k₁ := by by_contra hne; exact absurd (hq₁ (by omega)) (by omega)
    have hbq0 : bq = 0 := by omega
    cases act.srv2Single <;> simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk] <;>
      exact ⟨hk₁, by omega, by omega, by omega, fun _ ↦ by omega, fun _ ↦ Or.inr hbq0⟩
  · have haq0 : aq = 0 := by omega
    cases act.srv2Single <;> simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk] <;>
      exact ⟨hk₁, by omega, by omega, by omega, fun _ ↦ haq0, fun _ ↦ Or.inl haq0⟩
  · have haq0 : aq = 0 := by omega
    simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk]
    exact ⟨hk₁, by omega, by omega, by omega, fun _ ↦ haq0, fun _ ↦ Or.inl haq0⟩
private def rawStepSrv1' (s : TwoLevelState) (act : TwoLevelAction) : TwoLevelState :=
  if 0 < s.a₂ then allocateFreedLevel2 ⟨s.a₁, s.a₂ - 1, s.aq, s.b₂, s.bq⟩ act else s
private def rawStepSrv2 (s : TwoLevelState) (act : TwoLevelAction) : TwoLevelState :=
  if 0 < s.b₂ then allocateFreedLevel2 ⟨s.a₁, s.a₂, s.aq, s.b₂ - 1, s.bq⟩ act else s
private lemma memTwoLevelSpace_rawStepSrv1' {C : TwoLevelCallCentre} {s : TwoLevelState}
    (hs : MemTwoLevelSpace C s) (act : TwoLevelAction) :
    MemTwoLevelSpace C (rawStepSrv1' s act) := by
  rcases s with ⟨a₁, a₂, aq, b₂, bq⟩; unfold rawStepSrv1'; dsimp only; split_ifs with ha₂
  · simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk] at hs
    rcases hs with ⟨hk₁, hk₂, hb₂, htot, hq₁, hq₂⟩
    exact memTwoLevelSpace_allocateFreedLevel2 hk₁ (by dsimp; omega)
      (by simp only [TwoLevelState.totalCallers_mk]; omega) hq₁
      (fun h ↦ hq₂ (by dsimp at h; omega)) act
  · exact hs
private lemma memTwoLevelSpace_rawStepSrv2 {C : TwoLevelCallCentre} {s : TwoLevelState}
    (hs : MemTwoLevelSpace C s) (act : TwoLevelAction) :
    MemTwoLevelSpace C (rawStepSrv2 s act) := by
  rcases s with ⟨a₁, a₂, aq, b₂, bq⟩; unfold rawStepSrv2; dsimp only; split_ifs with hb₂pos
  · simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk] at hs
    rcases hs with ⟨hk₁, hk₂, hb₂, htot, hq₁, hq₂⟩
    exact memTwoLevelSpace_allocateFreedLevel2 hk₁ (by dsimp; omega)
      (by simp only [TwoLevelState.totalCallers_mk]; omega) hq₁
      (fun h ↦ hq₂ (by dsimp at h; omega)) act
  · exact hs
private def rawStepAb2 (s : TwoLevelState) : TwoLevelState :=
  if 0 < s.bq then ⟨s.a₁, s.a₂, s.aq, s.b₂, s.bq - 1⟩ else s
private lemma memTwoLevelSpace_rawStepAb2 {C : TwoLevelCallCentre} {s : TwoLevelState}
    (hs : MemTwoLevelSpace C s) : MemTwoLevelSpace C (rawStepAb2 s) := by
  rcases s with ⟨a₁, a₂, aq, b₂, bq⟩
  simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk] at hs
  rcases hs with ⟨hk₁, hk₂, hb₂, htot, hq₁, hq₂⟩; unfold rawStepAb2; dsimp only; split_ifs with hbq
  · simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk]
    exact ⟨hk₁, hk₂, hb₂, by omega, hq₁, fun hlt ↦ Or.inl ((hq₂ hlt).resolve_right (by omega))⟩
  · simp only [memTwoLevelSpace_iff, TwoLevelState.totalCallers_mk]
    exact ⟨hk₁, hk₂, hb₂, htot, hq₁, hq₂⟩
/-- Next admissible state after a level 1 arrival when `s.1.totalCallers < C.ℓ`. -/
def stepArr1 (C : TwoLevelCallCentre) (s : TwoLevelSpace C) (r : ArrRoute) : TwoLevelSpace C :=
  ⟨rawStepArr1 C s.1 r, memTwoLevelSpace_rawStepArr1 s.2 r⟩
@[simp, grind =] theorem coe_stepArr1 (C : TwoLevelCallCentre) (s : TwoLevelSpace C)
    (r : ArrRoute) : (stepArr1 C s r : TwoLevelState) =
      if s.1.totalCallers < C.ℓ then
        if s.1.a₁ < C.k₁ then ⟨s.1.a₁ + 1, s.1.a₂, s.1.aq, s.1.b₂, s.1.bq⟩
        else if s.1.a₂ + s.1.b₂ = C.k₂ then ⟨s.1.a₁, s.1.a₂, s.1.aq + 1, s.1.b₂, s.1.bq⟩
        else if 0 < s.1.bq then ⟨s.1.a₁, s.1.a₂ + 1, s.1.aq, s.1.b₂, s.1.bq⟩
        else match r with
          | .toLevel2 => ⟨s.1.a₁, s.1.a₂ + 1, s.1.aq, s.1.b₂, s.1.bq⟩
          | .toQueue => ⟨s.1.a₁, s.1.a₂, s.1.aq + 1, s.1.b₂, s.1.bq⟩
      else s.1 := by rfl
/-- Next admissible state after a level 2 arrival when `s.1.totalCallers < C.ℓ`. -/
def stepArr2 (C : TwoLevelCallCentre) (s : TwoLevelSpace C) (r : ArrRoute) : TwoLevelSpace C :=
  ⟨rawStepArr2 C s.1 r, memTwoLevelSpace_rawStepArr2 s.2 r⟩
@[simp, grind =] theorem coe_stepArr2 (C : TwoLevelCallCentre) (s : TwoLevelSpace C)
    (r : ArrRoute) : (stepArr2 C s r : TwoLevelState) =
      if s.1.totalCallers < C.ℓ then
        if s.1.a₂ + s.1.b₂ = C.k₂ then ⟨s.1.a₁, s.1.a₂, s.1.aq, s.1.b₂, s.1.bq + 1⟩
        else if 0 < s.1.aq then ⟨s.1.a₁, s.1.a₂, s.1.aq, s.1.b₂ + 1, s.1.bq⟩
        else match r with
          | .toLevel2 => ⟨s.1.a₁, s.1.a₂, s.1.aq, s.1.b₂ + 1, s.1.bq⟩
          | .toQueue => ⟨s.1.a₁, s.1.a₂, s.1.aq, s.1.b₂, s.1.bq + 1⟩
      else s.1 := by rfl
/-- Next admissible state after service completion by a level 1 agent (`s.1.a₁ > 0`). -/
def stepSrv1 (C : TwoLevelCallCentre) (s : TwoLevelSpace C) : TwoLevelSpace C :=
  ⟨rawStepSrv1 s.1, memTwoLevelSpace_rawStepSrv1 s.2⟩
@[simp, grind =] theorem coe_stepSrv1 (C : TwoLevelCallCentre) (s : TwoLevelSpace C) :
    (stepSrv1 C s : TwoLevelState) =
      if 0 < s.1.a₁ then
        if 0 < s.1.aq then ⟨s.1.a₁, s.1.a₂, s.1.aq - 1, s.1.b₂, s.1.bq⟩
        else ⟨s.1.a₁ - 1, s.1.a₂, s.1.aq, s.1.b₂, s.1.bq⟩
      else s.1 := by rfl
/-- Next admissible state after a level 2 agent finishes serving a level 1 caller (`s.1.a₂ > 0`). -/
def stepSrv1' (C : TwoLevelCallCentre) (s : TwoLevelSpace C) (act : TwoLevelAction) :
    TwoLevelSpace C := ⟨rawStepSrv1' s.1 act, memTwoLevelSpace_rawStepSrv1' s.2 act⟩
@[simp, grind =] theorem coe_stepSrv1' (C : TwoLevelCallCentre) (s : TwoLevelSpace C)
    (act : TwoLevelAction) : (stepSrv1' C s act : TwoLevelState) =
  if 0 < s.1.a₂ then allocateFreedLevel2 ⟨s.1.a₁, s.1.a₂ - 1, s.1.aq, s.1.b₂, s.1.bq⟩ act else s.1
  := by rfl
/-- Next admissible state after a level 2 agent finishes serving a level 2 caller (`s.1.b₂ > 0`). -/
def stepSrv2 (C : TwoLevelCallCentre) (s : TwoLevelSpace C) (act : TwoLevelAction) :
    TwoLevelSpace C := ⟨rawStepSrv2 s.1 act, memTwoLevelSpace_rawStepSrv2 s.2 act⟩
@[simp, grind =] theorem coe_stepSrv2 (C : TwoLevelCallCentre) (s : TwoLevelSpace C)
    (act : TwoLevelAction) : (stepSrv2 C s act : TwoLevelState) =
  if 0 < s.1.b₂ then allocateFreedLevel2 ⟨s.1.a₁, s.1.a₂, s.1.aq, s.1.b₂ - 1, s.1.bq⟩ act else s.1
  := by rfl
/-- Next admissible state after abandonment by a queued level 1 caller (`s.1.aq > 0`). -/
def stepAb1 (C : TwoLevelCallCentre) (s : TwoLevelSpace C) : TwoLevelSpace C :=
  ⟨rawStepAb1 s.1, memTwoLevelSpace_rawStepAb1 s.2⟩
@[simp, grind =] theorem coe_stepAb1 (C : TwoLevelCallCentre) (s : TwoLevelSpace C) :
    (stepAb1 C s : TwoLevelState) =
      if 0 < s.1.aq then ⟨s.1.a₁, s.1.a₂, s.1.aq - 1, s.1.b₂, s.1.bq⟩ else s.1 := by rfl
/-- Next admissible state after abandonment by a queued level 2 caller (`s.1.bq > 0`). -/
def stepAb2 (C : TwoLevelCallCentre) (s : TwoLevelSpace C) : TwoLevelSpace C :=
  ⟨rawStepAb2 s.1, memTwoLevelSpace_rawStepAb2 s.2⟩
@[simp, grind =] theorem coe_stepAb2 (C : TwoLevelCallCentre) (s : TwoLevelSpace C) :
    (stepAb2 C s : TwoLevelState) =
      if 0 < s.1.bq then ⟨s.1.a₁, s.1.a₂, s.1.aq, s.1.b₂, s.1.bq - 1⟩ else s.1 := by rfl
/-- Uncentered off-diagonal jump rate from `s` to `s'` under stationary policy `π`. -/
def twoLevelJumpRate (C : TwoLevelCallCentre) (π : TwoLevelStationaryPolicy C)
    (s s' : TwoLevelSpace C) : ℝ :=
  (if s.1.totalCallers < C.ℓ ∧ stepArr1 C s (π s).arr1 = s' then C.«λ₁» else 0) +
    (if s.1.totalCallers < C.ℓ ∧ stepArr2 C s (π s).arr2 = s' then C.«λ₂» else 0) +
    (if stepSrv1 C s = s' then C.μ₁ * s.1.a₁ else 0) +
    (if stepSrv1' C s (π s) = s' then C.μ₁' * s.1.a₂ else 0) +
    (if stepSrv2 C s (π s) = s' then C.μ₂ * s.1.b₂ else 0) +
    (if stepAb1 C s = s' then C.θ₁ * s.1.aq else 0) +
    (if stepAb2 C s = s' then C.θ₂ * s.1.bq else 0)
/-- Definitional expansion of `twoLevelJumpRate`. -/
theorem twoLevelJumpRate_def (C : TwoLevelCallCentre) (π : TwoLevelStationaryPolicy C)
    (s s' : TwoLevelSpace C) :
    twoLevelJumpRate C π s s' =
      (if s.1.totalCallers < C.ℓ ∧ stepArr1 C s (π s).arr1 = s' then C.«λ₁» else 0) +
        (if s.1.totalCallers < C.ℓ ∧ stepArr2 C s (π s).arr2 = s' then C.«λ₂» else 0) +
        (if stepSrv1 C s = s' then C.μ₁ * s.1.a₁ else 0) +
        (if stepSrv1' C s (π s) = s' then C.μ₁' * s.1.a₂ else 0) +
        (if stepSrv2 C s (π s) = s' then C.μ₂ * s.1.b₂ else 0) +
        (if stepAb1 C s = s' then C.θ₁ * s.1.aq else 0) +
        (if stepAb2 C s = s' then C.θ₂ * s.1.bq else 0) := by rfl
/-- Self-jump rate vanishes identically because every active event alters `totalCallers` by `±1`. -/
@[simp, grind =] theorem twoLevelJumpRate_self (C : TwoLevelCallCentre)
    (π : TwoLevelStationaryPolicy C) (s : TwoLevelSpace C) : twoLevelJumpRate C π s s = 0 := by
  have hmul {x : ℝ} {n : ℕ} {p : Prop} [Decidable p] (hn : 0 < n → ¬ p) :
      (if p then x * n else 0) = 0 := by
    split_ifs with hp
    · by_cases h0 : n = 0
      · rw [h0, Nat.cast_zero, mul_zero]
      · exact absurd hp (hn (Nat.pos_of_ne_zero h0))
    · rfl
  rcases s with ⟨⟨a₁, a₂, aq, b₂, bq⟩, hs⟩
  have ne_tot {s' : TwoLevelSpace C} (ht : s'.1.totalCallers ≠ a₁ + a₂ + aq + b₂ + bq) :
      s' ≠ ⟨⟨a₁, a₂, aq, b₂, bq⟩, hs⟩ := fun e ↦ ht (congrArg (·.1.totalCallers) e)
  rw [twoLevelJumpRate_def,
    ite_eq_right_iff.mpr fun ⟨h, e⟩ ↦ absurd e (ne_tot <| by
      simp only [stepArr1, rawStepArr1, TwoLevelState.totalCallers_mk] at h ⊢
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      split_ifs <;> try (simp only [TwoLevelState.totalCallers_mk]; omega)
      cases (π _).arr1 <;> simp only [TwoLevelState.totalCallers_mk] <;> omega),
    ite_eq_right_iff.mpr fun ⟨h, e⟩ ↦ absurd e (ne_tot <| by
      simp only [stepArr2, rawStepArr2, TwoLevelState.totalCallers_mk] at h ⊢
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      split_ifs <;> try (simp only [TwoLevelState.totalCallers_mk]; omega)
      cases (π _).arr2 <;> simp only [TwoLevelState.totalCallers_mk] <;> omega),
    hmul fun h ↦ ne_tot <| by
      dsimp only at h
      simp only [stepSrv1, rawStepSrv1, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      split_ifs <;> simp only [TwoLevelState.totalCallers_mk] <;> omega,
    hmul fun h ↦ ne_tot <| by
      dsimp only at h
      simp only [stepSrv1', rawStepSrv1', ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
        totalCallers_allocateFreedLevel2, TwoLevelState.totalCallers_mk]; omega,
    hmul fun h ↦ ne_tot <| by
      dsimp only at h
      simp only [stepSrv2, rawStepSrv2, ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
        totalCallers_allocateFreedLevel2, TwoLevelState.totalCallers_mk]; omega,
    hmul fun h ↦ ne_tot <| by
      dsimp only at h
      simp only [stepAb1, rawStepAb1, ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
        TwoLevelState.totalCallers_mk]; omega,
    hmul fun h ↦ ne_tot <| by
      dsimp only at h
      simp only [stepAb2, rawStepAb2, ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
        TwoLevelState.totalCallers_mk]; omega]
  ring
/-- Continuous-time Markov chain generator matrix $Q^\pi$ on `TwoLevelSpace C` induced by `π`. -/
def twoLevelPolicyGenerator (C : TwoLevelCallCentre) (π : TwoLevelStationaryPolicy C) :
    Matrix (TwoLevelSpace C) (TwoLevelSpace C) ℝ :=
  fun s s' ↦ if s = s' then -twoLevelTotalRate C s.1 else twoLevelJumpRate C π s s'
/-- Definitional expansion of `twoLevelPolicyGenerator`. -/
theorem twoLevelPolicyGenerator_def (C : TwoLevelCallCentre) (π : TwoLevelStationaryPolicy C) :
    twoLevelPolicyGenerator C π =
      fun s s' ↦ if s = s' then -twoLevelTotalRate C s.1 else twoLevelJumpRate C π s s' := by rfl
@[simp, grind =] theorem twoLevelPolicyGenerator_apply (C : TwoLevelCallCentre)
    (π : TwoLevelStationaryPolicy C) (s s' : TwoLevelSpace C) :
    twoLevelPolicyGenerator C π s s' =
      if s = s' then -twoLevelTotalRate C s.1 else twoLevelJumpRate C π s s' := by rfl
/-- Under `HasNonnegParams`, `twoLevelPolicyGenerator C π` is a conservative Markov generator. -/
theorem isMarkovGenerator_twoLevelPolicyGenerator {C : TwoLevelCallCentre}
    (hC : HasNonnegParams C) (π : TwoLevelStationaryPolicy C) :
    (twoLevelPolicyGenerator C π).IsMarkovGenerator := by
  classical
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  rcases hC with ⟨hlam₁, hlam₂, hμ₁, hμ₁', hμ₂, hθ₁, hθ₂, -, -⟩
  refine ⟨fun s s' hne ↦ ?_, fun s ↦ ?_⟩
  · rw [twoLevelPolicyGenerator_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      twoLevelJumpRate_def]
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_)
      ?_) ?_ <;> split_ifs <;> positivity
  · have hsum_off : ∑ s' ∈ Finset.univ.erase s, twoLevelPolicyGenerator C π s s' =
        ∑ s' : TwoLevelSpace C, twoLevelJumpRate C π s s' := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), twoLevelJumpRate_self, zero_add]
      exact Finset.sum_congr rfl fun s' hs' ↦ by
        simp [twoLevelPolicyGenerator_apply, (Finset.ne_of_mem_erase hs').symm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), twoLevelPolicyGenerator_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hsum_off]
    have hsum_all : ∑ s' : TwoLevelSpace C, twoLevelJumpRate C π s s' =
        twoLevelTotalRate C s.1 := by
      simp only [twoLevelJumpRate_def, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      have ha1 : ∑ s' : TwoLevelSpace C, (if s.1.totalCallers < C.ℓ ∧
          stepArr1 C s (π s).arr1 = s' then C.«λ₁» else 0) =
          if s.1.totalCallers < C.ℓ then C.«λ₁» else 0 := by
        by_cases h : s.1.totalCallers < C.ℓ <;> simp [h]
      have ha2 : ∑ s' : TwoLevelSpace C, (if s.1.totalCallers < C.ℓ ∧
          stepArr2 C s (π s).arr2 = s' then C.«λ₂» else 0) =
          if s.1.totalCallers < C.ℓ then C.«λ₂» else 0 := by
        by_cases h : s.1.totalCallers < C.ℓ <;> simp [h]
      rw [ha1, ha2, twoLevelTotalRate_def]; split_ifs <;> ring
    linarith

/-! ### 3. Finite-horizon embedded Bellman dynamic programming -/
/-- Expected single-transition abandonment cost `p_{ab1} * γ₁ + p_{ab2} * γ₂` at raw state `s`. -/
noncomputable def policyStepCost (C : TwoLevelCallCentre) (s : TwoLevelState) : ℝ :=
  probAb1 C s * C.γ₁ + probAb2 C s * C.γ₂
/-- Definitional expansion of `policyStepCost`. -/
theorem policyStepCost_def (C : TwoLevelCallCentre) (s : TwoLevelState) :
    policyStepCost C s = probAb1 C s * C.γ₁ + probAb2 C s * C.γ₂ := by rfl
@[simp, grind =] theorem policyStepCost_apply (C : TwoLevelCallCentre) (s : TwoLevelState) :
    policyStepCost C s = probAb1 C s * C.γ₁ + probAb2 C s * C.γ₂ := by rfl
/-- One-step embedded Bellman backup evaluating continuation value `V` under action `act`. -/
noncomputable def policyStepEval (C : TwoLevelCallCentre) (V : TwoLevelSpace C → ℝ)
    (s : TwoLevelSpace C) (act : TwoLevelAction) : ℝ :=
  probArr1 C s.1 * V (stepArr1 C s act.arr1) + probArr2 C s.1 * V (stepArr2 C s act.arr2) +
    probSrv1 C s.1 * V (stepSrv1 C s) + probSrv1' C s.1 * V (stepSrv1' C s act) +
    probSrv2 C s.1 * V (stepSrv2 C s act) + probAb1 C s.1 * (V (stepAb1 C s) + C.γ₁) +
    probAb2 C s.1 * (V (stepAb2 C s) + C.γ₂)
/-- Definitional expansion of `policyStepEval`. -/
theorem policyStepEval_def (C : TwoLevelCallCentre) (V : TwoLevelSpace C → ℝ)
    (s : TwoLevelSpace C) (act : TwoLevelAction) :
    policyStepEval C V s act =
      probArr1 C s.1 * V (stepArr1 C s act.arr1) + probArr2 C s.1 * V (stepArr2 C s act.arr2) +
        probSrv1 C s.1 * V (stepSrv1 C s) + probSrv1' C s.1 * V (stepSrv1' C s act) +
        probSrv2 C s.1 * V (stepSrv2 C s act) + probAb1 C s.1 * (V (stepAb1 C s) + C.γ₁) +
        probAb2 C s.1 * (V (stepAb2 C s) + C.γ₂) := by rfl
/-- At zero continuation value, `policyStepEval` equals `policyStepCost`. -/
@[simp, grind =] theorem policyStepEval_zero (C : TwoLevelCallCentre) (s : TwoLevelSpace C)
    (act : TwoLevelAction) : policyStepEval C 0 s act = policyStepCost C s.1 := by
  simp [policyStepEval_def]
/-- Monotonicity of `policyStepEval` in `V` under `HasNonnegParams`. -/
theorem policyStepEval_mono {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {V W : TwoLevelSpace C → ℝ} (hVW : V ≤ W) (s : TwoLevelSpace C) (act : TwoLevelAction) :
    policyStepEval C V s act ≤ policyStepEval C W s act := by
  rcases twoLevelJumpProbs_nonneg hC s.1 with ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩
  rw [policyStepEval_def, policyStepEval_def]
  linarith [mul_le_mul_of_nonneg_left (hVW (stepArr1 C s act.arr1)) hp1,
    mul_le_mul_of_nonneg_left (hVW (stepArr2 C s act.arr2)) hp2,
    mul_le_mul_of_nonneg_left (hVW (stepSrv1 C s)) hp3,
    mul_le_mul_of_nonneg_left (hVW (stepSrv1' C s act)) hp4,
    mul_le_mul_of_nonneg_left (hVW (stepSrv2 C s act)) hp5,
    mul_le_mul_of_nonneg_left (add_le_add_left (hVW (stepAb1 C s)) C.γ₁) hp6,
    mul_le_mul_of_nonneg_left (add_le_add_left (hVW (stepAb2 C s)) C.γ₂) hp7]
private noncomputable def policyRemVal (C : TwoLevelCallCentre)
    (π : TwoLevelNonstationaryPolicy C) (M : ℕ) : ℕ → TwoLevelSpace C → ℝ
  | 0, _ => 0
  | k + 1, s => policyStepEval C (policyRemVal C π M k) s (π (M - (k + 1)) s)
/-- Expected cumulative abandonment cost under non-stationary policy `π` from step `m` to `M`. -/
noncomputable def policyHorizonVal (C : TwoLevelCallCentre) (π : TwoLevelNonstationaryPolicy C)
    (M m : ℕ) (s : TwoLevelSpace C) : ℝ := policyRemVal C π M (M - m) s
/-- Definitional expansion of `policyHorizonVal`. -/
theorem policyHorizonVal_def (C : TwoLevelCallCentre) (π : TwoLevelNonstationaryPolicy C)
    (M m : ℕ) (s : TwoLevelSpace C) :
    policyHorizonVal C π M m s =
      if m < M then policyStepEval C (policyHorizonVal C π M (m + 1)) s (π m s) else 0 := by
  by_cases hm : m < M
  · obtain ⟨k, hk⟩ : ∃ k, M - m = k + 1 := ⟨M - m - 1, by omega⟩
    have hnext : policyHorizonVal C π M (m + 1) = policyRemVal C π M k := by
      ext y; simp [policyHorizonVal, show M - (m + 1) = k by omega]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, hnext, policyHorizonVal, hk, policyRemVal,
      show M - (k + 1) = m by omega]
  · simp [policyHorizonVal, hm, show M - m = 0 by omega, policyRemVal]
/-- Terminal boundary condition `policyHorizonVal C π M M s = 0`. -/
@[simp, grind =] theorem policyHorizonVal_terminal (C : TwoLevelCallCentre)
    (π : TwoLevelNonstationaryPolicy C) (M : ℕ) (s : TwoLevelSpace C) :
    policyHorizonVal C π M M s = 0 := by simp [policyHorizonVal_def]
/-- Backward recursion step for `policyHorizonVal` when `m < M`. -/
theorem policyHorizonVal_of_lt (C : TwoLevelCallCentre) (π : TwoLevelNonstationaryPolicy C)
    {M m : ℕ} (hm : m < M) (s : TwoLevelSpace C) :
    policyHorizonVal C π M m s = policyStepEval C (policyHorizonVal C π M (m + 1)) s (π m s) := by
  rw [policyHorizonVal_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
private noncomputable def bellmanRemVal (C : TwoLevelCallCentre) : ℕ → TwoLevelSpace C → ℝ
  | 0, _ => 0
  | k + 1, s =>
    Finset.univ.inf' Finset.univ_nonempty
      (fun act : TwoLevelAction ↦ policyStepEval C (bellmanRemVal C k) s act)
/-- Finite-horizon optimal value function `V(m, s)` computed by Bellman backward induction. -/
noncomputable def bellmanVal (C : TwoLevelCallCentre) (M m : ℕ) (s : TwoLevelSpace C) : ℝ :=
  bellmanRemVal C (M - m) s
/-- Definitional recursion of `bellmanVal`. -/
theorem bellmanVal_def (C : TwoLevelCallCentre) (M m : ℕ) (s : TwoLevelSpace C) :
    bellmanVal C M m s =
      if m < M then
        Finset.univ.inf' Finset.univ_nonempty
          (fun act : TwoLevelAction ↦ policyStepEval C (bellmanVal C M (m + 1)) s act)
      else 0 := by
  by_cases hm : m < M
  · obtain ⟨k, hk⟩ : ∃ k, M - m = k + 1 := ⟨M - m - 1, by omega⟩
    have hnext : bellmanVal C M (m + 1) = bellmanRemVal C k := by
      ext y; simp [bellmanVal, show M - (m + 1) = k by omega]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, hnext, bellmanVal, hk, bellmanRemVal]
  · simp [bellmanVal, hm, show M - m = 0 by omega, bellmanRemVal]
/-- Terminal boundary condition `bellmanVal C M M s = 0`. -/
@[simp, grind =] theorem bellmanVal_terminal (C : TwoLevelCallCentre) (M : ℕ)
    (s : TwoLevelSpace C) : bellmanVal C M M s = 0 := by simp [bellmanVal_def]
/-- Backward Bellman equation for `bellmanVal` when `m < M`. -/
theorem bellmanVal_of_lt (C : TwoLevelCallCentre) {M m : ℕ} (hm : m < M) (s : TwoLevelSpace C) :
    bellmanVal C M m s = Finset.univ.inf' Finset.univ_nonempty
      (fun act : TwoLevelAction ↦ policyStepEval C (bellmanVal C M (m + 1)) s act) := by
  rw [bellmanVal_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
/-- **Bellman Optimality (Lower Bound)**: under `HasNonnegParams`, every non-stationary policy `π`
incurs expected abandonment cost at least `bellmanVal C M m s`. -/
theorem bellmanVal_le_policyHorizonVal {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    (π : TwoLevelNonstationaryPolicy C) (M m : ℕ) (s : TwoLevelSpace C) :
    bellmanVal C M m s ≤ policyHorizonVal C π M m s := by
  suffices hrem : ∀ (k : ℕ) (x : TwoLevelSpace C),
      bellmanRemVal C k x ≤ policyRemVal C π M k x from hrem (M - m) s
  intro k; induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro x
    exact (Finset.inf'_le _ (Finset.mem_univ (π (M - (k + 1)) x))).trans
      (policyStepEval_mono hC ih x (π (M - (k + 1)) x))
/-- **Bellman Optimality (Attainment)**: for every horizon `M`, there exists a finite-horizon
non-stationary policy attaining `bellmanVal C M m s` simultaneously at all `(m, s)`. -/
theorem exists_optimal_nonstationaryPolicy (C : TwoLevelCallCentre) (M : ℕ) :
    ∃ π : TwoLevelNonstationaryPolicy C,
      ∀ (m : ℕ) (s : TwoLevelSpace C), policyHorizonVal C π M m s = bellmanVal C M m s := by
  have hchoice : ∀ (m : ℕ) (s : TwoLevelSpace C), ∃ act : TwoLevelAction,
      policyStepEval C (bellmanVal C M (m + 1)) s act =
        Finset.univ.inf' Finset.univ_nonempty
          (fun b : TwoLevelAction ↦ policyStepEval C (bellmanVal C M (m + 1)) s b) := fun m s ↦ by
    obtain ⟨act, -, hact⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun b : TwoLevelAction ↦ policyStepEval C (bellmanVal C M (m + 1)) s b)
    exact ⟨act, hact.symm⟩
  let π : TwoLevelNonstationaryPolicy C := fun m s ↦ Classical.choose (hchoice m s)
  refine ⟨π, fun m s ↦ ?_⟩
  suffices hrem : ∀ k ≤ M, ∀ x : TwoLevelSpace C,
      policyHorizonVal C π M (M - k) x = bellmanVal C M (M - k) x by
    by_cases hm : m ≤ M
    · simpa [show M - (M - m) = m by omega] using hrem (M - m) (by omega) s
    · rw [policyHorizonVal_def, bellmanVal_def, ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega)]
  intro k hk; induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x; have hlt : M - (k + 1) < M := by omega
    rw [policyHorizonVal_of_lt C π hlt x, bellmanVal_of_lt C hlt x,
      show policyHorizonVal C π M (M - (k + 1) + 1) = bellmanVal C M (M - (k + 1) + 1) from
        funext fun y ↦ by rw [show M - (k + 1) + 1 = M - k by omega]; exact ih (by omega) y]
    exact Classical.choose_spec (hchoice (M - (k + 1)) x)
/-- First action choice at `(5, 1, 1, 2, 0)`: route arriving level 1 callers to level 2 agents and
assign waiting level 1 callers upon level 2 service completion. -/
def actionV1 : TwoLevelAction := ⟨.toLevel2, .toLevel2, .serveWaiting, .serveLevel2⟩
/-- Second action choice at `(5, 1, 1, 2, 0)`: send arriving level 1 callers to queue and assign
waiting level 1 callers upon level 2 service completion. -/
def actionV2 : TwoLevelAction := ⟨.toQueue, .toLevel2, .serveWaiting, .serveLevel2⟩
/-- Third action choice at `(5, 1, 1, 2, 0)`: route arriving level 1 callers to level 2 agents and
leave freed level 2 agents unoccupied when only level 1 callers wait. -/
def actionV3 : TwoLevelAction := ⟨.toLevel2, .toLevel2, .leaveUnoccupied, .serveLevel2⟩
/-- Fourth action choice at `(5, 1, 1, 2, 0)`: send arriving level 1 callers to queue and leave
freed level 2 agents unoccupied when only level 1 callers wait. -/
def actionV4 : TwoLevelAction := ⟨.toQueue, .toLevel2, .leaveUnoccupied, .serveLevel2⟩
private lemma step_state51120_simps (act : TwoLevelAction) :
    stepArr1 table2CallCentre state51120 .toLevel2 = state52120 ∧
      stepArr1 table2CallCentre state51120 .toQueue = state51220 ∧
      stepArr2 table2CallCentre state51120 act.arr2 = state51130 ∧
      stepSrv1 table2CallCentre state51120 = state51020 ∧
      (act.srv2Single = .serveWaiting →
        stepSrv1' table2CallCentre state51120 act = state51020 ∧
          stepSrv2 table2CallCentre state51120 act = state52010) ∧
      (act.srv2Single = .leaveUnoccupied →
        stepSrv1' table2CallCentre state51120 act = state50120 ∧
          stepSrv2 table2CallCentre state51120 act = state51110) ∧
      stepAb1 table2CallCentre state51120 = state51020 ∧
      probAb2 table2CallCentre state51120.1 = 0 := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_,
    fun h ↦ ⟨Subtype.ext ?_, Subtype.ext ?_⟩, fun h ↦ ⟨Subtype.ext ?_, Subtype.ext ?_⟩,
    Subtype.ext ?_, ?_⟩ <;>
    simp [probAb2_def, state52120, state51220, state51130, state51020, state52010, state50120,
      state51110, table2CallCentre_def, *]
private lemma policyStepEval_state51120_of_eq (V : TwoLevelSpace table2CallCentre → ℝ)
    {act : TwoLevelAction} {s_a1 s_s1' s_s2 : TwoLevelSpace table2CallCentre}
    (ha1 : stepArr1 table2CallCentre state51120 act.arr1 = s_a1)
    (hs1' : stepSrv1' table2CallCentre state51120 act = s_s1')
    (hs2 : stepSrv2 table2CallCentre state51120 act = s_s2) :
    policyStepEval table2CallCentre V state51120 act =
      probArr1 table2CallCentre state51120.1 * V s_a1 +
        probArr2 table2CallCentre state51120.1 * V state51130 +
        probSrv1 table2CallCentre state51120.1 * V state51020 +
        probSrv1' table2CallCentre state51120.1 * V s_s1' +
        probSrv2 table2CallCentre state51120.1 * V s_s2 +
        probAb1 table2CallCentre state51120.1 * (V state51020 + table2CallCentre.γ₁) := by
  obtain ⟨-, -, ha2, hs1, -, -, hab1, hpab2⟩ := step_state51120_simps act
  rw [policyStepEval_def, ha1, ha2, hs1, hs1', hs2, hab1, hpab2]; ring
/-- Exact Bellman step evaluation under `actionV1` at `(5, 1, 1, 2, 0)`. -/
theorem policyStepEval_state51120_actionV1 (V : TwoLevelSpace table2CallCentre → ℝ) :
    policyStepEval table2CallCentre V state51120 actionV1 =
      probArr1 table2CallCentre state51120.1 * V state52120 +
        probArr2 table2CallCentre state51120.1 * V state51130 +
        probSrv1 table2CallCentre state51120.1 * V state51020 +
        probSrv1' table2CallCentre state51120.1 * V state51020 +
        probSrv2 table2CallCentre state51120.1 * V state52010 +
        probAb1 table2CallCentre state51120.1 * (V state51020 + table2CallCentre.γ₁) := by
  obtain ⟨h1, -, -, -, hsw, -⟩ := step_state51120_simps actionV1
  exact policyStepEval_state51120_of_eq V h1 (hsw rfl).1 (hsw rfl).2
/-- Exact Bellman step evaluation under `actionV2` at `(5, 1, 1, 2, 0)`. -/
theorem policyStepEval_state51120_actionV2 (V : TwoLevelSpace table2CallCentre → ℝ) :
    policyStepEval table2CallCentre V state51120 actionV2 =
      probArr1 table2CallCentre state51120.1 * V state51220 +
        probArr2 table2CallCentre state51120.1 * V state51130 +
        probSrv1 table2CallCentre state51120.1 * V state51020 +
        probSrv1' table2CallCentre state51120.1 * V state51020 +
        probSrv2 table2CallCentre state51120.1 * V state52010 +
        probAb1 table2CallCentre state51120.1 * (V state51020 + table2CallCentre.γ₁) := by
  obtain ⟨-, h1, -, -, hsw, -⟩ := step_state51120_simps actionV2
  exact policyStepEval_state51120_of_eq V h1 (hsw rfl).1 (hsw rfl).2
/-- Exact Bellman step evaluation under `actionV3` at `(5, 1, 1, 2, 0)`. -/
theorem policyStepEval_state51120_actionV3 (V : TwoLevelSpace table2CallCentre → ℝ) :
    policyStepEval table2CallCentre V state51120 actionV3 =
      probArr1 table2CallCentre state51120.1 * V state52120 +
        probArr2 table2CallCentre state51120.1 * V state51130 +
        probSrv1 table2CallCentre state51120.1 * V state51020 +
        probSrv1' table2CallCentre state51120.1 * V state50120 +
        probSrv2 table2CallCentre state51120.1 * V state51110 +
        probAb1 table2CallCentre state51120.1 * (V state51020 + table2CallCentre.γ₁) := by
  obtain ⟨h1, -, -, -, -, hlu, -⟩ := step_state51120_simps actionV3
  exact policyStepEval_state51120_of_eq V h1 (hlu rfl).1 (hlu rfl).2
/-- Exact Bellman step evaluation under `actionV4` at `(5, 1, 1, 2, 0)`. -/
theorem policyStepEval_state51120_actionV4 (V : TwoLevelSpace table2CallCentre → ℝ) :
    policyStepEval table2CallCentre V state51120 actionV4 =
      probArr1 table2CallCentre state51120.1 * V state51220 +
        probArr2 table2CallCentre state51120.1 * V state51130 +
        probSrv1 table2CallCentre state51120.1 * V state51020 +
        probSrv1' table2CallCentre state51120.1 * V state50120 +
        probSrv2 table2CallCentre state51120.1 * V state51110 +
        probAb1 table2CallCentre state51120.1 * (V state51020 + table2CallCentre.γ₁) := by
  obtain ⟨-, h1, -, -, -, hlu, -⟩ := step_state51120_simps actionV4
  exact policyStepEval_state51120_of_eq V h1 (hlu rfl).1 (hlu rfl).2
private lemma inf_policyStepEval_state51120_eq_min4 (V : TwoLevelSpace table2CallCentre → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun act : TwoLevelAction ↦ policyStepEval table2CallCentre V state51120 act) =
      min (min (policyStepEval table2CallCentre V state51120 actionV1)
               (policyStepEval table2CallCentre V state51120 actionV2))
          (min (policyStepEval table2CallCentre V state51120 actionV3)
               (policyStepEval table2CallCentre V state51120 actionV4)) := by
  refine le_antisymm (le_min (le_min (Finset.inf'_le _ (Finset.mem_univ actionV1))
    (Finset.inf'_le _ (Finset.mem_univ actionV2))) (le_min
    (Finset.inf'_le _ (Finset.mem_univ actionV3)) (Finset.inf'_le _ (Finset.mem_univ actionV4))))
    (Finset.le_inf' Finset.univ_nonempty _ fun act _ ↦ ?_)
  obtain ⟨ha1L, ha1Q, -, -, hsw, hlu, -⟩ := step_state51120_simps act
  rcases h_a1 : act.arr1 with _ | _ <;> rcases h_s2 : act.srv2Single with _ | _
  · rw [policyStepEval_state51120_of_eq V (by rw [h_a1, ha1Q]) (hlu h_s2).1 (hlu h_s2).2,
      ← policyStepEval_state51120_actionV4]; exact (min_le_right _ _).trans (min_le_right _ _)
  · rw [policyStepEval_state51120_of_eq V (by rw [h_a1, ha1Q]) (hsw h_s2).1 (hsw h_s2).2,
      ← policyStepEval_state51120_actionV2]; exact (min_le_left _ _).trans (min_le_right _ _)
  · rw [policyStepEval_state51120_of_eq V (by rw [h_a1, ha1L]) (hlu h_s2).1 (hlu h_s2).2,
      ← policyStepEval_state51120_actionV3]; exact (min_le_right _ _).trans (min_le_left _ _)
  · rw [policyStepEval_state51120_of_eq V (by rw [h_a1, ha1L]) (hsw h_s2).1 (hsw h_s2).2,
      ← policyStepEval_state51120_actionV1]; exact (min_le_left _ _).trans (min_le_left _ _)
/-- For `m < M`, `bellmanVal` at `state51120` equals the minimum of the four action evaluations
`actionV1`–`actionV4`. -/
theorem bellmanVal_state51120_eq_min {M m : ℕ} (hm : m < M) :
    let V := bellmanVal table2CallCentre M (m + 1)
    bellmanVal table2CallCentre M m state51120 =
      min (min (policyStepEval table2CallCentre V state51120 actionV1)
               (policyStepEval table2CallCentre V state51120 actionV2))
          (min (policyStepEval table2CallCentre V state51120 actionV3)
               (policyStepEval table2CallCentre V state51120 actionV4)) := by
  rw [bellmanVal_of_lt table2CallCentre hm state51120, inf_policyStepEval_state51120_eq_min4]

/-! ### 4. Infinite-horizon discounted continuous-time MDP and damped value iteration -/
/-- Laplace transform of the exponential holding-time distribution: for rate `0 < κ` and discount
factor `0 < δ`, $\mathbb{E}[e^{-\delta T_0}] = \kappa / (\delta + \kappa)$. -/
theorem integral_exp_holding_discount {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    ∫ t in Set.Ioi (0 : ℝ), κ * Real.exp (-κ * t) * Real.exp (-δ * t) = κ / (δ + κ) := by
  have heq : (fun t : ℝ ↦ κ * Real.exp (-κ * t) * Real.exp (-δ * t)) =
      fun t : ℝ ↦ κ * Real.exp (-(δ + κ) * t) := funext fun t ↦ by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [heq, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  have hne : δ + κ ≠ 0 := by linarith
  field_simp
/-- Minimum one-step embedded Bellman value across all admissible actions at state `s`. -/
noncomputable def discStepMin (C : TwoLevelCallCentre) (V : TwoLevelSpace C → ℝ)
    (s : TwoLevelSpace C) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun act : TwoLevelAction ↦ policyStepEval C V s act)
/-- Definitional expansion of `discStepMin`. -/
theorem discStepMin_def (C : TwoLevelCallCentre) (V : TwoLevelSpace C → ℝ) (s : TwoLevelSpace C) :
    discStepMin C V s =
      Finset.univ.inf' Finset.univ_nonempty
        (fun act : TwoLevelAction ↦ policyStepEval C V s act) := by rfl
private lemma discStepMin_state51120_factored (V : TwoLevelSpace table2CallCentre → ℝ) :
    discStepMin table2CallCentre V state51120 =
      probArr1 table2CallCentre state51120.1 * min (V state52120) (V state51220) +
        probArr2 table2CallCentre state51120.1 * V state51130 +
        probSrv1 table2CallCentre state51120.1 * V state51020 +
        min (probSrv1' table2CallCentre state51120.1 * V state51020 +
              probSrv2 table2CallCentre state51120.1 * V state52010)
            (probSrv1' table2CallCentre state51120.1 * V state50120 +
              probSrv2 table2CallCentre state51120.1 * V state51110) +
        probAb1 table2CallCentre state51120.1 * (V state51020 + table2CallCentre.γ₁) := by
  have hp1 := (twoLevelJumpProbs_nonneg hasNonnegParams_table2CallCentre state51120.1).1
  rw [discStepMin_def, inf_policyStepEval_state51120_eq_min4, policyStepEval_state51120_actionV1,
    policyStepEval_state51120_actionV2, policyStepEval_state51120_actionV3,
    policyStepEval_state51120_actionV4, mul_min_of_nonneg _ _ hp1]
  simp only [min_def]; split_ifs <;> linarith
/-- Conditional expected discounted cost given holding time `T₀ = t` in state `s`. -/
noncomputable def discCondStepVal (C : TwoLevelCallCentre) (δ : ℝ) (V : TwoLevelSpace C → ℝ)
    (s : TwoLevelSpace C) (t : ℝ) : ℝ := Real.exp (-δ * t) * discStepMin C V s
/-- Definitional expansion of `discCondStepVal`. -/
theorem discCondStepVal_def (C : TwoLevelCallCentre) (δ : ℝ) (V : TwoLevelSpace C → ℝ)
    (s : TwoLevelSpace C) (t : ℝ) :
    discCondStepVal C δ V s t = Real.exp (-δ * t) * discStepMin C V s := by rfl
@[simp, grind =] theorem discCondStepVal_apply (C : TwoLevelCallCentre) (δ : ℝ)
    (V : TwoLevelSpace C → ℝ) (s : TwoLevelSpace C) (t : ℝ) :
    discCondStepVal C δ V s t = Real.exp (-δ * t) * discStepMin C V s := by rfl
/-- Repaired conditional discounted expectation at `state51120`, with `probSrv1` transitioning to
`state51020 = (5, 1, 0, 2, 0)` rather than `(4, 1, 1, 2, 0)`. -/
theorem discCondStepVal_state51120 (δ : ℝ) (V : TwoLevelSpace table2CallCentre → ℝ) (t : ℝ) :
    discCondStepVal table2CallCentre δ V state51120 t =
      Real.exp (-δ * t) *
        (probArr1 table2CallCentre state51120.1 * min (V state52120) (V state51220) +
          probArr2 table2CallCentre state51120.1 * V state51130 +
          probSrv1 table2CallCentre state51120.1 * V state51020 +
          min (probSrv1' table2CallCentre state51120.1 * V state51020 +
                probSrv2 table2CallCentre state51120.1 * V state52010)
              (probSrv1' table2CallCentre state51120.1 * V state50120 +
                probSrv2 table2CallCentre state51120.1 * V state51110) +
          probAb1 table2CallCentre state51120.1 * (V state51020 + table2CallCentre.γ₁)) := by
  rw [discCondStepVal_def, discStepMin_state51120_factored]
/-- Infinite-horizon continuous-time discounted Bellman operator on `TwoLevelSpace C → ℝ`. -/
noncomputable def discBellmanOp (C : TwoLevelCallCentre) (δ : ℝ)
    (V : TwoLevelSpace C → ℝ) : TwoLevelSpace C → ℝ :=
  fun s ↦ (twoLevelTotalRate C s.1 / (δ + twoLevelTotalRate C s.1)) * discStepMin C V s
/-- Definitional expansion of `discBellmanOp`. -/
theorem discBellmanOp_def (C : TwoLevelCallCentre) (δ : ℝ) (V : TwoLevelSpace C → ℝ) :
    discBellmanOp C δ V =
      fun s ↦ (twoLevelTotalRate C s.1 / (δ + twoLevelTotalRate C s.1)) * discStepMin C V s := by
  rfl
@[simp, grind =] theorem discBellmanOp_apply (C : TwoLevelCallCentre) (δ : ℝ)
    (V : TwoLevelSpace C → ℝ) (s : TwoLevelSpace C) :
    discBellmanOp C δ V s =
      (twoLevelTotalRate C s.1 / (δ + twoLevelTotalRate C s.1)) * discStepMin C V s := by rfl
/-- Exact factored discounted Bellman equation at `state51120 = (5, 1, 1, 2, 0)`. -/
theorem discBellmanOp_state51120 (δ : ℝ) (V : TwoLevelSpace table2CallCentre → ℝ) :
    discBellmanOp table2CallCentre δ V state51120 =
      (twoLevelTotalRate table2CallCentre state51120.1 /
          (δ + twoLevelTotalRate table2CallCentre state51120.1)) *
        (probArr1 table2CallCentre state51120.1 * min (V state52120) (V state51220) +
          probArr2 table2CallCentre state51120.1 * V state51130 +
          probSrv1 table2CallCentre state51120.1 * V state51020 +
          min (probSrv1' table2CallCentre state51120.1 * V state51020 +
                probSrv2 table2CallCentre state51120.1 * V state52010)
              (probSrv1' table2CallCentre state51120.1 * V state50120 +
                probSrv2 table2CallCentre state51120.1 * V state51110) +
          probAb1 table2CallCentre state51120.1 * (V state51020 + table2CallCentre.γ₁)) := by
  rw [discBellmanOp_apply, discStepMin_state51120_factored]
/-- Stationary-policy discounted Bellman evaluation operator on `TwoLevelSpace C → ℝ`. -/
noncomputable def discPolicyBellmanOp (C : TwoLevelCallCentre) (δ : ℝ)
    (π : TwoLevelStationaryPolicy C) (V : TwoLevelSpace C → ℝ) : TwoLevelSpace C → ℝ :=
  fun s ↦ (twoLevelTotalRate C s.1 / (δ + twoLevelTotalRate C s.1)) * policyStepEval C V s (π s)
@[simp, grind =] theorem discPolicyBellmanOp_apply (C : TwoLevelCallCentre) (δ : ℝ)
    (π : TwoLevelStationaryPolicy C) (V : TwoLevelSpace C → ℝ) (s : TwoLevelSpace C) :
    discPolicyBellmanOp C δ π V s =
      (twoLevelTotalRate C s.1 / (δ + twoLevelTotalRate C s.1)) * policyStepEval C V s (π s) := by
  rfl
/-- Maximum Laplace discount factor $\max_{\mathbf{s} \in S_g} \kappa(\mathbf{s}) / (\delta +
\kappa(\mathbf{s}))$. -/
noncomputable def discContractionReal (C : TwoLevelCallCentre) (δ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun s : TwoLevelSpace C ↦ twoLevelTotalRate C s.1 / (δ + twoLevelTotalRate C s.1))
/-- Under `HasNonnegParams` and `0 < δ`, `discContractionReal C δ` lies in `[0, 1)`. -/
theorem discContractionReal_mem_Ico {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) : discContractionReal C δ ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have hκ0 := twoLevelTotalRate_nonneg hC (emptyTwoLevelState C).1
    exact (div_nonneg hκ0 (by linarith)).trans (Finset.le_sup'
      (fun s : TwoLevelSpace C ↦ twoLevelTotalRate C s.1 / (δ + twoLevelTotalRate C s.1))
      (Finset.mem_univ (emptyTwoLevelState C)))
  · rw [discContractionReal, Finset.sup'_lt_iff]; intro s _
    have hκ := twoLevelTotalRate_nonneg hC s.1; exact (div_lt_one (by linarith)).mpr (by linarith)
/-- Nonnegative contraction factor `K < 1` of `discBellmanOp C δ` for `0 < δ`. -/
noncomputable def discContractionFactor {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) : ℝ≥0 :=
  ⟨discContractionReal C δ, (discContractionReal_mem_Ico hC hδ).1⟩
private lemma policyStepEval_add_const {C : TwoLevelCallCentre} {s : TwoLevelSpace C}
    (hκ : twoLevelTotalRate C s.1 ≠ 0) (V : TwoLevelSpace C → ℝ) (c : ℝ) (act : TwoLevelAction) :
    policyStepEval C (V + Function.const _ c) s act = policyStepEval C V s act + c := by
  have hsum := sum_twoLevelJumpProbs_eq_one_of_ne_zero hκ
  simp only [policyStepEval_def, Pi.add_apply, Function.const_apply]
  calc
    _ = policyStepEval C V s act + (probArr1 C s.1 + probArr2 C s.1 + probSrv1 C s.1 +
          probSrv1' C s.1 + probSrv2 C s.1 + probAb1 C s.1 + probAb2 C s.1) * c := by
        rw [policyStepEval_def]; ring
    _ = policyStepEval C V s act + c := by rw [hsum, one_mul]
private lemma abs_policyStepEval_sub_le {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {s : TwoLevelSpace C} (hκ : twoLevelTotalRate C s.1 ≠ 0)
    (V W : TwoLevelSpace C → ℝ) (act : TwoLevelAction) :
    |policyStepEval C V s act - policyStepEval C W s act| ≤ ‖V - W‖ := by
  have hle : ∀ (A B : TwoLevelSpace C → ℝ), A ≤ B + Function.const _ ‖A - B‖ := fun A B x ↦ by
    have hn : |A x - B x| ≤ ‖A - B‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (A - B) x
    rw [Pi.add_apply, Function.const_apply]; linarith [le_abs_self (A x - B x)]
  have hup := policyStepEval_mono hC (hle V W) s act
  have hlo := policyStepEval_mono hC (hle W V) s act
  rw [policyStepEval_add_const hκ] at hup hlo; rw [norm_sub_rev W V] at hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma abs_discStepMin_sub_le {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {s : TwoLevelSpace C} (hκ : twoLevelTotalRate C s.1 ≠ 0) (V W : TwoLevelSpace C → ℝ) :
    |discStepMin C V s - discStepMin C W s| ≤ ‖V - W‖ := by
  have hle : ∀ (A B : TwoLevelSpace C → ℝ), discStepMin C A s - ‖A - B‖ ≤ discStepMin C B s :=
    fun A B ↦ by
      rw [discStepMin_def, discStepMin_def]
      refine Finset.le_inf' Finset.univ_nonempty _ fun act _ ↦ ?_
      have h1 : Finset.univ.inf' Finset.univ_nonempty
          (fun b : TwoLevelAction ↦ policyStepEval C A s b) ≤ policyStepEval C A s act :=
        Finset.inf'_le _ (Finset.mem_univ act)
      have h2 := (le_abs_self _).trans (abs_policyStepEval_sub_le hC hκ A B act)
      linarith
  have h1 := hle V W; have h2 := hle W V; rw [norm_sub_rev W V] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma norm_rateWeighted_sub_le {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) {F : (TwoLevelSpace C → ℝ) → TwoLevelSpace C → ℝ}
    (hF : ∀ (s : TwoLevelSpace C), twoLevelTotalRate C s.1 ≠ 0 →
      ∀ V W : TwoLevelSpace C → ℝ, |F V s - F W s| ≤ ‖V - W‖) (V W : TwoLevelSpace C → ℝ) :
    ‖(fun s : TwoLevelSpace C ↦
        (twoLevelTotalRate C s.1 / (δ + twoLevelTotalRate C s.1)) * F V s) -
      (fun s : TwoLevelSpace C ↦
        (twoLevelTotalRate C s.1 / (δ + twoLevelTotalRate C s.1)) * F W s)‖ ≤
      discContractionReal C δ * ‖V - W‖ := by
  have hK := discContractionReal_mem_Ico hC hδ
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK.1 (norm_nonneg (V - W)))).mpr fun s ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  by_cases hκ0 : twoLevelTotalRate C s.1 = 0
  · simp [hκ0, mul_nonneg hK.1 (norm_nonneg (V - W))]
  · have hκ := twoLevelTotalRate_nonneg hC s.1
    rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hκ (by linarith))]
    exact mul_le_mul (Finset.le_sup' (fun x : TwoLevelSpace C ↦
      twoLevelTotalRate C x.1 / (δ + twoLevelTotalRate C x.1)) (Finset.mem_univ s))
      (hF s hκ0 V W) (abs_nonneg _) hK.1
/-- Supremum-norm Lipschitz bound for `discBellmanOp C δ`. -/
theorem norm_discBellmanOp_sub_le {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) (V W : TwoLevelSpace C → ℝ) :
    ‖discBellmanOp C δ V - discBellmanOp C δ W‖ ≤ discContractionReal C δ * ‖V - W‖ :=
  norm_rateWeighted_sub_le hC hδ (fun _ hκ U Z ↦ abs_discStepMin_sub_le hC hκ U Z) V W
/-- Supremum-norm Lipschitz bound for `discPolicyBellmanOp C δ π`. -/
theorem norm_discPolicyBellmanOp_sub_le {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) (π : TwoLevelStationaryPolicy C) (V W : TwoLevelSpace C → ℝ) :
    ‖discPolicyBellmanOp C δ π V - discPolicyBellmanOp C δ π W‖ ≤
      discContractionReal C δ * ‖V - W‖ :=
  norm_rateWeighted_sub_le hC hδ (fun s hκ U Z ↦ abs_policyStepEval_sub_le hC hκ U Z (π s)) V W
/-- Under `HasNonnegParams` and `0 < δ`, `discBellmanOp C δ` is a strict Banach contraction. -/
theorem contractingWith_discBellmanOp {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) :
    ContractingWith (discContractionFactor hC hδ) (discBellmanOp C δ) :=
  ⟨Subtype.mk_lt_mk.mpr (discContractionReal_mem_Ico hC hδ).2,
    LipschitzWith.of_dist_le_mul fun V W ↦ by
      change dist (discBellmanOp C δ V) (discBellmanOp C δ W) ≤ discContractionReal C δ * dist V W
      simpa only [dist_eq_norm] using norm_discBellmanOp_sub_le hC hδ V W⟩
/-- Under `HasNonnegParams` and `0 < δ`, `discPolicyBellmanOp C δ π` is a Banach contraction. -/
theorem contractingWith_discPolicyBellmanOp {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) (π : TwoLevelStationaryPolicy C) :
    ContractingWith (discContractionFactor hC hδ) (discPolicyBellmanOp C δ π) :=
  ⟨Subtype.mk_lt_mk.mpr (discContractionReal_mem_Ico hC hδ).2,
    LipschitzWith.of_dist_le_mul fun V W ↦ by
      change dist (discPolicyBellmanOp C δ π V) (discPolicyBellmanOp C δ π W) ≤
        discContractionReal C δ * dist V W
      simpa only [dist_eq_norm] using norm_discPolicyBellmanOp_sub_le hC hδ π V W⟩
/-- Unique infinite-horizon optimal discounted value function `V* : TwoLevelSpace C → ℝ`. -/
noncomputable def discOptVal {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) : TwoLevelSpace C → ℝ :=
  (contractingWith_discBellmanOp hC hδ).fixedPoint (discBellmanOp C δ)
/-- Definitional expansion of `discOptVal`. -/
theorem discOptVal_def {C : TwoLevelCallCentre} (hC : HasNonnegParams C) {δ : ℝ} (hδ : 0 < δ) :
    discOptVal hC hδ =
      (contractingWith_discBellmanOp hC hδ).fixedPoint (discBellmanOp C δ) := by rfl
/-- Fixed-point Bellman optimality equation `discBellmanOp C δ (discOptVal hC hδ) = discOptVal`. -/
@[simp, grind =] theorem discBellmanOp_discOptVal {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) : discBellmanOp C δ (discOptVal hC hδ) = discOptVal hC hδ :=
  (contractingWith_discBellmanOp hC hδ).fixedPoint_isFixedPt
/-- Uniqueness of the discounted Bellman fixed point. -/
theorem eq_discOptVal_of_fixedPoint {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) {V : TwoLevelSpace C → ℝ} (hV : discBellmanOp C δ V = V) :
    V = discOptVal hC hδ :=
  (contractingWith_discBellmanOp hC hδ).fixedPoint_unique hV
/-- Unique infinite-horizon discounted value function of stationary policy `π`. -/
noncomputable def stationaryPolicyVal {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) (π : TwoLevelStationaryPolicy C) : TwoLevelSpace C → ℝ :=
  (contractingWith_discPolicyBellmanOp hC hδ π).fixedPoint (discPolicyBellmanOp C δ π)
@[simp, grind =] theorem discPolicyBellmanOp_stationaryPolicyVal {C : TwoLevelCallCentre}
    (hC : HasNonnegParams C) {δ : ℝ} (hδ : 0 < δ) (π : TwoLevelStationaryPolicy C) :
    discPolicyBellmanOp C δ π (stationaryPolicyVal hC hδ π) = stationaryPolicyVal hC hδ π :=
  (contractingWith_discPolicyBellmanOp hC hδ π).fixedPoint_isFixedPt
private lemma discBellmanOp_mono {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) : Monotone (discBellmanOp C δ) := fun _ _ hVW s ↦ by
  rw [discBellmanOp_apply, discBellmanOp_apply]
  have hκ := twoLevelTotalRate_nonneg hC s.1
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hκ (by linarith))
  rw [discStepMin_def, discStepMin_def]
  exact Finset.le_inf' Finset.univ_nonempty _ fun act _ ↦
    (Finset.inf'_le _ (Finset.mem_univ act)).trans (policyStepEval_mono hC hVW s act)
/-- Stationary optimality lower bound: `discOptVal ≤ stationaryPolicyVal` for every `π`. -/
theorem discOptVal_le_stationaryPolicyVal {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) (π : TwoLevelStationaryPolicy C) :
    discOptVal hC hδ ≤ stationaryPolicyVal hC hδ π := by
  have hstep : discBellmanOp C δ (stationaryPolicyVal hC hδ π) ≤
      stationaryPolicyVal hC hδ π := fun s ↦ by
    have hfp := congrFun (discPolicyBellmanOp_stationaryPolicyVal hC hδ π) s
    rw [discBellmanOp_apply, ← hfp, discPolicyBellmanOp_apply]
    have hκ := twoLevelTotalRate_nonneg hC s.1
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ (π s)))
      (div_nonneg hκ (by linarith))
  have hiter : ∀ n : ℕ, (discBellmanOp C δ)^[n] (stationaryPolicyVal hC hδ π) ≤
      stationaryPolicyVal hC hδ π := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']; exact (discBellmanOp_mono hC hδ ih).trans hstep
  exact fun s ↦ le_of_tendsto' ((continuous_apply s).tendsto _ |>.comp
    ((contractingWith_discBellmanOp hC hδ).tendsto_iterate_fixedPoint _)) fun n ↦ hiter n s
/-- Existence of an optimal deterministic stationary policy attaining `discOptVal` everywhere. -/
theorem exists_stationaryPolicy_eq_discOptVal {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ π : TwoLevelStationaryPolicy C, stationaryPolicyVal hC hδ π = discOptVal hC hδ := by
  have hchoice : ∀ s : TwoLevelSpace C, ∃ act : TwoLevelAction,
      policyStepEval C (discOptVal hC hδ) s act = discStepMin C (discOptVal hC hδ) s := fun s ↦ by
    obtain ⟨act, -, hact⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun b : TwoLevelAction ↦ policyStepEval C (discOptVal hC hδ) s b)
    exact ⟨act, hact.symm⟩
  let π : TwoLevelStationaryPolicy C := fun s ↦ Classical.choose (hchoice s)
  refine ⟨π, ((contractingWith_discPolicyBellmanOp hC hδ π).fixedPoint_unique ?_).symm⟩
  ext s; rw [discPolicyBellmanOp_apply, Classical.choose_spec (hchoice s), ← discBellmanOp_apply,
    discBellmanOp_discOptVal]
/-- Single step of damped value iteration: `V ↦ α • V + (1 - α) • discBellmanOp C δ V`. -/
noncomputable def dampedBellmanStep (C : TwoLevelCallCentre) (δ α : ℝ)
    (V : TwoLevelSpace C → ℝ) : TwoLevelSpace C → ℝ := α • V + (1 - α) • discBellmanOp C δ V
/-- Definitional expansion of `dampedBellmanStep`. -/
theorem dampedBellmanStep_def (C : TwoLevelCallCentre) (δ α : ℝ) (V : TwoLevelSpace C → ℝ) :
    dampedBellmanStep C δ α V = α • V + (1 - α) • discBellmanOp C δ V := by rfl
@[simp, grind =] theorem dampedBellmanStep_apply (C : TwoLevelCallCentre) (δ α : ℝ)
    (V : TwoLevelSpace C → ℝ) (s : TwoLevelSpace C) :
    dampedBellmanStep C δ α V s = α * V s + (1 - α) * discBellmanOp C δ V s := by rfl
/-- Damped value iteration sequence `V_{k+1} = α • V_k + (1 - α) • discBellmanOp C δ V_k`. -/
noncomputable def dampedBellmanIter (C : TwoLevelCallCentre) (δ α : ℝ)
    (V₀ : TwoLevelSpace C → ℝ) : ℕ → TwoLevelSpace C → ℝ
  | 0 => V₀
  | k + 1 => dampedBellmanStep C δ α (dampedBellmanIter C δ α V₀ k)
@[simp, grind =] theorem dampedBellmanIter_zero (C : TwoLevelCallCentre) (δ α : ℝ)
    (V₀ : TwoLevelSpace C → ℝ) : dampedBellmanIter C δ α V₀ 0 = V₀ := by rfl
@[simp, grind =] theorem dampedBellmanIter_succ (C : TwoLevelCallCentre) (δ α : ℝ)
    (V₀ : TwoLevelSpace C → ℝ) (k : ℕ) :
    dampedBellmanIter C δ α V₀ (k + 1) =
      α • dampedBellmanIter C δ α V₀ k +
        (1 - α) • discBellmanOp C δ (dampedBellmanIter C δ α V₀ k) := by rfl
/-- Identification of `dampedBellmanIter` with function iterates of `dampedBellmanStep`. -/
theorem dampedBellmanIter_eq_iterate (C : TwoLevelCallCentre) (δ α : ℝ)
    (V₀ : TwoLevelSpace C → ℝ) (k : ℕ) :
    dampedBellmanIter C δ α V₀ k = (dampedBellmanStep C δ α)^[k] V₀ := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ← ih]; rfl
/-- Exact damped value-iteration update at `state51120 = (5, 1, 1, 2, 0)`. -/
theorem dampedBellmanIter_succ_state51120 (δ α : ℝ)
    (V₀ : TwoLevelSpace table2CallCentre → ℝ) (k : ℕ) :
    let V := dampedBellmanIter table2CallCentre δ α V₀ k
    dampedBellmanIter table2CallCentre δ α V₀ (k + 1) state51120 = α * V state51120 + (1 - α) *
      ((twoLevelTotalRate table2CallCentre state51120.1 /
          (δ + twoLevelTotalRate table2CallCentre state51120.1)) *
        (probArr1 table2CallCentre state51120.1 * min (V state52120) (V state51220) +
          probArr2 table2CallCentre state51120.1 * V state51130 +
          probSrv1 table2CallCentre state51120.1 * V state51020 +
          min (probSrv1' table2CallCentre state51120.1 * V state51020 +
                probSrv2 table2CallCentre state51120.1 * V state52010)
              (probSrv1' table2CallCentre state51120.1 * V state50120 +
                probSrv2 table2CallCentre state51120.1 * V state51110) +
          probAb1 table2CallCentre state51120.1 * (V state51020 + table2CallCentre.γ₁))) := by
  rw [dampedBellmanIter_succ, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, discBellmanOp_state51120]
/-- Contraction factor `α + (1 - α) * K < 1` for `dampedBellmanStep` when `α ∈ [0, 1)`. -/
noncomputable def dampedContractionFactor {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ α : ℝ} (hδ : 0 < δ) (hα : α ∈ Set.Ico (0 : ℝ) 1) : ℝ≥0 :=
  ⟨α + (1 - α) * discContractionReal C δ,
    add_nonneg hα.1 (mul_nonneg (sub_nonneg.mpr hα.2.le) (discContractionReal_mem_Ico hC hδ).1)⟩
/-- For every `α ∈ [0, 1)` and `0 < δ`, `dampedBellmanStep C δ α` is a Banach contraction. -/
theorem contractingWith_dampedBellmanStep {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ α : ℝ} (hδ : 0 < δ) (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ContractingWith (dampedContractionFactor hC hδ hα) (dampedBellmanStep C δ α) := by
  have hK := discContractionReal_mem_Ico hC hδ
  refine ⟨Subtype.mk_lt_mk.mpr (by linarith [mul_pos (sub_pos.mpr hα.2) (sub_pos.mpr hK.2)]),
    LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (dampedBellmanStep C δ α V) (dampedBellmanStep C δ α W) ≤
    (α + (1 - α) * discContractionReal C δ) * dist V W
  simp only [dist_eq_norm]
  rw [show dampedBellmanStep C δ α V - dampedBellmanStep C δ α W =
      α • (V - W) + (1 - α) • (discBellmanOp C δ V - discBellmanOp C δ W) by
    ext s; simp [dampedBellmanStep_apply]; ring]
  calc ‖α • (V - W) + (1 - α) • (discBellmanOp C δ V - discBellmanOp C δ W)‖
      ≤ ‖α • (V - W)‖ + ‖(1 - α) • (discBellmanOp C δ V - discBellmanOp C δ W)‖ := norm_add_le _ _
    _ = α * ‖V - W‖ + (1 - α) * ‖discBellmanOp C δ V - discBellmanOp C δ W‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hα.1,
        Real.norm_of_nonneg (sub_nonneg.mpr hα.2.le)]
    _ ≤ α * ‖V - W‖ + (1 - α) * (discContractionReal C δ * ‖V - W‖) := add_le_add_right
      (mul_le_mul_of_nonneg_left (norm_discBellmanOp_sub_le hC hδ V W) (sub_nonneg.mpr hα.2.le)) _
    _ = (α + (1 - α) * discContractionReal C δ) * ‖V - W‖ := by ring
/-- Global convergence of damped value iteration: for every step size `α ∈ [0, 1)`, `0 < δ`, and
arbitrary initial vector `V₀`, `dampedBellmanIter C δ α V₀` converges to `discOptVal hC hδ`. -/
theorem tendsto_dampedBellmanIter {C : TwoLevelCallCentre} (hC : HasNonnegParams C)
    {δ α : ℝ} (hδ : 0 < δ) (hα : α ∈ Set.Ico (0 : ℝ) 1) (V₀ : TwoLevelSpace C → ℝ) :
    Tendsto (dampedBellmanIter C δ α V₀) atTop (𝓝 (discOptVal hC hδ)) := by
  have hcontr := contractingWith_dampedBellmanStep hC hδ hα
  have hfp : dampedBellmanStep C δ α (discOptVal hC hδ) = discOptVal hC hδ := by
    ext s; rw [dampedBellmanStep_apply, discBellmanOp_discOptVal]; ring
  rw [← (hcontr.fixedPoint_unique hfp).symm]
  simpa only [← dampedBellmanIter_eq_iterate] using hcontr.tendsto_iterate_fixedPoint V₀
/-- Sharpness at the upper endpoint `α = 1`: damped value iteration stalls identically at `V₀`. -/
@[simp, grind =] theorem dampedBellmanIter_one_eq (C : TwoLevelCallCentre) (δ : ℝ)
    (V₀ : TwoLevelSpace C → ℝ) (k : ℕ) : dampedBellmanIter C δ 1 V₀ k = V₀ := by
  induction k with | zero => rfl | succ k ih => simp [dampedBellmanIter_succ, ih]

/-! ### 5. Hierarchical $\nu$-level reservation policies -/
/-- General $\nu$-level hierarchical reservation policy parameterized by `capacities : Fin ν → ℕ`
and `thresholds : Fin ν → ℕ` with `Θ₀ = 0` and `Θ_i ≤ k_i` for every level `i`. -/
@[ext] structure ReservationPolicy (ν : ℕ) where
  /-- Agent pool capacity $k_i$ at each level $i$. -/ capacities : Fin ν → ℕ
  /-- Number of reserved agents $\Theta_i$ at each level $i$. -/ thresholds : Fin ν → ℕ
  /-- Level 0 carries zero reservation. -/ threshold_zero : ∀ h : 0 < ν, thresholds ⟨0, h⟩ = 0
  /-- Thresholds never exceed pool capacities. -/ thresholds_le : ∀ i, thresholds i ≤ capacities i
/-- Zero-reservation hierarchical policy ($\Theta_i = 0$ for all levels). -/
def zeroReservationPolicy (ν : ℕ) (capacities : Fin ν → ℕ) : ReservationPolicy ν :=
  ⟨capacities, fun _ ↦ 0, fun _ ↦ rfl, fun _ ↦ Nat.zero_le _⟩
@[simp, grind =] theorem zeroReservationPolicy_thresholds (ν : ℕ) (capacities : Fin ν → ℕ)
    (i : Fin ν) : (zeroReservationPolicy ν capacities).thresholds i = 0 := by rfl
/-- Complete-reservation hierarchical policy ($\Theta_i = k_i$ for all higher levels $i > 0$). -/
def completeReservationPolicy (ν : ℕ) (capacities : Fin ν → ℕ) : ReservationPolicy ν :=
  ⟨capacities, fun i ↦ if i.1 = 0 then 0 else capacities i,
    fun _ ↦ by simp, fun i ↦ by split_ifs <;> omega⟩
/-- Threshold evaluation of `completeReservationPolicy` at higher levels `0 < i.1`. -/
theorem completeReservationPolicy_thresholds_of_pos {ν : ℕ} (capacities : Fin ν → ℕ)
    {i : Fin ν} (hi : 0 < i.1) :
    (completeReservationPolicy ν capacities).thresholds i = capacities i := by
  change (if i.1 = 0 then 0 else capacities i) = capacities i
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hi)]
/-- Routing outcome of an arriving caller under a hierarchical reservation policy. -/
inductive ReservationArrivalOutcome
  | assignSameLevel | assignHigherLevel | sendToQueue deriving DecidableEq, Repr
/-- Allocation outcome when a level `i` agent completes service under a reservation policy. -/
inductive ReservationCompletionOutcome
  | serveSameLevel | serveLowerLevel | stayIdle deriving DecidableEq, Repr

namespace ReservationPolicy
/-- Arrival routing rule for an incoming caller of level `i : Fin ν`, given current unoccupied
agent counts `avail` and waiting queue lengths `queue`. -/
def assignArrival {ν : ℕ} (P : ReservationPolicy ν) (avail queue : Fin ν → ℕ) (i : Fin ν) :
    ReservationArrivalOutcome :=
  if 0 < avail i then .assignSameLevel
  else if h : i.1 + 1 < ν then
    if queue ⟨i.1 + 1, h⟩ = 0 ∧ P.thresholds ⟨i.1 + 1, h⟩ < avail ⟨i.1 + 1, h⟩ then
      .assignHigherLevel
    else .sendToQueue
  else .sendToQueue
/-- Definitional expansion of `ReservationPolicy.assignArrival`. -/
theorem assignArrival_def {ν : ℕ} (P : ReservationPolicy ν) (avail queue : Fin ν → ℕ)
    (i : Fin ν) :
    P.assignArrival avail queue i =
      if 0 < avail i then .assignSameLevel
      else if h : i.1 + 1 < ν then
        if queue ⟨i.1 + 1, h⟩ = 0 ∧ P.thresholds ⟨i.1 + 1, h⟩ < avail ⟨i.1 + 1, h⟩ then
          .assignHigherLevel
        else .sendToQueue
      else .sendToQueue := by rfl
/-- Service-completion rule when an agent at level `i : Fin ν` becomes free, given available agent
counts `availIncl` (including the newly freed agent) and waiting queue lengths `queue`. -/
def assignCompletion {ν : ℕ} (P : ReservationPolicy ν) (availIncl queue : Fin ν → ℕ) (i : Fin ν) :
    ReservationCompletionOutcome :=
  if 0 < queue i then .serveSameLevel
  else if h : 0 < i.1 then
    if 0 < queue ⟨i.1 - 1, by omega⟩ ∧ P.thresholds i < availIncl i then .serveLowerLevel
    else .stayIdle
  else .stayIdle
/-- Definitional expansion of `ReservationPolicy.assignCompletion`. -/
theorem assignCompletion_def {ν : ℕ} (P : ReservationPolicy ν) (availIncl queue : Fin ν → ℕ)
    (i : Fin ν) :
    P.assignCompletion availIncl queue i =
      if 0 < queue i then .serveSameLevel
      else if h : 0 < i.1 then
        if 0 < queue ⟨i.1 - 1, by omega⟩ ∧ P.thresholds i < availIncl i then .serveLowerLevel
        else .stayIdle
      else .stayIdle := by rfl
/-- Non-strict threshold arrival routing rule (`P.thresholds ≤ avail`) corresponding to the
verbal "at least $\Theta_i$ available" phrasing. -/
def assignArrivalLiteralAtLeast {ν : ℕ} (P : ReservationPolicy ν) (avail queue : Fin ν → ℕ)
    (i : Fin ν) : ReservationArrivalOutcome :=
  if 0 < avail i then .assignSameLevel
  else if h : i.1 + 1 < ν then
    if 0 < avail ⟨i.1 + 1, h⟩ ∧ queue ⟨i.1 + 1, h⟩ = 0 ∧
        P.thresholds ⟨i.1 + 1, h⟩ ≤ avail ⟨i.1 + 1, h⟩ then .assignHigherLevel
    else .sendToQueue
  else .sendToQueue
end ReservationPolicy
/-- Two-level `ReservationPolicy 2` instance with level 2 threshold `Θ₂ ≤ C.k₂`. -/
def twoLevelReservationRule (C : TwoLevelCallCentre) (Θ₂ : ℕ) (hΘ : Θ₂ ≤ C.k₂) :
    ReservationPolicy 2 :=
  ⟨![C.k₁, C.k₂], ![0, Θ₂], fun _ ↦ rfl, fun i ↦ by fin_cases i <;> simp [hΘ]⟩
/-- Concrete `TwoLevelStationaryPolicy C` induced by the two-level reservation threshold
`Θ₂ ≤ C.k₂`. -/
def twoLevelReservationPolicy (C : TwoLevelCallCentre) (Θ₂ : ℕ) (hΘ : Θ₂ ≤ C.k₂) :
    TwoLevelStationaryPolicy C := fun s ↦
  let P := twoLevelReservationRule C Θ₂ hΘ
  let avail : Fin 2 → ℕ := ![availLevel1 C s.1, availLevel2 C s.1]
  let availIncl : Fin 2 → ℕ := ![availLevel1 C s.1, availLevel2 C s.1 + 1]
  let queue : Fin 2 → ℕ := ![s.1.aq, s.1.bq]
  ⟨match P.assignArrival avail queue 0 with | .assignHigherLevel => .toLevel2 | _ => .toQueue,
    .toLevel2,
    match P.assignCompletion availIncl queue 1 with
      | .stayIdle => .leaveUnoccupied | _ => .serveWaiting,
    .serveLevel2⟩
/-- Action evaluation formula for `twoLevelReservationPolicy` at state `s`. -/
theorem twoLevelReservationPolicy_apply (C : TwoLevelCallCentre) (Θ₂ : ℕ) (hΘ : Θ₂ ≤ C.k₂)
    (s : TwoLevelSpace C) :
    twoLevelReservationPolicy C Θ₂ hΘ s =
      { arr1 := if availLevel1 C s.1 = 0 ∧ s.1.bq = 0 ∧ Θ₂ < availLevel2 C s.1 then
            .toLevel2 else .toQueue
        arr2 := .toLevel2
        srv2Single := if 0 < s.1.bq ∨ (0 < s.1.aq ∧ Θ₂ < availLevel2 C s.1 + 1) then
            .serveWaiting else .leaveUnoccupied
        srv2Both := .serveLevel2 } := by
  ext
  · by_cases h1 : 0 < availLevel1 C s.1
    · have hne : availLevel1 C s.1 ≠ 0 := Nat.ne_of_gt h1
      change (match (if 0 < availLevel1 C s.1 then ReservationArrivalOutcome.assignSameLevel
        else if s.1.bq = 0 ∧ Θ₂ < availLevel2 C s.1 then .assignHigherLevel else .sendToQueue) with
        | .assignHigherLevel => ArrRoute.toLevel2 | _ => .toQueue) = _
      simp only [h1, ↓reduceIte, hne, false_and]
    · have h0 : availLevel1 C s.1 = 0 := Nat.eq_zero_of_not_pos h1
      change (match (if 0 < availLevel1 C s.1 then ReservationArrivalOutcome.assignSameLevel
        else if s.1.bq = 0 ∧ Θ₂ < availLevel2 C s.1 then .assignHigherLevel else .sendToQueue) with
        | .assignHigherLevel => ArrRoute.toLevel2 | _ => .toQueue) = _
      simp only [h0, Nat.not_lt_zero, ↓reduceIte, true_and]; split_ifs <;> rfl
  · rfl
  · by_cases hbq : 0 < s.1.bq <;>
      change (match (if 0 < s.1.bq then ReservationCompletionOutcome.serveSameLevel
        else if 0 < s.1.aq ∧ Θ₂ < availLevel2 C s.1 + 1 then .serveLowerLevel else .stayIdle) with
        | .stayIdle => SingleQueueSrv2Action.leaveUnoccupied | _ => .serveWaiting) = _
    · simp [hbq]
    · simp only [hbq, ↓reduceIte, false_or]; split_ifs <;> rfl
  · rfl
/-- Stationary policy induced by the non-strict (`Θ₂ ≤ avail`) verbal reservation wording. -/
def twoLevelLiteralAtLeastPolicy (C : TwoLevelCallCentre) (Θ₂ : ℕ) (hΘ : Θ₂ ≤ C.k₂) :
    TwoLevelStationaryPolicy C := fun s ↦
  let P := twoLevelReservationRule C Θ₂ hΘ
  let avail : Fin 2 → ℕ := ![availLevel1 C s.1, availLevel2 C s.1]
  let queue : Fin 2 → ℕ := ![s.1.aq, s.1.bq]
  ⟨match P.assignArrivalLiteralAtLeast avail queue 0 with
      | .assignHigherLevel => .toLevel2 | _ => .toQueue,
    .toLevel2,
    if 0 < s.1.bq ∨ (0 < s.1.aq ∧ Θ₂ ≤ availLevel2 C s.1 + 1) then
      .serveWaiting else .leaveUnoccupied,
    .serveLevel2⟩
/-- Admissible state `(5, 0, 0, 0, 0)` on `table2CallCentre` (all 5 level 2 agents idle). -/
def state50000 : TwoLevelSpace table2CallCentre := ⟨⟨5, 0, 0, 0, 0⟩, mem_table2⟩
/-- Admissible state `(5, 0, 0, 4, 0)` on `table2CallCentre` (1 level 2 agent idle). -/
def state50040 : TwoLevelSpace table2CallCentre := ⟨⟨5, 0, 0, 4, 0⟩, mem_table2⟩

/-- Comparison between strict (`avail > Θ₂`) and non-strict (`avail ≥ Θ₂`) level-2 reservation on
`table2CallCentre` (`k₁ = k₂ = 5`): at complete reservation `Θ₂ = 5` and `state50000`, non-strict
routing assigns an arriving level 1 caller to level 2 (`a₂' = 1 > 0 = k₂ - Θ₂`) whereas
`twoLevelReservationPolicy` queues it (`a₂' = 0, aq' = 1`); moreover, non-strict routing makes
`Θ₂ = 0` and `Θ₂ = 1` coincide whenever `1 ≤ availLevel2`, whereas `twoLevelReservationPolicy`
separates them at `state50040`. -/
theorem literalAtLeastReservation_discrepancy :
    let h5 : 5 ≤ table2CallCentre.k₂ := by simp [table2CallCentre_def]
    let h0 : 0 ≤ table2CallCentre.k₂ := Nat.zero_le _
    let h1 : 1 ≤ table2CallCentre.k₂ := by simp [table2CallCentre_def]
    ((stepArr1 table2CallCentre state50000
        (twoLevelLiteralAtLeastPolicy table2CallCentre 5 h5 state50000).arr1).1.a₂ = 1 ∧
      (stepArr1 table2CallCentre state50000
        (twoLevelReservationPolicy table2CallCentre 5 h5 state50000).arr1).1.a₂ = 0 ∧
      (stepArr1 table2CallCentre state50000
        (twoLevelReservationPolicy table2CallCentre 5 h5 state50000).arr1).1.aq = 1) ∧
    ((∀ s : TwoLevelSpace table2CallCentre, 1 ≤ availLevel2 table2CallCentre s.1 →
        (twoLevelLiteralAtLeastPolicy table2CallCentre 0 h0 s).arr1 =
          (twoLevelLiteralAtLeastPolicy table2CallCentre 1 h1 s).arr1) ∧
      (stepArr1 table2CallCentre state50040
        (twoLevelReservationPolicy table2CallCentre 0 h0 state50040).arr1).1 = ⟨5, 1, 0, 4, 0⟩ ∧
      (stepArr1 table2CallCentre state50040
        (twoLevelReservationPolicy table2CallCentre 1 h1 state50040).arr1).1 =
          ⟨5, 0, 1, 4, 0⟩) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp [state50000, twoLevelLiteralAtLeastPolicy,
      ReservationPolicy.assignArrivalLiteralAtLeast, twoLevelReservationRule, table2CallCentre_def]
  · simp [state50000, twoLevelReservationPolicy_apply, table2CallCentre_def]
  · simp [state50000, twoLevelReservationPolicy_apply, table2CallCentre_def]
  · intro s hs; simp only [availLevel2_apply] at hs
    simp only [twoLevelLiteralAtLeastPolicy, ReservationPolicy.assignArrivalLiteralAtLeast,
      twoLevelReservationRule, availLevel1_apply, availLevel2_apply]
    dsimp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.zero_add]
    split_ifs <;> simp_all
  · simp [state50040, twoLevelReservationPolicy_apply, table2CallCentre_def]
  · simp [state50040, twoLevelReservationPolicy_apply, table2CallCentre_def]

end Papers.arxiv_2403_16399
