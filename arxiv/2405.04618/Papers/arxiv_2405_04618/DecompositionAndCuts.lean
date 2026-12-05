module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Powell, Ann Melissa Campbell, Mojtaba
   Hosseini, "Underground Freight Transportation for Package Delivery in Urban Environments",
   arXiv:2405.04618, https://arxiv.org/abs/2405.04618. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04618.Defs
public import Papers.arxiv_2405_04618.ForestStructure
public import PaperLib.Combinatorics.Digraph.OutForest

import PaperLib.Combinatorics.Digraph.Components
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Model Decomposition and Feasibility Cuts for $n_d$-UFT (Section 3.1--3.2.1)

Formalizes Section 3.1 and Section 3.2.1 (`\label{feas}`,
`template.tex:272--314`) of Sarah Powell, Ann Melissa Campbell, and Mojtaba Hosseini,
*Underground Freight Transportation for Package Delivery in Urban Environments*
(`arXiv:2405.04618`). Valid inequalities (`\label{Prop:inequality}`, Eq. (16)--(20),
$n_d$-component forest characterization, and errata counterexamples) reside in
`Papers.arxiv_2405_04618.ValidInequalities`.

## Main declarations

- `Papers.arxiv_2405_04618.MPSolution`, `Papers.arxiv_2405_04618.MPSolution.withFlow`,
  `Papers.arxiv_2405_04618.UFTSolution.toMPSolution`: Master Program binary-variable projection
  omitting multicommodity flow variables.
- `Papers.arxiv_2405_04618.UFTInstance.mpObjective`,
  `Papers.arxiv_2405_04618.UFTInstance.TailActivation`,
  `Papers.arxiv_2405_04618.UFTInstance.ArcNodeCount`,
  `Papers.arxiv_2405_04618.UFTInstance.IsMPFeasible`: Master Program objective and constraints
  \eqref{eq:mp-obj}--\eqref{eq:mp-8}, \eqref{eq:mp-6}, and \eqref{eq:mp-forest-nodes-arcs}.
- `Papers.arxiv_2405_04618.UFTInstance.SatisfiesCapacityCuts`,
  `Papers.arxiv_2405_04618.UFTInstance.SatisfiesRepairedCapacityCuts`,
  `Papers.arxiv_2405_04618.UFTInstance.SatisfiesConnectivityCuts`,
  `Papers.arxiv_2405_04618.UFTInstance.IsMPCutFeasible`,
  `Papers.arxiv_2405_04618.UFTInstance.IsMPCutOptimal`,
  `Papers.arxiv_2405_04618.UFTInstance.IsMPRepairedCutFeasible`,
  `Papers.arxiv_2405_04618.UFTInstance.IsMPRepairedCutOptimal`: literal Eq. (14) and repaired
  capacity feasibility cuts, connectivity cuts \eqref{eq:cut-connectivity}, and cut-augmented
  Master Program feasibility/optimality.
- `Papers.arxiv_2405_04618.UFTInstance.isMPRepairedCutFeasible_iff_exists_isFeasible`,
  `Papers.arxiv_2405_04618.UFTInstance.isMPRepairedCutOptimal_iff_exists_isOptimal`,
  `Papers.arxiv_2405_04618.UFTInstance.isMPCutFeasible_iff_exists_isFeasible`,
  `Papers.arxiv_2405_04618.UFTInstance.isMPCutOptimal_iff_exists_isOptimal`: bidirectional
  equivalences between the full $n_d$-UFT MIP and both the repaired and literal cut-augmented
  Master Programs.

## Source correspondence

- `template.tex` Section 3.1 and
  Section 3.2.1 (`\label{feas}`, Eq. \eqref{eq:mp-obj}--\eqref{eq:cut-connectivity}).

## Formalization Notes

Literal Eq. (14) (`\eqref{eq:cut-capacity}`, `template.tex:306`) is unsatisfiable on feasible
instances when `I.maxLoad < 0` (`Mhat = ∅`) or when any unserved microhub satisfies
`I.maxLoad < I.demand i` (`Mhat = {i}` yields `0 ≤ -1`); both Eq. (14) and Eq. (16) also rely on
Table 1's nonnegative demand interpretation `0 ≤ I.demand i`. The literal equivalences require
`0 ≤ I.maxLoad` and `0 ≤ I.demand i ≤ I.maxLoad`, while `SatisfiesRepairedCapacityCuts` removes the
singleton restriction `I.demand i ≤ I.maxLoad`. Concrete counterexamples are proved in
`Papers.arxiv_2405_04618.ValidInequalities` and documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_04618

open Finset

section MasterProgram

/-- Master Program (MP) decision variables `(y, x)` for the $n_d$-UFT decomposition, omitting
continuous flow variables (`\label{sec:decomp}`, Eq. (11)--(13)). -/
structure MPSolution (M H : Type*) where
  /-- Node selection indicator $y_i \in \{0, 1\}$ for $i \in \mathcal{M} \cup \mathcal{H}$. -/
  y : Node M H → ℝ
  /-- Arc selection indicator $x_{ij} \in \{0, 1\}$ for $(i, j) \in \mathcal{A}'$. -/
  x : Node M H × Node M H → ℝ

/-- Equip a Master Program solution `(y, x)` with flow variables `f` to obtain a `UFTSolution`. -/
def MPSolution.withFlow {M H : Type*} (m : MPSolution M H)
    (f : M → Node M H × Node M H → ℝ) : UFTSolution M H := ⟨m.y, m.x, f⟩

/-- Definitional unfolding of `MPSolution.withFlow`. -/
lemma MPSolution.withFlow_def {M H : Type*} (m : MPSolution M H)
    (f : M → Node M H × Node M H → ℝ) : m.withFlow f = ⟨m.y, m.x, f⟩ := by
  unfold MPSolution.withFlow; rfl

/-- Node-selection projection of `MPSolution.withFlow`. -/
@[simp]
lemma MPSolution.withFlow_y {M H : Type*} (m : MPSolution M H)
    (f : M → Node M H × Node M H → ℝ) : (m.withFlow f).y = m.y := by
  unfold MPSolution.withFlow; rfl

/-- Arc-selection projection of `MPSolution.withFlow`. -/
@[simp]
lemma MPSolution.withFlow_x {M H : Type*} (m : MPSolution M H)
    (f : M → Node M H × Node M H → ℝ) : (m.withFlow f).x = m.x := by
  unfold MPSolution.withFlow; rfl

/-- Flow projection of `MPSolution.withFlow`. -/
@[simp]
lemma MPSolution.withFlow_f {M H : Type*} (m : MPSolution M H)
    (f : M → Node M H × Node M H → ℝ) : (m.withFlow f).f = f := by
  unfold MPSolution.withFlow; rfl

/-- Project a full `UFTSolution` `(y, x, f)` to a Master Program solution `(y, x)`. -/
def UFTSolution.toMPSolution {M H : Type*} (s : UFTSolution M H) : MPSolution M H := ⟨s.y, s.x⟩

/-- Definitional unfolding of `UFTSolution.toMPSolution`. -/
lemma UFTSolution.toMPSolution_def {M H : Type*} (s : UFTSolution M H) :
    s.toMPSolution = ⟨s.y, s.x⟩ := by
  unfold UFTSolution.toMPSolution; rfl

/-- Node-selection projection of `UFTSolution.toMPSolution`. -/
@[simp]
lemma UFTSolution.toMPSolution_y {M H : Type*} (s : UFTSolution M H) :
    s.toMPSolution.y = s.y := by
  unfold UFTSolution.toMPSolution; rfl

/-- Arc-selection projection of `UFTSolution.toMPSolution`. -/
@[simp]
lemma UFTSolution.toMPSolution_x {M H : Type*} (s : UFTSolution M H) :
    s.toMPSolution.x = s.x := by
  unfold UFTSolution.toMPSolution; rfl

/-- Projecting `m.withFlow f` recovers `m`. -/
@[simp]
lemma MPSolution.toMPSolution_withFlow {M H : Type*} (m : MPSolution M H)
    (f : M → Node M H × Node M H → ℝ) : (m.withFlow f).toMPSolution = m := by
  unfold MPSolution.withFlow UFTSolution.toMPSolution; rfl

/-- Equipping `s.toMPSolution` with `s.f` recovers `s`. -/
@[simp]
lemma UFTSolution.withFlow_toMPSolution {M H : Type*} (s : UFTSolution M H) :
    s.toMPSolution.withFlow s.f = s := by
  unfold MPSolution.withFlow UFTSolution.toMPSolution; rfl

namespace UFTInstance

/-- Master Program objective function $\sum_{i \in \mathcal{M}} P_i y_i$ (\eqref{eq:mp-obj}). -/
def mpObjective {M H : Type*} [Fintype M] (I : UFTInstance M H) (m : MPSolution M H) : ℝ :=
  ∑ i : M, I.demand i * m.y (Node.microhub i)

/-- Definitional unfolding of `UFTInstance.mpObjective`. -/
lemma mpObjective_def {M H : Type*} [Fintype M] (I : UFTInstance M H) (m : MPSolution M H) :
    I.mpObjective m = ∑ i : M, I.demand i * m.y (Node.microhub i) := by
  unfold mpObjective; rfl

/-- The Master Program objective on `m` equals the MIP objective on `m.withFlow f`. -/
theorem mpObjective_eq_objective {M H : Type*} [Fintype M] (I : UFTInstance M H)
    (m : MPSolution M H) (f : M → Node M H × Node M H → ℝ) :
    I.mpObjective m = I.objective (m.withFlow f) := by
  rw [mpObjective_def, objective_def]; simp

/-- The Master Program objective on `s.toMPSolution` equals the MIP objective on `s`. -/
theorem mpObjective_toMPSolution {M H : Type*} [Fintype M] (I : UFTInstance M H)
    (s : UFTSolution M H) : I.mpObjective s.toMPSolution = I.objective s := by
  rw [mpObjective_def, objective_def]; simp

/-- Master Program tail-activation constraint Eq. (12) (`\eqref{eq:mp-6}`): for every
candidate arc `e ∈ I.arcs` whose tail is a microhub `u : M`, `m.x e ≤ m.y e.1`. -/
def TailActivation {M H : Type*} (I : UFTInstance M H) (m : MPSolution M H) : Prop :=
  ∀ e ∈ I.arcs, ∀ u : M, e.1 = Node.microhub u → m.x e ≤ m.y e.1

/-- Definitional unfolding of `UFTInstance.TailActivation`. -/
lemma tailActivation_def {M H : Type*} (I : UFTInstance M H) (m : MPSolution M H) :
    I.TailActivation m =
      (∀ e ∈ I.arcs, ∀ u : M, e.1 = Node.microhub u → m.x e ≤ m.y e.1) := by
  unfold TailActivation; rfl

/-- Master Program forest arc-node count constraint Eq. (13) (`\eqref{eq:mp-forest-nodes-arcs}`):
the total number of selected arcs equals the total number of selected nodes minus $n_d$. -/
def ArcNodeCount {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (m : MPSolution M H) : Prop :=
  (∑ e ∈ I.arcs, m.x e) = (∑ i : Node M H, m.y i) - (I.numDepots : ℝ)

/-- Definitional unfolding of `UFTInstance.ArcNodeCount`. -/
lemma arcNodeCount_def {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (m : MPSolution M H) :
    I.ArcNodeCount m =
      ((∑ e ∈ I.arcs, m.x e) = (∑ i : Node M H, m.y i) - (I.numDepots : ℝ)) := by
  unfold ArcNodeCount; rfl

/-- Master Program feasibility (`\label{sec:decomp}`, \eqref{c1}--\eqref{c4},
\eqref{eq:mp-6}--\eqref{eq:mp-8}). -/
def IsMPFeasible {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (m : MPSolution M H) : Prop :=
  I.WithinDistBudget (m.withFlow (fun _ _ ↦ 0)) ∧
  I.DepotOutDegree (m.withFlow (fun _ _ ↦ 0)) ∧
  I.ExactDepotCount (m.withFlow (fun _ _ ↦ 0)) ∧
  I.MicrohubInDegree (m.withFlow (fun _ _ ↦ 0)) ∧
  I.TailActivation m ∧ I.ArcNodeCount m ∧
  BinaryNodeVars (m.withFlow (fun _ _ ↦ 0)) ∧ I.BinaryArcVars (m.withFlow (fun _ _ ↦ 0))

/-- Definitional unfolding of `UFTInstance.IsMPFeasible`. -/
lemma isMPFeasible_def {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (m : MPSolution M H) :
    I.IsMPFeasible m =
      (I.WithinDistBudget (m.withFlow (fun _ _ ↦ 0)) ∧
       I.DepotOutDegree (m.withFlow (fun _ _ ↦ 0)) ∧
       I.ExactDepotCount (m.withFlow (fun _ _ ↦ 0)) ∧
       I.MicrohubInDegree (m.withFlow (fun _ _ ↦ 0)) ∧
       I.TailActivation m ∧ I.ArcNodeCount m ∧ BinaryNodeVars (m.withFlow (fun _ _ ↦ 0)) ∧
       I.BinaryArcVars (m.withFlow (fun _ _ ↦ 0))) := by
  unfold IsMPFeasible; rfl

section MPFeasibleAPI

variable {M H : Type*} [Fintype M] [Fintype H] {I : UFTInstance M H} {m : MPSolution M H}

/-- Every Master Program feasible solution has node variables in `{0, 1}`. -/
lemma IsMPFeasible.y_mem_zero_one (hm : I.IsMPFeasible m) (i : Node M H) :
    m.y i = 0 ∨ m.y i = 1 := by
  rw [isMPFeasible_def, binaryNodeVars_def] at hm; exact hm.2.2.2.2.2.2.1 i

/-- Every Master Program feasible solution has `0 ≤ m.y i`. -/
lemma IsMPFeasible.y_nonneg (hm : I.IsMPFeasible m) (i : Node M H) : 0 ≤ m.y i := by
  rcases hm.y_mem_zero_one i with h0 | h1 <;> linarith

/-- Every Master Program feasible solution has `m.y i ≤ 1`. -/
lemma IsMPFeasible.y_le_one (hm : I.IsMPFeasible m) (i : Node M H) : m.y i ≤ 1 := by
  rcases hm.y_mem_zero_one i with h0 | h1 <;> linarith

/-- Every Master Program feasible solution has candidate arc variables in `{0, 1}`. -/
lemma IsMPFeasible.x_mem_zero_one (hm : I.IsMPFeasible m) {e : Node M H × Node M H}
    (he : e ∈ I.arcs) : m.x e = 0 ∨ m.x e = 1 := by
  rw [isMPFeasible_def, binaryArcVars_def] at hm; exact hm.2.2.2.2.2.2.2 e he

/-- Every Master Program feasible solution has `0 ≤ m.x e` for `e ∈ I.arcs`. -/
lemma IsMPFeasible.x_nonneg (hm : I.IsMPFeasible m) {e : Node M H × Node M H}
    (he : e ∈ I.arcs) : 0 ≤ m.x e := by
  rcases hm.x_mem_zero_one he with h0 | h1 <;> linarith

/-- Every Master Program feasible solution has `m.x e ≤ 1` for `e ∈ I.arcs`. -/
lemma IsMPFeasible.x_le_one (hm : I.IsMPFeasible m) {e : Node M H × Node M H}
    (he : e ∈ I.arcs) : m.x e ≤ 1 := by
  rcases hm.x_mem_zero_one he with h0 | h1 <;> linarith

end MPFeasibleAPI

end UFTInstance

end MasterProgram

section FeasibilityCuts

namespace UFTInstance

/-- Capacity feasibility cuts Eq. (14) (`\eqref{eq:cut-capacity}`): any microhub subset
`Mhat` whose total demand exceeds `I.maxLoad` contains at most `Mhat.card - 2` selected arcs. -/
def SatisfiesCapacityCuts {M H : Type*} (I : UFTInstance M H) (m : MPSolution M H) : Prop := by
  classical
  exact ∀ Mhat : Finset M, I.maxLoad < (∑ i ∈ Mhat, I.demand i) →
    (∑ e ∈ I.arcs with (∃ i ∈ Mhat, e.1 = Node.microhub i) ∧
      (∃ j ∈ Mhat, e.2 = Node.microhub j), m.x e) ≤ (Mhat.card : ℝ) - 2

/-- Definitional unfolding of `UFTInstance.SatisfiesCapacityCuts`. -/
lemma satisfiesCapacityCuts_def {M H : Type*} (I : UFTInstance M H) (m : MPSolution M H) :
    I.SatisfiesCapacityCuts m = by
      classical
      exact ∀ Mhat : Finset M, I.maxLoad < (∑ i ∈ Mhat, I.demand i) →
        (∑ e ∈ I.arcs with (∃ i ∈ Mhat, e.1 = Node.microhub i) ∧
          (∃ j ∈ Mhat, e.2 = Node.microhub j), m.x e) ≤ (Mhat.card : ℝ) - 2 := by
  unfold SatisfiesCapacityCuts; rfl

/-- Repaired capacity feasibility cuts fixing the Case-1 boundary issue of Eq. (14)
(`\eqref{eq:cut-capacity}`) when $P_{\max} < 0$ or some microhub satisfies $P_i > P_{\max}$:
`0 ≤ I.maxLoad`, any oversized microhub `i` (`I.maxLoad < I.demand i`) must remain closed
(`m.y (Node.microhub i) = 0`), and every microhub subset `Mhat` with `2 ≤ Mhat.card` whose total
demand exceeds `I.maxLoad` contains at most `Mhat.card - 2` selected arcs. -/
def SatisfiesRepairedCapacityCuts {M H : Type*} (I : UFTInstance M H)
    (m : MPSolution M H) : Prop := by
  classical
  exact 0 ≤ I.maxLoad ∧
    (∀ i : M, I.maxLoad < I.demand i → m.y (Node.microhub i) = 0) ∧
    ∀ Mhat : Finset M, 2 ≤ Mhat.card → I.maxLoad < (∑ i ∈ Mhat, I.demand i) →
      (∑ e ∈ I.arcs with (∃ i ∈ Mhat, e.1 = Node.microhub i) ∧
        (∃ j ∈ Mhat, e.2 = Node.microhub j), m.x e) ≤ (Mhat.card : ℝ) - 2

/-- Definitional unfolding of `UFTInstance.SatisfiesRepairedCapacityCuts`. -/
lemma satisfiesRepairedCapacityCuts_def {M H : Type*} (I : UFTInstance M H)
    (m : MPSolution M H) :
    I.SatisfiesRepairedCapacityCuts m = by
      classical
      exact 0 ≤ I.maxLoad ∧
        (∀ i : M, I.maxLoad < I.demand i → m.y (Node.microhub i) = 0) ∧
        ∀ Mhat : Finset M, 2 ≤ Mhat.card → I.maxLoad < (∑ i ∈ Mhat, I.demand i) →
          (∑ e ∈ I.arcs with (∃ i ∈ Mhat, e.1 = Node.microhub i) ∧
            (∃ j ∈ Mhat, e.2 = Node.microhub j), m.x e) ≤ (Mhat.card : ℝ) - 2 := by
  unfold SatisfiesRepairedCapacityCuts; rfl

/-- Connectivity feasibility cuts Eq. (15) (`\eqref{eq:cut-connectivity}`): for every microhub
subset `Mhat` and every `k ∈ Mhat`, `m.y (Node.microhub k)` is bounded by the number of selected
arcs entering `Mhat` from outside `Mhat`. -/
def SatisfiesConnectivityCuts {M H : Type*} (I : UFTInstance M H) (m : MPSolution M H) :
    Prop := by
  classical
  exact ∀ Mhat : Finset M, ∀ k ∈ Mhat,
    m.y (Node.microhub k) ≤
      ∑ e ∈ I.arcs with (∀ i ∈ Mhat, e.1 ≠ Node.microhub i) ∧
        (∃ j ∈ Mhat, e.2 = Node.microhub j), m.x e

/-- Definitional unfolding of `UFTInstance.SatisfiesConnectivityCuts`. -/
lemma satisfiesConnectivityCuts_def {M H : Type*} (I : UFTInstance M H)
    (m : MPSolution M H) :
    I.SatisfiesConnectivityCuts m = by
      classical
      exact ∀ Mhat : Finset M, ∀ k ∈ Mhat,
        m.y (Node.microhub k) ≤
          ∑ e ∈ I.arcs with (∀ i ∈ Mhat, e.1 ≠ Node.microhub i) ∧
            (∃ j ∈ Mhat, e.2 = Node.microhub j), m.x e := by
  unfold SatisfiesConnectivityCuts; rfl

/-- Full cut-augmented Master Program feasibility combining `IsMPFeasible`,
`SatisfiesCapacityCuts`, and `SatisfiesConnectivityCuts`. -/
def IsMPCutFeasible {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (m : MPSolution M H) : Prop :=
  I.IsMPFeasible m ∧ I.SatisfiesCapacityCuts m ∧ I.SatisfiesConnectivityCuts m

/-- Definitional unfolding of `UFTInstance.IsMPCutFeasible`. -/
lemma isMPCutFeasible_def {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (m : MPSolution M H) :
    I.IsMPCutFeasible m =
      (I.IsMPFeasible m ∧ I.SatisfiesCapacityCuts m ∧ I.SatisfiesConnectivityCuts m) := by
  unfold IsMPCutFeasible; rfl

/-- Optimality of a solution `m` for the cut-augmented Master Program. -/
def IsMPCutOptimal {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (m : MPSolution M H) : Prop :=
  I.IsMPCutFeasible m ∧
    ∀ m' : MPSolution M H, I.IsMPCutFeasible m' → I.mpObjective m' ≤ I.mpObjective m

/-- Definitional unfolding of `UFTInstance.IsMPCutOptimal`. -/
lemma isMPCutOptimal_def {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (m : MPSolution M H) :
    I.IsMPCutOptimal m =
      (I.IsMPCutFeasible m ∧
        ∀ m' : MPSolution M H, I.IsMPCutFeasible m' → I.mpObjective m' ≤ I.mpObjective m) := by
  unfold IsMPCutOptimal; rfl

/-- Repaired cut-augmented Master Program feasibility combining `IsMPFeasible`,
`SatisfiesRepairedCapacityCuts`, and `SatisfiesConnectivityCuts`. -/
def IsMPRepairedCutFeasible {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (m : MPSolution M H) : Prop :=
  I.IsMPFeasible m ∧ I.SatisfiesRepairedCapacityCuts m ∧ I.SatisfiesConnectivityCuts m

/-- Definitional unfolding of `UFTInstance.IsMPRepairedCutFeasible`. -/
lemma isMPRepairedCutFeasible_def {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (m : MPSolution M H) :
    I.IsMPRepairedCutFeasible m =
      (I.IsMPFeasible m ∧ I.SatisfiesRepairedCapacityCuts m ∧
        I.SatisfiesConnectivityCuts m) := by
  unfold IsMPRepairedCutFeasible; rfl

/-- Optimality of a solution `m` for the repaired cut-augmented Master Program. -/
def IsMPRepairedCutOptimal {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (m : MPSolution M H) : Prop :=
  I.IsMPRepairedCutFeasible m ∧
    ∀ m' : MPSolution M H, I.IsMPRepairedCutFeasible m' → I.mpObjective m' ≤ I.mpObjective m

/-- Definitional unfolding of `UFTInstance.IsMPRepairedCutOptimal`. -/
lemma isMPRepairedCutOptimal_def {M H : Type*} [Fintype M] [Fintype H]
    (I : UFTInstance M H) (m : MPSolution M H) :
    I.IsMPRepairedCutOptimal m =
      (I.IsMPRepairedCutFeasible m ∧
        ∀ m' : MPSolution M H, I.IsMPRepairedCutFeasible m' →
          I.mpObjective m' ≤ I.mpObjective m) := by
  unfold IsMPRepairedCutOptimal; rfl

end UFTInstance

end FeasibilityCuts

section GraphAndFlowHelpers

private lemma exists_closed_subset_of_transGen {α : Type*} [DecidableEq α] {R : α → α → Prop}
    (u v : α) (h : Relation.TransGen R u v) :
    ∃ S : Finset α, v ∈ S ∧ ∀ w ∈ S, ∃ z ∈ insert u S, R z w := by
  induction h with
  | @single b huv =>
    refine ⟨{b}, mem_singleton_self b, fun w hw ↦ ?_⟩
    rw [mem_singleton.mp hw]; exact ⟨u, mem_insert_self u {b}, huv⟩
  | @tail b c _ hbc ih =>
    obtain ⟨S₀, hbS₀, hclosed⟩ := ih
    refine ⟨insert c S₀, mem_insert_self c S₀, fun w hw ↦ ?_⟩
    rcases mem_insert.mp hw with rfl | hwS₀
    · exact ⟨b, mem_insert_of_mem (mem_insert_of_mem hbS₀), hbc⟩
    · obtain ⟨z, hz, hzw⟩ := hclosed w hwS₀
      rcases mem_insert.mp hz with hzu | hzS₀
      · exact ⟨u, mem_insert_self u _, hzu ▸ hzw⟩
      · exact ⟨z, mem_insert_of_mem (mem_insert_of_mem hzS₀), hzw⟩

private lemma sum_x_filter_eq_card {α : Type*} (A : Finset α) (x : α → ℝ)
    (hx : ∀ e ∈ A, x e = 0 ∨ x e = 1) (P : α → Prop) [DecidablePred P]
    [DecidablePred fun e ↦ P e ∧ x e = 1] :
    (∑ e ∈ A with P e, x e) = ((A.filter fun e ↦ P e ∧ x e = 1).card : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rcases hx e he with h0 | h1 <;> split_ifs <;> simp_all

namespace UFTInstance

/-- The directed active graph induced by `s.toMPSolution.withFlow (fun _ _ ↦ 0)` agrees with
`I.toDigraph s`. -/
lemma toDigraph_withFlow_zero_eq {M H : Type*} (I : UFTInstance M H) (s : UFTSolution M H) :
    I.toDigraph (s.toMPSolution.withFlow (fun _ _ ↦ 0)) = I.toDigraph s := by
  ext u v; simp [toDigraph_adj]

/-- Uniqueness of active incoming arc at any microhub in a Master Program feasible solution. -/
lemma mp_eq_of_snd_eq {M H : Type*} [Fintype M] [Fintype H]
    {I : UFTInstance M H} {m : MPSolution M H} (hm : I.IsMPFeasible m)
    {e₁ e₂ : Node M H × Node M H} (he₁ : e₁ ∈ I.arcs) (he₂ : e₂ ∈ I.arcs)
    (hx₁ : m.x e₁ = 1) (hx₂ : m.x e₂ = 1) (hsnd : e₁.2 = e₂.2) : e₁ = e₂ := by
  classical
  by_contra hne
  obtain ⟨j, hj₁⟩ := (I.arcs_valid e₁ he₁).2
  have hj₂ : e₂.2 = Node.microhub j := hsnd.symm.trans hj₁
  have h_deg : (∑ e' ∈ I.arcs with e'.2 = Node.microhub j, m.x e') = m.y (Node.microhub j) := by
    rw [isMPFeasible_def, microhubInDegree_def] at hm
    simpa using hm.2.2.2.1 j
  have hsub : ({e₁, e₂} : Finset (Node M H × Node M H)) ⊆
      I.arcs.filter (fun e' ↦ e'.2 = Node.microhub j) := by
    intro e' he'; simp only [mem_insert, mem_singleton] at he'
    rcases he' with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨he₁, hj₁⟩
    · exact Finset.mem_filter.mpr ⟨he₂, hj₂⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun e' he' _ ↦ hm.x_nonneg (Finset.mem_filter.mp he').1)
  rw [Finset.sum_pair hne] at hsum; linarith [hm.y_le_one (Node.microhub j)]

private lemma mp_existsUnique_in_arc {M H : Type*} [Fintype M] [Fintype H]
    {I : UFTInstance M H} {m : MPSolution M H} (hm : I.IsMPFeasible m) (j : M)
    (hy : m.y (Node.microhub j) = 1) :
    ∃! e ∈ I.arcs, e.2 = Node.microhub j ∧ m.x e = 1 := by
  classical
  have h_deg : (∑ e ∈ I.arcs with e.2 = Node.microhub j, m.x e) = m.y (Node.microhub j) := by
    rw [isMPFeasible_def, microhubInDegree_def] at hm
    simpa using hm.2.2.2.1 j
  have hex : ∃ e ∈ I.arcs, e.2 = Node.microhub j ∧ m.x e = 1 := by
    by_contra hno; push Not at hno
    have hzero : (∑ e ∈ I.arcs with e.2 = Node.microhub j, m.x e) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_; rw [Finset.mem_filter] at he
      rcases hm.x_mem_zero_one he.1 with h0 | h1
      · exact h0
      · exact absurd h1 (hno e he.1 he.2)
    linarith
  obtain ⟨e, he, hj, hx⟩ := hex
  exact ⟨e, ⟨he, hj, hx⟩, fun e' ⟨he', hj', hx'⟩ ↦
    mp_eq_of_snd_eq hm he' he hx' hx (hj'.trans hj.symm)⟩

private lemma mp_in_sum_eq {M H : Type*} [Fintype M] [Fintype H]
    {I : UFTInstance M H} {m : MPSolution M H} (hm : I.IsMPFeasible m) {j : M}
    {e₀ : Node M H × Node M H} (he₀ : e₀ ∈ I.arcs) (he₀2 : e₀.2 = Node.microhub j)
    (hx₀ : m.x e₀ = 1) (g : Node M H × Node M H → ℝ)
    (hg0 : ∀ e ∈ I.arcs, e.2 = Node.microhub j → m.x e = 0 → g e = 0) :
    by classical exact (∑ e ∈ I.arcs with e.2 = Node.microhub j, g e) = g e₀ := by
  classical
  refine Finset.sum_eq_single e₀ (fun e he hne ↦ ?_) fun hm0 ↦
    absurd (Finset.mem_filter.mpr ⟨he₀, he₀2⟩) hm0
  rw [Finset.mem_filter] at he
  rcases hm.x_mem_zero_one he.1 with h0 | h1
  · exact hg0 e he.1 he.2 h0
  · exact absurd (mp_eq_of_snd_eq hm he.1 he₀ h1 hx₀ (he.2.trans he₀2.symm)) hne

/-- Both endpoints of any active arc in a Master Program feasible solution are selected. -/
lemma mp_y_eq_one_of_x_eq_one {M H : Type*} [Fintype M] [Fintype H]
    {I : UFTInstance M H} {m : MPSolution M H} (hm : I.IsMPFeasible m)
    {e : Node M H × Node M H} (he : e ∈ I.arcs) (hx : m.x e = 1) :
    m.y e.1 = 1 ∧ m.y e.2 = 1 := by
  classical
  refine ⟨?_, ?_⟩
  · cases h1 : e.1 with
    | inl u =>
      have htail : m.x e ≤ m.y e.1 := by
        rw [isMPFeasible_def, tailActivation_def] at hm
        exact hm.2.2.2.2.1 e he u h1
      rw [h1] at htail; linarith [hm.y_le_one (Node.microhub u)]
    | inr h =>
      have hdeg : (∑ e' ∈ I.arcs with e'.1 = Node.depot h, m.x e') = m.y (Node.depot h) := by
        rw [isMPFeasible_def, depotOutDegree_def] at hm
        simpa using hm.2.1 h
      have hle : m.x e ≤ ∑ e' ∈ I.arcs with e'.1 = Node.depot h, m.x e' :=
        Finset.single_le_sum (fun e' he' ↦ hm.x_nonneg (Finset.mem_filter.mp he').1)
          (Finset.mem_filter.mpr ⟨he, h1⟩)
      linarith [hm.y_le_one (Node.depot h)]
  · obtain ⟨j, hj⟩ := (I.arcs_valid e he).2
    have hdeg : (∑ e' ∈ I.arcs with e'.2 = Node.microhub j, m.x e') = m.y (Node.microhub j) := by
      rw [isMPFeasible_def, microhubInDegree_def] at hm
      simpa using hm.2.2.2.1 j
    have hle : m.x e ≤ ∑ e' ∈ I.arcs with e'.2 = Node.microhub j, m.x e' :=
      Finset.single_le_sum (fun e' he' ↦ hm.x_nonneg (Finset.mem_filter.mp he').1)
        (Finset.mem_filter.mpr ⟨he, hj⟩)
    rw [hj]; linarith [hm.y_le_one (Node.microhub j)]

/-- Every depot is a source in the active digraph induced by a Master Program solution `m`. -/
lemma mp_depot_isSource {M H : Type*} (I : UFTInstance M H) (m : MPSolution M H)
    (h : H) : (I.toDigraph (m.withFlow (fun _ _ ↦ 0))).IsSource (Node.depot h) := by
  intro u hadj; rw [toDigraph_adj] at hadj
  exact Sum.inr_ne_inl (I.arcs_valid (u, Node.depot h) hadj.1).2.choose_spec

/-- Every selected node in an out-forest Master Program feasible solution is reachable from a
unique open depot. -/
lemma mp_depot_root_of_y_eq_one {M H : Type*} [Fintype M] [Fintype H]
    {I : UFTInstance M H} {m : MPSolution M H} (hm : I.IsMPFeasible m)
    (hForest : Digraph.IsOutForest (I.toDigraph (m.withFlow (fun _ _ ↦ 0))))
    {v : Node M H} (hy : m.y v = 1) :
    ∃ h : H, m.y (Node.depot h) = 1 ∧
      Relation.ReflTransGen (I.toDigraph (m.withFlow (fun _ _ ↦ 0))).Adj (Node.depot h) v := by
  let D := I.toDigraph (m.withFlow (fun _ _ ↦ 0))
  obtain ⟨r, ⟨hr, hrv⟩, -⟩ := hForest.existsUnique_root_reflTransGen v
  have hnot_micro : ∀ u : M, m.y (Node.microhub u) = 1 → ¬ D.IsSource (Node.microhub u) := by
    intro u hu hsrc
    obtain ⟨e, ⟨he, hj, hx⟩, -⟩ := mp_existsUnique_in_arc hm u hu
    apply hsrc e.1; rw [toDigraph_adj]; exact ⟨hj ▸ he, hj ▸ hx⟩
  cases hr_node : r with
  | inl u =>
    exfalso; rw [hr_node] at hr hrv
    rcases Relation.ReflTransGen.cases_head hrv with h_eq | ⟨w, huw, -⟩
    · exact hnot_micro u (by change m.y (Sum.inl u) = 1; rw [h_eq]; exact hy) hr
    · rw [toDigraph_adj] at huw
      exact hnot_micro u (mp_y_eq_one_of_x_eq_one hm huw.1 huw.2).1 hr
  | inr h =>
    rw [hr_node] at hrv; refine ⟨h, ?_, hrv⟩
    rcases Relation.ReflTransGen.cases_head hrv with h_eq | ⟨w, hhw, -⟩
    · change m.y (Sum.inr h) = 1; rw [h_eq]; exact hy
    · rw [toDigraph_adj] at hhw
      exact (mp_y_eq_one_of_x_eq_one hm hhw.1 hhw.2).1

/-- Total nonnegative demand of active microhubs reachable from a single depot `h₀` in a
MIP-feasible solution `s` is bounded above by `I.maxLoad`. -/
lemma sum_demand_le_maxLoad_of_reachable_from_depot {M H : Type*} [Fintype M] [Fintype H]
    {I : UFTInstance M H} {s : UFTSolution M H} (hs : I.IsFeasible s)
    (hDem : ∀ i : M, 0 ≤ I.demand i) (h₀ : H) (M₀ : Finset M)
    (hReach : ∀ j ∈ M₀, s.y (Node.microhub j) = 1 ∧
      Relation.ReflTransGen (I.toDigraph s).Adj (Node.depot h₀) (Node.microhub j)) :
    (∑ j ∈ M₀, I.demand j) ≤ I.maxLoad := by
  classical
  let D := I.toDigraph s
  have hForest : Digraph.IsOutForest D := isOutForest_of_isFeasible hs
  let S : Finset (Node M H) :=
    Finset.univ.filter fun x ↦ ∃ u : M, x = Node.microhub u ∧
      Relation.ReflTransGen D.Adj (Node.depot h₀) x
  have hS : ∀ x ∈ S, ∃ u : M, x = Node.microhub u := fun x hx ↦
    let ⟨u, hu, _⟩ := (Finset.mem_filter.mp hx).2; ⟨u, hu⟩
  have h_one_le : ∀ j ∈ M₀, (1 : ℝ) ≤ ∑ e ∈ I.arcs with e.1 = Node.depot h₀, s.f j e := by
    intro j hj; obtain ⟨hyj, hrj⟩ := hReach j hj
    have hjS : Node.microhub j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl, hrj⟩
    have hcut := sum_flow_net_in_subset hs S hS j
    simp only [hjS, ↓reduceIte, hyj] at hcut
    have hcut' :
        (∑ e ∈ I.arcs with e.1 ∉ S ∧ e.2 ∈ S, s.f j e) -
          (∑ e ∈ I.arcs with e.1 ∈ S ∧ e.2 ∉ S, s.f j e) = 1 := by convert hcut
    have h_out_nonneg : 0 ≤ ∑ e ∈ I.arcs with e.1 ∈ S ∧ e.2 ∉ S, s.f j e :=
      Finset.sum_nonneg fun e he ↦ hs.f_nonneg (Finset.mem_filter.mp he).1 j
    have h_in_le :
        (∑ e ∈ I.arcs with e.1 ∉ S ∧ e.2 ∈ S, s.f j e) ≤
          ∑ e ∈ I.arcs with e.1 = Node.depot h₀, s.f j e := by
      have h_filt :
          (∑ e ∈ I.arcs with e.1 ∉ S ∧ e.2 ∈ S, s.f j e) =
            ∑ e ∈ I.arcs with (e.1 ∉ S ∧ e.2 ∈ S) ∧ e.1 = Node.depot h₀, s.f j e := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        by_cases hcond : e.1 ∉ S ∧ e.2 ∈ S
        · by_cases h1 : e.1 = Node.depot h₀
          · simp [hcond, h1]
          · rcases hs.x_mem_zero_one he with hx0 | hx1
            · have hf0 : s.f j e = 0 := by
                have := hs.f_nonneg he j; have := hs.f_le_x he j; linarith
              simp [hcond, h1, hf0]
            · exfalso
              have hadj : D.Adj e.1 e.2 := (toDigraph_adj I s e.1 e.2).mpr ⟨he, hx1⟩
              have hr2 := (Finset.mem_filter.mp hcond.2).2.choose_spec.2
              have hr1 : Relation.ReflTransGen D.Adj (Node.depot h₀) e.1 := by
                rcases (hForest.reflTransGen_iff_of_adj hadj).mp hr2 with heq | hr1'
                · obtain ⟨u, hu⟩ := hS e.2 hcond.2; exact absurd (heq.trans hu) Sum.inr_ne_inl
                · exact hr1'
              cases he1 : e.1 with
              | inl u =>
                exact hcond.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, he1, hr1⟩)
              | inr h' =>
                have hsrc : D.IsSource (Node.depot h') := by
                  intro w hw; rw [toDigraph_adj] at hw
                  exact Sum.inr_ne_inl (I.arcs_valid (w, Node.depot h') hw.1).2.choose_spec
                have hr1' : Relation.ReflTransGen D.Adj (Node.depot h₀) (Node.depot h') :=
                  (show e.1 = Node.depot h' from he1) ▸ hr1
                exact h1 (he1.trans (hsrc.eq_of_reflTransGen hr1').symm)
        · simp [hcond]
      rw [h_filt]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e he _ ↦
        hs.f_nonneg (Finset.mem_filter.mp he).1 j
      intro e he; rw [Finset.mem_filter] at he ⊢; exact ⟨he.1, he.2.2⟩
    linarith
  have h_sum_le :
      (∑ j ∈ M₀, I.demand j) ≤
        ∑ j : M, ∑ e ∈ I.arcs with e.1 = Node.depot h₀, I.demand j * s.f j e := by
    calc (∑ j ∈ M₀, I.demand j)
        = ∑ j ∈ M₀, I.demand j * 1 := by simp
      _ ≤ ∑ j ∈ M₀, I.demand j * (∑ e ∈ I.arcs with e.1 = Node.depot h₀, s.f j e) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (h_one_le j hj) (hDem j)
      _ = ∑ j ∈ M₀, ∑ e ∈ I.arcs with e.1 = Node.depot h₀, I.demand j * s.f j e :=
          Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum ..
      _ ≤ ∑ j : M, ∑ e ∈ I.arcs with e.1 = Node.depot h₀, I.demand j * s.f j e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
            Finset.sum_nonneg fun e he ↦
              mul_nonneg (hDem j) (hs.f_nonneg (Finset.mem_filter.mp he).1 j)
  rw [isFeasible_def, depotLoadCapacity_def] at hs
  exact h_sum_le.trans (hs.2.2.2.2.2.2.1 h₀)

end UFTInstance

end GraphAndFlowHelpers

section Equivalence

namespace UFTInstance

variable {M H : Type*} [Fintype M] [Fintype H] {I : UFTInstance M H}
  {s : UFTSolution M H} {m : MPSolution M H}

/-- Every MIP-feasible solution `s` projects to a Master Program feasible solution
`s.toMPSolution`. -/
theorem isMPFeasible_toMPSolution_of_isFeasible (hs : I.IsFeasible s) :
    I.IsMPFeasible s.toMPSolution := by
  have hs' := hs
  rw [isFeasible_def, withinDistBudget_def, depotOutDegree_def, exactDepotCount_def,
    microhubInDegree_def, binaryNodeVars_def, binaryArcVars_def] at hs'
  obtain ⟨_, _, hDist, hDepOut, hDepCnt, hMicIn, _, _, hBinY, hBinX⟩ := hs'
  rw [isMPFeasible_def, withinDistBudget_def, depotOutDegree_def, exactDepotCount_def,
    microhubInDegree_def, tailActivation_def, arcNodeCount_def, binaryNodeVars_def,
    binaryArcVars_def]
  exact ⟨hDist, hDepOut, hDepCnt, hMicIn, fun e he u hu ↦ x_le_y_tail hs he hu,
    sum_arcs_eq_sum_nodes_sub_numDepots hs, hBinY, hBinX⟩

/-- Every MIP-feasible solution `s` satisfies all connectivity feasibility cuts Eq. (15)
(`\eqref{eq:cut-connectivity}`). -/
theorem satisfiesConnectivityCuts_toMPSolution_of_isFeasible (hs : I.IsFeasible s) :
    I.SatisfiesConnectivityCuts s.toMPSolution := by
  classical
  rw [satisfiesConnectivityCuts_def]
  intro Mhat k hk
  suffices hgoal :
      s.toMPSolution.y (Node.microhub k) ≤
        ∑ e ∈ I.arcs with (∀ i ∈ Mhat, e.1 ≠ Node.microhub i) ∧
          (∃ j ∈ Mhat, e.2 = Node.microhub j), s.toMPSolution.x e by
    convert hgoal
  let S : Finset (Node M H) := Mhat.image Node.microhub
  have hS : ∀ x ∈ S, ∃ i : M, x = Node.microhub i := fun x hx ↦
    let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; ⟨i, hi.symm⟩
  have hkS : Node.microhub k ∈ S := Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have hcut := sum_flow_net_in_subset hs S hS k
  simp only [hkS, ↓reduceIte] at hcut
  have hcut' :
      (∑ e ∈ I.arcs with e.1 ∉ S ∧ e.2 ∈ S, s.f k e) -
        (∑ e ∈ I.arcs with e.1 ∈ S ∧ e.2 ∉ S, s.f k e) = s.y (Node.microhub k) := by
    convert hcut
  have h_out_nonneg : 0 ≤ ∑ e ∈ I.arcs with e.1 ∈ S ∧ e.2 ∉ S, s.f k e :=
    Finset.sum_nonneg fun e he ↦ hs.f_nonneg (Finset.mem_filter.mp he).1 k
  have h_filt :
      (I.arcs.filter fun e ↦ e.1 ∉ S ∧ e.2 ∈ S) =
        I.arcs.filter fun e ↦
          (∀ i ∈ Mhat, e.1 ≠ Node.microhub i) ∧ (∃ j ∈ Mhat, e.2 = Node.microhub j) := by
    ext e; simp only [Finset.mem_filter, S, Finset.mem_image, not_exists, not_and]
    exact ⟨fun ⟨he, h1, j, hj, h2⟩ ↦ ⟨he, fun i hi eq ↦ h1 i hi eq.symm, j, hj, h2.symm⟩,
      fun ⟨he, h1, j, hj, h2⟩ ↦ ⟨he, fun i hi eq ↦ h1 i hi eq.symm, j, hj, h2.symm⟩⟩
  have h_in_le :
      (∑ e ∈ I.arcs with e.1 ∉ S ∧ e.2 ∈ S, s.f k e) ≤
        ∑ e ∈ I.arcs with (∀ i ∈ Mhat, e.1 ≠ Node.microhub i) ∧
          (∃ j ∈ Mhat, e.2 = Node.microhub j), s.toMPSolution.x e := by
    rw [← h_filt]
    exact Finset.sum_le_sum fun e he ↦ by simpa using hs.f_le_x (Finset.mem_filter.mp he).1 k
  simp only [UFTSolution.toMPSolution_y]; linarith

/-- Helper proving Eq. (14) (`\eqref{eq:cut-capacity}`) on any microhub subset `Mhat` of size at
least 2 whose total nonnegative demand exceeds `I.maxLoad`. -/
private lemma capacityCut_of_isFeasible_of_card_ge_two (hs : I.IsFeasible s)
    (hDemNonneg : ∀ i : M, 0 ≤ I.demand i) {Mhat : Finset M} (hcard_ge_two : 2 ≤ Mhat.card)
    (hExceed : I.maxLoad < ∑ i ∈ Mhat, I.demand i) : by
    classical
    exact (∑ e ∈ I.arcs with (∃ i ∈ Mhat, e.1 = Node.microhub i) ∧
      (∃ j ∈ Mhat, e.2 = Node.microhub j), s.toMPSolution.x e) ≤ (Mhat.card : ℝ) - 2 := by
  classical
  let P : Node M H × Node M H → Prop := fun e ↦
    (∃ i ∈ Mhat, e.1 = Node.microhub i) ∧ (∃ j ∈ Mhat, e.2 = Node.microhub j)
  let A_in : Finset (Node M H × Node M H) := I.arcs.filter fun e ↦ P e ∧ s.x e = 1
  have hsum_eq : (∑ e ∈ I.arcs with P e, s.toMPSolution.x e) = (A_in.card : ℝ) := by
    simpa [UFTSolution.toMPSolution_x] using
      sum_x_filter_eq_card I.arcs s.x (fun e he ↦ hs.x_mem_zero_one he) P
  suffices hcard : A_in.card + 2 ≤ Mhat.card by
    have hsum' : (∑ e ∈ I.arcs with (∃ i ∈ Mhat, e.1 = Node.microhub i) ∧
        (∃ j ∈ Mhat, e.2 = Node.microhub j), s.toMPSolution.x e) = (A_in.card : ℝ) := by
      convert hsum_eq
    have : (A_in.card : ℝ) + 2 ≤ (Mhat.card : ℝ) := by exact_mod_cast hcard
    linarith
  let emb : ↥Mhat ↪ Node M H :=
    ⟨fun i ↦ Node.microhub i.1, fun _ _ h ↦ Subtype.ext (Sum.inl.inj h)⟩
  let G_hat : SimpleGraph ↥Mhat := (I.toSimpleGraph s).comap emb
  have hG_acyc : G_hat.IsAcyclic :=
    (isAcyclic_toSimpleGraph_of_isFeasible hs).embedding (SimpleGraph.Embedding.comap emb _)
  have h_euler : G_hat.edgeSet.ncard + Nat.card G_hat.ConnectedComponent = Mhat.card := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_coe] using
      hG_acyc.ncard_edgeSet_add_card_connectedComponent
  have hAin_le : A_in.card ≤ G_hat.edgeSet.ncard := by
    let φ : ↥A_in → G_hat.edgeSet := fun ⟨e, he⟩ ↦ by
      have he' := Finset.mem_filter.mp he
      have h1 := he'.2.1.1; have h2 := he'.2.1.2
      refine ⟨s(⟨h1.choose, h1.choose_spec.1⟩, ⟨h2.choose, h2.choose_spec.1⟩), ?_⟩
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj, toSimpleGraph_adj]
      have hi_eq : emb ⟨h1.choose, h1.choose_spec.1⟩ = e.1 := h1.choose_spec.2.symm
      have hj_eq : emb ⟨h2.choose, h2.choose_spec.1⟩ = e.2 := h2.choose_spec.2.symm
      rw [hi_eq, hj_eq]; exact ⟨(I.arcs_valid e he'.1).1, Or.inl ⟨by simpa using he'.1, he'.2.2⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
      have h_sym := congrArg Subtype.val hEq
      have he₁' := Finset.mem_filter.mp he₁; have he₂' := Finset.mem_filter.mp he₂
      dsimp [φ] at h_sym; rw [Sym2.eq_iff] at h_sym
      have h11 := he₁'.2.1.1.choose_spec.2; have h12 := he₁'.2.1.2.choose_spec.2
      have h21 := he₂'.2.1.1.choose_spec.2; have h22 := he₂'.2.1.2.choose_spec.2
      rcases h_sym with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have p1 := h11.trans ((congrArg (fun t : ↥Mhat ↦ Node.microhub t.1) ha).trans h21.symm)
        have p2 := h12.trans ((congrArg (fun t : ↥Mhat ↦ Node.microhub t.1) hb).trans h22.symm)
        exact Subtype.ext (Prod.ext p1 p2)
      · exfalso
        have p1 := h11.trans ((congrArg (fun t : ↥Mhat ↦ Node.microhub t.1) ha).trans h22.symm)
        have p2 := h12.trans ((congrArg (fun t : ↥Mhat ↦ Node.microhub t.1) hb).trans h21.symm)
        have hd1 : (I.toDigraph s).Adj e₁.1 e₁.2 :=
          (toDigraph_adj I s e₁.1 e₁.2).mpr ⟨he₁'.1, he₁'.2.2⟩
        have hd2 : (I.toDigraph s).Adj e₁.2 e₁.1 := by
          rw [p1, p2]; exact (toDigraph_adj I s e₂.1 e₂.2).mpr ⟨he₂'.1, he₂'.2.2⟩
        exact no_directed_cycle_of_isFeasible hs e₁.1 ((Relation.TransGen.single hd1).tail hd2)
    let _ : Fintype G_hat.edgeSet := (Set.toFinite _).fintype
    calc A_in.card = Fintype.card ↥A_in := (Fintype.card_coe _).symm
      _ ≤ Fintype.card G_hat.edgeSet := Fintype.card_le_of_injective φ hφ_inj
      _ = G_hat.edgeSet.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  by_contra h_gt
  have hcomp_lt : Nat.card G_hat.ConnectedComponent < 2 := by omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < Mhat.card)
  have : Nonempty ↥Mhat := ⟨⟨i₀, hi₀⟩⟩
  have : Nonempty G_hat.ConnectedComponent := ⟨G_hat.connectedComponentMk ⟨i₀, hi₀⟩⟩
  have hcomp_eq1 : Nat.card G_hat.ConnectedComponent = 1 := by
    have := Nat.card_pos (α := G_hat.ConnectedComponent); omega
  have : Subsingleton G_hat.ConnectedComponent := (Nat.card_eq_one_iff_unique.mp hcomp_eq1).1
  have hG_reach : ∀ u v : ↥Mhat, G_hat.Reachable u v := fun u v ↦
    SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)
  have hy_all : ∀ i ∈ Mhat, s.y (Node.microhub i) = 1 := by
    intro i hi
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Mhat.card)
    obtain ⟨j, hj, hne⟩ : ∃ j ∈ Mhat, j ≠ i := by
      by_cases hia : i = a
      · exact ⟨b, hb, fun h ↦ hab (hia.symm.trans h.symm)⟩
      · exact ⟨a, ha, fun h ↦ hia h.symm⟩
    have hne' : (⟨j, hj⟩ : ↥Mhat) ≠ ⟨i, hi⟩ := fun h ↦ hne (congrArg Subtype.val h)
    obtain ⟨w, hw⟩ := (hG_reach ⟨i, hi⟩ ⟨j, hj⟩).nonempty_neighborSet_left hne'.symm
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj, toSimpleGraph_adj] at hw
    rcases hw.2 with ⟨he, _⟩ | ⟨he, hx⟩
    · have htail : s.x (emb ⟨i, hi⟩, emb w) ≤ s.y (Node.microhub i) :=
        x_le_y_tail hs he (u := i) rfl
      linarith [hs.y_le_one (Node.microhub i)]
    · exact y_eq_one_of_x_eq_one hs he hx
  have hs_mp := isMPFeasible_toMPSolution_of_isFeasible hs
  have hForest := isOutForest_of_isFeasible hs
  have hForest' : Digraph.IsOutForest (I.toDigraph (s.toMPSolution.withFlow (fun _ _ ↦ 0))) := by
    rwa [toDigraph_withFlow_zero_eq]
  obtain ⟨h₀, _, hr₀⟩ := mp_depot_root_of_y_eq_one hs_mp hForest' (hy_all i₀ hi₀)
  have hr₀' : Relation.ReflTransGen (I.toDigraph s).Adj (Node.depot h₀) (Node.microhub i₀) := by
    rwa [toDigraph_withFlow_zero_eq] at hr₀
  have h_src_h₀ : (I.toDigraph s).IsSource (Node.depot h₀) := by
    simpa [toDigraph_withFlow_zero_eq] using mp_depot_isSource I s.toMPSolution h₀
  have hReach_all : ∀ j ∈ Mhat, s.y (Node.microhub j) = 1 ∧
      Relation.ReflTransGen (I.toDigraph s).Adj (Node.depot h₀) (Node.microhub j) := by
    intro j hj; refine ⟨hy_all j hj, ?_⟩
    have hwcc : (I.toDigraph s).toWCC (Node.microhub i₀) =
        (I.toDigraph s).toWCC (Node.microhub j) := by
      rw [Digraph.toWCC_eq_iff_reachable]
      have hG_iso : I.toSimpleGraph s = (I.toDigraph s).toSimpleGraphInclusive := by
        ext u v
        simp [toSimpleGraph_adj, toDigraph_adj, Digraph.toSimpleGraphInclusive]
      rw [← hG_iso]
      exact (hG_reach ⟨i₀, hi₀⟩ ⟨j, hj⟩).map (SimpleGraph.Embedding.comap emb _).toHom
    exact hForest.reflTransGen_of_isSource_of_toWCC_eq h_src_h₀ hr₀' hwcc
  linarith [sum_demand_le_maxLoad_of_reachable_from_depot hs hDemNonneg h₀ Mhat hReach_all]

/-- Every MIP-feasible solution `s` satisfies the repaired capacity feasibility cuts (fixing the
Case-1 Eq. (14) boundary issue for oversized microhubs), provided `0 ≤ I.maxLoad` and
`∀ i, 0 ≤ I.demand i`. -/
theorem satisfiesRepairedCapacityCuts_toMPSolution_of_isFeasible (hs : I.IsFeasible s)
    (hLoad : 0 ≤ I.maxLoad) (hDemNonneg : ∀ i : M, 0 ≤ I.demand i) :
    I.SatisfiesRepairedCapacityCuts s.toMPSolution := by
  classical
  rw [satisfiesRepairedCapacityCuts_def]
  refine ⟨hLoad, fun i hi ↦ ?_, fun Mhat hcard hExceed ↦ ?_⟩
  · rcases hs.y_mem_zero_one (Node.microhub i) with hy0 | hy1
    · simpa using hy0
    · exfalso
      have hs_mp := isMPFeasible_toMPSolution_of_isFeasible hs
      have hForest :
          Digraph.IsOutForest (I.toDigraph (s.toMPSolution.withFlow (fun _ _ ↦ 0))) := by
        simpa [toDigraph_withFlow_zero_eq] using isOutForest_of_isFeasible hs
      obtain ⟨h₀, _, hr₀⟩ := mp_depot_root_of_y_eq_one hs_mp hForest (by simpa using hy1)
      have hr₀' :
          Relation.ReflTransGen (I.toDigraph s).Adj (Node.depot h₀) (Node.microhub i) := by
        simpa [toDigraph_withFlow_zero_eq] using hr₀
      have hReach : ∀ j ∈ ({i} : Finset M), s.y (Node.microhub j) = 1 ∧
          Relation.ReflTransGen (I.toDigraph s).Adj (Node.depot h₀) (Node.microhub j) := by
        intro j hj; rw [Finset.mem_singleton.mp hj]; exact ⟨hy1, hr₀'⟩
      have hle := sum_demand_le_maxLoad_of_reachable_from_depot hs hDemNonneg h₀ {i} hReach
      rw [Finset.sum_singleton] at hle; linarith
  · simpa using capacityCut_of_isFeasible_of_card_ge_two hs hDemNonneg hcard hExceed

/-- Every MIP-feasible solution `s` satisfies all literal capacity feasibility cuts Eq. (14)
(`\eqref{eq:cut-capacity}`), provided `0 ≤ I.maxLoad` and `0 ≤ I.demand i ≤ I.maxLoad` (note
that without `I.demand i ≤ I.maxLoad`, singletons `{i}` with `I.demand i > I.maxLoad` yield an
impossible constraint `0 ≤ -1`; see `README.md#formalization-notes`). -/
theorem satisfiesCapacityCuts_toMPSolution_of_isFeasible (hs : I.IsFeasible s)
    (hLoad : 0 ≤ I.maxLoad) (hDemNonneg : ∀ i : M, 0 ≤ I.demand i)
    (hDemLe : ∀ i : M, I.demand i ≤ I.maxLoad) :
    I.SatisfiesCapacityCuts s.toMPSolution := by
  classical
  rw [satisfiesCapacityCuts_def]
  intro Mhat hExceed
  have hcard_ge_two : 2 ≤ Mhat.card := by
    by_contra hlt; have hle1 : Mhat.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hExceed; linarith
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton] at hExceed; linarith [hDemLe i]
  simpa using capacityCut_of_isFeasible_of_card_ge_two hs hDemNonneg hcard_ge_two hExceed

private lemma tree_microhub_arcs_ge_card_sub_one (hm_mp : I.IsMPFeasible m)
    (hForest : Digraph.IsOutForest (I.toDigraph (m.withFlow (fun _ _ ↦ 0)))) (h : H)
    (Mhat : Finset M) (hMhat_pos : 0 < Mhat.card)
    (hMhat_sub : ∀ v ∈ Mhat, m.y (Node.microhub v) = 1 ∧
      Relation.ReflTransGen (I.toDigraph (m.withFlow (fun _ _ ↦ 0))).Adj
        (Node.depot h) (Node.microhub v))
    (hMhat_mem : ∀ u : M, m.y (Node.microhub u) = 1 →
      Relation.ReflTransGen (I.toDigraph (m.withFlow (fun _ _ ↦ 0))).Adj
        (Node.depot h) (Node.microhub u) → u ∈ Mhat) : by
    classical
    exact (Mhat.card : ℝ) - 1 ≤
      ∑ e ∈ I.arcs with (∃ i ∈ Mhat, e.1 = Node.microhub i) ∧
        (∃ j ∈ Mhat, e.2 = Node.microhub j), m.x e := by
  classical
  let s₀ := m.withFlow (fun _ _ ↦ 0); let D := I.toDigraph s₀
  have hD_adj : ∀ a b, D.Adj a b ↔ (a, b) ∈ I.arcs ∧ m.x (a, b) = 1 := fun a b ↦ by
    simp [D, s₀, toDigraph_adj]
  let arcOf : M → Node M H × Node M H := fun v ↦
    if hy : m.y (Node.microhub v) = 1 then (mp_existsUnique_in_arc hm_mp v hy).choose
    else (Node.microhub v, Node.microhub v)
  have harcOf_spec : ∀ v ∈ Mhat,
      arcOf v ∈ I.arcs ∧ (arcOf v).2 = Node.microhub v ∧ m.x (arcOf v) = 1 := fun v hv ↦ by
    have hy : m.y (Node.microhub v) = 1 := (hMhat_sub v hv).1
    simpa [arcOf, hy] using (mp_existsUnique_in_arc hm_mp v hy).choose_spec.1
  have harcOf_reach : ∀ v ∈ Mhat, Relation.ReflTransGen D.Adj (Node.depot h) (arcOf v).1 := by
    intro v hv; have hsp := harcOf_spec v hv
    have hadj : D.Adj (arcOf v).1 (Node.microhub v) :=
      (hD_adj _ _).mpr ⟨hsp.2.1 ▸ hsp.1, hsp.2.1 ▸ hsp.2.2⟩
    rcases (hForest.reflTransGen_iff_of_adj hadj).mp (hMhat_sub v hv).2 with heq | hr1
    · exact absurd heq Sum.inr_ne_inl
    · exact hr1
  let M_ext := Mhat.filter fun v ↦ ¬ ∃ i ∈ Mhat, (arcOf v).1 = Node.microhub i
  let M_int := Mhat.filter fun v ↦ ∃ i ∈ Mhat, (arcOf v).1 = Node.microhub i
  have h_split : M_int.card + M_ext.card = Mhat.card :=
    Finset.card_filter_add_card_filter_not _
  have h_ext_le : M_ext.card ≤ 1 := by
    rw [Finset.card_le_one]; intro v₁ hv₁ v₂ hv₂
    obtain ⟨hv₁M, hno₁⟩ := Finset.mem_filter.mp hv₁
    obtain ⟨hv₂M, hno₂⟩ := Finset.mem_filter.mp hv₂
    have h_eq_depot : ∀ v ∈ Mhat,
        (¬ ∃ i ∈ Mhat, (arcOf v).1 = Node.microhub i) → (arcOf v).1 = Node.depot h := by
      intro v hv hno; have hr1 := harcOf_reach v hv; have hsp := harcOf_spec v hv
      cases h1 : (arcOf v).1 with
      | inl u =>
        exfalso; apply hno
        have hyu : m.y (Node.microhub u) = 1 := by
          simpa [h1] using (mp_y_eq_one_of_x_eq_one hm_mp hsp.1 hsp.2.2).1
        exact ⟨u, hMhat_mem u hyu (by simpa [h1] using hr1), h1⟩
      | inr h' =>
        exact ((mp_depot_isSource I m h').eq_of_reflTransGen (by simpa [h1] using hr1)).symm
    have hd₁ := h_eq_depot v₁ hv₁M hno₁; have hd₂ := h_eq_depot v₂ hv₂M hno₂
    have hsp₁ := harcOf_spec v₁ hv₁M; have hsp₂ := harcOf_spec v₂ hv₂M
    by_contra hne_v
    have hne_arcs : arcOf v₁ ≠ arcOf v₂ := fun heq ↦
      hne_v (Sum.inl.inj (hsp₁.2.1.symm.trans ((congrArg Prod.snd heq).trans hsp₂.2.1)))
    have hsub : ({arcOf v₁, arcOf v₂} : Finset (Node M H × Node M H)) ⊆
        I.arcs.filter (fun e ↦ e.1 = Node.depot h) := by
      intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hsp₁.1, hd₁⟩
      · exact Finset.mem_filter.mpr ⟨hsp₂.1, hd₂⟩
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun e he _ ↦ hm_mp.x_nonneg (Finset.mem_filter.mp he).1)
    rw [Finset.sum_pair hne_arcs, hsp₁.2.2, hsp₂.2.2] at hpair
    have hDepOut := hm_mp
    rw [isMPFeasible_def, depotOutDegree_def] at hDepOut
    have hdout := hDepOut.2.1 h
    simp only [MPSolution.withFlow_x, MPSolution.withFlow_y] at hdout
    linarith [hm_mp.y_le_one (Node.depot h)]
  let A_in := I.arcs.filter fun e ↦
    ((∃ i ∈ Mhat, e.1 = Node.microhub i) ∧ (∃ j ∈ Mhat, e.2 = Node.microhub j)) ∧ m.x e = 1
  have hMint_le_Ain : M_int.card ≤ A_in.card := by
    refine Finset.card_le_card_of_injOn arcOf ?_ ?_
    · intro v hv; obtain ⟨hvM, i, hi, h1⟩ := Finset.mem_filter.mp hv
      have hsp := harcOf_spec v hvM
      exact Finset.mem_filter.mpr ⟨hsp.1, ⟨⟨i, hi, h1⟩, v, hvM, hsp.2.1⟩, hsp.2.2⟩
    · intro v₁ hv₁ v₂ hv₂ heq; have h2 := congrArg Prod.snd heq
      rw [(harcOf_spec v₁ (Finset.mem_filter.mp hv₁).1).2.1,
        (harcOf_spec v₂ (Finset.mem_filter.mp hv₂).1).2.1] at h2
      exact Sum.inl.inj h2
  have hsum_eq :
      (∑ e ∈ I.arcs with (∃ i ∈ Mhat, e.1 = Node.microhub i) ∧
        (∃ j ∈ Mhat, e.2 = Node.microhub j), m.x e) = (A_in.card : ℝ) :=
    sum_x_filter_eq_card I.arcs m.x (fun e he ↦ hm_mp.x_mem_zero_one he) _
  have hreal : ((Mhat.card - 1 : ℕ) : ℝ) ≤ (A_in.card : ℝ) := by
    exact_mod_cast (by omega : Mhat.card - 1 ≤ A_in.card)
  rw [Nat.cast_sub hMhat_pos, Nat.cast_one] at hreal
  have hgoal : (Mhat.card : ℝ) - 1 ≤
      ∑ e ∈ I.arcs with (∃ i ∈ Mhat, e.1 = Node.microhub i) ∧
        (∃ j ∈ Mhat, e.2 = Node.microhub j), m.x e := by linarith
  convert hgoal

/-- Backward equivalence for the repaired capacity cuts: every Master Program feasible solution
`m` satisfying `SatisfiesRepairedCapacityCuts` and `SatisfiesConnectivityCuts` admits
multicommodity flows `f` such that `m.withFlow f` is MIP-feasible, with no extra assumptions on
`demand` or `maxLoad`. -/
theorem exists_flow_isFeasible_of_isMPRepairedCutFeasible (hm : I.IsMPRepairedCutFeasible m) :
    ∃ f : M → Node M H × Node M H → ℝ, I.IsFeasible (m.withFlow f) := by
  classical
  rw [isMPRepairedCutFeasible_def] at hm; obtain ⟨hm_mp, hCap, hConn⟩ := hm
  let s₀ := m.withFlow (fun _ _ ↦ 0); let D := I.toDigraph s₀
  have hD_adj : ∀ a b, D.Adj a b ↔ (a, b) ∈ I.arcs ∧ m.x (a, b) = 1 := fun a b ↦ by
    simp [D, s₀, toDigraph_adj]
  have hForest : Digraph.IsOutForest D := by
    refine ⟨fun u₀ hcyc ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
    · obtain ⟨S, hu₀S, hclosed⟩ := exists_closed_subset_of_transGen u₀ u₀ hcyc
      have hclosed' : ∀ w ∈ S, ∃ z ∈ S, D.Adj z w := fun w hw ↦
        let ⟨z, hz, hzw⟩ := hclosed w hw; ⟨z, Finset.insert_eq_of_mem hu₀S ▸ hz, hzw⟩
      have hS : ∀ w ∈ S, ∃ j : M, w = Node.microhub j := fun w hw ↦
        let ⟨z, _, hzw⟩ := hclosed' w hw; (I.arcs_valid (z, w) ((hD_adj z w).mp hzw).1).2
      let Mhat : Finset M := Finset.univ.filter fun j ↦ Node.microhub j ∈ S
      obtain ⟨k, hk⟩ := hS u₀ hu₀S
      have hkM : k ∈ Mhat := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk ▸ hu₀S⟩
      have hyk : m.y (Node.microhub k) = 1 := by
        obtain ⟨z, _, hzu₀⟩ := hclosed' u₀ hu₀S; have hzu₀' := (hD_adj z u₀).mp hzu₀
        simpa [hk] using (mp_y_eq_one_of_x_eq_one hm_mp hzu₀'.1 hzu₀'.2).2
      rw [satisfiesConnectivityCuts_def] at hConn
      have hcut := hConn Mhat k hkM
      have hcut' :
          m.y (Node.microhub k) ≤ ∑ e ∈ I.arcs with (∀ i ∈ Mhat, e.1 ≠ Node.microhub i) ∧
            (∃ j ∈ Mhat, e.2 = Node.microhub j), m.x e := by convert hcut
      have hzero :
          (∑ e ∈ I.arcs with (∀ i ∈ Mhat, e.1 ≠ Node.microhub i) ∧
            (∃ j ∈ Mhat, e.2 = Node.microhub j), m.x e) = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_; rw [Finset.mem_filter] at he
        rcases hm_mp.x_mem_zero_one he.1 with hx0 | hx1
        · exact hx0
        · exfalso
          obtain ⟨j, hjM, hj⟩ := he.2.2
          obtain ⟨z, hzS, hze2⟩ := hclosed' e.2 (hj ▸ (Finset.mem_filter.mp hjM).2)
          have hze2' := (hD_adj z e.2).mp hze2
          have heq := mp_eq_of_snd_eq hm_mp he.1 hze2'.1 hx1 hze2'.2 rfl
          obtain ⟨u, hu⟩ := hS z hzS
          exact he.2.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu ▸ hzS⟩) (by rw [heq, hu])
      linarith
    · rw [hD_adj] at h₁ h₂
      exact congrArg Prod.fst (mp_eq_of_snd_eq hm_mp h₁.1 h₂.1 h₁.2 h₂.2 rfl)
  let f : M → Node M H × Node M H → ℝ := fun v e ↦
    if m.y (Node.microhub v) = 1 ∧ D.Adj e.1 e.2 ∧
        Relation.ReflTransGen D.Adj e.2 (Node.microhub v) then 1 else 0
  refine ⟨f, ?_⟩
  have hm_mp' := hm_mp
  rw [isMPFeasible_def, withinDistBudget_def, depotOutDegree_def, exactDepotCount_def,
    microhubInDegree_def, tailActivation_def, arcNodeCount_def, binaryNodeVars_def,
    binaryArcVars_def] at hm_mp'
  obtain ⟨hDist, hDepOut, hDepCnt, hMicIn, _, _, hBinY, hBinX⟩ := hm_mp'
  rw [isFeasible_def, flowConservationAtTarget_def, flowConservationAtOther_def,
    withinDistBudget_def, depotOutDegree_def, exactDepotCount_def, microhubInDegree_def,
    depotLoadCapacity_def, flowBounds_def, binaryNodeVars_def, binaryArcVars_def]
  have hf_bounds : ∀ e ∈ I.arcs, ∀ v : M, 0 ≤ f v e ∧ f v e ≤ m.x e := by
    intro e he v; dsimp [f]; split_ifs with hcond
    · rw [hD_adj] at hcond; exact ⟨zero_le_one, le_of_eq hcond.2.1.2.symm⟩
    · exact ⟨le_rfl, hm_mp.x_nonneg he⟩
  have hf_unique_out : ∀ {u : Node M H} {v : M} {e₁ e₂ : Node M H × Node M H},
      e₁.1 = u → e₂.1 = u → f v e₁ = 1 → f v e₂ = 1 → e₁ = e₂ := by
    intro u v e₁ e₂ he₁ he₂ hf₁ hf₂; dsimp [f] at hf₁ hf₂
    split_ifs at hf₁ with h1 <;> [skip; norm_num at hf₁]
    split_ifs at hf₂ with h2 <;> [skip; norm_num at hf₂]
    have hAnti := hForest.isAntichain_outNeighborSet u
    have h2_eq : e₁.2 = e₂.2 := by
      rcases hForest.comparable_of_reflTransGen_right h1.2.2 h2.2.2 with h12 | h21
      · exact hAnti.eq_of_reflTransGen (by simpa [he₁] using h1.2.1)
          (by simpa [he₂] using h2.2.1) h12
      · exact (hAnti.eq_of_reflTransGen (by simpa [he₂] using h2.2.1)
          (by simpa [he₁] using h1.2.1) h21).symm
    exact Prod.ext (he₁.trans he₂.symm) h2_eq
  have hf_zero_of_x0 : ∀ {v : M} {e : Node M H × Node M H}, m.x e = 0 → f v e = 0 := by
    intro v e hx0; dsimp [f]; split_ifs with hc
    · rw [hD_adj] at hc; linarith
    · rfl
  have hf_sum_y0 : ∀ {v : M} (P : Node M H × Node M H → Prop) [DecidablePred P],
      m.y (Node.microhub v) = 0 → (∑ e ∈ I.arcs with P e, f v e) = 0 := fun _ _ hy0 ↦
    Finset.sum_eq_zero fun _ _ ↦ by simp [f, hy0]
  have h_in_one : ∀ {v i : M}, m.y (Node.microhub v) = 1 → m.y (Node.microhub i) = 1 →
      Relation.ReflTransGen D.Adj (Node.microhub i) (Node.microhub v) →
      (∑ e ∈ I.arcs with e.2 = Node.microhub i, f v e) = 1 := by
    intro v i hyv hyi hiv
    obtain ⟨e₀, ⟨he₀, he₀2, hx₀⟩, _⟩ := mp_existsUnique_in_arc hm_mp i hyi
    rw [mp_in_sum_eq hm_mp he₀ he₀2 hx₀ (f v) (fun _ _ _ hx0 ↦ hf_zero_of_x0 hx0)]
    have hadj : D.Adj e₀.1 (Node.microhub i) := he₀2 ▸ (hD_adj _ _).mpr ⟨he₀, hx₀⟩
    simp [f, hyv, he₀2, hadj, hiv]
  refine ⟨?_, ?_, hDist, hDepOut, hDepCnt, hMicIn, ?_, hf_bounds, hBinY, hBinX⟩
  · intro v; simp only [MPSolution.withFlow_f, MPSolution.withFlow_y]
    rcases hm_mp.y_mem_zero_one (Node.microhub v) with hy0 | hy1
    · rw [hf_sum_y0 _ hy0, hf_sum_y0 _ hy0, sub_self, hy0]
    · have h_in1 := h_in_one hy1 hy1 Relation.ReflTransGen.refl
      have h_out0 : (∑ e ∈ I.arcs with e.1 = Node.microhub v, f v e) = 0 :=
        Finset.sum_eq_zero fun e he ↦ ite_eq_right_iff.mpr fun hc ↦ False.elim <|
          hForest.isAcyclic (Node.microhub v)
            (Relation.TransGen.head' ((Finset.mem_filter.mp he).2 ▸ hc.2.1) hc.2.2)
      linarith
  · intro i v hiv; simp only [MPSolution.withFlow_f]
    rcases hm_mp.y_mem_zero_one (Node.microhub v) with hy0 | hy1
    · rw [hf_sum_y0 _ hy0, hf_sum_y0 _ hy0, sub_self]
    · by_cases hr : Relation.ReflTransGen D.Adj (Node.microhub i) (Node.microhub v)
      · have hne : (Node.microhub v : Node M H) ≠ Node.microhub i := fun h ↦
          hiv (Sum.inl.inj h).symm
        obtain ⟨w, hiw, hwv⟩ := Relation.TransGen.head'_iff.mp
          ((Relation.reflTransGen_iff_eq_or_transGen.mp hr).resolve_left hne)
        have hiw_arcs := (hD_adj (Node.microhub i) w).mp hiw
        have hyi := (mp_y_eq_one_of_x_eq_one hm_mp hiw_arcs.1 hiw_arcs.2).1
        have h_in1 := h_in_one hy1 hyi hr
        have h_out1 : (∑ e ∈ I.arcs with e.1 = Node.microhub i, f v e) = 1 := by
          let e₁ : Node M H × Node M H := (Node.microhub i, w)
          have hfe₁ : f v e₁ = 1 := by simp [f, hy1, hiw, hwv, e₁]
          refine (Finset.sum_eq_single e₁ (fun e he hne_e ↦ ?_) (fun hmem ↦ by
            simp [e₁, hiw_arcs.1] at hmem)).trans hfe₁
          exact ite_eq_right_iff.mpr fun hc ↦ False.elim <| hne_e
            (hf_unique_out (Finset.mem_filter.mp he).2 rfl (by simp [f, hc]) hfe₁)
        linarith
      · have h_in0 : (∑ e ∈ I.arcs with e.2 = Node.microhub i, f v e) = 0 :=
          Finset.sum_eq_zero fun e he ↦ ite_eq_right_iff.mpr fun hc ↦ False.elim <|
            hr ((Finset.mem_filter.mp he).2 ▸ hc.2.2)
        have h_out0 : (∑ e ∈ I.arcs with e.1 = Node.microhub i, f v e) = 0 :=
          Finset.sum_eq_zero fun e he ↦ ite_eq_right_iff.mpr fun hc ↦ False.elim <|
            hr (Relation.ReflTransGen.head ((Finset.mem_filter.mp he).2 ▸ hc.2.1) hc.2.2)
        linarith
  · intro h; simp only [MPSolution.withFlow_f]
    let Mhat : Finset M := Finset.univ.filter fun v : M ↦
      m.y (Node.microhub v) = 1 ∧ Relation.ReflTransGen D.Adj (Node.depot h) (Node.microhub v)
    have hsum_dem :
        (∑ v : M, ∑ e ∈ I.arcs with e.1 = Node.depot h, I.demand v * f v e) =
          ∑ v ∈ Mhat, I.demand v := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with hv
      · obtain ⟨w, hhw, hwv⟩ := Relation.TransGen.head'_iff.mp
          ((Relation.reflTransGen_iff_eq_or_transGen.mp hv.2).resolve_left Sum.inl_ne_inr)
        have hhw_arcs := (hD_adj (Node.depot h) w).mp hhw
        let e₁ : Node M H × Node M H := (Node.depot h, w)
        have hfe₁ : f v e₁ = 1 := by simp [f, hv.1, hhw, hwv, e₁]
        refine (Finset.sum_eq_single e₁ (fun e he hne_e ↦ ?_) (fun hmem ↦ by
          simp [e₁, hhw_arcs.1] at hmem)).trans (by simp [hfe₁])
        have hf0 : f v e = 0 := ite_eq_right_iff.mpr fun hc ↦ False.elim <|
          hne_e (hf_unique_out (Finset.mem_filter.mp he).2 rfl (by simp [f, hc]) hfe₁)
        simp [hf0]
      · refine Finset.sum_eq_zero fun e he ↦ ?_
        have hf0 : f v e = 0 := ite_eq_right_iff.mpr fun hc ↦ False.elim <|
          hv ⟨hc.1, Relation.ReflTransGen.head ((Finset.mem_filter.mp he).2 ▸ hc.2.1) hc.2.2⟩
        simp [hf0]
    rw [hsum_dem]; by_contra h_exceed; push Not at h_exceed
    rw [satisfiesRepairedCapacityCuts_def] at hCap
    obtain ⟨hLoad, hSingle, hMulti⟩ := hCap
    by_cases hM0 : Mhat.card = 0
    · rw [Finset.card_eq_zero.mp hM0, Finset.sum_empty] at h_exceed; linarith
    · by_cases hM1 : Mhat.card = 1
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hM1
        have hvM : v ∈ Mhat := hv ▸ Finset.mem_singleton_self v
        rw [hv, Finset.sum_singleton] at h_exceed
        have hyv1 : m.y (Node.microhub v) = 1 := (Finset.mem_filter.mp hvM).2.1
        have hyv0 : m.y (Node.microhub v) = 0 := hSingle v h_exceed
        linarith
      · have hM2 : 2 ≤ Mhat.card := by omega
        have hcut := hMulti Mhat hM2 h_exceed
        have hlb := tree_microhub_arcs_ge_card_sub_one hm_mp hForest h Mhat (by omega)
          (fun v hv ↦ (Finset.mem_filter.mp hv).2)
          (fun u hyu hru ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hyu, hru⟩)
        have hcut' :
            (∑ e ∈ I.arcs with (∃ i ∈ Mhat, e.1 = Node.microhub i) ∧
              (∃ j ∈ Mhat, e.2 = Node.microhub j), m.x e) ≤ (Mhat.card : ℝ) - 2 := by
          convert hcut
        have hlb' : (Mhat.card : ℝ) - 1 ≤
            ∑ e ∈ I.arcs with (∃ i ∈ Mhat, e.1 = Node.microhub i) ∧
              (∃ j ∈ Mhat, e.2 = Node.microhub j), m.x e := by
          convert hlb
        linarith

/-- Backward equivalence: every cut-augmented Master Program feasible solution `m` satisfying
literal Eq. (14) (`\eqref{eq:cut-capacity}`) and Eq. (15) admits multicommodity flows `f` such
that `m.withFlow f` is MIP-feasible, unconditionally without requiring `0 ≤ I.maxLoad` (`hCap ∅`
forces `0 ≤ I.maxLoad`). -/
theorem exists_flow_isFeasible_of_isMPCutFeasible (hm : I.IsMPCutFeasible m) :
    ∃ f : M → Node M H × Node M H → ℝ, I.IsFeasible (m.withFlow f) := by
  classical
  rw [isMPCutFeasible_def] at hm; obtain ⟨hm_mp, hCap, hConn⟩ := hm
  rw [satisfiesCapacityCuts_def] at hCap
  have hLoad : 0 ≤ I.maxLoad := by
    by_contra hlt; push Not at hlt
    have h0 := hCap ∅ (by simpa using hlt)
    have hsum0 : (∑ e ∈ I.arcs with (∃ i ∈ (∅ : Finset M), e.1 = Node.microhub i) ∧
        (∃ j ∈ (∅ : Finset M), e.2 = Node.microhub j), m.x e) = 0 := by simp
    have h0' : (0 : ℝ) ≤ ((∅ : Finset M).card : ℝ) - 2 := by convert h0; exact hsum0.symm
    norm_num at h0'
  have hSingle : ∀ i : M, I.maxLoad < I.demand i → m.y (Node.microhub i) = 0 := by
    intro i hi
    have h1 := hCap {i} (by simpa using hi)
    have hsum1 : (∑ e ∈ I.arcs with (∃ i' ∈ ({i} : Finset M), e.1 = Node.microhub i') ∧
        (∃ j' ∈ ({i} : Finset M), e.2 = Node.microhub j'), m.x e) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_; exfalso
      rw [Finset.mem_filter] at he
      obtain ⟨⟨i', hi', h1'⟩, ⟨j', hj', h2'⟩⟩ := he.2
      rw [Finset.mem_singleton.mp hi'] at h1'; rw [Finset.mem_singleton.mp hj'] at h2'
      exact (I.arcs_valid e he.1).1 (h1'.trans h2'.symm)
    have h1' : (0 : ℝ) ≤ (({i} : Finset M).card : ℝ) - 2 := by convert h1; exact hsum1.symm
    norm_num at h1'
  have hRep : I.SatisfiesRepairedCapacityCuts m := by
    rw [satisfiesRepairedCapacityCuts_def]
    refine ⟨hLoad, hSingle, fun Mhat _ hExceed ↦ ?_⟩
    convert hCap Mhat hExceed
  exact exists_flow_isFeasible_of_isMPRepairedCutFeasible ⟨hm_mp, hRep, hConn⟩

/-- Exact feasibility equivalence between the repaired cut-augmented Master Program and the
$n_d$-UFT MIP (under `0 ≤ I.maxLoad` and `∀ i, 0 ≤ I.demand i`, without requiring
`I.demand i ≤ I.maxLoad`). -/
theorem isMPRepairedCutFeasible_iff_exists_isFeasible (hLoad : 0 ≤ I.maxLoad)
    (hDemNonneg : ∀ i : M, 0 ≤ I.demand i) :
    I.IsMPRepairedCutFeasible m ↔
      ∃ f : M → Node M H × Node M H → ℝ, I.IsFeasible (m.withFlow f) := by
  constructor
  · exact exists_flow_isFeasible_of_isMPRepairedCutFeasible
  · rintro ⟨f, hf⟩
    rw [isMPRepairedCutFeasible_def]
    exact ⟨by simpa using isMPFeasible_toMPSolution_of_isFeasible hf,
      by simpa using satisfiesRepairedCapacityCuts_toMPSolution_of_isFeasible hf hLoad hDemNonneg,
      by simpa using satisfiesConnectivityCuts_toMPSolution_of_isFeasible hf⟩

/-- Exact optimality equivalence between the repaired cut-augmented Master Program and the
$n_d$-UFT MIP (under `0 ≤ I.maxLoad` and `∀ i, 0 ≤ I.demand i`, without requiring
`I.demand i ≤ I.maxLoad`). -/
theorem isMPRepairedCutOptimal_iff_exists_isOptimal (hLoad : 0 ≤ I.maxLoad)
    (hDemNonneg : ∀ i : M, 0 ≤ I.demand i) :
    I.IsMPRepairedCutOptimal m ↔
      ∃ f : M → Node M H × Node M H → ℝ, I.IsOptimal (m.withFlow f) := by
  constructor
  · intro hm
    rw [isMPRepairedCutOptimal_def] at hm
    obtain ⟨f, hf⟩ := exists_flow_isFeasible_of_isMPRepairedCutFeasible hm.1
    refine ⟨f, ?_⟩
    rw [isOptimal_def]
    refine ⟨hf, fun s' hs' ↦ ?_⟩
    have hm' : I.IsMPRepairedCutFeasible s'.toMPSolution :=
      (isMPRepairedCutFeasible_iff_exists_isFeasible hLoad hDemNonneg).mpr
        ⟨s'.f, by simpa using hs'⟩
    calc I.objective s' = I.mpObjective s'.toMPSolution := (mpObjective_toMPSolution I s').symm
      _ ≤ I.mpObjective m := hm.2 s'.toMPSolution hm'
      _ = I.objective (m.withFlow f) := mpObjective_eq_objective I m f
  · rintro ⟨f, hf⟩
    rw [isOptimal_def] at hf; rw [isMPRepairedCutOptimal_def]
    refine ⟨(isMPRepairedCutFeasible_iff_exists_isFeasible hLoad hDemNonneg).mpr ⟨f, hf.1⟩,
      fun m' hm' ↦ ?_⟩
    obtain ⟨f', hf'⟩ := exists_flow_isFeasible_of_isMPRepairedCutFeasible hm'
    calc I.mpObjective m' = I.objective (m'.withFlow f') := mpObjective_eq_objective I m' f'
      _ ≤ I.objective (m.withFlow f) := hf.2 (m'.withFlow f') hf'
      _ = I.mpObjective m := (mpObjective_eq_objective I m f).symm

/-- Exact feasibility equivalence between the literal cut-augmented Master Program and the
$n_d$-UFT MIP (under `0 ≤ I.maxLoad` and `0 ≤ I.demand i ≤ I.maxLoad`; see
`README.md#formalization-notes` for why
literal Eq. (14) requires `I.demand i ≤ I.maxLoad` and `0 ≤ I.demand i`). -/
theorem isMPCutFeasible_iff_exists_isFeasible (hLoad : 0 ≤ I.maxLoad)
    (hDemNonneg : ∀ i : M, 0 ≤ I.demand i) (hDemLe : ∀ i : M, I.demand i ≤ I.maxLoad) :
    I.IsMPCutFeasible m ↔ ∃ f : M → Node M H × Node M H → ℝ, I.IsFeasible (m.withFlow f) := by
  constructor
  · exact exists_flow_isFeasible_of_isMPCutFeasible
  · rintro ⟨f, hf⟩
    rw [isMPCutFeasible_def]
    exact ⟨by simpa using isMPFeasible_toMPSolution_of_isFeasible hf,
      by simpa using satisfiesCapacityCuts_toMPSolution_of_isFeasible hf hLoad hDemNonneg hDemLe,
      by simpa using satisfiesConnectivityCuts_toMPSolution_of_isFeasible hf⟩

/-- Exact optimality equivalence between the literal cut-augmented Master Program and the
$n_d$-UFT MIP (under `0 ≤ I.maxLoad` and `0 ≤ I.demand i ≤ I.maxLoad`; see
`README.md#formalization-notes`). -/
theorem isMPCutOptimal_iff_exists_isOptimal (hLoad : 0 ≤ I.maxLoad)
    (hDemNonneg : ∀ i : M, 0 ≤ I.demand i) (hDemLe : ∀ i : M, I.demand i ≤ I.maxLoad) :
    I.IsMPCutOptimal m ↔ ∃ f : M → Node M H × Node M H → ℝ, I.IsOptimal (m.withFlow f) := by
  constructor
  · intro hm
    rw [isMPCutOptimal_def] at hm
    obtain ⟨f, hf⟩ := exists_flow_isFeasible_of_isMPCutFeasible hm.1
    refine ⟨f, ?_⟩
    rw [isOptimal_def]
    refine ⟨hf, fun s' hs' ↦ ?_⟩
    have hm' : I.IsMPCutFeasible s'.toMPSolution :=
      (isMPCutFeasible_iff_exists_isFeasible hLoad hDemNonneg hDemLe).mpr
        ⟨s'.f, by simpa using hs'⟩
    calc I.objective s' = I.mpObjective s'.toMPSolution := (mpObjective_toMPSolution I s').symm
      _ ≤ I.mpObjective m := hm.2 s'.toMPSolution hm'
      _ = I.objective (m.withFlow f) := mpObjective_eq_objective I m f
  · rintro ⟨f, hf⟩
    rw [isOptimal_def] at hf; rw [isMPCutOptimal_def]
    refine ⟨(isMPCutFeasible_iff_exists_isFeasible hLoad hDemNonneg hDemLe).mpr ⟨f, hf.1⟩,
      fun m' hm' ↦ ?_⟩
    obtain ⟨f', hf'⟩ := exists_flow_isFeasible_of_isMPCutFeasible hm'
    calc I.mpObjective m' = I.objective (m'.withFlow f') := mpObjective_eq_objective I m' f'
      _ ≤ I.objective (m.withFlow f) := hf.2 (m'.withFlow f') hf'
      _ = I.mpObjective m := (mpObjective_eq_objective I m f).symm

end UFTInstance

end Equivalence

end Papers.arxiv_2405_04618
