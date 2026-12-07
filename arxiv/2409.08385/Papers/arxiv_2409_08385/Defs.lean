module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Affar, Hugh Medal, "A Successive
   Refinement Algorithm for Tri-Level Stochastic Defender-Attacker Problems with
   Decision-Dependent Probability Distributions", arXiv:2409.08385 (v1),
   https://arxiv.org/abs/2409.08385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.StochasticProgramming.PartitionJensen
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for Tri-Level Stochastic Defender-Attacker Games (`arXiv:2409.08385`)

Core structures and predicates for Samuel Affar and Hugh Medal, *A Successive Refinement Algorithm
for Tri-Level Stochastic Defender-Attacker Problems with Decision-Dependent Probability
Distributions* (`arXiv:2409.08385v1`), connecting directly to
`PaperLib.Optimization.StochasticProgramming.PartitionJensen`:

- **Parametric linear programming recourse (`RecourseLP`)**: second-stage convex domain `domain`,
  fixed equality constraints `mat *ᵥ y = rhs`, parametric variable upper bounds `y ≤ rhsUB ξ`,
  primal feasibility `lpPrimalFeasible`, optimal recourse value `lpRecourse`, Lagrangian lower-bound
  relaxation `lpPenaltyRecourse`, and binary-availability penalty recourse
  `lpBinaryPenaltyRecourse`.
- **Tri-level defender-attacker-operator game (`TriLevelGame`)**: defender feasible region
  `defenderSet`, attacker feasible region `attackerSet`, common finite support `support` inside a
  convex domain `convexDomain`, decision-dependent discrete probability distributions `prob x v`,
  convex third-level recourse function `recourse`, expected recourse `expectedRecourse`, concave
  equivalent predicate `IsConcaveEquivalent`, partition lower/upper bounds `partitionLowerBound` and
  `partitionUpperBound`, attacker optimal and partition objectives `attackerOptimalValue` and
  `attackerPartitionBound`, restricted defender-attacker value `dadRestrictedValue`, minimax value
  `dadMinimaxValue`, and restricted partition lower bound `dadPartitionLowerBound`.
- **Independent discrete components and binary level-selection parameterizations**: product
  probability distributions `IsProductDist`, binary level allocations `binaryLevelAllocation`,
  one-hot budgeted selection feasibility `IsBinarySelectionFeasible`, and bilinear component state
  probabilities `binaryLevelProb`.

## Main declarations

- `Papers.arxiv_2409_08385.RecourseLP`, `Papers.arxiv_2409_08385.lpPrimalFeasible`,
  `Papers.arxiv_2409_08385.lpRecourse`, `Papers.arxiv_2409_08385.lpPenaltyRecourse`,
  `Papers.arxiv_2409_08385.lpBinaryPenaltyRecourse`.
- `Papers.arxiv_2409_08385.TriLevelGame`, `Papers.arxiv_2409_08385.IsConcaveEquivalent`,
  `Papers.arxiv_2409_08385.expectedRecourse`, `Papers.arxiv_2409_08385.partitionLowerBound`,
  `Papers.arxiv_2409_08385.partitionUpperBound`,
  `Papers.arxiv_2409_08385.attackerOptimalValue`,
  `Papers.arxiv_2409_08385.attackerPartitionBound`,
  `Papers.arxiv_2409_08385.dadRestrictedValue`, `Papers.arxiv_2409_08385.dadMinimaxValue`,
  `Papers.arxiv_2409_08385.dadPartitionLowerBound`.
- `Papers.arxiv_2409_08385.IsProductDist`, `Papers.arxiv_2409_08385.binaryLevelAllocation`,
  `Papers.arxiv_2409_08385.IsBinarySelectionFeasible`,
  `Papers.arxiv_2409_08385.binaryLevelProb`.

## Source correspondence

- `main.tex` (`arXiv:2409.08385v1`):
  - Section 3 (`main.tex:235–254`, `(1)` at `main.tex:237–239`, `(2)` and `(2b)`–`(2c)` at
    `main.tex:246–250`): `RecourseLP`, `lpPrimalFeasible`, `lpRecourse`, `TriLevelGame`,
    `expectedRecourse`, `dadMinimaxValue`.
  - Section 4 (`main.tex:256–378`): `IsConcaveEquivalent`, `partitionLowerBound`,
    `partitionUpperBound`, `attackerOptimalValue`, `attackerPartitionBound`, `dadRestrictedValue`,
    `dadPartitionLowerBound`.
  - Section 5.1 (`main.tex:417–436`, `(17)` at `main.tex:424–429`):
    `lpPenaltyRecourse`, `lpBinaryPenaltyRecourse`.
  - Section 6 & 6.1 (`main.tex:460–562`): `IsProductDist`, `binaryLevelAllocation`,
    `IsBinarySelectionFeasible`, `binaryLevelProb`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2409_08385

open scoped BigOperators Matrix
open Optimization

/-! ### 1. Parametric linear programming recourse -/

section LPRecourseDefs

/-- A parametric third-level linear programming recourse problem over second-stage decisions
`y : ι₂ → ℝ`, with fixed linear equalities `mat *ᵥ y = rhs`, convex domain `domain`, and
realization-dependent variable upper bounds `y ≤ rhsUB ξ`. -/
@[ext]
structure RecourseLP (ι₁ ι₂ ι₃ : Type*) [Fintype ι₁] [Fintype ι₂] where
  /-- Second-stage linear objective cost vector. -/
  cost : ι₂ → ℝ
  /-- Fixed equality-constraint matrix. -/
  mat : Matrix ι₁ ι₂ ℝ
  /-- Fixed equality-constraint right-hand side vector. -/
  rhs : ι₁ → ℝ
  /-- Realization-dependent coordinatewise upper bound on second-stage decisions. -/
  rhsUB : (ι₃ → ℝ) → (ι₂ → ℝ)
  /-- Convex domain for second-stage decisions. -/
  domain : Set (ι₂ → ℝ)
  /-- Convexity of `domain`. -/
  convex_domain : Convex ℝ domain

/-- Primal feasibility of a second-stage vector `y` for `RecourseLP` at realization `ξ`:
`y ∈ D.domain`, `D.mat *ᵥ y = D.rhs`, and `y j ≤ D.rhsUB ξ j` for all `j`. -/
@[expose] def lpPrimalFeasible {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₃) (ξ : ι₃ → ℝ) (y : ι₂ → ℝ) : Prop :=
  y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs ∧ ∀ j, y j ≤ D.rhsUB ξ j

lemma lpPrimalFeasible_def {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₃) (ξ : ι₃ → ℝ) (y : ι₂ → ℝ) :
    lpPrimalFeasible D ξ y = (y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs ∧ ∀ j, y j ≤ D.rhsUB ξ j) := rfl

@[simp, grind =] lemma lpPrimalFeasible_iff {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    {D : RecourseLP ι₁ ι₂ ι₃} {ξ : ι₃ → ℝ} {y : ι₂ → ℝ} :
    lpPrimalFeasible D ξ y ↔ y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs ∧ ∀ j, y j ≤ D.rhsUB ξ j := .rfl

/-- Optimal recourse value `inf { D.cost ⬝ᵥ y | lpPrimalFeasible D ξ y }` at realization `ξ`. -/
@[expose] noncomputable def lpRecourse {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₃) (ξ : ι₃ → ℝ) : ℝ :=
  sInf ((D.cost ⬝ᵥ ·) '' {y : ι₂ → ℝ | lpPrimalFeasible D ξ y})

lemma lpRecourse_def {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₃) (ξ : ι₃ → ℝ) :
    lpRecourse D ξ = sInf ((D.cost ⬝ᵥ ·) '' {y : ι₂ → ℝ | lpPrimalFeasible D ξ y}) := rfl

@[simp, grind =] lemma lpRecourse_apply {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₃) (ξ : ι₃ → ℝ) :
    lpRecourse D ξ = sInf ((D.cost ⬝ᵥ ·) '' {y : ι₂ → ℝ | lpPrimalFeasible D ξ y}) := rfl

/-- Lagrangian relaxation of `lpRecourse` dualizing the upper-bound constraints `y ≤ D.rhsUB ξ`
with nonnegative multiplier weights `M : ι₂ → ℝ` over the fixed-constraint set
`{y ∈ D.domain | D.mat *ᵥ y = D.rhs}`. -/
@[expose] noncomputable def lpPenaltyRecourse {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₃) (M : ι₂ → ℝ) (ξ : ι₃ → ℝ) : ℝ :=
  sInf ((fun y ↦ D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB ξ)) ''
    {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs})

lemma lpPenaltyRecourse_def {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₃) (M : ι₂ → ℝ) (ξ : ι₃ → ℝ) :
    lpPenaltyRecourse D M ξ = sInf ((fun y ↦ D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB ξ)) ''
      {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}) := rfl

@[simp, grind =] lemma lpPenaltyRecourse_apply {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₃) (M : ι₂ → ℝ) (ξ : ι₃ → ℝ) :
    lpPenaltyRecourse D M ξ = sInf ((fun y ↦ D.cost ⬝ᵥ y + M ⬝ᵥ (y - D.rhsUB ξ)) ''
      {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}) := rfl

/-- Cormican–Morton–Wood binary-availability penalty recourse over
`{y ∈ D.domain | D.mat *ᵥ y = D.rhs}` for component-indexed decisions `y : ι₂ → ℝ` and availability
vector `ξ : ι₂ → ℝ`, adding the linearized failure penalty `∑ j, M j * (1 - ξ j) * y j`. When `M`
upper-bounds optimal dual multipliers of `y j ≤ cap j * ξ j` on `D.domain ⊆ [0, cap]`, this
function is concave on `ℝ^ι₂` and equals `lpRecourse D ξ` at every binary `ξ ∈ {0, 1}^ι₂`. -/
@[expose] noncomputable def lpBinaryPenaltyRecourse {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₂) (M : ι₂ → ℝ) (ξ : ι₂ → ℝ) : ℝ :=
  sInf ((fun y ↦ D.cost ⬝ᵥ y + ∑ j : ι₂, M j * (1 - ξ j) * y j) ''
    {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs})

lemma lpBinaryPenaltyRecourse_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₂) (M : ι₂ → ℝ) (ξ : ι₂ → ℝ) :
    lpBinaryPenaltyRecourse D M ξ =
      sInf ((fun y ↦ D.cost ⬝ᵥ y + ∑ j : ι₂, M j * (1 - ξ j) * y j) ''
        {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}) := rfl

@[simp, grind =] lemma lpBinaryPenaltyRecourse_apply {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (D : RecourseLP ι₁ ι₂ ι₂) (M : ι₂ → ℝ) (ξ : ι₂ → ℝ) :
    lpBinaryPenaltyRecourse D M ξ =
      sInf ((fun y ↦ D.cost ⬝ᵥ y + ∑ j : ι₂, M j * (1 - ξ j) * y j) ''
        {y : ι₂ → ℝ | y ∈ D.domain ∧ D.mat *ᵥ y = D.rhs}) := rfl

end LPRecourseDefs

/-! ### 2. Tri-level stochastic defender-attacker-operator game and partition bounds -/

section TriLevelGameDefs

/-- A tri-level stochastic defender-attacker-operator minimax game with decision-dependent discrete
probability distributions over a finite support `support : Finset E` inside a convex ambient set
`convexDomain : Set E`. -/
@[ext]
structure TriLevelGame (Def Att E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- Defender feasible set. -/
  defenderSet : Set Def
  /-- Attacker feasible set. -/
  attackerSet : Set Att
  /-- Common finite support covering all feasible defender-attacker distributions. -/
  support : Finset E
  /-- Convex ambient domain containing `support`. -/
  convexDomain : Set E
  /-- Decision-dependent probability mass function `prob x v : E → ℝ`. -/
  prob : Def → Att → E → ℝ
  /-- Third-level operator recourse objective `recourse : E → ℝ`. -/
  recourse : E → ℝ
  /-- Convexity of `convexDomain`. -/
  convex_domain : Convex ℝ convexDomain
  /-- Inclusion `(support : Set E) ⊆ convexDomain`. -/
  support_subset : (support : Set E) ⊆ convexDomain
  /-- Every feasible pair `(x, v)` induces a probability distribution on `support`. -/
  isFiniteProbDist : ∀ x ∈ defenderSet, ∀ v ∈ attackerSet, IsFiniteProbDist support (prob x v)
  /-- Convexity of `recourse` on `convexDomain`. -/
  convexOn_recourse : ConvexOn ℝ convexDomain recourse

/-- A function `Qtilde : E → ℝ` is a concave equivalent recourse function for `G` if `Qtilde` is
concave on `G.convexDomain` and agrees with `G.recourse` at every point of `G.support`. -/
@[expose] def IsConcaveEquivalent {Def Att E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : TriLevelGame Def Att E) (Qtilde : E → ℝ) : Prop :=
  ConcaveOn ℝ G.convexDomain Qtilde ∧ ∀ ξ ∈ G.support, Qtilde ξ = G.recourse ξ

lemma isConcaveEquivalent_def {Def Att E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : TriLevelGame Def Att E) (Qtilde : E → ℝ) :
    IsConcaveEquivalent G Qtilde =
      (ConcaveOn ℝ G.convexDomain Qtilde ∧ ∀ ξ ∈ G.support, Qtilde ξ = G.recourse ξ) := rfl

@[simp, grind =] lemma isConcaveEquivalent_iff {Def Att E : Type*} [AddCommGroup E] [Module ℝ E]
    {G : TriLevelGame Def Att E} {Qtilde : E → ℝ} :
    IsConcaveEquivalent G Qtilde ↔
      ConcaveOn ℝ G.convexDomain Qtilde ∧ ∀ ξ ∈ G.support, Qtilde ξ = G.recourse ξ := .rfl

section Evaluation

variable {Def Att E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Expected recourse `∑ ξ ∈ G.support, G.prob x v ξ * G.recourse ξ` at decisions `(x, v)`. -/
@[expose] def expectedRecourse (G : TriLevelGame Def Att E) (x : Def) (v : Att) : ℝ :=
  finiteExpect G.support (G.prob x v) G.recourse

lemma expectedRecourse_def (G : TriLevelGame Def Att E) (x : Def) (v : Att) :
    expectedRecourse G x v = finiteExpect G.support (G.prob x v) G.recourse := rfl

@[simp, grind =] lemma expectedRecourse_apply (G : TriLevelGame Def Att E) (x : Def) (v : Att) :
    expectedRecourse G x v = finiteExpect G.support (G.prob x v) G.recourse := rfl

/-- Partition-aggregated expected recourse lower bound evaluated at conditional cell means across
`Φ : Finpartition G.support`. -/
@[expose] noncomputable def partitionLowerBound [DecidableEq E] (G : TriLevelGame Def Att E)
    (Φ : Finpartition G.support) (x : Def) (v : Att) : ℝ :=
  partitionBound (G.prob x v) G.recourse Φ

lemma partitionLowerBound_def [DecidableEq E] (G : TriLevelGame Def Att E)
    (Φ : Finpartition G.support) (x : Def) (v : Att) :
    partitionLowerBound G Φ x v = partitionBound (G.prob x v) G.recourse Φ := rfl

@[simp, grind =] lemma partitionLowerBound_apply [DecidableEq E] (G : TriLevelGame Def Att E)
    (Φ : Finpartition G.support) (x : Def) (v : Att) :
    partitionLowerBound G Φ x v = partitionBound (G.prob x v) G.recourse Φ := rfl

/-- Partition-aggregated expected recourse upper bound using a concave equivalent recourse function
`Qtilde` across `Φ : Finpartition G.support`. -/
@[expose] noncomputable def partitionUpperBound [DecidableEq E] (G : TriLevelGame Def Att E)
    (Qtilde : E → ℝ) (Φ : Finpartition G.support) (x : Def) (v : Att) : ℝ :=
  partitionBound (G.prob x v) Qtilde Φ

lemma partitionUpperBound_def [DecidableEq E] (G : TriLevelGame Def Att E)
    (Qtilde : E → ℝ) (Φ : Finpartition G.support) (x : Def) (v : Att) :
    partitionUpperBound G Qtilde Φ x v = partitionBound (G.prob x v) Qtilde Φ := rfl

@[simp, grind =] lemma partitionUpperBound_apply [DecidableEq E] (G : TriLevelGame Def Att E)
    (Qtilde : E → ℝ) (Φ : Finpartition G.support) (x : Def) (v : Att) :
    partitionUpperBound G Qtilde Φ x v = partitionBound (G.prob x v) Qtilde Φ := rfl

/-- Attacker's optimal expected recourse value `sSup ((expectedRecourse G x) '' G.attackerSet)` for
a fixed defender decision `x`. -/
@[expose] noncomputable def attackerOptimalValue (G : TriLevelGame Def Att E) (x : Def) : ℝ :=
  sSup ((expectedRecourse G x) '' G.attackerSet)

lemma attackerOptimalValue_def (G : TriLevelGame Def Att E) (x : Def) :
    attackerOptimalValue G x = sSup ((expectedRecourse G x) '' G.attackerSet) := rfl

@[simp, grind =] lemma attackerOptimalValue_apply (G : TriLevelGame Def Att E) (x : Def) :
    attackerOptimalValue G x = sSup ((expectedRecourse G x) '' G.attackerSet) := rfl

/-- Attacker's partition-approximated objective
`sSup ((partitionUpperBound G Qtilde Φ x) '' G.attackerSet)` using a concave equivalent `Qtilde`. -/
@[expose] noncomputable def attackerPartitionBound [DecidableEq E] (G : TriLevelGame Def Att E)
    (Qtilde : E → ℝ) (Φ : Finpartition G.support) (x : Def) : ℝ :=
  sSup ((partitionUpperBound G Qtilde Φ x) '' G.attackerSet)

lemma attackerPartitionBound_def [DecidableEq E] (G : TriLevelGame Def Att E)
    (Qtilde : E → ℝ) (Φ : Finpartition G.support) (x : Def) :
    attackerPartitionBound G Qtilde Φ x =
      sSup ((partitionUpperBound G Qtilde Φ x) '' G.attackerSet) := rfl

@[simp, grind =] lemma attackerPartitionBound_apply [DecidableEq E] (G : TriLevelGame Def Att E)
    (Qtilde : E → ℝ) (Φ : Finpartition G.support) (x : Def) :
    attackerPartitionBound G Qtilde Φ x =
      sSup ((partitionUpperBound G Qtilde Φ x) '' G.attackerSet) := rfl

/-- Restricted defender-attacker minimax value
`sInf ((fun x ↦ sSup ((expectedRecourse G x) '' Vbar)) '' G.defenderSet)` over an attacker plan
subset `Vbar`. -/
@[expose] noncomputable def dadRestrictedValue (G : TriLevelGame Def Att E) (Vbar : Set Att) : ℝ :=
  sInf ((fun x ↦ sSup ((expectedRecourse G x) '' Vbar)) '' G.defenderSet)

lemma dadRestrictedValue_def (G : TriLevelGame Def Att E) (Vbar : Set Att) :
    dadRestrictedValue G Vbar =
      sInf ((fun x ↦ sSup ((expectedRecourse G x) '' Vbar)) '' G.defenderSet) := rfl

@[simp, grind =] lemma dadRestrictedValue_apply (G : TriLevelGame Def Att E) (Vbar : Set Att) :
    dadRestrictedValue G Vbar =
      sInf ((fun x ↦ sSup ((expectedRecourse G x) '' Vbar)) '' G.defenderSet) := rfl

/-- Full tri-level defender-attacker minimax optimal value `dadRestrictedValue G G.attackerSet`. -/
@[expose] noncomputable def dadMinimaxValue (G : TriLevelGame Def Att E) : ℝ :=
  dadRestrictedValue G G.attackerSet

lemma dadMinimaxValue_def (G : TriLevelGame Def Att E) :
    dadMinimaxValue G = dadRestrictedValue G G.attackerSet := rfl

@[simp, grind =] lemma dadMinimaxValue_apply (G : TriLevelGame Def Att E) :
    dadMinimaxValue G = dadRestrictedValue G G.attackerSet := rfl

/-- Restricted defender-attacker partition lower bound
`sInf ((fun x ↦ sSup ((partitionLowerBound G Φ x) '' Vbar)) '' G.defenderSet)`. -/
@[expose] noncomputable def dadPartitionLowerBound [DecidableEq E] (G : TriLevelGame Def Att E)
    (Vbar : Set Att) (Φ : Finpartition G.support) : ℝ :=
  sInf ((fun x ↦ sSup ((partitionLowerBound G Φ x) '' Vbar)) '' G.defenderSet)

lemma dadPartitionLowerBound_def [DecidableEq E] (G : TriLevelGame Def Att E)
    (Vbar : Set Att) (Φ : Finpartition G.support) :
    dadPartitionLowerBound G Vbar Φ =
      sInf ((fun x ↦ sSup ((partitionLowerBound G Φ x) '' Vbar)) '' G.defenderSet) := rfl

@[simp, grind =] lemma dadPartitionLowerBound_apply [DecidableEq E] (G : TriLevelGame Def Att E)
    (Vbar : Set Att) (Φ : Finpartition G.support) :
    dadPartitionLowerBound G Vbar Φ =
      sInf ((fun x ↦ sSup ((partitionLowerBound G Φ x) '' Vbar)) '' G.defenderSet) := rfl

end Evaluation

end TriLevelGameDefs

/-! ### 3. Independent discrete components and binary level-selection parameterizations -/

section ComponentParameterizationDefs

/-- Mutual statistical independence of discrete component distributions:
`p x v ξ = ∏ k : K, f k x v (ξ k)` for every decision pair `(x, v)` and outcome vector `ξ`. -/
@[expose] def IsProductDist {K Def Att : Type*} [Fintype K] {σ : K → Type*}
    (f : (k : K) → Def → Att → σ k → ℝ) (p : Def → Att → ((k : K) → σ k) → ℝ) : Prop :=
  ∀ x v ξ, p x v ξ = ∏ k : K, f k x v (ξ k)

lemma isProductDist_def {K Def Att : Type*} [Fintype K] {σ : K → Type*}
    (f : (k : K) → Def → Att → σ k → ℝ) (p : Def → Att → ((k : K) → σ k) → ℝ) :
    IsProductDist f p = (∀ x v ξ, p x v ξ = ∏ k : K, f k x v (ξ k)) := rfl

@[simp, grind =] lemma isProductDist_iff {K Def Att : Type*} [Fintype K] {σ : K → Type*}
    {f : (k : K) → Def → Att → σ k → ℝ} {p : Def → Att → ((k : K) → σ k) → ℝ} :
    IsProductDist f p ↔ ∀ x v ξ, p x v ξ = ∏ k : K, f k x v (ξ k) := .rfl

/-- Resource level allocated to component `k` encoded by binary selection variables
`x : K → Fin (L + 1) → ℝ`: `∑ ℓ : Fin (L + 1), (ℓ : ℝ) * x k ℓ`. -/
@[expose] def binaryLevelAllocation {K : Type*} (L : ℕ) (x : K → Fin (L + 1) → ℝ) (k : K) : ℝ :=
  ∑ ℓ : Fin (L + 1), (ℓ : ℝ) * x k ℓ

lemma binaryLevelAllocation_def {K : Type*} (L : ℕ) (x : K → Fin (L + 1) → ℝ) (k : K) :
    binaryLevelAllocation L x k = ∑ ℓ : Fin (L + 1), (ℓ : ℝ) * x k ℓ := rfl

@[simp, grind =] lemma binaryLevelAllocation_apply {K : Type*} (L : ℕ) (x : K → Fin (L + 1) → ℝ)
    (k : K) : binaryLevelAllocation L x k = ∑ ℓ : Fin (L + 1), (ℓ : ℝ) * x k ℓ := rfl

/-- One-hot binary selection feasibility with total resource budget `B`: each `x k ℓ ∈ {0, 1}`,
`∑ ℓ, x k ℓ = 1` for every component `k`, and `∑ k, binaryLevelAllocation L x k ≤ B`. -/
@[expose] def IsBinarySelectionFeasible {K : Type*} [Fintype K] (L : ℕ) (B : ℝ)
    (x : K → Fin (L + 1) → ℝ) : Prop :=
  (∀ k ℓ, x k ℓ = 0 ∨ x k ℓ = 1) ∧
  (∀ k, ∑ ℓ : Fin (L + 1), x k ℓ = 1) ∧
  ∑ k : K, binaryLevelAllocation L x k ≤ B

lemma isBinarySelectionFeasible_def {K : Type*} [Fintype K] (L : ℕ) (B : ℝ)
    (x : K → Fin (L + 1) → ℝ) :
    IsBinarySelectionFeasible L B x =
      ((∀ k ℓ, x k ℓ = 0 ∨ x k ℓ = 1) ∧
        (∀ k, ∑ ℓ : Fin (L + 1), x k ℓ = 1) ∧
        ∑ k : K, binaryLevelAllocation L x k ≤ B) := rfl

@[simp, grind =] lemma isBinarySelectionFeasible_iff {K : Type*} [Fintype K] {L : ℕ} {B : ℝ}
    {x : K → Fin (L + 1) → ℝ} :
    IsBinarySelectionFeasible L B x ↔
      (∀ k ℓ, x k ℓ = 0 ∨ x k ℓ = 1) ∧
      (∀ k, ∑ ℓ : Fin (L + 1), x k ℓ = 1) ∧
      ∑ k : K, binaryLevelAllocation L x k ≤ B := .rfl

/-- Bilinear state-probability formula for component `k` at outcome `ω` under binary defender and
attacker level-selection variables: `∑ ℓ, ∑ ℓ', f k ω ℓ ℓ' * x k ℓ * v k ℓ'`. -/
@[expose] def binaryLevelProb {K σ : Type*} (L L' : ℕ)
    (f : K → σ → Fin (L + 1) → Fin (L' + 1) → ℝ)
    (x : K → Fin (L + 1) → ℝ) (v : K → Fin (L' + 1) → ℝ) (k : K) (ω : σ) : ℝ :=
  ∑ ℓ : Fin (L + 1), ∑ ℓ' : Fin (L' + 1), f k ω ℓ ℓ' * x k ℓ * v k ℓ'

lemma binaryLevelProb_def {K σ : Type*} (L L' : ℕ)
    (f : K → σ → Fin (L + 1) → Fin (L' + 1) → ℝ)
    (x : K → Fin (L + 1) → ℝ) (v : K → Fin (L' + 1) → ℝ) (k : K) (ω : σ) :
    binaryLevelProb L L' f x v k ω =
      ∑ ℓ : Fin (L + 1), ∑ ℓ' : Fin (L' + 1), f k ω ℓ ℓ' * x k ℓ * v k ℓ' := rfl

@[simp, grind =] lemma binaryLevelProb_apply {K σ : Type*} (L L' : ℕ)
    (f : K → σ → Fin (L + 1) → Fin (L' + 1) → ℝ)
    (x : K → Fin (L + 1) → ℝ) (v : K → Fin (L' + 1) → ℝ) (k : K) (ω : σ) :
    binaryLevelProb L L' f x v k ω =
      ∑ ℓ : Fin (L + 1), ∑ ℓ' : Fin (L' + 1), f k ω ℓ ℓ' * x k ℓ * v k ℓ' := rfl

end ComponentParameterizationDefs

end Papers.arxiv_2409_08385
