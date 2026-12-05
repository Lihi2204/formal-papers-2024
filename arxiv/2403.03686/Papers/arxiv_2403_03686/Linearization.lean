module

/- Source paper attribution (adapted work):
   Adapted from: Laureano F. Escudero, M. Araceli Garín, and Aitziber Unzueta,
   "A methodology for the Cross-dock Door Platforms design under uncertainty",
   arXiv:2403.03686 (v1), https://arxiv.org/abs/2403.03686v1.
   Copyright (c) 2024 Laureano F. Escudero, M. Araceli Garín, and Aitziber Unzueta.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties (CC BY 4.0 Section 5 disclaimer of warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Optimization.IntegerProgramming.MultipleChoiceRLT
public import Papers.arxiv_2403_03686.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linearized Mixed-Integer Programming Reformulation (`LIP`)

This module formalizes the Sherali--Adams level-1 Reformulation--Linearization Technique (RLT1)
mixed-integer linear programming reformulation (`LIP`) of the two-stage stochastic binary quadratic
cross-dock door design problem (`CDDP-TS`), together with its exactness equivalence, continuous LP
relaxation lower bound $z_{LP}$, and exact variable and constraint dimension formulas.

## Main declarations

- **Decision carrier & bilinear lift**: `LIPDecision`, `pairMatrix`, `toLIPDecision`.
- **Linearized objective & RLT1 constraints**: `CrossDockProblem.scenarioLinearCost`,
  `CrossDockProblem.scenarioLIPRecourseCost`, `CrossDockProblem.lipObj`,
  `CrossDockProblem.lipObj_eq_firstStageCost_add_expectedRecourse`,
  `CrossDockProblem.IsScenarioRLTFeasible`, `CrossDockProblem.IsLIPFeasible`,
  `CrossDockProblem.lipFeasibleSet`,
  `CrossDockProblem.IsSecondStageFeasible.isBinaryMultipleChoiceVec_x`,
  `CrossDockProblem.IsSecondStageFeasible.isBinaryMultipleChoiceVec_y`,
  `CrossDockProblem.IsScenarioRLTFeasible.isRLTCoupled`.
- **Exact RLT1 equivalence (`CDDP-TS` vs. `LIP`)**:
  `CrossDockProblem.IsLIPFeasible.v_eq_mul`, `CrossDockProblem.IsLIPFeasible.v_binary`,
  `CrossDockProblem.IsLIPFeasible.v_eq_zero_iff`, `CrossDockProblem.IsLIPFeasible.v_eq_one_iff`,
  `CrossDockProblem.IsLIPFeasible.lipObj_eq_cddpObj`,
  `CrossDockProblem.isLIPFeasible_toLIPDecision_iff`, `CrossDockProblem.lipObj_toLIPDecision`,
  `CrossDockProblem.eq_toLIPDecision_of_isLIPFeasible`,
  `CrossDockProblem.cddpFeasibleEquivLIPFeasible`, `CrossDockProblem.lipFeasibleSet_finite`,
  `CrossDockProblem.lipFeasibleSet_nonempty`, `CrossDockProblem.lipOptVal`,
  `CrossDockProblem.bddBelow_lipObj_image`, `CrossDockProblem.lipOptVal_eq_cddpOptVal`,
  `CrossDockProblem.isMinOn_lip_iff_isMinOn_cddp`, `CrossDockProblem.exists_lip_optimal`.
- **Continuous LP relaxation (`z_LP`)**: `CrossDockProblem.IsFirstStageLPFeasible`,
  `CrossDockProblem.IsSecondStageLPFeasible`, `CrossDockProblem.IsLIPLPRelaxFeasible`,
  `CrossDockProblem.lipLPRelaxFeasibleSet`, `CrossDockProblem.IsLIPFeasible.isLIPLPRelaxFeasible`,
  `CrossDockProblem.lipFeasibleSet_subset_lipLPRelaxFeasibleSet`,
  `CrossDockProblem.lipLPOptVal`, `CrossDockProblem.bddBelow_lipObj_lipLPRelaxFeasibleSet`,
  `CrossDockProblem.lipLPOptVal_le_lipOptVal`, `CrossDockProblem.lipLPOptVal_le_cddpOptVal`.
- **Model dimensions & witnesses**: `CrossDockProblem.lipBinaryVarCount`,
  `CrossDockProblem.lipContVarCount`, `CrossDockProblem.lipConstraintCount`,
  `uniformLIPConstraintCount`, `uniformLIPBinaryVarCount`, `uniformLIPContVarCount`,
  `CrossDockProblem.lipConstraintCount_eq_uniform`,
  `CrossDockProblem.lipBinaryVarCount_eq_uniform`, `CrossDockProblem.lipContVarCount_eq_uniform`,
  `uniformLIPDimensions_I1`, `uniformLIPDimensions_I2`, `uniformLIPDimensions_I4`,
  `uniformLIPDimensions_I6`, `twoDoorExample_lip_witness`.

## Source correspondence

Corresponds to Section 3, `\eqref{LIP-obj}`, `\eqref{LIP-cons}`
(`\eqref{LIP1}`–`\eqref{LIP4}`), and Section 6.2 of
`arXiv:2403.03686v1`. In the introductory prose of Section 3 preceding `\eqref{LIP-obj}`,
$v_{minj}$, $\mathcal{I}^\omega \cup \{0\}$, $\mathcal{J}^\omega \cup \{0\}$, $y_{nj}$, and
$x_{mi}$ abbreviate the full indices $v_{minj}^\omega$, $\mathcal{I}_m^\omega \cup \{0\}$,
$\mathcal{J}_n^\omega \cup \{0\}$, $y_{nj}^\omega$, and $x_{mi}^\omega$ written in
`\eqref{LIP-obj}`–`\eqref{LIP-cons}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_03686

open Optimization

/-! ### 1. LIP decision carrier, linearized objective, and RLT1 coupling constraints -/

/-- Complete decision for the linearized mixed-integer programming reformulation (`LIP`), pairing
a two-stage `CDDP-TS` decision `base` with continuous RLT1 product variables `v`. -/
@[ext]
structure LIPDecision (I J Ω : Type*) (KStrip : I → Type*) (KStack : J → Type*)
    (M N : Ω → Type*) where
  /-- Underlying first- and second-stage decision variables $(\alpha, \beta, \alpha_0, \beta_0,
  x, y)$. -/
  base : CDDPDecision I J Ω KStrip KStack M N
  /-- Continuous RLT1 linearization variables $v_{minj}^\omega$ representing the products
  $x_{mi}^\omega y_{nj}^\omega$, with `none` denoting outsourcing doors $0$. -/
  v : ∀ ω : Ω, M ω → Option I → N ω → Option J → ℝ

/-- Matrix $(v_{minj}^\omega)_{i, j}$ of RLT1 product variables for a fixed origin-destination
pair $(m, n)$ in scenario $\omega$. -/
def pairMatrix {I J Mω Nω : Type*} (vω : Mω → Option I → Nω → Option J → ℝ)
    (m : Mω) (n : Nω) : Matrix (Option I) (Option J) ℝ :=
  Matrix.of fun i j ↦ vω m i n j

lemma pairMatrix_def {I J Mω Nω : Type*} (vω : Mω → Option I → Nω → Option J → ℝ)
    (m : Mω) (n : Nω) :
    pairMatrix vω m n = Matrix.of fun i j ↦ vω m i n j := rfl

@[simp, grind =] lemma pairMatrix_apply {I J Mω Nω : Type*}
    (vω : Mω → Option I → Nω → Option J → ℝ) (m : Mω) (n : Nω)
    (i : Option I) (j : Option J) :
    pairMatrix vω m n i j = vω m i n j := rfl

/-- Canonical bilinear lift of a `CDDP-TS` decision `d` to a `LIP` decision setting
$v_{minj}^\omega = x_{mi}^\omega y_{nj}^\omega$. -/
def toLIPDecision {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*}
    {M N : Ω → Type*} (d : CDDPDecision I J Ω KStrip KStack M N) :
    LIPDecision I J Ω KStrip KStack M N where
  base := d
  v ω m i n j := (d.secondStage ω).x m i * (d.secondStage ω).y n j

lemma toLIPDecision_def {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*}
    {M N : Ω → Type*} (d : CDDPDecision I J Ω KStrip KStack M N) :
    toLIPDecision d =
      { base := d, v := fun ω m i n j ↦ (d.secondStage ω).x m i * (d.secondStage ω).y n j } := rfl

@[simp, grind =] lemma toLIPDecision_base {I J Ω : Type*} {KStrip : I → Type*}
    {KStack : J → Type*} {M N : Ω → Type*} (d : CDDPDecision I J Ω KStrip KStack M N) :
    (toLIPDecision d).base = d := rfl

@[simp, grind =] lemma toLIPDecision_v {I J Ω : Type*} {KStrip : I → Type*}
    {KStack : J → Type*} {M N : Ω → Type*} (d : CDDPDecision I J Ω KStrip KStack M N)
    (ω : Ω) (m : M ω) (i : Option I) (n : N ω) (j : Option J) :
    (toLIPDecision d).v ω m i n j = (d.secondStage ω).x m i * (d.secondStage ω).y n j := rfl

/-- The `(m, n)` pair matrix of `toLIPDecision d` in scenario `ω` equals the outer-product matrix
of `(d.secondStage ω).x m` and `(d.secondStage ω).y n`. -/
theorem pairMatrix_toLIPDecision {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*}
    {M N : Ω → Type*} (d : CDDPDecision I J Ω KStrip KStack M N)
    (ω : Ω) (m : M ω) (n : N ω) :
    pairMatrix ((toLIPDecision d).v ω) m n =
      outerProdMatrix ((d.secondStage ω).x m) ((d.secondStage ω).y n) := by
  ext i j
  simp only [pairMatrix_apply, toLIPDecision_v, outerProdMatrix_apply]

namespace CrossDockProblem

section LIPObjective

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)

/-- Scenario linearized node-to-door handling cost
$\sum_m \sum_{i \in \mathcal{I}_m^\omega \cup \{0\}} \sum_n
\sum_{j \in \mathcal{J}_n^\omega \cup \{0\}} G_{minj}^\omega v_{minj}^\omega$. -/
noncomputable def scenarioLinearCost [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (vω : M ω → Option I → N ω → Option J → ℝ) : ℝ :=
  ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
    P.G ω m i n j * vω m i n j

lemma scenarioLinearCost_def [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (vω : M ω → Option I → N ω → Option J → ℝ) :
    P.scenarioLinearCost ω vω =
      ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
        P.G ω m i n j * vω m i n j := rfl

@[simp, grind =] lemma scenarioLinearCost_apply [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (vω : M ω → Option I → N ω → Option J → ℝ) :
    P.scenarioLinearCost ω vω =
      ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
        P.G ω m i n j * vω m i n j := rfl

/-- Total second-stage scenario recourse cost in model `LIP`, combining the scenario outsourcing
penalty and the linearized handling cost. -/
noncomputable def scenarioLIPRecourseCost [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (sa : ScenarioAssignment I J (M ω) (N ω))
    (vω : M ω → Option I → N ω → Option J → ℝ) : ℝ :=
  P.scenarioOutsourceCost sa + P.scenarioLinearCost ω vω

lemma scenarioLIPRecourseCost_def [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (sa : ScenarioAssignment I J (M ω) (N ω))
    (vω : M ω → Option I → N ω → Option J → ℝ) :
    P.scenarioLIPRecourseCost ω sa vω =
      P.scenarioOutsourceCost sa + P.scenarioLinearCost ω vω := rfl

@[simp, grind =] lemma scenarioLIPRecourseCost_apply [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (sa : ScenarioAssignment I J (M ω) (N ω))
    (vω : M ω → Option I → N ω → Option J → ℝ) :
    P.scenarioLIPRecourseCost ω sa vω =
      P.scenarioOutsourceCost sa + P.scenarioLinearCost ω vω := rfl

section FullLIPObjective

variable [Fintype I] [Fintype J] [Fintype Ω] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Full two-stage objective function of model `LIP`, combining first-stage door construction
costs, expected outsourcing penalty, and expected linearized node-to-door handling costs. -/
noncomputable def lipObj (ld : LIPDecision I J Ω KStrip KStack M N) : ℝ :=
  P.firstStageCost ld.base.firstStage +
    (∑ ω : Ω, P.w ω * P.scenarioOutsourceCost (ld.base.secondStage ω)) +
    (∑ ω : Ω, P.w ω * P.scenarioLinearCost ω (ld.v ω))

lemma lipObj_def (ld : LIPDecision I J Ω KStrip KStack M N) :
    P.lipObj ld = P.firstStageCost ld.base.firstStage +
      (∑ ω : Ω, P.w ω * P.scenarioOutsourceCost (ld.base.secondStage ω)) +
      (∑ ω : Ω, P.w ω * P.scenarioLinearCost ω (ld.v ω)) := rfl

@[simp, grind =] lemma lipObj_apply (ld : LIPDecision I J Ω KStrip KStack M N) :
    P.lipObj ld = P.firstStageCost ld.base.firstStage +
      (∑ ω : Ω, P.w ω * P.scenarioOutsourceCost (ld.base.secondStage ω)) +
      (∑ ω : Ω, P.w ω * P.scenarioLinearCost ω (ld.v ω)) := rfl

/-- Decomposition of `P.lipObj ld` into first-stage construction cost plus expected scenario `LIP`
recourse cost. -/
theorem lipObj_eq_firstStageCost_add_expectedRecourse
    (ld : LIPDecision I J Ω KStrip KStack M N) :
    P.lipObj ld = P.firstStageCost ld.base.firstStage +
      ∑ ω : Ω, P.w ω * P.scenarioLIPRecourseCost ω (ld.base.secondStage ω) (ld.v ω) := by
  simp only [lipObj_apply, scenarioLIPRecourseCost_apply, mul_add, Finset.sum_add_distrib]
  ring

end FullLIPObjective

end LIPObjective

section LIPConstraints

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)

/-- Scenario-level RLT1 coupling constraints for model `LIP`: row-sum marginal equations matching
$x_{mi}^\omega$, column-sum marginal equations matching $y_{nj}^\omega$, unit-interval bounds on
eligible door pairs, and zero normalization outside eligible door pairs. -/
def IsScenarioRLTFeasible [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (sa : ScenarioAssignment I J (M ω) (N ω))
    (vω : M ω → Option I → N ω → Option J → ℝ) : Prop :=
  (∀ m : M ω, ∀ n : N ω, ∀ i ∈ P.eligStripAug ω m,
    ∑ j ∈ P.eligStackAug ω n, vω m i n j = sa.x m i) ∧
  (∀ m : M ω, ∀ n : N ω, ∀ j ∈ P.eligStackAug ω n,
    ∑ i ∈ P.eligStripAug ω m, vω m i n j = sa.y n j) ∧
  ((∀ m : M ω, ∀ i ∈ P.eligStripAug ω m, ∀ n : N ω, ∀ j ∈ P.eligStackAug ω n,
      0 ≤ vω m i n j ∧ vω m i n j ≤ 1) ∧
    (∀ m : M ω, ∀ i : Option I, ∀ n : N ω, ∀ j : Option J,
      ¬ (i ∈ P.eligStripAug ω m ∧ j ∈ P.eligStackAug ω n) → vω m i n j = 0))

lemma isScenarioRLTFeasible_def [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (sa : ScenarioAssignment I J (M ω) (N ω))
    (vω : M ω → Option I → N ω → Option J → ℝ) :
    P.IsScenarioRLTFeasible ω sa vω =
      ((∀ m : M ω, ∀ n : N ω, ∀ i ∈ P.eligStripAug ω m,
          ∑ j ∈ P.eligStackAug ω n, vω m i n j = sa.x m i) ∧
        (∀ m : M ω, ∀ n : N ω, ∀ j ∈ P.eligStackAug ω n,
          ∑ i ∈ P.eligStripAug ω m, vω m i n j = sa.y n j) ∧
        ((∀ m : M ω, ∀ i ∈ P.eligStripAug ω m, ∀ n : N ω, ∀ j ∈ P.eligStackAug ω n,
            0 ≤ vω m i n j ∧ vω m i n j ≤ 1) ∧
          (∀ m : M ω, ∀ i : Option I, ∀ n : N ω, ∀ j : Option J,
            ¬ (i ∈ P.eligStripAug ω m ∧ j ∈ P.eligStackAug ω n) → vω m i n j = 0))) := rfl

@[simp, grind =] lemma isScenarioRLTFeasible_iff [Fintype I] [Fintype J]
    {ω : Ω} [Fintype (M ω)] [Fintype (N ω)]
    {sa : ScenarioAssignment I J (M ω) (N ω)}
    {vω : M ω → Option I → N ω → Option J → ℝ} :
    P.IsScenarioRLTFeasible ω sa vω ↔
      (∀ m : M ω, ∀ n : N ω, ∀ i ∈ P.eligStripAug ω m,
        ∑ j ∈ P.eligStackAug ω n, vω m i n j = sa.x m i) ∧
      (∀ m : M ω, ∀ n : N ω, ∀ j ∈ P.eligStackAug ω n,
        ∑ i ∈ P.eligStripAug ω m, vω m i n j = sa.y n j) ∧
      ((∀ m : M ω, ∀ i ∈ P.eligStripAug ω m, ∀ n : N ω, ∀ j ∈ P.eligStackAug ω n,
          0 ≤ vω m i n j ∧ vω m i n j ≤ 1) ∧
        (∀ m : M ω, ∀ i : Option I, ∀ n : N ω, ∀ j : Option J,
          ¬ (i ∈ P.eligStripAug ω m ∧ j ∈ P.eligStackAug ω n) → vω m i n j = 0)) := Iff.rfl

section ScenarioRLTProjections

variable {P} [Fintype I] [Fintype J] {ω : Ω} [Fintype (M ω)] [Fintype (N ω)]
  {sa : ScenarioAssignment I J (M ω) (N ω)}
  {vω : M ω → Option I → N ω → Option J → ℝ}

/-- Row-sum RLT1 marginal equation $\sum_{j \in \mathcal{J}_n^\omega \cup \{0\}} v_{minj}^\omega =
x_{mi}^\omega$ for eligible strip door $i \in \mathcal{I}_m^\omega \cup \{0\}$. -/
theorem IsScenarioRLTFeasible.sum_eligStackAug_eq_x
    (h : P.IsScenarioRLTFeasible ω sa vω) (m : M ω) (n : N ω) {i : Option I}
    (hi : i ∈ P.eligStripAug ω m) :
    ∑ j ∈ P.eligStackAug ω n, vω m i n j = sa.x m i :=
  h.1 m n i hi

/-- Column-sum RLT1 marginal equation
$\sum_{i \in \mathcal{I}_m^\omega \cup \{0\}} v_{minj}^\omega = y_{nj}^\omega$ for eligible stack
door $j \in \mathcal{J}_n^\omega \cup \{0\}$. -/
theorem IsScenarioRLTFeasible.sum_eligStripAug_eq_y
    (h : P.IsScenarioRLTFeasible ω sa vω) (m : M ω) (n : N ω) {j : Option J}
    (hj : j ∈ P.eligStackAug ω n) :
    ∑ i ∈ P.eligStripAug ω m, vω m i n j = sa.y n j :=
  h.2.1 m n j hj

/-- Unit-interval bounds $0 \le v_{minj}^\omega \le 1$ on eligible door pairs. -/
theorem IsScenarioRLTFeasible.v_bounds_elig
    (h : P.IsScenarioRLTFeasible ω sa vω) (m : M ω) {i : Option I}
    (hi : i ∈ P.eligStripAug ω m) (n : N ω) {j : Option J} (hj : j ∈ P.eligStackAug ω n) :
    0 ≤ vω m i n j ∧ vω m i n j ≤ 1 :=
  h.2.2.1 m i hi n j hj

/-- Zero normalization $v_{minj}^\omega = 0$ outside joint eligible door pairs. -/
theorem IsScenarioRLTFeasible.v_zero_not_elig
    (h : P.IsScenarioRLTFeasible ω sa vω) (m : M ω) (i : Option I) (n : N ω) (j : Option J)
    (hNot : ¬ (i ∈ P.eligStripAug ω m ∧ j ∈ P.eligStackAug ω n)) :
    vω m i n j = 0 :=
  h.2.2.2 m i n j hNot

/-- If $i \notin \mathcal{I}_m^\omega \cup \{0\}$, then $v_{minj}^\omega = 0$. -/
theorem IsScenarioRLTFeasible.v_zero_of_not_eligStripAug
    (h : P.IsScenarioRLTFeasible ω sa vω) (m : M ω) {i : Option I}
    (hi : i ∉ P.eligStripAug ω m) (n : N ω) (j : Option J) :
    vω m i n j = 0 :=
  h.v_zero_not_elig m i n j fun hBoth ↦ hi hBoth.1

/-- If $j \notin \mathcal{J}_n^\omega \cup \{0\}$, then $v_{minj}^\omega = 0$. -/
theorem IsScenarioRLTFeasible.v_zero_of_not_eligStackAug
    (h : P.IsScenarioRLTFeasible ω sa vω) (m : M ω) (i : Option I) (n : N ω) {j : Option J}
    (hj : j ∉ P.eligStackAug ω n) :
    vω m i n j = 0 :=
  h.v_zero_not_elig m i n j fun hBoth ↦ hj hBoth.2

/-- Every coordinate $v_{minj}^\omega$ of an RLT1-feasible array lies in `[0, 1]`. -/
theorem IsScenarioRLTFeasible.v_bounds
    (h : P.IsScenarioRLTFeasible ω sa vω) (m : M ω) (i : Option I) (n : N ω) (j : Option J) :
    0 ≤ vω m i n j ∧ vω m i n j ≤ 1 := by
  by_cases hElig : i ∈ P.eligStripAug ω m ∧ j ∈ P.eligStackAug ω n
  · exact h.v_bounds_elig m hElig.1 n hElig.2
  · rw [h.v_zero_not_elig m i n j hElig]
    exact ⟨le_rfl, zero_le_one⟩

/-- Under scenario RLT1 feasibility, `P.scenarioLinearCost ω vω` agrees with the full sum over all
`Option I` and `Option J`. -/
theorem IsScenarioRLTFeasible.scenarioLinearCost_eq_sum_univ
    (h : P.IsScenarioRLTFeasible ω sa vω) :
    P.scenarioLinearCost ω vω =
      ∑ m : M ω, ∑ i : Option I, ∑ n : N ω, ∑ j : Option J,
        P.G ω m i n j * vω m i n j := by
  rw [scenarioLinearCost_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hOuter :
      ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
          P.G ω m i n j * vω m i n j =
        ∑ i : Option I, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
          P.G ω m i n j * vω m i n j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    exact Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [h.v_zero_of_not_eligStripAug m hi n j, mul_zero]
  rw [hOuter]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [h.v_zero_of_not_eligStackAug m i n hj, mul_zero]

/-- Under scenario RLT1 feasibility, `P.scenarioLinearCost ω vω` decomposes as the sum over
`(m, n)` of `bilinearSum` against `pairMatrix vω m n`. -/
theorem IsScenarioRLTFeasible.scenarioLinearCost_eq_sum_bilinearSum
    (h : P.IsScenarioRLTFeasible ω sa vω) :
    P.scenarioLinearCost ω vω =
      ∑ m : M ω, ∑ n : N ω,
        bilinearSum (Matrix.of fun i j ↦ P.G ω m i n j) (pairMatrix vω m n) := by
  rw [h.scenarioLinearCost_eq_sum_univ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [bilinearSum_apply, Matrix.of_apply, pairMatrix_apply]

/-- Helper establishing `IsRLTCoupled (sa.x m) (sa.y n) (pairMatrix vω m n)` from scenario RLT1
feasibility whenever `sa.x m` and `sa.y n` vanish outside their augmented eligible door sets. -/
private lemma isRLTCoupled_pairMatrix_of_zero_outside
    (h : P.IsScenarioRLTFeasible ω sa vω) (m : M ω) (n : N ω)
    (hxZero : ∀ i ∉ P.eligStripAug ω m, sa.x m i = 0)
    (hyZero : ∀ j ∉ P.eligStackAug ω n, sa.y n j = 0) :
    IsRLTCoupled (sa.x m) (sa.y n) (pairMatrix vω m n) := by
  rw [isRLTCoupled_iff, PaperLib.UnitCommitment.isUnitBoxMatrix_iff]
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · simpa only [pairMatrix_apply] using h.v_bounds m i n j
  · ext i
    rw [PaperLib.UnitCommitment.rowSum_apply]
    simp only [pairMatrix_apply]
    by_cases hi : i ∈ P.eligStripAug ω m
    · rw [← h.sum_eligStackAug_eq_x m n hi]
      exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
        h.v_zero_of_not_eligStackAug m i n hj).symm
    · rw [hxZero i hi]
      exact Finset.sum_eq_zero fun j _ ↦ h.v_zero_of_not_eligStripAug m hi n j
  · ext j
    rw [PaperLib.UnitCommitment.colSum_apply]
    simp only [pairMatrix_apply]
    by_cases hj : j ∈ P.eligStackAug ω n
    · rw [← h.sum_eligStripAug_eq_y m n hj]
      exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        h.v_zero_of_not_eligStripAug m hi n j).symm
    · rw [hyZero j hj]
      exact Finset.sum_eq_zero fun i _ ↦ h.v_zero_of_not_eligStackAug m i n hj

end ScenarioRLTProjections

section BridgeToMultipleChoice

variable {P} [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  {fs : FirstStageDesign I J KStrip KStack} {ω : Ω} [Fintype (M ω)] [Fintype (N ω)]
  {sa : ScenarioAssignment I J (M ω) (N ω)}
  {vω : M ω → Option I → N ω → Option J → ℝ}

/-- For any second-stage feasible assignment `sa`, each origin assignment row `sa.x m` is a binary
multiple-choice vector on `Option I`. -/
theorem IsSecondStageFeasible.isBinaryMultipleChoiceVec_x
    (hSa : P.IsSecondStageFeasible fs ω sa) (m : M ω) :
    IsBinaryMultipleChoiceVec (sa.x m) := by
  rw [isBinaryMultipleChoiceVec_iff, isBinaryVec_iff]
  exact ⟨fun i ↦ hSa.x_binary m i, hSa.x_sum_univ m⟩

/-- For any second-stage feasible assignment `sa`, each destination assignment row `sa.y n` is a
binary multiple-choice vector on `Option J`. -/
theorem IsSecondStageFeasible.isBinaryMultipleChoiceVec_y
    (hSa : P.IsSecondStageFeasible fs ω sa) (n : N ω) :
    IsBinaryMultipleChoiceVec (sa.y n) := by
  rw [isBinaryMultipleChoiceVec_iff, isBinaryVec_iff]
  exact ⟨fun j ↦ hSa.y_binary n j, hSa.y_sum_univ n⟩

/-- Bridge from `CDDP-TS` second-stage and scenario RLT1 feasibility to `IsRLTCoupled`: for every
origin-destination pair `(m, n)`, `pairMatrix vω m n` is RLT1-coupled to `(sa.x m, sa.y n)`. -/
theorem IsScenarioRLTFeasible.isRLTCoupled
    (hRLT : P.IsScenarioRLTFeasible ω sa vω) (hSa : P.IsSecondStageFeasible fs ω sa)
    (m : M ω) (n : N ω) :
    IsRLTCoupled (sa.x m) (sa.y n) (pairMatrix vω m n) :=
  isRLTCoupled_pairMatrix_of_zero_outside hRLT m n
    (fun _ hi ↦ hSa.x_zero_not_elig m hi) (fun _ hj ↦ hSa.y_zero_not_elig n hj)

end BridgeToMultipleChoice

section FullLIPFeasibility

variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Full feasibility of a decision `ld` for model `LIP`: `CDDP-TS` feasibility of `ld.base`
together with scenario RLT1 coupling constraints in every scenario `ω : Ω`. -/
def IsLIPFeasible (ld : LIPDecision I J Ω KStrip KStack M N) : Prop :=
  P.IsCDDPFeasible ld.base ∧
    ∀ ω : Ω, P.IsScenarioRLTFeasible ω (ld.base.secondStage ω) (ld.v ω)

lemma isLIPFeasible_def (ld : LIPDecision I J Ω KStrip KStack M N) :
    P.IsLIPFeasible ld = (P.IsCDDPFeasible ld.base ∧
      ∀ ω : Ω, P.IsScenarioRLTFeasible ω (ld.base.secondStage ω) (ld.v ω)) := rfl

@[simp, grind =] lemma isLIPFeasible_iff {ld : LIPDecision I J Ω KStrip KStack M N} :
    P.IsLIPFeasible ld ↔ P.IsCDDPFeasible ld.base ∧
      ∀ ω : Ω, P.IsScenarioRLTFeasible ω (ld.base.secondStage ω) (ld.v ω) := Iff.rfl

/-- Projection to `CDDP-TS` feasibility of `ld.base` from `P.IsLIPFeasible ld`. -/
theorem IsLIPFeasible.cddp_feasible {P : CrossDockProblem I J Ω KStrip KStack M N}
    {ld : LIPDecision I J Ω KStrip KStack M N} (h : P.IsLIPFeasible ld) :
    P.IsCDDPFeasible ld.base := h.1

/-- Projection to scenario `ω` RLT1 feasibility from `P.IsLIPFeasible ld`. -/
theorem IsLIPFeasible.rlt_feasible {P : CrossDockProblem I J Ω KStrip KStack M N}
    {ld : LIPDecision I J Ω KStrip KStack M N} (h : P.IsLIPFeasible ld) (ω : Ω) :
    P.IsScenarioRLTFeasible ω (ld.base.secondStage ω) (ld.v ω) := h.2 ω

/-- The feasible set of `LIP` decisions. -/
def lipFeasibleSet : Set (LIPDecision I J Ω KStrip KStack M N) := {ld | P.IsLIPFeasible ld}

lemma lipFeasibleSet_def : P.lipFeasibleSet = {ld | P.IsLIPFeasible ld} := rfl

@[simp, grind =] lemma mem_lipFeasibleSet_iff {ld : LIPDecision I J Ω KStrip KStack M N} :
    ld ∈ P.lipFeasibleSet ↔ P.IsLIPFeasible ld := Iff.rfl

end FullLIPFeasibility

end LIPConstraints

/-! ### 2. Exact RLT1 equivalence between `CDDP-TS` and `LIP` -/

section ExactEquivalence

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}

section ScenarioExactness

variable {P : CrossDockProblem I J Ω KStrip KStack M N}
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  {fs : FirstStageDesign I J KStrip KStack} {ω : Ω} [Fintype (M ω)] [Fintype (N ω)]
  {sa : ScenarioAssignment I J (M ω) (N ω)}
  {vω : M ω → Option I → N ω → Option J → ℝ}

/-- Sherali--Adams RLT1 matrix exactness in scenario `ω`: `pairMatrix vω m n` equals the outer
product of `sa.x m` and `sa.y n`. -/
theorem IsScenarioRLTFeasible.pairMatrix_eq_outerProdMatrix
    (hRLT : P.IsScenarioRLTFeasible ω sa vω) (hSa : P.IsSecondStageFeasible fs ω sa)
    (m : M ω) (n : N ω) :
    pairMatrix vω m n = outerProdMatrix (sa.x m) (sa.y n) :=
  (hRLT.isRLTCoupled hSa m n).eq_outerProdMatrix_of_left (hSa.isBinaryMultipleChoiceVec_x m)

/-- Exact bilinear product identity $v_{minj}^\omega = x_{mi}^\omega y_{nj}^\omega$ in scenario
`ω` under second-stage and RLT1 feasibility. -/
theorem IsScenarioRLTFeasible.v_eq_mul
    (hRLT : P.IsScenarioRLTFeasible ω sa vω) (hSa : P.IsSecondStageFeasible fs ω sa)
    (m : M ω) (i : Option I) (n : N ω) (j : Option J) :
    vω m i n j = sa.x m i * sa.y n j := by
  have hEq := congr_fun₂ (hRLT.pairMatrix_eq_outerProdMatrix hSa m n) i j
  simpa only [pairMatrix_apply, outerProdMatrix_apply] using hEq

/-- Automatic binary integrality of every continuous RLT1 variable $v_{minj}^\omega \in \{0, 1\}$
in scenario `ω`. -/
theorem IsScenarioRLTFeasible.v_binary
    (hRLT : P.IsScenarioRLTFeasible ω sa vω) (hSa : P.IsSecondStageFeasible fs ω sa)
    (m : M ω) (i : Option I) (n : N ω) (j : Option J) :
    IsBinary (vω m i n j) := by
  have hBinMat := (hRLT.isRLTCoupled hSa m n).isBinaryMatrix
    (hSa.isBinaryMultipleChoiceVec_x m) (hSa.isBinaryMultipleChoiceVec_y n)
  exact (isBinary_iff _).mpr ((PaperLib.UnitCommitment.isBinaryMatrix_iff _).mp hBinMat i j)

/-- Logical zero-product equivalence $v_{minj}^\omega = 0 \iff x_{mi}^\omega = 0 \lor
y_{nj}^\omega = 0$ in scenario `ω`. -/
theorem IsScenarioRLTFeasible.v_eq_zero_iff
    (hRLT : P.IsScenarioRLTFeasible ω sa vω) (hSa : P.IsSecondStageFeasible fs ω sa)
    (m : M ω) (i : Option I) (n : N ω) (j : Option J) :
    vω m i n j = 0 ↔ sa.x m i = 0 ∨ sa.y n j = 0 := by
  simpa only [pairMatrix_apply] using (hRLT.isRLTCoupled hSa m n).entry_eq_zero_iff
    (hSa.isBinaryMultipleChoiceVec_x m) (hSa.isBinaryMultipleChoiceVec_y n) i j

/-- Logical conjunction equivalence $v_{minj}^\omega = 1 \iff x_{mi}^\omega = 1 \land
y_{nj}^\omega = 1$ in scenario `ω`. -/
theorem IsScenarioRLTFeasible.v_eq_one_iff
    (hRLT : P.IsScenarioRLTFeasible ω sa vω) (hSa : P.IsSecondStageFeasible fs ω sa)
    (m : M ω) (i : Option I) (n : N ω) (j : Option J) :
    vω m i n j = 1 ↔ sa.x m i = 1 ∧ sa.y n j = 1 := by
  simpa only [pairMatrix_apply] using (hRLT.isRLTCoupled hSa m n).entry_eq_one_iff
    (hSa.isBinaryMultipleChoiceVec_x m) (hSa.isBinaryMultipleChoiceVec_y n) i j

/-- Scenario handling cost equality: under second-stage and RLT1 feasibility, the linearized cost
equals the quadratic handling cost. -/
theorem IsScenarioRLTFeasible.scenarioLinearCost_eq_scenarioQuadCost
    (hRLT : P.IsScenarioRLTFeasible ω sa vω) (hSa : P.IsSecondStageFeasible fs ω sa) :
    P.scenarioLinearCost ω vω = P.scenarioQuadCost ω sa := by
  rw [scenarioLinearCost_apply, scenarioQuadCost_apply]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hRLT.v_eq_mul hSa m i n j, mul_assoc]

/-- Scenario recourse cost equality between `LIP` and `CDDP-TS` under second-stage and RLT1
feasibility. -/
theorem IsScenarioRLTFeasible.scenarioLIPRecourseCost_eq_scenarioRecourseCost
    (hRLT : P.IsScenarioRLTFeasible ω sa vω) (hSa : P.IsSecondStageFeasible fs ω sa) :
    P.scenarioLIPRecourseCost ω sa vω = P.scenarioRecourseCost ω sa := by
  rw [scenarioLIPRecourseCost_apply, scenarioRecourseCost_apply,
    hRLT.scenarioLinearCost_eq_scenarioQuadCost hSa]

/-- Any second-stage feasible assignment `sa` induces an RLT1-feasible product array
`m i n j ↦ sa.x m i * sa.y n j`. -/
theorem isScenarioRLTFeasible_mul_of_isSecondStageFeasible
    (hSa : P.IsSecondStageFeasible fs ω sa) :
    P.IsScenarioRLTFeasible ω sa (fun m i n j ↦ sa.x m i * sa.y n j) := by
  refine ⟨fun m n i _ ↦ ?_, fun m n j _ ↦ ?_, ⟨fun m i hi n j hj ↦ ?_, fun m i n j hNot ↦ ?_⟩⟩
  · rw [← Finset.mul_sum, hSa.y_sum_elig n, mul_one]
  · rw [← Finset.sum_mul, hSa.x_sum_elig m, one_mul]
  · exact ((hSa.x_binary_elig m hi).mul (hSa.y_binary_elig n hj)).mem_Icc
  · dsimp only
    by_cases hi : i ∈ P.eligStripAug ω m
    · have hj : j ∉ P.eligStackAug ω n := fun hj ↦ hNot ⟨hi, hj⟩
      rw [hSa.y_zero_not_elig n hj, mul_zero]
    · rw [hSa.x_zero_not_elig m hi, zero_mul]

end ScenarioExactness

section FullExactness

variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Exact bilinear product identity for model `LIP`: every `LIP`-feasible decision satisfies
$v_{minj}^\omega = x_{mi}^\omega y_{nj}^\omega$ across all scenarios, nodes, and doors. -/
theorem IsLIPFeasible.v_eq_mul {P : CrossDockProblem I J Ω KStrip KStack M N}
    {ld : LIPDecision I J Ω KStrip KStack M N} (h : P.IsLIPFeasible ld)
    (ω : Ω) (m : M ω) (i : Option I) (n : N ω) (j : Option J) :
    ld.v ω m i n j = (ld.base.secondStage ω).x m i * (ld.base.secondStage ω).y n j :=
  (h.rlt_feasible ω).v_eq_mul (h.cddp_feasible.secondStage_feasible ω) m i n j

/-- Automatic integrality in model `LIP`: although declared continuous in `[0, 1]`, every
coordinate $v_{minj}^\omega$ of a `LIP`-feasible decision is binary. -/
theorem IsLIPFeasible.v_binary {P : CrossDockProblem I J Ω KStrip KStack M N}
    {ld : LIPDecision I J Ω KStrip KStack M N} (h : P.IsLIPFeasible ld)
    (ω : Ω) (m : M ω) (i : Option I) (n : N ω) (j : Option J) :
    IsBinary (ld.v ω m i n j) :=
  (h.rlt_feasible ω).v_binary (h.cddp_feasible.secondStage_feasible ω) m i n j

/-- Logical zero-product equivalence for any `LIP`-feasible decision:
$v_{minj}^\omega = 0 \iff x_{mi}^\omega = 0 \lor y_{nj}^\omega = 0$. -/
theorem IsLIPFeasible.v_eq_zero_iff {P : CrossDockProblem I J Ω KStrip KStack M N}
    {ld : LIPDecision I J Ω KStrip KStack M N} (h : P.IsLIPFeasible ld)
    (ω : Ω) (m : M ω) (i : Option I) (n : N ω) (j : Option J) :
    ld.v ω m i n j = 0 ↔
      (ld.base.secondStage ω).x m i = 0 ∨ (ld.base.secondStage ω).y n j = 0 :=
  (h.rlt_feasible ω).v_eq_zero_iff (h.cddp_feasible.secondStage_feasible ω) m i n j

/-- Logical conjunction equivalence for any `LIP`-feasible decision:
$v_{minj}^\omega = 1 \iff x_{mi}^\omega = 1 \land y_{nj}^\omega = 1$. -/
theorem IsLIPFeasible.v_eq_one_iff {P : CrossDockProblem I J Ω KStrip KStack M N}
    {ld : LIPDecision I J Ω KStrip KStack M N} (h : P.IsLIPFeasible ld)
    (ω : Ω) (m : M ω) (i : Option I) (n : N ω) (j : Option J) :
    ld.v ω m i n j = 1 ↔
      (ld.base.secondStage ω).x m i = 1 ∧ (ld.base.secondStage ω).y n j = 1 :=
  (h.rlt_feasible ω).v_eq_one_iff (h.cddp_feasible.secondStage_feasible ω) m i n j

/-- The bilinear lift `toLIPDecision d` is `LIP`-feasible if and only if `d` is `CDDP-TS`
feasible. -/
theorem isLIPFeasible_toLIPDecision_iff {d : CDDPDecision I J Ω KStrip KStack M N} :
    P.IsLIPFeasible (toLIPDecision d) ↔ P.IsCDDPFeasible d := by
  rw [isLIPFeasible_iff, toLIPDecision_base]
  exact ⟨fun h ↦ h.1, fun hd ↦ ⟨hd, fun ω ↦
    isScenarioRLTFeasible_mul_of_isSecondStageFeasible (hd.secondStage_feasible ω)⟩⟩

/-- Every `LIP`-feasible decision `ld` is uniquely determined by its underlying `CDDP-TS` decision
`ld.base` via `ld = toLIPDecision ld.base`. -/
theorem eq_toLIPDecision_of_isLIPFeasible {ld : LIPDecision I J Ω KStrip KStack M N}
    (h : P.IsLIPFeasible ld) :
    ld = toLIPDecision ld.base := by
  ext ω m i n j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact h.v_eq_mul ω m i n j

/-- Bijection between the `CDDP-TS` feasible set and the `LIP` feasible set, given in the forward
direction by `toLIPDecision` and in the reverse direction by `.base`. -/
def cddpFeasibleEquivLIPFeasible : P.cddpFeasibleSet ≃ P.lipFeasibleSet where
  toFun d := ⟨toLIPDecision d.1, P.isLIPFeasible_toLIPDecision_iff.mpr d.2⟩
  invFun ld := ⟨ld.1.base, ld.2.cddp_feasible⟩
  left_inv _ := Subtype.ext rfl
  right_inv ld := Subtype.ext (P.eq_toLIPDecision_of_isLIPFeasible ld.2).symm

@[simp, grind =] lemma cddpFeasibleEquivLIPFeasible_apply (d : P.cddpFeasibleSet) :
    (P.cddpFeasibleEquivLIPFeasible d).1 = toLIPDecision d.1 := rfl

@[simp, grind =] lemma cddpFeasibleEquivLIPFeasible_symm_apply (ld : P.lipFeasibleSet) :
    (P.cddpFeasibleEquivLIPFeasible.symm ld).1 = ld.1.base := rfl

/-- The `LIP` feasible set is the exact image of the `CDDP-TS` feasible set under
`toLIPDecision`. -/
theorem lipFeasibleSet_eq_image_toLIPDecision :
    P.lipFeasibleSet = toLIPDecision '' P.cddpFeasibleSet := by
  ext ld
  simp only [mem_lipFeasibleSet_iff, Set.mem_image, mem_cddpFeasibleSet_iff]
  exact ⟨fun h ↦ ⟨ld.base, h.cddp_feasible, (P.eq_toLIPDecision_of_isLIPFeasible h).symm⟩,
    fun ⟨d, hd, hEq⟩ ↦ hEq ▸ P.isLIPFeasible_toLIPDecision_iff.mpr hd⟩

/-- Finiteness of the `LIP` feasible set over finite index types: despite `v` being declared
continuous, RLT1 coupling forces `lipFeasibleSet` to be in bijection with the finite `CDDP-TS`
feasible set. -/
theorem lipFeasibleSet_finite [Finite Ω] : P.lipFeasibleSet.Finite := by
  rw [P.lipFeasibleSet_eq_image_toLIPDecision]
  exact P.cddpFeasibleSet_finite.image toLIPDecision

/-- Unconditional `LIP` feasibility of the lifted all-outsourcing decision whenever
$0 \le \overline{I}$ and $0 \le \overline{J}$. -/
theorem isLIPFeasible_toLIPDecision_allOutsourcingDecision
    (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.IsLIPFeasible
      (toLIPDecision (allOutsourcingDecision : CDDPDecision I J Ω KStrip KStack M N)) :=
  P.isLIPFeasible_toLIPDecision_iff.mpr (P.isCDDPFeasible_allOutsourcingDecision hIBar hJBar)

/-- Nonemptiness of the `LIP` feasible set whenever $0 \le \overline{I}$ and
$0 \le \overline{J}$. -/
theorem lipFeasibleSet_nonempty (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.lipFeasibleSet.Nonempty := by
  rw [P.lipFeasibleSet_eq_image_toLIPDecision]
  exact (P.cddpFeasibleSet_nonempty hIBar hJBar).image toLIPDecision

end FullExactness

section ObjectiveAndOptimalEquivalence

variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [Fintype Ω] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Evaluating `P.lipObj` on `toLIPDecision d` recovers `P.cddpObj d` for every two-stage decision
`d`. -/
theorem lipObj_toLIPDecision (d : CDDPDecision I J Ω KStrip KStack M N) :
    P.lipObj (toLIPDecision d) = P.cddpObj d := by
  simp only [lipObj_apply, cddpObj_apply, toLIPDecision_base, scenarioLinearCost_apply,
    scenarioQuadCost_apply, toLIPDecision_v, mul_assoc]

/-- Objective preservation: for every `LIP`-feasible decision `ld`, `P.lipObj ld` equals
`P.cddpObj ld.base`. -/
theorem IsLIPFeasible.lipObj_eq_cddpObj {P : CrossDockProblem I J Ω KStrip KStack M N}
    {ld : LIPDecision I J Ω KStrip KStack M N} (h : P.IsLIPFeasible ld) :
    P.lipObj ld = P.cddpObj ld.base := by
  conv_lhs => rw [P.eq_toLIPDecision_of_isLIPFeasible h]
  exact P.lipObj_toLIPDecision ld.base

/-- `cddpFeasibleEquivLIPFeasible` preserves objective values strictly. -/
theorem lipObj_cddpFeasibleEquivLIPFeasible (d : P.cddpFeasibleSet) :
    P.lipObj (P.cddpFeasibleEquivLIPFeasible d).1 = P.cddpObj d.1 :=
  P.lipObj_toLIPDecision d.1

/-- The feasible objective image of model `LIP` equals the feasible objective image of
`CDDP-TS`. -/
theorem lipObj_image_lipFeasibleSet :
    P.lipObj '' P.lipFeasibleSet = P.cddpObj '' P.cddpFeasibleSet := by
  rw [P.lipFeasibleSet_eq_image_toLIPDecision, ← Set.image_comp]
  exact Set.image_congr fun d _ ↦ P.lipObj_toLIPDecision d

/-- Optimal objective value $z^*$ of model `LIP`, defined as the infimum of `P.lipObj` over
`P.lipFeasibleSet`. -/
noncomputable def lipOptVal : ℝ := sInf (P.lipObj '' P.lipFeasibleSet)

lemma lipOptVal_def : P.lipOptVal = sInf (P.lipObj '' P.lipFeasibleSet) := rfl

@[simp, grind =] lemma lipOptVal_apply :
    P.lipOptVal = sInf (P.lipObj '' P.lipFeasibleSet) := rfl

/-- Boundedness below of the `LIP` feasible objective image. -/
theorem bddBelow_lipObj_image : BddBelow (P.lipObj '' P.lipFeasibleSet) := by
  rw [P.lipObj_image_lipFeasibleSet]
  exact P.bddBelow_cddpObj_image

/-- Exact optimal-value equivalence between model `LIP` and model `CDDP-TS`: both formulations have
identical optimal value $z^*$. -/
theorem lipOptVal_eq_cddpOptVal : P.lipOptVal = P.cddpOptVal := by
  rw [lipOptVal_apply, cddpOptVal_apply, P.lipObj_image_lipFeasibleSet]

/-- Every `LIP`-feasible decision has objective value at least `P.lipOptVal`. -/
theorem lipOptVal_le_lipObj {ld : LIPDecision I J Ω KStrip KStack M N}
    (h : P.IsLIPFeasible ld) : P.lipOptVal ≤ P.lipObj ld :=
  csInf_le P.bddBelow_lipObj_image ⟨ld, h, rfl⟩

/-- Minimizer transfer under `toLIPDecision`: `toLIPDecision d` minimizes `P.lipObj` on
`P.lipFeasibleSet` if and only if `d` minimizes `P.cddpObj` on `P.cddpFeasibleSet`. -/
theorem isMinOn_toLIPDecision_iff {d : CDDPDecision I J Ω KStrip KStack M N} :
    IsMinOn P.lipObj P.lipFeasibleSet (toLIPDecision d) ↔
      IsMinOn P.cddpObj P.cddpFeasibleSet d := by
  constructor
  · intro hMin d' hd'
    have hLe : P.lipObj (toLIPDecision d) ≤ P.lipObj (toLIPDecision d') :=
      hMin (P.isLIPFeasible_toLIPDecision_iff.mpr hd')
    rwa [P.lipObj_toLIPDecision d, P.lipObj_toLIPDecision d'] at hLe
  · intro hMin ld hld
    have hLe : P.cddpObj d ≤ P.cddpObj ld.base := hMin hld.cddp_feasible
    rwa [← P.lipObj_toLIPDecision d, ← hld.lipObj_eq_cddpObj] at hLe

/-- Minimizer equivalence for any `LIP`-feasible decision `ld`: `ld` minimizes `P.lipObj` on
`P.lipFeasibleSet` if and only if `ld.base` minimizes `P.cddpObj` on `P.cddpFeasibleSet`. -/
theorem isMinOn_lip_iff_isMinOn_cddp {ld : LIPDecision I J Ω KStrip KStack M N}
    (h : P.IsLIPFeasible ld) :
    IsMinOn P.lipObj P.lipFeasibleSet ld ↔ IsMinOn P.cddpObj P.cddpFeasibleSet ld.base := by
  conv_lhs => rw [P.eq_toLIPDecision_of_isLIPFeasible h]
  exact P.isMinOn_toLIPDecision_iff

/-- Attainment of the optimal value $z^*$ in model `LIP`: whenever $0 \le \overline{I}$ and
$0 \le \overline{J}$, there exists a `LIP`-feasible decision achieving `P.lipObj ld =
P.lipOptVal`. -/
theorem exists_lip_optimal (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    ∃ ld : LIPDecision I J Ω KStrip KStack M N,
      P.IsLIPFeasible ld ∧ IsMinOn P.lipObj P.lipFeasibleSet ld ∧ P.lipObj ld = P.lipOptVal := by
  obtain ⟨d, hdFeas, hdMin, hdVal⟩ := P.exists_cddp_optimal hIBar hJBar
  refine ⟨toLIPDecision d, P.isLIPFeasible_toLIPDecision_iff.mpr hdFeas,
    P.isMinOn_toLIPDecision_iff.mpr hdMin, ?_⟩
  rw [P.lipObj_toLIPDecision d, hdVal, P.lipOptVal_eq_cddpOptVal]

end ObjectiveAndOptimalEquivalence

end ExactEquivalence

/-! ### 3. Continuous LP relaxation of model `LIP` and the $z_{LP}$ lower bound -/

section LPRelaxation

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}

section LPConstraints

variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]

/-- Continuous LP relaxation of first-stage feasibility for design `fs`: clique and cover
inequalities together with unit-interval bounds $\alpha_{ki}, \beta_{kj} \in [0, 1]$. -/
def IsFirstStageLPFeasible (fs : FirstStageDesign I J KStrip KStack) : Prop :=
  (∀ i : I, ∑ k : KStrip i, fs.α i k ≤ 1) ∧
  (∑ i : I, ∑ k : KStrip i, fs.α i k ≤ P.IBar) ∧
  (∀ i k, 0 ≤ fs.α i k ∧ fs.α i k ≤ 1) ∧
  (∀ j : J, ∑ k : KStack j, fs.β j k ≤ 1) ∧
  (∑ j : J, ∑ k : KStack j, fs.β j k ≤ P.JBar) ∧
  (∀ j k, 0 ≤ fs.β j k ∧ fs.β j k ≤ 1)

lemma isFirstStageLPFeasible_def (fs : FirstStageDesign I J KStrip KStack) :
    P.IsFirstStageLPFeasible fs =
      ((∀ i : I, ∑ k : KStrip i, fs.α i k ≤ 1) ∧
        (∑ i : I, ∑ k : KStrip i, fs.α i k ≤ P.IBar) ∧
        (∀ i k, 0 ≤ fs.α i k ∧ fs.α i k ≤ 1) ∧
        (∀ j : J, ∑ k : KStack j, fs.β j k ≤ 1) ∧
        (∑ j : J, ∑ k : KStack j, fs.β j k ≤ P.JBar) ∧
        (∀ j k, 0 ≤ fs.β j k ∧ fs.β j k ≤ 1)) := rfl

@[simp, grind =] lemma isFirstStageLPFeasible_iff {fs : FirstStageDesign I J KStrip KStack} :
    P.IsFirstStageLPFeasible fs ↔
      (∀ i : I, ∑ k : KStrip i, fs.α i k ≤ 1) ∧
      (∑ i : I, ∑ k : KStrip i, fs.α i k ≤ P.IBar) ∧
      (∀ i k, 0 ≤ fs.α i k ∧ fs.α i k ≤ 1) ∧
      (∀ j : J, ∑ k : KStack j, fs.β j k ≤ 1) ∧
      (∑ j : J, ∑ k : KStack j, fs.β j k ≤ P.JBar) ∧
      (∀ j k, 0 ≤ fs.β j k ∧ fs.β j k ≤ 1) := Iff.rfl

/-- Every binary first-stage feasible design satisfies the first-stage LP relaxation. -/
theorem IsFirstStageFeasible.isFirstStageLPFeasible
    {P : CrossDockProblem I J Ω KStrip KStack M N} {fs : FirstStageDesign I J KStrip KStack}
    (h : P.IsFirstStageFeasible fs) : P.IsFirstStageLPFeasible fs :=
  ⟨h.strip_clique, h.strip_cover, fun i k ↦ (h.strip_binary i k).mem_Icc,
    h.stack_clique, h.stack_cover, fun j k ↦ (h.stack_binary j k).mem_Icc⟩

/-- Continuous LP relaxation of second-stage feasibility for scenario assignment `sa` in scenario
`ω` given first-stage design `fs`: net capacity inequalities, generalized assignment and
outsourcing linking constraints, unit-interval bounds on eligible pairs, zero normalization
outside eligible door sets, and unit-interval outsourcing indicators. -/
def IsSecondStageLPFeasible (fs : FirstStageDesign I J KStrip KStack)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (sa : ScenarioAssignment I J (M ω) (N ω)) : Prop :=
  (∀ i : I,
    ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m) (Classical.decPred _) Finset.univ,
      P.inVolume ω m * sa.x m (some i) ≤
      (1 - P.DStrip ω i) * ∑ k : KStrip i, P.S i k * fs.α i k) ∧
  (∀ m : M ω, sa.x m none ≤ sa.α0 ∧ ∑ i ∈ P.eligStripAug ω m, sa.x m i = 1) ∧
  ((∀ m : M ω, ∀ i ∈ P.eligStripAug ω m, 0 ≤ sa.x m i ∧ sa.x m i ≤ 1) ∧
    (∀ m : M ω, ∀ i ∉ P.eligStripAug ω m, sa.x m i = 0)) ∧
  (∀ j : J,
    ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n) (Classical.decPred _) Finset.univ,
      P.outVolume ω n * sa.y n (some j) ≤
      (1 - P.DStack ω j) * ∑ k : KStack j, P.R j k * fs.β j k) ∧
  (∀ n : N ω, sa.y n none ≤ sa.β0 ∧ ∑ j ∈ P.eligStackAug ω n, sa.y n j = 1) ∧
  ((∀ n : N ω, ∀ j ∈ P.eligStackAug ω n, 0 ≤ sa.y n j ∧ sa.y n j ≤ 1) ∧
    (∀ n : N ω, ∀ j ∉ P.eligStackAug ω n, sa.y n j = 0)) ∧
  ((0 ≤ sa.α0 ∧ sa.α0 ≤ 1) ∧ (0 ≤ sa.β0 ∧ sa.β0 ≤ 1))

lemma isSecondStageLPFeasible_def (fs : FirstStageDesign I J KStrip KStack)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] (sa : ScenarioAssignment I J (M ω) (N ω)) :
    P.IsSecondStageLPFeasible fs ω sa =
      ((∀ i : I, ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
          (Classical.decPred _) Finset.univ, P.inVolume ω m * sa.x m (some i) ≤
          (1 - P.DStrip ω i) * ∑ k : KStrip i, P.S i k * fs.α i k) ∧
      (∀ m : M ω, sa.x m none ≤ sa.α0 ∧ ∑ i ∈ P.eligStripAug ω m, sa.x m i = 1) ∧
      ((∀ m : M ω, ∀ i ∈ P.eligStripAug ω m, 0 ≤ sa.x m i ∧ sa.x m i ≤ 1) ∧
        (∀ m : M ω, ∀ i ∉ P.eligStripAug ω m, sa.x m i = 0)) ∧
      (∀ j : J, ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
          (Classical.decPred _) Finset.univ, P.outVolume ω n * sa.y n (some j) ≤
          (1 - P.DStack ω j) * ∑ k : KStack j, P.R j k * fs.β j k) ∧
      (∀ n : N ω, sa.y n none ≤ sa.β0 ∧ ∑ j ∈ P.eligStackAug ω n, sa.y n j = 1) ∧
      ((∀ n : N ω, ∀ j ∈ P.eligStackAug ω n, 0 ≤ sa.y n j ∧ sa.y n j ≤ 1) ∧
        (∀ n : N ω, ∀ j ∉ P.eligStackAug ω n, sa.y n j = 0)) ∧
      ((0 ≤ sa.α0 ∧ sa.α0 ≤ 1) ∧ (0 ≤ sa.β0 ∧ sa.β0 ≤ 1))) := rfl

@[simp, grind =] lemma isSecondStageLPFeasible_iff {fs : FirstStageDesign I J KStrip KStack}
    {ω : Ω} [Fintype (M ω)] [Fintype (N ω)] {sa : ScenarioAssignment I J (M ω) (N ω)} :
    P.IsSecondStageLPFeasible fs ω sa ↔
      (∀ i : I, ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
          (Classical.decPred _) Finset.univ, P.inVolume ω m * sa.x m (some i) ≤
          (1 - P.DStrip ω i) * ∑ k : KStrip i, P.S i k * fs.α i k) ∧
      (∀ m : M ω, sa.x m none ≤ sa.α0 ∧ ∑ i ∈ P.eligStripAug ω m, sa.x m i = 1) ∧
      ((∀ m : M ω, ∀ i ∈ P.eligStripAug ω m, 0 ≤ sa.x m i ∧ sa.x m i ≤ 1) ∧
        (∀ m : M ω, ∀ i ∉ P.eligStripAug ω m, sa.x m i = 0)) ∧
      (∀ j : J, ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
          (Classical.decPred _) Finset.univ, P.outVolume ω n * sa.y n (some j) ≤
          (1 - P.DStack ω j) * ∑ k : KStack j, P.R j k * fs.β j k) ∧
      (∀ n : N ω, sa.y n none ≤ sa.β0 ∧ ∑ j ∈ P.eligStackAug ω n, sa.y n j = 1) ∧
      ((∀ n : N ω, ∀ j ∈ P.eligStackAug ω n, 0 ≤ sa.y n j ∧ sa.y n j ≤ 1) ∧
        (∀ n : N ω, ∀ j ∉ P.eligStackAug ω n, sa.y n j = 0)) ∧
      ((0 ≤ sa.α0 ∧ sa.α0 ≤ 1) ∧ (0 ≤ sa.β0 ∧ sa.β0 ≤ 1)) := Iff.rfl

/-- Every binary second-stage feasible scenario assignment satisfies the second-stage LP
relaxation. -/
theorem IsSecondStageFeasible.isSecondStageLPFeasible
    {P : CrossDockProblem I J Ω KStrip KStack M N} {fs : FirstStageDesign I J KStrip KStack}
    {ω : Ω} [Fintype (M ω)] [Fintype (N ω)] {sa : ScenarioAssignment I J (M ω) (N ω)}
    (h : P.IsSecondStageFeasible fs ω sa) : P.IsSecondStageLPFeasible fs ω sa :=
  ⟨h.strip_cap, fun m ↦ ⟨h.x_outsource_le m, h.x_sum_elig m⟩,
    ⟨fun m _ hi ↦ (h.x_binary_elig m hi).mem_Icc, h.x_zero_not_elig⟩,
    h.stack_cap, fun n ↦ ⟨h.y_outsource_le n, h.y_sum_elig n⟩,
    ⟨fun n _ hj ↦ (h.y_binary_elig n hj).mem_Icc, h.y_zero_not_elig⟩,
    ⟨h.α0_binary.mem_Icc, h.β0_binary.mem_Icc⟩⟩

/-- For any LP-feasible second-stage assignment `sa`, every origin row `sa.x m` is a continuous
multiple-choice vector on `Option I`. -/
theorem IsSecondStageLPFeasible.isMultipleChoiceVec_x
    {P : CrossDockProblem I J Ω KStrip KStack M N} {fs : FirstStageDesign I J KStrip KStack}
    {ω : Ω} [Fintype (M ω)] [Fintype (N ω)] {sa : ScenarioAssignment I J (M ω) (N ω)}
    (h : P.IsSecondStageLPFeasible fs ω sa) (m : M ω) :
    IsMultipleChoiceVec (sa.x m) := by
  rw [isMultipleChoiceVec_iff, isUnitIntervalVec_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ P.eligStripAug ω m
    · exact h.2.2.1.1 m i hi
    · rw [h.2.2.1.2 m i hi]; exact ⟨le_rfl, zero_le_one⟩
  · rw [← (h.2.1 m).2]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ h.2.2.1.2 m i hi).symm

/-- For any LP-feasible second-stage assignment `sa`, every destination row `sa.y n` is a
continuous multiple-choice vector on `Option J`. -/
theorem IsSecondStageLPFeasible.isMultipleChoiceVec_y
    {P : CrossDockProblem I J Ω KStrip KStack M N} {fs : FirstStageDesign I J KStrip KStack}
    {ω : Ω} [Fintype (M ω)] [Fintype (N ω)] {sa : ScenarioAssignment I J (M ω) (N ω)}
    (h : P.IsSecondStageLPFeasible fs ω sa) (n : N ω) :
    IsMultipleChoiceVec (sa.y n) := by
  rw [isMultipleChoiceVec_iff, isUnitIntervalVec_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hj : j ∈ P.eligStackAug ω n
    · exact h.2.2.2.2.2.1.1 n j hj
    · rw [h.2.2.2.2.2.1.2 n j hj]; exact ⟨le_rfl, zero_le_one⟩
  · rw [← (h.2.2.2.2.1 n).2]
    exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ h.2.2.2.2.2.1.2 n j hj).symm

section FullLPFeasibility

variable [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Continuous LP relaxation feasibility of a decision `ld` for model `LIP`, relaxing all binary
integrality conditions to unit-interval `[0, 1]` bounds while keeping all linear and RLT1 coupling
constraints. -/
def IsLIPLPRelaxFeasible (ld : LIPDecision I J Ω KStrip KStack M N) : Prop :=
  P.IsFirstStageLPFeasible ld.base.firstStage ∧
    (∀ ω : Ω, P.IsSecondStageLPFeasible ld.base.firstStage ω (ld.base.secondStage ω)) ∧
    (∀ ω : Ω, P.IsScenarioRLTFeasible ω (ld.base.secondStage ω) (ld.v ω))

lemma isLIPLPRelaxFeasible_def (ld : LIPDecision I J Ω KStrip KStack M N) :
    P.IsLIPLPRelaxFeasible ld =
      (P.IsFirstStageLPFeasible ld.base.firstStage ∧
        (∀ ω : Ω, P.IsSecondStageLPFeasible ld.base.firstStage ω (ld.base.secondStage ω)) ∧
        (∀ ω : Ω, P.IsScenarioRLTFeasible ω (ld.base.secondStage ω) (ld.v ω))) := rfl

@[simp, grind =] lemma isLIPLPRelaxFeasible_iff {ld : LIPDecision I J Ω KStrip KStack M N} :
    P.IsLIPLPRelaxFeasible ld ↔
      P.IsFirstStageLPFeasible ld.base.firstStage ∧
      (∀ ω : Ω, P.IsSecondStageLPFeasible ld.base.firstStage ω (ld.base.secondStage ω)) ∧
      (∀ ω : Ω, P.IsScenarioRLTFeasible ω (ld.base.secondStage ω) (ld.v ω)) := Iff.rfl

/-- Every `LIP`-feasible mixed-integer decision is feasible in the continuous LP relaxation of
model `LIP`. -/
theorem IsLIPFeasible.isLIPLPRelaxFeasible {P : CrossDockProblem I J Ω KStrip KStack M N}
    {ld : LIPDecision I J Ω KStrip KStack M N} (h : P.IsLIPFeasible ld) :
    P.IsLIPLPRelaxFeasible ld :=
  ⟨h.cddp_feasible.firstStage_feasible.isFirstStageLPFeasible,
    fun ω ↦ (h.cddp_feasible.secondStage_feasible ω).isSecondStageLPFeasible,
    h.rlt_feasible⟩

/-- The feasible set of the continuous LP relaxation of model `LIP`. -/
def lipLPRelaxFeasibleSet : Set (LIPDecision I J Ω KStrip KStack M N) :=
  {ld | P.IsLIPLPRelaxFeasible ld}

lemma lipLPRelaxFeasibleSet_def :
    P.lipLPRelaxFeasibleSet = {ld | P.IsLIPLPRelaxFeasible ld} := rfl

@[simp, grind =] lemma mem_lipLPRelaxFeasibleSet_iff
    {ld : LIPDecision I J Ω KStrip KStack M N} :
    ld ∈ P.lipLPRelaxFeasibleSet ↔ P.IsLIPLPRelaxFeasible ld := Iff.rfl

/-- Inclusion `P.lipFeasibleSet ⊆ P.lipLPRelaxFeasibleSet` of the mixed-integer feasible set inside
its continuous LP relaxation. -/
theorem lipFeasibleSet_subset_lipLPRelaxFeasibleSet :
    P.lipFeasibleSet ⊆ P.lipLPRelaxFeasibleSet :=
  fun _ h ↦ h.isLIPLPRelaxFeasible

/-- Nonemptiness of the continuous LP relaxation feasible set whenever $0 \le \overline{I}$ and
$0 \le \overline{J}$. -/
theorem lipLPRelaxFeasibleSet_nonempty (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.lipLPRelaxFeasibleSet.Nonempty :=
  (P.lipFeasibleSet_nonempty hIBar hJBar).mono P.lipFeasibleSet_subset_lipLPRelaxFeasibleSet

end FullLPFeasibility

end LPConstraints

section LPLowerBound

variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [Fintype Ω] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Optimal value $z_{LP}$ of the continuous LP relaxation of model `LIP`, defined as the infimum
of `P.lipObj` over `P.lipLPRelaxFeasibleSet`. -/
noncomputable def lipLPOptVal : ℝ := sInf (P.lipObj '' P.lipLPRelaxFeasibleSet)

lemma lipLPOptVal_def : P.lipLPOptVal = sInf (P.lipObj '' P.lipLPRelaxFeasibleSet) := rfl

@[simp, grind =] lemma lipLPOptVal_apply :
    P.lipLPOptVal = sInf (P.lipObj '' P.lipLPRelaxFeasibleSet) := rfl

private lemma neg_abs_le_mul_of_mem_unitInterval {c z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) :
    -|c| ≤ c * z := by
  rcases le_total 0 c with hc | hc
  · exact (neg_nonpos.mpr (abs_nonneg c)).trans (mul_nonneg hc hz.1)
  · rw [abs_of_nonpos hc, neg_neg]
    have hNonpos : c * (1 - z) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr hz.2)
    linarith

/-- Boundedness below of `P.lipObj` on the continuous LP relaxation feasible set: every coordinate
of `α, β, α0, β0, x, y, v` lies in `[0, 1]`, bounding each linear term below by `-|coeff|`. -/
theorem bddBelow_lipObj_lipLPRelaxFeasibleSet :
    BddBelow (P.lipObj '' P.lipLPRelaxFeasibleSet) := by
  refine ⟨((∑ i : I, ∑ k : KStrip i, -|P.FStrip i k|) +
      (∑ j : J, ∑ k : KStack j, -|P.FStack j k|)) +
    (∑ ω : Ω, (-|P.w ω * P.F0| + -|P.w ω * P.F0|)) +
    (∑ ω : Ω, ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
      -|P.w ω * P.G ω m i n j|), ?_⟩
  rintro _ ⟨ld, hld, rfl⟩
  rw [mem_lipLPRelaxFeasibleSet_iff, isLIPLPRelaxFeasible_iff] at hld
  rcases hld with ⟨hFs, hSs, hRLT⟩
  rw [lipObj_apply, firstStageCost_apply]
  have h1 : (∑ i : I, ∑ k : KStrip i, -|P.FStrip i k|) ≤
      ∑ i : I, ∑ k : KStrip i, P.FStrip i k * ld.base.firstStage.α i k :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
      neg_abs_le_mul_of_mem_unitInterval (hFs.2.2.1 i k)
  have h2 : (∑ j : J, ∑ k : KStack j, -|P.FStack j k|) ≤
      ∑ j : J, ∑ k : KStack j, P.FStack j k * ld.base.firstStage.β j k :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
      neg_abs_le_mul_of_mem_unitInterval (hFs.2.2.2.2.2 j k)
  have h3 : (∑ ω : Ω, (-|P.w ω * P.F0| + -|P.w ω * P.F0|)) ≤
      ∑ ω : Ω, P.w ω * P.scenarioOutsourceCost (ld.base.secondStage ω) := by
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    rw [scenarioOutsourceCost_apply]
    have hEq : P.w ω * (P.F0 * ((ld.base.secondStage ω).α0 + (ld.base.secondStage ω).β0)) =
        (P.w ω * P.F0) * (ld.base.secondStage ω).α0 +
          (P.w ω * P.F0) * (ld.base.secondStage ω).β0 := by ring
    rw [hEq]
    exact add_le_add (neg_abs_le_mul_of_mem_unitInterval (hSs ω).2.2.2.2.2.2.1)
      (neg_abs_le_mul_of_mem_unitInterval (hSs ω).2.2.2.2.2.2.2)
  have h4 : (∑ ω : Ω, ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω,
        ∑ j ∈ P.eligStackAug ω n, -|P.w ω * P.G ω m i n j|) ≤
      ∑ ω : Ω, P.w ω * P.scenarioLinearCost ω (ld.v ω) := by
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    rw [scenarioLinearCost_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← mul_assoc]
    exact neg_abs_le_mul_of_mem_unitInterval ((hRLT ω).v_bounds_elig m hi n hj)
  linarith

/-- Every LP-relaxation feasible decision has objective value at least $z_{LP}$. -/
theorem lipLPOptVal_le_lipObj {ld : LIPDecision I J Ω KStrip KStack M N}
    (h : P.IsLIPLPRelaxFeasible ld) : P.lipLPOptVal ≤ P.lipObj ld :=
  csInf_le P.bddBelow_lipObj_lipLPRelaxFeasibleSet ⟨ld, h, rfl⟩

/-- **LP Lower Bound Theorem for Model `LIP`**: whenever $0 \le \overline{I}$ and
$0 \le \overline{J}$, the continuous LP relaxation value $z_{LP}$ bounds the mixed-integer optimal
value `P.lipOptVal` from below ($z_{LP} \le z^*$). -/
theorem lipLPOptVal_le_lipOptVal (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.lipLPOptVal ≤ P.lipOptVal := by
  rw [lipLPOptVal_apply, lipOptVal_apply]
  exact PaperLib.Optimization.csInf_le_csInf_of_relaxation
    P.lipFeasibleSet_subset_lipLPRelaxFeasibleSet
    (P.lipFeasibleSet_nonempty hIBar hJBar) P.bddBelow_lipObj_lipLPRelaxFeasibleSet

/-- **LP Lower Bound Theorem for `CDDP-TS`**: whenever $0 \le \overline{I}$ and
$0 \le \overline{J}$, the continuous RLT1 LP relaxation value $z_{LP}$ is a valid lower bound on
the binary quadratic optimal value `P.cddpOptVal` ($z_{LP} \le z^*$). -/
theorem lipLPOptVal_le_cddpOptVal (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.lipLPOptVal ≤ P.cddpOptVal := by
  rw [← P.lipOptVal_eq_cddpOptVal]
  exact P.lipLPOptVal_le_lipOptVal hIBar hJBar

/-- Every feasible `CDDP-TS` decision `d` has objective value at least $z_{LP}$. -/
theorem lipLPOptVal_le_cddpObj {d : CDDPDecision I J Ω KStrip KStack M N}
    (hd : P.IsCDDPFeasible d) : P.lipLPOptVal ≤ P.cddpObj d := by
  rw [← P.lipObj_toLIPDecision d]
  exact P.lipLPOptVal_le_lipObj (P.isLIPFeasible_toLIPDecision_iff.mpr hd).isLIPLPRelaxFeasible

end LPLowerBound

end LPRelaxation

/-! ### 4. Exact model `LIP` dimensions and benchmark verification -/

section Dimensions

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)

/-- Cardinality of the augmented eligible strip door set $\mathcal{I}_m^\omega \cup \{0\}$. -/
theorem card_eligStripAug [Fintype I] (ω : Ω) [Fintype (N ω)] (m : M ω) :
    (P.eligStripAug ω m).card = (P.eligStrip ω m).card + 1 := by
  rw [P.eligStripAug_def, Finset.card_cons, Finset.card_map]

/-- Cardinality of the augmented eligible stack door set $\mathcal{J}_n^\omega \cup \{0\}$. -/
theorem card_eligStackAug [Fintype J] (ω : Ω) [Fintype (M ω)] (n : N ω) :
    (P.eligStackAug ω n).card = (P.eligStack ω n).card + 1 := by
  rw [P.eligStackAug_def, Finset.card_cons, Finset.card_map]

section ProblemDimensionCounts

variable [Fintype I] [Fintype J] [Fintype Ω] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Total count `#n01` of binary variables $(\alpha_{ki}, \beta_{kj}, x_{mi}^\omega,
y_{nj}^\omega, \alpha_0^\omega, \beta_0^\omega)$ in model `LIP`. -/
noncomputable def lipBinaryVarCount [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)] : ℕ :=
  (∑ i : I, Fintype.card (KStrip i)) + (∑ j : J, Fintype.card (KStack j)) +
    ∑ ω : Ω, ((∑ m : M ω, (P.eligStripAug ω m).card) +
      (∑ n : N ω, (P.eligStackAug ω n).card) + 2)

lemma lipBinaryVarCount_def [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)] :
    P.lipBinaryVarCount =
      (∑ i : I, Fintype.card (KStrip i)) + (∑ j : J, Fintype.card (KStack j)) +
        ∑ ω : Ω, ((∑ m : M ω, (P.eligStripAug ω m).card) +
          (∑ n : N ω, (P.eligStackAug ω n).card) + 2) := rfl

@[simp, grind =] lemma lipBinaryVarCount_apply
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)] :
    P.lipBinaryVarCount =
      (∑ i : I, Fintype.card (KStrip i)) + (∑ j : J, Fintype.card (KStack j)) +
        ∑ ω : Ω, ((∑ m : M ω, (P.eligStripAug ω m).card) +
          (∑ n : N ω, (P.eligStackAug ω n).card) + 2) := rfl

/-- Total count `#nc` of continuous RLT1 variables $v_{minj}^\omega$ over eligible door pairs in
model `LIP`. -/
noncomputable def lipContVarCount : ℕ :=
  ∑ ω : Ω, ∑ m : M ω, ∑ n : N ω,
    (P.eligStripAug ω m).card * (P.eligStackAug ω n).card

lemma lipContVarCount_def :
    P.lipContVarCount =
      ∑ ω : Ω, ∑ m : M ω, ∑ n : N ω,
        (P.eligStripAug ω m).card * (P.eligStackAug ω n).card := rfl

@[simp, grind =] lemma lipContVarCount_apply :
    P.lipContVarCount =
      ∑ ω : Ω, ∑ m : M ω, ∑ n : N ω,
        (P.eligStripAug ω m).card * (P.eligStackAug ω n).card := rfl

/-- Total count `#m` of structural linear constraints in model `LIP`: first-stage clique and cover
constraints, second-stage capacity, outsourcing-link, and multiple-choice equations, and RLT1
row/column marginal equations. -/
noncomputable def lipConstraintCount : ℕ :=
  (Fintype.card I + 1 + Fintype.card J + 1) +
    (∑ ω : Ω, (Fintype.card I + 2 * Fintype.card (M ω) +
      Fintype.card J + 2 * Fintype.card (N ω))) +
    ∑ ω : Ω, ∑ m : M ω, ∑ n : N ω,
      ((P.eligStripAug ω m).card + (P.eligStackAug ω n).card)

lemma lipConstraintCount_def :
    P.lipConstraintCount =
      (Fintype.card I + 1 + Fintype.card J + 1) +
        (∑ ω : Ω, (Fintype.card I + 2 * Fintype.card (M ω) +
          Fintype.card J + 2 * Fintype.card (N ω))) +
        ∑ ω : Ω, ∑ m : M ω, ∑ n : N ω,
          ((P.eligStripAug ω m).card + (P.eligStackAug ω n).card) := rfl

@[simp, grind =] lemma lipConstraintCount_apply :
    P.lipConstraintCount =
      (Fintype.card I + 1 + Fintype.card J + 1) +
        (∑ ω : Ω, (Fintype.card I + 2 * Fintype.card (M ω) +
          Fintype.card J + 2 * Fintype.card (N ω))) +
        ∑ ω : Ω, ∑ m : M ω, ∑ n : N ω,
          ((P.eligStripAug ω m).card + (P.eligStackAug ω n).card) := rfl

/-- Closed-form binary variable count when all candidate doors are eligible in every scenario. -/
theorem lipBinaryVarCount_of_elig_eq_univ [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    (hStrip : ∀ ω m, P.eligStrip ω m = Finset.univ)
    (hStack : ∀ ω n, P.eligStack ω n = Finset.univ) :
    P.lipBinaryVarCount =
      (∑ i : I, Fintype.card (KStrip i)) + (∑ j : J, Fintype.card (KStack j)) +
        ∑ ω : Ω, (Fintype.card (M ω) * (Fintype.card I + 1) +
          Fintype.card (N ω) * (Fintype.card J + 1) + 2) := by
  simp [lipBinaryVarCount_apply, P.card_eligStripAug, P.card_eligStackAug, hStrip, hStack]

/-- Closed-form continuous variable count when all candidate doors are eligible in every
scenario. -/
theorem lipContVarCount_of_elig_eq_univ
    (hStrip : ∀ ω m, P.eligStrip ω m = Finset.univ)
    (hStack : ∀ ω n, P.eligStack ω n = Finset.univ) :
    P.lipContVarCount =
      ∑ ω : Ω, Fintype.card (M ω) *
        (Fintype.card (N ω) * ((Fintype.card I + 1) * (Fintype.card J + 1))) := by
  simp [lipContVarCount_apply, P.card_eligStripAug, P.card_eligStackAug, hStrip, hStack]

/-- Closed-form structural constraint count when all candidate doors are eligible in every
scenario. -/
theorem lipConstraintCount_of_elig_eq_univ
    (hStrip : ∀ ω m, P.eligStrip ω m = Finset.univ)
    (hStack : ∀ ω n, P.eligStack ω n = Finset.univ) :
    P.lipConstraintCount =
      (Fintype.card I + 1 + Fintype.card J + 1) +
        (∑ ω : Ω, (Fintype.card I + 2 * Fintype.card (M ω) +
          Fintype.card J + 2 * Fintype.card (N ω))) +
        ∑ ω : Ω, Fintype.card (M ω) *
          (Fintype.card (N ω) * ((Fintype.card I + 1) + (Fintype.card J + 1))) := by
  simp [lipConstraintCount_apply, P.card_eligStripAug, P.card_eligStackAug, hStrip, hStack]

end ProblemDimensionCounts

end Dimensions

end CrossDockProblem

section UniformDimensionsAndWitnesses

/-- Closed-form structural constraint count `#m` for a uniform full-eligibility `LIP` instance with
`nScen` scenarios, `nStrip` strip doors, `nStack` stack doors, `nOrig` origins, and `nDest`
destinations per scenario. -/
def uniformLIPConstraintCount (nScen nStrip nStack nOrig nDest : ℕ) : ℕ :=
  (nStrip + 1 + nStack + 1) +
    nScen * (nStrip + 2 * nOrig + nStack + 2 * nDest) +
    nScen * (nOrig * (nDest * ((nStrip + 1) + (nStack + 1))))

lemma uniformLIPConstraintCount_def (nScen nStrip nStack nOrig nDest : ℕ) :
    uniformLIPConstraintCount nScen nStrip nStack nOrig nDest =
      (nStrip + 1 + nStack + 1) +
        nScen * (nStrip + 2 * nOrig + nStack + 2 * nDest) +
        nScen * (nOrig * (nDest * ((nStrip + 1) + (nStack + 1)))) := rfl

@[simp, grind =] lemma uniformLIPConstraintCount_apply (nScen nStrip nStack nOrig nDest : ℕ) :
    uniformLIPConstraintCount nScen nStrip nStack nOrig nDest =
      (nStrip + 1 + nStack + 1) +
        nScen * (nStrip + 2 * nOrig + nStack + 2 * nDest) +
        nScen * (nOrig * (nDest * ((nStrip + 1) + (nStack + 1)))) := rfl

/-- Closed-form binary variable count `#n01` for a uniform full-eligibility `LIP` instance with
`nScen` scenarios, `nStrip` strip doors, `nStack` stack doors, `nLevels` capacity levels per door,
`nOrig` origins, and `nDest` destinations per scenario. -/
def uniformLIPBinaryVarCount (nScen nStrip nStack nLevels nOrig nDest : ℕ) : ℕ :=
  nStrip * nLevels + nStack * nLevels +
    nScen * (nOrig * (nStrip + 1) + nDest * (nStack + 1) + 2)

lemma uniformLIPBinaryVarCount_def (nScen nStrip nStack nLevels nOrig nDest : ℕ) :
    uniformLIPBinaryVarCount nScen nStrip nStack nLevels nOrig nDest =
      nStrip * nLevels + nStack * nLevels +
        nScen * (nOrig * (nStrip + 1) + nDest * (nStack + 1) + 2) := rfl

@[simp, grind =] lemma uniformLIPBinaryVarCount_apply
    (nScen nStrip nStack nLevels nOrig nDest : ℕ) :
    uniformLIPBinaryVarCount nScen nStrip nStack nLevels nOrig nDest =
      nStrip * nLevels + nStack * nLevels +
        nScen * (nOrig * (nStrip + 1) + nDest * (nStack + 1) + 2) := rfl

/-- Closed-form continuous RLT1 variable count `#nc` for a uniform full-eligibility `LIP` instance
with `nScen` scenarios, `nStrip` strip doors, `nStack` stack doors, `nOrig` origins, and `nDest`
destinations per scenario. -/
def uniformLIPContVarCount (nScen nStrip nStack nOrig nDest : ℕ) : ℕ :=
  nScen * (nOrig * (nDest * ((nStrip + 1) * (nStack + 1))))

lemma uniformLIPContVarCount_def (nScen nStrip nStack nOrig nDest : ℕ) :
    uniformLIPContVarCount nScen nStrip nStack nOrig nDest =
      nScen * (nOrig * (nDest * ((nStrip + 1) * (nStack + 1)))) := rfl

@[simp, grind =] lemma uniformLIPContVarCount_apply (nScen nStrip nStack nOrig nDest : ℕ) :
    uniformLIPContVarCount nScen nStrip nStack nOrig nDest =
      nScen * (nOrig * (nDest * ((nStrip + 1) * (nStack + 1)))) := rfl

namespace CrossDockProblem

section UniformFormulas

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [Fintype Ω] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Reduction of `P.lipConstraintCount` to `uniformLIPConstraintCount` when all candidate doors are
eligible and origin/destination cardinalities are uniform across scenarios. -/
theorem lipConstraintCount_eq_uniform {nOrig nDest : ℕ}
    (hStrip : ∀ ω m, P.eligStrip ω m = Finset.univ)
    (hStack : ∀ ω n, P.eligStack ω n = Finset.univ)
    (hM : ∀ ω, Fintype.card (M ω) = nOrig) (hN : ∀ ω, Fintype.card (N ω) = nDest) :
    P.lipConstraintCount =
      uniformLIPConstraintCount (Fintype.card Ω) (Fintype.card I) (Fintype.card J) nOrig nDest := by
  rw [P.lipConstraintCount_of_elig_eq_univ hStrip hStack, uniformLIPConstraintCount_apply]
  simp [hM, hN]

/-- Reduction of `P.lipBinaryVarCount` to `uniformLIPBinaryVarCount` when all candidate doors are
eligible and capacity-level and node cardinalities are uniform. -/
theorem lipBinaryVarCount_eq_uniform [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    {nLevels nOrig nDest : ℕ}
    (hStrip : ∀ ω m, P.eligStrip ω m = Finset.univ)
    (hStack : ∀ ω n, P.eligStack ω n = Finset.univ)
    (hKS : ∀ i, Fintype.card (KStrip i) = nLevels)
    (hKR : ∀ j, Fintype.card (KStack j) = nLevels)
    (hM : ∀ ω, Fintype.card (M ω) = nOrig) (hN : ∀ ω, Fintype.card (N ω) = nDest) :
    P.lipBinaryVarCount =
      uniformLIPBinaryVarCount (Fintype.card Ω) (Fintype.card I) (Fintype.card J)
        nLevels nOrig nDest := by
  rw [P.lipBinaryVarCount_of_elig_eq_univ hStrip hStack, uniformLIPBinaryVarCount_apply]
  simp [hKS, hKR, hM, hN]

/-- Reduction of `P.lipContVarCount` to `uniformLIPContVarCount` when all candidate doors are
eligible and origin/destination cardinalities are uniform across scenarios. -/
theorem lipContVarCount_eq_uniform {nOrig nDest : ℕ}
    (hStrip : ∀ ω m, P.eligStrip ω m = Finset.univ)
    (hStack : ∀ ω n, P.eligStack ω n = Finset.univ)
    (hM : ∀ ω, Fintype.card (M ω) = nOrig) (hN : ∀ ω, Fintype.card (N ω) = nDest) :
    P.lipContVarCount =
      uniformLIPContVarCount (Fintype.card Ω) (Fintype.card I) (Fintype.card J) nOrig nDest := by
  rw [P.lipContVarCount_of_elig_eq_univ hStrip hStack, uniformLIPContVarCount_apply]
  simp [hM, hN]

end UniformFormulas

end CrossDockProblem

/-- Exact `(#m, #n01, #nc) = (3410, 450, 8000)` dimensions for benchmark instance `I1`
(`5` scenarios, `4` strip and `4` stack doors, `5` capacity levels, `8` origins and `8`
destinations). -/
theorem uniformLIPDimensions_I1 :
    uniformLIPConstraintCount 5 4 4 8 8 = 3410 ∧
      uniformLIPBinaryVarCount 5 4 4 5 8 8 = 450 ∧
      uniformLIPContVarCount 5 4 4 8 8 = 8000 := by
  norm_num [uniformLIPConstraintCount_def, uniformLIPBinaryVarCount_def,
    uniformLIPContVarCount_def]

/-- Exact `(#m, #n01, #nc) = (6262, 660, 18000)` dimensions for benchmark instance `I2`
(`5` scenarios, `5` strip and `5` stack doors, `5` capacity levels, `10` origins and `10`
destinations). -/
theorem uniformLIPDimensions_I2 :
    uniformLIPConstraintCount 5 5 5 10 10 = 6262 ∧
      uniformLIPBinaryVarCount 5 5 5 5 10 10 = 660 ∧
      uniformLIPContVarCount 5 5 5 10 10 = 18000 := by
  norm_num [uniformLIPConstraintCount_def, uniformLIPBinaryVarCount_def,
    uniformLIPContVarCount_def]

/-- Exact `(#m, #n01, #nc) = (16124, 1120, 55125)` dimensions for benchmark instance `I4`
(`5` scenarios, `6` strip and `6` stack doors, `5` capacity levels, `15` origins and `15`
destinations). -/
theorem uniformLIPDimensions_I4 :
    uniformLIPConstraintCount 5 6 6 15 15 = 16124 ∧
      uniformLIPBinaryVarCount 5 6 6 5 15 15 = 1120 ∧
      uniformLIPContVarCount 5 6 6 15 15 = 55125 := by
  norm_num [uniformLIPConstraintCount_def, uniformLIPBinaryVarCount_def,
    uniformLIPContVarCount_def]

/-- Exact `(#m, #n01, #nc) = (44522, 2310, 242000)` dimensions for benchmark instance `I6`
(`5` scenarios, `10` strip and `10` stack doors, `5` capacity levels, `20` origins and `20`
destinations). -/
theorem uniformLIPDimensions_I6 :
    uniformLIPConstraintCount 5 10 10 20 20 = 44522 ∧
      uniformLIPBinaryVarCount 5 10 10 5 20 20 = 2310 ∧
      uniformLIPContVarCount 5 10 10 20 20 = 242000 := by
  norm_num [uniformLIPConstraintCount_def, uniformLIPBinaryVarCount_def,
    uniformLIPContVarCount_def]

/-- Concrete witness lifting `twoDoorExampleDecision` to model `LIP`: verifies `LIP` feasibility,
continuous LP relaxation feasibility, exact objective agreement with `CDDP-TS`, and the chain of
bounds `lipLPOptVal ≤ lipOptVal = cddpOptVal ≤ lipObj`. -/
theorem twoDoorExample_lip_witness :
    twoDoorExampleProblem.IsLIPFeasible (toLIPDecision twoDoorExampleDecision) ∧
      twoDoorExampleProblem.IsLIPLPRelaxFeasible (toLIPDecision twoDoorExampleDecision) ∧
      twoDoorExampleProblem.lipObj (toLIPDecision twoDoorExampleDecision) =
        twoDoorExampleProblem.cddpObj twoDoorExampleDecision ∧
      twoDoorExampleProblem.lipLPOptVal ≤ twoDoorExampleProblem.lipOptVal ∧
      twoDoorExampleProblem.lipOptVal = twoDoorExampleProblem.cddpOptVal ∧
      twoDoorExampleProblem.lipOptVal ≤
        twoDoorExampleProblem.lipObj (toLIPDecision twoDoorExampleDecision) := by
  have hFeas : twoDoorExampleProblem.IsCDDPFeasible twoDoorExampleDecision :=
    twoDoorExample_witness.2.2.2.1
  have hLIP : twoDoorExampleProblem.IsLIPFeasible (toLIPDecision twoDoorExampleDecision) :=
    twoDoorExampleProblem.isLIPFeasible_toLIPDecision_iff.mpr hFeas
  have hIBar : (0 : ℝ) ≤ twoDoorExampleProblem.IBar := by
    have hFs := hFeas.firstStage_feasible
    have hNonneg : (0 : ℝ) ≤ ∑ i : Fin 2, ∑ k : Fin 3,
        twoDoorExampleDecision.firstStage.α i k :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ (hFs.strip_binary i k).nonneg
    exact hNonneg.trans hFs.strip_cover
  have hJBar : (0 : ℝ) ≤ twoDoorExampleProblem.JBar := by
    have hFs := hFeas.firstStage_feasible
    have hNonneg : (0 : ℝ) ≤ ∑ j : Fin 2, ∑ k : Fin 3,
        twoDoorExampleDecision.firstStage.β j k :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ (hFs.stack_binary j k).nonneg
    exact hNonneg.trans hFs.stack_cover
  exact ⟨hLIP, hLIP.isLIPLPRelaxFeasible,
    twoDoorExampleProblem.lipObj_toLIPDecision twoDoorExampleDecision,
    twoDoorExampleProblem.lipLPOptVal_le_lipOptVal hIBar hJBar,
    twoDoorExampleProblem.lipOptVal_eq_cddpOptVal,
    twoDoorExampleProblem.lipOptVal_le_lipObj hLIP⟩

end UniformDimensionsAndWitnesses

end Papers.arxiv_2403_03686
