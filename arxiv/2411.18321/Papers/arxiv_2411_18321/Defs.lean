module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Scavuzzo, Karen Aardal, Neil
   Yorke-Smith, "Learning optimal objective values for MILP", arXiv:2411.18321,
   https://arxiv.org/abs/2411.18321. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.InputConvexNetwork.Basic
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import PaperLib.Statistics.LinearModel.SimpleOLS
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Definitions for Learning Optimal Objective Values for MILP

Formal definitions under standard Lean axioms for Mixed Integer Linear Programs (MILPs),
LP-based Branch-and-Bound (B&B) search trees, solving phases, Berthold--Hendel--Philipp
phase-transition classifiers, bipartite MILP graph representations, two-half-convolution graph
neural network (GNN) predictors, learning targets, static and dynamic phase-transition classifiers,
and regression/classification evaluation metrics.

## Main declarations

- **MILP problem & LP relaxation**: `MilpInstance`, `MilpInstance.contVars`,
  `MilpInstance.realMatrix`, `MilpInstance.realRhs`, `MilpInstance.realCost`,
  `MilpInstance.objective`, `MilpInstance.IsLpFeasible`, `MilpInstance.IsMilpFeasible`,
  `MilpInstance.lpFeasibleSet`, `MilpInstance.milpFeasibleSet`, `MilpInstance.IsLpOptimal`,
  `MilpInstance.IsMilpOptimal`, `MilpInstance.optVal`, `MilpInstance.rootLpVal`.
- **Branch-and-bound trees, subproblems, bounds & solving phases**: `BbTree`, `nodeDepth`,
  `BbTree.consEmb`, `BbTree.nodes`, `BbTree.innerNodes`, `BbTree.leafNodes`, `BbTree.openNodes`,
  `BbTree.processedNodes`, `BbTree.lpBoundAt`, `BbTree.estimateAt`, `BbTree.rootLpBound`,
  `CanPruneByBound`, `BbTree.openLowerBound`, `BbTree.globalLowerBound`, `BbTree.dualBound`,
  `InBox`, `IsVarSplit`, `MilpInstance.nodeLpFeasibleSet`, `MilpInstance.nodeMilpFeasibleSet`,
  `IsSoundBbSnapshot`, `SolvingPhase`, `DetailedPhase`, `classifyPhase`, `classifyDetailedPhase`.
- **Berthold--Hendel--Philipp phase-transition classifiers**: `BbTree.minOpenEstimate`,
  `bestEstimateStepDiff`, `bestEstimateClassifier`, `BbTree.minProcessedEstimateAtDepth`,
  `BbTree.rankOneOpenNodes`, `rankOneClassifier`.
- **Bipartite MILP graph, two-half-convolution GNN, targets & static classifier**:
  `BipartiteMilpGraph`, `MilpInstance.bipartiteWeightedAdjacency`,
  `MilpInstance.bipartiteAdjacency`, `MilpInstance.toBipartiteGraph`, `layerWidths`,
  `reluMlpSpec`, `evalReluMlp`, `BipartiteGnnArch`, `BipartiteGnnParams`,
  `BipartiteGnnParams.embedConstraints`, `BipartiteGnnParams.embedVars`,
  `BipartiteGnnParams.firstHalfConv`, `BipartiteGnnParams.secondHalfConv`,
  `BipartiteGnnParams.gnnNodeOutputs`, `BipartiteGnnParams.gnnEval`,
  `targetDirect`, `targetRatio`, `targetShift`, `reconstructDirect`, `reconstructRatio`,
  `reconstructShift`, `gnnClassifier`, `gnnGraphClassifier`.
- **Dynamic solver metrics & logistic classifier**: `scipGap`, `treeScipGap`,
  `BbTree.treeWeight`, `finsetMedian`, `BbTree.openNodeMedian`, `medianGap`, `treeMedianGap`,
  `openNodeTrend`, `treeOpenNodeTrend`, `gnnPredictionRatio`, `DynamicFeatures`,
  `DynamicFeatures.toVec`, `DynamicFeatures.ofState`, `dynamicLogisticProb`,
  `dynamicClassifier`.
- **Evaluation metrics**: `meanPctRelError`, `correctCount`, `falsePositiveCount`,
  `falseNegativeCount`, `correctFraction`, `falsePositiveFraction`, `falseNegativeFraction`,
  `majorityClass`, `majorityClassifier`.

## Source correspondence

From `arXiv:2411.18321`:

- `background.tex`, `\label{eq:MILP}`: `MilpInstance`, `MilpInstance.contVars`,
  `MilpInstance.IsLpFeasible`, `MilpInstance.IsMilpFeasible`, `MilpInstance.IsLpOptimal`,
  `MilpInstance.IsMilpOptimal`, `MilpInstance.optVal`, `MilpInstance.rootLpVal`.
- `background.tex`, `\label{sec:background}`: `BbTree`, `BbTree.innerNodes`, `BbTree.leafNodes`,
  `BbTree.openNodes`, `CanPruneByBound`, `BbTree.openLowerBound`, `BbTree.dualBound`,
  `IsSoundBbSnapshot`, `SolvingPhase`, `classifyPhase`.
- `related.tex`, `\label{eq:estimate_classifier}`, `\label{eq:rank1_classifier}`:
  `BbTree.minOpenEstimate`, `bestEstimateClassifier`, `BbTree.rankOneOpenNodes`,
  `rankOneClassifier`.
- `methodology.tex`, `\label{sec:methodology_objpred}`, `\label{eq:gnn_classifier}`:
  `BipartiteMilpGraph`, `BipartiteGnnArch`, `BipartiteGnnParams`, `BipartiteGnnParams.gnnEval`,
  `targetDirect`, `targetRatio`, `targetShift`, `reconstructDirect`, `reconstructRatio`,
  `reconstructShift`, `gnnClassifier`, `gnnGraphClassifier`.
- `methodology.tex`, `\label{sec:methodology_phase}`, `\label{eq:gap}`, `\label{eq:tree_weight}`,
  `\label{eq:median_gap}`: `scipGap`, `BbTree.treeWeight`, `finsetMedian`, `medianGap`,
  `openNodeTrend`, `gnnPredictionRatio`, `DynamicFeatures`, `dynamicLogisticProb`,
  `dynamicClassifier`.
- `results.tex`, `\label{fig:phase_analysis}`, `\label{eq:error}`, `\label{tab:results}`:
  `DetailedPhase`, `classifyDetailedPhase`, `meanPctRelError`, `correctFraction`,
  `falsePositiveFraction`, `falseNegativeFraction`, `majorityClass`, `majorityClassifier`.
-/

@[expose] public section

namespace Papers.arxiv_2411_18321

open scoped Matrix

/-! ### 1. MILP Problem and LP Relaxation -/

/-- A Mixed Integer Linear Program (MILP) in inequality form over constraint indices `m` and
variable indices `n`, given by `A ∈ ℚ^{m × n}`, `b ∈ ℚ^m`, `c ∈ ℚ^n`, and integer variable
index set `intVars`. -/
@[ext]
structure MilpInstance (m n : Type*) where
  /-- Rational constraint matrix `A ∈ ℚ^{m × n}`. -/
  constraintMatrix : Matrix m n ℚ
  /-- Rational right-hand side vector `b ∈ ℚ^m`. -/
  rhs : m → ℚ
  /-- Rational objective cost vector `c ∈ ℚ^n`. -/
  cost : n → ℚ
  /-- Subset of integer-constrained variable indices `I ⊆ n`. -/
  intVars : Finset n

namespace MilpInstance

section BasicAccessors
variable {m n : Type*}

/-- The continuous variable indices `C = univ \ I` complementary to `P.intVars`. -/
def contVars [Fintype n] [DecidableEq n] (P : MilpInstance m n) : Finset n :=
  Finset.univ \ P.intVars
lemma contVars_def [Fintype n] [DecidableEq n] (P : MilpInstance m n) :
    P.contVars = Finset.univ \ P.intVars := rfl
@[simp, grind =] lemma mem_contVars_iff [Fintype n] [DecidableEq n] (P : MilpInstance m n)
    {j : n} : j ∈ P.contVars ↔ j ∉ P.intVars := by simp [contVars]
/-- The integer and continuous variable sets are disjoint. -/
lemma disjoint_intVars_contVars [Fintype n] [DecidableEq n] (P : MilpInstance m n) :
    Disjoint P.intVars P.contVars := by simp [Finset.disjoint_left]
/-- The integer and continuous variable sets partition all variable indices. -/
@[simp] lemma intVars_union_contVars [Fintype n] [DecidableEq n] (P : MilpInstance m n) :
    P.intVars ∪ P.contVars = Finset.univ := by simp [contVars]

/-- Real-valued constraint matrix obtained by casting `P.constraintMatrix` entrywise to `ℝ`. -/
def realMatrix (P : MilpInstance m n) : Matrix m n ℝ :=
  P.constraintMatrix.map (Rat.cast : ℚ → ℝ)
lemma realMatrix_def (P : MilpInstance m n) :
    P.realMatrix = P.constraintMatrix.map (Rat.cast : ℚ → ℝ) := rfl
@[simp, grind =] lemma realMatrix_apply (P : MilpInstance m n) (i : m) (j : n) :
    P.realMatrix i j = (P.constraintMatrix i j : ℝ) := rfl

/-- Real-valued right-hand side vector obtained by casting `P.rhs` to `ℝ`. -/
def realRhs (P : MilpInstance m n) : m → ℝ := fun i ↦ (P.rhs i : ℝ)
lemma realRhs_def (P : MilpInstance m n) : P.realRhs = fun i ↦ (P.rhs i : ℝ) := rfl
@[simp, grind =] lemma realRhs_apply (P : MilpInstance m n) (i : m) :
    P.realRhs i = (P.rhs i : ℝ) := rfl

/-- Real-valued objective cost vector obtained by casting `P.cost` to `ℝ`. -/
def realCost (P : MilpInstance m n) : n → ℝ := fun j ↦ (P.cost j : ℝ)
lemma realCost_def (P : MilpInstance m n) : P.realCost = fun j ↦ (P.cost j : ℝ) := rfl
@[simp, grind =] lemma realCost_apply (P : MilpInstance m n) (j : n) :
    P.realCost j = (P.cost j : ℝ) := rfl

/-- Linear objective function `c ⬝ᵥ x` of `P` at vector `x : n → ℝ`. -/
def objective [Fintype n] (P : MilpInstance m n) (x : n → ℝ) : ℝ := P.realCost ⬝ᵥ x
lemma objective_def [Fintype n] (P : MilpInstance m n) (x : n → ℝ) :
    P.objective x = P.realCost ⬝ᵥ x := rfl
@[simp, grind =] lemma objective_apply [Fintype n] (P : MilpInstance m n) (x : n → ℝ) :
    P.objective x = ∑ j : n, (P.cost j : ℝ) * x j := rfl

end BasicAccessors

section FeasibilityAndOptimality
variable {m n : Type*} [Fintype n]

/-- Feasibility of `x : n → ℝ` for the root LP relaxation of `P`: `A *ᵥ x ≥ b` and `x ≥ 0`. -/
def IsLpFeasible (P : MilpInstance m n) (x : n → ℝ) : Prop :=
  LinearProgramming.IsIneqPrimalFeasible P.realMatrix P.realRhs x
lemma isLpFeasible_def (P : MilpInstance m n) (x : n → ℝ) :
    P.IsLpFeasible x = LinearProgramming.IsIneqPrimalFeasible P.realMatrix P.realRhs x := rfl
@[simp, grind =] lemma isLpFeasible_iff (P : MilpInstance m n) (x : n → ℝ) :
    P.IsLpFeasible x ↔ (∀ i, P.realRhs i ≤ (P.realMatrix *ᵥ x) i) ∧ ∀ j, 0 ≤ x j :=
  LinearProgramming.isIneqPrimalFeasible_iff

/-- Feasibility of `x : n → ℝ` for the MILP `P`: LP feasibility plus integrality on `P.intVars`.
-/
def IsMilpFeasible (P : MilpInstance m n) (x : n → ℝ) : Prop :=
  P.IsLpFeasible x ∧ x ∈ mixedIntPoints (↑P.intVars : Set n)
lemma isMilpFeasible_def (P : MilpInstance m n) (x : n → ℝ) :
    P.IsMilpFeasible x = (P.IsLpFeasible x ∧ x ∈ mixedIntPoints (↑P.intVars : Set n)) := rfl
@[simp, grind =] lemma isMilpFeasible_iff (P : MilpInstance m n) (x : n → ℝ) :
    P.IsMilpFeasible x ↔ P.IsLpFeasible x ∧ ∀ j ∈ P.intVars, ∃ z : ℤ, (z : ℝ) = x j := by
  simp [IsMilpFeasible, mem_mixedIntPoints_iff]

/-- Every MILP-feasible vector is LP-feasible. -/
lemma IsMilpFeasible.to_isLpFeasible {P : MilpInstance m n} {x : n → ℝ}
    (hx : P.IsMilpFeasible x) : P.IsLpFeasible x := hx.1

/-- Every coordinate of an MILP-feasible vector is nonnegative. -/
lemma IsMilpFeasible.nonneg {P : MilpInstance m n} {x : n → ℝ}
    (hx : P.IsMilpFeasible x) (j : n) : 0 ≤ x j := hx.1.nonneg j

/-- Nonnegative-integer characterization of MILP feasibility over `(P.intVars, P.contVars)`. -/
lemma isMilpFeasible_iff_nat [DecidableEq n] (P : MilpInstance m n) (x : n → ℝ) :
    P.IsMilpFeasible x ↔
      (∀ i, P.realRhs i ≤ (P.realMatrix *ᵥ x) i) ∧
        (∀ j ∈ P.intVars, ∃ k : ℕ, (k : ℝ) = x j) ∧
        (∀ j ∈ P.contVars, 0 ≤ x j) := by
  rw [isMilpFeasible_iff, isLpFeasible_iff]
  constructor
  · rintro ⟨⟨hA, hx0⟩, hI⟩
    refine ⟨hA, fun j hj ↦ ?_, fun j _ ↦ hx0 j⟩
    obtain ⟨z, hz⟩ := hI j hj
    have hz0 : 0 ≤ z := by exact_mod_cast hz.symm ▸ hx0 j
    refine ⟨z.toNat, ?_⟩
    rw [← hz]; exact_mod_cast Int.toNat_of_nonneg hz0
  · rintro ⟨hA, hI, hC⟩
    refine ⟨⟨hA, fun j ↦ ?_⟩, fun j hj ↦ ?_⟩
    · by_cases hjI : j ∈ P.intVars
      · obtain ⟨k, hk⟩ := hI j hjI; rw [← hk]; exact Nat.cast_nonneg k
      · exact hC j (by simp [hjI])
    · obtain ⟨k, hk⟩ := hI j hj; exact ⟨(k : ℤ), by simpa using hk⟩

/-- The feasible set of the root LP relaxation of `P`. -/
def lpFeasibleSet (P : MilpInstance m n) : Set (n → ℝ) := {x | P.IsLpFeasible x}
lemma lpFeasibleSet_def (P : MilpInstance m n) :
    P.lpFeasibleSet = {x | P.IsLpFeasible x} := rfl
@[simp, grind =] lemma mem_lpFeasibleSet_iff (P : MilpInstance m n) (x : n → ℝ) :
    x ∈ P.lpFeasibleSet ↔ P.IsLpFeasible x := Iff.rfl

/-- The feasible set of the MILP `P`. -/
def milpFeasibleSet (P : MilpInstance m n) : Set (n → ℝ) := {x | P.IsMilpFeasible x}
lemma milpFeasibleSet_def (P : MilpInstance m n) :
    P.milpFeasibleSet = {x | P.IsMilpFeasible x} := rfl
@[simp, grind =] lemma mem_milpFeasibleSet_iff (P : MilpInstance m n) (x : n → ℝ) :
    x ∈ P.milpFeasibleSet ↔ P.IsMilpFeasible x := Iff.rfl

/-- The MILP feasible set is contained in the LP relaxation feasible set. -/
lemma milpFeasibleSet_subset_lpFeasibleSet (P : MilpInstance m n) :
    P.milpFeasibleSet ⊆ P.lpFeasibleSet := fun _ hx ↦ hx.to_isLpFeasible

/-- Optimality of `x : n → ℝ` for the root LP relaxation of `P`. -/
def IsLpOptimal (P : MilpInstance m n) (x : n → ℝ) : Prop :=
  LinearProgramming.IsIneqPrimalOptimal P.realMatrix P.realRhs P.realCost x
lemma isLpOptimal_def (P : MilpInstance m n) (x : n → ℝ) :
    P.IsLpOptimal x =
      LinearProgramming.IsIneqPrimalOptimal P.realMatrix P.realRhs P.realCost x := rfl
@[simp, grind =] lemma isLpOptimal_iff (P : MilpInstance m n) (x : n → ℝ) :
    P.IsLpOptimal x ↔
      P.IsLpFeasible x ∧ ∀ x', P.IsLpFeasible x' → P.objective x ≤ P.objective x' :=
  LinearProgramming.isIneqPrimalOptimal_iff

/-- Optimality of `x : n → ℝ` for the MILP `P`. -/
def IsMilpOptimal (P : MilpInstance m n) (x : n → ℝ) : Prop :=
  P.IsMilpFeasible x ∧ ∀ x', P.IsMilpFeasible x' → P.objective x ≤ P.objective x'
lemma isMilpOptimal_def (P : MilpInstance m n) (x : n → ℝ) :
    P.IsMilpOptimal x =
      (P.IsMilpFeasible x ∧ ∀ x', P.IsMilpFeasible x' → P.objective x ≤ P.objective x') := rfl
@[simp, grind =] lemma isMilpOptimal_iff (P : MilpInstance m n) (x : n → ℝ) :
    P.IsMilpOptimal x ↔
      P.IsMilpFeasible x ∧ ∀ x', P.IsMilpFeasible x' → P.objective x ≤ P.objective x' := Iff.rfl

/-- Every MILP-optimal solution is MILP-feasible. -/
lemma IsMilpOptimal.isMilpFeasible {P : MilpInstance m n} {x : n → ℝ}
    (hx : P.IsMilpOptimal x) : P.IsMilpFeasible x := hx.1

/-- Every MILP-optimal solution minimizes `P.objective` over `P.IsMilpFeasible`. -/
lemma IsMilpOptimal.le_objective {P : MilpInstance m n} {x x' : n → ℝ}
    (hx : P.IsMilpOptimal x) (hx' : P.IsMilpFeasible x') : P.objective x ≤ P.objective x' :=
  hx.2 x' hx'

/-- Optimal objective value `z^* = inf {c ⬝ᵥ x | x ∈ milpFeasibleSet}` of the MILP `P`. -/
noncomputable def optVal (P : MilpInstance m n) : ℝ := sInf (P.objective '' P.milpFeasibleSet)
lemma optVal_def (P : MilpInstance m n) :
    P.optVal = sInf (P.objective '' P.milpFeasibleSet) := rfl

/-- The objective value of any MILP-optimal solution equals `P.optVal`. -/
lemma IsMilpOptimal.objective_eq_optVal {P : MilpInstance m n} {x : n → ℝ}
    (hx : P.IsMilpOptimal x) : P.objective x = P.optVal :=
  (show IsLeast (P.objective '' P.milpFeasibleSet) (P.objective x) from
    ⟨⟨x, hx.isMilpFeasible, rfl⟩,
      by rintro _ ⟨x', hx', rfl⟩; exact hx.le_objective hx'⟩).csInf_eq.symm

/-- Optimal objective value `z^{LP} = inf {c ⬝ᵥ x | x ∈ lpFeasibleSet}` of the root LP relaxation.
-/
noncomputable def rootLpVal (P : MilpInstance m n) : ℝ := sInf (P.objective '' P.lpFeasibleSet)
lemma rootLpVal_def (P : MilpInstance m n) :
    P.rootLpVal = sInf (P.objective '' P.lpFeasibleSet) := rfl

/-- The objective value of any root LP-optimal solution equals `P.rootLpVal`. -/
lemma IsLpOptimal.objective_eq_rootLpVal {P : MilpInstance m n} {x : n → ℝ}
    (hx : P.IsLpOptimal x) : P.objective x = P.rootLpVal :=
  LinearProgramming.IsIneqPrimalOptimal.dotProduct_eq_sInf hx

end FeasibilityAndOptimality

end MilpInstance

/-! ### 2. Binary Branch-and-Bound Trees, Subproblems, Bounds, and Solving Phases -/

/-- Explicit binary Branch-and-Bound (B&B) search tree recording at each node its LP relaxation
lower bound `z^{LP}_i` and SCIP node estimate `ĉ(i)`. Nodes are addressed by binary paths
`List Bool` starting from `[]` at the root. -/
inductive BbTree where
  /-- An unprocessed open node in `O_t`. -/
  | openNode (lpBound : ℝ) (estimate : ℝ) : BbTree
  /-- A processed leaf node in `L_t` (pruned or yielding an integer feasible solution). -/
  | leafNode (lpBound : ℝ) (estimate : ℝ) : BbTree
  /-- A processed inner node in `I_t` that branched into left and right child subtrees. -/
  | branchNode (lpBound : ℝ) (estimate : ℝ) (left right : BbTree) : BbTree

/-- Depth `d(v)` of a node path `v : List Bool`, with root depth `0`. -/
def nodeDepth (v : List Bool) : ℕ := v.length

@[simp, grind =] lemma nodeDepth_def (v : List Bool) : nodeDepth v = v.length := rfl

namespace BbTree

/-- Prepending branch bit `b : Bool` as an embedding on `List Bool`. -/
def consEmb (b : Bool) : List Bool ↪ List Bool := ⟨(b :: ·), List.cons_injective⟩

@[simp, grind =] lemma consEmb_apply (b : Bool) (v : List Bool) : consEmb b v = b :: v := rfl

/-- The finite set `T_t` of all node paths in a B&B tree `T`. -/
def nodes : BbTree → Finset (List Bool)
  | .openNode _ _ => {[]}
  | .leafNode _ _ => {[]}
  | .branchNode _ _ left right =>
    insert [] (left.nodes.map (consEmb false) ∪ right.nodes.map (consEmb true))

@[simp] lemma nodes_openNode (b est : ℝ) : (openNode b est).nodes = {[]} := rfl
@[simp] lemma nodes_leafNode (b est : ℝ) : (leafNode b est).nodes = {[]} := rfl
@[simp] lemma nodes_branchNode (b est : ℝ) (left right : BbTree) :
    (branchNode b est left right).nodes =
      insert [] (left.nodes.map (consEmb false) ∪ right.nodes.map (consEmb true)) := rfl

/-- The root path `[]` always belongs to `T.nodes`. -/
@[simp] lemma nil_mem_nodes (T : BbTree) : [] ∈ T.nodes := by cases T <;> simp

/-- The finite set `I_t` of processed inner nodes of `T` that branched. -/
def innerNodes : BbTree → Finset (List Bool)
  | .openNode _ _ => ∅
  | .leafNode _ _ => ∅
  | .branchNode _ _ left right =>
    insert [] (left.innerNodes.map (consEmb false) ∪ right.innerNodes.map (consEmb true))

@[simp] lemma innerNodes_openNode (b est : ℝ) : (openNode b est).innerNodes = ∅ := rfl
@[simp] lemma innerNodes_leafNode (b est : ℝ) : (leafNode b est).innerNodes = ∅ := rfl
@[simp] lemma innerNodes_branchNode (b est : ℝ) (left right : BbTree) :
    (branchNode b est left right).innerNodes =
      insert [] (left.innerNodes.map (consEmb false) ∪ right.innerNodes.map (consEmb true)) := rfl

/-- The finite set `L_t` of processed leaf nodes of `T` (pruned or integer feasible). -/
def leafNodes : BbTree → Finset (List Bool)
  | .openNode _ _ => ∅
  | .leafNode _ _ => {[]}
  | .branchNode _ _ left right =>
    left.leafNodes.map (consEmb false) ∪ right.leafNodes.map (consEmb true)

@[simp] lemma leafNodes_openNode (b est : ℝ) : (openNode b est).leafNodes = ∅ := rfl
@[simp] lemma leafNodes_leafNode (b est : ℝ) : (leafNode b est).leafNodes = {[]} := rfl
@[simp] lemma leafNodes_branchNode (b est : ℝ) (left right : BbTree) :
    (branchNode b est left right).leafNodes =
      left.leafNodes.map (consEmb false) ∪ right.leafNodes.map (consEmb true) := rfl

/-- The finite set `O_t` of open (unprocessed) nodes of `T`. -/
def openNodes : BbTree → Finset (List Bool)
  | .openNode _ _ => {[]}
  | .leafNode _ _ => ∅
  | .branchNode _ _ left right =>
    left.openNodes.map (consEmb false) ∪ right.openNodes.map (consEmb true)

@[simp] lemma openNodes_openNode (b est : ℝ) : (openNode b est).openNodes = {[]} := rfl
@[simp] lemma openNodes_leafNode (b est : ℝ) : (leafNode b est).openNodes = ∅ := rfl
@[simp] lemma openNodes_branchNode (b est : ℝ) (left right : BbTree) :
    (branchNode b est left right).openNodes =
      left.openNodes.map (consEmb false) ∪ right.openNodes.map (consEmb true) := rfl

/-- The finite set `I_t ∪ L_t` of processed nodes in `T`. -/
def processedNodes (T : BbTree) : Finset (List Bool) := T.innerNodes ∪ T.leafNodes

lemma processedNodes_def (T : BbTree) : T.processedNodes = T.innerNodes ∪ T.leafNodes := rfl

@[simp, grind =] lemma mem_processedNodes_iff (T : BbTree) (v : List Bool) :
    v ∈ T.processedNodes ↔ v ∈ T.innerNodes ∨ v ∈ T.leafNodes := Finset.mem_union

/-- The node LP relaxation lower bound `z^{LP}_v` stored at path `v` (`0` off `T.nodes`). -/
def lpBoundAt : BbTree → List Bool → ℝ
  | .openNode b _, [] => b
  | .leafNode b _, [] => b
  | .branchNode b _ _ _, [] => b
  | .openNode _ _, _ :: _ => 0
  | .leafNode _ _, _ :: _ => 0
  | .branchNode _ _ left _, false :: rest => left.lpBoundAt rest
  | .branchNode _ _ _ right, true :: rest => right.lpBoundAt rest

@[simp] lemma lpBoundAt_openNode_nil (b est : ℝ) : (openNode b est).lpBoundAt [] = b := rfl
@[simp] lemma lpBoundAt_leafNode_nil (b est : ℝ) : (leafNode b est).lpBoundAt [] = b := rfl
@[simp] lemma lpBoundAt_branchNode_nil (b est : ℝ) (l r : BbTree) :
    (branchNode b est l r).lpBoundAt [] = b := rfl
@[simp] lemma lpBoundAt_branchNode_false (b est : ℝ) (l r : BbTree) (u : List Bool) :
    (branchNode b est l r).lpBoundAt (false :: u) = l.lpBoundAt u := rfl
@[simp] lemma lpBoundAt_branchNode_true (b est : ℝ) (l r : BbTree) (u : List Bool) :
    (branchNode b est l r).lpBoundAt (true :: u) = r.lpBoundAt u := rfl

/-- The SCIP node estimate `ĉ(v)` stored at path `v` (`0` off `T.nodes`). -/
def estimateAt : BbTree → List Bool → ℝ
  | .openNode _ est, [] => est
  | .leafNode _ est, [] => est
  | .branchNode _ est _ _, [] => est
  | .openNode _ _, _ :: _ => 0
  | .leafNode _ _, _ :: _ => 0
  | .branchNode _ _ left _, false :: rest => left.estimateAt rest
  | .branchNode _ _ _ right, true :: rest => right.estimateAt rest

@[simp] lemma estimateAt_openNode_nil (b est : ℝ) : (openNode b est).estimateAt [] = est := rfl
@[simp] lemma estimateAt_leafNode_nil (b est : ℝ) : (leafNode b est).estimateAt [] = est := rfl
@[simp] lemma estimateAt_branchNode_nil (b est : ℝ) (l r : BbTree) :
    (branchNode b est l r).estimateAt [] = est := rfl
@[simp] lemma estimateAt_branchNode_false (b est : ℝ) (l r : BbTree) (u : List Bool) :
    (branchNode b est l r).estimateAt (false :: u) = l.estimateAt u := rfl
@[simp] lemma estimateAt_branchNode_true (b est : ℝ) (l r : BbTree) (u : List Bool) :
    (branchNode b est l r).estimateAt (true :: u) = r.estimateAt u := rfl

/-- The LP relaxation bound stored at the root `[]` of `T`. -/
def rootLpBound (T : BbTree) : ℝ := T.lpBoundAt []

@[simp, grind =] lemma rootLpBound_def (T : BbTree) : T.rootLpBound = T.lpBoundAt [] := rfl

/-- The open-node minimum LP lower bound `z̲(t) = min_{i ∈ O_t} z^{LP}_i` (`0` when `O_t = ∅`).
-/
noncomputable def openLowerBound (T : BbTree) : ℝ :=
  if h : T.openNodes.Nonempty then T.openNodes.inf' h T.lpBoundAt else 0

lemma openLowerBound_def (T : BbTree) :
    T.openLowerBound =
      if h : T.openNodes.Nonempty then T.openNodes.inf' h T.lpBoundAt else 0 := rfl

/-- On any nonempty open-node set `T.openNodes`, `T.openLowerBound` equals `Finset.inf'`. -/
lemma openLowerBound_eq_inf' {T : BbTree} (h : T.openNodes.Nonempty) :
    T.openLowerBound = T.openNodes.inf' h T.lpBoundAt := by
  rw [openLowerBound_def]; split_ifs; rfl

/-- When `T.openNodes` is empty, `T.openLowerBound` evaluates to `0`. -/
lemma openLowerBound_eq_zero_of_empty {T : BbTree} (h : T.openNodes = ∅) :
    T.openLowerBound = 0 := by
  rw [openLowerBound_def]
  split_ifs with hne
  · exact absurd h (Finset.nonempty_iff_ne_empty.mp hne)
  · rfl

/-- Every open node's LP bound is at least `T.openLowerBound`. -/
lemma openLowerBound_le {T : BbTree} {v : List Bool} (hv : v ∈ T.openNodes) :
    T.openLowerBound ≤ T.lpBoundAt v := by
  rw [openLowerBound_eq_inf' ⟨v, hv⟩]
  exact Finset.inf'_le T.lpBoundAt hv

/-- Alias for `BbTree.openLowerBound` representing the open-node lower bound `z̲(t)`. -/
noncomputable abbrev globalLowerBound (T : BbTree) : ℝ := T.openLowerBound
lemma globalLowerBound_def (T : BbTree) : T.globalLowerBound = T.openLowerBound := rfl

/-- The valid global dual bound `min(z̄(t), min_{i ∈ O_t} z^{LP}_i)` accounting for both open
nodes and an incumbent value. -/
noncomputable def dualBound (T : BbTree) (incumbent : Option ℝ) : ℝ :=
  match incumbent with
  | none => T.openLowerBound
  | some zBar => if T.openNodes.Nonempty then min zBar T.openLowerBound else zBar
lemma dualBound_def (T : BbTree) (incumbent : Option ℝ) :
    T.dualBound incumbent =
      match incumbent with
      | none => T.openLowerBound
      | some zBar => if T.openNodes.Nonempty then min zBar T.openLowerBound else zBar := rfl
@[simp, grind =] lemma dualBound_none (T : BbTree) : T.dualBound none = T.openLowerBound := rfl

/-- Evaluation of `BbTree.dualBound` with an incumbent when `O_t` is nonempty. -/
lemma dualBound_some_of_nonempty {T : BbTree} (h : T.openNodes.Nonempty) (zBar : ℝ) :
    T.dualBound (some zBar) = min zBar T.openLowerBound := by
  rw [dualBound_def]; dsimp only; split_ifs; rfl

/-- Evaluation of `BbTree.dualBound` with an incumbent when `O_t` is empty. -/
lemma dualBound_some_of_empty {T : BbTree} (h : T.openNodes = ∅) (zBar : ℝ) :
    T.dualBound (some zBar) = zBar := by
  rw [dualBound_def]; dsimp only; split_ifs with hne
  · exact absurd h (Finset.nonempty_iff_ne_empty.mp hne)
  · rfl

end BbTree

/-- Pruning criterion by bound: a node with LP bound `lpBound` can be pruned against incumbent
value `incumbent` when `incumbent ≤ lpBound`. -/
def CanPruneByBound (lpBound incumbent : ℝ) : Prop := incumbent ≤ lpBound

lemma canPruneByBound_def (lpBound incumbent : ℝ) :
    CanPruneByBound lpBound incumbent = (incumbent ≤ lpBound) := rfl

@[simp, grind =] lemma canPruneByBound_iff (lpBound incumbent : ℝ) :
    CanPruneByBound lpBound incumbent ↔ incumbent ≤ lpBound := Iff.rfl

section SubproblemBoxes
variable {m n : Type*}

/-- Membership of `x : n → ℝ` in a rational coordinate box `(lb, ub)`. -/
def InBox (lb ub : n → Option ℚ) (x : n → ℝ) : Prop :=
  (∀ j, match lb j with | none => True | some q => (q : ℝ) ≤ x j) ∧
  (∀ j, match ub j with | none => True | some q => x j ≤ (q : ℝ))

lemma inBox_def (lb ub : n → Option ℚ) (x : n → ℝ) :
    InBox lb ub x =
      ((∀ j, match lb j with | none => True | some q => (q : ℝ) ≤ x j) ∧
        (∀ j, match ub j with | none => True | some q => x j ≤ (q : ℝ))) := rfl

@[simp] lemma inBox_none (x : n → ℝ) : InBox (fun _ ↦ none) (fun _ ↦ none) x :=
  ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

/-- Single-variable integer disjunction splitting box `(lbP, ubP)` on integer variable `j` at
threshold `k : ℤ`, tightening `x_j ≤ k` on the left child and `x_j ≥ k + 1` on the right child. -/
def IsVarSplit (j : n) (k : ℤ)
    (lbP ubP lbL ubL lbR ubR : n → Option ℚ) : Prop :=
  lbL = lbP ∧
  (∀ j', j' ≠ j → ubL j' = ubP j') ∧
  (∀ x : ℝ, (match ubL j with | none => True | some q => x ≤ (q : ℝ)) ↔
    x ≤ (k : ℝ) ∧ match ubP j with | none => True | some q => x ≤ (q : ℝ)) ∧
  ubR = ubP ∧
  (∀ j', j' ≠ j → lbR j' = lbP j') ∧
  (∀ x : ℝ, (match lbR j with | none => True | some q => (q : ℝ) ≤ x) ↔
    ((k + 1 : ℤ) : ℝ) ≤ x ∧ match lbP j with | none => True | some q => (q : ℝ) ≤ x)

lemma isVarSplit_def (j : n) (k : ℤ)
    (lbP ubP lbL ubL lbR ubR : n → Option ℚ) :
    IsVarSplit j k lbP ubP lbL ubL lbR ubR =
      (lbL = lbP ∧
        (∀ j', j' ≠ j → ubL j' = ubP j') ∧
        (∀ x : ℝ, (match ubL j with | none => True | some q => x ≤ (q : ℝ)) ↔
          x ≤ (k : ℝ) ∧ match ubP j with | none => True | some q => x ≤ (q : ℝ)) ∧
        ubR = ubP ∧
        (∀ j', j' ≠ j → lbR j' = lbP j') ∧
        (∀ x : ℝ, (match lbR j with | none => True | some q => (q : ℝ) ≤ x) ↔
          ((k + 1 : ℤ) : ℝ) ≤ x ∧ match lbP j with | none => True | some q => (q : ℝ) ≤ x)) := rfl

/-- An integer-valued variable at an `IsVarSplit` node belongs to at least one child box. -/
lemma inBox_or_of_isVarSplit {j : n} {k : ℤ}
    {lbP ubP lbL ubL lbR ubR : n → Option ℚ}
    (hsplit : IsVarSplit j k lbP ubP lbL ubL lbR ubR)
    {x : n → ℝ} (hxP : InBox lbP ubP x) (hxj : ∃ z : ℤ, (z : ℝ) = x j) :
    InBox lbL ubL x ∨ InBox lbR ubR x := by
  rcases hsplit with ⟨rfl, hubL_ne, hubL_j, rfl, hlbR_ne, hlbR_j⟩
  obtain ⟨z, hz⟩ := hxj
  by_cases hzk : z ≤ k
  · left
    refine ⟨hxP.1, fun j' ↦ ?_⟩
    rcases eq_or_ne j' j with rfl | hj'
    · exact (hubL_j (x j')).mpr ⟨by rw [← hz]; exact_mod_cast hzk, hxP.2 j'⟩
    · rw [hubL_ne j' hj']; exact hxP.2 j'
  · right
    have hzk1 : k + 1 ≤ z := by omega
    refine ⟨fun j' ↦ ?_, hxP.2⟩
    rcases eq_or_ne j' j with rfl | hj'
    · exact (hlbR_j (x j')).mpr ⟨by rw [← hz]; exact_mod_cast hzk1, hxP.1 j'⟩
    · rw [hlbR_ne j' hj']; exact hxP.1 j'

/-- Subproblem LP feasible set of `P` under node box bounds `(lb, ub)`. -/
def MilpInstance.nodeLpFeasibleSet [Fintype n] (P : MilpInstance m n)
    (lb ub : n → Option ℚ) : Set (n → ℝ) := {x | P.IsLpFeasible x ∧ InBox lb ub x}

lemma MilpInstance.nodeLpFeasibleSet_def [Fintype n] (P : MilpInstance m n)
    (lb ub : n → Option ℚ) :
    P.nodeLpFeasibleSet lb ub = {x | P.IsLpFeasible x ∧ InBox lb ub x} := rfl

@[simp, grind =] lemma MilpInstance.mem_nodeLpFeasibleSet_iff [Fintype n] (P : MilpInstance m n)
    (lb ub : n → Option ℚ) (x : n → ℝ) :
    x ∈ P.nodeLpFeasibleSet lb ub ↔ P.IsLpFeasible x ∧ InBox lb ub x := Iff.rfl

/-- Subproblem MILP feasible set of `P` under node box bounds `(lb, ub)`. -/
def MilpInstance.nodeMilpFeasibleSet [Fintype n] (P : MilpInstance m n)
    (lb ub : n → Option ℚ) : Set (n → ℝ) := {x | P.IsMilpFeasible x ∧ InBox lb ub x}

lemma MilpInstance.nodeMilpFeasibleSet_def [Fintype n] (P : MilpInstance m n)
    (lb ub : n → Option ℚ) :
    P.nodeMilpFeasibleSet lb ub = {x | P.IsMilpFeasible x ∧ InBox lb ub x} := rfl

@[simp, grind =] lemma MilpInstance.mem_nodeMilpFeasibleSet_iff [Fintype n]
    (P : MilpInstance m n) (lb ub : n → Option ℚ) (x : n → ℝ) :
    x ∈ P.nodeMilpFeasibleSet lb ub ↔ P.IsMilpFeasible x ∧ InBox lb ub x := Iff.rfl

@[simp] lemma MilpInstance.nodeMilpFeasibleSet_none [Fintype n] (P : MilpInstance m n) :
    P.nodeMilpFeasibleSet (fun _ ↦ none) (fun _ ↦ none) = P.milpFeasibleSet := by ext x; simp

/-- Soundness predicate for a B&B snapshot `(T, lowerBox, upperBox, incumbent)` with respect to
MILP `P`: unbounded root, MILP-feasible incumbent, exhaustive branching covers at inner nodes,
valid LP lower bounds at all nodes, and incumbent domination (or emptiness) at processed leaves. -/
def IsSoundBbSnapshot [Fintype n] (P : MilpInstance m n) (T : BbTree)
    (lowerBox upperBox : List Bool → n → Option ℚ) (incumbent : Option (n → ℝ)) : Prop :=
  (∀ j, lowerBox [] j = none ∧ upperBox [] j = none) ∧
  (∀ xBar, incumbent = some xBar → P.IsMilpFeasible xBar) ∧
  (∀ v ∈ T.innerNodes,
    P.nodeMilpFeasibleSet (lowerBox v) (upperBox v) ⊆
      P.nodeMilpFeasibleSet (lowerBox (v ++ [false])) (upperBox (v ++ [false])) ∪
      P.nodeMilpFeasibleSet (lowerBox (v ++ [true])) (upperBox (v ++ [true]))) ∧
  (∀ v ∈ T.nodes, ∀ x ∈ P.nodeLpFeasibleSet (lowerBox v) (upperBox v),
    T.lpBoundAt v ≤ P.objective x) ∧
  (∀ v ∈ T.leafNodes, ∀ x ∈ P.nodeMilpFeasibleSet (lowerBox v) (upperBox v),
    ∃ xBar, incumbent = some xBar ∧ P.objective xBar ≤ P.objective x)

lemma isSoundBbSnapshot_def [Fintype n] (P : MilpInstance m n) (T : BbTree)
    (lowerBox upperBox : List Bool → n → Option ℚ) (incumbent : Option (n → ℝ)) :
    IsSoundBbSnapshot P T lowerBox upperBox incumbent =
      ((∀ j, lowerBox [] j = none ∧ upperBox [] j = none) ∧
        (∀ xBar, incumbent = some xBar → P.IsMilpFeasible xBar) ∧
        (∀ v ∈ T.innerNodes,
          P.nodeMilpFeasibleSet (lowerBox v) (upperBox v) ⊆
            P.nodeMilpFeasibleSet (lowerBox (v ++ [false])) (upperBox (v ++ [false])) ∪
            P.nodeMilpFeasibleSet (lowerBox (v ++ [true])) (upperBox (v ++ [true]))) ∧
        (∀ v ∈ T.nodes, ∀ x ∈ P.nodeLpFeasibleSet (lowerBox v) (upperBox v),
          T.lpBoundAt v ≤ P.objective x) ∧
        (∀ v ∈ T.leafNodes, ∀ x ∈ P.nodeMilpFeasibleSet (lowerBox v) (upperBox v),
          ∃ xBar, incumbent = some xBar ∧ P.objective xBar ≤ P.objective x)) := rfl

end SubproblemBoxes

section Phases

/-- The three MILP solving phases of Berthold--Hendel--Philipp (2018). -/
inductive SolvingPhase where
  /-- Phase 1: before the first integer-feasible solution is found. -/
  | feasibility
  /-- Phase 2: after the first feasible solution is found, before an optimal solution is found. -/
  | improvement
  /-- Phase 3: after an optimal solution is found, proving optimality until termination. -/
  | proving
  deriving DecidableEq, Repr

/-- The refined four-phase classification splitting Phase 2 at the `5%` optimality gap threshold. -/
inductive DetailedPhase where
  /-- Phase 1: before the first feasible solution is found. -/
  | feasibility
  /-- Phase 2a: from the first feasible solution up to within `5%` of `optVal`. -/
  | improvementToFivePct
  /-- Phase 2b: within `5%` of `optVal`, strictly before reaching `optVal`. -/
  | improvementFromFivePct
  /-- Phase 3: an optimal solution (`incumbent ≤ optVal`) has been found. -/
  | proving
  deriving DecidableEq, Repr

/-- Collapse a refined `DetailedPhase` into the coarse three-phase `SolvingPhase`. -/
def DetailedPhase.toSolvingPhase : DetailedPhase → SolvingPhase
  | .feasibility => .feasibility
  | .improvementToFivePct => .improvement
  | .improvementFromFivePct => .improvement
  | .proving => .proving

@[simp] lemma DetailedPhase.toSolvingPhase_feasibility :
    DetailedPhase.feasibility.toSolvingPhase = .feasibility := rfl
@[simp] lemma DetailedPhase.toSolvingPhase_improvementToFivePct :
    DetailedPhase.improvementToFivePct.toSolvingPhase = .improvement := rfl
@[simp] lemma DetailedPhase.toSolvingPhase_improvementFromFivePct :
    DetailedPhase.improvementFromFivePct.toSolvingPhase = .improvement := rfl
@[simp] lemma DetailedPhase.toSolvingPhase_proving :
    DetailedPhase.proving.toSolvingPhase = .proving := rfl

/-- Classify the current solving phase from `optVal` and optional incumbent value `incumbentVal`.
-/
noncomputable def classifyPhase (optVal : ℝ) (incumbentVal : Option ℝ) : SolvingPhase :=
  let _ := Classical.propDecidable
  match incumbentVal with
  | none => .feasibility
  | some zBar => if optVal < zBar then .improvement else .proving

lemma classifyPhase_def (optVal : ℝ) (incumbentVal : Option ℝ) :
    classifyPhase optVal incumbentVal =
      let _ := Classical.propDecidable
      match incumbentVal with
      | none => .feasibility
      | some zBar => if optVal < zBar then .improvement else .proving := rfl

@[simp, grind =] lemma classifyPhase_none (optVal : ℝ) :
    classifyPhase optVal none = .feasibility := rfl

/-- With an incumbent `zBar`, `classifyPhase` returns `.improvement` iff `optVal < zBar`. -/
lemma classifyPhase_some_eq_improvement_iff (optVal zBar : ℝ) :
    classifyPhase optVal (some zBar) = .improvement ↔ optVal < zBar := by
  rw [classifyPhase_def]; dsimp only; split_ifs with h <;> simp [h]

/-- With an incumbent `zBar`, `classifyPhase` returns `.proving` iff `zBar ≤ optVal`. -/
lemma classifyPhase_some_eq_proving_iff (optVal zBar : ℝ) :
    classifyPhase optVal (some zBar) = .proving ↔ zBar ≤ optVal := by
  rw [classifyPhase_def]; dsimp only
  split_ifs with h
  · simp [h]
  · simp [not_lt.mp h]

/-- Classify the refined four-phase solver state from `optVal` and `incumbentVal`, splitting
Phase 2 at relative distance `5 / 100 * |optVal|`. -/
noncomputable def classifyDetailedPhase (optVal : ℝ) (incumbentVal : Option ℝ) : DetailedPhase :=
  let _ := Classical.propDecidable
  match incumbentVal with
  | none => .feasibility
  | some zBar =>
    if zBar ≤ optVal then .proving
    else if |zBar - optVal| ≤ (5 / 100 : ℝ) * |optVal| then .improvementFromFivePct
    else .improvementToFivePct

lemma classifyDetailedPhase_def (optVal : ℝ) (incumbentVal : Option ℝ) :
    classifyDetailedPhase optVal incumbentVal =
      let _ := Classical.propDecidable
      match incumbentVal with
      | none => .feasibility
      | some zBar =>
        if zBar ≤ optVal then .proving
        else if |zBar - optVal| ≤ (5 / 100 : ℝ) * |optVal| then .improvementFromFivePct
        else .improvementToFivePct := rfl

/-- Coarsening `classifyDetailedPhase` always recovers `classifyPhase`. -/
@[simp] lemma toSolvingPhase_classifyDetailedPhase (optVal : ℝ) (incumbentVal : Option ℝ) :
    (classifyDetailedPhase optVal incumbentVal).toSolvingPhase =
      classifyPhase optVal incumbentVal := by
  cases incumbentVal with
  | none => rfl
  | some zBar =>
    rw [classifyDetailedPhase_def, classifyPhase_def]; dsimp only
    rcases le_or_gt zBar optVal with hle | hlt
    · simp [hle, not_lt.mpr hle]
    · simp [not_le.mpr hlt, hlt]; split_ifs <;> rfl

end Phases

/-! ### 3. Berthold--Hendel--Philipp (2018) Phase-Transition Classifiers -/

namespace BbTree

/-- Minimum SCIP node estimate `ĉ^{min}(t) = min_{i ∈ O_t} ĉ(i)` among open nodes (`0` on `∅`).
-/
noncomputable def minOpenEstimate (T : BbTree) : ℝ :=
  if h : T.openNodes.Nonempty then T.openNodes.inf' h T.estimateAt else 0

lemma minOpenEstimate_def (T : BbTree) :
    T.minOpenEstimate =
      if h : T.openNodes.Nonempty then T.openNodes.inf' h T.estimateAt else 0 := rfl

/-- On nonempty `T.openNodes`, `T.minOpenEstimate` equals `Finset.inf'`. -/
lemma minOpenEstimate_eq_inf' {T : BbTree} (h : T.openNodes.Nonempty) :
    T.minOpenEstimate = T.openNodes.inf' h T.estimateAt := by
  rw [minOpenEstimate_def]; split_ifs; rfl

/-- Every open node's estimate is at least `T.minOpenEstimate`. -/
lemma minOpenEstimate_le {T : BbTree} {v : List Bool} (hv : v ∈ T.openNodes) :
    T.minOpenEstimate ≤ T.estimateAt v := by
  rw [minOpenEstimate_eq_inf' ⟨v, hv⟩]
  exact Finset.inf'_le T.estimateAt hv

end BbTree

/-- Single-step difference `z̄(s) - ĉ^{min}(s)` in `WithTop ℝ` (`⊤` if no incumbent or `O_s = ∅`).
-/
noncomputable def bestEstimateStepDiff (T : BbTree) (inc : Option ℝ) : WithTop ℝ :=
  match inc with
  | none => ⊤
  | some zBar => if T.openNodes.Nonempty then ((zBar - T.minOpenEstimate : ℝ) : WithTop ℝ) else ⊤

lemma bestEstimateStepDiff_def (T : BbTree) (inc : Option ℝ) :
    bestEstimateStepDiff T inc =
      match inc with
      | none => ⊤
      | some zBar =>
        if T.openNodes.Nonempty then ((zBar - T.minOpenEstimate : ℝ) : WithTop ℝ) else ⊤ := rfl

@[simp, grind =] lemma bestEstimateStepDiff_lt_zero_iff (T : BbTree) (inc : Option ℝ) :
    bestEstimateStepDiff T inc < (0 : WithTop ℝ) ↔
      ∃ zBar, inc = some zBar ∧ T.openNodes.Nonempty ∧ zBar - T.minOpenEstimate < 0 := by
  cases inc with
  | none => simp [bestEstimateStepDiff_def]
  | some zBar =>
    rw [bestEstimateStepDiff_def]; dsimp only
    split_ifs with hne
    · simp only [Option.some.injEq, exists_eq_left', hne, true_and]; exact WithTop.coe_lt_coe
    · simp [hne]

/-- Berthold--Hendel--Philipp best-estimate phase-transition classifier `C^{est}` returning `1` iff
`min_{s ≤ t} (z̄(s) - ĉ^{min}(s)) < 0`, and `0` otherwise. -/
noncomputable def bestEstimateClassifier (t : ℕ) (trees : Fin (t + 1) → BbTree)
    (incumbentVal : Fin (t + 1) → Option ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if (Finset.univ : Finset (Fin (t + 1))).inf' Finset.univ_nonempty
      (fun s ↦ bestEstimateStepDiff (trees s) (incumbentVal s)) < (0 : WithTop ℝ)
  then 1 else 0

lemma bestEstimateClassifier_def (t : ℕ) (trees : Fin (t + 1) → BbTree)
    (incumbentVal : Fin (t + 1) → Option ℝ) :
    bestEstimateClassifier t trees incumbentVal =
      let _ := Classical.propDecidable
      if (Finset.univ : Finset (Fin (t + 1))).inf' Finset.univ_nonempty
          (fun s ↦ bestEstimateStepDiff (trees s) (incumbentVal s)) < (0 : WithTop ℝ)
      then 1 else 0 := rfl

@[simp, grind =] lemma bestEstimateClassifier_eq_one_iff (t : ℕ) (trees : Fin (t + 1) → BbTree)
    (incumbentVal : Fin (t + 1) → Option ℝ) :
    bestEstimateClassifier t trees incumbentVal = 1 ↔
      ∃ s : Fin (t + 1), ∃ zBar, incumbentVal s = some zBar ∧
        (trees s).openNodes.Nonempty ∧ zBar - (trees s).minOpenEstimate < 0 := by
  rw [bestEstimateClassifier_def]; dsimp only
  split_ifs with hlt
  · simp only [true_iff]
    obtain ⟨s, -, hs⟩ := (Finset.inf'_lt_iff Finset.univ_nonempty).mp hlt
    exact ⟨s, (bestEstimateStepDiff_lt_zero_iff (trees s) (incumbentVal s)).mp hs⟩
  · simp only [false_iff, not_exists]
    intro s zBar h_ex
    apply hlt
    rw [Finset.inf'_lt_iff]
    exact ⟨s, Finset.mem_univ s, (bestEstimateStepDiff_lt_zero_iff _ _).mpr ⟨zBar, h_ex⟩⟩

namespace BbTree

/-- Infimum of SCIP estimates over all processed nodes `j ∈ I_t ∪ L_t` at depth `d`, valued in
`WithTop ℝ` so the empty-depth case equals `⊤`. -/
noncomputable def minProcessedEstimateAtDepth (T : BbTree) (d : ℕ) : WithTop ℝ :=
  (T.processedNodes.filter fun j ↦ nodeDepth j = d).inf fun j ↦ (T.estimateAt j : WithTop ℝ)

lemma minProcessedEstimateAtDepth_def (T : BbTree) (d : ℕ) :
    T.minProcessedEstimateAtDepth d =
      (T.processedNodes.filter fun j ↦ nodeDepth j = d).inf
        fun j ↦ (T.estimateAt j : WithTop ℝ) := rfl

@[simp, grind =] lemma coe_le_minProcessedEstimateAtDepth_iff (T : BbTree) (d : ℕ) (est : ℝ) :
    (est : WithTop ℝ) ≤ T.minProcessedEstimateAtDepth d ↔
      ∀ j ∈ T.processedNodes, nodeDepth j = d → est ≤ T.estimateAt j := by
  rw [minProcessedEstimateAtDepth_def, Finset.le_inf_iff]
  simp only [Finset.mem_filter, and_imp, WithTop.coe_le_coe]

/-- The rank-1 open node set `R^1(t)` consisting of open nodes `i ∈ O_t` whose estimate is at most
`minProcessedEstimateAtDepth T (nodeDepth i)`. -/
noncomputable def rankOneOpenNodes (T : BbTree) : Finset (List Bool) :=
  let _ := Classical.propDecidable
  T.openNodes.filter fun i ↦
    (T.estimateAt i : WithTop ℝ) ≤ T.minProcessedEstimateAtDepth (nodeDepth i)

lemma rankOneOpenNodes_def (T : BbTree) :
    T.rankOneOpenNodes =
      let _ := Classical.propDecidable
      T.openNodes.filter fun i ↦
        (T.estimateAt i : WithTop ℝ) ≤ T.minProcessedEstimateAtDepth (nodeDepth i) := rfl

@[simp, grind =] lemma mem_rankOneOpenNodes_iff (T : BbTree) (i : List Bool) :
    i ∈ T.rankOneOpenNodes ↔
      i ∈ T.openNodes ∧
        ∀ j ∈ T.processedNodes, nodeDepth j = nodeDepth i → T.estimateAt i ≤ T.estimateAt j := by
  let _ := Classical.propDecidable
  rw [rankOneOpenNodes_def]; dsimp only
  rw [Finset.mem_filter, coe_le_minProcessedEstimateAtDepth_iff]

end BbTree

/-- Berthold--Hendel--Philipp rank-1 phase-transition classifier `C^{rank-1}` returning `1` iff
`min_{s ≤ t} |R^1(s)| = 0`, and `0` otherwise. -/
noncomputable def rankOneClassifier (t : ℕ) (trees : Fin (t + 1) → BbTree) : ℕ :=
  if (Finset.univ : Finset (Fin (t + 1))).inf' Finset.univ_nonempty
      (fun s ↦ (trees s).rankOneOpenNodes.card) = 0
  then 1 else 0

lemma rankOneClassifier_def (t : ℕ) (trees : Fin (t + 1) → BbTree) :
    rankOneClassifier t trees =
      if (Finset.univ : Finset (Fin (t + 1))).inf' Finset.univ_nonempty
          (fun s ↦ (trees s).rankOneOpenNodes.card) = 0
      then 1 else 0 := rfl

@[simp, grind =] lemma rankOneClassifier_eq_one_iff (t : ℕ) (trees : Fin (t + 1) → BbTree) :
    rankOneClassifier t trees = 1 ↔ ∃ s : Fin (t + 1), (trees s).rankOneOpenNodes = ∅ := by
  rw [rankOneClassifier_def]
  split_ifs with h0
  · simp only [true_iff]
    obtain ⟨s, -, hs⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun s ↦ (trees s).rankOneOpenNodes.card)
    exact ⟨s, Finset.card_eq_zero.mp (hs.symm.trans h0)⟩
  · simp only [false_iff, not_exists]
    intro s hs
    apply h0
    exact Nat.eq_zero_of_le_zero <|
      (Finset.inf'_le (fun u ↦ (trees u).rankOneOpenNodes.card) (Finset.mem_univ s)).trans_eq
        (Finset.card_eq_zero.mpr hs)

/-! ### 4. Bipartite MILP Graph, Two-Half-Convolution GNN, Targets, and Static Classifier -/

/-- Bipartite graph representation `X_G = (C, V, A)` of an MILP with constraint features
`C ∈ ℝ^{m × d_c}`, variable features `V ∈ ℝ^{n × d_v}`, and adjacency matrix `A ∈ ℝ^{m × n}`. -/
@[ext]
structure BipartiteMilpGraph (m n : Type*) (dc dv : ℕ) where
  /-- Constraint node feature matrix `C ∈ ℝ^{m × d_c}`. -/
  constraintFeat : Matrix m (Fin dc) ℝ
  /-- Variable node feature matrix `V ∈ ℝ^{n × d_v}`. -/
  varFeat : Matrix n (Fin dv) ℝ
  /-- Bipartite constraint--variable adjacency matrix `A ∈ ℝ^{m × n}`. -/
  adjMatrix : Matrix m n ℝ

namespace MilpInstance

/-- Weighted constraint--variable adjacency matrix given by the real constraint matrix `A`. -/
def bipartiteWeightedAdjacency {m n : Type*} (P : MilpInstance m n) : Matrix m n ℝ := P.realMatrix

lemma bipartiteWeightedAdjacency_def {m n : Type*} (P : MilpInstance m n) :
    P.bipartiteWeightedAdjacency = P.realMatrix := rfl

/-- Unweighted binary bipartite adjacency matrix connecting `i` and `j` iff `A_{ij} ≠ 0`. -/
def bipartiteAdjacency {m n : Type*} (P : MilpInstance m n) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if P.constraintMatrix i j ≠ 0 then 1 else 0

lemma bipartiteAdjacency_def {m n : Type*} (P : MilpInstance m n) :
    P.bipartiteAdjacency =
      Matrix.of fun i j ↦ if P.constraintMatrix i j ≠ 0 then 1 else 0 := rfl

@[simp, grind =] lemma bipartiteAdjacency_apply {m n : Type*} (P : MilpInstance m n)
    (i : m) (j : n) :
    P.bipartiteAdjacency i j = if P.constraintMatrix i j ≠ 0 then 1 else 0 := rfl

/-- Construct a `BipartiteMilpGraph` from `P` and feature matrices `cFeat`, `vFeat`. -/
def toBipartiteGraph {m n : Type*} {dc dv : ℕ} (P : MilpInstance m n)
    (cFeat : Matrix m (Fin dc) ℝ) (vFeat : Matrix n (Fin dv) ℝ) :
    BipartiteMilpGraph m n dc dv := ⟨cFeat, vFeat, P.bipartiteAdjacency⟩

lemma toBipartiteGraph_def {m n : Type*} {dc dv : ℕ} (P : MilpInstance m n)
    (cFeat : Matrix m (Fin dc) ℝ) (vFeat : Matrix n (Fin dv) ℝ) :
    P.toBipartiteGraph cFeat vFeat = ⟨cFeat, vFeat, P.bipartiteAdjacency⟩ := rfl

end MilpInstance

/-- Layer-width vector `dIn, hidden 0, …, hidden (k - 1), dOut` of length `k + 2`. -/
def layerWidths (dIn dOut : ℕ) {k : ℕ} (hidden : Fin k → ℕ) : Fin (k + 2) → ℕ
  | ⟨0, _⟩ => dIn
  | ⟨i + 1, _⟩ => if h : i < k then hidden ⟨i, h⟩ else dOut

@[simp] lemma layerWidths_zero (dIn dOut : ℕ) {k : ℕ} (hidden : Fin k → ℕ) :
    layerWidths dIn dOut hidden 0 = dIn := rfl

@[simp] lemma layerWidths_last (dIn dOut : ℕ) {k : ℕ} (hidden : Fin k → ℕ) :
    layerWidths dIn dOut hidden (Fin.last (k + 1)) = dOut := by simp [layerWidths, Fin.last]

/-- Multilayer perceptron specification over `ℝ` with widths `widths` and `Real.relu` hidden
activations. -/
def reluMlpSpec {L : ℕ} (widths : Fin (L + 1) → ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ L where
  width := widths
  activation := fun _ ↦ Real.relu

@[simp] lemma reluMlpSpec_width {L : ℕ} (widths : Fin (L + 1) → ℕ) :
    (reluMlpSpec widths).width = widths := rfl

@[simp] lemma reluMlpSpec_activation {L : ℕ} (widths : Fin (L + 1) → ℕ) (j : Fin (L - 1)) :
    (reluMlpSpec widths).activation j = Real.relu := rfl

/-- Evaluate a feedforward ReLU MLP (`TauCeti.Neuromanifold.MLPSpec`) of hidden widths `hidden`
from input `Fin dIn → ℝ` to output `Fin dOut → ℝ`. -/
def evalReluMlp {k : ℕ} (dIn dOut : ℕ) (hidden : Fin k → ℕ)
    (θ : (reluMlpSpec (layerWidths dIn dOut hidden)).Parameters) (x : Fin dIn → ℝ) :
    Fin dOut → ℝ :=
  fun j ↦ (reluMlpSpec (layerWidths dIn dOut hidden)).realize θ x
    (j.cast (layerWidths_last dIn dOut hidden).symm)

lemma evalReluMlp_def {k : ℕ} (dIn dOut : ℕ) (hidden : Fin k → ℕ)
    (θ : (reluMlpSpec (layerWidths dIn dOut hidden)).Parameters) (x : Fin dIn → ℝ) :
    evalReluMlp dIn dOut hidden θ x =
      fun j ↦ (reluMlpSpec (layerWidths dIn dOut hidden)).realize θ x
        (j.cast (layerWidths_last dIn dOut hidden).symm) := rfl

/-- Architecture dimensions and hidden-layer widths for the bipartite two-half-convolution GNN. -/
@[ext]
structure BipartiteGnnArch (dc dv dEmb : ℕ) where
  /-- Number of hidden layers in the constraint embedding ReLU MLP. -/
  kc : ℕ
  /-- Number of hidden layers in the variable embedding ReLU MLP. -/
  kv : ℕ
  /-- Number of hidden layers in the post-convolution output ReLU MLP. -/
  ko : ℕ
  /-- Hidden-layer widths of the constraint embedding MLP. -/
  cHidden : Fin kc → ℕ
  /-- Hidden-layer widths of the variable embedding MLP. -/
  vHidden : Fin kv → ℕ
  /-- Hidden-layer widths of the output MLP. -/
  outHidden : Fin ko → ℕ

/-- Trainable parameters of the bipartite two-half-convolution GNN of architecture `arch`. -/
@[ext]
structure BipartiteGnnParams {dc dv dEmb : ℕ} (arch : BipartiteGnnArch dc dv dEmb) where
  /-- Parameters of the constraint feature embedding ReLU MLP. -/
  cEmbParams : (reluMlpSpec (layerWidths dc dEmb arch.cHidden)).Parameters
  /-- Parameters of the variable feature embedding ReLU MLP. -/
  vEmbParams : (reluMlpSpec (layerWidths dv dEmb arch.vHidden)).Parameters
  /-- Self-update weight matrix `W^{(11)}` for constraints in the first half-convolution. -/
  w11 : Matrix (Fin dEmb) (Fin dEmb) ℝ
  /-- Message-passing weight matrix `W^{(12)}` from variables to constraints. -/
  w12 : Matrix (Fin dEmb) (Fin dEmb) ℝ
  /-- Self-update weight matrix `W^{(21)}` for variables in the second half-convolution. -/
  w21 : Matrix (Fin dEmb) (Fin dEmb) ℝ
  /-- Message-passing weight matrix `W^{(22)}` from updated constraints to variables. -/
  w22 : Matrix (Fin dEmb) (Fin dEmb) ℝ
  /-- Parameters of the final variable-descriptor output ReLU MLP (`dEmb → 1`). -/
  outParams : (reluMlpSpec (layerWidths dEmb 1 arch.outHidden)).Parameters

namespace BipartiteGnnParams
variable {m n : Type*} {dc dv dEmb : ℕ} {arch : BipartiteGnnArch dc dv dEmb}

/-- Embedded constraint descriptors `c_i ∈ ℝ^{dEmb}` from the constraint embedding MLP. -/
def embedConstraints (net : BipartiteGnnParams arch) (G : BipartiteMilpGraph m n dc dv)
    (i : m) : Fin dEmb → ℝ :=
  evalReluMlp dc dEmb arch.cHidden net.cEmbParams (G.constraintFeat i)

lemma embedConstraints_def (net : BipartiteGnnParams arch) (G : BipartiteMilpGraph m n dc dv)
    (i : m) :
    net.embedConstraints G i =
      evalReluMlp dc dEmb arch.cHidden net.cEmbParams (G.constraintFeat i) := rfl

/-- Embedded variable descriptors `v_j ∈ ℝ^{dEmb}` from the variable embedding MLP. -/
def embedVars (net : BipartiteGnnParams arch) (G : BipartiteMilpGraph m n dc dv)
    (j : n) : Fin dEmb → ℝ :=
  evalReluMlp dv dEmb arch.vHidden net.vEmbParams (G.varFeat j)

lemma embedVars_def (net : BipartiteGnnParams arch) (G : BipartiteMilpGraph m n dc dv) (j : n) :
    net.embedVars G j = evalReluMlp dv dEmb arch.vHidden net.vEmbParams (G.varFeat j) := rfl

/-- First half-convolution updating constraint descriptors:
`c'_i = W^{(11)} c_i + W^{(12)} ∑_j A_{ij} v_j`. -/
def firstHalfConv [Fintype n] (net : BipartiteGnnParams arch) (G : BipartiteMilpGraph m n dc dv)
    (i : m) : Fin dEmb → ℝ :=
  net.w11 *ᵥ net.embedConstraints G i +
    net.w12 *ᵥ (∑ j : n, G.adjMatrix i j • net.embedVars G j)

lemma firstHalfConv_def [Fintype n] (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (i : m) :
    net.firstHalfConv G i =
      net.w11 *ᵥ net.embedConstraints G i +
        net.w12 *ᵥ (∑ j : n, G.adjMatrix i j • net.embedVars G j) := rfl

/-- Second half-convolution updating variable descriptors using updated constraints:
`v'_j = W^{(21)} v_j + W^{(22)} ∑_i A_{ij} c'_i`. -/
def secondHalfConv [Fintype m] [Fintype n] (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (j : n) : Fin dEmb → ℝ :=
  net.w21 *ᵥ net.embedVars G j +
    net.w22 *ᵥ (∑ i : m, G.adjMatrix i j • net.firstHalfConv G i)

lemma secondHalfConv_def [Fintype m] [Fintype n] (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (j : n) :
    net.secondHalfConv G j =
      net.w21 *ᵥ net.embedVars G j +
        net.w22 *ᵥ (∑ i : m, G.adjMatrix i j • net.firstHalfConv G i) := rfl

/-- Per-variable scalar outputs before average pooling. -/
def gnnNodeOutputs [Fintype m] [Fintype n] (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (j : n) : ℝ :=
  evalReluMlp dEmb 1 arch.outHidden net.outParams (net.secondHalfConv G j) 0

lemma gnnNodeOutputs_def [Fintype m] [Fintype n] (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (j : n) :
    net.gnnNodeOutputs G j =
      evalReluMlp dEmb 1 arch.outHidden net.outParams (net.secondHalfConv G j) 0 := rfl

/-- Full GNN scalar prediction `f(X_G)` obtained by average pooling over variable nodes. -/
noncomputable def gnnEval [Fintype m] [Fintype n] (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) : ℝ :=
  ProbabilityTheory.sampleMean (net.gnnNodeOutputs G)

lemma gnnEval_def [Fintype m] [Fintype n] (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) :
    net.gnnEval G = ProbabilityTheory.sampleMean (net.gnnNodeOutputs G) := rfl

@[simp, grind =] lemma gnnEval_eq_div [Fintype m] [Fintype n] (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) :
    net.gnnEval G = (∑ j : n, net.gnnNodeOutputs G j) / (Fintype.card n : ℝ) := rfl

end BipartiteGnnParams

/-- Direct regression target `Θ_1 = z^*`. -/
def targetDirect (zOpt : ℝ) : ℝ := zOpt
@[simp, grind =] lemma targetDirect_def (zOpt : ℝ) : targetDirect zOpt = zOpt := rfl

/-- Ratio regression target `Θ_2 = z^* / z^{LP}` relative to the root LP optimal value. -/
noncomputable def targetRatio (zOpt zLp : ℝ) : ℝ := zOpt / zLp
lemma targetRatio_def (zOpt zLp : ℝ) : targetRatio zOpt zLp = zOpt / zLp := rfl

/-- Shift regression target `Θ_3 = z^* - z^{LP}` relative to the root LP optimal value. -/
def targetShift (zOpt zLp : ℝ) : ℝ := zOpt - zLp
lemma targetShift_def (zOpt zLp : ℝ) : targetShift zOpt zLp = zOpt - zLp := rfl

/-- Reconstruction map for `Θ_1`: `z̃^* = f_1(X_G)`. -/
def reconstructDirect (pred : ℝ) : ℝ := pred
@[simp, grind =] lemma reconstructDirect_def (pred : ℝ) : reconstructDirect pred = pred := rfl

/-- Reconstruction map for `Θ_2`: `z̃^* = f_2(X_G) · z^{LP}`. -/
def reconstructRatio (pred zLp : ℝ) : ℝ := pred * zLp
lemma reconstructRatio_def (pred zLp : ℝ) : reconstructRatio pred zLp = pred * zLp := rfl

/-- Reconstruction map for `Θ_3`: `z̃^* = f_3(X_G) + z^{LP}`. -/
def reconstructShift (pred zLp : ℝ) : ℝ := pred + zLp
lemma reconstructShift_def (pred zLp : ℝ) : reconstructShift pred zLp = pred + zLp := rfl

/-- Exact round-trip reconstruction for `Θ_1`. -/
@[simp] lemma reconstructDirect_targetDirect (zOpt : ℝ) :
    reconstructDirect (targetDirect zOpt) = zOpt := rfl

/-- Exact round-trip reconstruction for `Θ_2` whenever `z^{LP} ≠ 0`. -/
lemma reconstructRatio_targetRatio (zOpt : ℝ) {zLp : ℝ} (hzLp : zLp ≠ 0) :
    reconstructRatio (targetRatio zOpt zLp) zLp = zOpt := div_mul_cancel₀ zOpt hzLp

/-- Exact round-trip reconstruction for `Θ_3`. -/
@[simp] lemma reconstructShift_targetShift (zOpt zLp : ℝ) :
    reconstructShift (targetShift zOpt zLp) zLp = zOpt := sub_add_cancel zOpt zLp

/-- Static GNN phase-transition classifier `C^{GNN}_ε` returning `1` if
`z̄ < f(X_G) + ε · |f(X_G)|`, and `0` otherwise. -/
noncomputable def gnnClassifier (pred eps zBar : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if zBar < pred + eps * |pred| then 1 else 0

lemma gnnClassifier_def (pred eps zBar : ℝ) :
    gnnClassifier pred eps zBar =
      let _ := Classical.propDecidable
      if zBar < pred + eps * |pred| then 1 else 0 := rfl

@[simp, grind =] lemma gnnClassifier_eq_one_iff (pred eps zBar : ℝ) :
    gnnClassifier pred eps zBar = 1 ↔ zBar < pred + eps * |pred| := by
  rw [gnnClassifier_def]; dsimp only; split_ifs with h <;> simp [h]

@[simp, grind =] lemma gnnClassifier_eq_zero_iff (pred eps zBar : ℝ) :
    gnnClassifier pred eps zBar = 0 ↔ pred + eps * |pred| ≤ zBar := by
  rw [gnnClassifier_def]; dsimp only
  split_ifs with h
  · simp [h]
  · simp [not_lt.mp h]

/-- `gnnClassifier` takes values strictly in `{0, 1}`. -/
lemma gnnClassifier_binary (pred eps zBar : ℝ) :
    gnnClassifier pred eps zBar = 0 ∨ gnnClassifier pred eps zBar = 1 := by
  rw [gnnClassifier_def]; dsimp only; split_ifs <;> simp

/-- Static GNN classifier evaluated directly on a bipartite MILP graph `G` and GNN `net`. -/
noncomputable def gnnGraphClassifier {m n : Type*} [Fintype m] [Fintype n] {dc dv dEmb : ℕ}
    {arch : BipartiteGnnArch dc dv dEmb} (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (eps zBar : ℝ) : ℕ :=
  gnnClassifier (net.gnnEval G) eps zBar

lemma gnnGraphClassifier_def {m n : Type*} [Fintype m] [Fintype n] {dc dv dEmb : ℕ}
    {arch : BipartiteGnnArch dc dv dEmb} (net : BipartiteGnnParams arch)
    (G : BipartiteMilpGraph m n dc dv) (eps zBar : ℝ) :
    gnnGraphClassifier net G eps zBar = gnnClassifier (net.gnnEval G) eps zBar := rfl

/-! ### 5. Dynamic Solver Metrics and Logistic Regression Classifier -/

/-- SCIP optimality gap `g(t)`: equals `1` if no incumbent exists or `zBar * zLower < 0`, and
`|zBar - zLower| / max (max |zBar| |zLower|) eps` otherwise. -/
noncomputable def scipGap (hasIncumbent : Bool) (zBar zLower eps : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if !hasIncumbent || zBar * zLower < 0 then 1
  else |zBar - zLower| / max (max |zBar| |zLower|) eps

lemma scipGap_def (hasIncumbent : Bool) (zBar zLower eps : ℝ) :
    scipGap hasIncumbent zBar zLower eps =
      let _ := Classical.propDecidable
      if !hasIncumbent || zBar * zLower < 0 then 1
      else |zBar - zLower| / max (max |zBar| |zLower|) eps := rfl

@[simp] lemma scipGap_false (zBar zLower eps : ℝ) : scipGap false zBar zLower eps = 1 := by
  rw [scipGap_def]; simp

/-- When incumbent and lower bound have opposite strict signs, `scipGap` equals `1`. -/
lemma scipGap_of_mul_neg {b : Bool} {zBar zLower eps : ℝ} (hmul : zBar * zLower < 0) :
    scipGap b zBar zLower eps = 1 := by rw [scipGap_def]; simp [hmul]

/-- When `0 < eps`, `scipGap` is unconditionally nonnegative. -/
lemma scipGap_nonneg (hasIncumbent : Bool) (zBar zLower : ℝ) {eps : ℝ} (heps : 0 < eps) :
    0 ≤ scipGap hasIncumbent zBar zLower eps := by
  rw [scipGap_def]; dsimp only; split_ifs
  · exact zero_le_one
  · exact div_nonneg (abs_nonneg _) (le_max_of_le_right heps.le)

/-- Tree-level SCIP gap computed from a B&B tree `T` and optional incumbent value. -/
noncomputable def treeScipGap (T : BbTree) (incumbentVal : Option ℝ) (eps : ℝ) : ℝ :=
  scipGap incumbentVal.isSome (incumbentVal.getD 0) T.openLowerBound eps

lemma treeScipGap_def (T : BbTree) (incumbentVal : Option ℝ) (eps : ℝ) :
    treeScipGap T incumbentVal eps =
      scipGap incumbentVal.isSome (incumbentVal.getD 0) T.openLowerBound eps := rfl

/-- Tree weight metric `ω(t) = ∑_{v ∈ L_t} 2^{-d(v)}` summing dyadic weights over processed leaves.
-/
noncomputable def BbTree.treeWeight (T : BbTree) : ℝ :=
  ∑ v ∈ T.leafNodes, (2 : ℝ) ^ (-(nodeDepth v : ℤ))

lemma BbTree.treeWeight_def (T : BbTree) :
    T.treeWeight = ∑ v ∈ T.leafNodes, (2 : ℝ) ^ (-(nodeDepth v : ℤ)) := rfl

/-- Nonnegativity of `BbTree.treeWeight`. -/
lemma BbTree.treeWeight_nonneg (T : BbTree) : 0 ≤ T.treeWeight :=
  Finset.sum_nonneg fun _ _ ↦ zpow_nonneg zero_le_two _

private lemma centralSampleMedian_comp_equiv {K K' : ℕ} [NeZero K] [NeZero K']
    (σ : Fin K' ≃ Fin K) (x : Fin K → ℝ) :
    ProbabilityTheory.centralSampleMedian (x ∘ σ) = ProbabilityTheory.centralSampleMedian x := by
  have hK : K' = K := by simpa using Fintype.card_congr σ
  subst hK
  exact ProbabilityTheory.centralSampleMedian_comp_perm x σ

/-- Canonical median of `f : α → ℝ` over a finite set `s : Finset α`, defined via
`ProbabilityTheory.centralSampleMedian` along `Fintype.equivFin s` (`0` on `∅`). -/
noncomputable def finsetMedian {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ :=
  if hs : s.Nonempty then
    let _ : Nonempty s := hs.to_subtype
    let _ : NeZero (Fintype.card s) := ⟨Fintype.card_ne_zero⟩
    ProbabilityTheory.centralSampleMedian fun k : Fin (Fintype.card s) ↦
      f ((Fintype.equivFin s).symm k).1
  else 0

lemma finsetMedian_def {α : Type*} (s : Finset α) (f : α → ℝ) :
    finsetMedian s f =
      if hs : s.Nonempty then
        let _ : Nonempty s := hs.to_subtype
        let _ : NeZero (Fintype.card s) := ⟨Fintype.card_ne_zero⟩
        ProbabilityTheory.centralSampleMedian fun k : Fin (Fintype.card s) ↦
          f ((Fintype.equivFin s).symm k).1
      else 0 := rfl

/-- `finsetMedian` is independent of the choice of enumeration `e : Fin K ≃ s`. -/
lemma finsetMedian_eq_centralSampleMedian_equiv {α : Type*} {s : Finset α} {K : ℕ}
    [NeZero K] (e : Fin K ≃ s) (f : α → ℝ) :
    finsetMedian s f = ProbabilityTheory.centralSampleMedian fun k ↦ f (e k).1 := by
  have hs : s.Nonempty := ⟨(e 0).1, (e 0).2⟩
  rw [finsetMedian_def]
  split_ifs
  let _ : Nonempty s := hs.to_subtype
  let _ : NeZero (Fintype.card s) := ⟨Fintype.card_ne_zero⟩
  let σ : Fin (Fintype.card s) ≃ Fin K := (Fintype.equivFin s).symm.trans e.symm
  have hcomp :
      (fun k : Fin (Fintype.card s) ↦ f ((Fintype.equivFin s).symm k).1) =
        (fun k ↦ f (e k).1) ∘ σ := by ext k; simp [σ]
  rw [hcomp]
  exact centralSampleMedian_comp_equiv σ (fun k ↦ f (e k).1)

/-- Median LP bound `m(t) = median {z^{LP}_i | i ∈ O_t}` among open nodes of `T`. -/
noncomputable def BbTree.openNodeMedian (T : BbTree) : ℝ := finsetMedian T.openNodes T.lpBoundAt

lemma BbTree.openNodeMedian_def (T : BbTree) :
    T.openNodeMedian = finsetMedian T.openNodes T.lpBoundAt := rfl

/-- Median gap metric `μ(t) = |z̄(t) - m(t)| / |z̄^0 - z^{LP}|`. -/
noncomputable def medianGap (zBar mVal zBarInit zLp : ℝ) : ℝ :=
  |zBar - mVal| / |zBarInit - zLp|

lemma medianGap_def (zBar mVal zBarInit zLp : ℝ) :
    medianGap zBar mVal zBarInit zLp = |zBar - mVal| / |zBarInit - zLp| := rfl

/-- Nonnegativity of `medianGap`. -/
lemma medianGap_nonneg (zBar mVal zBarInit zLp : ℝ) :
    0 ≤ medianGap zBar mVal zBarInit zLp := div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Tree-level median gap computed from `T.openNodeMedian`. -/
noncomputable def treeMedianGap (T : BbTree) (zBar zBarInit zLp : ℝ) : ℝ :=
  medianGap zBar T.openNodeMedian zBarInit zLp

lemma treeMedianGap_def (T : BbTree) (zBar zBarInit zLp : ℝ) :
    treeMedianGap T zBar zBarInit zLp = medianGap zBar T.openNodeMedian zBarInit zLp := rfl

/-- Trend of open nodes `τ(t)` over a window of size `h + 1`: the OLS slope fitted to the
sequence `openCard : Fin (h + 1) → ℝ` against step index `k ↦ (k : ℝ)`. -/
noncomputable def openNodeTrend (h : ℕ) (openCard : Fin (h + 1) → ℝ) : ℝ :=
  ProbabilityTheory.olsSlope (fun k : Fin (h + 1) ↦ (k : ℝ)) openCard

lemma openNodeTrend_def (h : ℕ) (openCard : Fin (h + 1) → ℝ) :
    openNodeTrend h openCard =
      ProbabilityTheory.olsSlope (fun k : Fin (h + 1) ↦ (k : ℝ)) openCard := rfl

/-- Shifting the window time origin by any offset `t0` leaves `openNodeTrend` unchanged. -/
lemma openNodeTrend_eq_olsSlope_shifted (t0 : ℝ) (h : ℕ) (openCard : Fin (h + 1) → ℝ) :
    openNodeTrend h openCard =
      ProbabilityTheory.olsSlope (fun k : Fin (h + 1) ↦ t0 + (k : ℝ)) openCard := by
  have hrew : (fun k : Fin (h + 1) ↦ t0 + (k : ℝ)) =
      fun k : Fin (h + 1) ↦ (1 : ℝ) * (k : ℝ) + t0 := by
    ext k; ring
  rw [hrew, ProbabilityTheory.olsSlope_affine_predictor (c := 1) one_ne_zero t0
    (fun k : Fin (h + 1) ↦ (k : ℝ)) openCard, div_one, openNodeTrend_def]

/-- Tree-window trend of open node counts `|O_k|` over `windowTrees : Fin (h + 1) → BbTree`. -/
noncomputable def treeOpenNodeTrend (h : ℕ) (windowTrees : Fin (h + 1) → BbTree) : ℝ :=
  openNodeTrend h fun k ↦ ((windowTrees k).openNodes.card : ℝ)

lemma treeOpenNodeTrend_def (h : ℕ) (windowTrees : Fin (h + 1) → BbTree) :
    treeOpenNodeTrend h windowTrees =
      openNodeTrend h fun k ↦ ((windowTrees k).openNodes.card : ℝ) := rfl

/-- Ratio `ρ(t) = f(X_G) / z̄(t)` of the GNN objective prediction to the current incumbent. -/
noncomputable def gnnPredictionRatio (pred zBar : ℝ) : ℝ := pred / zBar

lemma gnnPredictionRatio_def (pred zBar : ℝ) : gnnPredictionRatio pred zBar = pred / zBar := rfl

/-- Recovering `pred` from `gnnPredictionRatio pred zBar` whenever `zBar ≠ 0`. -/
lemma gnnPredictionRatio_mul_cancel (pred : ℝ) {zBar : ℝ} (hzBar : zBar ≠ 0) :
    gnnPredictionRatio pred zBar * zBar = pred := div_mul_cancel₀ pred hzBar

/-- Five dynamic solver features `X_D = (g(t), ω(t), μ(t), τ(t), ρ(t))` collected during B&B. -/
@[ext]
structure DynamicFeatures where
  /-- SCIP optimality gap `g(t)`. -/
  gap : ℝ
  /-- Processed-leaf dyadic tree weight `ω(t)`. -/
  treeWeight : ℝ
  /-- Normalized median gap `μ(t)`. -/
  medianGap : ℝ
  /-- Least-squares trend of open-node counts `τ(t)`. -/
  openTrend : ℝ
  /-- Ratio `ρ(t) = f(X_G) / z̄(t)` of GNN prediction to current incumbent. -/
  predRatio : ℝ

namespace DynamicFeatures

/-- Convert `DynamicFeatures` into a feature vector in `Fin 5 → ℝ`. -/
def toVec (xD : DynamicFeatures) : Fin 5 → ℝ :=
  ![xD.gap, xD.treeWeight, xD.medianGap, xD.openTrend, xD.predRatio]

lemma toVec_def (xD : DynamicFeatures) :
    xD.toVec = ![xD.gap, xD.treeWeight, xD.medianGap, xD.openTrend, xD.predRatio] := rfl

@[simp, grind =] lemma toVec_zero (xD : DynamicFeatures) : xD.toVec 0 = xD.gap := rfl
@[simp, grind =] lemma toVec_one (xD : DynamicFeatures) : xD.toVec 1 = xD.treeWeight := rfl
@[simp, grind =] lemma toVec_two (xD : DynamicFeatures) : xD.toVec 2 = xD.medianGap := rfl
@[simp, grind =] lemma toVec_three (xD : DynamicFeatures) : xD.toVec 3 = xD.openTrend := rfl
@[simp, grind =] lemma toVec_four (xD : DynamicFeatures) : xD.toVec 4 = xD.predRatio := rfl

/-- Assemble `DynamicFeatures` from a B&B tree state, open-node window, incumbent state,
root LP value, GNN prediction, and gap denominator floor `eps`. -/
noncomputable def ofState (h : ℕ) (windowTrees : Fin (h + 1) → BbTree) (T : BbTree)
    (incumbentVal : Option ℝ) (zBarInit zLp gnnPred eps : ℝ) : DynamicFeatures where
  gap := treeScipGap T incumbentVal eps
  treeWeight := T.treeWeight
  medianGap := treeMedianGap T (incumbentVal.getD 0) zBarInit zLp
  openTrend := treeOpenNodeTrend h windowTrees
  predRatio := gnnPredictionRatio gnnPred (incumbentVal.getD 0)

lemma ofState_def (h : ℕ) (windowTrees : Fin (h + 1) → BbTree) (T : BbTree)
    (incumbentVal : Option ℝ) (zBarInit zLp gnnPred eps : ℝ) :
    ofState h windowTrees T incumbentVal zBarInit zLp gnnPred eps =
      { gap := treeScipGap T incumbentVal eps
        treeWeight := T.treeWeight
        medianGap := treeMedianGap T (incumbentVal.getD 0) zBarInit zLp
        openTrend := treeOpenNodeTrend h windowTrees
        predRatio := gnnPredictionRatio gnnPred (incumbentVal.getD 0) } := rfl

end DynamicFeatures

/-- Predicted positive-class probability of the logistic regression model `C^D` on `xD`. -/
noncomputable def dynamicLogisticProb (weights : Fin 5 → ℝ) (bias : ℝ)
    (xD : DynamicFeatures) : ℝ :=
  Real.sigmoid (weights ⬝ᵥ xD.toVec + bias)
lemma dynamicLogisticProb_def (weights : Fin 5 → ℝ) (bias : ℝ) (xD : DynamicFeatures) :
    dynamicLogisticProb weights bias xD = Real.sigmoid (weights ⬝ᵥ xD.toVec + bias) := rfl

/-- `dynamicLogisticProb` lies strictly inside `(0, 1)`. -/
lemma dynamicLogisticProb_pos_and_lt_one (weights : Fin 5 → ℝ) (bias : ℝ)
    (xD : DynamicFeatures) :
    0 < dynamicLogisticProb weights bias xD ∧ dynamicLogisticProb weights bias xD < 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Binary phase-transition prediction `C^D(X_D) ∈ {0, 1}` thresholding `dynamicLogisticProb` at
`1 / 2`. -/
noncomputable def dynamicClassifier (weights : Fin 5 → ℝ) (bias : ℝ)
    (xD : DynamicFeatures) : ℕ :=
  let _ := Classical.propDecidable
  if (1 / 2 : ℝ) ≤ dynamicLogisticProb weights bias xD then 1 else 0
lemma dynamicClassifier_def (weights : Fin 5 → ℝ) (bias : ℝ) (xD : DynamicFeatures) :
    dynamicClassifier weights bias xD =
      let _ := Classical.propDecidable
      if (1 / 2 : ℝ) ≤ dynamicLogisticProb weights bias xD then 1 else 0 := rfl

@[simp, grind =] lemma dynamicClassifier_eq_one_iff (weights : Fin 5 → ℝ) (bias : ℝ)
    (xD : DynamicFeatures) :
    dynamicClassifier weights bias xD = 1 ↔ 0 ≤ weights ⬝ᵥ xD.toVec + bias := by
  have hsig : (1 / 2 : ℝ) ≤ dynamicLogisticProb weights bias xD ↔
      0 ≤ weights ⬝ᵥ xD.toVec + bias := by
    rw [dynamicLogisticProb_def, show (1 / 2 : ℝ) = Real.sigmoid 0 by simp, Real.sigmoid_le_iff]
  rw [dynamicClassifier_def]; dsimp only
  split_ifs with h
  · simp [hsig.mp h]
  · simp [show ¬ 0 ≤ weights ⬝ᵥ xD.toVec + bias from fun h0 ↦ h (hsig.mpr h0)]

/-- `dynamicClassifier` takes values strictly in `{0, 1}`. -/
lemma dynamicClassifier_binary (weights : Fin 5 → ℝ) (bias : ℝ) (xD : DynamicFeatures) :
    dynamicClassifier weights bias xD = 0 ∨ dynamicClassifier weights bias xD = 1 := by
  rw [dynamicClassifier_def]; dsimp only; split_ifs <;> simp

/-! ### 6. Evaluation Metrics -/

/-- Mean percentage relative error `e = 100 * (1 / N) * ∑_{i=1}^N |z^*_i - z̃^*_i| / |z^*_i|`. -/
noncomputable def meanPctRelError {N : ℕ} (zTrue zPred : Fin N → ℝ) : ℝ :=
  100 * ((1 / (N : ℝ)) * ∑ i : Fin N, |zTrue i - zPred i| / |zTrue i|)
lemma meanPctRelError_def {N : ℕ} (zTrue zPred : Fin N → ℝ) :
    meanPctRelError zTrue zPred =
      100 * ((1 / (N : ℝ)) * ∑ i : Fin N, |zTrue i - zPred i| / |zTrue i|) := rfl

/-- `meanPctRelError` is unconditionally nonnegative. -/
lemma meanPctRelError_nonneg {N : ℕ} (zTrue zPred : Fin N → ℝ) :
    0 ≤ meanPctRelError zTrue zPred := by
  rw [meanPctRelError_def]
  refine mul_nonneg (by norm_num) (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N)) ?_)
  exact Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)

@[simp] lemma meanPctRelError_self {N : ℕ} (zTrue : Fin N → ℝ) :
    meanPctRelError zTrue zTrue = 0 := by simp [meanPctRelError_def]

/-- Number of correctly classified samples `yPred i = yTrue i`. -/
def correctCount {N : ℕ} (yTrue yPred : Fin N → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ yPred i = yTrue i).card
lemma correctCount_def {N : ℕ} (yTrue yPred : Fin N → ℕ) :
    correctCount yTrue yPred = (Finset.univ.filter fun i : Fin N ↦ yPred i = yTrue i).card := rfl

/-- Number of false positive predictions (`yPred i = 1` and `yTrue i = 0`). -/
def falsePositiveCount {N : ℕ} (yTrue yPred : Fin N → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ yPred i = 1 ∧ yTrue i = 0).card
lemma falsePositiveCount_def {N : ℕ} (yTrue yPred : Fin N → ℕ) :
    falsePositiveCount yTrue yPred =
      (Finset.univ.filter fun i : Fin N ↦ yPred i = 1 ∧ yTrue i = 0).card := rfl

/-- Number of false negative predictions (`yPred i = 0` and `yTrue i = 1`). -/
def falseNegativeCount {N : ℕ} (yTrue yPred : Fin N → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ yPred i = 0 ∧ yTrue i = 1).card
lemma falseNegativeCount_def {N : ℕ} (yTrue yPred : Fin N → ℕ) :
    falseNegativeCount yTrue yPred =
      (Finset.univ.filter fun i : Fin N ↦ yPred i = 0 ∧ yTrue i = 1).card := rfl

/-- Fraction of correctly classified samples out of `N`. -/
noncomputable def correctFraction {N : ℕ} (yTrue yPred : Fin N → ℕ) : ℝ :=
  (correctCount yTrue yPred : ℝ) / (N : ℝ)
lemma correctFraction_def {N : ℕ} (yTrue yPred : Fin N → ℕ) :
    correctFraction yTrue yPred = (correctCount yTrue yPred : ℝ) / (N : ℝ) := rfl

/-- Fraction of false positive samples out of `N`. -/
noncomputable def falsePositiveFraction {N : ℕ} (yTrue yPred : Fin N → ℕ) : ℝ :=
  (falsePositiveCount yTrue yPred : ℝ) / (N : ℝ)
lemma falsePositiveFraction_def {N : ℕ} (yTrue yPred : Fin N → ℕ) :
    falsePositiveFraction yTrue yPred = (falsePositiveCount yTrue yPred : ℝ) / (N : ℝ) := rfl

/-- Fraction of false negative samples out of `N`. -/
noncomputable def falseNegativeFraction {N : ℕ} (yTrue yPred : Fin N → ℕ) : ℝ :=
  (falseNegativeCount yTrue yPred : ℝ) / (N : ℝ)
lemma falseNegativeFraction_def {N : ℕ} (yTrue yPred : Fin N → ℕ) :
    falseNegativeFraction yTrue yPred = (falseNegativeCount yTrue yPred : ℝ) / (N : ℝ) := rfl

/-- Nonnegativity of `correctFraction`, `falsePositiveFraction`, and `falseNegativeFraction`. -/
lemma evalFractions_nonneg {N : ℕ} (yTrue yPred : Fin N → ℕ) :
    0 ≤ correctFraction yTrue yPred ∧
      0 ≤ falsePositiveFraction yTrue yPred ∧
      0 ≤ falseNegativeFraction yTrue yPred :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

/-- Majority binary label (`1` if class-`1` count is at least class-`0` count, else `0`). -/
def majorityClass {N : ℕ} (yTrue : Fin N → ℕ) : ℕ :=
  if (Finset.univ.filter fun i : Fin N ↦ yTrue i = 0).card ≤
      (Finset.univ.filter fun i : Fin N ↦ yTrue i = 1).card
  then 1 else 0
lemma majorityClass_def {N : ℕ} (yTrue : Fin N → ℕ) :
    majorityClass yTrue =
      if (Finset.univ.filter fun i : Fin N ↦ yTrue i = 0).card ≤
          (Finset.univ.filter fun i : Fin N ↦ yTrue i = 1).card
      then 1 else 0 := rfl

/-- `majorityClass` returns `0` or `1`. -/
lemma majorityClass_binary {N : ℕ} (yTrue : Fin N → ℕ) :
    majorityClass yTrue = 0 ∨ majorityClass yTrue = 1 := by
  rw [majorityClass_def]; split_ifs <;> simp

/-- Dummy baseline classifier always predicting `majorityClass yTrue`. -/
def majorityClassifier {N : ℕ} (yTrue : Fin N → ℕ) : Fin N → ℕ :=
  fun _ ↦ majorityClass yTrue
lemma majorityClassifier_def {N : ℕ} (yTrue : Fin N → ℕ) :
    majorityClassifier yTrue = fun _ ↦ majorityClass yTrue := rfl
@[simp, grind =] lemma majorityClassifier_apply {N : ℕ} (yTrue : Fin N → ℕ) (i : Fin N) :
    majorityClassifier yTrue i = majorityClass yTrue := rfl

end Papers.arxiv_2411_18321
