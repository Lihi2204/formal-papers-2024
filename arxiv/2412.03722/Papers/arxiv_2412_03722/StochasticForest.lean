module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Alberto Japón, Justo Puerto,
   Peter Zhang, "Optimal probabilistic feature shifts for reclassification in tree ensembles",
   arXiv:2412.03722 (arXiv:2412.03722v1), https://arxiv.org/abs/2412.03722v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2412_03722.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Effort-Bounded Stochastic Ensembles and Most-Likely-Path Formulations

This module defines the stochastic branch-transition ensemble carrier and the `Max-path`
optimization formulations under standard Lean axioms:
- Weak and strict majority vote thresholds (`weakMajorityVotes`, `strictMajorityVotes`).
- Effort-bounded stochastic classification forests (`StochasticForest`), zero-effort baseline
  consistency (`HasBaseEffortZero`), unit-interval probability bounds (`HasUnitBranchProbs`),
  effective branch transition probabilities (`effectiveBranchProb`), and root-to-leaf path
  probabilities (`leafPathProb`).
- `Max-path` candidate solutions (`MaxPathCandidate`), effort simplex and cross-tree feature
  consistency (`IsEffortSimplexFeasible`, `IsEffortConsistent`), occurrence-normalized effort
  expenditure (`effortBudgetSum`, `IsEffortBudgetFeasible`), non-essential tree constraints
  (`IsNonEssentialVoteFeasible`, `IsLiteralNonEssentialCountFeasible`,
  `IsNonEssentialCountFeasible`), literal and repaired $\theta$-bounds (`IsThetaBoundFeasible`,
  `IsRepairedThetaBoundFeasible`), and multiplicative and logarithmic `Max-path` objectives and
  optimality predicates.

## Main declarations

- `Papers.arxiv_2412_03722.StochasticForest`,
  `Papers.arxiv_2412_03722.StochasticForest.effectiveBranchProb`,
  `Papers.arxiv_2412_03722.StochasticForest.leafPathProb`.
- `Papers.arxiv_2412_03722.MaxPathCandidate`,
  `Papers.arxiv_2412_03722.IsLiteralMaxPathFeasible`,
  `Papers.arxiv_2412_03722.IsMaxPathFeasible`,
  `Papers.arxiv_2412_03722.IsRepairedMaxPathFeasible`.
- `Papers.arxiv_2412_03722.maxPathProbObj`, `Papers.arxiv_2412_03722.maxPathLogObj`,
  `Papers.arxiv_2412_03722.IsOptimalMaxPathProb`, `Papers.arxiv_2412_03722.IsOptimalMaxPathLog`.

## Source correspondence

Corresponds to `fs_arxiv.tex` (`arXiv:2412.03722v1`):
- `\label{sec:3}`,
  `\label{c_10}`: `weakMajorityVotes`, `strictMajorityVotes`, `StochasticForest`,
  `StochasticForest.HasBaseEffortZero`, `StochasticForest.HasUnitBranchProbs`,
  `StochasticForest.effectiveBranchProb`, `StochasticForest.leafPathProb`, `MaxPathCandidate`,
  `IsEffortSimplexFeasible`, `IsEffortConsistent`, `effortBudgetSum`, `IsEffortBudgetFeasible`,
  `favorableTreeVote`, `totalFavorableVotes`, `IsNonEssentialVoteFeasible`,
  `IsLiteralNonEssentialCountFeasible`, `IsNonEssentialCountFeasible`, `IsThetaBoundFeasible`,
  `IsRepairedThetaBoundFeasible`, `maxPathTreeFactor`, `maxPathProbObj`, `maxPathLogObj`,
  `HasPosMaxPathFactors`, `IsLiteralMaxPathFeasible`, `IsMaxPathFeasible`,
  `IsRepairedMaxPathFeasible`, `IsOptimalMaxPathProb`, `IsOptimalMaxPathLog`,
  `IsOptimalRepairedMaxPathProb`, `IsOptimalRepairedMaxPathLog`.

## Formalization Notes

In `arXiv:2412.03722v1` Section 3.1, Constraint `\eqref{c_9}` subtracts real $\frac{R}{2} + 1$
rather than the integer majority threshold `reqVotes`, and Constraint `\eqref{c_10}` omits
$1 - \sum_{l' \in L_{k^*}^r} z_{l'}^r$ for non-essential trees voting against $k^*$; both the
literal (`IsLiteralNonEssentialCountFeasible`, `IsThetaBoundFeasible`) and repaired
(`IsNonEssentialCountFeasible`, `IsRepairedThetaBoundFeasible`) predicates are formalized.
-/

public section

namespace Papers.arxiv_2412_03722

open BinaryDecisionTree

section MajorityCounts

/-- Weak majority vote count $\lceil R / 2 \rceil = \lfloor (R + 1) / 2 \rfloor$ in an ensemble of
$R$ unit-weighted trees. -/
def weakMajorityVotes (R : ℕ) : ℕ := (R + 1) / 2
lemma weakMajorityVotes_def : weakMajorityVotes = fun R ↦ (R + 1) / 2 := by rfl
@[grind =] lemma weakMajorityVotes_apply (R : ℕ) : weakMajorityVotes R = (R + 1) / 2 := by rfl

/-- Strict majority vote count $\lfloor R / 2 \rfloor + 1$ in an ensemble of $R$ unit-weighted
trees. -/
def strictMajorityVotes (R : ℕ) : ℕ := R / 2 + 1
lemma strictMajorityVotes_def : strictMajorityVotes = fun R ↦ R / 2 + 1 := by rfl
@[grind =] lemma strictMajorityVotes_apply (R : ℕ) : strictMajorityVotes R = R / 2 + 1 := by rfl

/-- Weak majority is bounded above by strict majority for every ensemble size $R$. -/
lemma weakMajorityVotes_le_strictMajorityVotes (R : ℕ) :
    weakMajorityVotes R ≤ strictMajorityVotes R := by
  rw [weakMajorityVotes_apply, strictMajorityVotes_apply]; omega

end MajorityCounts

/-- Effort-bounded stochastic classification forest with per-feature effort cap $E$, budget $\eta$,
baseline branch probabilities $p_{lt}^r$, and effort-adjusted probabilities $p_{lte}^r$. -/
@[ext]
structure StochasticForest (R_idx J K : Type*) where
  /-- Underlying weighted classification forest. -/
  forest : WeightedForest R_idx J K
  /-- Maximum discrete effort units $E \in \mathbb{N}$ allowed on any single feature. -/
  maxUnitEffort : ℕ
  /-- Total effort budget $\eta \in \mathbb{R}$ available across features. -/
  budget : ℝ
  /-- Baseline branch probability $p_{lt}^r$ at node $t$ toward leaf $l$ in tree $r$. -/
  baseProb : R_idx → ℕ → ℕ → ℝ
  /-- Effort-modified branch probability $p_{lte}^r$ at node $t$ toward leaf $l$. -/
  effortProb : R_idx → ℕ → ℕ → ℕ → ℝ

namespace StochasticForest

variable {R_idx J K : Type*}

@[simp] lemma mk_forest (F : WeightedForest R_idx J K) (E : ℕ) (η : ℝ) (p₀ : R_idx → ℕ → ℕ → ℝ)
    (pe : R_idx → ℕ → ℕ → ℕ → ℝ) : (StochasticForest.mk F E η p₀ pe).forest = F := by rfl
@[simp] lemma mk_maxUnitEffort (F : WeightedForest R_idx J K) (E : ℕ) (η : ℝ)
    (p₀ : R_idx → ℕ → ℕ → ℝ) (pe : R_idx → ℕ → ℕ → ℕ → ℝ) :
    (StochasticForest.mk F E η p₀ pe).maxUnitEffort = E := by rfl
@[simp] lemma mk_budget (F : WeightedForest R_idx J K) (E : ℕ) (η : ℝ) (p₀ : R_idx → ℕ → ℕ → ℝ)
    (pe : R_idx → ℕ → ℕ → ℕ → ℝ) : (StochasticForest.mk F E η p₀ pe).budget = η := by rfl
@[simp] lemma mk_baseProb (F : WeightedForest R_idx J K) (E : ℕ) (η : ℝ) (p₀ : R_idx → ℕ → ℕ → ℝ)
    (pe : R_idx → ℕ → ℕ → ℕ → ℝ) : (StochasticForest.mk F E η p₀ pe).baseProb = p₀ := by rfl
@[simp] lemma mk_effortProb (F : WeightedForest R_idx J K) (E : ℕ) (η : ℝ) (p₀ : R_idx → ℕ → ℕ → ℝ)
    (pe : R_idx → ℕ → ℕ → ℕ → ℝ) : (StochasticForest.mk F E η p₀ pe).effortProb = pe := by rfl

/-- Zero-effort consistency $p_{lt0}^r = p_{lt}^r$ across all leaves and ancestor branch nodes. -/
def HasBaseEffortZero (SF : StochasticForest R_idx J K) : Prop :=
  ∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, ∀ t ∈ ancestors (SF.forest.tree r).depth l,
    SF.effortProb r l t 0 = SF.baseProb r l t
lemma hasBaseEffortZero_def (SF : StochasticForest R_idx J K) :
    SF.HasBaseEffortZero ↔ ∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth,
      ∀ t ∈ ancestors (SF.forest.tree r).depth l, SF.effortProb r l t 0 = SF.baseProb r l t :=
  Iff.rfl
@[simp, grind =] lemma hasBaseEffortZero_iff {SF : StochasticForest R_idx J K} :
    SF.HasBaseEffortZero ↔ ∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth,
      ∀ t ∈ ancestors (SF.forest.tree r).depth l, SF.effortProb r l t 0 = SF.baseProb r l t :=
  Iff.rfl

/-- Probability-range condition $p_{lt}^r, p_{lte}^r \in [0, 1]$ across leaf-ancestor pairs. -/
def HasUnitBranchProbs (SF : StochasticForest R_idx J K) : Prop :=
  (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, ∀ t ∈ ancestors (SF.forest.tree r).depth l,
    IsUnitIntervalVal (SF.baseProb r l t)) ∧
  (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, ∀ t ∈ ancestors (SF.forest.tree r).depth l,
    ∀ e ∈ Finset.Iic SF.maxUnitEffort, IsUnitIntervalVal (SF.effortProb r l t e))
lemma hasUnitBranchProbs_def (SF : StochasticForest R_idx J K) :
    SF.HasUnitBranchProbs ↔
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, ∀ t ∈ ancestors (SF.forest.tree r).depth l,
        IsUnitIntervalVal (SF.baseProb r l t)) ∧
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, ∀ t ∈ ancestors (SF.forest.tree r).depth l,
        ∀ e ∈ Finset.Iic SF.maxUnitEffort, IsUnitIntervalVal (SF.effortProb r l t e)) := by rfl
@[simp, grind =] lemma hasUnitBranchProbs_iff {SF : StochasticForest R_idx J K} :
    SF.HasUnitBranchProbs ↔
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, ∀ t ∈ ancestors (SF.forest.tree r).depth l,
        IsUnitIntervalVal (SF.baseProb r l t)) ∧
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, ∀ t ∈ ancestors (SF.forest.tree r).depth l,
        ∀ e ∈ Finset.Iic SF.maxUnitEffort, IsUnitIntervalVal (SF.effortProb r l t e)) := by rfl

/-- Effective transition probability at node $t$ toward leaf $l$ in tree $r$ under $\beta$. -/
def effectiveBranchProb (SF : StochasticForest R_idx J K) (beta : R_idx → ℕ → ℕ → ℝ)
    (r : R_idx) (l t : ℕ) : ℝ := SF.baseProb r l t +
  ∑ e ∈ Finset.Iic SF.maxUnitEffort, beta r t e * (SF.effortProb r l t e - SF.baseProb r l t)
lemma effectiveBranchProb_def (SF : StochasticForest R_idx J K) (beta : R_idx → ℕ → ℕ → ℝ)
    (r : R_idx) (l t : ℕ) : SF.effectiveBranchProb beta r l t = SF.baseProb r l t +
      ∑ e ∈ Finset.Iic SF.maxUnitEffort,
        beta r t e * (SF.effortProb r l t e - SF.baseProb r l t) := by rfl
@[grind =] lemma effectiveBranchProb_apply (SF : StochasticForest R_idx J K)
    (beta : R_idx → ℕ → ℕ → ℝ) (r : R_idx) (l t : ℕ) : SF.effectiveBranchProb beta r l t =
      SF.baseProb r l t + ∑ e ∈ Finset.Iic SF.maxUnitEffort,
        beta r t e * (SF.effortProb r l t e - SF.baseProb r l t) := by rfl

/-- Root-to-leaf path probability of reaching leaf $l$ in tree $r$ under effort $\beta$. -/
def leafPathProb (SF : StochasticForest R_idx J K) (beta : R_idx → ℕ → ℕ → ℝ)
    (r : R_idx) (l : ℕ) : ℝ :=
  ∏ t ∈ ancestors (SF.forest.tree r).depth l, SF.effectiveBranchProb beta r l t
lemma leafPathProb_def (SF : StochasticForest R_idx J K) (beta : R_idx → ℕ → ℕ → ℝ)
    (r : R_idx) (l : ℕ) : SF.leafPathProb beta r l =
      ∏ t ∈ ancestors (SF.forest.tree r).depth l, SF.effectiveBranchProb beta r l t := by rfl
@[grind =] lemma leafPathProb_apply (SF : StochasticForest R_idx J K) (beta : R_idx → ℕ → ℕ → ℝ)
    (r : R_idx) (l : ℕ) : SF.leafPathProb beta r l =
      ∏ t ∈ ancestors (SF.forest.tree r).depth l, SF.effectiveBranchProb beta r l t := by rfl

end StochasticForest

/-- Candidate decision variables $(x, z, \beta, \gamma, \theta)$ for the `Max-path` model. -/
@[ext]
structure MaxPathCandidate (R_idx J : Type*) where
  /-- Perturbed feature vector $x : J \to \mathbb{R}$. -/
  x : J → ℝ
  /-- Leaf-routing indicator variables $z_l^r \in \mathbb{R}$. -/
  z : R_idx → ℕ → ℝ
  /-- Node-effort selection indicators $\beta_{te}^r \in \mathbb{R}$. -/
  beta : R_idx → ℕ → ℕ → ℝ
  /-- Non-essential favorable-tree indicators $\gamma^r \in \mathbb{R}$. -/
  gamma : R_idx → ℝ
  /-- Essential-tree leaf probability variables $\theta_l^r \in \mathbb{R}$. -/
  theta : R_idx → ℕ → ℝ

namespace MaxPathCandidate

variable {R_idx J : Type*}

@[simp] lemma mk_x (x : J → ℝ) (z : R_idx → ℕ → ℝ) (β : R_idx → ℕ → ℕ → ℝ)
    (γ : R_idx → ℝ) (θ : R_idx → ℕ → ℝ) : (MaxPathCandidate.mk x z β γ θ).x = x := by rfl
@[simp] lemma mk_z (x : J → ℝ) (z : R_idx → ℕ → ℝ) (β : R_idx → ℕ → ℕ → ℝ)
    (γ : R_idx → ℝ) (θ : R_idx → ℕ → ℝ) : (MaxPathCandidate.mk x z β γ θ).z = z := by rfl
@[simp] lemma mk_beta (x : J → ℝ) (z : R_idx → ℕ → ℝ) (β : R_idx → ℕ → ℕ → ℝ)
    (γ : R_idx → ℝ) (θ : R_idx → ℕ → ℝ) : (MaxPathCandidate.mk x z β γ θ).beta = β := by rfl
@[simp] lemma mk_gamma (x : J → ℝ) (z : R_idx → ℕ → ℝ) (β : R_idx → ℕ → ℕ → ℝ)
    (γ : R_idx → ℝ) (θ : R_idx → ℕ → ℝ) : (MaxPathCandidate.mk x z β γ θ).gamma = γ := by rfl
@[simp] lemma mk_theta (x : J → ℝ) (z : R_idx → ℕ → ℝ) (β : R_idx → ℕ → ℕ → ℝ)
    (γ : R_idx → ℝ) (θ : R_idx → ℕ → ℝ) : (MaxPathCandidate.mk x z β γ θ).theta = θ := by rfl

/-- Projection of a `MaxPathCandidate` onto its underlying `DistanceFSCandidate` pair $(x, z)$. -/
def toDistanceCandidate (cand : MaxPathCandidate R_idx J) : DistanceFSCandidate R_idx J :=
  ⟨cand.x, cand.z⟩
lemma toDistanceCandidate_def (cand : MaxPathCandidate R_idx J) :
    cand.toDistanceCandidate = ⟨cand.x, cand.z⟩ := by rfl
@[simp, grind =] lemma toDistanceCandidate_x (cand : MaxPathCandidate R_idx J) :
    cand.toDistanceCandidate.x = cand.x := by rfl
@[simp, grind =] lemma toDistanceCandidate_z (cand : MaxPathCandidate R_idx J) :
    cand.toDistanceCandidate.z = cand.z := by rfl

end MaxPathCandidate

section MaxPathFormulations

variable {R_idx J K : Type*}

/-- Effort simplex and binary integrality constraints on $\beta_{te}^r$ across branch nodes. -/
def IsEffortSimplexFeasible (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) : Prop :=
  (∀ r, ∀ t ∈ branchNodes (SF.forest.tree r).depth,
    ∑ e ∈ Finset.Iic SF.maxUnitEffort, cand.beta r t e = 1) ∧
  (∀ r, ∀ t ∈ branchNodes (SF.forest.tree r).depth,
    ∀ e ∈ Finset.Iic SF.maxUnitEffort, IsBinaryVal (cand.beta r t e))
lemma isEffortSimplexFeasible_def (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) : IsEffortSimplexFeasible SF cand ↔
      (∀ r, ∀ t ∈ branchNodes (SF.forest.tree r).depth,
        ∑ e ∈ Finset.Iic SF.maxUnitEffort, cand.beta r t e = 1) ∧
      (∀ r, ∀ t ∈ branchNodes (SF.forest.tree r).depth,
        ∀ e ∈ Finset.Iic SF.maxUnitEffort, IsBinaryVal (cand.beta r t e)) := by rfl
@[simp, grind =] lemma isEffortSimplexFeasible_iff {SF : StochasticForest R_idx J K}
    {cand : MaxPathCandidate R_idx J} : IsEffortSimplexFeasible SF cand ↔
      (∀ r, ∀ t ∈ branchNodes (SF.forest.tree r).depth,
        ∑ e ∈ Finset.Iic SF.maxUnitEffort, cand.beta r t e = 1) ∧
      (∀ r, ∀ t ∈ branchNodes (SF.forest.tree r).depth,
        ∀ e ∈ Finset.Iic SF.maxUnitEffort, IsBinaryVal (cand.beta r t e)) := by rfl

/-- Cross-tree effort consistency requiring equal $\beta$ at nodes splitting on the same feature. -/
def IsEffortConsistent (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) : Prop :=
  ∀ r r', ∀ t ∈ branchNodes (SF.forest.tree r).depth, ∀ t' ∈ branchNodes (SF.forest.tree r').depth,
    ∀ e ∈ Finset.Iic SF.maxUnitEffort, (SF.forest.tree r).splitVar t =
      (SF.forest.tree r').splitVar t' → cand.beta r t e = cand.beta r' t' e
lemma isEffortConsistent_def (SF : StochasticForest R_idx J K) (cand : MaxPathCandidate R_idx J) :
    IsEffortConsistent SF cand ↔ ∀ r r', ∀ t ∈ branchNodes (SF.forest.tree r).depth,
      ∀ t' ∈ branchNodes (SF.forest.tree r').depth, ∀ e ∈ Finset.Iic SF.maxUnitEffort,
        (SF.forest.tree r).splitVar t = (SF.forest.tree r').splitVar t' →
          cand.beta r t e = cand.beta r' t' e := by rfl
@[simp, grind =] lemma isEffortConsistent_iff {SF : StochasticForest R_idx J K}
    {cand : MaxPathCandidate R_idx J} : IsEffortConsistent SF cand ↔
      ∀ r r', ∀ t ∈ branchNodes (SF.forest.tree r).depth,
        ∀ t' ∈ branchNodes (SF.forest.tree r').depth, ∀ e ∈ Finset.Iic SF.maxUnitEffort,
          (SF.forest.tree r).splitVar t = (SF.forest.tree r').splitVar t' →
            cand.beta r t e = cand.beta r' t' e := by rfl

/-- Occurrence-normalized total effort expenditure across all branch nodes in the forest. -/
noncomputable def effortBudgetSum [Fintype R_idx] [DecidableEq J] (SF : StochasticForest R_idx J K)
    (beta : R_idx → ℕ → ℕ → ℝ) : ℝ :=
  ∑ r, ∑ t ∈ branchNodes (SF.forest.tree r).depth, ∑ e ∈ Finset.Iic SF.maxUnitEffort,
    ((e : ℝ) * beta r t e) / (SF.forest.nodeVarOccurrences r t : ℝ)
lemma effortBudgetSum_def [Fintype R_idx] [DecidableEq J] (SF : StochasticForest R_idx J K)
    (beta : R_idx → ℕ → ℕ → ℝ) : effortBudgetSum SF beta =
      ∑ r, ∑ t ∈ branchNodes (SF.forest.tree r).depth, ∑ e ∈ Finset.Iic SF.maxUnitEffort,
        ((e : ℝ) * beta r t e) / (SF.forest.nodeVarOccurrences r t : ℝ) := by rfl
@[grind =] lemma effortBudgetSum_apply [Fintype R_idx] [DecidableEq J]
    (SF : StochasticForest R_idx J K) (beta : R_idx → ℕ → ℕ → ℝ) : effortBudgetSum SF beta =
      ∑ r, ∑ t ∈ branchNodes (SF.forest.tree r).depth, ∑ e ∈ Finset.Iic SF.maxUnitEffort,
        ((e : ℝ) * beta r t e) / (SF.forest.nodeVarOccurrences r t : ℝ) := by rfl

/-- Total effort budget constraint requiring `effortBudgetSum SF cand.beta ≤ SF.budget`. -/
def IsEffortBudgetFeasible [Fintype R_idx] [DecidableEq J] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) : Prop := effortBudgetSum SF cand.beta ≤ SF.budget
lemma isEffortBudgetFeasible_def [Fintype R_idx] [DecidableEq J] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) :
    IsEffortBudgetFeasible SF cand ↔ effortBudgetSum SF cand.beta ≤ SF.budget := by rfl
@[simp, grind =] lemma isEffortBudgetFeasible_iff [Fintype R_idx] [DecidableEq J]
    {SF : StochasticForest R_idx J K} {cand : MaxPathCandidate R_idx J} :
    IsEffortBudgetFeasible SF cand ↔ effortBudgetSum SF cand.beta ≤ SF.budget := by rfl

/-- Sum $\sum_{l \in L_{k^*}^r} z_l^r$ of routing indicators on target-class leaves in tree $r$. -/
def favorableTreeVote [DecidableEq K] (F : WeightedForest R_idx J K) (kStar : K)
    (z : R_idx → ℕ → ℝ) (r : R_idx) : ℝ := ∑ l ∈ (F.tree r).classLeaves kStar, z r l
lemma favorableTreeVote_def [DecidableEq K] (F : WeightedForest R_idx J K) (kStar : K)
    (z : R_idx → ℕ → ℝ) (r : R_idx) :
    favorableTreeVote F kStar z r = ∑ l ∈ (F.tree r).classLeaves kStar, z r l := by rfl
@[grind =] lemma favorableTreeVote_apply [DecidableEq K] (F : WeightedForest R_idx J K) (kStar : K)
    (z : R_idx → ℕ → ℝ) (r : R_idx) :
    favorableTreeVote F kStar z r = ∑ l ∈ (F.tree r).classLeaves kStar, z r l := by rfl

/-- Forest-wide sum $\sum_{r} \sum_{l \in L_{k^*}^r} z_l^r$ of favorable tree votes for $k^*$. -/
def totalFavorableVotes [Fintype R_idx] [DecidableEq K] (F : WeightedForest R_idx J K)
    (kStar : K) (z : R_idx → ℕ → ℝ) : ℝ := ∑ r : R_idx, favorableTreeVote F kStar z r
lemma totalFavorableVotes_def [Fintype R_idx] [DecidableEq K] (F : WeightedForest R_idx J K)
    (kStar : K) (z : R_idx → ℕ → ℝ) :
    totalFavorableVotes F kStar z = ∑ r : R_idx, favorableTreeVote F kStar z r := by rfl
@[grind =] lemma totalFavorableVotes_apply [Fintype R_idx] [DecidableEq K]
    (F : WeightedForest R_idx J K) (kStar : K) (z : R_idx → ℕ → ℝ) :
    totalFavorableVotes F kStar z = ∑ r : R_idx, favorableTreeVote F kStar z r := by rfl

/-- Non-essential favorable-vote upper bound and binary integrality on $\gamma^r$. -/
def IsNonEssentialVoteFeasible [DecidableEq K] (SF : StochasticForest R_idx J K) (kStar : K)
    (cand : MaxPathCandidate R_idx J) : Prop :=
  (∀ r, cand.gamma r ≤ favorableTreeVote SF.forest kStar cand.z r) ∧ ∀ r, IsBinaryVal (cand.gamma r)
lemma isNonEssentialVoteFeasible_def [DecidableEq K] (SF : StochasticForest R_idx J K)
    (kStar : K) (cand : MaxPathCandidate R_idx J) : IsNonEssentialVoteFeasible SF kStar cand ↔
      (∀ r, cand.gamma r ≤ favorableTreeVote SF.forest kStar cand.z r) ∧
        ∀ r, IsBinaryVal (cand.gamma r) := by rfl
@[simp, grind =] lemma isNonEssentialVoteFeasible_iff [DecidableEq K]
    {SF : StochasticForest R_idx J K} {kStar : K} {cand : MaxPathCandidate R_idx J} :
    IsNonEssentialVoteFeasible SF kStar cand ↔
      (∀ r, cand.gamma r ≤ favorableTreeVote SF.forest kStar cand.z r) ∧
        ∀ r, IsBinaryVal (cand.gamma r) := by rfl

/-- Literal non-essential count constraint subtracting real threshold $(R : \mathbb{R}) / 2 + 1$. -/
def IsLiteralNonEssentialCountFeasible [Fintype R_idx] [DecidableEq K]
    (SF : StochasticForest R_idx J K) (kStar : K) (cand : MaxPathCandidate R_idx J) : Prop :=
  ∑ r, cand.gamma r ≤
    totalFavorableVotes SF.forest kStar cand.z - ((Fintype.card R_idx : ℝ) / 2 + 1)
lemma isLiteralNonEssentialCountFeasible_def [Fintype R_idx] [DecidableEq K]
    (SF : StochasticForest R_idx J K) (kStar : K) (cand : MaxPathCandidate R_idx J) :
    IsLiteralNonEssentialCountFeasible SF kStar cand ↔ ∑ r, cand.gamma r ≤
      totalFavorableVotes SF.forest kStar cand.z - ((Fintype.card R_idx : ℝ) / 2 + 1) := by rfl
@[simp, grind =] lemma isLiteralNonEssentialCountFeasible_iff [Fintype R_idx] [DecidableEq K]
    {SF : StochasticForest R_idx J K} {kStar : K} {cand : MaxPathCandidate R_idx J} :
    IsLiteralNonEssentialCountFeasible SF kStar cand ↔ ∑ r, cand.gamma r ≤
      totalFavorableVotes SF.forest kStar cand.z - ((Fintype.card R_idx : ℝ) / 2 + 1) := by rfl

/-- Integer-threshold non-essential count constraint for required vote count `reqVotes : ℕ`. -/
def IsNonEssentialCountFeasible [Fintype R_idx] [DecidableEq K] (SF : StochasticForest R_idx J K)
    (kStar : K) (reqVotes : ℕ) (cand : MaxPathCandidate R_idx J) : Prop :=
  ∑ r, cand.gamma r ≤ totalFavorableVotes SF.forest kStar cand.z - (reqVotes : ℝ)
lemma isNonEssentialCountFeasible_def [Fintype R_idx] [DecidableEq K]
    (SF : StochasticForest R_idx J K) (kStar : K) (reqVotes : ℕ) (cand : MaxPathCandidate R_idx J) :
    IsNonEssentialCountFeasible SF kStar reqVotes cand ↔
      ∑ r, cand.gamma r ≤ totalFavorableVotes SF.forest kStar cand.z - (reqVotes : ℝ) := by rfl
@[simp, grind =] lemma isNonEssentialCountFeasible_iff [Fintype R_idx] [DecidableEq K]
    {SF : StochasticForest R_idx J K} {kStar : K} {reqVotes : ℕ} {cand : MaxPathCandidate R_idx J} :
    IsNonEssentialCountFeasible SF kStar reqVotes cand ↔
      ∑ r, cand.gamma r ≤ totalFavorableVotes SF.forest kStar cand.z - (reqVotes : ℝ) := by rfl

/-- Literal leaf-probability upper-bound and $[0, 1]$-box constraint on $\theta_l^r$. -/
def IsThetaBoundFeasible [DecidableEq K] (SF : StochasticForest R_idx J K) (kStar : K)
    (cand : MaxPathCandidate R_idx J) : Prop :=
  (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth,
    cand.theta r l ≤ SF.leafPathProb cand.beta r l + cand.gamma r +
      (SF.forest.tree r).leafClassMismatch kStar l) ∧
  (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, IsUnitIntervalVal (cand.theta r l))
lemma isThetaBoundFeasible_def [DecidableEq K] (SF : StochasticForest R_idx J K) (kStar : K)
    (cand : MaxPathCandidate R_idx J) : IsThetaBoundFeasible SF kStar cand ↔
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, cand.theta r l ≤
        SF.leafPathProb cand.beta r l + cand.gamma r +
          (SF.forest.tree r).leafClassMismatch kStar l) ∧
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, IsUnitIntervalVal (cand.theta r l)) := by rfl
@[simp, grind =] lemma isThetaBoundFeasible_iff [DecidableEq K] {SF : StochasticForest R_idx J K}
    {kStar : K} {cand : MaxPathCandidate R_idx J} : IsThetaBoundFeasible SF kStar cand ↔
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, cand.theta r l ≤
        SF.leafPathProb cand.beta r l + cand.gamma r +
          (SF.forest.tree r).leafClassMismatch kStar l) ∧
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, IsUnitIntervalVal (cand.theta r l)) := by rfl

/-- Repaired leaf-probability upper-bound and $[0, 1]$-box constraint adding
$1 - \sum_{l' \in L_{k^*}^r} z_{l'}^r$ for non-essential unfavorable trees. -/
def IsRepairedThetaBoundFeasible [DecidableEq K] (SF : StochasticForest R_idx J K) (kStar : K)
    (cand : MaxPathCandidate R_idx J) : Prop :=
  (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth,
    cand.theta r l ≤ SF.leafPathProb cand.beta r l + cand.gamma r +
      (SF.forest.tree r).leafClassMismatch kStar l +
      (1 - favorableTreeVote SF.forest kStar cand.z r)) ∧
  (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, IsUnitIntervalVal (cand.theta r l))
lemma isRepairedThetaBoundFeasible_def [DecidableEq K] (SF : StochasticForest R_idx J K)
    (kStar : K) (cand : MaxPathCandidate R_idx J) : IsRepairedThetaBoundFeasible SF kStar cand ↔
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, cand.theta r l ≤
        SF.leafPathProb cand.beta r l + cand.gamma r +
          (SF.forest.tree r).leafClassMismatch kStar l +
          (1 - favorableTreeVote SF.forest kStar cand.z r)) ∧
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, IsUnitIntervalVal (cand.theta r l)) := by rfl
@[simp, grind =] lemma isRepairedThetaBoundFeasible_iff [DecidableEq K]
    {SF : StochasticForest R_idx J K} {kStar : K} {cand : MaxPathCandidate R_idx J} :
    IsRepairedThetaBoundFeasible SF kStar cand ↔
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, cand.theta r l ≤
        SF.leafPathProb cand.beta r l + cand.gamma r +
          (SF.forest.tree r).leafClassMismatch kStar l +
          (1 - favorableTreeVote SF.forest kStar cand.z r)) ∧
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, IsUnitIntervalVal (cand.theta r l)) := by rfl

/-- Per-tree active probability factor $\sum_{l \in \mathcal{L}_{D_r}} z_l^r \theta_l^r$. -/
def maxPathTreeFactor (SF : StochasticForest R_idx J K) (cand : MaxPathCandidate R_idx J)
    (r : R_idx) : ℝ := ∑ l ∈ leafNodes (SF.forest.tree r).depth, cand.z r l * cand.theta r l
lemma maxPathTreeFactor_def (SF : StochasticForest R_idx J K) (cand : MaxPathCandidate R_idx J)
    (r : R_idx) : maxPathTreeFactor SF cand r =
      ∑ l ∈ leafNodes (SF.forest.tree r).depth, cand.z r l * cand.theta r l := by rfl
@[grind =] lemma maxPathTreeFactor_apply (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) (r : R_idx) : maxPathTreeFactor SF cand r =
      ∑ l ∈ leafNodes (SF.forest.tree r).depth, cand.z r l * cand.theta r l := by rfl

/-- Multiplicative occurrence-probability objective $\prod_r \sum_{l} z_l^r \theta_l^r$. -/
def maxPathProbObj [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) : ℝ := ∏ r : R_idx, maxPathTreeFactor SF cand r
lemma maxPathProbObj_def [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) :
    maxPathProbObj SF cand = ∏ r : R_idx, maxPathTreeFactor SF cand r := by rfl
@[grind =] lemma maxPathProbObj_apply [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) :
    maxPathProbObj SF cand = ∏ r : R_idx, maxPathTreeFactor SF cand r := by rfl

/-- Logarithmic objective $\sum_r \log\left(\sum_l z_l^r \theta_l^r\right)$ of `Max-path`. -/
noncomputable def maxPathLogObj [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) : ℝ := ∑ r : R_idx, Real.log (maxPathTreeFactor SF cand r)
lemma maxPathLogObj_def [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) :
    maxPathLogObj SF cand = ∑ r : R_idx, Real.log (maxPathTreeFactor SF cand r) := by rfl
@[grind =] lemma maxPathLogObj_apply [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) :
    maxPathLogObj SF cand = ∑ r : R_idx, Real.log (maxPathTreeFactor SF cand r) := by rfl

/-- Strict positivity guard $0 < \sum_l z_l^r \theta_l^r$ across all trees $r$. -/
def HasPosMaxPathFactors (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) : Prop := ∀ r : R_idx, 0 < maxPathTreeFactor SF cand r
lemma hasPosMaxPathFactors_def (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) :
    HasPosMaxPathFactors SF cand ↔ ∀ r : R_idx, 0 < maxPathTreeFactor SF cand r := by rfl
@[simp, grind =] lemma hasPosMaxPathFactors_iff {SF : StochasticForest R_idx J K}
    {cand : MaxPathCandidate R_idx J} :
    HasPosMaxPathFactors SF cand ↔ ∀ r : R_idx, 0 < maxPathTreeFactor SF cand r := by rfl

end MaxPathFormulations

section MaxPathFullModels

variable {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J] [DecidableEq K]

/-- Full literal `Max-path` feasibility combining routing, effort, count, and $\theta$-bounds. -/
def IsLiteralMaxPathFeasible (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (cand : MaxPathCandidate R_idx J) : Prop :=
  IsDistanceFSFeasible SF.forest ε kStar cand.toDistanceCandidate ∧
    IsEffortSimplexFeasible SF cand ∧ IsEffortConsistent SF cand ∧
    IsEffortBudgetFeasible SF cand ∧ IsNonEssentialVoteFeasible SF kStar cand ∧
    IsLiteralNonEssentialCountFeasible SF kStar cand ∧ IsThetaBoundFeasible SF kStar cand
lemma isLiteralMaxPathFeasible_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (cand : MaxPathCandidate R_idx J) : IsLiteralMaxPathFeasible SF ε kStar cand ↔
      IsDistanceFSFeasible SF.forest ε kStar cand.toDistanceCandidate ∧
        IsEffortSimplexFeasible SF cand ∧ IsEffortConsistent SF cand ∧
        IsEffortBudgetFeasible SF cand ∧ IsNonEssentialVoteFeasible SF kStar cand ∧
        IsLiteralNonEssentialCountFeasible SF kStar cand ∧
        IsThetaBoundFeasible SF kStar cand := by rfl
@[simp, grind =] lemma isLiteralMaxPathFeasible_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {cand : MaxPathCandidate R_idx J} : IsLiteralMaxPathFeasible SF ε kStar cand ↔
      IsDistanceFSFeasible SF.forest ε kStar cand.toDistanceCandidate ∧
        IsEffortSimplexFeasible SF cand ∧ IsEffortConsistent SF cand ∧
        IsEffortBudgetFeasible SF cand ∧ IsNonEssentialVoteFeasible SF kStar cand ∧
        IsLiteralNonEssentialCountFeasible SF kStar cand ∧
        IsThetaBoundFeasible SF kStar cand := by rfl

/-- Integer-threshold `Max-path` feasibility using `reqVotes` and literal $\theta$-bounds. -/
def IsMaxPathFeasible (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K) (reqVotes : ℕ)
    (cand : MaxPathCandidate R_idx J) : Prop :=
  IsDistanceFSFeasible SF.forest ε kStar cand.toDistanceCandidate ∧
    IsEffortSimplexFeasible SF cand ∧ IsEffortConsistent SF cand ∧
    IsEffortBudgetFeasible SF cand ∧ IsNonEssentialVoteFeasible SF kStar cand ∧
    IsNonEssentialCountFeasible SF kStar reqVotes cand ∧ IsThetaBoundFeasible SF kStar cand
lemma isMaxPathFeasible_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K) (reqVotes : ℕ)
    (cand : MaxPathCandidate R_idx J) : IsMaxPathFeasible SF ε kStar reqVotes cand ↔
      IsDistanceFSFeasible SF.forest ε kStar cand.toDistanceCandidate ∧
        IsEffortSimplexFeasible SF cand ∧ IsEffortConsistent SF cand ∧
        IsEffortBudgetFeasible SF cand ∧ IsNonEssentialVoteFeasible SF kStar cand ∧
        IsNonEssentialCountFeasible SF kStar reqVotes cand ∧
        IsThetaBoundFeasible SF kStar cand := by rfl
@[simp, grind =] lemma isMaxPathFeasible_iff {SF : StochasticForest R_idx J K} {ε : ℝ} {kStar : K}
    {reqVotes : ℕ} {cand : MaxPathCandidate R_idx J} :
    IsMaxPathFeasible SF ε kStar reqVotes cand ↔
      IsDistanceFSFeasible SF.forest ε kStar cand.toDistanceCandidate ∧
        IsEffortSimplexFeasible SF cand ∧ IsEffortConsistent SF cand ∧
        IsEffortBudgetFeasible SF cand ∧ IsNonEssentialVoteFeasible SF kStar cand ∧
        IsNonEssentialCountFeasible SF kStar reqVotes cand ∧
        IsThetaBoundFeasible SF kStar cand := by rfl

/-- Repaired `Max-path` feasibility combining `reqVotes` with repaired $\theta$-bounds. -/
def IsRepairedMaxPathFeasible (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (cand : MaxPathCandidate R_idx J) : Prop :=
  IsDistanceFSFeasible SF.forest ε kStar cand.toDistanceCandidate ∧
    IsEffortSimplexFeasible SF cand ∧ IsEffortConsistent SF cand ∧
    IsEffortBudgetFeasible SF cand ∧ IsNonEssentialVoteFeasible SF kStar cand ∧
    IsNonEssentialCountFeasible SF kStar reqVotes cand ∧
    IsRepairedThetaBoundFeasible SF kStar cand
lemma isRepairedMaxPathFeasible_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (cand : MaxPathCandidate R_idx J) :
    IsRepairedMaxPathFeasible SF ε kStar reqVotes cand ↔
      IsDistanceFSFeasible SF.forest ε kStar cand.toDistanceCandidate ∧
        IsEffortSimplexFeasible SF cand ∧ IsEffortConsistent SF cand ∧
        IsEffortBudgetFeasible SF cand ∧ IsNonEssentialVoteFeasible SF kStar cand ∧
        IsNonEssentialCountFeasible SF kStar reqVotes cand ∧
        IsRepairedThetaBoundFeasible SF kStar cand := by rfl
@[simp, grind =] lemma isRepairedMaxPathFeasible_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {cand : MaxPathCandidate R_idx J} :
    IsRepairedMaxPathFeasible SF ε kStar reqVotes cand ↔
      IsDistanceFSFeasible SF.forest ε kStar cand.toDistanceCandidate ∧
        IsEffortSimplexFeasible SF cand ∧ IsEffortConsistent SF cand ∧
        IsEffortBudgetFeasible SF cand ∧ IsNonEssentialVoteFeasible SF kStar cand ∧
        IsNonEssentialCountFeasible SF kStar reqVotes cand ∧
        IsRepairedThetaBoundFeasible SF kStar cand := by rfl

/-- Optimality of `candStar` for the multiplicative `Max-path` probability objective. -/
def IsOptimalMaxPathProb (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K) (reqVotes : ℕ)
    (candStar : MaxPathCandidate R_idx J) : Prop :=
  IsMaxPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand : MaxPathCandidate R_idx J,
    IsMaxPathFeasible SF ε kStar reqVotes cand → maxPathProbObj SF cand ≤ maxPathProbObj SF candStar
lemma isOptimalMaxPathProb_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) :
    IsOptimalMaxPathProb SF ε kStar reqVotes candStar ↔
      IsMaxPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand,
        IsMaxPathFeasible SF ε kStar reqVotes cand →
          maxPathProbObj SF cand ≤ maxPathProbObj SF candStar := by rfl
@[simp, grind =] lemma isOptimalMaxPathProb_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MaxPathCandidate R_idx J} :
    IsOptimalMaxPathProb SF ε kStar reqVotes candStar ↔
      IsMaxPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand,
        IsMaxPathFeasible SF ε kStar reqVotes cand →
          maxPathProbObj SF cand ≤ maxPathProbObj SF candStar := by rfl

/-- Optimality of `candStar` for the logarithmic `Max-path` objective on positive factors. -/
def IsOptimalMaxPathLog (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K) (reqVotes : ℕ)
    (candStar : MaxPathCandidate R_idx J) : Prop :=
  IsMaxPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMaxPathFactors SF candStar ∧
    ∀ cand : MaxPathCandidate R_idx J, IsMaxPathFeasible SF ε kStar reqVotes cand →
      HasPosMaxPathFactors SF cand → maxPathLogObj SF cand ≤ maxPathLogObj SF candStar
lemma isOptimalMaxPathLog_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) :
    IsOptimalMaxPathLog SF ε kStar reqVotes candStar ↔
      IsMaxPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMaxPathFactors SF candStar ∧
        ∀ cand, IsMaxPathFeasible SF ε kStar reqVotes cand → HasPosMaxPathFactors SF cand →
          maxPathLogObj SF cand ≤ maxPathLogObj SF candStar := by rfl
@[simp, grind =] lemma isOptimalMaxPathLog_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MaxPathCandidate R_idx J} :
    IsOptimalMaxPathLog SF ε kStar reqVotes candStar ↔
      IsMaxPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMaxPathFactors SF candStar ∧
        ∀ cand, IsMaxPathFeasible SF ε kStar reqVotes cand → HasPosMaxPathFactors SF cand →
          maxPathLogObj SF cand ≤ maxPathLogObj SF candStar := by rfl

/-- Optimality of `candStar` for the repaired multiplicative `Max-path` probability objective. -/
def IsOptimalRepairedMaxPathProb (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) : Prop :=
  IsRepairedMaxPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand : MaxPathCandidate R_idx J,
    IsRepairedMaxPathFeasible SF ε kStar reqVotes cand →
      maxPathProbObj SF cand ≤ maxPathProbObj SF candStar
lemma isOptimalRepairedMaxPathProb_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) :
    IsOptimalRepairedMaxPathProb SF ε kStar reqVotes candStar ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand,
        IsRepairedMaxPathFeasible SF ε kStar reqVotes cand →
          maxPathProbObj SF cand ≤ maxPathProbObj SF candStar := by rfl
@[simp, grind =] lemma isOptimalRepairedMaxPathProb_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MaxPathCandidate R_idx J} :
    IsOptimalRepairedMaxPathProb SF ε kStar reqVotes candStar ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand,
        IsRepairedMaxPathFeasible SF ε kStar reqVotes cand →
          maxPathProbObj SF cand ≤ maxPathProbObj SF candStar := by rfl

/-- Optimality of `candStar` for the repaired logarithmic `Max-path` objective. -/
def IsOptimalRepairedMaxPathLog (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) : Prop :=
  IsRepairedMaxPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMaxPathFactors SF candStar ∧
    ∀ cand : MaxPathCandidate R_idx J, IsRepairedMaxPathFeasible SF ε kStar reqVotes cand →
      HasPosMaxPathFactors SF cand → maxPathLogObj SF cand ≤ maxPathLogObj SF candStar
lemma isOptimalRepairedMaxPathLog_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) :
    IsOptimalRepairedMaxPathLog SF ε kStar reqVotes candStar ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMaxPathFactors SF candStar ∧
        ∀ cand, IsRepairedMaxPathFeasible SF ε kStar reqVotes cand → HasPosMaxPathFactors SF cand →
          maxPathLogObj SF cand ≤ maxPathLogObj SF candStar := by rfl
@[simp, grind =] lemma isOptimalRepairedMaxPathLog_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MaxPathCandidate R_idx J} :
    IsOptimalRepairedMaxPathLog SF ε kStar reqVotes candStar ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMaxPathFactors SF candStar ∧
        ∀ cand, IsRepairedMaxPathFeasible SF ε kStar reqVotes cand → HasPosMaxPathFactors SF cand →
          maxPathLogObj SF cand ≤ maxPathLogObj SF candStar := by rfl

end MaxPathFullModels

end Papers.arxiv_2412_03722
