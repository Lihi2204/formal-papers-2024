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
public import Papers.arxiv_2412_03722.StochasticForest

/-!
# Robust Feature Shift Formulations: `Min-path` and $\kappa$-Path Models

This module defines the worst-case (`Min-path`) and CVaR/$k$-sum ($\kappa$-path) robust feature
shift optimization formulations in both nonlinear and linearized forms under standard Lean axioms:
- Worst-case per-tree leaf minimum `minPathLeafMin`, nonlinear `Min-path` multiplicative and
  logarithmic objectives (`minPathNonlinearProbObj`, `minPathNonlinearLogObj`), linearized
  `MinPathCandidate` auxiliary variables $y^r$, `IsMinPathAuxFeasible`, `IsLiteralMinPathFeasible`,
  `IsMinPathFeasible`, `IsRepairedMinPathFeasible`, and `Min-path` optimality predicates.
- Nonlinear $\kappa$-path candidates (`KappaPathNonlinearCandidate`) with permutation assignment
  variables $\alpha_{il}^r$, sorted position probabilities (`sortedPosProb`), bijective assignment
  constraints (`IsLeafAssignmentFeasible`), sorting (`IsNonlinearSortingFeasible`), lower-tail
  threshold (`IsNonlinearThresholdFeasible`), and nonlinear objectives.
- Linearized $\kappa$-path candidates (`KappaPathLinearCandidate`) with auxiliary sorted bounds
  $u_i^r$, `IsLinearKappaAuxFeasible`, `IsKappaPathLinearFeasible`,
  `IsRepairedKappaPathLinearFeasible`, and linearized multiplicative/logarithmic objectives.

## Main declarations

- `Papers.arxiv_2412_03722.MinPathCandidate`,
  `Papers.arxiv_2412_03722.minPathLeafMin`,
  `Papers.arxiv_2412_03722.IsMinPathFeasible`,
  `Papers.arxiv_2412_03722.IsRepairedMinPathFeasible`.
- `Papers.arxiv_2412_03722.KappaPathNonlinearCandidate`,
  `Papers.arxiv_2412_03722.IsKappaPathNonlinearFeasible`,
  `Papers.arxiv_2412_03722.IsRepairedKappaPathNonlinearFeasible`.
- `Papers.arxiv_2412_03722.KappaPathLinearCandidate`,
  `Papers.arxiv_2412_03722.IsKappaPathLinearFeasible`,
  `Papers.arxiv_2412_03722.IsRepairedKappaPathLinearFeasible`,
  `Papers.arxiv_2412_03722.IsOptimalKappaPathNonlinearLog`,
  `Papers.arxiv_2412_03722.IsOptimalKappaPathLinearLog`.

## Source correspondence

Corresponds to `fs_arxiv.tex` (`arXiv:2412.03722v1`):
- Section 3.2 (`Min-path`): `minPathLeafMin`, `minPathNonlinearProbObj`, `minPathNonlinearLogObj`,
  `HasPosMinPathLeafMin`, `MinPathCandidate`, `IsMinPathAuxFeasible`, `IsLiteralMinPathFeasible`,
  `IsMinPathFeasible`, `IsRepairedMinPathFeasible`, `minPathProbObj`, `minPathLogObj`,
  `HasPosMinPathFactors`, `IsOptimalMinPathNonlinearProb`, `IsOptimalRepairedMinPathNonlinearProb`,
  `IsOptimalMinPathNonlinearLog`, `IsOptimalRepairedMinPathNonlinearLog`, `IsOptimalMinPathProb`,
  `IsOptimalRepairedMinPathProb`, `IsOptimalMinPathLog`, `IsOptimalRepairedMinPathLog`.
- `\label{sorting}`,
  `\label{threshold}` (`\kappa-path`): `KappaPathNonlinearCandidate`, `sortedPosProb`,
  `IsLeafAssignmentFeasible`, `IsNonlinearSortingFeasible`, `IsNonlinearThresholdFeasible`,
  `IsKappaPathNonlinearFeasible`, `IsRepairedKappaPathNonlinearFeasible`,
  `kappaPathNonlinearProbObj`, `kappaPathNonlinearLogObj`, `HasPosKappaNonlinearFactors`,
  `KappaPathLinearCandidate`, `IsLinearKappaAuxFeasible`, `IsKappaPathLinearFeasible`,
  `IsRepairedKappaPathLinearFeasible`, `kappaPathProbObj`, `kappaPathLogObj`,
  `HasPosKappaLinearFactors`, `IsOptimalKappaPathNonlinearProb`,
  `IsOptimalRepairedKappaPathNonlinearProb`, `IsOptimalKappaPathNonlinearLog`,
  `IsOptimalRepairedKappaPathNonlinearLog`, `IsOptimalKappaPathLinearLog`,
  `IsOptimalRepairedKappaPathLinearLog`.

## Formalization Notes

In `arXiv:2412.03722v1` Section 3.2 (`fs_arxiv.tex:411`), $y^r = 1$ on non-essential unfavorable
trees requires the repaired $\theta$-bound `IsRepairedThetaBoundFeasible`; both literal and
repaired feasibility predicates are provided.
-/

public section

namespace Papers.arxiv_2412_03722

open BinaryDecisionTree

/-- Candidate decision variables `(base, y)` for the linearized `Min-path` model. -/
@[ext]
structure MinPathCandidate (R_idx J : Type*) where
  /-- Underlying `MaxPathCandidate` variables $(x, z, \beta, \gamma, \theta)$. -/
  base : MaxPathCandidate R_idx J
  /-- Auxiliary per-tree worst-case leaf probability variables $y^r \in \mathbb{R}$. -/
  y : R_idx → ℝ

namespace MinPathCandidate

@[simp] lemma mk_base {R_idx J : Type*} (b : MaxPathCandidate R_idx J) (y : R_idx → ℝ) :
    (MinPathCandidate.mk b y).base = b := by rfl
@[simp] lemma mk_y {R_idx J : Type*} (b : MaxPathCandidate R_idx J) (y : R_idx → ℝ) :
    (MinPathCandidate.mk b y).y = y := by rfl

end MinPathCandidate

section MinPathFormulations

variable {R_idx J K : Type*}

/-- Worst-case leaf probability $\min_{l \in \mathcal{L}_{D_r}} \theta_l^r$ in tree $r$. -/
def minPathLeafMin (SF : StochasticForest R_idx J K) (cand : MaxPathCandidate R_idx J)
    (r : R_idx) : ℝ := (leafNodes (SF.forest.tree r).depth).inf'
  (leafNodes_nonempty (SF.forest.tree r).depth) (cand.theta r)
lemma minPathLeafMin_def (SF : StochasticForest R_idx J K) (cand : MaxPathCandidate R_idx J)
    (r : R_idx) : minPathLeafMin SF cand r = (leafNodes (SF.forest.tree r).depth).inf'
      (leafNodes_nonempty (SF.forest.tree r).depth) (cand.theta r) := by rfl
@[grind =] lemma minPathLeafMin_apply (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) (r : R_idx) : minPathLeafMin SF cand r =
      (leafNodes (SF.forest.tree r).depth).inf'
        (leafNodes_nonempty (SF.forest.tree r).depth) (cand.theta r) := by rfl

/-- For every leaf $l \in \mathcal{L}_{D_r}$, `minPathLeafMin SF cand r ≤ cand.theta r l`. -/
lemma minPathLeafMin_le (SF : StochasticForest R_idx J K) (cand : MaxPathCandidate R_idx J)
    (r : R_idx) {l : ℕ} (hl : l ∈ leafNodes (SF.forest.tree r).depth) :
    minPathLeafMin SF cand r ≤ cand.theta r l := Finset.inf'_le (cand.theta r) hl
@[simp, grind =] lemma le_minPathLeafMin_iff {SF : StochasticForest R_idx J K}
    {cand : MaxPathCandidate R_idx J} {r : R_idx} {v : ℝ} :
    v ≤ minPathLeafMin SF cand r ↔ ∀ l ∈ leafNodes (SF.forest.tree r).depth, v ≤ cand.theta r l :=
  Finset.le_inf'_iff (leafNodes_nonempty (SF.forest.tree r).depth) (cand.theta r)

/-- Multiplicative objective $\prod_r \min_{l} \theta_l^r$ of the nonlinear `Min-path` model. -/
def minPathNonlinearProbObj [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) : ℝ := ∏ r : R_idx, minPathLeafMin SF cand r
lemma minPathNonlinearProbObj_def [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) :
    minPathNonlinearProbObj SF cand = ∏ r, minPathLeafMin SF cand r := by rfl
@[grind =] lemma minPathNonlinearProbObj_apply [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) :
    minPathNonlinearProbObj SF cand = ∏ r, minPathLeafMin SF cand r := by rfl

/-- Logarithmic objective $\sum_r \log\left(\min_{l} \theta_l^r\right)$ of nonlinear `Min-path`. -/
noncomputable def minPathNonlinearLogObj [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) : ℝ := ∑ r : R_idx, Real.log (minPathLeafMin SF cand r)
lemma minPathNonlinearLogObj_def [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) :
    minPathNonlinearLogObj SF cand = ∑ r, Real.log (minPathLeafMin SF cand r) := by rfl
@[grind =] lemma minPathNonlinearLogObj_apply [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) :
    minPathNonlinearLogObj SF cand = ∑ r, Real.log (minPathLeafMin SF cand r) := by rfl

/-- Strict positivity guard $0 < \min_{l \in \mathcal{L}_{D_r}} \theta_l^r$ across all trees $r$. -/
def HasPosMinPathLeafMin (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) : Prop := ∀ r : R_idx, 0 < minPathLeafMin SF cand r
lemma hasPosMinPathLeafMin_def (SF : StochasticForest R_idx J K) (cand : MaxPathCandidate R_idx J) :
    HasPosMinPathLeafMin SF cand ↔ ∀ r, 0 < minPathLeafMin SF cand r := by rfl
@[simp, grind =] lemma hasPosMinPathLeafMin_iff {SF : StochasticForest R_idx J K}
    {cand : MaxPathCandidate R_idx J} :
    HasPosMinPathLeafMin SF cand ↔ ∀ r, 0 < minPathLeafMin SF cand r := by rfl

/-- Auxiliary linearization constraints for `Min-path` on $y^r \in [0, 1]$ across leaves. -/
def IsMinPathAuxFeasible (SF : StochasticForest R_idx J K)
    (cand : MinPathCandidate R_idx J) : Prop :=
  (∀ r, IsUnitIntervalVal (cand.y r)) ∧
    (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, cand.y r ≤ cand.base.theta r l) ∧
    (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth,
      cand.base.theta r l - (1 - cand.base.z r l) ≤ cand.y r)
lemma isMinPathAuxFeasible_def (SF : StochasticForest R_idx J K)
    (cand : MinPathCandidate R_idx J) : IsMinPathAuxFeasible SF cand ↔
      (∀ r, IsUnitIntervalVal (cand.y r)) ∧
        (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, cand.y r ≤ cand.base.theta r l) ∧
        (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth,
          cand.base.theta r l - (1 - cand.base.z r l) ≤ cand.y r) := by rfl
@[simp, grind =] lemma isMinPathAuxFeasible_iff {SF : StochasticForest R_idx J K}
    {cand : MinPathCandidate R_idx J} : IsMinPathAuxFeasible SF cand ↔
      (∀ r, IsUnitIntervalVal (cand.y r)) ∧
        (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, cand.y r ≤ cand.base.theta r l) ∧
        (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth,
          cand.base.theta r l - (1 - cand.base.z r l) ≤ cand.y r) := by rfl

/-- Multiplicative objective $\prod_r y^r$ of the linearized `Min-path` model. -/
def minPathProbObj [Fintype R_idx] (cand : MinPathCandidate R_idx J) : ℝ := ∏ r : R_idx, cand.y r
lemma minPathProbObj_def [Fintype R_idx] (cand : MinPathCandidate R_idx J) :
    minPathProbObj cand = ∏ r, cand.y r := by rfl
@[grind =] lemma minPathProbObj_apply [Fintype R_idx] (cand : MinPathCandidate R_idx J) :
    minPathProbObj cand = ∏ r, cand.y r := by rfl

/-- Logarithmic objective $\sum_r \log y^r$ of the linearized `Min-path` model. -/
noncomputable def minPathLogObj [Fintype R_idx] (cand : MinPathCandidate R_idx J) : ℝ :=
  ∑ r : R_idx, Real.log (cand.y r)
lemma minPathLogObj_def [Fintype R_idx] (cand : MinPathCandidate R_idx J) :
    minPathLogObj cand = ∑ r, Real.log (cand.y r) := by rfl
@[grind =] lemma minPathLogObj_apply [Fintype R_idx] (cand : MinPathCandidate R_idx J) :
    minPathLogObj cand = ∑ r, Real.log (cand.y r) := by rfl

/-- Strict positivity guard $0 < y^r$ across all trees $r$ for `minPathLogObj`. -/
def HasPosMinPathFactors (cand : MinPathCandidate R_idx J) : Prop := ∀ r : R_idx, 0 < cand.y r
lemma hasPosMinPathFactors_def (cand : MinPathCandidate R_idx J) :
    HasPosMinPathFactors cand ↔ ∀ r : R_idx, 0 < cand.y r := by rfl
@[simp, grind =] lemma hasPosMinPathFactors_iff {cand : MinPathCandidate R_idx J} :
    HasPosMinPathFactors cand ↔ ∀ r : R_idx, 0 < cand.y r := by rfl

end MinPathFormulations

section MinPathFullModels

variable {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J] [DecidableEq K]

/-- Literal linearized `Min-path` feasibility combining `IsLiteralMaxPathFeasible` and $y$. -/
def IsLiteralMinPathFeasible (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (cand : MinPathCandidate R_idx J) : Prop :=
  IsLiteralMaxPathFeasible SF ε kStar cand.base ∧ IsMinPathAuxFeasible SF cand
lemma isLiteralMinPathFeasible_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (cand : MinPathCandidate R_idx J) : IsLiteralMinPathFeasible SF ε kStar cand ↔
      IsLiteralMaxPathFeasible SF ε kStar cand.base ∧ IsMinPathAuxFeasible SF cand := by rfl
@[simp, grind =] lemma isLiteralMinPathFeasible_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {cand : MinPathCandidate R_idx J} : IsLiteralMinPathFeasible SF ε kStar cand ↔
      IsLiteralMaxPathFeasible SF ε kStar cand.base ∧ IsMinPathAuxFeasible SF cand := by rfl

/-- Integer-threshold linearized `Min-path` feasibility using `reqVotes` and $y$-bounds. -/
def IsMinPathFeasible (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K) (reqVotes : ℕ)
    (cand : MinPathCandidate R_idx J) : Prop :=
  IsMaxPathFeasible SF ε kStar reqVotes cand.base ∧ IsMinPathAuxFeasible SF cand
lemma isMinPathFeasible_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K) (reqVotes : ℕ)
    (cand : MinPathCandidate R_idx J) : IsMinPathFeasible SF ε kStar reqVotes cand ↔
      IsMaxPathFeasible SF ε kStar reqVotes cand.base ∧ IsMinPathAuxFeasible SF cand := by rfl
@[simp, grind =] lemma isMinPathFeasible_iff {SF : StochasticForest R_idx J K} {ε : ℝ} {kStar : K}
    {reqVotes : ℕ} {cand : MinPathCandidate R_idx J} :
    IsMinPathFeasible SF ε kStar reqVotes cand ↔
      IsMaxPathFeasible SF ε kStar reqVotes cand.base ∧ IsMinPathAuxFeasible SF cand := by rfl

/-- Repaired linearized `Min-path` feasibility combining `IsRepairedMaxPathFeasible` and $y$. -/
def IsRepairedMinPathFeasible (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K) (reqVotes : ℕ)
    (cand : MinPathCandidate R_idx J) : Prop :=
  IsRepairedMaxPathFeasible SF ε kStar reqVotes cand.base ∧ IsMinPathAuxFeasible SF cand
lemma isRepairedMinPathFeasible_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (cand : MinPathCandidate R_idx J) :
    IsRepairedMinPathFeasible SF ε kStar reqVotes cand ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes cand.base ∧
        IsMinPathAuxFeasible SF cand := by rfl
@[simp, grind =] lemma isRepairedMinPathFeasible_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {cand : MinPathCandidate R_idx J} :
    IsRepairedMinPathFeasible SF ε kStar reqVotes cand ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes cand.base ∧
        IsMinPathAuxFeasible SF cand := by rfl

/-- Optimality of `candStar` for the nonlinear `Min-path` probability objective. -/
def IsOptimalMinPathNonlinearProb (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) : Prop :=
  IsMaxPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand : MaxPathCandidate R_idx J,
    IsMaxPathFeasible SF ε kStar reqVotes cand →
      minPathNonlinearProbObj SF cand ≤ minPathNonlinearProbObj SF candStar
lemma isOptimalMinPathNonlinearProb_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) :
    IsOptimalMinPathNonlinearProb SF ε kStar reqVotes candStar ↔
      IsMaxPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand,
        IsMaxPathFeasible SF ε kStar reqVotes cand →
          minPathNonlinearProbObj SF cand ≤ minPathNonlinearProbObj SF candStar := by rfl
@[simp, grind =] lemma isOptimalMinPathNonlinearProb_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MaxPathCandidate R_idx J} :
    IsOptimalMinPathNonlinearProb SF ε kStar reqVotes candStar ↔
      IsMaxPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand,
        IsMaxPathFeasible SF ε kStar reqVotes cand →
          minPathNonlinearProbObj SF cand ≤ minPathNonlinearProbObj SF candStar := by rfl

/-- Optimality of `candStar` for the linearized `Min-path` probability objective. -/
def IsOptimalMinPathProb (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K) (reqVotes : ℕ)
    (candStar : MinPathCandidate R_idx J) : Prop :=
  IsMinPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand : MinPathCandidate R_idx J,
    IsMinPathFeasible SF ε kStar reqVotes cand → minPathProbObj cand ≤ minPathProbObj candStar
lemma isOptimalMinPathProb_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K) (reqVotes : ℕ)
    (candStar : MinPathCandidate R_idx J) :
    IsOptimalMinPathProb SF ε kStar reqVotes candStar ↔
      IsMinPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand,
        IsMinPathFeasible SF ε kStar reqVotes cand →
          minPathProbObj cand ≤ minPathProbObj candStar := by rfl
@[simp, grind =] lemma isOptimalMinPathProb_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MinPathCandidate R_idx J} :
    IsOptimalMinPathProb SF ε kStar reqVotes candStar ↔
      IsMinPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand,
        IsMinPathFeasible SF ε kStar reqVotes cand →
          minPathProbObj cand ≤ minPathProbObj candStar := by rfl

/-- Optimality of `candStar` for the repaired linearized `Min-path` probability objective. -/
def IsOptimalRepairedMinPathProb (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MinPathCandidate R_idx J) : Prop :=
  IsRepairedMinPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand : MinPathCandidate R_idx J,
    IsRepairedMinPathFeasible SF ε kStar reqVotes cand →
      minPathProbObj cand ≤ minPathProbObj candStar
lemma isOptimalRepairedMinPathProb_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MinPathCandidate R_idx J) :
    IsOptimalRepairedMinPathProb SF ε kStar reqVotes candStar ↔
      IsRepairedMinPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand,
        IsRepairedMinPathFeasible SF ε kStar reqVotes cand →
          minPathProbObj cand ≤ minPathProbObj candStar := by rfl
@[simp, grind =] lemma isOptimalRepairedMinPathProb_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MinPathCandidate R_idx J} :
    IsOptimalRepairedMinPathProb SF ε kStar reqVotes candStar ↔
      IsRepairedMinPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand,
        IsRepairedMinPathFeasible SF ε kStar reqVotes cand →
          minPathProbObj cand ≤ minPathProbObj candStar := by rfl

/-- Optimality of `candStar` for the repaired nonlinear `Min-path` probability objective. -/
def IsOptimalRepairedMinPathNonlinearProb (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) : Prop :=
  IsRepairedMaxPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand : MaxPathCandidate R_idx J,
    IsRepairedMaxPathFeasible SF ε kStar reqVotes cand →
      minPathNonlinearProbObj SF cand ≤ minPathNonlinearProbObj SF candStar
lemma isOptimalRepairedMinPathNonlinearProb_def (SF : StochasticForest R_idx J K) (ε : ℝ)
    (kStar : K) (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) :
    IsOptimalRepairedMinPathNonlinearProb SF ε kStar reqVotes candStar ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand,
        IsRepairedMaxPathFeasible SF ε kStar reqVotes cand →
          minPathNonlinearProbObj SF cand ≤ minPathNonlinearProbObj SF candStar := by rfl
@[simp, grind =] lemma isOptimalRepairedMinPathNonlinearProb_iff
    {SF : StochasticForest R_idx J K} {ε : ℝ} {kStar : K} {reqVotes : ℕ}
    {candStar : MaxPathCandidate R_idx J} :
    IsOptimalRepairedMinPathNonlinearProb SF ε kStar reqVotes candStar ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes candStar ∧ ∀ cand,
        IsRepairedMaxPathFeasible SF ε kStar reqVotes cand →
          minPathNonlinearProbObj SF cand ≤ minPathNonlinearProbObj SF candStar := by rfl

/-- Optimality of `candStar` for the nonlinear `Min-path` logarithmic objective. -/
def IsOptimalMinPathNonlinearLog (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) : Prop :=
  IsMaxPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMinPathLeafMin SF candStar ∧
    ∀ cand : MaxPathCandidate R_idx J, IsMaxPathFeasible SF ε kStar reqVotes cand →
      HasPosMinPathLeafMin SF cand →
        minPathNonlinearLogObj SF cand ≤ minPathNonlinearLogObj SF candStar
lemma isOptimalMinPathNonlinearLog_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) :
    IsOptimalMinPathNonlinearLog SF ε kStar reqVotes candStar ↔
      IsMaxPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMinPathLeafMin SF candStar ∧
        ∀ cand, IsMaxPathFeasible SF ε kStar reqVotes cand → HasPosMinPathLeafMin SF cand →
          minPathNonlinearLogObj SF cand ≤ minPathNonlinearLogObj SF candStar := by rfl
@[simp, grind =] lemma isOptimalMinPathNonlinearLog_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MaxPathCandidate R_idx J} :
    IsOptimalMinPathNonlinearLog SF ε kStar reqVotes candStar ↔
      IsMaxPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMinPathLeafMin SF candStar ∧
        ∀ cand, IsMaxPathFeasible SF ε kStar reqVotes cand → HasPosMinPathLeafMin SF cand →
          minPathNonlinearLogObj SF cand ≤ minPathNonlinearLogObj SF candStar := by rfl

/-- Optimality of `candStar` for the repaired nonlinear `Min-path` logarithmic objective. -/
def IsOptimalRepairedMinPathNonlinearLog (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) : Prop :=
  IsRepairedMaxPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMinPathLeafMin SF candStar ∧
    ∀ cand : MaxPathCandidate R_idx J, IsRepairedMaxPathFeasible SF ε kStar reqVotes cand →
      HasPosMinPathLeafMin SF cand →
        minPathNonlinearLogObj SF cand ≤ minPathNonlinearLogObj SF candStar
lemma isOptimalRepairedMinPathNonlinearLog_def (SF : StochasticForest R_idx J K) (ε : ℝ)
    (kStar : K) (reqVotes : ℕ) (candStar : MaxPathCandidate R_idx J) :
    IsOptimalRepairedMinPathNonlinearLog SF ε kStar reqVotes candStar ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMinPathLeafMin SF candStar ∧
        ∀ cand, IsRepairedMaxPathFeasible SF ε kStar reqVotes cand →
          HasPosMinPathLeafMin SF cand →
            minPathNonlinearLogObj SF cand ≤ minPathNonlinearLogObj SF candStar := by rfl
@[simp, grind =] lemma isOptimalRepairedMinPathNonlinearLog_iff
    {SF : StochasticForest R_idx J K} {ε : ℝ} {kStar : K} {reqVotes : ℕ}
    {candStar : MaxPathCandidate R_idx J} :
    IsOptimalRepairedMinPathNonlinearLog SF ε kStar reqVotes candStar ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMinPathLeafMin SF candStar ∧
        ∀ cand, IsRepairedMaxPathFeasible SF ε kStar reqVotes cand →
          HasPosMinPathLeafMin SF cand →
            minPathNonlinearLogObj SF cand ≤ minPathNonlinearLogObj SF candStar := by rfl

/-- Optimality of `candStar` for the linearized `Min-path` logarithmic objective. -/
def IsOptimalMinPathLog (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K) (reqVotes : ℕ)
    (candStar : MinPathCandidate R_idx J) : Prop :=
  IsMinPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMinPathFactors candStar ∧
    ∀ cand : MinPathCandidate R_idx J, IsMinPathFeasible SF ε kStar reqVotes cand →
      HasPosMinPathFactors cand → minPathLogObj cand ≤ minPathLogObj candStar
lemma isOptimalMinPathLog_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MinPathCandidate R_idx J) :
    IsOptimalMinPathLog SF ε kStar reqVotes candStar ↔
      IsMinPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMinPathFactors candStar ∧
        ∀ cand, IsMinPathFeasible SF ε kStar reqVotes cand → HasPosMinPathFactors cand →
          minPathLogObj cand ≤ minPathLogObj candStar := by rfl
@[simp, grind =] lemma isOptimalMinPathLog_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MinPathCandidate R_idx J} :
    IsOptimalMinPathLog SF ε kStar reqVotes candStar ↔
      IsMinPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMinPathFactors candStar ∧
        ∀ cand, IsMinPathFeasible SF ε kStar reqVotes cand → HasPosMinPathFactors cand →
          minPathLogObj cand ≤ minPathLogObj candStar := by rfl

/-- Optimality of `candStar` for the repaired linearized `Min-path` logarithmic objective. -/
def IsOptimalRepairedMinPathLog (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MinPathCandidate R_idx J) : Prop :=
  IsRepairedMinPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMinPathFactors candStar ∧
    ∀ cand : MinPathCandidate R_idx J, IsRepairedMinPathFeasible SF ε kStar reqVotes cand →
      HasPosMinPathFactors cand → minPathLogObj cand ≤ minPathLogObj candStar
lemma isOptimalRepairedMinPathLog_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (candStar : MinPathCandidate R_idx J) :
    IsOptimalRepairedMinPathLog SF ε kStar reqVotes candStar ↔
      IsRepairedMinPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMinPathFactors candStar ∧
        ∀ cand, IsRepairedMinPathFeasible SF ε kStar reqVotes cand →
          HasPosMinPathFactors cand → minPathLogObj cand ≤ minPathLogObj candStar := by rfl
@[simp, grind =] lemma isOptimalRepairedMinPathLog_iff {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MinPathCandidate R_idx J} :
    IsOptimalRepairedMinPathLog SF ε kStar reqVotes candStar ↔
      IsRepairedMinPathFeasible SF ε kStar reqVotes candStar ∧ HasPosMinPathFactors candStar ∧
        ∀ cand, IsRepairedMinPathFeasible SF ε kStar reqVotes cand →
          HasPosMinPathFactors cand → minPathLogObj cand ≤ minPathLogObj candStar := by rfl

end MinPathFullModels

/-- Candidate decision variables `(base, alpha)` for the nonlinear $\kappa$-path model. -/
@[ext]
structure KappaPathNonlinearCandidate (R_idx J : Type*) where
  /-- Underlying `MaxPathCandidate` variables $(x, z, \beta, \gamma, \theta)$. -/
  base : MaxPathCandidate R_idx J
  /-- Assignment matrix $\alpha_{il}^r \in \mathbb{R}$ placing leaf $l$ at $0$-indexed rank $i$. -/
  alpha : R_idx → ℕ → ℕ → ℝ

namespace KappaPathNonlinearCandidate

@[simp] lemma mk_base {R_idx J : Type*} (b : MaxPathCandidate R_idx J) (α : R_idx → ℕ → ℕ → ℝ) :
    (KappaPathNonlinearCandidate.mk b α).base = b := by rfl
@[simp] lemma mk_alpha {R_idx J : Type*} (b : MaxPathCandidate R_idx J) (α : R_idx → ℕ → ℕ → ℝ) :
    (KappaPathNonlinearCandidate.mk b α).alpha = α := by rfl

end KappaPathNonlinearCandidate

/-- Candidate decision variables `(nonlinear, u)` for the linearized $\kappa$-path model. -/
@[ext]
structure KappaPathLinearCandidate (R_idx J : Type*) where
  /-- Underlying nonlinear $\kappa$-path candidate `(base, alpha)`. -/
  nonlinear : KappaPathNonlinearCandidate R_idx J
  /-- Auxiliary sorted leaf probability variables $u_i^r \in \mathbb{R}$ at $0$-indexed rank $i$. -/
  u : R_idx → ℕ → ℝ

namespace KappaPathLinearCandidate

@[simp] lemma mk_nonlinear {R_idx J : Type*} (nl : KappaPathNonlinearCandidate R_idx J)
    (u : R_idx → ℕ → ℝ) : (KappaPathLinearCandidate.mk nl u).nonlinear = nl := by rfl
@[simp] lemma mk_u {R_idx J : Type*} (nl : KappaPathNonlinearCandidate R_idx J)
    (u : R_idx → ℕ → ℝ) : (KappaPathLinearCandidate.mk nl u).u = u := by rfl

end KappaPathLinearCandidate

section KappaPathFormulations

variable {R_idx J K : Type*}

/-- Bilinear sorted leaf probability at $0$-indexed position $i$ in tree $r$. -/
def sortedPosProb (SF : StochasticForest R_idx J K) (cand : KappaPathNonlinearCandidate R_idx J)
    (r : R_idx) (i : ℕ) : ℝ :=
  ∑ l ∈ leafNodes (SF.forest.tree r).depth, cand.alpha r i l * cand.base.theta r l
lemma sortedPosProb_def (SF : StochasticForest R_idx J K)
    (cand : KappaPathNonlinearCandidate R_idx J) (r : R_idx) (i : ℕ) : sortedPosProb SF cand r i =
      ∑ l ∈ leafNodes (SF.forest.tree r).depth, cand.alpha r i l * cand.base.theta r l := by rfl
@[grind =] lemma sortedPosProb_apply (SF : StochasticForest R_idx J K)
    (cand : KappaPathNonlinearCandidate R_idx J) (r : R_idx) (i : ℕ) : sortedPosProb SF cand r i =
      ∑ l ∈ leafNodes (SF.forest.tree r).depth, cand.alpha r i l * cand.base.theta r l := by rfl

/-- Bijective binary assignment constraints between $0$-indexed ranks and leaves in tree $r$. -/
def IsLeafAssignmentFeasible (SF : StochasticForest R_idx J K)
    (cand : KappaPathNonlinearCandidate R_idx J) : Prop :=
  (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth,
    ∑ i ∈ Finset.range (leafNodes (SF.forest.tree r).depth).card, cand.alpha r i l = 1) ∧
  (∀ r, ∀ i ∈ Finset.range (leafNodes (SF.forest.tree r).depth).card,
    ∑ l ∈ leafNodes (SF.forest.tree r).depth, cand.alpha r i l = 1) ∧
  (∀ r, ∀ i ∈ Finset.range (leafNodes (SF.forest.tree r).depth).card,
    ∀ l ∈ leafNodes (SF.forest.tree r).depth, IsBinaryVal (cand.alpha r i l))
lemma isLeafAssignmentFeasible_def (SF : StochasticForest R_idx J K)
    (cand : KappaPathNonlinearCandidate R_idx J) : IsLeafAssignmentFeasible SF cand ↔
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth,
        ∑ i ∈ Finset.range (leafNodes (SF.forest.tree r).depth).card, cand.alpha r i l = 1) ∧
      (∀ r, ∀ i ∈ Finset.range (leafNodes (SF.forest.tree r).depth).card,
        ∑ l ∈ leafNodes (SF.forest.tree r).depth, cand.alpha r i l = 1) ∧
      (∀ r, ∀ i ∈ Finset.range (leafNodes (SF.forest.tree r).depth).card,
        ∀ l ∈ leafNodes (SF.forest.tree r).depth, IsBinaryVal (cand.alpha r i l)) := by rfl
@[simp, grind =] lemma isLeafAssignmentFeasible_iff {SF : StochasticForest R_idx J K}
    {cand : KappaPathNonlinearCandidate R_idx J} : IsLeafAssignmentFeasible SF cand ↔
      (∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth,
        ∑ i ∈ Finset.range (leafNodes (SF.forest.tree r).depth).card, cand.alpha r i l = 1) ∧
      (∀ r, ∀ i ∈ Finset.range (leafNodes (SF.forest.tree r).depth).card,
        ∑ l ∈ leafNodes (SF.forest.tree r).depth, cand.alpha r i l = 1) ∧
      (∀ r, ∀ i ∈ Finset.range (leafNodes (SF.forest.tree r).depth).card,
        ∀ l ∈ leafNodes (SF.forest.tree r).depth, IsBinaryVal (cand.alpha r i l)) := by rfl

/-- Nondecreasing sorting constraint across adjacent $0$-indexed ranks $i + 1 < |\mathcal{L}|$. -/
def IsNonlinearSortingFeasible (SF : StochasticForest R_idx J K)
    (cand : KappaPathNonlinearCandidate R_idx J) : Prop :=
  ∀ r, ∀ i : ℕ, i + 1 < (leafNodes (SF.forest.tree r).depth).card →
    sortedPosProb SF cand r i ≤ sortedPosProb SF cand r (i + 1)
lemma isNonlinearSortingFeasible_def (SF : StochasticForest R_idx J K)
    (cand : KappaPathNonlinearCandidate R_idx J) : IsNonlinearSortingFeasible SF cand ↔
      ∀ r, ∀ i : ℕ, i + 1 < (leafNodes (SF.forest.tree r).depth).card →
        sortedPosProb SF cand r i ≤ sortedPosProb SF cand r (i + 1) := by rfl
@[simp, grind =] lemma isNonlinearSortingFeasible_iff {SF : StochasticForest R_idx J K}
    {cand : KappaPathNonlinearCandidate R_idx J} : IsNonlinearSortingFeasible SF cand ↔
      ∀ r, ∀ i : ℕ, i + 1 < (leafNodes (SF.forest.tree r).depth).card →
        sortedPosProb SF cand r i ≤ sortedPosProb SF cand r (i + 1) := by rfl

/-- Cumulative lower-tail probability threshold $\mu$ over the $k(r)$ smallest leaves. -/
def IsNonlinearThresholdFeasible (SF : StochasticForest R_idx J K) (k : R_idx → ℕ) (μ : ℝ)
    (cand : KappaPathNonlinearCandidate R_idx J) : Prop :=
  ∀ r : R_idx, μ ≤ ∑ i ∈ Finset.range (k r), sortedPosProb SF cand r i
lemma isNonlinearThresholdFeasible_def (SF : StochasticForest R_idx J K) (k : R_idx → ℕ) (μ : ℝ)
    (cand : KappaPathNonlinearCandidate R_idx J) : IsNonlinearThresholdFeasible SF k μ cand ↔
      ∀ r : R_idx, μ ≤ ∑ i ∈ Finset.range (k r), sortedPosProb SF cand r i := by rfl
@[simp, grind =] lemma isNonlinearThresholdFeasible_iff {SF : StochasticForest R_idx J K}
    {k : R_idx → ℕ} {μ : ℝ} {cand : KappaPathNonlinearCandidate R_idx J} :
    IsNonlinearThresholdFeasible SF k μ cand ↔
      ∀ r : R_idx, μ ≤ ∑ i ∈ Finset.range (k r), sortedPosProb SF cand r i := by rfl

/-- Multiplicative objective of the nonlinear $\kappa$-path model at $0$-indexed rank $k(r)$. -/
def kappaPathNonlinearProbObj [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (k : R_idx → ℕ) (cand : KappaPathNonlinearCandidate R_idx J) : ℝ :=
  ∏ r : R_idx, sortedPosProb SF cand r (k r)
lemma kappaPathNonlinearProbObj_def [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (k : R_idx → ℕ) (cand : KappaPathNonlinearCandidate R_idx J) :
    kappaPathNonlinearProbObj SF k cand = ∏ r : R_idx, sortedPosProb SF cand r (k r) := by rfl
@[grind =] lemma kappaPathNonlinearProbObj_apply [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (k : R_idx → ℕ) (cand : KappaPathNonlinearCandidate R_idx J) :
    kappaPathNonlinearProbObj SF k cand = ∏ r : R_idx, sortedPosProb SF cand r (k r) := by rfl

/-- Logarithmic objective of the nonlinear $\kappa$-path model at $0$-indexed rank $k(r)$. -/
noncomputable def kappaPathNonlinearLogObj [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (k : R_idx → ℕ) (cand : KappaPathNonlinearCandidate R_idx J) : ℝ :=
  ∑ r : R_idx, Real.log (sortedPosProb SF cand r (k r))
lemma kappaPathNonlinearLogObj_def [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (k : R_idx → ℕ) (cand : KappaPathNonlinearCandidate R_idx J) :
    kappaPathNonlinearLogObj SF k cand = ∑ r, Real.log (sortedPosProb SF cand r (k r)) := by rfl
@[grind =] lemma kappaPathNonlinearLogObj_apply [Fintype R_idx] (SF : StochasticForest R_idx J K)
    (k : R_idx → ℕ) (cand : KappaPathNonlinearCandidate R_idx J) :
    kappaPathNonlinearLogObj SF k cand = ∑ r, Real.log (sortedPosProb SF cand r (k r)) := by rfl

/-- Strict positivity guard $0 < \mathrm{sortedPosProb}(r, k(r))$ across all trees $r$. -/
def HasPosKappaNonlinearFactors (SF : StochasticForest R_idx J K) (k : R_idx → ℕ)
    (cand : KappaPathNonlinearCandidate R_idx J) : Prop :=
  ∀ r : R_idx, 0 < sortedPosProb SF cand r (k r)
lemma hasPosKappaNonlinearFactors_def (SF : StochasticForest R_idx J K) (k : R_idx → ℕ)
    (cand : KappaPathNonlinearCandidate R_idx J) :
    HasPosKappaNonlinearFactors SF k cand ↔ ∀ r, 0 < sortedPosProb SF cand r (k r) := by rfl
@[simp, grind =] lemma hasPosKappaNonlinearFactors_iff {SF : StochasticForest R_idx J K}
    {k : R_idx → ℕ} {cand : KappaPathNonlinearCandidate R_idx J} :
    HasPosKappaNonlinearFactors SF k cand ↔ ∀ r, 0 < sortedPosProb SF cand r (k r) := by rfl

/-- Auxiliary linearized $\kappa$-path constraints on permutation $\alpha$ and sorted bounds $u$. -/
def IsLinearKappaAuxFeasible (SF : StochasticForest R_idx J K) (k : R_idx → ℕ) (μ : ℝ)
    (cand : KappaPathLinearCandidate R_idx J) : Prop :=
  IsLeafAssignmentFeasible SF cand.nonlinear ∧
    (∀ r, ∀ i ∈ Finset.range (leafNodes (SF.forest.tree r).depth).card,
      ∀ l ∈ leafNodes (SF.forest.tree r).depth,
        cand.u r i ≤ cand.nonlinear.base.theta r l + (1 - cand.nonlinear.alpha r i l)) ∧
    (∀ r, ∀ i : ℕ, i + 1 < (leafNodes (SF.forest.tree r).depth).card →
      cand.u r i ≤ cand.u r (i + 1)) ∧
    (∀ r, μ ≤ ∑ i ∈ Finset.range (k r), cand.u r i)
lemma isLinearKappaAuxFeasible_def (SF : StochasticForest R_idx J K) (k : R_idx → ℕ) (μ : ℝ)
    (cand : KappaPathLinearCandidate R_idx J) : IsLinearKappaAuxFeasible SF k μ cand ↔
      IsLeafAssignmentFeasible SF cand.nonlinear ∧
        (∀ r, ∀ i ∈ Finset.range (leafNodes (SF.forest.tree r).depth).card,
          ∀ l ∈ leafNodes (SF.forest.tree r).depth,
            cand.u r i ≤ cand.nonlinear.base.theta r l + (1 - cand.nonlinear.alpha r i l)) ∧
        (∀ r, ∀ i : ℕ, i + 1 < (leafNodes (SF.forest.tree r).depth).card →
          cand.u r i ≤ cand.u r (i + 1)) ∧
        (∀ r, μ ≤ ∑ i ∈ Finset.range (k r), cand.u r i) := by rfl
@[simp, grind =] lemma isLinearKappaAuxFeasible_iff {SF : StochasticForest R_idx J K}
    {k : R_idx → ℕ} {μ : ℝ} {cand : KappaPathLinearCandidate R_idx J} :
    IsLinearKappaAuxFeasible SF k μ cand ↔ IsLeafAssignmentFeasible SF cand.nonlinear ∧
      (∀ r, ∀ i ∈ Finset.range (leafNodes (SF.forest.tree r).depth).card,
        ∀ l ∈ leafNodes (SF.forest.tree r).depth,
          cand.u r i ≤ cand.nonlinear.base.theta r l + (1 - cand.nonlinear.alpha r i l)) ∧
      (∀ r, ∀ i : ℕ, i + 1 < (leafNodes (SF.forest.tree r).depth).card →
        cand.u r i ≤ cand.u r (i + 1)) ∧
      (∀ r, μ ≤ ∑ i ∈ Finset.range (k r), cand.u r i) := by rfl

/-- Multiplicative objective $\prod_r u_{k(r)}^r$ of the linearized $\kappa$-path model. -/
def kappaPathProbObj [Fintype R_idx] (k : R_idx → ℕ)
    (cand : KappaPathLinearCandidate R_idx J) : ℝ := ∏ r : R_idx, cand.u r (k r)
lemma kappaPathProbObj_def [Fintype R_idx] (k : R_idx → ℕ)
    (cand : KappaPathLinearCandidate R_idx J) :
    kappaPathProbObj k cand = ∏ r, cand.u r (k r) := by rfl
@[grind =] lemma kappaPathProbObj_apply [Fintype R_idx] (k : R_idx → ℕ)
    (cand : KappaPathLinearCandidate R_idx J) :
    kappaPathProbObj k cand = ∏ r, cand.u r (k r) := by rfl

/-- Logarithmic objective $\sum_r \log u_{k(r)}^r$ of the linearized $\kappa$-path model. -/
noncomputable def kappaPathLogObj [Fintype R_idx] (k : R_idx → ℕ)
    (cand : KappaPathLinearCandidate R_idx J) : ℝ := ∑ r : R_idx, Real.log (cand.u r (k r))
lemma kappaPathLogObj_def [Fintype R_idx] (k : R_idx → ℕ)
    (cand : KappaPathLinearCandidate R_idx J) :
    kappaPathLogObj k cand = ∑ r, Real.log (cand.u r (k r)) := by rfl
@[grind =] lemma kappaPathLogObj_apply [Fintype R_idx] (k : R_idx → ℕ)
    (cand : KappaPathLinearCandidate R_idx J) :
    kappaPathLogObj k cand = ∑ r, Real.log (cand.u r (k r)) := by rfl

/-- Strict positivity guard $0 < u_{k(r)}^r$ across all trees $r$ for `kappaPathLogObj`. -/
def HasPosKappaLinearFactors (k : R_idx → ℕ) (cand : KappaPathLinearCandidate R_idx J) : Prop :=
  ∀ r : R_idx, 0 < cand.u r (k r)
lemma hasPosKappaLinearFactors_def (k : R_idx → ℕ) (cand : KappaPathLinearCandidate R_idx J) :
    HasPosKappaLinearFactors k cand ↔ ∀ r : R_idx, 0 < cand.u r (k r) := by rfl
@[simp, grind =] lemma hasPosKappaLinearFactors_iff {k : R_idx → ℕ}
    {cand : KappaPathLinearCandidate R_idx J} :
    HasPosKappaLinearFactors k cand ↔ ∀ r : R_idx, 0 < cand.u r (k r) := by rfl

end KappaPathFormulations

section KappaPathFullModels

variable {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J] [DecidableEq K]

/-- Full nonlinear $\kappa$-path feasibility on `(base, alpha)`. -/
def IsKappaPathNonlinearFeasible (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (cand : KappaPathNonlinearCandidate R_idx J) : Prop :=
  IsMaxPathFeasible SF ε kStar reqVotes cand.base ∧ IsLeafAssignmentFeasible SF cand ∧
    IsNonlinearSortingFeasible SF cand ∧ IsNonlinearThresholdFeasible SF k μ cand
lemma isKappaPathNonlinearFeasible_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (cand : KappaPathNonlinearCandidate R_idx J) :
    IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand ↔
      IsMaxPathFeasible SF ε kStar reqVotes cand.base ∧ IsLeafAssignmentFeasible SF cand ∧
        IsNonlinearSortingFeasible SF cand ∧ IsNonlinearThresholdFeasible SF k μ cand := by rfl
@[simp, grind =] lemma isKappaPathNonlinearFeasible_iff {SF : StochasticForest R_idx J K} {ε μ : ℝ}
    {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {cand : KappaPathNonlinearCandidate R_idx J} :
    IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand ↔
      IsMaxPathFeasible SF ε kStar reqVotes cand.base ∧ IsLeafAssignmentFeasible SF cand ∧
        IsNonlinearSortingFeasible SF cand ∧ IsNonlinearThresholdFeasible SF k μ cand := by rfl

/-- Repaired nonlinear $\kappa$-path feasibility on `(base, alpha)`. -/
def IsRepairedKappaPathNonlinearFeasible (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (cand : KappaPathNonlinearCandidate R_idx J) : Prop :=
  IsRepairedMaxPathFeasible SF ε kStar reqVotes cand.base ∧ IsLeafAssignmentFeasible SF cand ∧
    IsNonlinearSortingFeasible SF cand ∧ IsNonlinearThresholdFeasible SF k μ cand
lemma isRepairedKappaPathNonlinearFeasible_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (cand : KappaPathNonlinearCandidate R_idx J) :
    IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes cand.base ∧ IsLeafAssignmentFeasible SF cand ∧
        IsNonlinearSortingFeasible SF cand ∧ IsNonlinearThresholdFeasible SF k μ cand := by rfl
@[simp, grind =] lemma isRepairedKappaPathNonlinearFeasible_iff {SF : StochasticForest R_idx J K}
    {ε μ : ℝ} {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ}
    {cand : KappaPathNonlinearCandidate R_idx J} :
    IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes cand.base ∧ IsLeafAssignmentFeasible SF cand ∧
        IsNonlinearSortingFeasible SF cand ∧ IsNonlinearThresholdFeasible SF k μ cand := by rfl

/-- Full linearized $\kappa$-path feasibility on `(nonlinear, u)`. -/
def IsKappaPathLinearFeasible (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (cand : KappaPathLinearCandidate R_idx J) : Prop :=
  IsMaxPathFeasible SF ε kStar reqVotes cand.nonlinear.base ∧ IsLinearKappaAuxFeasible SF k μ cand
lemma isKappaPathLinearFeasible_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (cand : KappaPathLinearCandidate R_idx J) :
    IsKappaPathLinearFeasible SF ε kStar reqVotes k μ cand ↔
      IsMaxPathFeasible SF ε kStar reqVotes cand.nonlinear.base ∧
        IsLinearKappaAuxFeasible SF k μ cand := by rfl
@[simp, grind =] lemma isKappaPathLinearFeasible_iff {SF : StochasticForest R_idx J K} {ε μ : ℝ}
    {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {cand : KappaPathLinearCandidate R_idx J} :
    IsKappaPathLinearFeasible SF ε kStar reqVotes k μ cand ↔
      IsMaxPathFeasible SF ε kStar reqVotes cand.nonlinear.base ∧
        IsLinearKappaAuxFeasible SF k μ cand := by rfl

/-- Repaired linearized $\kappa$-path feasibility on `(nonlinear, u)`. -/
def IsRepairedKappaPathLinearFeasible (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (cand : KappaPathLinearCandidate R_idx J) : Prop :=
  IsRepairedMaxPathFeasible SF ε kStar reqVotes cand.nonlinear.base ∧
    IsLinearKappaAuxFeasible SF k μ cand
lemma isRepairedKappaPathLinearFeasible_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (cand : KappaPathLinearCandidate R_idx J) :
    IsRepairedKappaPathLinearFeasible SF ε kStar reqVotes k μ cand ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes cand.nonlinear.base ∧
        IsLinearKappaAuxFeasible SF k μ cand := by rfl
@[simp, grind =] lemma isRepairedKappaPathLinearFeasible_iff {SF : StochasticForest R_idx J K}
    {ε μ : ℝ} {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {cand : KappaPathLinearCandidate R_idx J} :
    IsRepairedKappaPathLinearFeasible SF ε kStar reqVotes k μ cand ↔
      IsRepairedMaxPathFeasible SF ε kStar reqVotes cand.nonlinear.base ∧
        IsLinearKappaAuxFeasible SF k μ cand := by rfl

/-- Optimality of `candStar` for the nonlinear $\kappa$-path probability objective. -/
def IsOptimalKappaPathNonlinearProb (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ)
    (candStar : KappaPathNonlinearCandidate R_idx J) : Prop :=
  IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ candStar ∧
    ∀ cand : KappaPathNonlinearCandidate R_idx J,
      IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand →
        kappaPathNonlinearProbObj SF k cand ≤ kappaPathNonlinearProbObj SF k candStar
lemma isOptimalKappaPathNonlinearProb_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (candStar : KappaPathNonlinearCandidate R_idx J) :
    IsOptimalKappaPathNonlinearProb SF ε kStar reqVotes k μ candStar ↔
      IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ candStar ∧
        ∀ cand, IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand →
          kappaPathNonlinearProbObj SF k cand ≤ kappaPathNonlinearProbObj SF k candStar := by rfl
@[simp, grind =] lemma isOptimalKappaPathNonlinearProb_iff {SF : StochasticForest R_idx J K}
    {ε μ : ℝ} {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ}
    {candStar : KappaPathNonlinearCandidate R_idx J} :
    IsOptimalKappaPathNonlinearProb SF ε kStar reqVotes k μ candStar ↔
      IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ candStar ∧
        ∀ cand, IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand →
          kappaPathNonlinearProbObj SF k cand ≤ kappaPathNonlinearProbObj SF k candStar := by rfl

/-- Optimality of `candStar` for the repaired nonlinear $\kappa$-path probability objective. -/
def IsOptimalRepairedKappaPathNonlinearProb (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ)
    (candStar : KappaPathNonlinearCandidate R_idx J) : Prop :=
  IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ candStar ∧
    ∀ cand : KappaPathNonlinearCandidate R_idx J,
      IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand →
        kappaPathNonlinearProbObj SF k cand ≤ kappaPathNonlinearProbObj SF k candStar
lemma isOptimalRepairedKappaPathNonlinearProb_def (SF : StochasticForest R_idx J K) (ε : ℝ)
    (kStar : K) (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ)
    (candStar : KappaPathNonlinearCandidate R_idx J) :
    IsOptimalRepairedKappaPathNonlinearProb SF ε kStar reqVotes k μ candStar ↔
      IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ candStar ∧
        ∀ cand, IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand →
          kappaPathNonlinearProbObj SF k cand ≤ kappaPathNonlinearProbObj SF k candStar := by rfl
@[simp, grind =] lemma isOptimalRepairedKappaPathNonlinearProb_iff
    {SF : StochasticForest R_idx J K} {ε μ : ℝ} {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ}
    {candStar : KappaPathNonlinearCandidate R_idx J} :
    IsOptimalRepairedKappaPathNonlinearProb SF ε kStar reqVotes k μ candStar ↔
      IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ candStar ∧
        ∀ cand, IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand →
          kappaPathNonlinearProbObj SF k cand ≤ kappaPathNonlinearProbObj SF k candStar := by rfl

/-- Optimality of `candStar` for the nonlinear $\kappa$-path logarithmic objective. -/
def IsOptimalKappaPathNonlinearLog (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ)
    (candStar : KappaPathNonlinearCandidate R_idx J) : Prop :=
  IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ candStar ∧
    HasPosKappaNonlinearFactors SF k candStar ∧
    ∀ cand : KappaPathNonlinearCandidate R_idx J,
      IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand →
        HasPosKappaNonlinearFactors SF k cand →
          kappaPathNonlinearLogObj SF k cand ≤ kappaPathNonlinearLogObj SF k candStar
lemma isOptimalKappaPathNonlinearLog_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (candStar : KappaPathNonlinearCandidate R_idx J) :
    IsOptimalKappaPathNonlinearLog SF ε kStar reqVotes k μ candStar ↔
      IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ candStar ∧
        HasPosKappaNonlinearFactors SF k candStar ∧
        ∀ cand, IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand →
          HasPosKappaNonlinearFactors SF k cand →
            kappaPathNonlinearLogObj SF k cand ≤ kappaPathNonlinearLogObj SF k candStar := by rfl
@[simp, grind =] lemma isOptimalKappaPathNonlinearLog_iff {SF : StochasticForest R_idx J K}
    {ε μ : ℝ} {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ}
    {candStar : KappaPathNonlinearCandidate R_idx J} :
    IsOptimalKappaPathNonlinearLog SF ε kStar reqVotes k μ candStar ↔
      IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ candStar ∧
        HasPosKappaNonlinearFactors SF k candStar ∧
        ∀ cand, IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand →
          HasPosKappaNonlinearFactors SF k cand →
            kappaPathNonlinearLogObj SF k cand ≤ kappaPathNonlinearLogObj SF k candStar := by rfl

/-- Optimality of `candStar` for the repaired nonlinear $\kappa$-path logarithmic objective. -/
def IsOptimalRepairedKappaPathNonlinearLog (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ)
    (candStar : KappaPathNonlinearCandidate R_idx J) : Prop :=
  IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ candStar ∧
    HasPosKappaNonlinearFactors SF k candStar ∧
    ∀ cand : KappaPathNonlinearCandidate R_idx J,
      IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand →
        HasPosKappaNonlinearFactors SF k cand →
          kappaPathNonlinearLogObj SF k cand ≤ kappaPathNonlinearLogObj SF k candStar
lemma isOptimalRepairedKappaPathNonlinearLog_def (SF : StochasticForest R_idx J K) (ε : ℝ)
    (kStar : K) (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ)
    (candStar : KappaPathNonlinearCandidate R_idx J) :
    IsOptimalRepairedKappaPathNonlinearLog SF ε kStar reqVotes k μ candStar ↔
      IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ candStar ∧
        HasPosKappaNonlinearFactors SF k candStar ∧
        ∀ cand, IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand →
          HasPosKappaNonlinearFactors SF k cand →
            kappaPathNonlinearLogObj SF k cand ≤ kappaPathNonlinearLogObj SF k candStar := by rfl
@[simp, grind =] lemma isOptimalRepairedKappaPathNonlinearLog_iff
    {SF : StochasticForest R_idx J K} {ε μ : ℝ} {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ}
    {candStar : KappaPathNonlinearCandidate R_idx J} :
    IsOptimalRepairedKappaPathNonlinearLog SF ε kStar reqVotes k μ candStar ↔
      IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ candStar ∧
        HasPosKappaNonlinearFactors SF k candStar ∧
        ∀ cand, IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand →
          HasPosKappaNonlinearFactors SF k cand →
            kappaPathNonlinearLogObj SF k cand ≤ kappaPathNonlinearLogObj SF k candStar := by rfl

/-- Optimality of `candStar` for the linearized $\kappa$-path logarithmic objective. -/
def IsOptimalKappaPathLinearLog (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (candStar : KappaPathLinearCandidate R_idx J) : Prop :=
  IsKappaPathLinearFeasible SF ε kStar reqVotes k μ candStar ∧
    HasPosKappaLinearFactors k candStar ∧
    ∀ cand : KappaPathLinearCandidate R_idx J,
      IsKappaPathLinearFeasible SF ε kStar reqVotes k μ cand →
        HasPosKappaLinearFactors k cand → kappaPathLogObj k cand ≤ kappaPathLogObj k candStar
lemma isOptimalKappaPathLinearLog_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (candStar : KappaPathLinearCandidate R_idx J) :
    IsOptimalKappaPathLinearLog SF ε kStar reqVotes k μ candStar ↔
      IsKappaPathLinearFeasible SF ε kStar reqVotes k μ candStar ∧
        HasPosKappaLinearFactors k candStar ∧
        ∀ cand, IsKappaPathLinearFeasible SF ε kStar reqVotes k μ cand →
          HasPosKappaLinearFactors k cand →
            kappaPathLogObj k cand ≤ kappaPathLogObj k candStar := by rfl
@[simp, grind =] lemma isOptimalKappaPathLinearLog_iff {SF : StochasticForest R_idx J K} {ε μ : ℝ}
    {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {candStar : KappaPathLinearCandidate R_idx J} :
    IsOptimalKappaPathLinearLog SF ε kStar reqVotes k μ candStar ↔
      IsKappaPathLinearFeasible SF ε kStar reqVotes k μ candStar ∧
        HasPosKappaLinearFactors k candStar ∧
        ∀ cand, IsKappaPathLinearFeasible SF ε kStar reqVotes k μ cand →
          HasPosKappaLinearFactors k cand →
            kappaPathLogObj k cand ≤ kappaPathLogObj k candStar := by rfl

/-- Optimality of `candStar` for the repaired linearized $\kappa$-path logarithmic objective. -/
def IsOptimalRepairedKappaPathLinearLog (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (candStar : KappaPathLinearCandidate R_idx J) : Prop :=
  IsRepairedKappaPathLinearFeasible SF ε kStar reqVotes k μ candStar ∧
    HasPosKappaLinearFactors k candStar ∧
    ∀ cand : KappaPathLinearCandidate R_idx J,
      IsRepairedKappaPathLinearFeasible SF ε kStar reqVotes k μ cand →
        HasPosKappaLinearFactors k cand → kappaPathLogObj k cand ≤ kappaPathLogObj k candStar
lemma isOptimalRepairedKappaPathLinearLog_def (SF : StochasticForest R_idx J K) (ε : ℝ) (kStar : K)
    (reqVotes : ℕ) (k : R_idx → ℕ) (μ : ℝ) (candStar : KappaPathLinearCandidate R_idx J) :
    IsOptimalRepairedKappaPathLinearLog SF ε kStar reqVotes k μ candStar ↔
      IsRepairedKappaPathLinearFeasible SF ε kStar reqVotes k μ candStar ∧
        HasPosKappaLinearFactors k candStar ∧
        ∀ cand, IsRepairedKappaPathLinearFeasible SF ε kStar reqVotes k μ cand →
          HasPosKappaLinearFactors k cand →
            kappaPathLogObj k cand ≤ kappaPathLogObj k candStar := by rfl
@[simp, grind =] lemma isOptimalRepairedKappaPathLinearLog_iff {SF : StochasticForest R_idx J K}
    {ε μ : ℝ} {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ}
    {candStar : KappaPathLinearCandidate R_idx J} :
    IsOptimalRepairedKappaPathLinearLog SF ε kStar reqVotes k μ candStar ↔
      IsRepairedKappaPathLinearFeasible SF ε kStar reqVotes k μ candStar ∧
        HasPosKappaLinearFactors k candStar ∧
        ∀ cand, IsRepairedKappaPathLinearFeasible SF ε kStar reqVotes k μ cand →
          HasPosKappaLinearFactors k cand →
            kappaPathLogObj k cand ≤ kappaPathLogObj k candStar := by rfl

end KappaPathFullModels

end Papers.arxiv_2412_03722
