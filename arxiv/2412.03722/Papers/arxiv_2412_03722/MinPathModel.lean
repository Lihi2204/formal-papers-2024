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
public import Papers.arxiv_2412_03722.DistanceRouting
public import Papers.arxiv_2412_03722.MaxPathModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worst-Case (`Min-path`) Feature Shift Model: Linearization, Dominance, and Firefighter Optimality

This module establishes the objective equivalences, exact auxiliary-variable linearization,
`Max-path` dominance bounds, and Firefighter Academy global worst-case optimality for the
`Min-path` robust feature shift model under standard Lean axioms (`arXiv:2412.03722v1`):
- Multiplicative and logarithmic objective and optimizer equivalences for both nonlinear and
  linearized `Min-path` formulations (under literal and repaired $\theta$-bounds).
- Exact auxiliary-variable linearization via `MaxPathCandidate.toMinPathCandidate`, proving that
  nonlinear and linearized `Min-path` share identical optimal values and corresponding optimizers.
- Per-tree and ensemble-wide dominance `minPathNonlinearProbObj ≤ maxPathProbObj`.
- Global `Min-path` optimality on `firefighterForest` (`firefighterMinPathCandidate`), proving
  that investing one unit of effort in aerobic capacity attains worst-case probability $8 / 25$,
  plus non-essential tree tightening (`y_eq_one_of_isOptimalRepairedMinPathProb_nonEssential`).

## Main declarations

- `Papers.arxiv_2412_03722.MaxPathCandidate.toMinPathCandidate`,
  `Papers.arxiv_2412_03722.isOptimalMinPathNonlinearProb_iff_toMinPathCandidate`,
  `Papers.arxiv_2412_03722.isOptimalRepairedMinPathNonlinearProb_iff_toMinPathCandidate`,
  `Papers.arxiv_2412_03722.isOptimalMinPathNonlinearLog_iff_toMinPathCandidate`,
  `Papers.arxiv_2412_03722.isOptimalRepairedMinPathNonlinearLog_iff_toMinPathCandidate`.
- `Papers.arxiv_2412_03722.minPathLeafMin_le_maxPathTreeFactor`,
  `Papers.arxiv_2412_03722.minPathNonlinearProbObj_le_maxPathProbObj`,
  `Papers.arxiv_2412_03722.MinPathCandidate.setNonEssentialUnit`,
  `Papers.arxiv_2412_03722.y_eq_one_of_isOptimalRepairedMinPathProb_nonEssential`,
  `Papers.arxiv_2412_03722.y_eq_one_of_isOptimalRepairedMinPathLog_nonEssential`.
- `Papers.arxiv_2412_03722.firefighterOptimalCandidate_isOptimalMaxPathLog`,
  `Papers.arxiv_2412_03722.firefighterMinPathCandidate`,
  `Papers.arxiv_2412_03722.firefighterMinPathCandidate_isOptimalMinPathProb`,
  `Papers.arxiv_2412_03722.firefighterMinPathCandidate_isOptimalMinPathLog`.

## Source correspondence

Corresponds to `fs_arxiv.tex` (`arXiv:2412.03722v1`):
- Section 2.2, `\label{fig:1}` (`fs_arxiv.tex:253-283`):
  `firefighterOptimalCandidate_isOptimalMaxPathLog`, `firefighterMinPathCandidate`,
  `firefighterMinPathCandidate_isOptimalMinPathProb`,
  `firefighterMinPathCandidate_isOptimalMinPathLog`.
- Section 3.2 (`fs_arxiv.tex:378-412`, `Min-path`):
  `minPathNonlinearLogObj_eq_log_minPathNonlinearProbObj`,
  `minPathLogObj_eq_log_minPathProbObj`, `y_le_minPathLeafMin_of_aux`,
  `MaxPathCandidate.toMinPathCandidate`, `isOptimalMinPathNonlinearProb_iff_toMinPathCandidate`,
  `isOptimalRepairedMinPathNonlinearProb_iff_toMinPathCandidate`,
  `isOptimalMinPathNonlinearLog_iff_toMinPathCandidate`,
  `isOptimalRepairedMinPathNonlinearLog_iff_toMinPathCandidate`,
  `minPathLeafMin_le_maxPathTreeFactor`, `minPathNonlinearProbObj_le_maxPathProbObj`,
  `MinPathCandidate.setNonEssentialUnit`, `isRepairedMinPathFeasible_setNonEssentialUnit`,
  `y_eq_one_of_isOptimalRepairedMinPathProb_nonEssential`,
  `y_eq_one_of_isOptimalRepairedMinPathLog_nonEssential`.

## Formalization Notes

In `arXiv:2412.03722v1` Section 3.2 (`fs_arxiv.tex:411`), attaining $y^r = 1$ on non-essential
unfavorable trees requires `IsRepairedThetaBoundFeasible`; all linearization equivalences are
proved for both literal and repaired feasibility predicates, and
`y_eq_one_of_isOptimalRepairedMinPathProb_nonEssential` proves $y^r = 1$ on every non-essential
tree under `IsRepairedThetaBoundFeasible`.
-/

public section

namespace Papers.arxiv_2412_03722

open BinaryDecisionTree

section MinPathLogEquivalence

variable {R_idx J K : Type*} [Fintype R_idx]

/-- Under `HasPosMinPathLeafMin`, `minPathNonlinearProbObj` is strictly positive. -/
lemma minPathNonlinearProbObj_pos {SF : StochasticForest R_idx J K}
    {cand : MaxPathCandidate R_idx J} (hpos : HasPosMinPathLeafMin SF cand) :
    0 < minPathNonlinearProbObj SF cand := by
  rw [minPathNonlinearProbObj_apply]
  exact Finset.prod_pos fun r _ ↦ hasPosMinPathLeafMin_iff.mp hpos r

/-- On positive leaf minima, `minPathNonlinearLogObj` equals $\log$ of
`minPathNonlinearProbObj`. -/
theorem minPathNonlinearLogObj_eq_log_minPathNonlinearProbObj {SF : StochasticForest R_idx J K}
    {cand : MaxPathCandidate R_idx J} (hpos : HasPosMinPathLeafMin SF cand) :
    minPathNonlinearLogObj SF cand = Real.log (minPathNonlinearProbObj SF cand) := by
  rw [minPathNonlinearLogObj_apply, minPathNonlinearProbObj_apply,
    Real.log_prod fun r _ ↦ (hasPosMinPathLeafMin_iff.mp hpos r).ne']

/-- Non-strict order equivalence for nonlinear `Min-path` log and product objectives. -/
theorem minPathNonlinearLogObj_le_iff {SF : StochasticForest R_idx J K}
    {c₁ c₂ : MaxPathCandidate R_idx J} (h₁ : HasPosMinPathLeafMin SF c₁)
    (h₂ : HasPosMinPathLeafMin SF c₂) :
    minPathNonlinearLogObj SF c₁ ≤ minPathNonlinearLogObj SF c₂ ↔
      minPathNonlinearProbObj SF c₁ ≤ minPathNonlinearProbObj SF c₂ := by
  rw [minPathNonlinearLogObj_eq_log_minPathNonlinearProbObj h₁,
    minPathNonlinearLogObj_eq_log_minPathNonlinearProbObj h₂,
    Real.log_le_log_iff (minPathNonlinearProbObj_pos h₁) (minPathNonlinearProbObj_pos h₂)]

/-- Strict order equivalence for nonlinear `Min-path` log and product objectives. -/
theorem minPathNonlinearLogObj_lt_iff {SF : StochasticForest R_idx J K}
    {c₁ c₂ : MaxPathCandidate R_idx J} (h₁ : HasPosMinPathLeafMin SF c₁)
    (h₂ : HasPosMinPathLeafMin SF c₂) :
    minPathNonlinearLogObj SF c₁ < minPathNonlinearLogObj SF c₂ ↔
      minPathNonlinearProbObj SF c₁ < minPathNonlinearProbObj SF c₂ := by
  rw [minPathNonlinearLogObj_eq_log_minPathNonlinearProbObj h₁,
    minPathNonlinearLogObj_eq_log_minPathNonlinearProbObj h₂,
    Real.log_lt_log_iff (minPathNonlinearProbObj_pos h₁) (minPathNonlinearProbObj_pos h₂)]

/-- Under `HasPosMinPathFactors`, `minPathProbObj` is strictly positive. -/
lemma minPathProbObj_pos {cand : MinPathCandidate R_idx J} (hpos : HasPosMinPathFactors cand) :
    0 < minPathProbObj cand := by
  rw [minPathProbObj_apply]; exact Finset.prod_pos fun r _ ↦ hasPosMinPathFactors_iff.mp hpos r

/-- On positive $y^r$ factors, `minPathLogObj` equals $\log$ of `minPathProbObj`. -/
theorem minPathLogObj_eq_log_minPathProbObj {cand : MinPathCandidate R_idx J}
    (hpos : HasPosMinPathFactors cand) : minPathLogObj cand = Real.log (minPathProbObj cand) := by
  rw [minPathLogObj_apply, minPathProbObj_apply,
    Real.log_prod fun r _ ↦ (hasPosMinPathFactors_iff.mp hpos r).ne']

/-- Non-strict order equivalence for linearized `Min-path` log and product objectives. -/
theorem minPathLogObj_le_iff {c₁ c₂ : MinPathCandidate R_idx J}
    (h₁ : HasPosMinPathFactors c₁) (h₂ : HasPosMinPathFactors c₂) :
    minPathLogObj c₁ ≤ minPathLogObj c₂ ↔ minPathProbObj c₁ ≤ minPathProbObj c₂ := by
  rw [minPathLogObj_eq_log_minPathProbObj h₁, minPathLogObj_eq_log_minPathProbObj h₂,
    Real.log_le_log_iff (minPathProbObj_pos h₁) (minPathProbObj_pos h₂)]

/-- Strict order equivalence for linearized `Min-path` log and product objectives. -/
theorem minPathLogObj_lt_iff {c₁ c₂ : MinPathCandidate R_idx J}
    (h₁ : HasPosMinPathFactors c₁) (h₂ : HasPosMinPathFactors c₂) :
    minPathLogObj c₁ < minPathLogObj c₂ ↔ minPathProbObj c₁ < minPathProbObj c₂ := by
  rw [minPathLogObj_eq_log_minPathProbObj h₁, minPathLogObj_eq_log_minPathProbObj h₂,
    Real.log_lt_log_iff (minPathProbObj_pos h₁) (minPathProbObj_pos h₂)]

end MinPathLogEquivalence

namespace MaxPathCandidate

variable {R_idx J K : Type*}

/-- Tightening conversion setting both $\theta_l^r$ and $y^r$ to `minPathLeafMin`. -/
def toMinPathCandidate (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) : MinPathCandidate R_idx J where
  base := { x := base.x, z := base.z, beta := base.beta, gamma := base.gamma
            theta := fun r _ ↦ minPathLeafMin SF base r }
  y := fun r ↦ minPathLeafMin SF base r
lemma toMinPathCandidate_def (SF : StochasticForest R_idx J K) (base : MaxPathCandidate R_idx J) :
    base.toMinPathCandidate SF =
      { base := { x := base.x, z := base.z, beta := base.beta, gamma := base.gamma
                  theta := fun r _ ↦ minPathLeafMin SF base r }
        y := fun r ↦ minPathLeafMin SF base r } := by rfl
@[simp, grind =] lemma toMinPathCandidate_y (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) (r : R_idx) :
    (base.toMinPathCandidate SF).y r = minPathLeafMin SF base r := by rfl
@[simp, grind =] lemma toMinPathCandidate_base_x (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) : (base.toMinPathCandidate SF).base.x = base.x := by rfl
@[simp, grind =] lemma toMinPathCandidate_base_z (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) : (base.toMinPathCandidate SF).base.z = base.z := by rfl
@[simp, grind =] lemma toMinPathCandidate_base_beta (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) :
    (base.toMinPathCandidate SF).base.beta = base.beta := by rfl
@[simp, grind =] lemma toMinPathCandidate_base_gamma (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) :
    (base.toMinPathCandidate SF).base.gamma = base.gamma := by rfl
@[simp, grind =] lemma toMinPathCandidate_base_theta (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) (r : R_idx) (l : ℕ) :
    (base.toMinPathCandidate SF).base.theta r l = minPathLeafMin SF base r := by rfl
@[simp, grind =] lemma toMinPathCandidate_toDistanceCandidate (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) :
    (base.toMinPathCandidate SF).base.toDistanceCandidate = base.toDistanceCandidate := by
  ext <;> simp

end MaxPathCandidate

section MinPathBoundsAndDominance

variable {R_idx J K : Type*}

/-- Under `IsMinPathAuxFeasible`, each $y^r$ is bounded above by `minPathLeafMin`. -/
theorem y_le_minPathLeafMin_of_aux {SF : StochasticForest R_idx J K}
    {cand : MinPathCandidate R_idx J} (haux : IsMinPathAuxFeasible SF cand) (r : R_idx) :
    cand.y r ≤ minPathLeafMin SF cand.base r :=
  le_minPathLeafMin_iff.mpr ((isMinPathAuxFeasible_iff.mp haux).2.1 r)

/-- Under `IsMinPathAuxFeasible`, `minPathProbObj` is at most `minPathNonlinearProbObj`. -/
theorem minPathProbObj_le_minPathNonlinearProbObj [Fintype R_idx]
    {SF : StochasticForest R_idx J K} {cand : MinPathCandidate R_idx J}
    (haux : IsMinPathAuxFeasible SF cand) :
    minPathProbObj cand ≤ minPathNonlinearProbObj SF cand.base := by
  rw [minPathProbObj_apply, minPathNonlinearProbObj_apply]
  refine Finset.prod_le_prod₀ (fun r _ ↦ ?_) (fun r _ ↦ y_le_minPathLeafMin_of_aux haux r)
  exact (isUnitIntervalVal_iff.mp ((isMinPathAuxFeasible_iff.mp haux).1 r)).1

/-- Under `IsMinPathAuxFeasible` and `HasPosMinPathFactors`, `cand.base` has positive leaf minima
and `minPathLogObj` is bounded above by `minPathNonlinearLogObj`. -/
theorem minPathLogObj_le_minPathNonlinearLogObj [Fintype R_idx]
    {SF : StochasticForest R_idx J K} {cand : MinPathCandidate R_idx J}
    (haux : IsMinPathAuxFeasible SF cand) (hpos : HasPosMinPathFactors cand) :
    HasPosMinPathLeafMin SF cand.base ∧
      minPathLogObj cand ≤ minPathNonlinearLogObj SF cand.base := by
  have hposB : HasPosMinPathLeafMin SF cand.base := hasPosMinPathLeafMin_iff.mpr fun r ↦
    (hasPosMinPathFactors_iff.mp hpos r).trans_le (y_le_minPathLeafMin_of_aux haux r)
  refine ⟨hposB, ?_⟩
  rw [minPathLogObj_apply, minPathNonlinearLogObj_apply]
  exact Finset.sum_le_sum fun r _ ↦
    Real.log_le_log (hasPosMinPathFactors_iff.mp hpos r) (y_le_minPathLeafMin_of_aux haux r)

private lemma isUnitIntervalVal_minPathLeafMin {SF : StochasticForest R_idx J K}
    {base : MaxPathCandidate R_idx J}
    (hunit : ∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, IsUnitIntervalVal (base.theta r l))
    (r : R_idx) : IsUnitIntervalVal (minPathLeafMin SF base r) := by
  rw [isUnitIntervalVal_iff]
  obtain ⟨l₀, hl₀⟩ := leafNodes_nonempty (SF.forest.tree r).depth
  exact ⟨le_minPathLeafMin_iff.mpr fun l hl ↦ (isUnitIntervalVal_iff.mp (hunit r l hl)).1,
    (minPathLeafMin_le SF base r hl₀).trans (isUnitIntervalVal_iff.mp (hunit r l₀ hl₀)).2⟩

private lemma isMinPathAuxFeasible_toMinPathCandidate {SF : StochasticForest R_idx J K}
    {base : MaxPathCandidate R_idx J}
    (hsimp : IsLeafSimplexFeasible SF.forest base.toDistanceCandidate)
    (hunit : ∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, IsUnitIntervalVal (base.theta r l)) :
    IsMinPathAuxFeasible SF (base.toMinPathCandidate SF) := by
  rw [isMinPathAuxFeasible_iff]
  refine ⟨fun r ↦ by simpa using isUnitIntervalVal_minPathLeafMin hunit r,
    fun _ _ _ ↦ by simp, fun r l hl ↦ ?_⟩
  simp only [MaxPathCandidate.toMinPathCandidate_base_theta,
    MaxPathCandidate.toMinPathCandidate_base_z, MaxPathCandidate.toMinPathCandidate_y]
  have hb := (isLeafSimplexFeasible_iff.mp hsimp).2 r l hl
  simp only [MaxPathCandidate.toDistanceCandidate_z] at hb
  linarith [(isUnitIntervalVal_iff.mp hb.isUnitIntervalVal).2]

/-- `toMinPathCandidate` preserves the multiplicative `Min-path` objective. -/
@[simp] theorem minPathProbObj_toMinPathCandidate [Fintype R_idx]
    (SF : StochasticForest R_idx J K) (base : MaxPathCandidate R_idx J) :
    minPathProbObj (base.toMinPathCandidate SF) = minPathNonlinearProbObj SF base := by
  simp [minPathProbObj_apply, minPathNonlinearProbObj_apply]

/-- `toMinPathCandidate` preserves the logarithmic `Min-path` objective. -/
@[simp] theorem minPathLogObj_toMinPathCandidate [Fintype R_idx]
    (SF : StochasticForest R_idx J K) (base : MaxPathCandidate R_idx J) :
    minPathLogObj (base.toMinPathCandidate SF) = minPathNonlinearLogObj SF base := by
  simp [minPathLogObj_apply, minPathNonlinearLogObj_apply]

/-- `toMinPathCandidate` preserves positivity of `Min-path` factors. -/
theorem hasPosMinPathFactors_toMinPathCandidate (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) :
    HasPosMinPathFactors (base.toMinPathCandidate SF) ↔ HasPosMinPathLeafMin SF base := by
  simp [hasPosMinPathFactors_iff, hasPosMinPathLeafMin_iff]

/-- Under leaf-simplex feasibility, `minPathLeafMin` is bounded above by `maxPathTreeFactor`. -/
theorem minPathLeafMin_le_maxPathTreeFactor {SF : StochasticForest R_idx J K}
    {cand : MaxPathCandidate R_idx J}
    (hsimp : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate) (r : R_idx) :
    minPathLeafMin SF cand r ≤ maxPathTreeFactor SF cand r := by
  rcases isLeafSimplexFeasible_iff.mp hsimp with ⟨hsum, hbin⟩
  simp only [MaxPathCandidate.toDistanceCandidate_z] at hsum hbin
  rw [maxPathTreeFactor_apply]
  calc
    minPathLeafMin SF cand r =
        (∑ l ∈ leafNodes (SF.forest.tree r).depth, cand.z r l) * minPathLeafMin SF cand r := by
      simp [hsum r]
    _ = ∑ l ∈ leafNodes (SF.forest.tree r).depth, cand.z r l * minPathLeafMin SF cand r :=
      Finset.sum_mul _ _ _
    _ ≤ ∑ l ∈ leafNodes (SF.forest.tree r).depth, cand.z r l * cand.theta r l :=
      Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left (minPathLeafMin_le SF cand r hl)
        (isUnitIntervalVal_iff.mp (hbin r l hl).isUnitIntervalVal).1

/-- Under leaf-simplex feasibility and $\theta_l^r \ge 0$, `Min-path` is bounded by `Max-path`. -/
theorem minPathNonlinearProbObj_le_maxPathProbObj [Fintype R_idx]
    {SF : StochasticForest R_idx J K} {cand : MaxPathCandidate R_idx J}
    (hsimp : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate)
    (hnonneg : ∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, 0 ≤ cand.theta r l) :
    minPathNonlinearProbObj SF cand ≤ maxPathProbObj SF cand := by
  rw [minPathNonlinearProbObj_apply, maxPathProbObj_apply]
  exact Finset.prod_le_prod₀ (fun r _ ↦ le_minPathLeafMin_iff.mpr (hnonneg r))
    fun r _ ↦ minPathLeafMin_le_maxPathTreeFactor hsimp r

end MinPathBoundsAndDominance

section MinPathFullEquivalence

variable {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J] [DecidableEq K]

private lemma toMinPath_shared_constraints {SF : StochasticForest R_idx J K} {ε : ℝ} {kStar : K}
    {base : MaxPathCandidate R_idx J}
    (h : IsDistanceFSFeasible SF.forest ε kStar base.toDistanceCandidate ∧
      IsEffortSimplexFeasible SF base ∧ IsEffortConsistent SF base ∧
      IsEffortBudgetFeasible SF base ∧ IsNonEssentialVoteFeasible SF kStar base) :
    IsDistanceFSFeasible SF.forest ε kStar (base.toMinPathCandidate SF).base.toDistanceCandidate ∧
      IsEffortSimplexFeasible SF (base.toMinPathCandidate SF).base ∧
      IsEffortConsistent SF (base.toMinPathCandidate SF).base ∧
      IsEffortBudgetFeasible SF (base.toMinPathCandidate SF).base ∧
      IsNonEssentialVoteFeasible SF kStar (base.toMinPathCandidate SF).base := by
  rcases h with ⟨hdist, heff, hcons, hbud, hvote⟩
  exact ⟨by simpa using hdist, by simpa [isEffortSimplexFeasible_iff] using heff,
    by simpa [isEffortConsistent_iff] using hcons,
    by simpa [isEffortBudgetFeasible_iff] using hbud,
    by simpa [isNonEssentialVoteFeasible_iff] using hvote⟩

/-- `toMinPathCandidate` maps literal `Max-path` feasibility to literal `Min-path` feasibility. -/
theorem isLiteralMinPathFeasible_toMinPathCandidate {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {base : MaxPathCandidate R_idx J} (h : IsLiteralMaxPathFeasible SF ε kStar base) :
    IsLiteralMinPathFeasible SF ε kStar (base.toMinPathCandidate SF) := by
  rcases isLiteralMaxPathFeasible_iff.mp h with ⟨hdist, heff, hcons, hbud, hvote, hcnt, htheta⟩
  rcases isThetaBoundFeasible_iff.mp htheta with ⟨ht1, ht2⟩
  rcases toMinPath_shared_constraints ⟨hdist, heff, hcons, hbud, hvote⟩ with ⟨h1, h2, h3, h4, h5⟩
  rw [isLiteralMinPathFeasible_iff, isLiteralMaxPathFeasible_iff, isThetaBoundFeasible_iff]
  exact ⟨⟨h1, h2, h3, h4, h5, by simpa [isLiteralNonEssentialCountFeasible_iff] using hcnt,
    fun r l hl ↦ by simpa using (minPathLeafMin_le SF base r hl).trans (ht1 r l hl),
    fun r _ _ ↦ by simpa using isUnitIntervalVal_minPathLeafMin ht2 r⟩,
    isMinPathAuxFeasible_toMinPathCandidate (isDistanceFSFeasible_iff.mp hdist).2.2.1 ht2⟩

/-- `toMinPathCandidate` maps `Max-path` feasibility to linearized `Min-path` feasibility. -/
theorem isMinPathFeasible_toMinPathCandidate {SF : StochasticForest R_idx J K} {ε : ℝ} {kStar : K}
    {reqVotes : ℕ} {base : MaxPathCandidate R_idx J}
    (h : IsMaxPathFeasible SF ε kStar reqVotes base) :
    IsMinPathFeasible SF ε kStar reqVotes (base.toMinPathCandidate SF) := by
  rcases isMaxPathFeasible_iff.mp h with ⟨hdist, heff, hcons, hbud, hvote, hcnt, htheta⟩
  rcases isThetaBoundFeasible_iff.mp htheta with ⟨ht1, ht2⟩
  rcases toMinPath_shared_constraints ⟨hdist, heff, hcons, hbud, hvote⟩ with ⟨h1, h2, h3, h4, h5⟩
  rw [isMinPathFeasible_iff, isMaxPathFeasible_iff, isThetaBoundFeasible_iff]
  exact ⟨⟨h1, h2, h3, h4, h5, by simpa [isNonEssentialCountFeasible_iff] using hcnt,
    fun r l hl ↦ by simpa using (minPathLeafMin_le SF base r hl).trans (ht1 r l hl),
    fun r _ _ ↦ by simpa using isUnitIntervalVal_minPathLeafMin ht2 r⟩,
    isMinPathAuxFeasible_toMinPathCandidate (isDistanceFSFeasible_iff.mp hdist).2.2.1 ht2⟩

/-- `toMinPathCandidate` maps repaired `Max-path` feasibility to repaired `Min-path`
feasibility. -/
theorem isRepairedMinPathFeasible_toMinPathCandidate {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {base : MaxPathCandidate R_idx J}
    (h : IsRepairedMaxPathFeasible SF ε kStar reqVotes base) :
    IsRepairedMinPathFeasible SF ε kStar reqVotes (base.toMinPathCandidate SF) := by
  rcases isRepairedMaxPathFeasible_iff.mp h with ⟨hdist, heff, hcons, hbud, hvote, hcnt, htheta⟩
  rcases isRepairedThetaBoundFeasible_iff.mp htheta with ⟨ht1, ht2⟩
  rcases toMinPath_shared_constraints ⟨hdist, heff, hcons, hbud, hvote⟩ with ⟨h1, h2, h3, h4, h5⟩
  rw [isRepairedMinPathFeasible_iff, isRepairedMaxPathFeasible_iff,
    isRepairedThetaBoundFeasible_iff]
  exact ⟨⟨h1, h2, h3, h4, h5, by simpa [isNonEssentialCountFeasible_iff] using hcnt,
    fun r l hl ↦ by simpa using (minPathLeafMin_le SF base r hl).trans (ht1 r l hl),
    fun r _ _ ↦ by simpa using isUnitIntervalVal_minPathLeafMin ht2 r⟩,
    isMinPathAuxFeasible_toMinPathCandidate (isDistanceFSFeasible_iff.mp hdist).2.2.1 ht2⟩

/-- Every nonlinear `Min-path` optimizer maps via `toMinPathCandidate` to a linearized
optimizer. -/
theorem IsOptimalMinPathNonlinearProb.toMinPathCandidate {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {base : MaxPathCandidate R_idx J}
    (hopt : IsOptimalMinPathNonlinearProb SF ε kStar reqVotes base) :
    IsOptimalMinPathProb SF ε kStar reqVotes (base.toMinPathCandidate SF) := by
  rw [isOptimalMinPathNonlinearProb_iff] at hopt
  refine isOptimalMinPathProb_iff.mpr ⟨isMinPathFeasible_toMinPathCandidate hopt.1, fun c hc ↦ ?_⟩
  rw [isMinPathFeasible_iff] at hc; rw [minPathProbObj_toMinPathCandidate]
  exact (minPathProbObj_le_minPathNonlinearProbObj hc.2).trans (hopt.2 c.base hc.1)

/-- Projecting any linearized `Min-path` optimizer to `cand.base` yields a nonlinear optimizer
with equal objective value. -/
theorem IsOptimalMinPathProb.base_optimal {SF : StochasticForest R_idx J K} {ε : ℝ} {kStar : K}
    {reqVotes : ℕ} {cand : MinPathCandidate R_idx J}
    (hopt : IsOptimalMinPathProb SF ε kStar reqVotes cand) :
    IsOptimalMinPathNonlinearProb SF ε kStar reqVotes cand.base ∧
      minPathProbObj cand = minPathNonlinearProbObj SF cand.base := by
  rw [isOptimalMinPathProb_iff] at hopt
  have hfeas := isMinPathFeasible_iff.mp hopt.1
  have hle := minPathProbObj_le_minPathNonlinearProbObj hfeas.2
  have hge : minPathNonlinearProbObj SF cand.base ≤ minPathProbObj cand := by
    rw [← minPathProbObj_toMinPathCandidate]
    exact hopt.2 (cand.base.toMinPathCandidate SF) (isMinPathFeasible_toMinPathCandidate hfeas.1)
  refine ⟨isOptimalMinPathNonlinearProb_iff.mpr ⟨hfeas.1, fun b hb ↦ ?_⟩, le_antisymm hle hge⟩
  have hb' := hopt.2 (b.toMinPathCandidate SF) (isMinPathFeasible_toMinPathCandidate hb)
  rw [minPathProbObj_toMinPathCandidate] at hb'; exact hb'.trans hle

/-- Optimizer equivalence between nonlinear and linearized `Min-path` on feasible `base`. -/
theorem isOptimalMinPathNonlinearProb_iff_toMinPathCandidate {SF : StochasticForest R_idx J K}
    {ε : ℝ} {kStar : K} {reqVotes : ℕ} {base : MaxPathCandidate R_idx J}
    (hbase : IsMaxPathFeasible SF ε kStar reqVotes base) :
    IsOptimalMinPathNonlinearProb SF ε kStar reqVotes base ↔
      IsOptimalMinPathProb SF ε kStar reqVotes (base.toMinPathCandidate SF) := by
  refine ⟨IsOptimalMinPathNonlinearProb.toMinPathCandidate, fun hopt ↦ ?_⟩
  rw [isOptimalMinPathProb_iff] at hopt
  refine isOptimalMinPathNonlinearProb_iff.mpr ⟨hbase, fun cand hcand ↦ ?_⟩
  simpa [minPathProbObj_toMinPathCandidate] using
    hopt.2 (cand.toMinPathCandidate SF) (isMinPathFeasible_toMinPathCandidate hcand)

/-- Optimizer equivalence between repaired nonlinear and linearized `Min-path` probability
models. -/
theorem isOptimalRepairedMinPathNonlinearProb_iff_toMinPathCandidate
    {SF : StochasticForest R_idx J K} {ε : ℝ} {kStar : K} {reqVotes : ℕ}
    {base : MaxPathCandidate R_idx J}
    (hbase : IsRepairedMaxPathFeasible SF ε kStar reqVotes base) :
    IsOptimalRepairedMinPathNonlinearProb SF ε kStar reqVotes base ↔
      IsOptimalRepairedMinPathProb SF ε kStar reqVotes (base.toMinPathCandidate SF) := by
  rw [isOptimalRepairedMinPathNonlinearProb_iff, isOptimalRepairedMinPathProb_iff]
  refine ⟨fun ⟨_, hopt⟩ ↦ ⟨isRepairedMinPathFeasible_toMinPathCandidate hbase, fun c hc ↦ ?_⟩,
    fun ⟨_, hopt⟩ ↦ ⟨hbase, fun c hc ↦ ?_⟩⟩
  · rw [isRepairedMinPathFeasible_iff] at hc; rw [minPathProbObj_toMinPathCandidate]
    exact (minPathProbObj_le_minPathNonlinearProbObj hc.2).trans (hopt c.base hc.1)
  · simpa [minPathProbObj_toMinPathCandidate] using
      hopt (c.toMinPathCandidate SF) (isRepairedMinPathFeasible_toMinPathCandidate hc)

/-- Optimizer equivalence between nonlinear and linearized `Min-path` logarithmic models. -/
theorem isOptimalMinPathNonlinearLog_iff_toMinPathCandidate {SF : StochasticForest R_idx J K}
    {ε : ℝ} {kStar : K} {reqVotes : ℕ} {base : MaxPathCandidate R_idx J}
    (hbase : IsMaxPathFeasible SF ε kStar reqVotes base) (hpos : HasPosMinPathLeafMin SF base) :
    IsOptimalMinPathNonlinearLog SF ε kStar reqVotes base ↔
      IsOptimalMinPathLog SF ε kStar reqVotes (base.toMinPathCandidate SF) := by
  rw [isOptimalMinPathNonlinearLog_iff, isOptimalMinPathLog_iff]
  have hposL := (hasPosMinPathFactors_toMinPathCandidate SF base).mpr hpos
  refine ⟨fun ⟨_, _, hopt⟩ ↦ ⟨isMinPathFeasible_toMinPathCandidate hbase, hposL,
      fun c hc hpc ↦ ?_⟩,
    fun ⟨_, _, hopt⟩ ↦ ⟨hbase, hpos, fun c hc hpc ↦ ?_⟩⟩
  · obtain ⟨hpcB, hle⟩ := minPathLogObj_le_minPathNonlinearLogObj (isMinPathFeasible_iff.mp hc).2
      hpc
    rw [minPathLogObj_toMinPathCandidate]
    exact hle.trans (hopt c.base (isMinPathFeasible_iff.mp hc).1 hpcB)
  · simpa [minPathLogObj_toMinPathCandidate] using hopt (c.toMinPathCandidate SF)
      (isMinPathFeasible_toMinPathCandidate hc)
      ((hasPosMinPathFactors_toMinPathCandidate SF c).mpr hpc)

/-- Optimizer equivalence between repaired nonlinear and linearized `Min-path` logarithmic
models. -/
theorem isOptimalRepairedMinPathNonlinearLog_iff_toMinPathCandidate
    {SF : StochasticForest R_idx J K} {ε : ℝ} {kStar : K} {reqVotes : ℕ}
    {base : MaxPathCandidate R_idx J}
    (hbase : IsRepairedMaxPathFeasible SF ε kStar reqVotes base)
    (hpos : HasPosMinPathLeafMin SF base) :
    IsOptimalRepairedMinPathNonlinearLog SF ε kStar reqVotes base ↔
      IsOptimalRepairedMinPathLog SF ε kStar reqVotes (base.toMinPathCandidate SF) := by
  rw [isOptimalRepairedMinPathNonlinearLog_iff, isOptimalRepairedMinPathLog_iff]
  have hposL := (hasPosMinPathFactors_toMinPathCandidate SF base).mpr hpos
  refine ⟨fun ⟨_, _, hopt⟩ ↦ ⟨isRepairedMinPathFeasible_toMinPathCandidate hbase, hposL,
      fun c hc hpc ↦ ?_⟩,
    fun ⟨_, _, hopt⟩ ↦ ⟨hbase, hpos, fun c hc hpc ↦ ?_⟩⟩
  · obtain ⟨hpcB, hle⟩ := minPathLogObj_le_minPathNonlinearLogObj
      (isRepairedMinPathFeasible_iff.mp hc).2 hpc
    rw [minPathLogObj_toMinPathCandidate]
    exact hle.trans (hopt c.base (isRepairedMinPathFeasible_iff.mp hc).1 hpcB)
  · simpa [minPathLogObj_toMinPathCandidate] using hopt (c.toMinPathCandidate SF)
      (isRepairedMinPathFeasible_toMinPathCandidate hc)
      ((hasPosMinPathFactors_toMinPathCandidate SF c).mpr hpc)

/-- Equivalence of linearized `Min-path` logarithmic and multiplicative optimality on positive
factors. -/
theorem isOptimalMinPathLog_iff_isOptimalMinPathProb {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MinPathCandidate R_idx J} :
    IsOptimalMinPathLog SF ε kStar reqVotes candStar ↔
      IsOptimalMinPathProb SF ε kStar reqVotes candStar ∧ HasPosMinPathFactors candStar := by
  rw [isOptimalMinPathLog_iff, isOptimalMinPathProb_iff]
  refine ⟨fun ⟨hfS, hpS, hmax⟩ ↦ ⟨⟨hfS, fun c hf ↦ ?_⟩, hpS⟩,
    fun ⟨⟨hfS, hmax⟩, hpS⟩ ↦
      ⟨hfS, hpS, fun c hf hp ↦ (minPathLogObj_le_iff hp hpS).mpr (hmax c hf)⟩⟩
  by_cases hpc : HasPosMinPathFactors c
  · exact (minPathLogObj_le_iff hpc hpS).mp (hmax c hf hpc)
  · rw [hasPosMinPathFactors_iff] at hpc; push Not at hpc; obtain ⟨r, hr⟩ := hpc
    have hy0 : c.y r = 0 := le_antisymm hr
      (isUnitIntervalVal_iff.mp ((isMinPathAuxFeasible_iff.mp (isMinPathFeasible_iff.mp hf).2).1
        r)).1
    rw [minPathProbObj_apply, Finset.prod_eq_zero (Finset.mem_univ r) hy0]
    exact (minPathProbObj_pos hpS).le

/-- Equivalence of repaired linearized `Min-path` logarithmic and multiplicative optimality. -/
theorem isOptimalRepairedMinPathLog_iff_isOptimalRepairedMinPathProb
    {SF : StochasticForest R_idx J K} {ε : ℝ} {kStar : K} {reqVotes : ℕ}
    {candStar : MinPathCandidate R_idx J} :
    IsOptimalRepairedMinPathLog SF ε kStar reqVotes candStar ↔
      IsOptimalRepairedMinPathProb SF ε kStar reqVotes candStar ∧
        HasPosMinPathFactors candStar := by
  rw [isOptimalRepairedMinPathLog_iff, isOptimalRepairedMinPathProb_iff]
  refine ⟨fun ⟨hfS, hpS, hmax⟩ ↦ ⟨⟨hfS, fun c hf ↦ ?_⟩, hpS⟩,
    fun ⟨⟨hfS, hmax⟩, hpS⟩ ↦
      ⟨hfS, hpS, fun c hf hp ↦ (minPathLogObj_le_iff hp hpS).mpr (hmax c hf)⟩⟩
  by_cases hpc : HasPosMinPathFactors c
  · exact (minPathLogObj_le_iff hpc hpS).mp (hmax c hf hpc)
  · rw [hasPosMinPathFactors_iff] at hpc; push Not at hpc; obtain ⟨r, hr⟩ := hpc
    have hy0 : c.y r = 0 := le_antisymm hr
      (isUnitIntervalVal_iff.mp
        ((isMinPathAuxFeasible_iff.mp (isRepairedMinPathFeasible_iff.mp hf).2).1 r)).1
    rw [minPathProbObj_apply, Finset.prod_eq_zero (Finset.mem_univ r) hy0]
    exact (minPathProbObj_pos hpS).le

end MinPathFullEquivalence

section NonEssentialMinPath

/-- Update a `MinPathCandidate` on tree $r$ by setting $\theta_l^r := 1$ and $y^r := 1$. -/
def MinPathCandidate.setNonEssentialUnit {R_idx J : Type*} [DecidableEq R_idx]
    (cand : MinPathCandidate R_idx J) (r : R_idx) : MinPathCandidate R_idx J where
  base := { cand.base with theta := fun r' l ↦ if r' = r then 1 else cand.base.theta r' l }
  y := fun r' ↦ if r' = r then 1 else cand.y r'

lemma MinPathCandidate.setNonEssentialUnit_def {R_idx J : Type*} [DecidableEq R_idx]
    (cand : MinPathCandidate R_idx J) (r : R_idx) : cand.setNonEssentialUnit r =
      { base := { cand.base with theta := fun r' l ↦ if r' = r then 1 else cand.base.theta r' l }
        y := fun r' ↦ if r' = r then 1 else cand.y r' } := by rfl

@[simp, grind =] lemma MinPathCandidate.setNonEssentialUnit_y {R_idx J : Type*} [DecidableEq R_idx]
    (cand : MinPathCandidate R_idx J) (r r' : R_idx) :
    (cand.setNonEssentialUnit r).y r' = if r' = r then 1 else cand.y r' := by rfl

/-- On any non-essential tree ($\gamma^r = 1$ or `favorableTreeVote = 0`), setting $\theta_l^r = 1$
and $y^r = 1$ preserves `IsRepairedMinPathFeasible`. -/
theorem isRepairedMinPathFeasible_setNonEssentialUnit {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq R_idx] [DecidableEq J] [DecidableEq K]
    {SF : StochasticForest R_idx J K} {ε : ℝ} {kStar : K} {reqVotes : ℕ}
    {cand : MinPathCandidate R_idx J} (hprob : SF.HasUnitBranchProbs)
    (hfeas : IsRepairedMinPathFeasible SF ε kStar reqVotes cand) {r : R_idx}
    (hnoness : cand.base.gamma r = 1 ∨ favorableTreeVote SF.forest kStar cand.base.z r = 0) :
    IsRepairedMinPathFeasible SF ε kStar reqVotes (cand.setNonEssentialUnit r) := by
  obtain ⟨hmax, haux⟩ := isRepairedMinPathFeasible_iff.mp hfeas
  obtain ⟨hd, he, hc, hbu, hv, hcn, hth⟩ := isRepairedMaxPathFeasible_iff.mp hmax
  obtain ⟨hyu, hyle, hyge⟩ := isMinPathAuxFeasible_iff.mp haux
  have hleaf := (isDistanceFSFeasible_iff.mp hd).2.2.1
  have htd : (cand.setNonEssentialUnit r).base.toDistanceCandidate =
      cand.base.toDistanceCandidate := by ext <;> simp [MinPathCandidate.setNonEssentialUnit_def]
  refine isRepairedMinPathFeasible_iff.mpr ⟨isRepairedMaxPathFeasible_iff.mpr
    ⟨htd ▸ hd,
     by simpa [isEffortSimplexFeasible_iff, MinPathCandidate.setNonEssentialUnit_def] using he,
     by simpa [isEffortConsistent_iff, MinPathCandidate.setNonEssentialUnit_def] using hc,
     by simpa [isEffortBudgetFeasible_iff, MinPathCandidate.setNonEssentialUnit_def] using hbu,
     by simpa [isNonEssentialVoteFeasible_iff, MinPathCandidate.setNonEssentialUnit_def] using hv,
     by simpa [isNonEssentialCountFeasible_iff, MinPathCandidate.setNonEssentialUnit_def] using hcn,
     ?_⟩, ?_⟩
  · obtain ⟨htb, htu⟩ := isRepairedThetaBoundFeasible_iff.mp hth
    refine isRepairedThetaBoundFeasible_iff.mpr ⟨fun r' l hl ↦ ?_, fun r' l hl ↦ ?_⟩
    · simp only [MinPathCandidate.setNonEssentialUnit_def]
      by_cases hrr : r' = r
      · subst hrr; simp only [↓reduceIte]
        have hp0 := (isUnitIntervalVal_iff.mp (isUnitIntervalVal_leafPathProb hprob he r' hl)).1
        have hm0 := (SF.forest.tree r').leafClassMismatch_nonneg kStar l
        have hf1 := (isUnitIntervalVal_iff.mp
          (isBinaryVal_favorableTreeVote hleaf kStar r').isUnitIntervalVal).2
        have hg0 := (isUnitIntervalVal_iff.mp
          ((isNonEssentialVoteFeasible_iff.mp hv).2 r').isUnitIntervalVal).1
        rcases hnoness with hg1 | hf0 <;> linarith
      · simp only [hrr, ↓reduceIte]; exact htb r' l hl
    · simp only [MinPathCandidate.setNonEssentialUnit_def]
      split_ifs <;> [exact isUnitIntervalVal_one; exact htu r' l hl]
  · refine isMinPathAuxFeasible_iff.mpr ⟨fun r' ↦ ?_, fun r' l hl ↦ ?_, fun r' l hl ↦ ?_⟩
    · simp only [MinPathCandidate.setNonEssentialUnit_y]
      split_ifs <;> [exact isUnitIntervalVal_one; exact hyu r']
    · simp only [MinPathCandidate.setNonEssentialUnit_def]
      split_ifs <;> [exact le_rfl; exact hyle r' l hl]
    · simp only [MinPathCandidate.setNonEssentialUnit_def]
      by_cases hrr : r' = r
      · subst hrr; simp only [↓reduceIte]
        have hz := (isLeafSimplexFeasible_iff.mp hleaf).2 r' l hl
        rw [MaxPathCandidate.toDistanceCandidate_z] at hz
        linarith [(isUnitIntervalVal_iff.mp hz.isUnitIntervalVal).2]
      · simp only [hrr, ↓reduceIte]; exact hyge r' l hl

/-- At any positive-factor repaired `Min-path` probability optimizer, every non-essential tree $r$
attains $y^r = 1$. -/
theorem y_eq_one_of_isOptimalRepairedMinPathProb_nonEssential {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MinPathCandidate R_idx J} (hprob : SF.HasUnitBranchProbs)
    (hopt : IsOptimalRepairedMinPathProb SF ε kStar reqVotes candStar)
    (hpos : HasPosMinPathFactors candStar) {r : R_idx}
    (hnoness :
      candStar.base.gamma r = 1 ∨ favorableTreeVote SF.forest kStar candStar.base.z r = 0) :
    candStar.y r = 1 := by
  classical
  obtain ⟨hfeas, hmax⟩ := isOptimalRepairedMinPathProb_iff.mp hopt
  have hy1 := (isUnitIntervalVal_iff.mp
    ((isMinPathAuxFeasible_iff.mp (isRepairedMinPathFeasible_iff.mp hfeas).2).1 r)).2
  by_contra hne
  have hlt : candStar.y r < 1 := lt_of_le_of_ne hy1 hne
  have hfeas' := isRepairedMinPathFeasible_setNonEssentialUnit hprob hfeas hnoness
  have hprod_lt : minPathProbObj candStar < minPathProbObj (candStar.setNonEssentialUnit r) := by
    rw [minPathProbObj_apply, minPathProbObj_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have herase : ∏ r' ∈ Finset.univ.erase r, (candStar.setNonEssentialUnit r).y r' =
        ∏ r' ∈ Finset.univ.erase r, candStar.y r' :=
      Finset.prod_congr rfl fun r' hr' ↦ by
        simp [(Finset.mem_erase.mp hr').1]
    have hp_erase : 0 < ∏ r' ∈ Finset.univ.erase r, candStar.y r' :=
      Finset.prod_pos fun r' _ ↦ hasPosMinPathFactors_iff.mp hpos r'
    rw [herase]; simp only [MinPathCandidate.setNonEssentialUnit_y, ↓reduceIte]
    exact mul_lt_mul_of_pos_right hlt hp_erase
  linarith [hmax _ hfeas']

/-- At any repaired `Min-path` logarithmic optimizer, every non-essential tree $r$ attains
$y^r = 1$. -/
theorem y_eq_one_of_isOptimalRepairedMinPathLog_nonEssential {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MinPathCandidate R_idx J} (hprob : SF.HasUnitBranchProbs)
    (hopt : IsOptimalRepairedMinPathLog SF ε kStar reqVotes candStar) {r : R_idx}
    (hnoness :
      candStar.base.gamma r = 1 ∨ favorableTreeVote SF.forest kStar candStar.base.z r = 0) :
    candStar.y r = 1 := by
  obtain ⟨hoptP, hpos⟩ := isOptimalRepairedMinPathLog_iff_isOptimalRepairedMinPathProb.mp hopt
  exact y_eq_one_of_isOptimalRepairedMinPathProb_nonEssential hprob hoptP hpos hnoness

end NonEssentialMinPath

section FirefighterMinPath

/-- `firefighterOptimalCandidate` is globally optimal for the logarithmic `Max-path` problem on
`firefighterForest`. -/
theorem firefighterOptimalCandidate_isOptimalMaxPathLog :
    IsOptimalMaxPathLog firefighterForest (1 / 2) true 1 firefighterOptimalCandidate := by
  refine firefighterOptimalCandidate_isOptimalMaxPathProb.isOptimalMaxPathLog
    (hasPosMaxPathFactors_iff.mpr fun r ↦ ?_)
  rcases r with ⟨⟩
  have hprod := firefighterOptimalCandidate_maxPathProbObj.1
  rw [maxPathProbObj_apply, Finset.univ_unique, Finset.prod_singleton,
    show (default : Unit) = () from rfl] at hprod
  linarith

/-- Optimal linearized `Min-path` candidate for `firefighterForest` investing $1$ unit of effort
in aerobic capacity (`1`) and attaining worst-case path probability $8 / 25$. -/
noncomputable def firefighterMinPathCandidate : MinPathCandidate Unit (Fin 2) where
  base := { firefighterOptimalCandidate with theta := fun _ _ ↦ 8 / 25 }
  y := fun _ ↦ 8 / 25
lemma firefighterMinPathCandidate_def : firefighterMinPathCandidate =
    { base := { firefighterOptimalCandidate with theta := fun _ _ ↦ 8 / 25 }
      y := fun _ ↦ 8 / 25 } := by rfl

/-- `firefighterMinPathCandidate` achieves multiplicative `Min-path` objective value $8 / 25$. -/
@[simp] theorem firefighterMinPathCandidate_minPathProbObj :
    minPathProbObj firefighterMinPathCandidate = 8 / 25 := by
  simp [minPathProbObj_apply, firefighterMinPathCandidate_def]

/-- `firefighterMinPathCandidate` satisfies `IsMinPathFeasible` at margin $\varepsilon = 1 / 2$,
target class `true`, and required vote count `1`. -/
theorem firefighterMinPathCandidate_isMinPathFeasible :
    IsMinPathFeasible firefighterForest (1 / 2) true 1 firefighterMinPathCandidate := by
  obtain ⟨hd, he, hc, hbu, hv, hcn, _⟩ :=
    isMaxPathFeasible_iff.mp firefighterOptimalCandidate_isMaxPathFeasible
  have htd : firefighterMinPathCandidate.base.toDistanceCandidate =
      firefighterOptimalCandidate.toDistanceCandidate := by
    ext <;> simp [firefighterMinPathCandidate_def]
  refine isMinPathFeasible_iff.mpr ⟨isMaxPathFeasible_iff.mpr
    ⟨htd ▸ hd, by simpa [isEffortSimplexFeasible_iff, firefighterMinPathCandidate_def] using he,
     by simpa [isEffortConsistent_iff, firefighterMinPathCandidate_def] using hc,
     by simpa [isEffortBudgetFeasible_iff, firefighterMinPathCandidate_def] using hbu,
     by simpa [isNonEssentialVoteFeasible_iff, firefighterMinPathCandidate_def] using hv,
     by simpa [isNonEssentialCountFeasible_iff, firefighterMinPathCandidate_def] using hcn, ?_⟩, ?_⟩
  · refine isThetaBoundFeasible_iff.mpr ⟨fun r l hl ↦ ?_, fun _ _ _ ↦ ?_⟩
    · rcases r with ⟨⟩
      have hl' : l ∈ ({3, 4, 5, 6} : Finset ℕ) := by
        simpa [show leafNodes 2 = {3, 4, 5, 6} by decide] using hl
      have hbeta : firefighterMinPathCandidate.base.beta = firefighterBetaA := by
        simp [firefighterMinPathCandidate_def]
      have hgam : firefighterMinPathCandidate.base.gamma () = 0 := by
        simp [firefighterMinPathCandidate_def]
      have hth : firefighterMinPathCandidate.base.theta () l = 8 / 25 := rfl
      rw [hth, hbeta, hgam]
      rcases Finset.mem_insert.mp hl' with rfl | hl4
      · have hp : 0 ≤ firefighterForest.leafPathProb firefighterBetaA () 3 := by
          simpa using (isUnitIntervalVal_iff.mp
            (isUnitIntervalVal_leafPathProb (cand := firefighterOptimalCandidate)
              firefighterForest_valid.2 he () hl)).1
        have hm : (firefighterForest.forest.tree ()).leafClassMismatch true 3 = 1 := by
          rw [UnivariateTree.leafClassMismatch_eq_one_iff]; simp
        linarith
      · rcases Finset.mem_insert.mp hl4 with rfl | hl5
        · rw [firefighter_pathProb_effortA_leftYes]
          linarith [(firefighterForest.forest.tree ()).leafClassMismatch_nonneg true 4]
        · rcases Finset.mem_insert.mp hl5 with rfl | hl6
          · have hp : 0 ≤ firefighterForest.leafPathProb firefighterBetaA () 5 := by
              simpa using (isUnitIntervalVal_iff.mp
                (isUnitIntervalVal_leafPathProb (cand := firefighterOptimalCandidate)
                  firefighterForest_valid.2 he () hl)).1
            have hm : (firefighterForest.forest.tree ()).leafClassMismatch true 5 = 1 := by
              rw [UnivariateTree.leafClassMismatch_eq_one_iff]; simp
            linarith
          · rw [Finset.mem_singleton.mp hl6, firefighter_pathProb_effortA_rightYes]
            linarith [(firefighterForest.forest.tree ()).leafClassMismatch_nonneg true 6]
    · rw [isUnitIntervalVal_iff, firefighterMinPathCandidate_def]; norm_num
  · refine isMinPathAuxFeasible_iff.mpr ⟨fun _ ↦ by
        rw [isUnitIntervalVal_iff, firefighterMinPathCandidate_def]; norm_num,
      fun _ _ _ ↦ by simp [firefighterMinPathCandidate_def], fun _ l hl ↦ ?_⟩
    have hb := (isLeafSimplexFeasible_iff.mp (isDistanceFSFeasible_iff.mp hd).2.2.1).2 () l hl
    simp only [MaxPathCandidate.toDistanceCandidate_z] at hb
    have hz1 := (isUnitIntervalVal_iff.mp hb.isUnitIntervalVal).2
    simp only [firefighterMinPathCandidate_def]; linarith

/-- `firefighterMinPathCandidate` is globally optimal for the multiplicative `Min-path` problem on
`firefighterForest`, attaining maximum worst-case path probability $8 / 25$. -/
theorem firefighterMinPathCandidate_isOptimalMinPathProb :
    IsOptimalMinPathProb firefighterForest (1 / 2) true 1 firefighterMinPathCandidate := by
  refine isOptimalMinPathProb_iff.mpr ⟨firefighterMinPathCandidate_isMinPathFeasible,
    fun cand hcand ↦ ?_⟩
  rw [firefighterMinPathCandidate_minPathProbObj, minPathProbObj_apply, Finset.univ_unique,
    Finset.prod_singleton, show (default : Unit) = () from rfl]
  obtain ⟨hmax, haux⟩ := isMinPathFeasible_iff.mp hcand
  obtain ⟨hdist, heffS, heffC, heffB, hvote, hcount, htheta⟩ := isMaxPathFeasible_iff.mp hmax
  have hl6 : 6 ∈ leafNodes (firefighterForest.forest.tree ()).depth := by
    simp [show leafNodes 2 = {3, 4, 5, 6} by decide]
  have hy_le : cand.y () ≤ cand.base.theta () 6 := (isMinPathAuxFeasible_iff.mp haux).2.1 () 6 hl6
  have hcls : firefighterForest.forest.ClassifiesAs cand.base.x true := by
    simpa using classifiesAs_of_isDistanceFSFeasible (by norm_num : (0 : ℝ) < 1 / 2) hdist
  have huw : firefighterForest.forest.HasUnitWeights :=
    WeightedForest.hasUnitWeights_iff.mpr fun _ ↦ firefighterForest_weight _
  have hfav : favorableTreeVote firefighterForest.forest true cand.base.z () = 1 := by
    obtain ⟨hL, hR, hS, _⟩ := isDistanceFSFeasible_iff.mp hdist
    have hmaj := majorityVoteSum_eq_classVoteWeight (by norm_num : (0 : ℝ) < 1 / 2) hL hR hS true
    rw [Finset.univ_unique, Finset.sum_singleton, show (default : Unit) = () from rfl,
      MaxPathCandidate.toDistanceCandidate_x, MaxPathCandidate.toDistanceCandidate_z] at hmaj
    have h1 : (firefighterForest.forest.treesVotingFor true cand.base.x).card = 1 := by
      have hc := (WeightedForest.classifiesAs_bool_iff_weakMajorityVotes huw cand.base.x true).mp
        hcls
      have hle : (firefighterForest.forest.treesVotingFor true cand.base.x).card ≤ 1 :=
        (Finset.card_le_univ _).trans_eq Fintype.card_unit
      rw [Fintype.card_unit, weakMajorityVotes_apply] at hc; omega
    rw [WeightedForest.classVoteWeight_eq_card_of_hasUnitWeights huw, h1] at hmaj
    rw [favorableTreeVote_apply]
    simpa using hmaj
  have hgamma : cand.base.gamma () = 0 := by
    have hc := isNonEssentialCountFeasible_iff.mp hcount
    rw [totalFavorableVotes_apply, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
      show (default : Unit) = () from rfl, hfav] at hc; norm_num at hc
    exact (isBinaryVal_iff.mp ((isNonEssentialVoteFeasible_iff.mp hvote).2 ())).resolve_right
      fun h1 ↦ by linarith
  have hth6 : cand.base.theta () 6 ≤ firefighterForest.leafPathProb cand.base.beta () 6 := by
    have htb := (isThetaBoundFeasible_iff.mp htheta).1 () 6 hl6
    have hm : (firefighterForest.forest.tree ()).leafClassMismatch true 6 = 0 := by
      rw [UnivariateTree.leafClassMismatch_eq_zero_iff]; simp
    linarith
  obtain ⟨hsum, hbin⟩ := isEffortSimplexFeasible_iff.mp heffS
  have hbr (t : ℕ) (ht : t ∈ ({0, 1, 2} : Finset ℕ)) :
      t ∈ branchNodes (firefighterForest.forest.tree ()).depth := by
    simpa [show branchNodes 2 = {0, 1, 2} by decide] using ht
  have hiic : Finset.Iic firefighterForest.maxUnitEffort = {0, 1} := by
    rw [firefighterForest_maxUnitEffort]; decide
  have hbsum (t : ℕ) (ht : t ∈ ({0, 1, 2} : Finset ℕ)) :
      cand.base.beta () t 0 + cand.base.beta () t 1 = 1 := by
    have hs := hsum () t (hbr t ht); rwa [hiic, Finset.sum_pair (by decide)] at hs
  have hb01 := hbin () 0 (hbr 0 (by decide)) 1 (by rw [hiic]; decide)
  have hb11 := hbin () 1 (hbr 1 (by decide)) 1 (by rw [hiic]; decide)
  have hb21 : cand.base.beta () 2 1 = cand.base.beta () 1 1 :=
    isEffortConsistent_iff.mp heffC () () 2 (hbr 2 (by decide)) 1 (hbr 1 (by decide)) 1
      (by rw [hiic]; decide) (by simp)
  have hbud : cand.base.beta () 0 1 + cand.base.beta () 1 1 ≤ 1 := by
    have hb := isEffortBudgetFeasible_iff.mp heffB
    have hocc : firefighterForest.forest.nodeVarOccurrences () 0 = 1 ∧
        firefighterForest.forest.nodeVarOccurrences () 1 = 2 ∧
        firefighterForest.forest.nodeVarOccurrences () 2 = 2 := by
      simp only [WeightedForest.nodeVarOccurrences_apply, WeightedForest.featureOccurrences_apply,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        firefighterForest_tree, firefighterTree_depth, firefighterTree_splitVar,
        show branchNodes 2 = {0, 1, 2} by decide]; decide
    rw [effortBudgetSum_apply, Finset.univ_unique, Finset.sum_singleton,
      show (default : Unit) = () from rfl, firefighterForest_tree, firefighterTree_depth,
      show branchNodes 2 = {0, 1, 2} by decide, hiic] at hb
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      OfNat.one_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton, zero_ne_one] at hb
    rw [hocc.1, hocc.2.1, hocc.2.2, hb21, firefighterForest_budget] at hb
    norm_num at hb; linarith
  have hp6 : firefighterForest.leafPathProb cand.base.beta () 6 =
      (2 / 5 + 1 / 10 * cand.base.beta () 0 1) * (2 / 5 + 2 / 5 * cand.base.beta () 1 1) := by
    have hb00 : cand.base.beta () 0 0 = 1 - cand.base.beta () 0 1 := by
      linarith [hbsum 0 (by decide)]
    have hb20 : cand.base.beta () 2 0 = 1 - cand.base.beta () 1 1 := by
      linarith [hbsum 2 (by decide), hb21]
    rw [StochasticForest.leafPathProb_apply, firefighterForest_tree, firefighterTree_depth,
      show ancestors 2 6 = {0, 2} by rw [ancestors_def]; decide, Finset.prod_pair (by decide),
      StochasticForest.effectiveBranchProb_apply, StochasticForest.effectiveBranchProb_apply,
      hiic, Finset.sum_pair (by decide), Finset.sum_pair (by decide), hb00, hb20, hb21]
    norm_num [firefighterForest_def, show rightSubLeaves 2 0 = {5, 6} by decide,
      show rightSubLeaves 2 2 = {6} by decide]; ring
  have hle8 : firefighterForest.leafPathProb cand.base.beta () 6 ≤ 8 / 25 := by
    rw [hp6]
    rcases isBinaryVal_iff.mp hb01 with h0 | h1 <;>
      rcases isBinaryVal_iff.mp hb11 with g0 | g1 <;> [norm_num [h0, g0]; norm_num [h0, g1];
        norm_num [h1, g0]; linarith]
  linarith

/-- `firefighterMinPathCandidate` is globally optimal for the logarithmic `Min-path` problem on
`firefighterForest`. -/
theorem firefighterMinPathCandidate_isOptimalMinPathLog :
    IsOptimalMinPathLog firefighterForest (1 / 2) true 1 firefighterMinPathCandidate :=
  isOptimalMinPathLog_iff_isOptimalMinPathProb.mpr
    ⟨firefighterMinPathCandidate_isOptimalMinPathProb,
      hasPosMinPathFactors_iff.mpr fun _ ↦ by norm_num [firefighterMinPathCandidate_def]⟩

end FirefighterMinPath

end Papers.arxiv_2412_03722
