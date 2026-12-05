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
public import Papers.arxiv_2412_03722.RobustFormulations
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Order-Statistics ($\kappa$-Path) Feature Shift Model: Permutations, Linearization, and Witness

This module establishes the permutation/order-statistics characterization, special cases,
monotonicity laws, exact product linearization equivalence, and joint non-vacuity witness for the
$k$-sum / CVaR-inspired $\kappa$-path feature shift model under standard Lean axioms
(`arXiv:2412.03722v1`, Section 3.2):
- Bijective leaf-rank assignment (`leafAssignmentEquiv`), canonical sorting (`sortingLeafEquiv`,
  `sortingAlpha`), recovery of `Min-path` at $k = 0$ ($\kappa = 1$), and monotonicity in $k, \mu$.
- Multiplicative and logarithmic objective and optimizer equivalences on positive factors.
- Exact equivalence between nonlinear and linearized $\kappa$-path via `toLinearCandidate`,
  `reSortedNonlinear`, and pigeonhole order-statistics dominance
  (`u_le_sortedPosProb_reSortedNonlinear`), including full optimizer equivalence theorems for
  literal and repaired formulations.
- Concrete 3-tree depth-2 stochastic ensemble (`robustWitnessForest`) jointly inhabiting both
  nonlinear and linearized $\kappa$-path feasibility and positivity predicates.

## Main declarations

- `Papers.arxiv_2412_03722.leafAssignmentEquiv`, `Papers.arxiv_2412_03722.sortingAlpha`,
  `Papers.arxiv_2412_03722.sortedPosProb_zero_eq_minPathLeafMin`,
  `Papers.arxiv_2412_03722.kappaPathNonlinearProbObj_mono_rank`.
- `Papers.arxiv_2412_03722.KappaPathNonlinearCandidate.toLinearCandidate`,
  `Papers.arxiv_2412_03722.KappaPathLinearCandidate.reSortedNonlinear`,
  `Papers.arxiv_2412_03722.u_le_sortedPosProb_reSortedNonlinear`.
- `Papers.arxiv_2412_03722.IsOptimalKappaPathNonlinearLog.toLinearCandidate`,
  `Papers.arxiv_2412_03722.IsOptimalKappaPathLinearLog.reSortedNonlinear_optimal`,
  `Papers.arxiv_2412_03722.isOptimalKappaPathNonlinearLog_iff_toLinearCandidate`,
  `Papers.arxiv_2412_03722.isOptimalRepairedKappaPathNonlinearLog_iff_toLinearCandidate`.
- `Papers.arxiv_2412_03722.robustWitnessForest`,
  `Papers.arxiv_2412_03722.robustWitness_joint`.

## Source correspondence

Corresponds to `fs_arxiv.tex` (`arXiv:2412.03722v1`, Section 3.2):
- `\label{sorting}`,
  `\label{threshold}` (`fs_arxiv.tex:419-487`, `\kappa-path`): `leafAssignmentEquiv`,
  `sortingLeafEquiv`, `sortingAlpha`, `sortedPosProb_zero_eq_minPathLeafMin`,
  `kappaPathNonlinearProbObj_mono_rank`, `isNonlinearThresholdFeasible_of_le`,
  `KappaPathNonlinearCandidate.toLinearCandidate`,
  `KappaPathLinearCandidate.reSortedNonlinear`, `u_le_sortedPosProb_reSortedNonlinear`,
  `IsOptimalKappaPathNonlinearLog.toLinearCandidate`,
  `IsOptimalKappaPathLinearLog.reSortedNonlinear_optimal`,
  `isOptimalKappaPathNonlinearLog_iff_toLinearCandidate`,
  `isOptimalRepairedKappaPathNonlinearLog_iff_toLinearCandidate`.

## Formalization Notes

In `arXiv:2412.03722v1` Section 3.2 (`fs_arxiv.tex:411, 473-487`), attaining $u_i^r = 1$ on
non-essential unfavorable trees requires `IsRepairedThetaBoundFeasible`; all linearization and
optimizer equivalences cover both literal and repaired feasibility predicates.
-/

public section

namespace Papers.arxiv_2412_03722

open BinaryDecisionTree

section KappaPathAssignmentAndSorting

variable {R_idx J K : Type*}

private lemma existsUnique_eq_one_of_sum_eq_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (hsum : ∑ x ∈ s, f x = 1) (hbin : ∀ x ∈ s, IsBinaryVal (f x)) : ∃! x, x ∈ s ∧ f x = 1 := by
  classical
  have hex : ∃ x ∈ s, f x = 1 := by
    by_contra hno; push Not at hno
    have hzero := Finset.sum_eq_zero fun x hx ↦
      (isBinaryVal_iff.mp (hbin x hx)).resolve_right (hno x hx)
    linarith
  rcases hex with ⟨x₀, hx₀, hfx₀⟩
  refine ⟨x₀, ⟨hx₀, hfx₀⟩, fun y ⟨hy, hfy⟩ ↦ ?_⟩
  by_contra hne
  have hsub : ({y, x₀} : Finset α) ⊆ s := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hy
    · exact Finset.mem_singleton.mp hz' ▸ hx₀
  have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z hz _ ↦
    (isUnitIntervalVal_iff.mp (hbin z hz).isUnitIntervalVal).1
  rw [Finset.sum_pair hne, hfy, hfx₀, hsum] at hpair; linarith

private lemma sum_mul_eq_of_eq_one {α : Type*} {s : Finset α} {f g : α → ℝ} {x₀ : α}
    (huniq : ∀ y, y ∈ s ∧ f y = 1 → y = x₀) (hbin : ∀ x ∈ s, IsBinaryVal (f x))
    (hx₀ : x₀ ∈ s) (hfx₀ : f x₀ = 1) : ∑ x ∈ s, f x * g x = g x₀ := by
  classical
  rw [Finset.sum_eq_single x₀]
  · simp [hfx₀]
  · intro x hx hne
    simp [(isBinaryVal_iff.mp (hbin x hx)).resolve_right fun h1 ↦ hne (huniq x ⟨hx, h1⟩)]
  · intro hnot; exact absurd hx₀ hnot

/-- Under `IsLeafAssignmentFeasible`, every rank $i < |\mathcal{L}_{D_r}|$ has a unique leaf $l$
with $\alpha_{il}^r = 1$, and `sortedPosProb` equals $\theta_l^r$. -/
theorem existsUnique_leaf_of_isLeafAssignmentFeasible {SF : StochasticForest R_idx J K}
    {cand : KappaPathNonlinearCandidate R_idx J} (hasgn : IsLeafAssignmentFeasible SF cand)
    (r : R_idx) (i : Fin (leafNodes (SF.forest.tree r).depth).card) :
    (∃! l, l ∈ leafNodes (SF.forest.tree r).depth ∧ cand.alpha r i.1 l = 1) ∧
      ∀ l ∈ leafNodes (SF.forest.tree r).depth, cand.alpha r i.1 l = 1 →
        sortedPosProb SF cand r i.1 = cand.base.theta r l := by
  rcases isLeafAssignmentFeasible_iff.mp hasgn with ⟨_, hrow, hbin⟩
  have hi := Finset.mem_range.mpr i.2
  have hu := existsUnique_eq_one_of_sum_eq_one (hrow r i.1 hi) (hbin r i.1 hi)
  refine ⟨hu, fun l hl h1 ↦ ?_⟩
  rcases hu with ⟨l₀, _, huniq⟩
  obtain rfl : l = l₀ := huniq l ⟨hl, h1⟩
  rw [sortedPosProb_apply]; exact sum_mul_eq_of_eq_one huniq (hbin r i.1 hi) hl h1

/-- Under `IsLeafAssignmentFeasible`, every leaf $l \in \mathcal{L}_{D_r}$ has a unique rank
$i \in \mathrm{Fin}\,|\mathcal{L}_{D_r}|$ with $\alpha_{il}^r = 1$. -/
theorem existsUnique_rank_of_isLeafAssignmentFeasible {SF : StochasticForest R_idx J K}
    {cand : KappaPathNonlinearCandidate R_idx J} (hasgn : IsLeafAssignmentFeasible SF cand)
    (r : R_idx) {l : ℕ} (hl : l ∈ leafNodes (SF.forest.tree r).depth) :
    ∃! i : Fin (leafNodes (SF.forest.tree r).depth).card, cand.alpha r i.1 l = 1 := by
  rcases isLeafAssignmentFeasible_iff.mp hasgn with ⟨hcol, _, hbin⟩
  rcases existsUnique_eq_one_of_sum_eq_one (hcol r l hl) (fun i hi ↦ hbin r i hi l hl) with
    ⟨i₀, ⟨hi₀, hfi₀⟩, huniq⟩
  exact ⟨⟨i₀, Finset.mem_range.mp hi₀⟩, hfi₀,
    fun j hj ↦ Fin.ext (huniq j.1 ⟨Finset.mem_range.mpr j.2, hj⟩)⟩

/-- Bijection between `Fin (leafNodes D_r).card` and `{l // l ∈ leafNodes D_r}` induced by
`cand.alpha r`. -/
noncomputable def leafAssignmentEquiv {SF : StochasticForest R_idx J K}
    {cand : KappaPathNonlinearCandidate R_idx J} (hasgn : IsLeafAssignmentFeasible SF cand)
    (r : R_idx) : Fin (leafNodes (SF.forest.tree r).depth).card ≃
      {l // l ∈ leafNodes (SF.forest.tree r).depth} where
  toFun i :=
    let h := (existsUnique_leaf_of_isLeafAssignmentFeasible hasgn r i).1.exists
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  invFun l := Classical.choose (existsUnique_rank_of_isLeafAssignmentFeasible hasgn r l.2).exists
  left_inv i := by
    have hrow := Classical.choose_spec
      (existsUnique_leaf_of_isLeafAssignmentFeasible hasgn r i).1.exists
    have hcol := existsUnique_rank_of_isLeafAssignmentFeasible hasgn r hrow.1
    exact hcol.unique (Classical.choose_spec hcol.exists) hrow.2
  right_inv l := by
    have hinv := Classical.choose_spec
      (existsUnique_rank_of_isLeafAssignmentFeasible hasgn r l.2).exists
    set i := Classical.choose (existsUnique_rank_of_isLeafAssignmentFeasible hasgn r l.2).exists
    have hrow := (existsUnique_leaf_of_isLeafAssignmentFeasible hasgn r i).1
    exact Subtype.ext (hrow.unique (Classical.choose_spec hrow.exists) ⟨l.2, hinv⟩)

/-- The leaf assigned to rank $i$ by `leafAssignmentEquiv` has $\alpha_{i, \sigma(i)}^r = 1$. -/
@[simp] lemma leafAssignmentEquiv_alpha_eq_one {SF : StochasticForest R_idx J K}
    {cand : KappaPathNonlinearCandidate R_idx J} (hasgn : IsLeafAssignmentFeasible SF cand)
    (r : R_idx) (i : Fin (leafNodes (SF.forest.tree r).depth).card) :
    cand.alpha r i.1 (leafAssignmentEquiv hasgn r i).1 = 1 :=
  (Classical.choose_spec (existsUnique_leaf_of_isLeafAssignmentFeasible hasgn r i).1.exists).2

/-- At rank $i < |\mathcal{L}_{D_r}|$, `sortedPosProb` equals $\theta_{\sigma(i)}^r$. -/
theorem sortedPosProb_eq_theta_leafAssignmentEquiv {SF : StochasticForest R_idx J K}
    {cand : KappaPathNonlinearCandidate R_idx J} (hasgn : IsLeafAssignmentFeasible SF cand)
    (r : R_idx) (i : Fin (leafNodes (SF.forest.tree r).depth).card) :
    sortedPosProb SF cand r i.1 = cand.base.theta r (leafAssignmentEquiv hasgn r i).1 :=
  (existsUnique_leaf_of_isLeafAssignmentFeasible hasgn r i).2
    (leafAssignmentEquiv hasgn r i).1 (leafAssignmentEquiv hasgn r i).2
    (leafAssignmentEquiv_alpha_eq_one hasgn r i)

/-- Canonical sorting bijection ordering leaves of tree $r$ by nondecreasing `base.theta r`. -/
noncomputable def sortingLeafEquiv (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) (r : R_idx) :
    Fin (leafNodes (SF.forest.tree r).depth).card ≃
      {l // l ∈ leafNodes (SF.forest.tree r).depth} :=
  (Tuple.sort fun j ↦
    base.theta r ((leafNodes (SF.forest.tree r).depth).equivFin.symm j).1).trans
    (leafNodes (SF.forest.tree r).depth).equivFin.symm
lemma sortingLeafEquiv_def (SF : StochasticForest R_idx J K) (base : MaxPathCandidate R_idx J)
    (r : R_idx) : sortingLeafEquiv SF base r =
      (Tuple.sort fun j ↦
        base.theta r ((leafNodes (SF.forest.tree r).depth).equivFin.symm j).1).trans
        (leafNodes (SF.forest.tree r).depth).equivFin.symm := by rfl

/-- `sortingLeafEquiv` orders leaf values `base.theta r` monotonically. -/
theorem sortingLeafEquiv_theta_mono (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) (r : R_idx) :
    Monotone fun i ↦ base.theta r (sortingLeafEquiv SF base r i).1 := by
  rw [sortingLeafEquiv_def]
  exact Tuple.monotone_sort fun j ↦
    base.theta r ((leafNodes (SF.forest.tree r).depth).equivFin.symm j).1

/-- Canonical binary assignment $\alpha_{il}^r$ sorting `(base.theta r l)` nondecreasingly. -/
noncomputable def sortingAlpha (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) (r : R_idx) (i l : ℕ) : ℝ :=
  if hi : i < (leafNodes (SF.forest.tree r).depth).card then
    if (sortingLeafEquiv SF base r ⟨i, hi⟩).1 = l then 1 else 0
  else 0
lemma sortingAlpha_def (SF : StochasticForest R_idx J K) (base : MaxPathCandidate R_idx J) :
    sortingAlpha SF base = fun r i l ↦
      if hi : i < (leafNodes (SF.forest.tree r).depth).card then
        if (sortingLeafEquiv SF base r ⟨i, hi⟩).1 = l then 1 else 0
      else 0 := by rfl
@[simp, grind =] lemma sortingAlpha_apply (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) (r : R_idx) (i l : ℕ) :
    sortingAlpha SF base r i l =
      if hi : i < (leafNodes (SF.forest.tree r).depth).card then
        if (sortingLeafEquiv SF base r ⟨i, hi⟩).1 = l then 1 else 0
      else 0 := by rfl

/-- `sortingAlpha SF base` satisfies `IsLeafAssignmentFeasible`. -/
theorem isLeafAssignmentFeasible_sortingAlpha (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) :
    IsLeafAssignmentFeasible SF ⟨base, sortingAlpha SF base⟩ := by
  rw [isLeafAssignmentFeasible_iff]
  refine ⟨fun r l hl ↦ ?_, fun r i hi ↦ ?_, fun r i _ l _ ↦ ?_⟩
  · change ∑ i ∈ Finset.range (leafNodes (SF.forest.tree r).depth).card,
        sortingAlpha SF base r i l = 1
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ sortingAlpha SF base r i l)]
    have hiff : ∀ j : Fin (leafNodes (SF.forest.tree r).depth).card,
        ((sortingLeafEquiv SF base r j).1 = l ↔
          j = (sortingLeafEquiv SF base r).symm ⟨l, hl⟩) := fun j ↦
      ⟨fun h ↦ (Equiv.eq_symm_apply _).mpr (Subtype.ext h),
        fun h ↦ congrArg Subtype.val ((Equiv.eq_symm_apply _).mp h)⟩
    simp only [sortingAlpha_apply, Fin.is_lt, ↓reduceDIte, hiff, Fintype.sum_ite_eq']
  · have hi' := Finset.mem_range.mp hi
    simp only [sortingAlpha_apply, hi', ↓reduceDIte, Finset.sum_ite_eq,
      (sortingLeafEquiv SF base r ⟨i, hi'⟩).2, ↓reduceIte]
  · simp only [sortingAlpha_apply]
    split_ifs <;> [exact isBinaryVal_one; exact isBinaryVal_zero; exact isBinaryVal_zero]

/-- Evaluating `sortedPosProb` under `sortingAlpha` yields the $i$-th order statistic. -/
theorem sortedPosProb_sortingAlpha (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) (r : R_idx) {i : ℕ}
    (hi : i < (leafNodes (SF.forest.tree r).depth).card) :
    sortedPosProb SF ⟨base, sortingAlpha SF base⟩ r i =
      base.theta r (sortingLeafEquiv SF base r ⟨i, hi⟩).1 := by
  rw [sortedPosProb_apply]
  have hterm : ∀ l ∈ leafNodes (SF.forest.tree r).depth,
      sortingAlpha SF base r i l * base.theta r l =
        if (sortingLeafEquiv SF base r ⟨i, hi⟩).1 = l then base.theta r l else 0 := fun l _ ↦ by
    simp only [sortingAlpha_apply, hi, ↓reduceDIte]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq,
    ite_eq_left_iff.mpr fun h ↦ absurd (sortingLeafEquiv SF base r ⟨i, hi⟩).2 h]

/-- `sortingAlpha SF base` satisfies `IsNonlinearSortingFeasible`. -/
theorem isNonlinearSortingFeasible_sortingAlpha (SF : StochasticForest R_idx J K)
    (base : MaxPathCandidate R_idx J) :
    IsNonlinearSortingFeasible SF ⟨base, sortingAlpha SF base⟩ := by
  rw [isNonlinearSortingFeasible_iff]; intro r i hi1
  rw [sortedPosProb_sortingAlpha SF base r (Nat.lt_of_succ_lt hi1),
    sortedPosProb_sortingAlpha SF base r hi1]
  exact sortingLeafEquiv_theta_mono SF base r (Nat.le_succ i)

end KappaPathAssignmentAndSorting

section KappaPathMonotonicityAndSpecialCases

variable {R_idx J K : Type*}

/-- Under `IsNonlinearSortingFeasible`, `sortedPosProb` is monotone for $i \le j < |\mathcal{L}|$.
-/
theorem sortedPosProb_mono_of_sorting {SF : StochasticForest R_idx J K}
    {cand : KappaPathNonlinearCandidate R_idx J} (hsort : IsNonlinearSortingFeasible SF cand)
    {r : R_idx} {i j : ℕ} (hij : i ≤ j) (hj : j < (leafNodes (SF.forest.tree r).depth).card) :
    sortedPosProb SF cand r i ≤ sortedPosProb SF cand r j := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.lt_of_succ_lt hj)).trans
        (isNonlinearSortingFeasible_iff.mp hsort r j hj)

/-- At $k = 0$ ($\kappa = 1$), `sortedPosProb` equals `minPathLeafMin`. -/
theorem sortedPosProb_zero_eq_minPathLeafMin {SF : StochasticForest R_idx J K}
    {cand : KappaPathNonlinearCandidate R_idx J} (hasgn : IsLeafAssignmentFeasible SF cand)
    (hsort : IsNonlinearSortingFeasible SF cand) (r : R_idx) :
    sortedPosProb SF cand r 0 = minPathLeafMin SF cand.base r := by
  have hM := Finset.card_pos.mpr (leafNodes_nonempty (SF.forest.tree r).depth)
  refine le_antisymm (le_minPathLeafMin_iff.mpr fun l hl ↦ ?_) ?_
  · let j := (leafAssignmentEquiv hasgn r).symm ⟨l, hl⟩
    have hmono := sortedPosProb_mono_of_sorting hsort (Nat.zero_le j.1) j.2
    rwa [sortedPosProb_eq_theta_leafAssignmentEquiv hasgn r j, Equiv.apply_symm_apply] at hmono
  · rw [sortedPosProb_eq_theta_leafAssignmentEquiv hasgn r ⟨0, hM⟩]
    exact minPathLeafMin_le SF cand.base r (leafAssignmentEquiv hasgn r ⟨0, hM⟩).2

/-- At $k = 0$ ($\kappa = 1$), `kappaPathNonlinearProbObj` recovers `minPathNonlinearProbObj`. -/
theorem kappaPathNonlinearProbObj_zero_eq_minPathNonlinearProbObj [Fintype R_idx]
    {SF : StochasticForest R_idx J K} {cand : KappaPathNonlinearCandidate R_idx J}
    (hasgn : IsLeafAssignmentFeasible SF cand) (hsort : IsNonlinearSortingFeasible SF cand) :
    kappaPathNonlinearProbObj SF (fun _ ↦ 0) cand = minPathNonlinearProbObj SF cand.base := by
  simp [kappaPathNonlinearProbObj_apply, minPathNonlinearProbObj_apply,
    sortedPosProb_zero_eq_minPathLeafMin hasgn hsort]

/-- At $k = 0$ ($\kappa = 1$), `kappaPathNonlinearLogObj` recovers `minPathNonlinearLogObj`. -/
theorem kappaPathNonlinearLogObj_zero_eq_minPathNonlinearLogObj [Fintype R_idx]
    {SF : StochasticForest R_idx J K} {cand : KappaPathNonlinearCandidate R_idx J}
    (hasgn : IsLeafAssignmentFeasible SF cand) (hsort : IsNonlinearSortingFeasible SF cand) :
    kappaPathNonlinearLogObj SF (fun _ ↦ 0) cand = minPathNonlinearLogObj SF cand.base := by
  simp [kappaPathNonlinearLogObj_apply, minPathNonlinearLogObj_apply,
    sortedPosProb_zero_eq_minPathLeafMin hasgn hsort]

/-- Monotonicity of `kappaPathNonlinearProbObj` in the per-tree rank parameter $k$. -/
theorem kappaPathNonlinearProbObj_mono_rank [Fintype R_idx] {SF : StochasticForest R_idx J K}
    {cand : KappaPathNonlinearCandidate R_idx J} {k₁ k₂ : R_idx → ℕ}
    (hasgn : IsLeafAssignmentFeasible SF cand) (hsort : IsNonlinearSortingFeasible SF cand)
    (hnonneg : ∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, 0 ≤ cand.base.theta r l)
    (hk : ∀ r, k₁ r ≤ k₂ r ∧ k₂ r < (leafNodes (SF.forest.tree r).depth).card) :
    kappaPathNonlinearProbObj SF k₁ cand ≤ kappaPathNonlinearProbObj SF k₂ cand := by
  rw [kappaPathNonlinearProbObj_apply, kappaPathNonlinearProbObj_apply]
  refine Finset.prod_le_prod₀ (fun r _ ↦ ?_) fun r _ ↦
    sortedPosProb_mono_of_sorting hsort (hk r).1 (hk r).2
  have hk1 := lt_of_le_of_lt (hk r).1 (hk r).2
  rw [sortedPosProb_eq_theta_leafAssignmentEquiv hasgn r ⟨k₁ r, hk1⟩]
  exact hnonneg r _ (leafAssignmentEquiv hasgn r ⟨k₁ r, hk1⟩).2

/-- Lowering the threshold from $\mu_2$ to $\mu_1 \le \mu_2$ preserves
`IsNonlinearThresholdFeasible`. -/
theorem isNonlinearThresholdFeasible_of_le {SF : StochasticForest R_idx J K} {k : R_idx → ℕ}
    {μ₁ μ₂ : ℝ} {cand : KappaPathNonlinearCandidate R_idx J} (hμ : μ₁ ≤ μ₂)
    (hfeas : IsNonlinearThresholdFeasible SF k μ₂ cand) :
    IsNonlinearThresholdFeasible SF k μ₁ cand :=
  isNonlinearThresholdFeasible_iff.mpr fun r ↦
    hμ.trans (isNonlinearThresholdFeasible_iff.mp hfeas r)

end KappaPathMonotonicityAndSpecialCases

section KappaPathLogEquivalence

variable {R_idx J K : Type*} [Fintype R_idx]

/-- Under `HasPosKappaNonlinearFactors`, `kappaPathNonlinearProbObj` is strictly positive. -/
lemma kappaPathNonlinearProbObj_pos {SF : StochasticForest R_idx J K} {k : R_idx → ℕ}
    {cand : KappaPathNonlinearCandidate R_idx J} (hpos : HasPosKappaNonlinearFactors SF k cand) :
    0 < kappaPathNonlinearProbObj SF k cand := by
  rw [kappaPathNonlinearProbObj_apply]
  exact Finset.prod_pos fun r _ ↦ hasPosKappaNonlinearFactors_iff.mp hpos r

/-- On positive nonlinear factors, `kappaPathNonlinearLogObj` equals $\log$ of the product. -/
theorem kappaPathNonlinearLogObj_eq_log_kappaPathNonlinearProbObj
    {SF : StochasticForest R_idx J K} {k : R_idx → ℕ} {cand : KappaPathNonlinearCandidate R_idx J}
    (hpos : HasPosKappaNonlinearFactors SF k cand) :
    kappaPathNonlinearLogObj SF k cand = Real.log (kappaPathNonlinearProbObj SF k cand) := by
  rw [kappaPathNonlinearLogObj_apply, kappaPathNonlinearProbObj_apply,
    Real.log_prod fun r _ ↦ (hasPosKappaNonlinearFactors_iff.mp hpos r).ne']

/-- Non-strict order equivalence for nonlinear $\kappa$-path log and product objectives. -/
theorem kappaPathNonlinearLogObj_le_iff {SF : StochasticForest R_idx J K} {k : R_idx → ℕ}
    {c₁ c₂ : KappaPathNonlinearCandidate R_idx J}
    (h₁ : HasPosKappaNonlinearFactors SF k c₁) (h₂ : HasPosKappaNonlinearFactors SF k c₂) :
    kappaPathNonlinearLogObj SF k c₁ ≤ kappaPathNonlinearLogObj SF k c₂ ↔
      kappaPathNonlinearProbObj SF k c₁ ≤ kappaPathNonlinearProbObj SF k c₂ := by
  rw [kappaPathNonlinearLogObj_eq_log_kappaPathNonlinearProbObj h₁,
    kappaPathNonlinearLogObj_eq_log_kappaPathNonlinearProbObj h₂,
    Real.log_le_log_iff (kappaPathNonlinearProbObj_pos h₁) (kappaPathNonlinearProbObj_pos h₂)]

/-- Strict order equivalence for nonlinear $\kappa$-path log and product objectives. -/
theorem kappaPathNonlinearLogObj_lt_iff {SF : StochasticForest R_idx J K} {k : R_idx → ℕ}
    {c₁ c₂ : KappaPathNonlinearCandidate R_idx J}
    (h₁ : HasPosKappaNonlinearFactors SF k c₁) (h₂ : HasPosKappaNonlinearFactors SF k c₂) :
    kappaPathNonlinearLogObj SF k c₁ < kappaPathNonlinearLogObj SF k c₂ ↔
      kappaPathNonlinearProbObj SF k c₁ < kappaPathNonlinearProbObj SF k c₂ := by
  rw [kappaPathNonlinearLogObj_eq_log_kappaPathNonlinearProbObj h₁,
    kappaPathNonlinearLogObj_eq_log_kappaPathNonlinearProbObj h₂,
    Real.log_lt_log_iff (kappaPathNonlinearProbObj_pos h₁) (kappaPathNonlinearProbObj_pos h₂)]

/-- Under `HasPosKappaLinearFactors`, `kappaPathProbObj` is strictly positive. -/
lemma kappaPathProbObj_pos {k : R_idx → ℕ} {cand : KappaPathLinearCandidate R_idx J}
    (hpos : HasPosKappaLinearFactors k cand) : 0 < kappaPathProbObj k cand := by
  rw [kappaPathProbObj_apply]
  exact Finset.prod_pos fun r _ ↦ hasPosKappaLinearFactors_iff.mp hpos r

/-- On positive $u_{k(r)}^r$ factors, `kappaPathLogObj` equals $\log$ of `kappaPathProbObj`. -/
theorem kappaPathLogObj_eq_log_kappaPathProbObj {k : R_idx → ℕ}
    {cand : KappaPathLinearCandidate R_idx J} (hpos : HasPosKappaLinearFactors k cand) :
    kappaPathLogObj k cand = Real.log (kappaPathProbObj k cand) := by
  rw [kappaPathLogObj_apply, kappaPathProbObj_apply,
    Real.log_prod fun r _ ↦ (hasPosKappaLinearFactors_iff.mp hpos r).ne']

/-- Non-strict order equivalence for linearized $\kappa$-path log and product objectives. -/
theorem kappaPathLogObj_le_iff {k : R_idx → ℕ} {c₁ c₂ : KappaPathLinearCandidate R_idx J}
    (h₁ : HasPosKappaLinearFactors k c₁) (h₂ : HasPosKappaLinearFactors k c₂) :
    kappaPathLogObj k c₁ ≤ kappaPathLogObj k c₂ ↔
      kappaPathProbObj k c₁ ≤ kappaPathProbObj k c₂ := by
  rw [kappaPathLogObj_eq_log_kappaPathProbObj h₁, kappaPathLogObj_eq_log_kappaPathProbObj h₂,
    Real.log_le_log_iff (kappaPathProbObj_pos h₁) (kappaPathProbObj_pos h₂)]

/-- Strict order equivalence for linearized $\kappa$-path log and product objectives. -/
theorem kappaPathLogObj_lt_iff {k : R_idx → ℕ} {c₁ c₂ : KappaPathLinearCandidate R_idx J}
    (h₁ : HasPosKappaLinearFactors k c₁) (h₂ : HasPosKappaLinearFactors k c₂) :
    kappaPathLogObj k c₁ < kappaPathLogObj k c₂ ↔
      kappaPathProbObj k c₁ < kappaPathProbObj k c₂ := by
  rw [kappaPathLogObj_eq_log_kappaPathProbObj h₁, kappaPathLogObj_eq_log_kappaPathProbObj h₂,
    Real.log_lt_log_iff (kappaPathProbObj_pos h₁) (kappaPathProbObj_pos h₂)]

end KappaPathLogEquivalence

namespace KappaPathNonlinearCandidate

variable {R_idx J K : Type*}

/-- Lift a nonlinear $\kappa$-path candidate by setting $u_i^r := \mathrm{sortedPosProb}(r, i)$.
-/
def toLinearCandidate (SF : StochasticForest R_idx J K)
    (cand : KappaPathNonlinearCandidate R_idx J) : KappaPathLinearCandidate R_idx J :=
  ⟨cand, fun r i ↦ sortedPosProb SF cand r i⟩
lemma toLinearCandidate_def (SF : StochasticForest R_idx J K)
    (cand : KappaPathNonlinearCandidate R_idx J) :
    cand.toLinearCandidate SF = ⟨cand, fun r i ↦ sortedPosProb SF cand r i⟩ := by rfl
@[simp, grind =] lemma toLinearCandidate_nonlinear (SF : StochasticForest R_idx J K)
    (cand : KappaPathNonlinearCandidate R_idx J) :
    (cand.toLinearCandidate SF).nonlinear = cand := by rfl
@[simp, grind =] lemma toLinearCandidate_u (SF : StochasticForest R_idx J K)
    (cand : KappaPathNonlinearCandidate R_idx J) (r : R_idx) (i : ℕ) :
    (cand.toLinearCandidate SF).u r i = sortedPosProb SF cand r i := by rfl

end KappaPathNonlinearCandidate

namespace KappaPathLinearCandidate

variable {R_idx J K : Type*}

/-- Re-sort a linearized $\kappa$-path candidate using `sortingAlpha SF lin.nonlinear.base`. -/
noncomputable def reSortedNonlinear (SF : StochasticForest R_idx J K)
    (lin : KappaPathLinearCandidate R_idx J) : KappaPathNonlinearCandidate R_idx J :=
  ⟨lin.nonlinear.base, sortingAlpha SF lin.nonlinear.base⟩
lemma reSortedNonlinear_def (SF : StochasticForest R_idx J K)
    (lin : KappaPathLinearCandidate R_idx J) :
    lin.reSortedNonlinear SF = ⟨lin.nonlinear.base, sortingAlpha SF lin.nonlinear.base⟩ := by rfl
@[simp, grind =] lemma reSortedNonlinear_base (SF : StochasticForest R_idx J K)
    (lin : KappaPathLinearCandidate R_idx J) :
    (lin.reSortedNonlinear SF).base = lin.nonlinear.base := by rfl
@[simp, grind =] lemma reSortedNonlinear_alpha (SF : StochasticForest R_idx J K)
    (lin : KappaPathLinearCandidate R_idx J) :
    (lin.reSortedNonlinear SF).alpha = sortingAlpha SF lin.nonlinear.base := by rfl

end KappaPathLinearCandidate

section KappaPathAuxDominance

variable {R_idx J K : Type*}

private lemma isLinearKappaAuxFeasible_toLinearCandidate {SF : StochasticForest R_idx J K}
    {k : R_idx → ℕ} {μ : ℝ} {cand : KappaPathNonlinearCandidate R_idx J}
    (hasgn : IsLeafAssignmentFeasible SF cand) (hsort : IsNonlinearSortingFeasible SF cand)
    (hthr : IsNonlinearThresholdFeasible SF k μ cand)
    (hunit : ∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth,
      IsUnitIntervalVal (cand.base.theta r l)) :
    IsLinearKappaAuxFeasible SF k μ (cand.toLinearCandidate SF) := by
  rw [isLinearKappaAuxFeasible_iff]
  refine ⟨hasgn, fun r i hi l hl ↦ ?_, isNonlinearSortingFeasible_iff.mp hsort,
    isNonlinearThresholdFeasible_iff.mp hthr⟩
  simp only [KappaPathNonlinearCandidate.toLinearCandidate_u,
    KappaPathNonlinearCandidate.toLinearCandidate_nonlinear]
  have hi' := Finset.mem_range.mp hi
  rcases isBinaryVal_iff.mp ((isLeafAssignmentFeasible_iff.mp hasgn).2.2 r i hi l hl) with h0 | h1
  · rw [sortedPosProb_eq_theta_leafAssignmentEquiv hasgn r ⟨i, hi'⟩, h0]
    linarith [(isUnitIntervalVal_iff.mp (hunit r _ (leafAssignmentEquiv hasgn r ⟨i, hi'⟩).2)).2,
      (isUnitIntervalVal_iff.mp (hunit r l hl)).1]
  · rw [(existsUnique_leaf_of_isLeafAssignmentFeasible hasgn r ⟨i, hi'⟩).2 l hl h1, h1]; linarith

/-- `toLinearCandidate` preserves the multiplicative $\kappa$-path objective. -/
@[simp] theorem kappaPathProbObj_toLinearCandidate [Fintype R_idx]
    (SF : StochasticForest R_idx J K) (k : R_idx → ℕ)
    (cand : KappaPathNonlinearCandidate R_idx J) :
    kappaPathProbObj k (cand.toLinearCandidate SF) = kappaPathNonlinearProbObj SF k cand := by
  simp [kappaPathProbObj_apply, kappaPathNonlinearProbObj_apply]

/-- `toLinearCandidate` preserves the logarithmic $\kappa$-path objective. -/
@[simp] theorem kappaPathLogObj_toLinearCandidate [Fintype R_idx]
    (SF : StochasticForest R_idx J K) (k : R_idx → ℕ)
    (cand : KappaPathNonlinearCandidate R_idx J) :
    kappaPathLogObj k (cand.toLinearCandidate SF) = kappaPathNonlinearLogObj SF k cand := by
  simp [kappaPathLogObj_apply, kappaPathNonlinearLogObj_apply]

/-- `toLinearCandidate` preserves positivity of $\kappa$-path factors. -/
theorem hasPosKappaLinearFactors_toLinearCandidate (SF : StochasticForest R_idx J K)
    (k : R_idx → ℕ) (cand : KappaPathNonlinearCandidate R_idx J) :
    HasPosKappaLinearFactors k (cand.toLinearCandidate SF) ↔
      HasPosKappaNonlinearFactors SF k cand := by
  simp [hasPosKappaLinearFactors_iff, hasPosKappaNonlinearFactors_iff]

private lemma u_mono_of_aux {SF : StochasticForest R_idx J K} {k : R_idx → ℕ} {μ : ℝ}
    {lin : KappaPathLinearCandidate R_idx J} (haux : IsLinearKappaAuxFeasible SF k μ lin)
    {r : R_idx} {a b : ℕ} (hab : a ≤ b) (hb : b < (leafNodes (SF.forest.tree r).depth).card) :
    lin.u r a ≤ lin.u r b := by
  induction b with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.lt_of_succ_lt hb)).trans
        ((isLinearKappaAuxFeasible_iff.mp haux).2.2.1 r b hb)

/-- Pigeonhole order-statistics bound: each $u_i^r$ of a feasible linearized candidate is bounded
above by the $i$-th true order statistic of `lin.reSortedNonlinear SF`. -/
theorem u_le_sortedPosProb_reSortedNonlinear {SF : StochasticForest R_idx J K} {k : R_idx → ℕ}
    {μ : ℝ} {lin : KappaPathLinearCandidate R_idx J} (haux : IsLinearKappaAuxFeasible SF k μ lin)
    (r : R_idx) {i : ℕ} (hi : i < (leafNodes (SF.forest.tree r).depth).card) :
    lin.u r i ≤ sortedPosProb SF (lin.reSortedNonlinear SF) r i := by
  rcases isLinearKappaAuxFeasible_iff.mp haux with ⟨hasgn, hub, _, _⟩
  let M := (leafNodes (SF.forest.tree r).depth).card
  let iFin : Fin M := ⟨i, hi⟩
  let σ := leafAssignmentEquiv hasgn r
  let τ := sortingLeafEquiv SF lin.nonlinear.base r
  let A₁ : Finset (Fin M) := Finset.univ.filter fun j : Fin M ↦ iFin ≤ j
  let A₂ : Finset (Fin M) := Finset.univ.filter fun j : Fin M ↦ j ≤ iFin
  have hunion : A₁ ∪ A₂ = Finset.univ := by
    ext j; simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ le_total iFin j⟩
  have hinter : A₁ ∩ A₂ = {iFin} := by
    ext j; simp only [A₁, A₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
  have hcards : A₁.card + A₂.card = M + 1 := by
    have h := Finset.card_union_add_card_inter A₁ A₂
    rw [hunion, hinter, Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at h
    exact h.symm
  let S₁ : Finset (Fin M) := A₁.map (σ.trans τ.symm).toEmbedding
  have hnotdisj : ¬ Disjoint S₁ A₂ := fun hdisj ↦ by
    have hle : (S₁ ∪ A₂).card ≤ M := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (S₁ ∪ A₂)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hcards] at hle; omega
  rw [Finset.disjoint_left] at hnotdisj; push Not at hnotdisj
  rcases hnotdisj with ⟨j₂, hj₂S₁, hj₂A₂⟩
  rcases Finset.mem_map.mp hj₂S₁ with ⟨j₁, hj₁A₁, hπ⟩
  have hστ : σ j₁ = τ j₂ := (Equiv.symm_apply_eq τ).mp hπ
  have hu_step := u_mono_of_aux haux (Finset.mem_filter.mp hj₁A₁).2 j₁.2
  have h1 := hub r j₁.1 (Finset.mem_range.mpr j₁.2) (σ j₁).1 (σ j₁).2
  rw [leafAssignmentEquiv_alpha_eq_one hasgn r j₁, hστ] at h1
  have hsort_step := sortingLeafEquiv_theta_mono SF lin.nonlinear.base r
    (Finset.mem_filter.mp hj₂A₂).2
  rw [KappaPathLinearCandidate.reSortedNonlinear_def,
    sortedPosProb_sortingAlpha SF lin.nonlinear.base r hi]
  linarith

/-- Under $k(r) < |\mathcal{L}_{D_r}|$ and $0 \le u_{k(r)}^r$, re-sorting dominates
`kappaPathProbObj`. -/
theorem kappaPathProbObj_le_reSortedNonlinear [Fintype R_idx] {SF : StochasticForest R_idx J K}
    {k : R_idx → ℕ} {μ : ℝ} {lin : KappaPathLinearCandidate R_idx J}
    (hk : ∀ r, k r < (leafNodes (SF.forest.tree r).depth).card)
    (hnonneg : ∀ r, 0 ≤ lin.u r (k r)) (haux : IsLinearKappaAuxFeasible SF k μ lin) :
    kappaPathProbObj k lin ≤ kappaPathNonlinearProbObj SF k (lin.reSortedNonlinear SF) := by
  rw [kappaPathProbObj_apply, kappaPathNonlinearProbObj_apply]
  exact Finset.prod_le_prod₀ (fun r _ ↦ hnonneg r) fun r _ ↦
    u_le_sortedPosProb_reSortedNonlinear haux r (hk r)

/-- Under $k(r) < |\mathcal{L}_{D_r}|$, `HasPosKappaLinearFactors` transfers to
`reSortedNonlinear`. -/
theorem hasPosKappaNonlinearFactors_reSortedNonlinear {SF : StochasticForest R_idx J K}
    {k : R_idx → ℕ} {μ : ℝ} {lin : KappaPathLinearCandidate R_idx J}
    (hk : ∀ r, k r < (leafNodes (SF.forest.tree r).depth).card)
    (haux : IsLinearKappaAuxFeasible SF k μ lin) (hpos : HasPosKappaLinearFactors k lin) :
    HasPosKappaNonlinearFactors SF k (lin.reSortedNonlinear SF) :=
  hasPosKappaNonlinearFactors_iff.mpr fun r ↦ (hasPosKappaLinearFactors_iff.mp hpos r).trans_le
    (u_le_sortedPosProb_reSortedNonlinear haux r (hk r))

/-- Under $k(r) < |\mathcal{L}_{D_r}|$ and `HasPosKappaLinearFactors`, re-sorting dominates
`kappaPathLogObj`. -/
theorem kappaPathLogObj_le_reSortedNonlinear [Fintype R_idx] {SF : StochasticForest R_idx J K}
    {k : R_idx → ℕ} {μ : ℝ} {lin : KappaPathLinearCandidate R_idx J}
    (hk : ∀ r, k r < (leafNodes (SF.forest.tree r).depth).card)
    (haux : IsLinearKappaAuxFeasible SF k μ lin) (hpos : HasPosKappaLinearFactors k lin) :
    kappaPathLogObj k lin ≤ kappaPathNonlinearLogObj SF k (lin.reSortedNonlinear SF) := by
  rw [kappaPathLogObj_apply, kappaPathNonlinearLogObj_apply]
  exact Finset.sum_le_sum fun r _ ↦ Real.log_le_log (hasPosKappaLinearFactors_iff.mp hpos r)
    (u_le_sortedPosProb_reSortedNonlinear haux r (hk r))

end KappaPathAuxDominance

section KappaPathFullEquivalence

variable {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J] [DecidableEq K]

/-- `toLinearCandidate` maps feasible nonlinear $\kappa$-path candidates to feasible linearized
ones. -/
theorem isKappaPathLinearFeasible_toLinearCandidate {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {μ : ℝ}
    {cand : KappaPathNonlinearCandidate R_idx J}
    (h : IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand) :
    IsKappaPathLinearFeasible SF ε kStar reqVotes k μ (cand.toLinearCandidate SF) := by
  rcases isKappaPathNonlinearFeasible_iff.mp h with ⟨hmax, hasgn, hsort, hthr⟩
  have hunit := (isThetaBoundFeasible_iff.mp (isMaxPathFeasible_iff.mp hmax).2.2.2.2.2.2).2
  exact isKappaPathLinearFeasible_iff.mpr
    ⟨hmax, isLinearKappaAuxFeasible_toLinearCandidate hasgn hsort hthr hunit⟩

/-- `toLinearCandidate` maps repaired feasible nonlinear $\kappa$-path candidates to repaired
linearized ones. -/
theorem isRepairedKappaPathLinearFeasible_toLinearCandidate {SF : StochasticForest R_idx J K}
    {ε : ℝ} {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {μ : ℝ}
    {cand : KappaPathNonlinearCandidate R_idx J}
    (h : IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand) :
    IsRepairedKappaPathLinearFeasible SF ε kStar reqVotes k μ (cand.toLinearCandidate SF) := by
  rcases isRepairedKappaPathNonlinearFeasible_iff.mp h with ⟨hmax, hasgn, hsort, hthr⟩
  have hunit :=
    (isRepairedThetaBoundFeasible_iff.mp (isRepairedMaxPathFeasible_iff.mp hmax).2.2.2.2.2.2).2
  exact isRepairedKappaPathLinearFeasible_iff.mpr
    ⟨hmax, isLinearKappaAuxFeasible_toLinearCandidate hasgn hsort hthr hunit⟩

/-- `reSortedNonlinear` maps feasible linearized $\kappa$-path candidates ($k(r) \le
|\mathcal{L}|$) to feasible nonlinear ones. -/
theorem isKappaPathNonlinearFeasible_reSortedNonlinear {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {μ : ℝ} {lin : KappaPathLinearCandidate R_idx J}
    (hk : ∀ r, k r ≤ (leafNodes (SF.forest.tree r).depth).card)
    (h : IsKappaPathLinearFeasible SF ε kStar reqVotes k μ lin) :
    IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ (lin.reSortedNonlinear SF) := by
  rcases isKappaPathLinearFeasible_iff.mp h with ⟨hmax, haux⟩
  rw [isKappaPathNonlinearFeasible_iff, KappaPathLinearCandidate.reSortedNonlinear_def]
  refine ⟨hmax, isLeafAssignmentFeasible_sortingAlpha SF lin.nonlinear.base,
    isNonlinearSortingFeasible_sortingAlpha SF lin.nonlinear.base,
    isNonlinearThresholdFeasible_iff.mpr fun r ↦ ?_⟩
  refine ((isLinearKappaAuxFeasible_iff.mp haux).2.2.2 r).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  exact u_le_sortedPosProb_reSortedNonlinear haux r
    (lt_of_lt_of_le (Finset.mem_range.mp hi) (hk r))

/-- `reSortedNonlinear` maps repaired feasible linearized $\kappa$-path candidates
($k(r) \le |\mathcal{L}|$) to repaired feasible nonlinear ones. -/
theorem isRepairedKappaPathNonlinearFeasible_reSortedNonlinear {SF : StochasticForest R_idx J K}
    {ε : ℝ} {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {μ : ℝ}
    {lin : KappaPathLinearCandidate R_idx J}
    (hk : ∀ r, k r ≤ (leafNodes (SF.forest.tree r).depth).card)
    (h : IsRepairedKappaPathLinearFeasible SF ε kStar reqVotes k μ lin) :
    IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ (lin.reSortedNonlinear SF) := by
  rcases isRepairedKappaPathLinearFeasible_iff.mp h with ⟨hmax, haux⟩
  rw [isRepairedKappaPathNonlinearFeasible_iff, KappaPathLinearCandidate.reSortedNonlinear_def]
  refine ⟨hmax, isLeafAssignmentFeasible_sortingAlpha SF lin.nonlinear.base,
    isNonlinearSortingFeasible_sortingAlpha SF lin.nonlinear.base,
    isNonlinearThresholdFeasible_iff.mpr fun r ↦ ?_⟩
  refine ((isLinearKappaAuxFeasible_iff.mp haux).2.2.2 r).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  exact u_le_sortedPosProb_reSortedNonlinear haux r
    (lt_of_lt_of_le (Finset.mem_range.mp hi) (hk r))

/-- Every nonlinear $\kappa$-path logarithmic optimizer lifts via `toLinearCandidate` to a
linearized $\kappa$-path logarithmic optimizer. -/
theorem IsOptimalKappaPathNonlinearLog.toLinearCandidate {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {μ : ℝ}
    {candStar : KappaPathNonlinearCandidate R_idx J}
    (hk : ∀ r, k r < (leafNodes (SF.forest.tree r).depth).card)
    (hopt : IsOptimalKappaPathNonlinearLog SF ε kStar reqVotes k μ candStar) :
    IsOptimalKappaPathLinearLog SF ε kStar reqVotes k μ (candStar.toLinearCandidate SF) := by
  obtain ⟨hfS, hpS, hmax⟩ := isOptimalKappaPathNonlinearLog_iff.mp hopt
  refine isOptimalKappaPathLinearLog_iff.mpr ⟨isKappaPathLinearFeasible_toLinearCandidate hfS,
    (hasPosKappaLinearFactors_toLinearCandidate SF k candStar).mpr hpS, fun lin hfl hpl ↦ ?_⟩
  rw [kappaPathLogObj_toLinearCandidate]
  have haux := (isKappaPathLinearFeasible_iff.mp hfl).2
  exact (kappaPathLogObj_le_reSortedNonlinear hk haux hpl).trans
    (hmax _ (isKappaPathNonlinearFeasible_reSortedNonlinear (fun r ↦ (hk r).le) hfl)
      (hasPosKappaNonlinearFactors_reSortedNonlinear hk haux hpl))

/-- Re-sorting any linearized $\kappa$-path logarithmic optimizer yields a nonlinear optimizer with
identical logarithmic and multiplicative objective values. -/
theorem IsOptimalKappaPathLinearLog.reSortedNonlinear_optimal {SF : StochasticForest R_idx J K}
    {ε : ℝ} {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {μ : ℝ}
    {linStar : KappaPathLinearCandidate R_idx J}
    (hk : ∀ r, k r < (leafNodes (SF.forest.tree r).depth).card)
    (hopt : IsOptimalKappaPathLinearLog SF ε kStar reqVotes k μ linStar) :
    IsOptimalKappaPathNonlinearLog SF ε kStar reqVotes k μ (linStar.reSortedNonlinear SF) ∧
      kappaPathLogObj k linStar =
        kappaPathNonlinearLogObj SF k (linStar.reSortedNonlinear SF) ∧
      kappaPathProbObj k linStar =
        kappaPathNonlinearProbObj SF k (linStar.reSortedNonlinear SF) := by
  obtain ⟨hflS, hplS, hmax⟩ := isOptimalKappaPathLinearLog_iff.mp hopt
  have hauxS := (isKappaPathLinearFeasible_iff.mp hflS).2
  have hfnS := isKappaPathNonlinearFeasible_reSortedNonlinear (fun r ↦ (hk r).le) hflS
  have hpnS := hasPosKappaNonlinearFactors_reSortedNonlinear hk hauxS hplS
  have hle := kappaPathLogObj_le_reSortedNonlinear hk hauxS hplS
  have hge : kappaPathNonlinearLogObj SF k (linStar.reSortedNonlinear SF) ≤
      kappaPathLogObj k linStar := by
    rw [← kappaPathLogObj_toLinearCandidate]
    exact hmax _ (isKappaPathLinearFeasible_toLinearCandidate hfnS)
      ((hasPosKappaLinearFactors_toLinearCandidate SF k _).mpr hpnS)
  have heqLog := le_antisymm hle hge
  have heqProb : kappaPathProbObj k linStar =
      kappaPathNonlinearProbObj SF k (linStar.reSortedNonlinear SF) := by
    have h1 := (kappaPathLogObj_eq_log_kappaPathProbObj hplS).symm.trans
      (heqLog.trans (kappaPathNonlinearLogObj_eq_log_kappaPathNonlinearProbObj hpnS))
    exact Real.log_injOn_pos (kappaPathProbObj_pos hplS) (kappaPathNonlinearProbObj_pos hpnS) h1
  refine ⟨isOptimalKappaPathNonlinearLog_iff.mpr ⟨hfnS, hpnS, fun c hfc hpc ↦ ?_⟩, heqLog, heqProb⟩
  rw [← heqLog, ← kappaPathLogObj_toLinearCandidate]
  exact hmax _ (isKappaPathLinearFeasible_toLinearCandidate hfc)
    ((hasPosKappaLinearFactors_toLinearCandidate SF k c).mpr hpc)

/-- Exact optimizer equivalence between nonlinear and linearized $\kappa$-path logarithmic
formulations. -/
theorem isOptimalKappaPathNonlinearLog_iff_toLinearCandidate {SF : StochasticForest R_idx J K}
    {ε : ℝ} {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {μ : ℝ}
    {cand : KappaPathNonlinearCandidate R_idx J}
    (hk : ∀ r, k r < (leafNodes (SF.forest.tree r).depth).card)
    (hfeas : IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand)
    (hpos : HasPosKappaNonlinearFactors SF k cand) :
    IsOptimalKappaPathNonlinearLog SF ε kStar reqVotes k μ cand ↔
      IsOptimalKappaPathLinearLog SF ε kStar reqVotes k μ (cand.toLinearCandidate SF) := by
  refine ⟨IsOptimalKappaPathNonlinearLog.toLinearCandidate hk, fun hopt ↦ ?_⟩
  obtain ⟨_, _, hmax⟩ := isOptimalKappaPathLinearLog_iff.mp hopt
  refine isOptimalKappaPathNonlinearLog_iff.mpr ⟨hfeas, hpos, fun c hfc hpc ↦ ?_⟩
  simpa [kappaPathLogObj_toLinearCandidate] using hmax (c.toLinearCandidate SF)
    (isKappaPathLinearFeasible_toLinearCandidate hfc)
    ((hasPosKappaLinearFactors_toLinearCandidate SF k c).mpr hpc)

/-- Exact optimizer equivalence between repaired nonlinear and linearized $\kappa$-path logarithmic
formulations. -/
theorem isOptimalRepairedKappaPathNonlinearLog_iff_toLinearCandidate
    {SF : StochasticForest R_idx J K} {ε : ℝ} {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {μ : ℝ}
    {cand : KappaPathNonlinearCandidate R_idx J}
    (hk : ∀ r, k r < (leafNodes (SF.forest.tree r).depth).card)
    (hfeas : IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand)
    (hpos : HasPosKappaNonlinearFactors SF k cand) :
    IsOptimalRepairedKappaPathNonlinearLog SF ε kStar reqVotes k μ cand ↔
      IsOptimalRepairedKappaPathLinearLog SF ε kStar reqVotes k μ (cand.toLinearCandidate SF) := by
  rw [isOptimalRepairedKappaPathNonlinearLog_iff, isOptimalRepairedKappaPathLinearLog_iff]
  have hposL := (hasPosKappaLinearFactors_toLinearCandidate SF k cand).mpr hpos
  refine ⟨fun ⟨_, _, hmax⟩ ↦ ⟨isRepairedKappaPathLinearFeasible_toLinearCandidate hfeas, hposL,
      fun lin hfl hpl ↦ ?_⟩,
    fun ⟨_, _, hmax⟩ ↦ ⟨hfeas, hpos, fun c hfc hpc ↦ ?_⟩⟩
  · rw [kappaPathLogObj_toLinearCandidate]
    have haux := (isRepairedKappaPathLinearFeasible_iff.mp hfl).2
    exact (kappaPathLogObj_le_reSortedNonlinear hk haux hpl).trans
      (hmax _ (isRepairedKappaPathNonlinearFeasible_reSortedNonlinear (fun r ↦ (hk r).le) hfl)
        (hasPosKappaNonlinearFactors_reSortedNonlinear hk haux hpl))
  · simpa [kappaPathLogObj_toLinearCandidate] using hmax (c.toLinearCandidate SF)
      (isRepairedKappaPathLinearFeasible_toLinearCandidate hfc)
      ((hasPosKappaLinearFactors_toLinearCandidate SF k c).mpr hpc)

end KappaPathFullEquivalence

section NonVacuityWitness

/-- Concrete 3-tree depth-2 stochastic ensemble on `Fin 2` features and `Bool` classes in which
trees `0` and `1` vote `true` at leaf `3` and tree `2` votes `false` at leaf `3`. -/
noncomputable def robustWitnessForest : StochasticForest (Fin 3) (Fin 2) Bool where
  forest :=
    { tree := fun r ↦
        { depth := 2, splitVar := fun t ↦ if t = 0 then 0 else 1, threshold := fun _ ↦ 1 / 2
          leafClass := fun l ↦ if r = 2 then decide (l = 5 ∨ l = 6) else decide (l = 3 ∨ l = 4) }
      weight := fun _ ↦ 1 }
  maxUnitEffort := 1
  budget := 9
  baseProb := fun _ _ _ ↦ 1 / 2
  effortProb := fun _ _ _ _ ↦ 1 / 2
lemma robustWitnessForest_def : robustWitnessForest =
    { forest :=
        { tree := fun r ↦
            { depth := 2, splitVar := fun t ↦ if t = 0 then 0 else 1, threshold := fun _ ↦ 1 / 2
              leafClass := fun l ↦
                if r = 2 then decide (l = 5 ∨ l = 6) else decide (l = 3 ∨ l = 4) }
          weight := fun _ ↦ 1 }
      maxUnitEffort := 1, budget := 9, baseProb := fun _ _ _ ↦ 1 / 2
      effortProb := fun _ _ _ _ ↦ 1 / 2 } := by rfl

/-- Underlying `MaxPathCandidate` for the 3-tree depth-2 non-vacuity witness. -/
noncomputable def robustWitnessBaseCandidate : MaxPathCandidate (Fin 3) (Fin 2) where
  x := fun _ ↦ 0
  z := fun _ l ↦ if l = 3 then 1 else 0
  beta := fun _ _ e ↦ if e = 1 then 1 else 0
  gamma := fun _ ↦ 0
  theta := fun r _ ↦ if r = 2 then 1 else 1 / 4
lemma robustWitnessBaseCandidate_def : robustWitnessBaseCandidate =
    { x := fun _ ↦ 0, z := fun _ l ↦ if l = 3 then 1 else 0
      beta := fun _ _ e ↦ if e = 1 then 1 else 0, gamma := fun _ ↦ 0
      theta := fun r _ ↦ if r = 2 then 1 else 1 / 4 } := by rfl

/-- Explicit nonlinear $\kappa$-path witness candidate equipped with `sortingAlpha`. -/
noncomputable def robustWitnessNonlinearCandidate : KappaPathNonlinearCandidate (Fin 3) (Fin 2) :=
  ⟨robustWitnessBaseCandidate, sortingAlpha robustWitnessForest robustWitnessBaseCandidate⟩
lemma robustWitnessNonlinearCandidate_def : robustWitnessNonlinearCandidate =
    ⟨robustWitnessBaseCandidate,
      sortingAlpha robustWitnessForest robustWitnessBaseCandidate⟩ := by rfl

/-- Explicit linearized $\kappa$-path witness candidate induced from the nonlinear witness. -/
noncomputable def robustWitnessLinearCandidate : KappaPathLinearCandidate (Fin 3) (Fin 2) :=
  robustWitnessNonlinearCandidate.toLinearCandidate robustWitnessForest
lemma robustWitnessLinearCandidate_def : robustWitnessLinearCandidate =
    robustWitnessNonlinearCandidate.toLinearCandidate robustWitnessForest := by rfl

private lemma witness_leafNodes : leafNodes 2 = ({3, 4, 5, 6} : Finset ℕ) := by decide
private lemma witness_branchNodes : branchNodes 2 = ({0, 1, 2} : Finset ℕ) := by decide
private lemma witness_rightAncestors_3 : rightAncestors 2 3 = ∅ := by
  rw [rightAncestors_def]; decide

private lemma witness_classLeaves_true (r : Fin 3) :
    (robustWitnessForest.forest.tree r).classLeaves true =
      if r = 2 then ({5, 6} : Finset ℕ) else ({3, 4} : Finset ℕ) := by
  ext l; split_ifs with hr <;>
    simp only [UnivariateTree.mem_classLeaves, mem_leafNodes, robustWitnessForest_def, hr,
      ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq] <;>
    norm_num <;> omega

private lemma witness_classLeaves_false (r : Fin 3) :
    (robustWitnessForest.forest.tree r).classLeaves false =
      if r = 2 then ({3, 4} : Finset ℕ) else ({5, 6} : Finset ℕ) := by
  ext l; split_ifs with hr <;>
    simp only [UnivariateTree.mem_classLeaves, mem_leafNodes, robustWitnessForest_def, hr,
      ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, decide_eq_false_iff_not, not_or] <;>
    norm_num <;> omega

private lemma witness_favorableVote (r : Fin 3) :
    favorableTreeVote robustWitnessForest.forest true robustWitnessBaseCandidate.z r =
      if r = 2 then 0 else 1 := by
  rw [favorableTreeVote_apply, witness_classLeaves_true]
  split_ifs <;> simp [robustWitnessBaseCandidate_def]

private lemma witness_sortedPosProb (r : Fin 3) {i : ℕ} (hi : i < 4) :
    sortedPosProb robustWitnessForest robustWitnessNonlinearCandidate r i =
      if r = 2 then 1 else 1 / 4 := by
  have hcard : i < (leafNodes (robustWitnessForest.forest.tree r).depth).card := by
    have hd : (robustWitnessForest.forest.tree r).depth = 2 := by rfl
    rw [hd, witness_leafNodes]; simpa using hi
  rw [robustWitnessNonlinearCandidate_def,
    sortedPosProb_sortingAlpha robustWitnessForest robustWitnessBaseCandidate r hcard]
  simp [robustWitnessBaseCandidate_def]

/-- `robustWitnessForest` has unit-interval branch probabilities, zero-effort consistency, unit
weights, and threshold margin $\varepsilon = 1 / 4$. -/
theorem robustWitnessForest_valid :
    robustWitnessForest.HasUnitBranchProbs ∧ robustWitnessForest.HasBaseEffortZero ∧
      robustWitnessForest.forest.HasUnitWeights ∧
      robustWitnessForest.forest.HasThresholdMargin (1 / 4) := by
  rw [StochasticForest.hasUnitBranchProbs_iff, StochasticForest.hasBaseEffortZero_iff,
    WeightedForest.hasUnitWeights_iff, WeightedForest.hasThresholdMargin_iff]
  refine ⟨⟨fun _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ _ ↦ ?_⟩,
    fun _ _ _ _ _ ↦ by simp [robustWitnessForest_def],
    fun _ ↦ by simp [robustWitnessForest_def],
    fun _ _ _ _ _ ↦ by norm_num [robustWitnessForest_def]⟩ <;>
  · rw [isUnitIntervalVal_iff]; norm_num [robustWitnessForest_def]

/-- `robustWitnessNonlinearCandidate` is `IsRepairedKappaPathNonlinearFeasible` at rank $k = 1$
($\kappa = 2$ of $4$ leaves), $\mu = 1 / 4$, $\varepsilon = 1 / 4$, and `reqVotes = 2`. -/
theorem robustWitness_nonlinearFeasible :
    IsRepairedKappaPathNonlinearFeasible robustWitnessForest (1 / 4) true 2 (fun _ ↦ 1) (1 / 4)
      robustWitnessNonlinearCandidate := by
  have hdepth : ∀ r : Fin 3, (robustWitnessForest.forest.tree r).depth = 2 := fun _ ↦ rfl
  have hiic : Finset.Iic (1 : ℕ) = ({0, 1} : Finset ℕ) := by decide
  have hmax : robustWitnessForest.maxUnitEffort = 1 := by rfl
  rw [isRepairedKappaPathNonlinearFeasible_iff, robustWitnessNonlinearCandidate_def]
  refine ⟨isRepairedMaxPathFeasible_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    isLeafAssignmentFeasible_sortingAlpha _ _, isNonlinearSortingFeasible_sortingAlpha _ _, ?_⟩
  · rw [isDistanceFSFeasible_iff]; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isLeftSplitFeasible_iff]; intro _ _ _ _ _
      simp [robustWitnessBaseCandidate_def, robustWitnessForest_def]; norm_num
    · rw [isRightSplitFeasible_iff]; intro r l _ t htR
      by_cases hl3 : l = 3
      · subst hl3; rw [hdepth, witness_rightAncestors_3] at htR
        exact absurd htR (Finset.notMem_empty t)
      · simp [robustWitnessBaseCandidate_def, hl3]
    · rw [isLeafSimplexFeasible_iff]; refine ⟨fun r ↦ ?_, fun _ _ _ ↦ ?_⟩
      · rw [hdepth, witness_leafNodes]; simp [robustWitnessBaseCandidate_def]
      · simp only [MaxPathCandidate.toDistanceCandidate_z, robustWitnessBaseCandidate_def]
        split_ifs <;> [exact isBinaryVal_one; exact isBinaryVal_zero]
    · rw [isMajorityVoteFeasible_iff]; intro k hk; cases k
      · simp_rw [witness_classLeaves_false, witness_classLeaves_true]
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        simp [robustWitnessForest_def, robustWitnessBaseCandidate_def]
      · exact absurd rfl hk
  · rw [isEffortSimplexFeasible_iff]; refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ _ _ ↦ ?_⟩
    · rw [hmax, hiic]; simp [robustWitnessBaseCandidate_def]
    · simp only [robustWitnessBaseCandidate_def]
      split_ifs <;> [exact isBinaryVal_one; exact isBinaryVal_zero]
  · rw [isEffortConsistent_iff]; intro _ _ _ _ _ _ _ _ _; simp [robustWitnessBaseCandidate_def]
  · rw [isEffortBudgetFeasible_iff, effortBudgetSum_apply]
    have hterm : ∀ r : Fin 3, ∀ t ∈ branchNodes (robustWitnessForest.forest.tree r).depth,
        (∑ e ∈ Finset.Iic robustWitnessForest.maxUnitEffort,
          ((e : ℝ) * robustWitnessBaseCandidate.beta r t e) /
            (robustWitnessForest.forest.nodeVarOccurrences r t : ℝ)) ≤ 1 := fun r t ht ↦ by
      have hbpos : (1 : ℝ) ≤ (robustWitnessForest.forest.nodeVarOccurrences r t : ℝ) :=
        Nat.one_le_cast.mpr (WeightedForest.nodeVarOccurrences_pos _ r ht)
      rw [hmax, hiic]; simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one,
        not_false_eq_true, Finset.sum_singleton, robustWitnessBaseCandidate_def]
      norm_num; exact inv_le_one_of_one_le₀ hbpos
    calc
      ∑ r : Fin 3, ∑ t ∈ branchNodes (robustWitnessForest.forest.tree r).depth, _
          ≤ ∑ r : Fin 3, ∑ _t ∈ branchNodes (robustWitnessForest.forest.tree r).depth, (1 : ℝ) :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum (hterm r)
      _ ≤ robustWitnessForest.budget := by
        simp only [hdepth, witness_branchNodes]; norm_num [robustWitnessForest_def]
  · rw [isNonEssentialVoteFeasible_iff]; refine ⟨fun r ↦ ?_, fun _ ↦ isBinaryVal_zero⟩
    rw [witness_favorableVote]; simp only [robustWitnessBaseCandidate_def]
    split_ifs <;> norm_num
  · rw [isNonEssentialCountFeasible_iff, totalFavorableVotes_apply]
    simp only [witness_favorableVote]; rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [robustWitnessBaseCandidate_def]; norm_num
  · rw [isRepairedThetaBoundFeasible_iff]; refine ⟨fun r l hl ↦ ?_, fun _ _ _ ↦ ?_⟩
    · have hp : robustWitnessForest.leafPathProb robustWitnessBaseCandidate.beta r l = 1 / 4 := by
        have hcard : (ancestors (robustWitnessForest.forest.tree r).depth l).card = 2 := by
          rw [hdepth] at hl ⊢; rw [witness_leafNodes] at hl
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl | rfl <;> (rw [ancestors_def]; decide)
        have hbr : ∀ t ∈ ancestors (robustWitnessForest.forest.tree r).depth l,
            robustWitnessForest.effectiveBranchProb robustWitnessBaseCandidate.beta r l t =
              1 / 2 := fun t _ ↦ by
          rw [StochasticForest.effectiveBranchProb_apply, hmax, hiic]
          simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
            Finset.sum_singleton, robustWitnessBaseCandidate_def, robustWitnessForest_def]
          norm_num
        rw [StochasticForest.leafPathProb_apply, Finset.prod_congr rfl hbr, Finset.prod_const,
          hcard]; norm_num
      have hγ : robustWitnessBaseCandidate.gamma r = 0 := by rfl
      have hm := UnivariateTree.leafClassMismatch_nonneg
        (robustWitnessForest.forest.tree r) true l
      rw [hp, witness_favorableVote, hγ]
      by_cases hr2 : r = 2
      · subst hr2; simp only [robustWitnessBaseCandidate_def, ↓reduceIte]; linarith
      · simp only [robustWitnessBaseCandidate_def, hr2, ↓reduceIte]; linarith
    · simp only [robustWitnessBaseCandidate_def]
      split_ifs <;> rw [isUnitIntervalVal_iff] <;> norm_num
  · rw [isNonlinearThresholdFeasible_iff]; intro r
    rw [← robustWitnessNonlinearCandidate_def, Finset.sum_range_one,
      witness_sortedPosProb r (by decide)]
    split_ifs <;> norm_num

/-- `robustWitnessNonlinearCandidate` has strictly positive nonlinear factors at rank $k = 1$. -/
theorem robustWitness_posNonlinearFactors :
    HasPosKappaNonlinearFactors robustWitnessForest (fun _ ↦ 1)
      robustWitnessNonlinearCandidate := by
  rw [hasPosKappaNonlinearFactors_iff]; intro r
  rw [witness_sortedPosProb r (by decide)]; split_ifs <;> norm_num

/-- Joint intended-domain non-vacuity witness inhabiting both repaired $\kappa$-path models and
positivity guards simultaneously. -/
theorem robustWitness_joint :
    IsRepairedKappaPathNonlinearFeasible robustWitnessForest (1 / 4) true 2 (fun _ ↦ 1) (1 / 4)
        robustWitnessNonlinearCandidate ∧
      HasPosKappaNonlinearFactors robustWitnessForest (fun _ ↦ 1)
        robustWitnessNonlinearCandidate ∧
      IsRepairedKappaPathLinearFeasible robustWitnessForest (1 / 4) true 2 (fun _ ↦ 1) (1 / 4)
        robustWitnessLinearCandidate ∧
      HasPosKappaLinearFactors (fun _ ↦ 1) robustWitnessLinearCandidate :=
  ⟨robustWitness_nonlinearFeasible, robustWitness_posNonlinearFactors,
    robustWitnessLinearCandidate_def ▸
      isRepairedKappaPathLinearFeasible_toLinearCandidate robustWitness_nonlinearFeasible,
    robustWitnessLinearCandidate_def ▸
      (hasPosKappaLinearFactors_toLinearCandidate robustWitnessForest (fun _ ↦ 1)
        robustWitnessNonlinearCandidate).mpr robustWitness_posNonlinearFactors⟩

end NonVacuityWitness

end Papers.arxiv_2412_03722
