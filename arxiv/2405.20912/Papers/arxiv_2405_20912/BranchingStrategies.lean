module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Hagn, Rainer Kolisch, Giacomo
   Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch Approach for Optimizing Team
   Formation and Routing for Airport Baggage Handling Tasks with Stochastic Travel Times",
   arXiv:2405.20912 (v1), https://arxiv.org/abs/2405.20912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2405_20912.AccelerationStrategies
public import Papers.arxiv_2405_20912.Defs
public import Papers.arxiv_2405_20912.FinDist
public import Papers.arxiv_2405_20912.MasterProblems
public import Papers.arxiv_2405_20912.StochasticOrder
public import Papers.arxiv_2405_20912.StochasticTiming

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hierarchical Branching Rules 1 and 2

Formalization under standard Lean axioms of Rules 1 and 2 from Section 5.5 of Hagn, Kolisch,
Dall'Olio, and Weltge
(`arXiv:2405.20912v1`).

## Main declarations

- `Papers.arxiv_2405_20912.fracRoutes`, `Papers.arxiv_2405_20912.branchFinishTimes`,
  `Papers.arxiv_2405_20912.branchSelectedTasks`, `Papers.arxiv_2405_20912.finsetMedian`,
  `Papers.arxiv_2405_20912.branchCutoffTime`,
  `Papers.arxiv_2405_20912.unique_cover_route_eq`,
  `Papers.arxiv_2405_20912.branchSelectedTasks_zero_stdDev_forces_card_le_one`,
  `Papers.arxiv_2405_20912.trivial_branch_of_branchFinishTimes_card_le_one`,
  `Papers.arxiv_2405_20912.nontrivial_branch_at_branchCutoffTime_of_two_le_card`: Rule 1
  branching on $\omega_\gamma$-scenario task finish times, selected task set
  $\mathcal{I}^{\mathrm{F}}$, median cutoff
  $\tau^* = \lfloor M(\mathcal{B}^{\mathrm{F}}(i^*)) \rfloor$, zero-standard-deviation
  triviality, and separation when $|\mathcal{B}_U^{\mathrm{F}}(i^*)| \ge 2$.
- `Papers.arxiv_2405_20912.tourActiveAt`, `Papers.arxiv_2405_20912.tourCountAt`,
  `Papers.arxiv_2405_20912.isFeasibleAMP_satisfies_tourCount_branch`,
  `Papers.arxiv_2405_20912.tourActiveAt_eq_sum_arcIndicators`: Rule 2 branching on active tour
  counts (`\eqref{branching:vehicle_cnt}`) and telescoping dynamic arc-cost indicator
  decomposition (repairing the display subscript typo $F_{v'}^L < \tau^* \le F_{v'}^L$ into
  $[\mathrm{tl}, F_0]$, $(F_m, F_{m+1}]$, and $(F_n, \mathrm{tr}]$).

## Source correspondence

- `main.tex` (`\label{section:branching_strategies}`,
  `\eqref{branching:vehicle_cnt}`, `arXiv:2405.20912v1`).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Section 5.5 Rule 1: Branching on Task Finish Times -/

section TaskFinishBranching

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P)

/-- The $\omega_\gamma$-scenario finish time $F_i^{r,q}(\omega_\gamma)$ of task `i` along `tr`. -/
noncomputable def routeTaskFinishTime (tr : TeamRoute P M) (i : Fin P.numTasks) : ℕ :=
  match (M.routeStepRecords tr.route tr.profile tr.leaveTime).find? (fun rec ↦ rec.task == i)
  with
  | some rec => rec.qTime
  | none => 0

theorem routeTaskFinishTime_def (tr : TeamRoute P M) (i : Fin P.numTasks) :
    routeTaskFinishTime P M tr i =
      match (M.routeStepRecords tr.route tr.profile tr.leaveTime).find?
        (fun rec ↦ rec.task == i) with
      | some rec => rec.qTime
      | none => 0 := by rfl

/-- Finite set $\mathcal{R}_{\mathrm{F}}$ of team routes taking non-integer values in `lam`. -/
noncomputable def fracRoutes (lam : TeamRoute P M →₀ ℝ) : Finset (TeamRoute P M) :=
  @Finset.filter _ (fun tr ↦ ¬ ∃ z : ℤ, (z : ℝ) = lam tr) (Classical.decPred _) lam.support

theorem fracRoutes_def (lam : TeamRoute P M →₀ ℝ) :
    fracRoutes P M lam =
      @Finset.filter _ (fun tr ↦ ¬ ∃ z : ℤ, (z : ℝ) = lam tr) (Classical.decPred _) lam.support :=
  by rfl

@[simp, grind =]
theorem mem_fracRoutes_iff (lam : TeamRoute P M →₀ ℝ) (tr : TeamRoute P M) :
    tr ∈ fracRoutes P M lam ↔ ¬ ∃ z : ℤ, (z : ℝ) = lam tr := by
  rw [fracRoutes_def, @Finset.mem_filter, Finsupp.mem_support_iff, and_iff_right_iff_imp]
  exact fun hnot h0 ↦ hnot ⟨0, by rw [h0, Int.cast_zero]⟩

/-- Set $\mathcal{B}_U^{\mathrm{F}}(i)$ of distinct $\omega_\gamma$-scenario finish times of task
`i` across fractional routes visiting `i`. -/
noncomputable def branchFinishTimes (lam : TeamRoute P M →₀ ℝ)
    (i : Fin P.numTasks) : Finset ℕ :=
  ((fracRoutes P M lam).filter fun tr ↦ i ∈ tr.route.taskSet).image
    (routeTaskFinishTime P M · i)

theorem branchFinishTimes_def (lam : TeamRoute P M →₀ ℝ) (i : Fin P.numTasks) :
    branchFinishTimes P M lam i =
      ((fracRoutes P M lam).filter fun tr ↦ i ∈ tr.route.taskSet).image
        (routeTaskFinishTime P M · i) := by rfl

@[simp, grind =]
theorem mem_branchFinishTimes_iff (lam : TeamRoute P M →₀ ℝ) (i : Fin P.numTasks) (t : ℕ) :
    t ∈ branchFinishTimes P M lam i ↔
      ∃ tr ∈ fracRoutes P M lam, i ∈ tr.route.taskSet ∧ routeTaskFinishTime P M tr i = t := by
  rw [branchFinishTimes_def, Finset.mem_image]
  exact ⟨fun ⟨tr, htr, h⟩ ↦ by rw [Finset.mem_filter] at htr; exact ⟨tr, htr.1, htr.2, h⟩,
    fun ⟨tr, hf, hi, h⟩ ↦ ⟨tr, Finset.mem_filter.mpr ⟨hf, hi⟩, h⟩⟩

/-- Maximum cardinality $\max_{j \in \mathcal{I}} |\mathcal{B}_U^{\mathrm{F}}(j)|$ of distinct
fractional finish times over all tasks. -/
noncomputable def maxBranchFinishCard (lam : TeamRoute P M →₀ ℝ) : ℕ :=
  Finset.univ.sup fun j : Fin P.numTasks ↦ (branchFinishTimes P M lam j).card

theorem maxBranchFinishCard_def (lam : TeamRoute P M →₀ ℝ) :
    maxBranchFinishCard P M lam =
      Finset.univ.sup fun j : Fin P.numTasks ↦ (branchFinishTimes P M lam j).card := by rfl

/-- Selected candidate task set $\mathcal{I}^{\mathrm{F}}$ attaining the maximum number of
distinct fractional $\omega_\gamma$-finish times. -/
noncomputable def branchSelectedTasks (lam : TeamRoute P M →₀ ℝ) : Finset (Fin P.numTasks) :=
  Finset.univ.filter fun i : Fin P.numTasks ↦
    (branchFinishTimes P M lam i).card = maxBranchFinishCard P M lam

theorem branchSelectedTasks_def (lam : TeamRoute P M →₀ ℝ) :
    branchSelectedTasks P M lam =
      Finset.univ.filter fun i : Fin P.numTasks ↦
        (branchFinishTimes P M lam i).card = maxBranchFinishCard P M lam := by rfl

@[simp, grind =]
theorem mem_branchSelectedTasks_iff (lam : TeamRoute P M →₀ ℝ) (i : Fin P.numTasks) :
    i ∈ branchSelectedTasks P M lam ↔
      (branchFinishTimes P M lam i).card = maxBranchFinishCard P M lam := by
  rw [branchSelectedTasks_def, Finset.mem_filter]; simp

/-- Whenever `fracRoutes P M lam` is nonempty, `branchSelectedTasks P M lam` is nonempty and every
selected task `i ∈ branchSelectedTasks P M lam` has nonempty `branchFinishTimes`. -/
theorem branchSelectedTasks_nonempty_and_finishTimes_nonempty (lam : TeamRoute P M →₀ ℝ)
    (hfrac : (fracRoutes P M lam).Nonempty) :
    (branchSelectedTasks P M lam).Nonempty ∧
      ∀ i ∈ branchSelectedTasks P M lam, (branchFinishTimes P M lam i).Nonempty := by
  obtain ⟨tr₀, htr₀⟩ := hfrac
  obtain ⟨j₀, hj₀⟩ := tr₀.route.taskSet_nonempty
  have hj₀_ne : (branchFinishTimes P M lam j₀).Nonempty :=
    ⟨routeTaskFinishTime P M tr₀ j₀,
      (mem_branchFinishTimes_iff P M lam j₀ _).mpr ⟨tr₀, htr₀, hj₀, rfl⟩⟩
  have hmax_pos : 1 ≤ maxBranchFinishCard P M lam :=
    (Finset.one_le_card.mpr hj₀_ne).trans
      (Finset.le_sup (f := fun j : Fin P.numTasks ↦ (branchFinishTimes P M lam j).card)
        (Finset.mem_univ j₀))
  have huniv_ne : (Finset.univ : Finset (Fin P.numTasks)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_mem_eq_sup Finset.univ huniv_ne
    (fun j : Fin P.numTasks ↦ (branchFinishTimes P M lam j).card)
  refine ⟨⟨iStar, (mem_branchSelectedTasks_iff P M lam iStar).mpr hiStar.symm⟩, fun i hi ↦ ?_⟩
  rw [mem_branchSelectedTasks_iff] at hi
  exact Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hi ▸ hmax_pos))

/-- Arithmetic mean of a finite set of real numbers. -/
noncomputable def finsetMean (s : Finset ℝ) : ℝ := (∑ x ∈ s, x) / (s.card : ℝ)

theorem finsetMean_def (s : Finset ℝ) : finsetMean s = (∑ x ∈ s, x) / (s.card : ℝ) := by rfl

/-- Standard deviation $\sigma(s)$ of a finite set of real numbers. -/
noncomputable def sampleStdDevFinset (s : Finset ℝ) : ℝ :=
  Real.sqrt ((∑ x ∈ s, (x - finsetMean s) ^ 2) / (s.card : ℝ))

theorem sampleStdDevFinset_def (s : Finset ℝ) :
    sampleStdDevFinset s = Real.sqrt ((∑ x ∈ s, (x - finsetMean s) ^ 2) / (s.card : ℝ)) := by rfl

/-- Nonnegativity of `sampleStdDevFinset`. -/
theorem sampleStdDevFinset_nonneg (s : Finset ℝ) : 0 ≤ sampleStdDevFinset s := Real.sqrt_nonneg _

/-- Median $M(s)$ of a finite set of natural numbers, taking the middle sorted element for odd
cardinality, the average of the two middle sorted elements for positive even cardinality, and `0`
on the empty set. -/
noncomputable def finsetMedian (s : Finset ℕ) : ℝ :=
  let l := s.sort (· ≤ ·)
  if h : 0 < l.length then
    ((l[(l.length - 1) / 2]'(Nat.div_lt_of_lt_mul (by omega)) +
      l[l.length / 2]'(Nat.div_lt_self h (by decide)) : ℕ) : ℝ) / 2
  else 0

theorem finsetMedian_def (s : Finset ℕ) :
    finsetMedian s =
      let l := s.sort (· ≤ ·)
      if h : 0 < l.length then
        ((l[(l.length - 1) / 2]'(Nat.div_lt_of_lt_mul (by omega)) +
          l[l.length / 2]'(Nat.div_lt_self h (by decide)) : ℕ) : ℝ) / 2
      else 0 := by rfl

/-- Nonnegativity of `finsetMedian s`. -/
theorem finsetMedian_nonneg (s : Finset ℕ) : 0 ≤ finsetMedian s := by
  rw [finsetMedian_def]
  dsimp only
  split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · exact le_rfl

/-- Median of a singleton `{a}` equals `a`. -/
@[simp]
theorem finsetMedian_singleton (a : ℕ) : finsetMedian {a} = (a : ℝ) := by
  rw [finsetMedian_def]
  simp only [Finset.sort_singleton, List.length_singleton, Nat.zero_lt_one, ↓reduceDIte]
  have hget : (([a][0]'(by simp)) : ℕ) = a := rfl
  change ((([a][0]'(by simp)) + ([a][0]'(by simp)) : ℕ) : ℝ) / 2 = (a : ℝ)
  rw [hget]
  push_cast; ring

/-- Rule 1 cutoff instant $\tau^* = \lfloor M(\mathcal{B}^{\mathrm{F}}(i^*)) \rfloor$. -/
noncomputable def branchCutoffTime (lam : TeamRoute P M →₀ ℝ) (i : Fin P.numTasks) : ℕ :=
  ⌊finsetMedian (branchFinishTimes P M lam i)⌋₊

theorem branchCutoffTime_def (lam : TeamRoute P M →₀ ℝ) (i : Fin P.numTasks) :
    branchCutoffTime P M lam i = ⌊finsetMedian (branchFinishTimes P M lam i)⌋₊ := by rfl

/-- Left child constraint for Rule 1: routes visiting `i` finish `i` at or before `τ`. -/
def branchTaskFinishLe (i : Fin P.numTasks) (τ : ℕ) (tr : TeamRoute P M) : Prop :=
  i ∈ tr.route.taskSet → routeTaskFinishTime P M tr i ≤ τ

theorem branchTaskFinishLe_def (i : Fin P.numTasks) (τ : ℕ) (tr : TeamRoute P M) :
    branchTaskFinishLe P M i τ tr = (i ∈ tr.route.taskSet → routeTaskFinishTime P M tr i ≤ τ) :=
  by rfl

/-- Right child constraint for Rule 1: routes visiting `i` finish `i` strictly after `τ`. -/
def branchTaskFinishGt (i : Fin P.numTasks) (τ : ℕ) (tr : TeamRoute P M) : Prop :=
  i ∈ tr.route.taskSet → τ < routeTaskFinishTime P M tr i

theorem branchTaskFinishGt_def (i : Fin P.numTasks) (τ : ℕ) (tr : TeamRoute P M) :
    branchTaskFinishGt P M i τ tr = (i ∈ tr.route.taskSet → τ < routeTaskFinishTime P M tr i) :=
  by rfl

/-- Every feasible `TeamRoute` satisfies at least one of the two Rule 1 child conditions. -/
theorem route_satisfies_branchTaskFinish_or (i : Fin P.numTasks) (τ : ℕ) (tr : TeamRoute P M) :
    branchTaskFinishLe P M i τ tr ∨ branchTaskFinishGt P M i τ tr := by
  by_cases hle : routeTaskFinishTime P M tr i ≤ τ
  · exact Or.inl fun _ ↦ hle
  · exact Or.inr fun _ ↦ Nat.not_le.mp hle

/-- In a set-partitioning integer solution, two active routes covering the same task `i` must be
equal. -/
theorem unique_cover_route_eq (lam : TeamRoute P M →₀ ℕ)
    (hpart : ∀ i : Fin P.numTasks,
      (lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) = 1)
    {i : Fin P.numTasks} {tr₁ tr₂ : TeamRoute P M} (h1 : lam tr₁ ≠ 0) (h2 : lam tr₂ ≠ 0)
    (hm1 : i ∈ tr₁.route.taskSet) (hm2 : i ∈ tr₂.route.taskSet) : tr₁ = tr₂ := by
  classical
  let _ : Fintype (TeamRoute P M) := Fintype.ofFinite (TeamRoute P M)
  by_contra hne
  have hcov := hpart i
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)] at hcov
  have hpair := Finset.add_sum_erase (Finset.univ : Finset (TeamRoute P M))
    (fun x ↦ if i ∈ x.route.taskSet then lam x else 0) (Finset.mem_univ tr₂)
  have hle := Finset.single_le_sum
    (f := fun x : TeamRoute P M ↦ if i ∈ x.route.taskSet then lam x else 0)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ tr₁⟩)
  simp only [hm1, hm2, ↓reduceIte] at hpair hle; omega

/-- In a set-partitioning integer solution, all active routes share one Rule 1 child branch. -/
theorem branchTaskFinish_partition_of_unique_cover (lam : TeamRoute P M →₀ ℕ)
    (hpart : ∀ i : Fin P.numTasks,
      (lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) = 1)
    (i : Fin P.numTasks) (τ : ℕ) :
    (∀ tr : TeamRoute P M, lam tr ≠ 0 → branchTaskFinishLe P M i τ tr) ∨
      (∀ tr : TeamRoute P M, lam tr ≠ 0 → branchTaskFinishGt P M i τ tr) := by
  classical
  let _ : Fintype (TeamRoute P M) := Fintype.ofFinite (TeamRoute P M)
  have hex : ∃ tr : TeamRoute P M, lam tr ≠ 0 ∧ i ∈ tr.route.taskSet := by
    by_contra hnot; push Not at hnot
    have hcov := hpart i
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)] at hcov
    have h0 : (∑ tr : TeamRoute P M, if i ∈ tr.route.taskSet then lam tr else 0) = 0 :=
      Finset.sum_eq_zero fun tr _ ↦ by
        split_ifs with hi
        · by_cases hn : lam tr = 0
          · simp [hn]
          · exact absurd hi (hnot tr hn)
        · rfl
    omega
  obtain ⟨tr₀, hnz₀, hm₀⟩ := hex
  rcases route_satisfies_branchTaskFinish_or P M i τ tr₀ with hle | hgt
  · exact Or.inl fun tr hnz hi ↦ by
      rw [unique_cover_route_eq P M lam hpart hnz hnz₀ hi hm₀]; exact hle hm₀
  · exact Or.inr fun tr hnz hi ↦ by
      rw [unique_cover_route_eq P M lam hpart hnz hnz₀ hi hm₀]; exact hgt hm₀

/-- If a nonempty finite set of reals has sample standard deviation `0`, its cardinality is `1`. -/
theorem card_eq_one_of_stdDev_eq_zero {s : Finset ℝ} (hne : s.Nonempty)
    (hσ : sampleStdDevFinset s = 0) : s.card = 1 := by
  rw [sampleStdDevFinset_def, Real.sqrt_eq_zero] at hσ
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hsum0 : ∑ x ∈ s, (x - finsetMean s) ^ 2 = 0 := by
      by_contra hne0
      have hnum : 0 < ∑ x ∈ s, (x - finsetMean s) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hne0)
      linarith [div_pos hnum hpos]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum0
    refine le_antisymm (Finset.card_le_one.mpr fun x hx y hy ↦ ?_) (Finset.one_le_card.mpr hne)
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum0 x hx)),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum0 y hy))]
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Specialization to `branchFinishTimes`: zero standard deviation on a nonempty finish-time set
forces `card = 1`. -/
theorem branchFinishTimes_card_eq_one_of_stdDev_eq_zero (lam : TeamRoute P M →₀ ℝ)
    (i : Fin P.numTasks) (hne : (branchFinishTimes P M lam i).Nonempty)
    (hσ : sampleStdDevFinset ((branchFinishTimes P M lam i).image (Nat.cast : ℕ → ℝ)) = 0) :
    (branchFinishTimes P M lam i).card = 1 := by
  have h1 := card_eq_one_of_stdDev_eq_zero (hne.image _) hσ
  rwa [Finset.card_image_of_injective _ Nat.cast_injective] at h1

/-- If `fracRoutes P M lam` is nonempty and every `i ∈ branchSelectedTasks P M lam` has zero
standard deviation of fractional finish times, then `card = 1` holds on `branchSelectedTasks`
and `card ≤ 1` holds for all tasks `j` (with `card = 1` whenever a fractional route visits `j`). -/
theorem branchSelectedTasks_zero_stdDev_forces_card_le_one (lam : TeamRoute P M →₀ ℝ)
    (hfrac : (fracRoutes P M lam).Nonempty)
    (hσ : ∀ i ∈ branchSelectedTasks P M lam,
      sampleStdDevFinset ((branchFinishTimes P M lam i).image (Nat.cast : ℕ → ℝ)) = 0) :
    (∀ i ∈ branchSelectedTasks P M lam, (branchFinishTimes P M lam i).card = 1) ∧
      ∀ j : Fin P.numTasks, (branchFinishTimes P M lam j).card ≤ 1 := by
  obtain ⟨⟨i₀, hi₀⟩, hne_all⟩ := branchSelectedTasks_nonempty_and_finishTimes_nonempty P M lam hfrac
  have hcard₀ := branchFinishTimes_card_eq_one_of_stdDev_eq_zero P M lam i₀
    (hne_all i₀ hi₀) (hσ i₀ hi₀)
  have hmax_eq : maxBranchFinishCard P M lam = 1 := by
    have hmem := (mem_branchSelectedTasks_iff P M lam i₀).mp hi₀
    omega
  refine ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩
  · rw [(mem_branchSelectedTasks_iff P M lam i).mp hi, hmax_eq]
  · rw [← hmax_eq]
    exact Finset.le_sup (f := fun k : Fin P.numTasks ↦ (branchFinishTimes P M lam k).card)
      (Finset.mem_univ j)

/-- When `(branchFinishTimes P M lam i).card = 1`, Rule 1 yields a trivial branch for every `τ`. -/
theorem trivial_branch_of_branchFinishTimes_card_eq_one (lam : TeamRoute P M →₀ ℝ)
    (i : Fin P.numTasks) (hcard : (branchFinishTimes P M lam i).card = 1) (τ : ℕ) :
    (∀ tr ∈ fracRoutes P M lam, branchTaskFinishLe P M i τ tr) ∨
      (∀ tr ∈ fracRoutes P M lam, branchTaskFinishGt P M i τ tr) := by
  obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp hcard
  have hall : ∀ tr ∈ fracRoutes P M lam, i ∈ tr.route.taskSet →
      routeTaskFinishTime P M tr i = t₀ := fun tr hf hi ↦ by
    have hmem := (mem_branchFinishTimes_iff P M lam i _).mpr ⟨tr, hf, hi, rfl⟩
    rwa [ht₀, Finset.mem_singleton] at hmem
  by_cases hle : t₀ ≤ τ
  · exact Or.inl fun tr hf hi ↦ by rw [hall tr hf hi]; exact hle
  · exact Or.inr fun tr hf hi ↦ by rw [hall tr hf hi]; exact Nat.not_le.mp hle

/-- When `(branchFinishTimes P M lam i).card ≤ 1` (covering both `card = 0` when only integer
routes visit `i` and `card = 1`), Rule 1 produces a trivial branch for every `τ`. -/
theorem trivial_branch_of_branchFinishTimes_card_le_one (lam : TeamRoute P M →₀ ℝ)
    (i : Fin P.numTasks) (hcard : (branchFinishTimes P M lam i).card ≤ 1) (τ : ℕ) :
    (∀ tr ∈ fracRoutes P M lam, branchTaskFinishLe P M i τ tr) ∨
      (∀ tr ∈ fracRoutes P M lam, branchTaskFinishGt P M i τ tr) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · refine Or.inl fun tr hf hi ↦ ?_
    have hmem := (mem_branchFinishTimes_iff P M lam i _).mpr ⟨tr, hf, hi, rfl⟩
    rw [Finset.card_eq_zero.mp h0] at hmem
    simp at hmem
  · exact trivial_branch_of_branchFinishTimes_card_eq_one P M lam i h1 τ

private lemma finsetMedian_floor_separates {s : Finset ℕ} (h2 : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≤ ⌊finsetMedian s⌋₊ ∧ ⌊finsetMedian s⌋₊ < b := by
  let l := s.sort (· ≤ ·)
  have hlen : l.length = s.card := Finset.length_sort (· ≤ ·)
  have hl_pos : 0 < l.length := by omega
  have hlast_lt : l.length - 1 < l.length := by omega
  have hi₁_lt : (l.length - 1) / 2 < l.length - 1 := by omega
  have hi₂_le : l.length / 2 ≤ l.length - 1 := by omega
  have hi₁_len : (l.length - 1) / 2 < l.length := by omega
  have hi₂_len : l.length / 2 < l.length := by omega
  have hnd : l.Nodup := s.sort_nodup (· ≤ ·)
  have hsorted : l.Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  have hstrict : l.Pairwise (· < ·) :=
    (hsorted.and hnd).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hmono : ∀ (u v : ℕ) (hu : u < l.length) (hv : v < l.length), u ≤ v →
      l[u]'hu ≤ l[v]'hv := fun u v hu hv huv ↦ by
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · exact ((List.pairwise_iff_getElem.mp hstrict) u v hu hv hlt).le
  let a := l[0]'hl_pos
  let b := l[l.length - 1]'hlast_lt
  have ha_mem : a ∈ s := (s.mem_sort (· ≤ ·)).mp (List.getElem_mem hl_pos)
  have hb_mem : b ∈ s := (s.mem_sort (· ≤ ·)).mp (List.getElem_mem hlast_lt)
  have ha_le1 : a ≤ l[(l.length - 1) / 2]'hi₁_len := hmono 0 _ hl_pos hi₁_len (Nat.zero_le _)
  have ha_le2 : a ≤ l[l.length / 2]'hi₂_len := hmono 0 _ hl_pos hi₂_len (Nat.zero_le _)
  have hb_gt1 : l[(l.length - 1) / 2]'hi₁_len < b :=
    (List.pairwise_iff_getElem.mp hstrict) _ _ hi₁_len hlast_lt hi₁_lt
  have hb_ge2 : l[l.length / 2]'hi₂_len ≤ b := hmono _ _ hi₂_len hlast_lt hi₂_le
  have hmed_eq : finsetMedian s =
      ((l[(l.length - 1) / 2]'hi₁_len + l[l.length / 2]'hi₂_len : ℕ) : ℝ) / 2 := by
    rw [finsetMedian_def]
    dsimp only
    split_ifs with hp
    · rfl
    · exact absurd hl_pos hp
  have ha_med : (a : ℝ) ≤ finsetMedian s := by
    rw [hmed_eq]
    have hnat : 2 * a ≤ l[(l.length - 1) / 2]'hi₁_len + l[l.length / 2]'hi₂_len := by omega
    have hreal : (2 : ℝ) * (a : ℝ) ≤
        ((l[(l.length - 1) / 2]'hi₁_len + l[l.length / 2]'hi₂_len : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hmed_lt_b : finsetMedian s < (b : ℝ) := by
    rw [hmed_eq]
    have hnat : l[(l.length - 1) / 2]'hi₁_len + l[l.length / 2]'hi₂_len < 2 * b := by omega
    have hreal : ((l[(l.length - 1) / 2]'hi₁_len + l[l.length / 2]'hi₂_len : ℕ) : ℝ) <
        (2 : ℝ) * (b : ℝ) := by
      exact_mod_cast hnat
    linarith
  refine ⟨a, ha_mem, b, hb_mem, Nat.le_floor ha_med, ?_⟩
  have hfl : (⌊finsetMedian s⌋₊ : ℝ) < (b : ℝ) :=
    (Nat.floor_le (finsetMedian_nonneg s)).trans_lt hmed_lt_b
  exact Nat.cast_lt.mp hfl

/-- Whenever `2 ≤ (branchFinishTimes P M lam i).card`, the median cutoff
`branchCutoffTime P M lam i` strictly separates `fracRoutes P M lam` across both Rule 1 child
branches. -/
theorem nontrivial_branch_at_branchCutoffTime_of_two_le_card (lam : TeamRoute P M →₀ ℝ)
    (i : Fin P.numTasks) (h2 : 2 ≤ (branchFinishTimes P M lam i).card) :
    (∃ tr₁ ∈ fracRoutes P M lam, ¬ branchTaskFinishGt P M i (branchCutoffTime P M lam i) tr₁) ∧
      ∃ tr₂ ∈ fracRoutes P M lam, ¬ branchTaskFinishLe P M i (branchCutoffTime P M lam i) tr₂ := by
  obtain ⟨a, ha, b, hb, ha_le, hb_gt⟩ := finsetMedian_floor_separates h2
  obtain ⟨tr₁, hf₁, hi₁, hft₁⟩ := (mem_branchFinishTimes_iff P M lam i a).mp ha
  obtain ⟨tr₂, hf₂, hi₂, hft₂⟩ := (mem_branchFinishTimes_iff P M lam i b).mp hb
  refine ⟨⟨tr₁, hf₁, fun hgt ↦ ?_⟩, ⟨tr₂, hf₂, fun hle ↦ ?_⟩⟩
  · have hlt := hgt hi₁
    rw [hft₁, branchCutoffTime_def] at hlt; omega
  · have hle' := hle hi₂
    rw [hft₂, branchCutoffTime_def] at hle'; omega

end TaskFinishBranching

/-! ### Section 5.5 Rule 2: Branching on Number of Tours at a Given Time -/

section TourCountBranching

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P)

/-- Tour activity indicator $g_\tau^r \in \{0, 1\}$, equal to `1` iff
$\tau \in [\mathrm{tl}^{r,q}, \mathrm{tr}^{r,q}]$. -/
noncomputable def tourActiveAt (τ : ℕ) (tr : TeamRoute P M) : ℝ :=
  if tr.leaveTime ≤ τ ∧ τ ≤ tr.returnTime then 1 else 0

theorem tourActiveAt_def (τ : ℕ) (tr : TeamRoute P M) :
    tourActiveAt P M τ tr = if tr.leaveTime ≤ τ ∧ τ ≤ tr.returnTime then 1 else 0 := by rfl

@[simp]
theorem tourActiveAt_eq_one_iff (τ : ℕ) (tr : TeamRoute P M) :
    tourActiveAt P M τ tr = 1 ↔ tr.leaveTime ≤ τ ∧ τ ≤ tr.returnTime := by
  rw [tourActiveAt_def]; split_ifs with h <;> simp [h]

/-- Total active tour count $l_\tau = \sum_{(r,q) \in \mathcal{R}} g_\tau^r \lambda^r_q$. -/
noncomputable def tourCountAt (τ : ℕ) (lam : TeamRoute P M →₀ ℝ) : ℝ :=
  lam.sum fun tr v ↦ tourActiveAt P M τ tr * v

theorem tourCountAt_def (τ : ℕ) (lam : TeamRoute P M →₀ ℝ) :
    tourCountAt P M τ lam = lam.sum fun tr v ↦ tourActiveAt P M τ tr * v := by rfl

/-- Rule 2 soundness: every integer `lam` satisfies `tourCountAt ≤ ⌊l⌋` or `⌈l⌉ ≤ tourCountAt`. -/
theorem isFeasibleAMP_satisfies_tourCount_branch (lam : TeamRoute P M →₀ ℕ) (τ : ℕ) (l : ℝ) :
    let lamR : TeamRoute P M →₀ ℝ := lam.mapRange (Nat.cast : ℕ → ℝ) Nat.cast_zero
    tourCountAt P M τ lamR ≤ (⌊l⌋ : ℝ) ∨ (⌈l⌉ : ℝ) ≤ tourCountAt P M τ lamR := by
  intro lamR
  have hsum : tourCountAt P M τ lamR =
      ((lam.sum fun tr v ↦ if tr.leaveTime ≤ τ ∧ τ ≤ tr.returnTime then v else 0 : ℕ) : ℝ) := by
    rw [tourCountAt_def, Finsupp.sum_mapRange_index (fun _ ↦ mul_zero _),
      Finsupp.sum, Finsupp.sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun tr _ ↦ ?_
    rw [tourActiveAt_def]; split_ifs <;> simp
  rw [hsum]
  let z : ℤ :=
    ((lam.sum fun tr v ↦ if tr.leaveTime ≤ τ ∧ τ ≤ tr.returnTime then v else 0 : ℕ) : ℤ)
  change (z : ℝ) ≤ (⌊l⌋ : ℝ) ∨ (⌈l⌉ : ℝ) ≤ (z : ℝ)
  by_cases hle : z ≤ ⌊l⌋
  · exact Or.inl (by exact_mod_cast hle)
  · have hceil : ⌈l⌉ ≤ ⌊l⌋ + 1 := Int.ceil_le.mpr (by exact_mod_cast (Int.lt_floor_add_one l).le)
    exact Or.inr (by exact_mod_cast hceil.trans (by omega))

/-- Any fractional $l \notin \mathbb{Z}$ violates both Rule 2 child bounds. -/
theorem not_satisfies_tourCount_branch_of_not_int {l : ℝ}
    (hfrac : ¬ ∃ z : ℤ, (z : ℝ) = l) :
    ¬ (l ≤ (⌊l⌋ : ℝ)) ∧ ¬ ((⌈l⌉ : ℝ) ≤ l) :=
  ⟨fun hle ↦ hfrac ⟨⌊l⌋, le_antisymm (Int.floor_le l) hle⟩,
    fun hge ↦ hfrac ⟨⌈l⌉, le_antisymm hge (Int.le_ceil l)⟩⟩

private lemma indicator_Icc_split (τ : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (if a ≤ τ ∧ τ ≤ c then (1 : ℝ) else 0) =
      (if a ≤ τ ∧ τ ≤ b then (1 : ℝ) else 0) +
        (if b < τ ∧ τ ≤ c then (1 : ℝ) else 0) := by
  by_cases h1 : a ≤ τ <;> by_cases h2 : τ ≤ b <;> by_cases h3 : τ ≤ c <;>
    simp [h1, h2, h3, Nat.not_le.mp] <;> omega

private lemma sum_indicator_chain_nat (G : ℕ → ℕ) (l tl tr_time τ : ℕ)
    (hmono : ∀ m < l, G m ≤ G (m + 1)) (hlo : tl ≤ G 0) (hhi : G l ≤ tr_time) :
    (if tl ≤ τ ∧ τ ≤ tr_time then (1 : ℝ) else 0) =
      (if tl ≤ τ ∧ τ ≤ G 0 then (1 : ℝ) else 0) +
        (∑ m : Fin l, if G m.1 < τ ∧ τ ≤ G (m.1 + 1) then (1 : ℝ) else 0) +
        (if G l < τ ∧ τ ≤ tr_time then (1 : ℝ) else 0) := by
  induction l generalizing tr_time with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact indicator_Icc_split τ hlo hhi
  | succ k ih =>
    have h0k : G 0 ≤ G (k + 1) := by
      clear hlo hhi ih
      induction k with
      | zero => exact hmono 0 (Nat.zero_lt_succ 0)
      | succ j ihj =>
        exact (ihj fun m hm ↦ hmono m (Nat.lt_succ_of_lt hm)).trans (hmono (j + 1) (by omega))
    have hsplit := indicator_Icc_split τ (hlo.trans h0k) hhi
    have ih_eq := ih (G (k + 1)) (fun m hm ↦ hmono m (Nat.lt_succ_of_lt hm))
      (hmono k (Nat.lt_succ_self k))
    rw [hsplit, ih_eq, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- Telescoping arc-adjustment identity for Rule 2, partitioning $[\mathrm{tl}, \mathrm{tr}]$ into
$[\mathrm{tl}, F_0]$, $(F_m, F_{m+1}]$, and $(F_n, \mathrm{tr}]$ (repairing the display subscript
typo $F_{v'}^L < \tau^* \le F_{v'}^L$ into $F_v^L < \tau^* \le F_{v'}^{L'}$). -/
theorem tourActiveAt_eq_sum_arcIndicators (tr : TeamRoute P M) (τ : ℕ) :
    let recs := M.routeStepRecords tr.route tr.profile tr.leaveTime
    let n := recs.length - 1
    let F : Fin (n + 1) → ℕ := fun m ↦ (recs[m.1]'(Nat.lt_of_lt_of_le m.2
      (Nat.sub_add_cancel (routeStepRecords_qTime_ordered P M tr).1).le)).qTime
    tourActiveAt P M τ tr =
      (if tr.leaveTime ≤ τ ∧ τ ≤ F 0 then (1 : ℝ) else 0) +
        (∑ m : Fin n, if F m.castSucc < τ ∧ τ ≤ F m.succ then (1 : ℝ) else 0) +
        (if F ⟨n, Nat.lt_succ_self n⟩ < τ ∧ τ ≤ tr.returnTime then (1 : ℝ) else 0) := by
  intro recs n F
  obtain ⟨hpos, hbounds, hchain⟩ := routeStepRecords_qTime_ordered P M tr
  have hlen : recs.length = n + 1 := (Nat.sub_add_cancel hpos).symm
  let G : ℕ → ℕ := fun m ↦ if h : m < recs.length then recs[m].qTime else 0
  have hG_eq : ∀ (k : ℕ) (hk : k < recs.length), G k = (recs[k]'hk).qTime := fun k hk ↦ by
    dsimp only [G]
    split_ifs; rfl
  have hG_lt : ∀ {m : ℕ} (hm : m < n + 1), G m = F ⟨m, hm⟩ := fun {m} hm ↦
    hG_eq m (by omega)
  have hmono : ∀ m < n, G m ≤ G (m + 1) := fun m hm ↦ by
    have hm1 : m + 1 < recs.length := by omega
    have hch := (List.isChain_iff_getElem.mp hchain) m (by rw [List.length_map]; exact hm1)
    rw [List.getElem_map, List.getElem_map] at hch
    rw [hG_eq m (by omega), hG_eq (m + 1) hm1]
    exact hch.le
  have hlo : tr.leaveTime ≤ G 0 := by
    rw [hG_lt (Nat.zero_lt_succ n)]; exact (hbounds recs[0] (List.getElem_mem hpos)).1.le
  have hhi : G n ≤ tr.returnTime := by
    rw [hG_lt (Nat.lt_succ_self n)]
    exact (hbounds recs[n] (List.getElem_mem (Nat.lt_of_lt_of_eq (Nat.lt_succ_self n)
      hlen.symm))).2
  rw [tourActiveAt_def, sum_indicator_chain_nat G n tr.leaveTime tr.returnTime τ hmono hlo hhi]
  rw [hG_lt (Nat.zero_lt_succ n), hG_lt (Nat.lt_succ_self n)]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hG_lt (Nat.lt_succ_of_lt m.2), hG_lt (Nat.add_lt_add_right m.2 1)]; rfl

end TourCountBranching

end Papers.arxiv_2405_20912
