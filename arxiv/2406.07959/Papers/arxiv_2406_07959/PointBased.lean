module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Halser, Elisabeth Finhold, Neele
   Leithäuser, Jan Schwientek, Katrin Teichert, Karl-Heinz Küfer, "Multicriteria Adjustable
   Robustness", arXiv:2406.07959, https://arxiv.org/abs/2406.07959. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.ExternalStability
public import PaperLib.Optimization.Multiobjective.StrictEfficiency

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Point-Based Min-Max-Min MARO-Efficiency

This module formalizes Section 4.3 ("Point-based min-max-min MARO-efficiency") of
`arXiv:2406.07959v1` (*Multicriteria Adjustable Robustness*, Halser et al.) in
`namespace Papers.arxiv_2406_07959`, building directly on
`PaperLib.Optimization.Multiobjective.ExternalStability` and
`PaperLib.Optimization.Multiobjective.StrictEfficiency`:

- **Point-based min-max-min objective**: `maroPointBasedInnerVal` and `maroPointBasedObj`,
  defined via real image-set `sSup` and `sInf` (avoiding unguarded `⨆ u ∈ U` junk zeros on `ℝ`),
  singleton evaluations, guarded coordinate inequalities, finite-scenario and continuous
  constant-recourse attainment, and coordinatewise scenario upper bounds.
- **Point-based min-max-min MARO-efficiency**: `IsStrictlyPointBasedMaroEfficient`,
  `IsPointBasedMaroEfficient`, and `IsWeaklyPointBasedMaroEfficient` via `IsStrictlyEfficient`,
  `IsEfficient`, and `IsWeaklyEfficient`, quantifier characterizations over `x' ∈ S \ {x}`,
  and the efficiency hierarchy.
- **Joint scenario-reaction image and ideal/anti-ideal sandwich**: `maroJointImage`, compactness
  criteria for finite uncertainty or constant compact recourse, and the componentwise sandwich
  `idealPoint (maroJointImage U Y f x) ≤ maroPointBasedObj U Y f x ≤ antiIdealPoint ...`.
- **Two-objective continuous compact benchmarks**: complete verified formalizations of the
  endpoint-attainment example (`fig4S`, `fig4U`, `fig4Y`, `fig4F`) showing sharpness of both
  ideal and anti-ideal bounds, and the three-decision behavior example (`fig5S`, `fig5U`, `fig5Y`,
  `fig5F`) exhibiting optimistic, incomparable, and ambiguous `f^{pb}` values relative to
  scenario nondominated fronts, plus efficiency-hierarchy separation witnesses.
- **Objective-space image nondominance**: `maroPointBasedImage` (`im^f_{pb}`) and
  `weakMaroPointBasedImage`, identifications with `paretoFront` / `weakParetoFront` and
  `paretoSet` / `weakParetoSet`, and nondominance / weak nondominance of all image points.

## Main declarations

- `Papers.arxiv_2406_07959.maroPointBasedInnerVal`,
  `Papers.arxiv_2406_07959.maroPointBasedObj`,
  `Papers.arxiv_2406_07959.maroPointBasedObj_eq_sSup_innerVal`,
  `Papers.arxiv_2406_07959.exists_mem_eq_maroPointBasedObj_of_finite`,
  `Papers.arxiv_2406_07959.exists_mem_eq_maroPointBasedObj_of_const_recourse`,
  `Papers.arxiv_2406_07959.forall_mem_exists_le_maroPointBasedObj`.
- `Papers.arxiv_2406_07959.IsStrictlyPointBasedMaroEfficient`,
  `Papers.arxiv_2406_07959.IsPointBasedMaroEfficient`,
  `Papers.arxiv_2406_07959.IsWeaklyPointBasedMaroEfficient`,
  `Papers.arxiv_2406_07959.IsStrictlyPointBasedMaroEfficient.isPointBasedMaroEfficient`,
  `Papers.arxiv_2406_07959.IsPointBasedMaroEfficient.isWeaklyPointBasedMaroEfficient`.
- `Papers.arxiv_2406_07959.maroJointImage`,
  `Papers.arxiv_2406_07959.idealPoint_maroJointImage_le_and_le_antiIdealPoint`,
  `Papers.arxiv_2406_07959.idealPoint_maroJointImage_le_and_le_antiIdealPoint_of_isCompact`.
- `Papers.arxiv_2406_07959.maroPointBasedObj_fig4F_zero`,
  `Papers.arxiv_2406_07959.maroPointBasedObj_fig4F_one`,
  `Papers.arxiv_2406_07959.isStrictlyPointBasedMaroEfficient_fig4S`,
  `Papers.arxiv_2406_07959.fig5_maroPointBasedObj_eval`,
  `Papers.arxiv_2406_07959.fig5_optimistic_and_incomparable_and_ambiguous`.
- `Papers.arxiv_2406_07959.maroPointBasedImage`,
  `Papers.arxiv_2406_07959.weakMaroPointBasedImage`,
  `Papers.arxiv_2406_07959.maroPointBasedImage_eq_paretoFront`,
  `Papers.arxiv_2406_07959.isEfficient_of_mem_maroPointBasedImage`,
  `Papers.arxiv_2406_07959.isWeaklyEfficient_of_mem_weakMaroPointBasedImage`.

## Source correspondence

Anchored to Section 4.3 (`lines 741–835`, plus the Table 1 / line 860 weak-efficiency note) of
`paper.tex` (`arXiv:2406.07959v1`):

- Objective $f^{pb}$ (`lines 744–748`): `maroPointBasedInnerVal`, `maroPointBasedInnerVal_def`,
  `maroPointBasedInnerVal_apply`, `maroPointBasedObj`, `maroPointBasedObj_def`,
  `maroPointBasedObj_apply`, `maroPointBasedObj_eq_sSup_innerVal`,
  `maroPointBasedInnerVal_eq_of_eq_singleton`, `maroPointBasedObj_eq_of_eq_singleton_left`,
  `maroPointBasedObj_eq_of_eq_singleton`, `maroPointBasedInnerVal_le_of_mem`,
  `le_maroPointBasedInnerVal_iff`, `exists_mem_eq_maroPointBasedInnerVal_of_isCompact`,
  `maroPointBasedInnerVal_eq_sInf_paretoFront`, `le_maroPointBasedObj_of_mem`,
  `maroPointBasedObj_le_iff`, `exists_mem_eq_maroPointBasedObj_of_finite`,
  `continuousOn_maroPointBasedInnerVal_of_const`,
  `exists_mem_eq_maroPointBasedObj_of_continuousOn`,
  `exists_mem_eq_maroPointBasedObj_of_const_recourse`,
  `forall_mem_exists_le_maroPointBasedObj`.
- Definition 22 (`lines 750–752`): `IsStrictlyPointBasedMaroEfficient`,
  `isStrictlyPointBasedMaroEfficient_def`, `isStrictlyPointBasedMaroEfficient_iff`,
  `IsStrictlyPointBasedMaroEfficient.mem`, `IsStrictlyPointBasedMaroEfficient.not_le`,
  `isStrictlyPointBasedMaroEfficient_iff_forall_ne`, `IsPointBasedMaroEfficient`,
  `isPointBasedMaroEfficient_def`, `isPointBasedMaroEfficient_iff`,
  `IsPointBasedMaroEfficient.mem`, `IsPointBasedMaroEfficient.not_lt`,
  `isPointBasedMaroEfficient_iff_forall_ne`, `IsWeaklyPointBasedMaroEfficient`,
  `isWeaklyPointBasedMaroEfficient_def`, `isWeaklyPointBasedMaroEfficient_iff`,
  `IsWeaklyPointBasedMaroEfficient.mem`,
  `IsWeaklyPointBasedMaroEfficient.not_stronglyDominates`,
  `isWeaklyPointBasedMaroEfficient_iff_forall_ne`,
  `IsStrictlyPointBasedMaroEfficient.isPointBasedMaroEfficient`,
  `IsPointBasedMaroEfficient.isWeaklyPointBasedMaroEfficient`,
  `IsStrictlyPointBasedMaroEfficient.isWeaklyPointBasedMaroEfficient`,
  `isStrictlyPointBasedMaroEfficient_iff_isPointBasedMaroEfficient_and_eq`.
- Definition 23 (`lines 759–768`): reused via `Multiobjective.idealPoint` and
  `Multiobjective.antiIdealPoint` (`PaperLib.Optimization.Multiobjective.ExternalStability`).
- Remark 24 (`lines 770–776`): `maroJointImage`, `maroJointImage_def`,
  `mem_maroJointImage_iff`, `maroJointImage_nonempty`, `isCompact_maroJointImage_of_finite`,
  `isCompact_maroJointImage_of_const_recourse`,
  `idealPoint_maroJointImage_le_and_le_antiIdealPoint`,
  `idealPoint_maroJointImage_le_maroPointBasedObj`,
  `maroPointBasedObj_le_antiIdealPoint_maroJointImage`,
  `idealPoint_maroJointImage_le_and_le_antiIdealPoint_of_isCompact`,
  `exists_isStrictlyPointBasedMaroEfficient_eq_idealPoint_and_antiIdealPoint`.
- Figure 4 (`lines 778–793`): `fig4S`, `fig4S_def`, `fig4U`, `fig4U_def`,
  `fig4Y`, `fig4Y_def`, `fig4F`, `fig4F_def`, `continuous_fig4F`, `maroJointImage_fig4F_zero`,
  `maroJointImage_fig4F_one`, `idealPoint_fig4F_zero`, `antiIdealPoint_fig4F_one`,
  `maroPointBasedObj_fig4F_zero`, `maroPointBasedObj_fig4F_one`,
  `isStrictlyPointBasedMaroEfficient_fig4S`, `not_exists_le_maroPointBasedObj_fig4_zero`.
- Figure 5 (`lines 795–816`): `fig5S`, `fig5S_def`, `fig5U`, `fig5U_def`,
  `fig5Y`, `fig5Y_def`, `fig5F`, `fig5F_def`, `continuous_fig5F`,
  `paretoFront_fig5_eq_image`, `fig5_maroPointBasedObj_eval`,
  `isStrictlyPointBasedMaroEfficient_fig5S`, `fig5_x1_dominated_by_jointImage`,
  `fig5_x2_no_weak_dominator_in_jointImage`, `fig5_x3_ambiguous_fronts`,
  `fig5_optimistic_and_incomparable_and_ambiguous`.
- Definition 25 & Lemma 26 (`lines 819–833`) and Table 1 / line 860 note:
  `maroPointBasedImage`, `maroPointBasedImage_def`, `mem_maroPointBasedImage_iff`,
  `maroPointBasedImage_eq_paretoFront`, `maroPointBasedImage_subset_image`,
  `isEfficient_of_mem_maroPointBasedImage`, `not_lt_of_mem_maroPointBasedImage`,
  `isEfficient_self_of_mem_maroPointBasedImage`, `maroPointBasedImage_eq_paretoSet_image`,
  `maroPointBasedImage_eq_paretoSet_self`, `weakMaroPointBasedImage`,
  `weakMaroPointBasedImage_def`, `mem_weakMaroPointBasedImage_iff`,
  `weakMaroPointBasedImage_eq_weakParetoFront`, `weakMaroPointBasedImage_subset_image`,
  `maroPointBasedImage_subset_weakMaroPointBasedImage`,
  `isWeaklyEfficient_of_mem_weakMaroPointBasedImage`,
  `not_stronglyDominates_of_mem_weakMaroPointBasedImage`,
  `isWeaklyEfficient_self_of_mem_weakMaroPointBasedImage`,
  `weakMaroPointBasedImage_eq_weakParetoSet_image`,
  `weakMaroPointBasedImage_eq_weakParetoSet_self`, plus separation witnesses
  `exists_isPointBasedMaroEfficient_not_strict` and
  `exists_isWeaklyPointBasedMaroEfficient_not_efficient`.

## Formalization Notes

1. **Order relation symbol in the ideal/anti-ideal estimate** (Remark 24, line 773):
   the source writes `f(x, U, Y)_{I^{min}} \leq f^{pb}(x) \leq f(x, U, Y)_{I^{max}}`, where
   `\leq` in the paper's convention denotes strict vector dominance (`y \neq y'` and
   `y_i \leq y'_i` for all `i`). As shown immediately by Figure 4 and by
   singleton instances, equality with either bound can occur even for strictly point-based
   MARO-efficient decisions; the valid universal bound is the componentwise non-strict
   inequality (`\leqq` in the source's notation, `≤` in Lean's `Pi.le`).

## Formalization notes

- **Standing assumptions in Remark 24 (`lines 770–775`)**: the sandwich inequality
  requires nonemptiness of `U` and `Y x u` plus coordinatewise boundedness (e.g. compactness of
  `f(x, U, Y)`), and holds under those conditions for every decision `x` without assuming
  point-based efficiency.
- **Continuity of the inner value function for varying `Y(x, u)` (`lines 367, 745–747`)**: under
  continuity of `f` and pointwise compactness of `U` and `Y(x, u)` alone, the outer `max` over
  `u ∈ U` is guaranteed to be attained when `U` is finite, when `Y(x, u)` is constant in `u`, or
  when `u ↦ \min_{y ∈ Y(x, u)} f_i(x, u, y)` is continuous on `U`.
-/

public section

namespace Papers.arxiv_2406_07959

open Multiobjective

/-! ### Point-based min-max-min objective -/

section PointBasedObjective

open scoped Topology

/-- Inner wait-and-see coordinate infimum `sInf ((fun y ↦ f x u y i) '' Y x u)` at first-stage
decision `x`, uncertainty realization `u`, and criterion `i`. -/
@[expose]
noncomputable def maroPointBasedInnerVal {X Ω W ι : Type*} (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (x : X) (u : Ω) (i : ι) : ℝ :=
  sInf ((fun y ↦ f x u y i) '' Y x u)

/-- Definitional equality for `Papers.arxiv_2406_07959.maroPointBasedInnerVal`. -/
theorem maroPointBasedInnerVal_def {X Ω W ι : Type*} (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (x : X) (u : Ω) (i : ι) :
    maroPointBasedInnerVal Y f x u i = sInf ((fun y ↦ f x u y i) '' Y x u) := rfl

/-- Evaluation lemma for `Papers.arxiv_2406_07959.maroPointBasedInnerVal`. -/
@[simp, grind =]
theorem maroPointBasedInnerVal_apply {X Ω W ι : Type*} (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (x : X) (u : Ω) (i : ι) :
    maroPointBasedInnerVal Y f x u i = sInf ((fun y ↦ f x u y i) '' Y x u) := rfl

/-- Point-based min-max-min MARO objective
`sSup ((fun u ↦ sInf ((fun y ↦ f x u y i) '' Y x u)) '' U)` evaluating each criterion by
taking the supremum over scenarios `u ∈ U` of the inner wait-and-see coordinate infima. -/
@[expose]
noncomputable def maroPointBasedObj {X Ω W ι : Type*} (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (x : X) (i : ι) : ℝ :=
  sSup ((fun u ↦ sInf ((fun y ↦ f x u y i) '' Y x u)) '' U)

/-- Definitional equality for `Papers.arxiv_2406_07959.maroPointBasedObj`. -/
theorem maroPointBasedObj_def {X Ω W ι : Type*} (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (x : X) (i : ι) :
    maroPointBasedObj U Y f x i = sSup ((fun u ↦ sInf ((fun y ↦ f x u y i) '' Y x u)) '' U) :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2406_07959.maroPointBasedObj`. -/
@[simp, grind =]
theorem maroPointBasedObj_apply {X Ω W ι : Type*} (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (x : X) (i : ι) :
    maroPointBasedObj U Y f x i = sSup ((fun u ↦ sInf ((fun y ↦ f x u y i) '' Y x u)) '' U) :=
  rfl

/-- Expressing `maroPointBasedObj` as the scenario supremum of `maroPointBasedInnerVal`. -/
theorem maroPointBasedObj_eq_sSup_innerVal {X Ω W ι : Type*} (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (x : X) (i : ι) :
    maroPointBasedObj U Y f x i = sSup ((fun u ↦ maroPointBasedInnerVal Y f x u i) '' U) := rfl

/-- Evaluation of `maroPointBasedInnerVal` when the reaction set `Y x u` is a singleton `{y₀}`. -/
theorem maroPointBasedInnerVal_eq_of_eq_singleton {X Ω W ι : Type*} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω} {y₀ : W} (hY : Y x u = {y₀}) (i : ι) :
    maroPointBasedInnerVal Y f x u i = f x u y₀ i := by
  simp only [maroPointBasedInnerVal_apply, hY, Set.image_singleton, csInf_singleton]

/-- Evaluation of `maroPointBasedObj` when the scenario set `U` is a singleton `{u₀}`. -/
theorem maroPointBasedObj_eq_of_eq_singleton_left {X Ω W ι : Type*} {U : Set Ω}
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) {u₀ : Ω} (hU : U = {u₀}) (i : ι) :
    maroPointBasedObj U Y f x i = maroPointBasedInnerVal Y f x u₀ i := by
  simp only [maroPointBasedObj_eq_sSup_innerVal, hU, Set.image_singleton, csSup_singleton]

/-- Evaluation of `maroPointBasedObj` when both `U = {u₀}` and `Y x u₀ = {y₀}` are singletons. -/
theorem maroPointBasedObj_eq_of_eq_singleton {X Ω W ι : Type*} {U : Set Ω} {Y : X → Ω → Set W}
    (f : X → Ω → W → ι → ℝ) {x : X} {u₀ : Ω} {y₀ : W} (hU : U = {u₀}) (hY : Y x u₀ = {y₀})
    (i : ι) : maroPointBasedObj U Y f x i = f x u₀ y₀ i := by
  rw [maroPointBasedObj_eq_of_eq_singleton_left Y f x hU i,
    maroPointBasedInnerVal_eq_of_eq_singleton hY i]

/-- Guarded lower-bound property for `maroPointBasedInnerVal`: if `y ∈ Y x u` and the image of
`Y x u` under `f x u · i` is bounded below, then `maroPointBasedInnerVal Y f x u i ≤ f x u y i`. -/
theorem maroPointBasedInnerVal_le_of_mem {X Ω W ι : Type*} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω} {y : W} (hy : y ∈ Y x u) {i : ι}
    (hbdd : BddBelow ((fun y' ↦ f x u y' i) '' Y x u)) :
    maroPointBasedInnerVal Y f x u i ≤ f x u y i :=
  csInf_le hbdd ⟨y, hy, rfl⟩

/-- Guarded universal lower-bound characterization for `maroPointBasedInnerVal`. -/
theorem le_maroPointBasedInnerVal_iff {X Ω W ι : Type*} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω} {i : ι} (hY : (Y x u).Nonempty)
    (hbdd : BddBelow ((fun y' ↦ f x u y' i) '' Y x u)) {r : ℝ} :
    r ≤ maroPointBasedInnerVal Y f x u i ↔ ∀ y ∈ Y x u, r ≤ f x u y i := by
  refine ⟨fun hr y hy ↦ hr.trans (maroPointBasedInnerVal_le_of_mem hy hbdd), fun hr ↦ ?_⟩
  refine le_csInf (hY.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hr y hy

/-- Attainment of `maroPointBasedInnerVal` on a nonempty compact reaction set `Y x u` with
continuous criterion `y ↦ f x u y i`. -/
theorem exists_mem_eq_maroPointBasedInnerVal_of_isCompact {X Ω W ι : Type*} [TopologicalSpace W]
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω} {i : ι}
    (hYc : IsCompact (Y x u)) (hYne : (Y x u).Nonempty)
    (hf : ContinuousOn (fun y ↦ f x u y i) (Y x u)) :
    ∃ y ∈ Y x u, f x u y i = maroPointBasedInnerVal Y f x u i :=
  (hYc.image_of_continuousOn hf).sInf_mem (hYne.image _)

/-- External-stability invariance of `maroPointBasedInnerVal`: on a compact reaction set `Y x u`
with finitely many continuous criteria, the inner infimum over `Y x u` equals the infimum over
the inner Pareto front `paretoFront (Y x u) (f x u)`. -/
theorem maroPointBasedInnerVal_eq_sInf_paretoFront {X Ω W ι : Type*} [TopologicalSpace W]
    [Finite ι] {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω}
    (hYc : IsCompact (Y x u)) (hf : ∀ j, ContinuousOn (fun y ↦ f x u y j) (Y x u)) (i : ι) :
    maroPointBasedInnerVal Y f x u i =
      sInf ((fun a : ι → ℝ ↦ a i) '' paretoFront (Y x u) (f x u)) := by
  by_cases hne : (Y x u).Nonempty
  · have hsub : (fun a : ι → ℝ ↦ a i) '' paretoFront (Y x u) (f x u) ⊆
        (fun y ↦ f x u y i) '' Y x u := by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨y, hy, rfl⟩ := paretoFront_subset_image (Y x u) (f x u) ha
      exact ⟨y, hy, rfl⟩
    have hneP : ((fun a : ι → ℝ ↦ a i) '' paretoFront (Y x u) (f x u)).Nonempty := by
      obtain ⟨y₀, hy₀⟩ := nonempty_paretoSet_of_isCompact hYc hne hf
      exact ⟨f x u y₀ i, f x u y₀, Set.mem_image_of_mem _ hy₀, rfl⟩
    have hbdd : BddBelow ((fun y ↦ f x u y i) '' Y x u) :=
      (hYc.image_of_continuousOn (hf i)).bddBelow
    refine le_antisymm (csInf_le_csInf hbdd hneP hsub) (le_csInf (hne.image _) ?_)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨yStar, hyStar, hle⟩ := exists_isEfficient_le_of_isCompact hYc hf hy
    have hbddP : BddBelow ((fun a : ι → ℝ ↦ a i) '' paretoFront (Y x u) (f x u)) :=
      hbdd.mono hsub
    exact (csInf_le hbddP ⟨f x u yStar, Set.mem_image_of_mem _ hyStar, rfl⟩).trans (hle i)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hP : paretoFront (Y x u) (f x u) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨a, ha⟩
      have hmem := paretoFront_subset_image (Y x u) (f x u) ha
      rw [hne, Set.image_empty] at hmem
      exact hmem
    rw [hP]
    simp [maroPointBasedInnerVal_apply, hne]

/-- Guarded upper-bound property for `maroPointBasedObj`: if `u ∈ U` and the scenario inner-value
image over `U` is bounded above, then
`maroPointBasedInnerVal Y f x u i ≤ maroPointBasedObj U Y f x i`. -/
theorem le_maroPointBasedObj_of_mem {X Ω W ι : Type*} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {x : X} {u : Ω} (hu : u ∈ U) {i : ι}
    (hbdd : BddAbove ((fun u' ↦ maroPointBasedInnerVal Y f x u' i) '' U)) :
    maroPointBasedInnerVal Y f x u i ≤ maroPointBasedObj U Y f x i :=
  le_csSup hbdd ⟨u, hu, rfl⟩

/-- Guarded universal upper-bound characterization for `maroPointBasedObj`. -/
theorem maroPointBasedObj_le_iff {X Ω W ι : Type*} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {x : X} {i : ι} (hU : U.Nonempty)
    (hbdd : BddAbove ((fun u' ↦ maroPointBasedInnerVal Y f x u' i) '' U)) {r : ℝ} :
    maroPointBasedObj U Y f x i ≤ r ↔ ∀ u ∈ U, maroPointBasedInnerVal Y f x u i ≤ r := by
  refine ⟨fun hr u hu ↦ (le_maroPointBasedObj_of_mem hu hbdd).trans hr, fun hr ↦ ?_⟩
  refine csSup_le (hU.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact hr u hu

/-- Min-max-min attainment of `maroPointBasedObj` when `U` is finite and nonempty and each reaction
set `Y x u` (`u ∈ U`) is compact, nonempty, and has continuous `y ↦ f x u y i`. -/
theorem exists_mem_eq_maroPointBasedObj_of_finite {X Ω W ι : Type*} [TopologicalSpace W]
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {i : ι}
    (hUf : U.Finite) (hUne : U.Nonempty) (hYc : ∀ u ∈ U, IsCompact (Y x u))
    (hYne : ∀ u ∈ U, (Y x u).Nonempty)
    (hf : ∀ u ∈ U, ContinuousOn (fun y ↦ f x u y i) (Y x u)) :
    ∃ u ∈ U, ∃ y ∈ Y x u, f x u y i = maroPointBasedObj U Y f x i := by
  have hK : IsCompact ((fun u ↦ maroPointBasedInnerVal Y f x u i) '' U) :=
    (hUf.image _).isCompact
  obtain ⟨u, hu, hu_eq⟩ := hK.sSup_mem (hUne.image _)
  obtain ⟨y, hy, hy_eq⟩ :=
    exists_mem_eq_maroPointBasedInnerVal_of_isCompact (hYc u hu) (hYne u hu) (hf u hu)
  exact ⟨u, hu, y, hy, hy_eq.trans hu_eq⟩

/-- Continuity of `u ↦ maroPointBasedInnerVal Y f x u i` on `U` when `Y x u = Y₀` is independent
of `u ∈ U`, `Y₀` is compact and nonempty, and `(u, y) ↦ f x u y i` is continuous on `U ×ˢ Y₀`. -/
theorem continuousOn_maroPointBasedInnerVal_of_const {X Ω W ι : Type*} [TopologicalSpace Ω]
    [TopologicalSpace W] {U : Set Ω} {Y : X → Ω → Set W} {Y₀ : Set W}
    {f : X → Ω → W → ι → ℝ} {x : X} {i : ι} (hY_const : ∀ u ∈ U, Y x u = Y₀)
    (hY₀c : IsCompact Y₀) (hY₀ne : Y₀.Nonempty)
    (hf : ContinuousOn (fun p : Ω × W ↦ f x p.1 p.2 i) (U ×ˢ Y₀)) :
    ContinuousOn (fun u ↦ maroPointBasedInnerVal Y f x u i) U := by
  intro u₀ hu₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hpair : ∀ y : ↥Y₀, ∃ O : Set Ω, IsOpen O ∧ u₀ ∈ O ∧
      ∃ V : Set W, IsOpen V ∧ y.1 ∈ V ∧
        ∀ u ∈ U ∩ O, ∀ y' ∈ Y₀ ∩ V, |f x u y' i - f x u₀ y.1 i| < ε / 3 := by
    intro y
    have hcont := (hf (u₀, y.1) ⟨hu₀, y.2⟩).eventually
      (Metric.ball_mem_nhds (f x u₀ y.1 i) (div_pos hε three_pos))
    rw [eventually_nhdsWithin_iff, nhds_prod_eq, Filter.eventually_prod_iff] at hcont
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := hcont
    obtain ⟨O, hOP, hOopen, hu₀O⟩ := mem_nhds_iff.mp hP
    obtain ⟨V, hVQ, hVopen, hyV⟩ := mem_nhds_iff.mp hQ
    refine ⟨O, hOopen, hu₀O, V, hVopen, hyV, fun u hu y' hy' ↦ ?_⟩
    have hball : f x u y' i ∈ Metric.ball (f x u₀ y.1 i) (ε / 3) :=
      hPQ (hOP hu.2) (hVQ hy'.2) ⟨hu.1, hy'.1⟩
    simpa only [Metric.mem_ball, Real.dist_eq] using hball
  choose O hO_open hu₀O V hV_open hyV hbound using hpair
  obtain ⟨s, hs_cov⟩ := hY₀c.elim_finite_subcover V hV_open
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩)
  let N : Set Ω := ⋂ y ∈ s, O y
  have hN_nhds : N ∈ 𝓝 u₀ :=
    (Filter.biInter_mem s.finite_toSet).mpr fun y _ ↦ (hO_open y).mem_nhds (hu₀O y)
  refine Filter.eventually_iff.mpr (Filter.mem_of_superset (inter_mem_nhdsWithin U hN_nhds) ?_)
  intro u hu
  obtain ⟨huU, huN⟩ := hu
  have hclose : ∀ y' ∈ Y₀, |f x u y' i - f x u₀ y' i| < 2 * (ε / 3) := by
    intro y' hy'
    obtain ⟨y, hy_s, hy'_V⟩ := Set.mem_iUnion₂.mp (hs_cov hy')
    have huO : u ∈ O y := (Set.mem_iInter₂.mp huN) y hy_s
    have h1 := hbound y u ⟨huU, huO⟩ y' ⟨hy', hy'_V⟩
    have h2 := hbound y u₀ ⟨hu₀, hu₀O y⟩ y' ⟨hy', hy'_V⟩
    calc |f x u y' i - f x u₀ y' i|
        = |(f x u y' i - f x u₀ y.1 i) - (f x u₀ y' i - f x u₀ y.1 i)| := by ring_nf
      _ ≤ |f x u y' i - f x u₀ y.1 i| + |f x u₀ y' i - f x u₀ y.1 i| := abs_sub _ _
      _ < ε / 3 + ε / 3 := add_lt_add h1 h2
      _ = 2 * (ε / 3) := by ring
  have hbdd_u : BddBelow ((fun y' ↦ f x u y' i) '' Y₀) :=
    (hY₀c.image_of_continuousOn
      (hf.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
        fun y' hy' ↦ ⟨huU, hy'⟩)).bddBelow
  have hbdd_u₀ : BddBelow ((fun y' ↦ f x u₀ y' i) '' Y₀) :=
    (hY₀c.image_of_continuousOn
      (hf.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
        fun y' hy' ↦ ⟨hu₀, hy'⟩)).bddBelow
  have h_le₁ : sInf ((fun y' ↦ f x u y' i) '' Y₀) ≤
      sInf ((fun y' ↦ f x u₀ y' i) '' Y₀) + 2 * (ε / 3) := by
    rw [← sub_le_iff_le_add]
    refine le_csInf (hY₀ne.image _) ?_
    rintro _ ⟨y', hy', rfl⟩
    rw [sub_le_iff_le_add]
    calc sInf ((fun z ↦ f x u z i) '' Y₀)
        ≤ f x u y' i := csInf_le hbdd_u ⟨y', hy', rfl⟩
      _ ≤ f x u₀ y' i + 2 * (ε / 3) := by linarith [(abs_lt.mp (hclose y' hy')).2]
  have h_le₂ : sInf ((fun y' ↦ f x u₀ y' i) '' Y₀) ≤
      sInf ((fun y' ↦ f x u y' i) '' Y₀) + 2 * (ε / 3) := by
    rw [← sub_le_iff_le_add]
    refine le_csInf (hY₀ne.image _) ?_
    rintro _ ⟨y', hy', rfl⟩
    rw [sub_le_iff_le_add]
    calc sInf ((fun z ↦ f x u₀ z i) '' Y₀)
        ≤ f x u₀ y' i := csInf_le hbdd_u₀ ⟨y', hy', rfl⟩
      _ ≤ f x u y' i + 2 * (ε / 3) := by linarith [(abs_lt.mp (hclose y' hy')).1]
  rw [Set.mem_ofPred_eq, Real.dist_eq, maroPointBasedInnerVal_apply, maroPointBasedInnerVal_apply,
    hY_const u huU, hY_const u₀ hu₀, abs_lt]
  constructor <;> linarith

/-- Min-max-min attainment of `maroPointBasedObj` when `U` is compact and nonempty, each `Y x u`
is compact and nonempty with continuous `y ↦ f x u y i`, and the inner infimum map
`u ↦ maroPointBasedInnerVal Y f x u i` is continuous on `U`. -/
theorem exists_mem_eq_maroPointBasedObj_of_continuousOn {X Ω W ι : Type*} [TopologicalSpace Ω]
    [TopologicalSpace W] {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    {i : ι} (hUc : IsCompact U) (hUne : U.Nonempty) (hYc : ∀ u ∈ U, IsCompact (Y x u))
    (hYne : ∀ u ∈ U, (Y x u).Nonempty)
    (hf : ∀ u ∈ U, ContinuousOn (fun y ↦ f x u y i) (Y x u))
    (hcont : ContinuousOn (fun u ↦ maroPointBasedInnerVal Y f x u i) U) :
    ∃ u ∈ U, ∃ y ∈ Y x u, f x u y i = maroPointBasedObj U Y f x i := by
  have hK : IsCompact ((fun u ↦ maroPointBasedInnerVal Y f x u i) '' U) :=
    hUc.image_of_continuousOn hcont
  obtain ⟨u, hu, hu_eq⟩ := hK.sSup_mem (hUne.image _)
  obtain ⟨y, hy, hy_eq⟩ :=
    exists_mem_eq_maroPointBasedInnerVal_of_isCompact (hYc u hu) (hYne u hu) (hf u hu)
  exact ⟨u, hu, y, hy, hy_eq.trans hu_eq⟩

/-- Min-max-min attainment of `maroPointBasedObj` for a compact nonempty scenario set `U`, a
constant compact nonempty reaction set `Y₀`, and jointly continuous `(u, y) ↦ f x u y i` on
`U ×ˢ Y₀`. -/
theorem exists_mem_eq_maroPointBasedObj_of_const_recourse {X Ω W ι : Type*} [TopologicalSpace Ω]
    [TopologicalSpace W] {U : Set Ω} {Y : X → Ω → Set W} {Y₀ : Set W}
    {f : X → Ω → W → ι → ℝ} {x : X} {i : ι} (hUc : IsCompact U) (hUne : U.Nonempty)
    (hY_const : ∀ u ∈ U, Y x u = Y₀) (hY₀c : IsCompact Y₀) (hY₀ne : Y₀.Nonempty)
    (hf : ContinuousOn (fun p : Ω × W ↦ f x p.1 p.2 i) (U ×ˢ Y₀)) :
    ∃ u ∈ U, ∃ y ∈ Y x u, f x u y i = maroPointBasedObj U Y f x i := by
  refine exists_mem_eq_maroPointBasedObj_of_continuousOn hUc hUne
    (fun u hu ↦ hY_const u hu ▸ hY₀c) (fun u hu ↦ hY_const u hu ▸ hY₀ne)
    (fun u hu ↦ ?_) (continuousOn_maroPointBasedInnerVal_of_const hY_const hY₀c hY₀ne hf)
  rw [hY_const u hu]
  exact hf.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id) fun y hy ↦ ⟨hu, hy⟩

/-- Coordinatewise scenario upper bound: when each `Y x u` (`u ∈ U`) attains its inner infimum
and `u ↦ maroPointBasedInnerVal Y f x u i` is bounded above on `U`, for every criterion `i` and
every scenario `u ∈ U` there exists a wait-and-see reaction `y ∈ Y x u` with
`f x u y i ≤ maroPointBasedObj U Y f x i`. -/
theorem forall_mem_exists_le_maroPointBasedObj {X Ω W ι : Type*} [TopologicalSpace W]
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (hYc : ∀ u ∈ U, IsCompact (Y x u)) (hYne : ∀ u ∈ U, (Y x u).Nonempty)
    (hf : ∀ i, ∀ u ∈ U, ContinuousOn (fun y ↦ f x u y i) (Y x u))
    (hbdd : ∀ i, BddAbove ((fun u ↦ maroPointBasedInnerVal Y f x u i) '' U)) :
    ∀ i, ∀ u ∈ U, ∃ y ∈ Y x u, f x u y i ≤ maroPointBasedObj U Y f x i := by
  intro i u hu
  obtain ⟨y, hy, hy_eq⟩ :=
    exists_mem_eq_maroPointBasedInnerVal_of_isCompact (hYc u hu) (hYne u hu) (hf i u hu)
  exact ⟨y, hy, hy_eq.le.trans (le_maroPointBasedObj_of_mem hu (hbdd i))⟩

end PointBasedObjective

/-! ### Point-based min-max-min MARO-efficiency -/

section PointBasedEfficiency

/-- `x` is strictly point-based min-max-min MARO-efficient on `S` for `(U, Y, f)` if `x` is
strictly Pareto efficient on `S` for `maroPointBasedObj U Y f`. -/
@[expose]
def IsStrictlyPointBasedMaroEfficient {X Ω W ι : Type*} (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  IsStrictlyEfficient S (maroPointBasedObj U Y f) x

/-- Definitional equality for `Papers.arxiv_2406_07959.IsStrictlyPointBasedMaroEfficient`. -/
theorem isStrictlyPointBasedMaroEfficient_def {X Ω W ι : Type*} (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsStrictlyPointBasedMaroEfficient S U Y f x =
      IsStrictlyEfficient S (maroPointBasedObj U Y f) x := rfl

@[simp, grind =]
theorem isStrictlyPointBasedMaroEfficient_iff {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyPointBasedMaroEfficient S U Y f x ↔
      IsStrictlyEfficient S (maroPointBasedObj U Y f) x := Iff.rfl

/-- Feasibility projection for `IsStrictlyPointBasedMaroEfficient`. -/
theorem IsStrictlyPointBasedMaroEfficient.mem {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyPointBasedMaroEfficient S U Y f x) : x ∈ S := IsStrictlyEfficient.mem h

/-- Non-weak-dominance projection for `IsStrictlyPointBasedMaroEfficient`. -/
theorem IsStrictlyPointBasedMaroEfficient.not_le {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x x' : X}
    (h : IsStrictlyPointBasedMaroEfficient S U Y f x) (hx' : x' ∈ S) (hne : x' ≠ x) :
    ¬ maroPointBasedObj U Y f x' ≤ maroPointBasedObj U Y f x :=
  IsStrictlyEfficient.not_le h hx' hne

/-- Quantifier characterization of `IsStrictlyPointBasedMaroEfficient` over `x' ∈ S \ {x}`. -/
theorem isStrictlyPointBasedMaroEfficient_iff_forall_ne {X Ω W ι : Type*} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyPointBasedMaroEfficient S U Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ maroPointBasedObj U Y f x' ≤ maroPointBasedObj U Y f x :=
  isStrictlyEfficient_iff

/-- `x` is point-based min-max-min MARO-efficient on `S` for `(U, Y, f)` if `x` is Pareto
efficient on `S` for `maroPointBasedObj U Y f`. -/
@[expose]
def IsPointBasedMaroEfficient {X Ω W ι : Type*} (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  IsEfficient S (maroPointBasedObj U Y f) x

/-- Definitional equality for `Papers.arxiv_2406_07959.IsPointBasedMaroEfficient`. -/
theorem isPointBasedMaroEfficient_def {X Ω W ι : Type*} (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsPointBasedMaroEfficient S U Y f x = IsEfficient S (maroPointBasedObj U Y f) x := rfl

@[simp, grind =]
theorem isPointBasedMaroEfficient_iff {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsPointBasedMaroEfficient S U Y f x ↔ IsEfficient S (maroPointBasedObj U Y f) x := Iff.rfl

/-- Feasibility projection for `IsPointBasedMaroEfficient`. -/
theorem IsPointBasedMaroEfficient.mem {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsPointBasedMaroEfficient S U Y f x) : x ∈ S := IsEfficient.mem h

/-- Non-dominance projection for `IsPointBasedMaroEfficient`. -/
theorem IsPointBasedMaroEfficient.not_lt {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x x' : X}
    (h : IsPointBasedMaroEfficient S U Y f x) (hx' : x' ∈ S) :
    ¬ maroPointBasedObj U Y f x' < maroPointBasedObj U Y f x :=
  IsEfficient.not_lt h hx'

/-- Quantifier characterization of `IsPointBasedMaroEfficient` over `x' ∈ S \ {x}`. -/
theorem isPointBasedMaroEfficient_iff_forall_ne {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsPointBasedMaroEfficient S U Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ maroPointBasedObj U Y f x' < maroPointBasedObj U Y f x := by
  rw [isPointBasedMaroEfficient_iff, isEfficient_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x' hx' _ ↦ h x' hx', fun h x' hx' hlt ↦ ?_⟩
  by_cases heq : x' = x
  · exact lt_irrefl _ (heq ▸ hlt)
  · exact h x' hx' heq hlt

/-- `x` is weakly point-based min-max-min MARO-efficient on `S` for `(U, Y, f)` if `x` is weakly
Pareto efficient on `S` for `maroPointBasedObj U Y f`. -/
@[expose]
def IsWeaklyPointBasedMaroEfficient {X Ω W ι : Type*} (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  IsWeaklyEfficient S (maroPointBasedObj U Y f) x

/-- Definitional equality for `Papers.arxiv_2406_07959.IsWeaklyPointBasedMaroEfficient`. -/
theorem isWeaklyPointBasedMaroEfficient_def {X Ω W ι : Type*} (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsWeaklyPointBasedMaroEfficient S U Y f x =
      IsWeaklyEfficient S (maroPointBasedObj U Y f) x := rfl

@[simp, grind =]
theorem isWeaklyPointBasedMaroEfficient_iff {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeaklyPointBasedMaroEfficient S U Y f x ↔
      IsWeaklyEfficient S (maroPointBasedObj U Y f) x := Iff.rfl

/-- Feasibility projection for `IsWeaklyPointBasedMaroEfficient`. -/
theorem IsWeaklyPointBasedMaroEfficient.mem {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsWeaklyPointBasedMaroEfficient S U Y f x) : x ∈ S := IsWeaklyEfficient.mem h

/-- Non-strong-dominance projection for `IsWeaklyPointBasedMaroEfficient`. -/
theorem IsWeaklyPointBasedMaroEfficient.not_stronglyDominates {X Ω W ι : Type*} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x x' : X}
    (h : IsWeaklyPointBasedMaroEfficient S U Y f x) (hx' : x' ∈ S) :
    ¬ StronglyDominates (maroPointBasedObj U Y f x') (maroPointBasedObj U Y f x) :=
  IsWeaklyEfficient.not_stronglyDominates h hx'

/-- Quantifier characterization of `IsWeaklyPointBasedMaroEfficient` over `x' ∈ S \ {x}` on
`[Nonempty ι]`. -/
theorem isWeaklyPointBasedMaroEfficient_iff_forall_ne {X Ω W ι : Type*} [Nonempty ι] {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeaklyPointBasedMaroEfficient S U Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ StronglyDominates (maroPointBasedObj U Y f x') (maroPointBasedObj U Y f x) := by
  rw [isWeaklyPointBasedMaroEfficient_iff, isWeaklyEfficient_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x' hx' _ ↦ h x' hx', fun h x' hx' hdom ↦ ?_⟩
  by_cases heq : x' = x
  · subst heq; exact StronglyDominates.irrefl _ hdom
  · exact h x' hx' heq hdom

/-- Strict point-based min-max-min MARO-efficiency implies point-based min-max-min
MARO-efficiency. -/
theorem IsStrictlyPointBasedMaroEfficient.isPointBasedMaroEfficient {X Ω W ι : Type*}
    {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyPointBasedMaroEfficient S U Y f x) : IsPointBasedMaroEfficient S U Y f x :=
  IsStrictlyEfficient.isEfficient h

/-- On `[Nonempty ι]`, point-based min-max-min MARO-efficiency implies weak point-based
min-max-min MARO-efficiency. -/
theorem IsPointBasedMaroEfficient.isWeaklyPointBasedMaroEfficient {X Ω W ι : Type*} [Nonempty ι]
    {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsPointBasedMaroEfficient S U Y f x) : IsWeaklyPointBasedMaroEfficient S U Y f x :=
  IsEfficient.isWeaklyEfficient h

/-- On `[Nonempty ι]`, strict point-based min-max-min MARO-efficiency implies weak point-based
min-max-min MARO-efficiency. -/
theorem IsStrictlyPointBasedMaroEfficient.isWeaklyPointBasedMaroEfficient {X Ω W ι : Type*}
    [Nonempty ι] {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyPointBasedMaroEfficient S U Y f x) :
    IsWeaklyPointBasedMaroEfficient S U Y f x :=
  h.isPointBasedMaroEfficient.isWeaklyPointBasedMaroEfficient

/-- Fiber-uniqueness characterization: `x` is strictly point-based min-max-min MARO-efficient
iff `x` is point-based min-max-min MARO-efficient and no distinct `x' ∈ S` shares the same
`maroPointBasedObj` vector. -/
theorem isStrictlyPointBasedMaroEfficient_iff_isPointBasedMaroEfficient_and_eq
    {X Ω W ι : Type*} {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    {x : X} :
    IsStrictlyPointBasedMaroEfficient S U Y f x ↔
      IsPointBasedMaroEfficient S U Y f x ∧
        ∀ x' ∈ S, maroPointBasedObj U Y f x' = maroPointBasedObj U Y f x → x' = x :=
  isStrictlyEfficient_iff_isEfficient_and_eq

end PointBasedEfficiency

/-! ### Joint scenario-reaction image and ideal/anti-ideal bounds -/

section JointImageBounds

/-- The joint scenario-reaction objective image `⋃ u ∈ U, f x u '' Y x u` at first-stage
decision `x`. -/
@[expose]
def maroJointImage {X Ω W ι : Type*} (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (x : X) : Set (ι → ℝ) :=
  ⋃ u ∈ U, f x u '' Y x u

/-- Definitional equality for `Papers.arxiv_2406_07959.maroJointImage`. -/
theorem maroJointImage_def {X Ω W ι : Type*} (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (x : X) :
    maroJointImage U Y f x = ⋃ u ∈ U, f x u '' Y x u := rfl

/-- Membership characterization for `Papers.arxiv_2406_07959.maroJointImage`. -/
@[simp, grind =]
theorem mem_maroJointImage_iff {X Ω W ι : Type*} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {x : X} {z : ι → ℝ} :
    z ∈ maroJointImage U Y f x ↔ ∃ u ∈ U, ∃ y ∈ Y x u, f x u y = z := by
  simp only [maroJointImage_def, Set.mem_iUnion, Set.mem_image, exists_prop]

/-- Nonemptiness of `maroJointImage U Y f x` when `U` and every `Y x u` (`u ∈ U`) are
nonempty. -/
theorem maroJointImage_nonempty {X Ω W ι : Type*} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {x : X} (hU : U.Nonempty) (hY : ∀ u ∈ U, (Y x u).Nonempty) :
    (maroJointImage U Y f x).Nonempty := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨y, hy⟩ := hY u hu
  exact ⟨f x u y, mem_maroJointImage_iff.mpr ⟨u, hu, y, hy, rfl⟩⟩

/-- Compactness of `maroJointImage U Y f x` when `U` is finite and each `Y x u` (`u ∈ U`) is
compact with `f x u` continuous on `Y x u`. -/
theorem isCompact_maroJointImage_of_finite {X Ω W ι : Type*} [TopologicalSpace W] {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} (hUf : U.Finite)
    (hYc : ∀ u ∈ U, IsCompact (Y x u)) (hf : ∀ u ∈ U, ContinuousOn (f x u) (Y x u)) :
    IsCompact (maroJointImage U Y f x) :=
  hUf.isCompact_biUnion fun u hu ↦ (hYc u hu).image_of_continuousOn (hf u hu)

/-- Compactness of `maroJointImage U Y f x` when `U` is compact, `Y x u = Y₀` is constant on
`U` with `Y₀` compact, and `(u, y) ↦ f x u y` is continuous on `U ×ˢ Y₀`. -/
theorem isCompact_maroJointImage_of_const_recourse {X Ω W ι : Type*} [TopologicalSpace Ω]
    [TopologicalSpace W] {U : Set Ω} {Y : X → Ω → Set W} {Y₀ : Set W}
    {f : X → Ω → W → ι → ℝ} {x : X} (hUc : IsCompact U) (hY_const : ∀ u ∈ U, Y x u = Y₀)
    (hY₀c : IsCompact Y₀) (hf : ContinuousOn (fun p : Ω × W ↦ f x p.1 p.2) (U ×ˢ Y₀)) :
    IsCompact (maroJointImage U Y f x) := by
  have heq : maroJointImage U Y f x = (fun p : Ω × W ↦ f x p.1 p.2) '' (U ×ˢ Y₀) := by
    ext z
    simp only [mem_maroJointImage_iff, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨u, hu, y, hy, rfl⟩
      rw [hY_const u hu] at hy
      exact ⟨u, y, ⟨hu, hy⟩, rfl⟩
    · rintro ⟨u, y, ⟨hu, hy⟩, rfl⟩
      exact ⟨u, hu, y, (hY_const u hu).symm ▸ hy, rfl⟩
  rw [heq]
  exact (hUc.prod hY₀c).image_of_continuousOn hf

/-- Componentwise ideal/anti-ideal sandwich for `maroPointBasedObj`: whenever `U` is nonempty,
each `Y x u` (`u ∈ U`) is nonempty, and `maroJointImage U Y f x` is coordinatewise bounded below
and above, `idealPoint (maroJointImage U Y f x) ≤ maroPointBasedObj U Y f x` and
`maroPointBasedObj U Y f x ≤ antiIdealPoint (maroJointImage U Y f x)`. -/
theorem idealPoint_maroJointImage_le_and_le_antiIdealPoint {X Ω W ι : Type*} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} (hU : U.Nonempty)
    (hY : ∀ u ∈ U, (Y x u).Nonempty)
    (hbdd_low : ∀ i, BddBelow ((fun a : ι → ℝ ↦ a i) '' maroJointImage U Y f x))
    (hbdd_high : ∀ i, BddAbove ((fun a : ι → ℝ ↦ a i) '' maroJointImage U Y f x)) :
    idealPoint (maroJointImage U Y f x) ≤ maroPointBasedObj U Y f x ∧
      maroPointBasedObj U Y f x ≤ antiIdealPoint (maroJointImage U Y f x) :=
  idealPoint_le_iSup_iInf_and_le_antiIdealPoint hU hY hbdd_low hbdd_high

/-- Lower sandwich bound `idealPoint (maroJointImage U Y f x) ≤ maroPointBasedObj U Y f x`. -/
theorem idealPoint_maroJointImage_le_maroPointBasedObj {X Ω W ι : Type*} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} (hU : U.Nonempty)
    (hY : ∀ u ∈ U, (Y x u).Nonempty)
    (hbdd_low : ∀ i, BddBelow ((fun a : ι → ℝ ↦ a i) '' maroJointImage U Y f x))
    (hbdd_high : ∀ i, BddAbove ((fun a : ι → ℝ ↦ a i) '' maroJointImage U Y f x)) :
    idealPoint (maroJointImage U Y f x) ≤ maroPointBasedObj U Y f x :=
  (idealPoint_maroJointImage_le_and_le_antiIdealPoint hU hY hbdd_low hbdd_high).1

/-- Upper sandwich bound `maroPointBasedObj U Y f x ≤ antiIdealPoint (maroJointImage U Y f x)`. -/
theorem maroPointBasedObj_le_antiIdealPoint_maroJointImage {X Ω W ι : Type*} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} (hU : U.Nonempty)
    (hY : ∀ u ∈ U, (Y x u).Nonempty)
    (hbdd_low : ∀ i, BddBelow ((fun a : ι → ℝ ↦ a i) '' maroJointImage U Y f x))
    (hbdd_high : ∀ i, BddAbove ((fun a : ι → ℝ ↦ a i) '' maroJointImage U Y f x)) :
    maroPointBasedObj U Y f x ≤ antiIdealPoint (maroJointImage U Y f x) :=
  (idealPoint_maroJointImage_le_and_le_antiIdealPoint hU hY hbdd_low hbdd_high).2

/-- Compact-image ideal/anti-ideal sandwich for `maroPointBasedObj`: when `U` is nonempty, each
`Y x u` (`u ∈ U`) is nonempty, and `maroJointImage U Y f x` is compact,
`idealPoint (maroJointImage U Y f x) ≤ maroPointBasedObj U Y f x ≤ antiIdealPoint ...`. -/
theorem idealPoint_maroJointImage_le_and_le_antiIdealPoint_of_isCompact {X Ω W ι : Type*}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} (hU : U.Nonempty)
    (hY : ∀ u ∈ U, (Y x u).Nonempty) (hK : IsCompact (maroJointImage U Y f x)) :
    idealPoint (maroJointImage U Y f x) ≤ maroPointBasedObj U Y f x ∧
      maroPointBasedObj U Y f x ≤ antiIdealPoint (maroJointImage U Y f x) :=
  idealPoint_maroJointImage_le_and_le_antiIdealPoint hU hY
    (fun i ↦ (hK.image (continuous_apply i)).bddBelow)
    (fun i ↦ (hK.image (continuous_apply i)).bddAbove)

end JointImageBounds

/-! ### Continuous compact planar benchmarks and sharpness witnesses -/

section PlanarBenchmarks

private lemma sInf_add_mul_Icc {a b : ℝ} (hb : 0 ≤ b) :
    sInf ((fun y : ℝ ↦ a + b * y) '' Set.Icc 0 1) = a := by
  apply le_antisymm
  · refine csInf_le ⟨a, ?_⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, by ring⟩
    rintro _ ⟨y, hy, rfl⟩
    nlinarith [hy.1]
  · refine le_csInf ⟨a, 0, ⟨le_rfl, zero_le_one⟩, by ring⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    nlinarith [hy.1]

private lemma sInf_sub_mul_Icc {a b : ℝ} (hb : 0 ≤ b) :
    sInf ((fun y : ℝ ↦ a - b * y) '' Set.Icc 0 1) = a - b := by
  apply le_antisymm
  · refine csInf_le ⟨a - b, ?_⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, by ring⟩
    rintro _ ⟨y, hy, rfl⟩
    nlinarith [hy.2]
  · refine le_csInf ⟨a - b, 1, ⟨zero_le_one, le_rfl⟩, by ring⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    nlinarith [hy.2]

private lemma sSup_add_mul_Icc {a b : ℝ} (hb : 0 ≤ b) :
    sSup ((fun y : ℝ ↦ a + b * y) '' Set.Icc 0 1) = a + b := by
  apply le_antisymm
  · refine csSup_le ⟨a + b, 1, ⟨zero_le_one, le_rfl⟩, by ring⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    nlinarith [hy.2]
  · refine le_csSup ⟨a + b, ?_⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, by ring⟩
    rintro _ ⟨y, hy, rfl⟩
    nlinarith [hy.2]

private lemma sSup_sub_mul_Icc {a b : ℝ} (hb : 0 ≤ b) :
    sSup ((fun y : ℝ ↦ a - b * y) '' Set.Icc 0 1) = a := by
  apply le_antisymm
  · refine csSup_le ⟨a, 0, ⟨le_rfl, zero_le_one⟩, by ring⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    nlinarith [hy.1]
  · refine le_csSup ⟨a, ?_⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, by ring⟩
    rintro _ ⟨y, hy, rfl⟩
    nlinarith [hy.1]

private lemma sSup_image_pair (g : ℝ → ℝ) :
    sSup (g '' ({0, 1} : Set ℝ)) = max (g 0) (g 1) := by
  rw [Set.image_pair, csSup_pair]

private lemma sInf_image_pair (g : ℝ → ℝ) :
    sInf (g '' ({0, 1} : Set ℝ)) = min (g 0) (g 1) := by
  rw [Set.image_pair, csInf_pair]

/-- Two-decision feasible set `{0, 1} ⊆ ℝ` for the ideal/anti-ideal sharpness benchmark. -/
@[expose]
def fig4S : Set ℝ := {0, 1}

/-- Definitional equality for `Papers.arxiv_2406_07959.fig4S`. -/
theorem fig4S_def : fig4S = {0, 1} := rfl

/-- Two-scenario uncertainty set `{0, 1} ⊆ ℝ` for the ideal/anti-ideal sharpness benchmark. -/
@[expose]
def fig4U : Set ℝ := {0, 1}

/-- Definitional equality for `Papers.arxiv_2406_07959.fig4U`. -/
theorem fig4U_def : fig4U = {0, 1} := rfl

/-- Constant compact interval wait-and-see feasible set `Set.Icc 0 1` for the ideal/anti-ideal
sharpness benchmark. -/
@[expose]
def fig4Y (_ _ : ℝ) : Set ℝ := Set.Icc 0 1

/-- Definitional equality for `Papers.arxiv_2406_07959.fig4Y`. -/
theorem fig4Y_def (x u : ℝ) : fig4Y x u = Set.Icc 0 1 := rfl

/-- Jointly continuous bi-objective function interpolating `(1 + 3y, 9 - 3y)` at `x = 0` and
`(5, 4)` (`u = 0`) / `(8, 2)` (`u = 1`) at `x = 1`. -/
@[expose]
def fig4F (x u y : ℝ) : Fin 2 → ℝ :=
  ![(1 - x) * (1 + 3 * y) + x * ((1 - u) * 5 + u * 8),
    (1 - x) * (9 - 3 * y) + x * ((1 - u) * 4 + u * 2)]

/-- Definitional equality for `Papers.arxiv_2406_07959.fig4F`. -/
theorem fig4F_def (x u y : ℝ) :
    fig4F x u y =
      ![(1 - x) * (1 + 3 * y) + x * ((1 - u) * 5 + u * 8),
        (1 - x) * (9 - 3 * y) + x * ((1 - u) * 4 + u * 2)] := rfl

/-- Global continuity of `(x, u, y) ↦ fig4F x u y` on `ℝ × ℝ × ℝ`. -/
theorem continuous_fig4F : Continuous (fun p : ℝ × ℝ × ℝ ↦ fig4F p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> simp only [fig4F_def] <;> fun_prop

private lemma fig4F_zero (u y : ℝ) : fig4F 0 u y = ![1 + 3 * y, 9 - 3 * y] := by
  ext i
  fin_cases i <;> simp [fig4F_def]

private lemma fig4F_one_zero (y : ℝ) : fig4F 1 0 y = ![5, 4] := by
  ext i
  fin_cases i <;> simp [fig4F_def]

private lemma fig4F_one_one (y : ℝ) : fig4F 1 1 y = ![8, 2] := by
  ext i
  fin_cases i <;> simp [fig4F_def]

/-- Exact joint scenario-reaction image at `x = 0` in the sharpness benchmark: the segment
`{(1 + 3y, 9 - 3y) | y ∈ [0, 1]}`. -/
theorem maroJointImage_fig4F_zero :
    maroJointImage fig4U fig4Y fig4F 0 = (fun y : ℝ ↦ ![1 + 3 * y, 9 - 3 * y]) '' Set.Icc 0 1 := by
  ext z
  simp only [mem_maroJointImage_iff, fig4U_def, fig4Y_def, Set.mem_insert_iff,
    Set.mem_singleton_iff, fig4F_zero, Set.mem_image]
  constructor
  · rintro ⟨_, -, y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨0, Or.inl rfl, y, hy, rfl⟩

/-- Exact joint scenario-reaction image at `x = 1` in the sharpness benchmark: the two-point set
`{(5, 4), (8, 2)}`. -/
theorem maroJointImage_fig4F_one :
    maroJointImage fig4U fig4Y fig4F 1 = {![5, 4], ![8, 2]} := by
  ext z
  simp only [mem_maroJointImage_iff, fig4U_def, fig4Y_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, rfl | rfl, y, -, rfl⟩
    · exact Or.inl (fig4F_one_zero y)
    · exact Or.inr (fig4F_one_one y)
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl rfl, 0, ⟨le_rfl, zero_le_one⟩, fig4F_one_zero 0⟩
    · exact ⟨1, Or.inr rfl, 0, ⟨le_rfl, zero_le_one⟩, fig4F_one_one 0⟩

/-- At `x = 0`, `idealPoint (maroJointImage fig4U fig4Y fig4F 0) = ![1, 6]`. -/
theorem idealPoint_fig4F_zero :
    idealPoint (maroJointImage fig4U fig4Y fig4F 0) = ![1, 6] := by
  ext i
  rw [idealPoint_apply, maroJointImage_fig4F_zero, Set.image_image]
  fin_cases i
  · simpa using sInf_add_mul_Icc (a := 1) (b := 3) (by norm_num)
  · simpa using (by
      have h := sInf_sub_mul_Icc (a := 9) (b := 3) (by norm_num)
      norm_num at h
      exact h)

/-- At `x = 1`, `antiIdealPoint (maroJointImage fig4U fig4Y fig4F 1) = ![8, 4]`. -/
theorem antiIdealPoint_fig4F_one :
    antiIdealPoint (maroJointImage fig4U fig4Y fig4F 1) = ![8, 4] := by
  ext i
  rw [antiIdealPoint_apply, maroJointImage_fig4F_one]
  fin_cases i
  · simp; norm_num
  · simp; norm_num

/-- At `x = 0`, `maroPointBasedObj fig4U fig4Y fig4F 0 = ![1, 6]`, attaining exact equality with
`idealPoint (maroJointImage fig4U fig4Y fig4F 0)`. -/
theorem maroPointBasedObj_fig4F_zero :
    maroPointBasedObj fig4U fig4Y fig4F 0 = ![1, 6] ∧
      maroPointBasedObj fig4U fig4Y fig4F 0 = idealPoint (maroJointImage fig4U fig4Y fig4F 0) := by
  have hval : maroPointBasedObj fig4U fig4Y fig4F 0 = ![1, 6] := by
    ext i
    rw [maroPointBasedObj_apply, fig4U_def, sSup_image_pair]
    simp only [fig4Y_def, fig4F_zero]
    fin_cases i
    · have h := sInf_add_mul_Icc (a := 1) (b := 3) (by norm_num)
      simpa using h
    · have h := sInf_sub_mul_Icc (a := 9) (b := 3) (by norm_num)
      norm_num at h
      simpa using h
  exact ⟨hval, hval.trans idealPoint_fig4F_zero.symm⟩

/-- At `x = 1`, `maroPointBasedObj fig4U fig4Y fig4F 1 = ![8, 4]`, attaining exact equality with
`antiIdealPoint (maroJointImage fig4U fig4Y fig4F 1)`. -/
theorem maroPointBasedObj_fig4F_one :
    maroPointBasedObj fig4U fig4Y fig4F 1 = ![8, 4] ∧
      maroPointBasedObj fig4U fig4Y fig4F 1 =
        antiIdealPoint (maroJointImage fig4U fig4Y fig4F 1) := by
  have hval : maroPointBasedObj fig4U fig4Y fig4F 1 = ![8, 4] := by
    ext i
    rw [maroPointBasedObj_apply, fig4U_def, sSup_image_pair]
    simp only [fig4Y_def]
    have hs0 : (fun y : ℝ ↦ fig4F 1 0 y i) '' Set.Icc 0 1 = {fig4F 1 0 0 i} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff, fig4F_one_zero]
      exact ⟨by rintro ⟨y, -, rfl⟩; rfl, fun hr ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hr.symm⟩⟩
    have hs1 : (fun y : ℝ ↦ fig4F 1 1 y i) '' Set.Icc 0 1 = {fig4F 1 1 0 i} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff, fig4F_one_one]
      exact ⟨by rintro ⟨y, -, rfl⟩; rfl, fun hr ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hr.symm⟩⟩
    rw [hs0, hs1, csInf_singleton, csInf_singleton, fig4F_one_zero, fig4F_one_one]
    fin_cases i <;> norm_num
  exact ⟨hval, hval.trans antiIdealPoint_fig4F_one.symm⟩

/-- Both decisions `0` and `1` in `fig4S` are strictly point-based min-max-min MARO-efficient
(hence also point-based and weakly point-based MARO-efficient). -/
theorem isStrictlyPointBasedMaroEfficient_fig4S :
    IsStrictlyPointBasedMaroEfficient fig4S fig4U fig4Y fig4F 0 ∧
      IsStrictlyPointBasedMaroEfficient fig4S fig4U fig4Y fig4F 1 := by
  have h0 := maroPointBasedObj_fig4F_zero.1
  have h1 := maroPointBasedObj_fig4F_one.1
  refine ⟨⟨by simp [fig4S_def], ?_⟩, ⟨by simp [fig4S_def], ?_⟩⟩
  · rintro x' (rfl | rfl) hne hle
    · exact hne rfl
    · have hc := hle 0
      rw [h0, h1] at hc
      norm_num at hc
  · rintro x' (rfl | rfl) hne hle
    · have hc := hle 1
      rw [h0, h1] at hc
      norm_num at hc
    · exact hne rfl

/-- At `x = 0` in the sharpness benchmark, no wait-and-see choice `y ∈ fig4Y 0 u` simultaneously
satisfies `fig4F 0 u y ≤ maroPointBasedObj fig4U fig4Y fig4F 0`. -/
theorem not_exists_le_maroPointBasedObj_fig4_zero (u : ℝ) :
    ¬ ∃ y ∈ fig4Y 0 u, fig4F 0 u y ≤ maroPointBasedObj fig4U fig4Y fig4F 0 := by
  rintro ⟨y, -, hle⟩
  have h0 := hle 0
  have h1 := hle 1
  rw [maroPointBasedObj_fig4F_zero.1, fig4F_zero] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  linarith

/-- Witness showing that equality in both halves of the ideal/anti-ideal sandwich can be attained
simultaneously by distinct strictly point-based min-max-min MARO-efficient solutions of a single
compact continuous instance with non-degenerate intervals (`idealPoint ≠ antiIdealPoint`), refuting
strict vector inequalities (`<`). -/
theorem exists_isStrictlyPointBasedMaroEfficient_eq_idealPoint_and_antiIdealPoint :
    ∃ (S U : Set ℝ) (Y : ℝ → ℝ → Set ℝ) (f : ℝ → ℝ → ℝ → Fin 2 → ℝ) (x₁ x₂ : ℝ),
      IsCompact S ∧ S.Nontrivial ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ x u, IsCompact (Y x u) ∧ (Y x u).Nonempty) ∧
      Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
      x₁ ≠ x₂ ∧
      idealPoint (maroJointImage U Y f x₁) ≠ antiIdealPoint (maroJointImage U Y f x₁) ∧
      idealPoint (maroJointImage U Y f x₂) ≠ antiIdealPoint (maroJointImage U Y f x₂) ∧
      IsStrictlyPointBasedMaroEfficient S U Y f x₁ ∧
      IsStrictlyPointBasedMaroEfficient S U Y f x₂ ∧
      maroPointBasedObj U Y f x₁ = idealPoint (maroJointImage U Y f x₁) ∧
      maroPointBasedObj U Y f x₂ = antiIdealPoint (maroJointImage U Y f x₂) := by
  have hK0 : IsCompact (maroJointImage fig4U fig4Y fig4F 0) := by
    rw [maroJointImage_fig4F_zero]
    exact isCompact_Icc.image (by
      refine continuous_pi fun i ↦ ?_
      fin_cases i <;> fun_prop)
  have hK1 : IsCompact (maroJointImage fig4U fig4Y fig4F 1) := by
    rw [maroJointImage_fig4F_one]
    exact ((Set.finite_singleton _).insert _).isCompact
  have hne0 :
      idealPoint (maroJointImage fig4U fig4Y fig4F 0) ≠
        antiIdealPoint (maroJointImage fig4U fig4Y fig4F 0) := by
    intro h
    have hc := congr_fun h 0
    rw [idealPoint_fig4F_zero] at hc
    have hmem : (![4, 6] : Fin 2 → ℝ) ∈ maroJointImage fig4U fig4Y fig4F 0 := by
      rw [maroJointImage_fig4F_zero]
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, by ext i; fin_cases i <;> norm_num⟩
    have hle := le_antiIdealPoint_of_isCompact hK0 hmem 0
    simp only [Matrix.cons_val_zero] at hc hle
    linarith
  have hne1 :
      idealPoint (maroJointImage fig4U fig4Y fig4F 1) ≠
        antiIdealPoint (maroJointImage fig4U fig4Y fig4F 1) := by
    intro h
    have hc := congr_fun h 0
    rw [antiIdealPoint_fig4F_one] at hc
    have hmem : (![5, 4] : Fin 2 → ℝ) ∈ maroJointImage fig4U fig4Y fig4F 1 := by
      rw [maroJointImage_fig4F_one]
      simp
    have hle := idealPoint_le_of_isCompact hK1 hmem 0
    simp only [Matrix.cons_val_zero] at hc hle
    linarith
  exact ⟨fig4S, fig4U, fig4Y, fig4F, 0, 1,
    (by simp [fig4S_def] : Set.Finite fig4S).isCompact,
    ⟨0, by simp [fig4S_def], 1, by simp [fig4S_def], zero_ne_one⟩,
    (by simp [fig4U_def] : Set.Finite fig4U).isCompact,
    ⟨0, by simp [fig4U_def]⟩,
    fun _ _ ↦ ⟨isCompact_Icc, ⟨0, le_rfl, zero_le_one⟩⟩,
    continuous_fig4F,
    zero_ne_one, hne0, hne1,
    isStrictlyPointBasedMaroEfficient_fig4S.1,
    isStrictlyPointBasedMaroEfficient_fig4S.2,
    maroPointBasedObj_fig4F_zero.2,
    maroPointBasedObj_fig4F_one.2⟩

/-- Three-decision feasible set `{0, 1, 2} ⊆ ℝ` for the optimistic/incomparable/ambiguous
behavior benchmark. -/
@[expose]
def fig5S : Set ℝ := {0, 1, 2}

/-- Definitional equality for `Papers.arxiv_2406_07959.fig5S`. -/
theorem fig5S_def : fig5S = {0, 1, 2} := rfl

/-- Two-scenario uncertainty set `{0, 1} ⊆ ℝ` for the three-decision behavior benchmark. -/
@[expose]
def fig5U : Set ℝ := {0, 1}

/-- Definitional equality for `Papers.arxiv_2406_07959.fig5U`. -/
theorem fig5U_def : fig5U = {0, 1} := rfl

/-- Constant compact interval wait-and-see feasible set `Set.Icc 0 1` for the three-decision
behavior benchmark. -/
@[expose]
def fig5Y (_ _ : ℝ) : Set ℝ := Set.Icc 0 1

/-- Definitional equality for `Papers.arxiv_2406_07959.fig5Y`. -/
theorem fig5Y_def (x u : ℝ) : fig5Y x u = Set.Icc 0 1 := rfl

/-- Jointly continuous bi-objective polynomial map on `ℝ × ℝ × ℝ` matching the three
two-scenario nondominated front pairs (`x = 0, 1, 2`; `u = 0, 1`). -/
@[expose]
noncomputable def fig5F (x u y : ℝ) : Fin 2 → ℝ :=
  let l0 : ℝ := (x - 1) * (x - 2) / 2
  let l1 : ℝ := -x * (x - 2)
  let l2 : ℝ := x * (x - 1) / 2
  ![l0 * ((1 - u) * y + u * (2 + y)) + l1 * ((1 - u) * (3 + 2 * y) + u * (4 + 2 * y)) +
      l2 * ((1 - u) * (7 + y) + u * (8 + y)),
    l0 * ((1 - u) * (10 - y) + u * (8 - y)) + l1 * ((1 - u) * (6 - 2 * y) + u * (5 - 2 * y)) +
      l2 * ((1 - u) * (2 - y) + u * (3 - y))]

/-- Definitional equality for `Papers.arxiv_2406_07959.fig5F`. -/
theorem fig5F_def (x u y : ℝ) :
    fig5F x u y =
      let l0 : ℝ := (x - 1) * (x - 2) / 2
      let l1 : ℝ := -x * (x - 2)
      let l2 : ℝ := x * (x - 1) / 2
      ![l0 * ((1 - u) * y + u * (2 + y)) + l1 * ((1 - u) * (3 + 2 * y) + u * (4 + 2 * y)) +
          l2 * ((1 - u) * (7 + y) + u * (8 + y)),
        l0 * ((1 - u) * (10 - y) + u * (8 - y)) +
          l1 * ((1 - u) * (6 - 2 * y) + u * (5 - 2 * y)) +
          l2 * ((1 - u) * (2 - y) + u * (3 - y))] := rfl

/-- Global continuity of `(x, u, y) ↦ fig5F x u y` on `ℝ × ℝ × ℝ`. -/
theorem continuous_fig5F : Continuous (fun p : ℝ × ℝ × ℝ ↦ fig5F p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> simp only [fig5F_def] <;> fun_prop

private lemma fig5F_zero_zero (y : ℝ) : fig5F 0 0 y = ![0 + 1 * y, 10 - 1 * y] := by
  ext i; fin_cases i <;> simp [fig5F_def]

private lemma fig5F_zero_one (y : ℝ) : fig5F 0 1 y = ![2 + 1 * y, 8 - 1 * y] := by
  ext i; fin_cases i <;> simp [fig5F_def]

private lemma fig5F_one_zero (y : ℝ) : fig5F 1 0 y = ![3 + 2 * y, 6 - 2 * y] := by
  ext i; fin_cases i <;> simp [fig5F_def] <;> ring

private lemma fig5F_one_one (y : ℝ) : fig5F 1 1 y = ![4 + 2 * y, 5 - 2 * y] := by
  ext i; fin_cases i <;> simp [fig5F_def] <;> ring

private lemma fig5F_two_zero (y : ℝ) : fig5F 2 0 y = ![7 + 1 * y, 2 - 1 * y] := by
  ext i; fin_cases i <;> simp [fig5F_def] <;> ring

private lemma fig5F_two_one (y : ℝ) : fig5F 2 1 y = ![8 + 1 * y, 3 - 1 * y] := by
  ext i; fin_cases i <;> simp [fig5F_def] <;> ring

private lemma paretoFront_eq_image_of_sum_const {W : Type*} {S : Set W} {J : W → Fin 2 → ℝ}
    (c : ℝ) (hsum : ∀ y ∈ S, J y 0 + J y 1 = c) : paretoFront S J = J '' S := by
  refine Set.Subset.antisymm (paretoFront_subset_image S J) ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_paretoFront_iff]
  refine ⟨y, ⟨hy, fun y' hy' hlt ↦ ?_⟩, rfl⟩
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp hlt
  have hlt_sum : J y' 0 + J y' 1 < J y 0 + J y 1 := by
    fin_cases i <;> dsimp at hi <;> linarith [hle 0, hle 1]
  linarith [hsum y hy, hsum y' hy']

/-- On every `(x, u) ∈ fig5S × fig5U`, every wait-and-see point is inner Pareto efficient, so the
inner Pareto front `paretoFront (fig5Y x u) (fig5F x u)` equals `fig5F x u '' fig5Y x u`. -/
theorem paretoFront_fig5_eq_image {x u : ℝ} (hx : x ∈ fig5S) (hu : u ∈ fig5U) :
    paretoFront (fig5Y x u) (fig5F x u) = fig5F x u '' fig5Y x u := by
  rcases hx with rfl | rfl | rfl <;> rcases hu with rfl | rfl
  · refine paretoFront_eq_image_of_sum_const 10 fun y _ ↦ ?_
    rw [fig5F_zero_zero]; norm_num
  · refine paretoFront_eq_image_of_sum_const 10 fun y _ ↦ ?_
    rw [fig5F_zero_one]; norm_num
  · refine paretoFront_eq_image_of_sum_const 9 fun y _ ↦ ?_
    rw [fig5F_one_zero]; norm_num
  · refine paretoFront_eq_image_of_sum_const 9 fun y _ ↦ ?_
    rw [fig5F_one_one]; norm_num
  · refine paretoFront_eq_image_of_sum_const 9 fun y _ ↦ ?_
    rw [fig5F_two_zero]; norm_num
  · refine paretoFront_eq_image_of_sum_const 11 fun y _ ↦ ?_
    rw [fig5F_two_one]; norm_num

/-- Exact evaluation of `maroPointBasedObj fig5U fig5Y fig5F` at `x = 0, 1, 2`:
`f^{pb}(0) = ![2, 9]`, `f^{pb}(1) = ![4, 4]`, and `f^{pb}(2) = ![8, 2]`. -/
theorem fig5_maroPointBasedObj_eval :
    maroPointBasedObj fig5U fig5Y fig5F 0 = ![2, 9] ∧
      maroPointBasedObj fig5U fig5Y fig5F 1 = ![4, 4] ∧
      maroPointBasedObj fig5U fig5Y fig5F 2 = ![8, 2] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;>
    rw [maroPointBasedObj_apply, fig5U_def, sSup_image_pair] <;> simp only [fig5Y_def]
  · simp only [fig5F_zero_zero, fig5F_zero_one]
    fin_cases i <;> dsimp
    · rw [sInf_add_mul_Icc zero_le_one, sInf_add_mul_Icc zero_le_one]; norm_num
    · rw [sInf_sub_mul_Icc zero_le_one, sInf_sub_mul_Icc zero_le_one]; norm_num
  · simp only [fig5F_one_zero, fig5F_one_one]
    fin_cases i <;> dsimp
    · rw [sInf_add_mul_Icc (by norm_num), sInf_add_mul_Icc (by norm_num)]; norm_num
    · rw [sInf_sub_mul_Icc (by norm_num), sInf_sub_mul_Icc (by norm_num)]; norm_num
  · simp only [fig5F_two_zero, fig5F_two_one]
    fin_cases i <;> dsimp
    · rw [sInf_add_mul_Icc zero_le_one, sInf_add_mul_Icc zero_le_one]; norm_num
    · rw [sInf_sub_mul_Icc zero_le_one, sInf_sub_mul_Icc zero_le_one]; norm_num

/-- All three decisions `0`, `1`, `2` in `fig5S` are strictly point-based min-max-min
MARO-efficient. -/
theorem isStrictlyPointBasedMaroEfficient_fig5S :
    IsStrictlyPointBasedMaroEfficient fig5S fig5U fig5Y fig5F 0 ∧
      IsStrictlyPointBasedMaroEfficient fig5S fig5U fig5Y fig5F 1 ∧
      IsStrictlyPointBasedMaroEfficient fig5S fig5U fig5Y fig5F 2 := by
  obtain ⟨h0, h1, h2⟩ := fig5_maroPointBasedObj_eval
  refine ⟨⟨by simp [fig5S_def], ?_⟩, ⟨by simp [fig5S_def], ?_⟩, ⟨by simp [fig5S_def], ?_⟩⟩
  · rintro x' (rfl | rfl | rfl) hne hle
    · exact hne rfl
    · have hc := hle 0; rw [h0, h1] at hc; norm_num at hc
    · have hc := hle 0; rw [h0, h2] at hc; norm_num at hc
  · rintro x' (rfl | rfl | rfl) hne hle
    · have hc := hle 1; rw [h0, h1] at hc; norm_num at hc
    · exact hne rfl
    · have hc := hle 0; rw [h1, h2] at hc; norm_num at hc
  · rintro x' (rfl | rfl | rfl) hne hle
    · have hc := hle 1; rw [h0, h2] at hc; norm_num at hc
    · have hc := hle 1; rw [h1, h2] at hc; norm_num at hc
    · exact hne rfl

/-- At `x = 0` (`x₁`), `maroPointBasedObj fig5U fig5Y fig5F 0 = ![2, 9]` is dominated (`<` and
`≤`) by feasible joint-image points `![1, 9]` and `![2, 8]`. -/
theorem fig5_x1_dominated_by_jointImage :
    ∃ a ∈ maroJointImage fig5U fig5Y fig5F 0, a < maroPointBasedObj fig5U fig5Y fig5F 0 := by
  refine ⟨![1, 9], ?_, ?_⟩
  · refine mem_maroJointImage_iff.mpr ⟨0, by simp [fig5U_def], 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [fig5F_zero_zero]
    ext i; fin_cases i <;> norm_num
  · rw [fig5_maroPointBasedObj_eval.1, Pi.lt_def]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, 0, by norm_num⟩

/-- At `x = 1` (`x₂`), no point in `maroJointImage fig5U fig5Y fig5F 1` weakly dominates
`maroPointBasedObj fig5U fig5Y fig5F 1 = ![4, 4]`. -/
theorem fig5_x2_no_weak_dominator_in_jointImage :
    ∀ a ∈ maroJointImage fig5U fig5Y fig5F 1, ¬ a ≤ maroPointBasedObj fig5U fig5Y fig5F 1 := by
  rintro a ha hle
  rw [mem_maroJointImage_iff] at ha
  obtain ⟨u, hu, y, -, rfl⟩ := ha
  have h0 := hle 0
  have h1 := hle 1
  rw [fig5_maroPointBasedObj_eval.2.1] at h0 h1
  rcases hu with rfl | rfl
  · rw [fig5F_one_zero] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith
  · rw [fig5F_one_one] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith

/-- At `x = 2` (`x₃`), `maroPointBasedObj fig5U fig5Y fig5F 2 = ![8, 2]` is componentwise
bounded below (`a ≤ f^{pb}(2)`) by every point of the `u = 0` inner Pareto front and bounded
above (`f^{pb}(2) ≤ b`) by every point of the `u = 1` inner Pareto front. -/
theorem fig5_x3_ambiguous_fronts :
    (∀ a ∈ paretoFront (fig5Y 2 0) (fig5F 2 0), a ≤ maroPointBasedObj fig5U fig5Y fig5F 2) ∧
      (∀ b ∈ paretoFront (fig5Y 2 1) (fig5F 2 1), maroPointBasedObj fig5U fig5Y fig5F 2 ≤ b) := by
  rw [paretoFront_fig5_eq_image (by simp [fig5S_def]) (by simp [fig5U_def]),
    paretoFront_fig5_eq_image (by simp [fig5S_def]) (by simp [fig5U_def]),
    fig5_maroPointBasedObj_eval.2.2]
  constructor
  · rintro _ ⟨y, hy, rfl⟩ i
    rw [fig5F_two_zero]
    rw [fig5Y_def] at hy
    fin_cases i <;> simp <;> linarith [hy.1, hy.2]
  · rintro _ ⟨y, hy, rfl⟩ i
    rw [fig5F_two_one]
    rw [fig5Y_def] at hy
    fin_cases i <;> simp <;> linarith [hy.1, hy.2]

/-- Combined continuous compact three-decision benchmark exhibiting optimistic (`x₁`),
incomparable (`x₂`), and ambiguous (`x₃`) behavior of `maroPointBasedObj` relative to the
scenario-reaction objective images and inner Pareto fronts. -/
theorem fig5_optimistic_and_incomparable_and_ambiguous :
    (∃ a ∈ maroJointImage fig5U fig5Y fig5F 0, a ≤ maroPointBasedObj fig5U fig5Y fig5F 0) ∧
      (∀ a ∈ maroJointImage fig5U fig5Y fig5F 1, ¬ a ≤ maroPointBasedObj fig5U fig5Y fig5F 1) ∧
      (∀ a ∈ paretoFront (fig5Y 2 0) (fig5F 2 0), a ≤ maroPointBasedObj fig5U fig5Y fig5F 2) ∧
      (∀ b ∈ paretoFront (fig5Y 2 1) (fig5F 2 1), maroPointBasedObj fig5U fig5Y fig5F 2 ≤ b) :=
  ⟨let ⟨a, ha, hlt⟩ := fig5_x1_dominated_by_jointImage; ⟨a, ha, hlt.le⟩,
    fig5_x2_no_weak_dominator_in_jointImage,
    fig5_x3_ambiguous_fronts.1,
    fig5_x3_ambiguous_fronts.2⟩

end PlanarBenchmarks

/-! ### Objective-space image and nondominance -/

section ObjectiveImage

/-- The point-based min-max-min MARO-efficiency objective space image
`{z | ∃ x, IsPointBasedMaroEfficient S U Y f x ∧ maroPointBasedObj U Y f x = z}`. -/
@[expose]
def maroPointBasedImage {X Ω W ι : Type*} (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) : Set (ι → ℝ) :=
  {z | ∃ x, IsPointBasedMaroEfficient S U Y f x ∧ maroPointBasedObj U Y f x = z}

/-- Definitional equality for `Papers.arxiv_2406_07959.maroPointBasedImage`. -/
theorem maroPointBasedImage_def {X Ω W ι : Type*} (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) :
    maroPointBasedImage S U Y f =
      {z | ∃ x, IsPointBasedMaroEfficient S U Y f x ∧ maroPointBasedObj U Y f x = z} := rfl

@[simp, grind =]
theorem mem_maroPointBasedImage_iff {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {z : ι → ℝ} :
    z ∈ maroPointBasedImage S U Y f ↔
      ∃ x, IsPointBasedMaroEfficient S U Y f x ∧ maroPointBasedObj U Y f x = z := Iff.rfl

/-- Bridge identifying `maroPointBasedImage S U Y f` with
`paretoFront S (maroPointBasedObj U Y f)`. -/
theorem maroPointBasedImage_eq_paretoFront {X Ω W ι : Type*} (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) :
    maroPointBasedImage S U Y f = paretoFront S (maroPointBasedObj U Y f) := by
  ext z
  simp only [mem_maroPointBasedImage_iff, mem_paretoFront_iff, isPointBasedMaroEfficient_iff]

/-- Every point of `maroPointBasedImage S U Y f` lies in `maroPointBasedObj U Y f '' S`. -/
theorem maroPointBasedImage_subset_image {X Ω W ι : Type*} (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) :
    maroPointBasedImage S U Y f ⊆ maroPointBasedObj U Y f '' S := by
  rw [maroPointBasedImage_eq_paretoFront]
  exact paretoFront_subset_image S (maroPointBasedObj U Y f)

/-- Every point `z ∈ maroPointBasedImage S U Y f` is nondominated (`IsEfficient`) in the full
point-based objective image `maroPointBasedObj U Y f '' S`. -/
theorem isEfficient_of_mem_maroPointBasedImage {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {z : ι → ℝ}
    (hz : z ∈ maroPointBasedImage S U Y f) :
    IsEfficient (maroPointBasedObj U Y f '' S) id z := by
  obtain ⟨x, hx, rfl⟩ := mem_maroPointBasedImage_iff.mp hz
  refine ⟨⟨x, hx.mem, rfl⟩, ?_⟩
  rintro _ ⟨x', hx', rfl⟩ hlt
  exact hx.not_lt hx' hlt

/-- Explicit nondominance in `maroPointBasedObj U Y f '' S`: no point
`z' ∈ maroPointBasedObj U Y f '' S` satisfies `z' < z` when `z ∈ maroPointBasedImage S U Y f`. -/
theorem not_lt_of_mem_maroPointBasedImage {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {z : ι → ℝ}
    (hz : z ∈ maroPointBasedImage S U Y f) :
    ∀ z' ∈ maroPointBasedObj U Y f '' S, ¬ z' < z :=
  (isEfficient_of_mem_maroPointBasedImage hz).2

/-- Every point `z ∈ maroPointBasedImage S U Y f` is mutually nondominated inside
`maroPointBasedImage S U Y f` itself. -/
theorem isEfficient_self_of_mem_maroPointBasedImage {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {z : ι → ℝ}
    (hz : z ∈ maroPointBasedImage S U Y f) :
    IsEfficient (maroPointBasedImage S U Y f) id z :=
  (isEfficient_of_mem_maroPointBasedImage hz).of_subset (maroPointBasedImage_subset_image S U Y f)
    hz

/-- Exact equality `maroPointBasedImage S U Y f = paretoSet (maroPointBasedObj U Y f '' S) id`. -/
theorem maroPointBasedImage_eq_paretoSet_image {X Ω W ι : Type*} (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) :
    maroPointBasedImage S U Y f = paretoSet (maroPointBasedObj U Y f '' S) id := by
  ext z
  rw [mem_paretoSet_iff]
  refine ⟨isEfficient_of_mem_maroPointBasedImage, fun hz ↦ ?_⟩
  obtain ⟨⟨x, hx, rfl⟩, hnd⟩ := hz
  refine mem_maroPointBasedImage_iff.mpr ⟨x, ⟨hx, fun x' hx' hlt ↦ ?_⟩, rfl⟩
  exact hnd (maroPointBasedObj U Y f x') ⟨x', hx', rfl⟩ hlt

/-- Idempotent Pareto-set characterization of `maroPointBasedImage S U Y f`. -/
theorem maroPointBasedImage_eq_paretoSet_self {X Ω W ι : Type*} (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) :
    maroPointBasedImage S U Y f = paretoSet (maroPointBasedImage S U Y f) id :=
  Set.Subset.antisymm
    (fun _ hz ↦ mem_paretoSet_iff.mpr (isEfficient_self_of_mem_maroPointBasedImage hz))
    (paretoSet_subset (maroPointBasedImage S U Y f) id)

/-- The weakly point-based min-max-min MARO-efficiency objective space image
`{z | ∃ x, IsWeaklyPointBasedMaroEfficient S U Y f x ∧ maroPointBasedObj U Y f x = z}`. -/
@[expose]
def weakMaroPointBasedImage {X Ω W ι : Type*} (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) : Set (ι → ℝ) :=
  {z | ∃ x, IsWeaklyPointBasedMaroEfficient S U Y f x ∧ maroPointBasedObj U Y f x = z}

/-- Definitional equality for `Papers.arxiv_2406_07959.weakMaroPointBasedImage`. -/
theorem weakMaroPointBasedImage_def {X Ω W ι : Type*} (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) :
    weakMaroPointBasedImage S U Y f =
      {z | ∃ x, IsWeaklyPointBasedMaroEfficient S U Y f x ∧ maroPointBasedObj U Y f x = z} :=
  rfl

@[simp, grind =]
theorem mem_weakMaroPointBasedImage_iff {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {z : ι → ℝ} :
    z ∈ weakMaroPointBasedImage S U Y f ↔
      ∃ x, IsWeaklyPointBasedMaroEfficient S U Y f x ∧ maroPointBasedObj U Y f x = z := Iff.rfl

/-- Bridge identifying `weakMaroPointBasedImage S U Y f` with
`weakParetoFront S (maroPointBasedObj U Y f)`. -/
theorem weakMaroPointBasedImage_eq_weakParetoFront {X Ω W ι : Type*} (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) :
    weakMaroPointBasedImage S U Y f = weakParetoFront S (maroPointBasedObj U Y f) := by
  ext z
  simp only [mem_weakMaroPointBasedImage_iff, mem_weakParetoFront_iff,
    isWeaklyPointBasedMaroEfficient_iff]

/-- Every point of `weakMaroPointBasedImage S U Y f` lies in `maroPointBasedObj U Y f '' S`. -/
theorem weakMaroPointBasedImage_subset_image {X Ω W ι : Type*} (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) :
    weakMaroPointBasedImage S U Y f ⊆ maroPointBasedObj U Y f '' S := by
  rw [weakMaroPointBasedImage_eq_weakParetoFront]
  exact weakParetoFront_subset_image S (maroPointBasedObj U Y f)

/-- On `[Nonempty ι]`, `maroPointBasedImage` is contained in `weakMaroPointBasedImage`. -/
theorem maroPointBasedImage_subset_weakMaroPointBasedImage {X Ω W ι : Type*} [Nonempty ι]
    (S : Set X) (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) :
    maroPointBasedImage S U Y f ⊆ weakMaroPointBasedImage S U Y f := by
  rw [maroPointBasedImage_eq_paretoFront, weakMaroPointBasedImage_eq_weakParetoFront]
  exact paretoFront_subset_weakParetoFront S (maroPointBasedObj U Y f)

/-- Every point `z ∈ weakMaroPointBasedImage S U Y f` is weakly nondominated (`IsWeaklyEfficient`)
in `maroPointBasedObj U Y f '' S`. -/
theorem isWeaklyEfficient_of_mem_weakMaroPointBasedImage {X Ω W ι : Type*} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {z : ι → ℝ}
    (hz : z ∈ weakMaroPointBasedImage S U Y f) :
    IsWeaklyEfficient (maroPointBasedObj U Y f '' S) id z := by
  obtain ⟨x, hx, rfl⟩ := mem_weakMaroPointBasedImage_iff.mp hz
  refine ⟨⟨x, hx.mem, rfl⟩, ?_⟩
  rintro _ ⟨x', hx', rfl⟩ hdom
  exact hx.not_stronglyDominates hx' hdom

/-- Explicit weak nondominance in `maroPointBasedObj U Y f '' S`: no point
`z' ∈ maroPointBasedObj U Y f '' S` strongly dominates `z ∈ weakMaroPointBasedImage S U Y f`. -/
theorem not_stronglyDominates_of_mem_weakMaroPointBasedImage {X Ω W ι : Type*} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {z : ι → ℝ}
    (hz : z ∈ weakMaroPointBasedImage S U Y f) :
    ∀ z' ∈ maroPointBasedObj U Y f '' S, ¬ StronglyDominates z' z :=
  (isWeaklyEfficient_of_mem_weakMaroPointBasedImage hz).2

/-- Every point `z ∈ weakMaroPointBasedImage S U Y f` is weakly nondominated inside
`weakMaroPointBasedImage S U Y f` itself. -/
theorem isWeaklyEfficient_self_of_mem_weakMaroPointBasedImage {X Ω W ι : Type*} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {z : ι → ℝ}
    (hz : z ∈ weakMaroPointBasedImage S U Y f) :
    IsWeaklyEfficient (weakMaroPointBasedImage S U Y f) id z :=
  (isWeaklyEfficient_of_mem_weakMaroPointBasedImage hz).of_subset
    (weakMaroPointBasedImage_subset_image S U Y f) hz

/-- Exact equality
`weakMaroPointBasedImage S U Y f = weakParetoSet (maroPointBasedObj U Y f '' S) id`. -/
theorem weakMaroPointBasedImage_eq_weakParetoSet_image {X Ω W ι : Type*} (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) :
    weakMaroPointBasedImage S U Y f = weakParetoSet (maroPointBasedObj U Y f '' S) id := by
  ext z
  rw [mem_weakParetoSet_iff]
  refine ⟨isWeaklyEfficient_of_mem_weakMaroPointBasedImage, fun hz ↦ ?_⟩
  obtain ⟨⟨x, hx, rfl⟩, hnd⟩ := hz
  refine mem_weakMaroPointBasedImage_iff.mpr ⟨x, ⟨hx, fun x' hx' hdom ↦ ?_⟩, rfl⟩
  exact hnd (maroPointBasedObj U Y f x') ⟨x', hx', rfl⟩ hdom

/-- Idempotent weak-Pareto-set characterization of `weakMaroPointBasedImage S U Y f`. -/
theorem weakMaroPointBasedImage_eq_weakParetoSet_self {X Ω W ι : Type*} (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) :
    weakMaroPointBasedImage S U Y f = weakParetoSet (weakMaroPointBasedImage S U Y f) id :=
  Set.Subset.antisymm
    (fun _ hz ↦
      mem_weakParetoSet_iff.mpr (isWeaklyEfficient_self_of_mem_weakMaroPointBasedImage hz))
    (weakParetoSet_subset (weakMaroPointBasedImage S U Y f) id)

/-- Separation witness showing `IsPointBasedMaroEfficient` does not imply
`IsStrictlyPointBasedMaroEfficient` on a compact continuous instance when two distinct decisions
share the same `maroPointBasedObj`. -/
theorem exists_isPointBasedMaroEfficient_not_strict :
    ∃ (S U : Set ℝ) (Y : ℝ → ℝ → Set ℝ) (f : ℝ → ℝ → ℝ → Fin 2 → ℝ) (x : ℝ),
      IsCompact S ∧ S.Nonempty ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ x' u, IsCompact (Y x' u) ∧ (Y x' u).Nonempty) ∧
      Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
      IsPointBasedMaroEfficient S U Y f x ∧ ¬ IsStrictlyPointBasedMaroEfficient S U Y f x := by
  let S : Set ℝ := {0, 1}
  let U : Set ℝ := {0}
  let Y : ℝ → ℝ → Set ℝ := fun _ _ ↦ {0}
  let f : ℝ → ℝ → ℝ → Fin 2 → ℝ := fun _ _ _ ↦ ![1, 2]
  have hval : ∀ x, maroPointBasedObj U Y f x = ![1, 2] := fun x ↦ by
    ext i; exact maroPointBasedObj_eq_of_eq_singleton f (x := x) rfl rfl i
  refine ⟨S, U, Y, f, 0, ((Set.finite_singleton _).insert _).isCompact, Set.insert_nonempty _ _,
    (Set.finite_singleton _).isCompact, Set.singleton_nonempty _,
    fun _ _ ↦ ⟨(Set.finite_singleton _).isCompact, Set.singleton_nonempty _⟩, continuous_const,
    ⟨by simp [S], fun x' _ hlt ↦ ?_⟩, fun hstr ↦ ?_⟩
  · rw [hval x', hval 0] at hlt
    exact lt_irrefl _ hlt
  · refine hstr.not_le (x' := 1) (by simp [S]) one_ne_zero ?_
    rw [hval 1, hval 0]

/-- Separation witness showing `IsWeaklyPointBasedMaroEfficient` does not imply
`IsPointBasedMaroEfficient` on a compact continuous instance. -/
theorem exists_isWeaklyPointBasedMaroEfficient_not_efficient :
    ∃ (S U : Set ℝ) (Y : ℝ → ℝ → Set ℝ) (f : ℝ → ℝ → ℝ → Fin 2 → ℝ) (x : ℝ),
      IsCompact S ∧ S.Nonempty ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ x' u, IsCompact (Y x' u) ∧ (Y x' u).Nonempty) ∧
      Continuous (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
      IsWeaklyPointBasedMaroEfficient S U Y f x ∧ ¬ IsPointBasedMaroEfficient S U Y f x := by
  let S : Set ℝ := {0, 1}
  let U : Set ℝ := {0}
  let Y : ℝ → ℝ → Set ℝ := fun _ _ ↦ {0}
  let f : ℝ → ℝ → ℝ → Fin 2 → ℝ := fun x _ _ ↦ ![1, 2 - x]
  have hval0 : maroPointBasedObj U Y f 0 = ![1, 2] := by
    ext i
    rw [maroPointBasedObj_eq_of_eq_singleton f (x := 0) (u₀ := 0) (y₀ := 0) rfl rfl i]
    fin_cases i <;> simp [f]
  have hval1 : maroPointBasedObj U Y f 1 = ![1, 1] := by
    ext i
    rw [maroPointBasedObj_eq_of_eq_singleton f (x := 1) (u₀ := 0) (y₀ := 0) rfl rfl i]
    fin_cases i <;> norm_num [f]
  refine ⟨S, U, Y, f, 0, ((Set.finite_singleton _).insert _).isCompact, Set.insert_nonempty _ _,
    (Set.finite_singleton _).isCompact, Set.singleton_nonempty _,
    fun _ _ ↦ ⟨(Set.finite_singleton _).isCompact, Set.singleton_nonempty _⟩, ?_,
    ⟨by simp [S], ?_⟩, fun heff ↦ ?_⟩
  · refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_const.sub continuous_fst
  · rintro x' (rfl | rfl) hdom
    · exact StronglyDominates.irrefl _ hdom
    · have h0 := hdom 0
      rw [hval1, hval0] at h0
      norm_num at h0
  · refine heff.not_lt (x' := 1) (by simp [S]) ?_
    rw [hval1, hval0, Pi.lt_def]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, 1, by norm_num⟩

end ObjectiveImage

end Papers.arxiv_2406_07959
