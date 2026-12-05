module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nino Guallart, "Modal Semantics for
   Reasoning with Probability and Uncertainty", arXiv:2404.15461 (v1),
   https://arxiv.org/abs/2404.15461. Original paper copyright (c) 2024 Nino Guallart, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Capacity.BasicProbAssignment
public import Papers.arxiv_2404_15461.BeliefFrame

import Mathlib.Data.Fintype.Powerset

/-!
# Elementary Sets, Certainty Cores, and Additive Belief Neighbourhood Frames

This module formalizes Section 5 of Nino Guallart, *Modal Semantics for Reasoning with Probability
and Uncertainty* (`arXiv:2404.15461v1`), under standard Lean axioms:

- **Core-completeness and elementary sets**: on finite carriers, all threshold neighbourhoods are
  core-complete; `BeliefNbhdFrame.elementarySets F w` ($N_{> 0}(w)^{\mathcal{NC}}$) consists of the
  minimal positive-belief subsets, forms a $\subseteq$-antichain whose beliefs sum to at most $1$
  unconditionally, and need not be pairwise disjoint without additivity.
- **Interior operator and certainty-core decomposition**: `BeliefNbhdFrame.interior` defines
  $\mathrm{int}_N(X)$ as the union of elementary subsets of $X$, satisfying
  $\bigcup N_{> 0}(w)^{\mathcal{NC}} \subseteq \bigcap N_1(w)$ with equality under pairwise
  disjointness and unit elementary-belief sum.
- **Additive frames and well-defined sets**: additive frames (`BeliefNbhdFrame.IsAdditive`) are
  characterized by singleton elementary sets summing to $1$, unit singleton-belief sums, or exact
  complement additivity, and make every subset well-defined (`BeliefNbhdFrame.IsWellDefinedSet`)
  with $b(w, X) = b(w, \mathrm{int}_N(X))$.

## Main declarations

- `Papers.arxiv_2404_15461.BeliefNbhdFrame.isCoreComplete_nbhdGe`,
  `BeliefNbhdFrame.isCoreComplete_nbhdGt`, `BeliefNbhdFrame.elementarySets`,
  `BeliefNbhdFrame.isAntichain_elementarySets`,
  `BeliefNbhdFrame.exists_not_pairwiseDisjoint_elementarySets`, `BeliefNbhdFrame.interior`:
  core-completeness, elementary sets, and interior operator.
- `Papers.arxiv_2404_15461.BeliefNbhdFrame.sUnion_elementarySets_subset_core_nbhdGe_one`,
  `BeliefNbhdFrame.core_nbhdGe_one_eq_sUnion_of_pairwiseDisjoint_of_tsum_eq_one`,
  `BeliefNbhdFrame.tsum_elementarySets_le_one`: certainty-core inclusion and decomposition, and
  unconditional elementary-belief sum bound.
- `Papers.arxiv_2404_15461.BeliefNbhdFrame.IsAdditive`,
  `BeliefNbhdFrame.isAdditive_iff_singleton_elementarySets_and_tsum_eq_one`,
  `BeliefNbhdFrame.isAdditive_iff_tsum_singleton_eq_one`,
  `BeliefNbhdFrame.isAdditive_iff_forall_add_compl_eq_one`, `BeliefNbhdFrame.IsWellDefinedSet`,
  `BeliefNbhdFrame.IsWellDefinedSet.b_eq_b_interior`, `BeliefNbhdFrame.IsAdditive.isWellDefinedSet`,
  `BeliefNbhdFrame.IsAdditive.b_eq_b_interior`: additive belief neighbourhood frames,
  characterizations, and well-defined sets.

## Source correspondence

- `main.tex`, Section 5 `\label{sec:NMC}` (lines 409–529):
  - Non-monotonic core and core-completeness (lines 418, 430–438):
    `BeliefNbhdFrame.nonMonotonicCore_nbhdGe_zero`, `BeliefNbhdFrame.nonMonotonicCore_nbhdGe_one`,
    `BeliefNbhdFrame.isCoreComplete_nbhdGe`, `BeliefNbhdFrame.isCoreComplete_nbhdGt`,
    `BeliefNbhdFrame.elementarySets`, `BeliefNbhdFrame.isAntichain_elementarySets`.
  - `\label{core-element-1}`, `\label{bel-X}` (lines 449–473, 527):
    `BeliefNbhdFrame.exists_disjoint_elementarySets_subset`, `BeliefNbhdFrame.interior`,
    `BeliefNbhdFrame.b_interior_le`, `BeliefNbhdFrame.b_eq_zero_of_interior_eq_empty`,
    `BeliefNbhdFrame.tsum_elementarySets_subset_le_b_interior`.
  - `\label{decomp-core}` and `\label{core-element-2}` (lines 475–493):
    `BeliefNbhdFrame.elementarySet_subset_core_nbhdGe_one`,
    `BeliefNbhdFrame.sUnion_elementarySets_subset_core_nbhdGe_one`,
    `BeliefNbhdFrame.interior_core_nbhdGe_one_eq_interior_univ`,
    `BeliefNbhdFrame.core_nbhdGe_one_eq_sUnion_of_pairwiseDisjoint_of_tsum_eq_one`,
    `BeliefNbhdFrame.tsum_elementarySets_le_one`.
  - `\label{additN}`, `\label{b-X-1}` (lines 497–527):
    `BeliefNbhdFrame.IsAdditive`, `BeliefNbhdFrame.IsAdditive.elementarySets_eq_singletons`,
    `BeliefNbhdFrame.IsAdditive.pairwiseDisjoint_elementarySets`,
    `BeliefNbhdFrame.IsAdditive.tsum_elementarySets_eq_one`,
    `BeliefNbhdFrame.isAdditive_iff_singleton_elementarySets_and_tsum_eq_one`,
    `BeliefNbhdFrame.isAdditive_iff_tsum_singleton_eq_one`,
    `BeliefNbhdFrame.isAdditive_iff_forall_add_compl_eq_one`,
    `BeliefNbhdFrame.IsWellDefinedSet`, `BeliefNbhdFrame.IsWellDefinedSet.b_eq_b_interior`,
    `BeliefNbhdFrame.b_eq_b_interior_of_tsum_eq_one`,
    `BeliefNbhdFrame.IsAdditive.isWellDefinedSet`, `BeliefNbhdFrame.IsAdditive.b_eq_b_interior`.

## Formalization Notes

- In Section 5 (lines 440–445, 475–485, 505–511), minimal positive-belief subsets
  $N_{> 0}(w)^{\mathcal{NC}}$ form an inclusion antichain
  (`BeliefNbhdFrame.isAntichain_elementarySets`) rather than necessarily being pairwise disjoint on
  general non-additive belief functions
  (`BeliefNbhdFrame.exists_not_pairwiseDisjoint_elementarySets`).
- Accordingly, $\bigcup N_{> 0}(w)^{\mathcal{NC}} \subseteq \bigcap N_1(w)$ holds unconditionally
  (`BeliefNbhdFrame.sUnion_elementarySets_subset_core_nbhdGe_one`) with equality under pairwise
  disjointness and unit elementary-belief sum
  (`BeliefNbhdFrame.core_nbhdGe_one_eq_sUnion_of_pairwiseDisjoint_of_tsum_eq_one`) and on all
  additive frames (`BeliefNbhdFrame.IsAdditive.core_nbhdGe_one_eq_sUnion_elementarySets`), while
  `\label{core-element-2}` (`BeliefNbhdFrame.tsum_elementarySets_le_one`) holds unconditionally.
- In `\label{moon-zappa}`, non-singleton focal elements (such as $W$ under the vacuous belief
  function for $|W| \ge 2$) can satisfy $\sum_{E \in N_{> 0}(w)^{\mathcal{NC}}} b(w, E) = 1$ without
  additivity; additivity is equivalent to all elementary sets being singletons together with unit
  elementary-belief sum (`BeliefNbhdFrame.isAdditive_iff_singleton_elementarySets_and_tsum_eq_one`).
- In `\label{bel-X}` (line 469), `$b(w, X) \geqslant \mathtt{int}_N(X)$` omits $b(w, \cdot)$ on the
  right-hand side (`BeliefNbhdFrame.b_interior_le`), matching line 527.
-/

@[expose] public section

namespace Papers.arxiv_2404_15461

universe w

namespace BeliefNbhdFrame

/-! ### Private Finite-Sum and Mass Helpers -/

private lemma indicator_singleton_nonneg {α : Type*} (x : α) {c : ℝ} (hc : 0 ≤ c) (y : α) :
    0 ≤ Set.indicator {x} (fun _ ↦ c) y := by
  by_cases hy : y = x
  · subst hy; simp [hc]
  · simp [hy]

private lemma sum_indicator_singleton {α : Type*} [Fintype α] (x : α) (c : ℝ) :
    (∑ y : α, Set.indicator {x} (fun _ ↦ c) y) = c := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; exact Set.indicator_of_notMem hy _
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

private lemma indicator_singleton_empty {W : Type*} {S : Set W} (hS : S.Nonempty) (c : ℝ) :
    Set.indicator {S} (fun _ ↦ c) ∅ = 0 :=
  Set.indicator_of_notMem (fun h ↦ hS.ne_empty (Set.mem_singleton_iff.mp h).symm) _

private lemma sum_subset_indicator_singleton {W : Type*} [Fintype (Set W)] (S X : Set W)
    (c : ℝ) :
    (∑ B : Set W, Set.indicator {B : Set W | B ⊆ X} (Set.indicator {S} (fun _ ↦ c)) B) =
      Set.indicator {T : Set W | T ⊆ X} (fun _ ↦ c) S := by
  rw [Finset.sum_eq_single S]
  · by_cases hSX : S ⊆ X <;> simp [hSX]
  · intro B _ hBS
    by_cases hBX : B ⊆ X
    · rw [Set.indicator_of_mem hBX, Set.indicator_of_notMem hBS]
    · exact Set.indicator_of_notMem hBX _
  · intro hS; exact False.elim (hS (Finset.mem_univ S))

private lemma pair_subset_iff {α : Type*} {a b : α} {X : Set α} :
    ({a, b} : Set α) ⊆ X ↔ a ∈ X ∧ b ∈ X := by
  rw [Set.insert_subset_iff, Set.singleton_subset_iff]

/-! ### Non-Monotonic Cores, Elementary Sets, and Interior Operator -/

section ElementaryAndInterior

variable {W : Type w}

/-- On a finite world carrier `W`, every weak threshold neighbourhood frame `F.nbhdGe α` is
core-complete. -/
theorem isCoreComplete_nbhdGe [Finite W] (F : BeliefNbhdFrame W) (α : ℝ) :
    (F.nbhdGe α).IsCoreComplete :=
  NeighborhoodFrame.isCoreComplete_of_finite (F.nbhdGe α)

/-- On a finite world carrier `W`, every strict threshold neighbourhood frame `F.nbhdGt α` is
core-complete. -/
theorem isCoreComplete_nbhdGt [Finite W] (F : BeliefNbhdFrame W) (α : ℝ) :
    (F.nbhdGt α).IsCoreComplete :=
  NeighborhoodFrame.isCoreComplete_of_finite (F.nbhdGt α)

/-- The non-monotonic core of `F.nbhdGe 0` at every world `w` is `{∅}`. -/
@[simp]
theorem nonMonotonicCore_nbhdGe_zero (F : BeliefNbhdFrame W) (w : W) :
    (F.nbhdGe 0).nonMonotonicCore w = {∅} :=
  (F.isAugmented_nbhdGe_zero.nonMonotonicCore_eq_singleton_core w).trans
    (by rw [F.core_nbhdGe_zero])

/-- On a finite world carrier `W`, the non-monotonic core of `F.nbhdGe 1` at `w` is the singleton
`{(F.nbhdGe 1).core w}`. -/
@[simp]
theorem nonMonotonicCore_nbhdGe_one [Finite W] (F : BeliefNbhdFrame W) (w : W) :
    (F.nbhdGe 1).nonMonotonicCore w = {(F.nbhdGe 1).core w} :=
  F.isAugmented_nbhdGe_one.nonMonotonicCore_eq_singleton_core w

/-- The collection $N_{> 0}(w)^{\mathcal{NC}}$ of *elementary sets* at world `w` in a belief
neighbourhood frame `F`, defined as the non-monotonic core of `F.nbhdGt 0` at `w` (the
`⊆`-minimal subsets of positive belief at `w`). -/
def elementarySets (F : BeliefNbhdFrame W) (w : W) : Set (Set W) :=
  (F.nbhdGt 0).nonMonotonicCore w

/-- Definitional expansion of `BeliefNbhdFrame.elementarySets`. -/
lemma elementarySets_def (F : BeliefNbhdFrame W) (w : W) :
    F.elementarySets w = (F.nbhdGt 0).nonMonotonicCore w := rfl

/-- A subset `E ⊆ W` is an elementary set at `w` if and only if `0 < F.b w E` and every proper
subset `Y ⊂ E` has belief `F.b w Y = 0`. -/
@[simp, grind =]
theorem mem_elementarySets_iff {F : BeliefNbhdFrame W} {w : W} {E : Set W} :
    E ∈ F.elementarySets w ↔ 0 < F.b w E ∧ ∀ Y : Set W, Y ⊂ E → F.b w Y = 0 := by
  rw [elementarySets_def, NeighborhoodFrame.mem_nonMonotonicCore_iff, mem_nbhdGt_toLocal_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun Y ↦ imp_congr_right fun _ ↦ ?_
  rw [mem_nbhdGt_toLocal_iff, not_lt]
  exact ⟨fun h ↦ le_antisymm h (F.b_nonneg w Y), fun h ↦ h.le⟩

/-- Every elementary set `E ∈ F.elementarySets w` is nonempty. -/
theorem nonempty_of_mem_elementarySets {F : BeliefNbhdFrame W} {w : W} {E : Set W}
    (hE : E ∈ F.elementarySets w) : E.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  have hpos := (mem_elementarySets_iff.mp hE).1
  rw [F.b_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Every singleton `{x}` of positive belief `0 < F.b w {x}` is an elementary set at `w`. -/
theorem singleton_mem_elementarySets_iff {F : BeliefNbhdFrame W} {w x : W} :
    ({x} : Set W) ∈ F.elementarySets w ↔ 0 < F.b w {x} := by
  rw [mem_elementarySets_iff]
  refine ⟨fun h ↦ h.1, fun hpos ↦ ⟨hpos, fun Y hY ↦ ?_⟩⟩
  rw [Set.ssubset_singleton_iff.mp hY, F.b_empty]

/-- The elementary sets `F.elementarySets w` form an antichain under subset inclusion `⊆`. -/
theorem isAntichain_elementarySets (F : BeliefNbhdFrame W) (w : W) :
    IsAntichain (· ⊆ ·) (F.elementarySets w) :=
  NeighborhoodFrame.isAntichain_nonMonotonicCore (F.nbhdGt 0) w

/-- Sharpness witness on `Fin 3`: there exists a non-additive belief neighbourhood frame whose
elementary sets `{0, 1}` and `{0, 2}` overlap at `0`, demonstrating that `F.elementarySets w` need
not be pairwise disjoint without additivity. -/
theorem exists_not_pairwiseDisjoint_elementarySets :
    ∃ F : BeliefNbhdFrame (Fin 3), ¬ (F.elementarySets 0).PairwiseDisjoint id := by
  classical
  cases nonempty_fintype (Set (Fin 3))
  let m : Set (Fin 3) → ℝ := fun A ↦
    Set.indicator {{0, 1}} (fun _ ↦ 1 / 2) A + Set.indicator {{0, 2}} (fun _ ↦ 1 / 2) A
  have hm : MeasureTheory.IsBasicProbAssignment m := by
    rw [MeasureTheory.isBasicProbAssignment_iff]
    refine ⟨?_, fun A ↦ add_nonneg (indicator_singleton_nonneg _ (by norm_num) A)
      (indicator_singleton_nonneg _ (by norm_num) A), ?_⟩
    · dsimp only [m]
      rw [indicator_singleton_empty (by simp), indicator_singleton_empty (by simp), add_zero]
    · rw [tsum_fintype]
      simp only [m, Finset.sum_add_distrib, sum_indicator_singleton]
      norm_num
  let F : BeliefNbhdFrame (Fin 3) := ⟨fun _ ↦ MeasureTheory.beliefOfMass m,
    fun _ ↦ hm.isBeliefFunction_beliefOfMass⟩
  have hFeval : ∀ X : Set (Fin 3), F.b 0 X =
      Set.indicator {T : Set (Fin 3) | T ⊆ X} (fun _ ↦ 1 / 2) {0, 1} +
      Set.indicator {T : Set (Fin 3) | T ⊆ X} (fun _ ↦ 1 / 2) {0, 2} := by
    intro X
    change MeasureTheory.beliefOfMass m X = _
    rw [MeasureTheory.beliefOfMass_def, tsum_fintype]
    have hsp : ∀ B : Set (Fin 3), Set.indicator {B | B ⊆ X} m B =
        Set.indicator {B | B ⊆ X} (Set.indicator {{0, 1}} (fun _ ↦ 1 / 2)) B +
        Set.indicator {B | B ⊆ X} (Set.indicator {{0, 2}} (fun _ ↦ 1 / 2)) B := by
      intro B; by_cases hBX : B ⊆ X <;> simp [m, hBX]
    simp_rw [hsp, Finset.sum_add_distrib, sum_subset_indicator_singleton]
  refine ⟨F, fun hdisj ↦ ?_⟩
  have hE1 : ({0, 1} : Set (Fin 3)) ∈ F.elementarySets 0 := by
    rw [mem_elementarySets_iff]
    refine ⟨?_, fun Y hY ↦ ?_⟩
    · rw [hFeval]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, pair_subset_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      norm_num
    · rw [hFeval]
      have hn1 : ¬ ({0, 1} : Set (Fin 3)) ⊆ Y := fun h ↦ hY.not_subset h
      have hn2 : ¬ ({0, 2} : Set (Fin 3)) ⊆ Y := fun h ↦ by
        have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hY.subset (h (by simp))
        simp at this
      rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2, add_zero]
  have hE2 : ({0, 2} : Set (Fin 3)) ∈ F.elementarySets 0 := by
    rw [mem_elementarySets_iff]
    refine ⟨?_, fun Y hY ↦ ?_⟩
    · rw [hFeval]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, pair_subset_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      norm_num
    · rw [hFeval]
      have hn2 : ¬ ({0, 2} : Set (Fin 3)) ⊆ Y := fun h ↦ hY.not_subset h
      have hn1 : ¬ ({0, 1} : Set (Fin 3)) ⊆ Y := fun h ↦ by
        have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := hY.subset (h (by simp))
        simp at this
      rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2, add_zero]
  have hne : ({0, 1} : Set (Fin 3)) ≠ {0, 2} := by
    intro h
    have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ by simp
    simp at this
  have hd := hdisj hE1 hE2 hne
  exact Set.disjoint_left.mp hd (by simp : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3))) (by simp)

/-- On a finite world carrier `W`, every positive-belief subset `X ∈ (F.nbhdGt 0).toLocal w`
contains the union of a nonempty pairwise-disjoint collection of elementary sets. -/
theorem exists_disjoint_elementarySets_subset [Finite W] (F : BeliefNbhdFrame W) {w : W}
    {X : Set W} (hX : X ∈ (F.nbhdGt 0).toLocal w) :
    ∃ C ⊆ F.elementarySets w, C.Nonempty ∧ C.PairwiseDisjoint id ∧ ⋃₀ C ⊆ X := by
  obtain ⟨E, hE, hEX⟩ := F.isCoreComplete_nbhdGt 0 w hX
  exact ⟨{E}, Set.singleton_subset_iff.mpr hE, Set.singleton_nonempty E,
    Set.pairwiseDisjoint_singleton E id, by simpa using hEX⟩

/-- The elementary-set interior $\mathrm{int}_N(X)$ of a proposition `X ⊆ W` at world `w`, equal to
the union of all elementary sets `E ∈ F.elementarySets w` contained in `X`. -/
def interior (F : BeliefNbhdFrame W) (w : W) (X : Set W) : Set W :=
  ⋃₀ {E ∈ F.elementarySets w | E ⊆ X}

/-- Definitional expansion of `BeliefNbhdFrame.interior`. -/
lemma interior_def (F : BeliefNbhdFrame W) (w : W) (X : Set W) :
    F.interior w X = ⋃₀ {E ∈ F.elementarySets w | E ⊆ X} := rfl

/-- Membership characterization for `BeliefNbhdFrame.interior`. -/
@[simp, grind =] theorem mem_interior_iff {F : BeliefNbhdFrame W} {w : W} {X : Set W} {x : W} :
    x ∈ F.interior w X ↔ ∃ E ∈ F.elementarySets w, E ⊆ X ∧ x ∈ E := by
  simp [interior_def, and_assoc]

/-- The interior `F.interior w X` is always a subset of `X`. -/
theorem interior_subset (F : BeliefNbhdFrame W) (w : W) (X : Set W) :
    F.interior w X ⊆ X :=
  Set.sUnion_subset fun _ hE ↦ hE.2

/-- Monotonicity of `F.interior w` with respect to subset inclusion. -/
theorem interior_mono (F : BeliefNbhdFrame W) (w : W) : Monotone (F.interior w) :=
  fun _ _ hXY _ hx ↦
    let ⟨E, hE, hEX, hxE⟩ := mem_interior_iff.mp hx
    mem_interior_iff.mpr ⟨E, hE, hEX.trans hXY, hxE⟩

/-- The interior of `∅` is `∅`. -/
@[simp] theorem interior_empty (F : BeliefNbhdFrame W) (w : W) : F.interior w ∅ = ∅ :=
  Set.subset_empty_iff.mp (F.interior_subset w ∅)

/-- The interior of `Set.univ` is the union `⋃₀ (F.elementarySets w)` of all elementary sets. -/
@[simp] theorem interior_univ (F : BeliefNbhdFrame W) (w : W) :
    F.interior w Set.univ = ⋃₀ (F.elementarySets w) := by
  rw [interior_def]
  congr 1
  ext E
  exact and_iff_left (Set.subset_univ E)

/-- On a finite world carrier `W`, `F.interior w X` is nonempty if and only if `0 < F.b w X`. -/
theorem interior_nonempty_iff_b_pos [Finite W] (F : BeliefNbhdFrame W) {w : W} {X : Set W} :
    (F.interior w X).Nonempty ↔ 0 < F.b w X := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨E, hE, hEX, -⟩ := mem_interior_iff.mp hx
    exact (mem_elementarySets_iff.mp hE).1.trans_le (F.b_mono w hEX)
  · intro hpos
    obtain ⟨E, hE, hEX⟩ := F.isCoreComplete_nbhdGt 0 w (mem_nbhdGt_toLocal_iff.mpr hpos)
    obtain ⟨x, hxE⟩ := nonempty_of_mem_elementarySets hE
    exact ⟨x, mem_interior_iff.mpr ⟨E, hE, hEX, hxE⟩⟩

/-- The belief of `F.interior w X` never exceeds `F.b w X`. -/
theorem b_interior_le (F : BeliefNbhdFrame W) (w : W) (X : Set W) :
    F.b w (F.interior w X) ≤ F.b w X :=
  F.b_mono w (F.interior_subset w X)

/-- On a finite world carrier `W`, if `F.interior w X = ∅`, then `F.b w X = 0`. -/
theorem b_eq_zero_of_interior_eq_empty [Finite W] (F : BeliefNbhdFrame W) {w : W} {X : Set W}
    (h : F.interior w X = ∅) : F.b w X = 0 := by
  apply le_antisymm _ (F.b_nonneg w X)
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx⟩ := F.interior_nonempty_iff_b_pos.mpr hlt
  rw [h] at hx
  exact hx

private lemma sum_indicator_eq_sum_toFinset {α : Type*} [Fintype α] (S : Set α) [Fintype S]
    (g : α → ℝ) : (∑ x : α, Set.indicator S g x) = ∑ x ∈ S.toFinset, g x := by
  rw [← Finset.sum_subset S.toFinset.subset_univ]
  · exact Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (Set.mem_toFinset.mp hx) g
  · intro x _ hx
    exact Set.indicator_of_notMem (fun hS ↦ hx (Set.mem_toFinset.mpr hS)) g

private lemma toFinset_sup_id_eq_sUnion {W : Type*} (S : Set (Set W)) [Fintype S] :
    S.toFinset.sup id = ⋃₀ S :=
  le_antisymm
    (Finset.sup_le fun _ hE ↦ Set.subset_sUnion_of_mem (Set.mem_toFinset.mp hE))
    (Set.sUnion_subset fun _ hE ↦ Finset.le_sup (f := id) (Set.mem_toFinset (s := S).mpr hE))

/-- On a finite world carrier `W`, whenever `F.elementarySets w` is pairwise disjoint, the sum of
beliefs of all elementary subsets of `X` is at most `F.b w (F.interior w X)`. -/
theorem tsum_elementarySets_subset_le_b_interior [Finite W] (F : BeliefNbhdFrame W) {w : W}
    (hdisj : (F.elementarySets w).PairwiseDisjoint id) (X : Set W) :
    ∑' E : Set W, Set.indicator {E ∈ F.elementarySets w | E ⊆ X} (F.b w) E ≤
      F.b w (F.interior w X) := by
  classical
  cases nonempty_fintype (Set W)
  let S : Set (Set W) := {E ∈ F.elementarySets w | E ⊆ X}
  rw [tsum_fintype, sum_indicator_eq_sum_toFinset S]
  have hdisjS : (S.toFinset : Set (Set W)).PairwiseDisjoint id :=
    hdisj.subset fun _ hE ↦ (Set.mem_toFinset.mp (Finset.mem_coe.mp hE)).1
  have hle := (F.isBelief w).sum_le_sup_of_pairwiseDisjoint hdisjS
  rwa [toFinset_sup_id_eq_sUnion S] at hle

/-! ### Decomposition of $\bigcap N_1(w)$ and Elementary-Belief Sum Bound -/

/-- On a finite world carrier `W`, every elementary set `E ∈ F.elementarySets w` is contained in
the local certainty core `(F.nbhdGe 1).core w`. -/
theorem elementarySet_subset_core_nbhdGe_one [Finite W] (F : BeliefNbhdFrame W) {w : W}
    {E : Set W} (hE : E ∈ F.elementarySets w) : E ⊆ (F.nbhdGe 1).core w := by
  rcases mem_elementarySets_iff.mp hE with ⟨hEpos, hEmin⟩
  let C := (F.nbhdGe 1).core w
  have h2 := (F.isBelief w).sup_add_inf_ge C E
  have hC : F.b w C = 1 := F.b_core_nbhdGe_one w
  have hub : F.b w (C ∪ E) ≤ 1 := F.b_le_one w (C ∪ E)
  have hinter_pos : 0 < F.b w (C ∩ E) := by
    change F.b w C + F.b w E ≤ F.b w (C ∪ E) + F.b w (C ∩ E) at h2
    linarith
  by_contra hnot
  have hssub : C ∩ E ⊂ E :=
    ssubset_of_subset_of_ne Set.inter_subset_right fun hEq ↦ hnot (hEq ▸ Set.inter_subset_left)
  linarith [hEmin (C ∩ E) hssub]

/-- On a finite world carrier `W`, the union of all elementary sets at `w` is contained in the
local certainty core `(F.nbhdGe 1).core w`. -/
theorem sUnion_elementarySets_subset_core_nbhdGe_one [Finite W] (F : BeliefNbhdFrame W) (w : W) :
    ⋃₀ (F.elementarySets w) ⊆ (F.nbhdGe 1).core w :=
  Set.sUnion_subset fun _ hE ↦ F.elementarySet_subset_core_nbhdGe_one hE

/-- On a finite world carrier `W`, the interior of the certainty core `(F.nbhdGe 1).core w` equals
the interior of `Set.univ`. -/
theorem interior_core_nbhdGe_one_eq_interior_univ [Finite W] (F : BeliefNbhdFrame W) (w : W) :
    F.interior w ((F.nbhdGe 1).core w) = F.interior w Set.univ := by
  refine Set.Subset.antisymm (F.interior_mono w (Set.subset_univ _)) ?_
  rw [interior_univ]
  intro x hx
  obtain ⟨E, hE, hxE⟩ := Set.mem_sUnion.mp hx
  exact mem_interior_iff.mpr ⟨E, hE, F.elementarySet_subset_core_nbhdGe_one hE, hxE⟩

/-- On a finite world carrier `W`, if the elementary sets at `w` are pairwise disjoint and their
beliefs sum to `1`, then the certainty core `(F.nbhdGe 1).core w` equals the union
`⋃₀ (F.elementarySets w)`. -/
theorem core_nbhdGe_one_eq_sUnion_of_pairwiseDisjoint_of_tsum_eq_one [Finite W]
    (F : BeliefNbhdFrame W) {w : W} (hdisj : (F.elementarySets w).PairwiseDisjoint id)
    (hsum : ∑' E : Set W, Set.indicator (F.elementarySets w) (F.b w) E = 1) :
    (F.nbhdGe 1).core w = ⋃₀ (F.elementarySets w) := by
  refine Set.Subset.antisymm ?_ (F.sUnion_elementarySets_subset_core_nbhdGe_one w)
  apply NeighborhoodFrame.core_subset_of_mem_box
  rw [mem_nbhdGe_one_box_iff]
  apply le_antisymm (F.b_le_one w _)
  have hle := F.tsum_elementarySets_subset_le_b_interior hdisj Set.univ
  have hS : {E ∈ F.elementarySets w | E ⊆ Set.univ} = F.elementarySets w := by
    ext E; exact and_iff_left (Set.subset_univ E)
  rwa [hS, hsum, interior_univ] at hle

/-- On a finite world carrier `W`, the sum of `F.b w` over all elementary sets at `w` is
unconditionally at most `1`. -/
theorem tsum_elementarySets_le_one [Finite W] (F : BeliefNbhdFrame W) (w : W) :
    ∑' E : Set W, Set.indicator (F.elementarySets w) (F.b w) E ≤ 1 :=
  (F.isBelief w).tsum_indicator_le_one_of_forall_ssubset_eq_zero fun _ hE _ hYE ↦
    (mem_elementarySets_iff.mp hE).2 _ hYE

end ElementaryAndInterior

/-! ### Additive Belief Neighbourhood Frames and Well-Defined Sets -/

section AdditiveAndWellDefined

variable {W : Type w}

/-- A belief neighbourhood frame `F` is *additive* if `F.b w` is finitely additive on `Set W` at
every world `w : W`. -/
def IsAdditive (F : BeliefNbhdFrame W) : Prop :=
  ∀ w : W, MeasureTheory.IsFinitelyAdditive (F.b w)

/-- Definitional expansion of `BeliefNbhdFrame.IsAdditive`. -/
lemma isAdditive_def (F : BeliefNbhdFrame W) :
    F.IsAdditive = ∀ w : W, MeasureTheory.IsFinitelyAdditive (F.b w) := rfl

/-- Characterization of `BeliefNbhdFrame.IsAdditive`. -/
@[simp, grind =] theorem isAdditive_iff {F : BeliefNbhdFrame W} :
    F.IsAdditive ↔ ∀ w : W, MeasureTheory.IsFinitelyAdditive (F.b w) := Iff.rfl

/-- In an additive belief neighbourhood frame, `F.b w` is a Boolean probability measure at every
world `w`. -/
theorem IsAdditive.isBooleanProbMeasure {F : BeliefNbhdFrame W} (hF : F.IsAdditive) (w : W) :
    MeasureTheory.IsBooleanProbMeasure (F.b w) :=
  MeasureTheory.isBooleanProbMeasure_iff_isBeliefFunction_and_isFinitelyAdditive.mpr
    ⟨F.isBelief w, hF w⟩

/-- A belief neighbourhood frame is additive if and only if `F.b w X + F.b w Xᶜ = 1` holds for all
worlds `w` and subsets `X ⊆ W`. -/
theorem isAdditive_iff_forall_add_compl_eq_one {F : BeliefNbhdFrame W} :
    F.IsAdditive ↔ ∀ (w : W) (X : Set W), F.b w X + F.b w Xᶜ = 1 :=
  forall_congr' fun w ↦ (F.isBelief w).isFinitelyAdditive_iff_forall_add_compl_eq_one

/-- On a finite world carrier `W`, a belief neighbourhood frame is additive if and only if the
singleton beliefs sum to `1` at every world `w`. -/
theorem isAdditive_iff_tsum_singleton_eq_one [Finite W] {F : BeliefNbhdFrame W} :
    F.IsAdditive ↔ ∀ w : W, ∑' x : W, F.b w {x} = 1 :=
  forall_congr' fun w ↦ (F.isBelief w).isFinitelyAdditive_iff_tsum_singleton_eq_one

/-- The four-world belief neighbourhood frame `example2Frame` is not additive. -/
theorem not_isAdditive_example2Frame : ¬ example2Frame.IsAdditive := by
  intro hF
  have hdisj : Disjoint ({0, 1} : Set (Fin 4)) {2, 3} := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
    rcases hx1 with rfl | rfl <;> simp at hx2
  have hunion : ({0, 1} : Set (Fin 4)) ∪ {2, 3} = Set.univ := by
    ext ⟨n, hn⟩
    rcases n with _ | _ | _ | _ | n <;> simp
    omega
  have hadd := (hF 0).map_sup_disjoint hdisj
  change example2Frame.b 0 ({0, 1} ∪ {2, 3}) =
    example2Frame.b 0 {0, 1} + example2Frame.b 0 {2, 3} at hadd
  rw [hunion] at hadd
  linarith [example2Frame_strict_superadditive]

/-- On a finite world carrier `W`, in an additive belief neighbourhood frame, the belief of every
subset `X` equals the sum of singleton beliefs over `X`. -/
theorem IsAdditive.b_eq_tsum_singleton [Finite W] {F : BeliefNbhdFrame W} (hF : F.IsAdditive)
    (w : W) (X : Set W) : F.b w X = ∑' x : W, Set.indicator X (fun x ↦ F.b w {x}) x := by
  classical
  cases nonempty_fintype W
  rw [tsum_fintype, sum_indicator_eq_sum_toFinset X]
  have hdisj : (X.toFinset : Set W).PairwiseDisjoint (fun x : W ↦ ({x} : Set W)) :=
    fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy
  have hsup : X.toFinset.sup (fun x : W ↦ ({x} : Set W)) = X := by
    refine le_antisymm
      (Finset.sup_le fun x hx ↦ Set.singleton_subset_iff.mpr (Set.mem_toFinset.mp hx))
      (fun x hx ↦ ?_)
    have hmem : ({x} : Set W) ≤ X.toFinset.sup (fun y : W ↦ ({y} : Set W)) :=
      Finset.le_sup (f := fun y : W ↦ ({y} : Set W)) (Set.mem_toFinset.mpr hx)
    exact Set.singleton_subset_iff.mp hmem
  rw [← (hF w).sup_eq_sum_of_pairwiseDisjoint hdisj, hsup]

/-- On a finite world carrier `W`, the elementary sets of an additive belief neighbourhood frame at
world `w` are precisely the singletons `{x}` with `0 < F.b w {x}`. -/
theorem IsAdditive.elementarySets_eq_singletons [Finite W] {F : BeliefNbhdFrame W}
    (hF : F.IsAdditive) (w : W) :
    F.elementarySets w = (fun x : W ↦ ({x} : Set W)) '' {x : W | 0 < F.b w {x}} := by
  classical
  cases nonempty_fintype W
  ext E
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro hE
    rcases mem_elementarySets_iff.mp hE with ⟨hEpos, hEmin⟩
    have hsum : F.b w E = ∑ x ∈ E.toFinset, F.b w {x} := by
      have h := hF.b_eq_tsum_singleton w E
      rwa [tsum_fintype, sum_indicator_eq_sum_toFinset E] at h
    have hex : ∃ x ∈ E.toFinset, 0 < F.b w {x} := by
      by_contra hall
      push Not at hall
      linarith [Finset.sum_nonpos hall]
    rcases hex with ⟨x, hxE, hxpos⟩
    have hsub : ({x} : Set W) ⊆ E := Set.singleton_subset_iff.mpr (Set.mem_toFinset.mp hxE)
    have heq : ({x} : Set W) = E := by
      by_contra hne
      linarith [hEmin {x} (ssubset_of_subset_of_ne hsub hne)]
    exact ⟨x, hxpos, heq⟩
  · rintro ⟨x, hxpos, rfl⟩
    exact singleton_mem_elementarySets_iff.mpr hxpos

/-- On a finite world carrier `W`, the elementary sets of an additive belief neighbourhood frame
are pairwise disjoint. -/
theorem IsAdditive.pairwiseDisjoint_elementarySets [Finite W] {F : BeliefNbhdFrame W}
    (hF : F.IsAdditive) (w : W) : (F.elementarySets w).PairwiseDisjoint id := by
  rw [hF.elementarySets_eq_singletons w]
  rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hne
  exact Set.disjoint_singleton.mpr fun hxy ↦ hne (congrArg _ hxy)

private lemma tsum_elementarySets_eq_tsum_singleton_of_eq_singletons [Finite W]
    (F : BeliefNbhdFrame W) (w : W) (hsing : ∀ E ∈ F.elementarySets w, ∃ x : W, E = {x}) :
    (∑' E : Set W, Set.indicator (F.elementarySets w) (F.b w) E) = ∑' x : W, F.b w {x} := by
  classical
  cases nonempty_fintype W
  cases nonempty_fintype (Set W)
  have himg : F.elementarySets w = (fun x : W ↦ ({x} : Set W)) '' {x : W | 0 < F.b w {x}} := by
    ext E
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun hE ↦ ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := hsing E hE
      exact ⟨x, singleton_mem_elementarySets_iff.mp hE, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact singleton_mem_elementarySets_iff.mpr hx
  rw [tsum_fintype, tsum_fintype, sum_indicator_eq_sum_toFinset (F.elementarySets w)]
  let P : Finset W := Finset.univ.filter fun x : W ↦ 0 < F.b w {x}
  have hbij : (F.elementarySets w).toFinset = P.image (fun x : W ↦ ({x} : Set W)) := by
    ext E
    simp [himg, P]
  rw [hbij, Finset.sum_image (fun x _ y _ hxy ↦ Set.singleton_eq_singleton_iff.mp hxy)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro x _ hxP
  have hle : F.b w {x} ≤ 0 := not_lt.mp fun hpos ↦ hxP (Finset.mem_filter.mpr ⟨Finset.mem_univ x,
    hpos⟩)
  exact le_antisymm hle (F.b_nonneg w {x})

/-- On a finite world carrier `W`, in an additive belief neighbourhood frame, the beliefs of all
elementary sets at `w` sum to `1`. -/
theorem IsAdditive.tsum_elementarySets_eq_one [Finite W] {F : BeliefNbhdFrame W}
    (hF : F.IsAdditive) (w : W) :
    ∑' E : Set W, Set.indicator (F.elementarySets w) (F.b w) E = 1 := by
  have hsing : ∀ E ∈ F.elementarySets w, ∃ x : W, E = {x} := by
    rw [hF.elementarySets_eq_singletons w]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  rw [tsum_elementarySets_eq_tsum_singleton_of_eq_singletons F w hsing]
  exact isAdditive_iff_tsum_singleton_eq_one.mp hF w

/-- On a finite world carrier `W`, in an additive belief neighbourhood frame, the local certainty
core `(F.nbhdGe 1).core w` equals `⋃₀ (F.elementarySets w)`. -/
theorem IsAdditive.core_nbhdGe_one_eq_sUnion_elementarySets [Finite W] {F : BeliefNbhdFrame W}
    (hF : F.IsAdditive) (w : W) :
    (F.nbhdGe 1).core w = ⋃₀ (F.elementarySets w) :=
  F.core_nbhdGe_one_eq_sUnion_of_pairwiseDisjoint_of_tsum_eq_one
    (hF.pairwiseDisjoint_elementarySets w) (hF.tsum_elementarySets_eq_one w)

/-- On a finite world carrier `W`, in an additive belief neighbourhood frame, the local certainty
core `(F.nbhdGe 1).core w` equals the set `{x : W | 0 < F.b w {x}}` of positive-probability
worlds. -/
theorem IsAdditive.core_nbhdGe_one_eq [Finite W] {F : BeliefNbhdFrame W} (hF : F.IsAdditive)
    (w : W) : (F.nbhdGe 1).core w = {x : W | 0 < F.b w {x}} := by
  rw [hF.core_nbhdGe_one_eq_sUnion_elementarySets w, hF.elementarySets_eq_singletons w]
  ext x
  simp

/-- On a finite world carrier `W`, a belief neighbourhood frame `F` is additive if and only if at
every world `w`, every elementary set is a singleton and the elementary-set beliefs sum to `1`. -/
theorem isAdditive_iff_singleton_elementarySets_and_tsum_eq_one [Finite W]
    {F : BeliefNbhdFrame W} :
    F.IsAdditive ↔ ∀ w : W, (∀ E ∈ F.elementarySets w, ∃ x : W, E = {x}) ∧
      ∑' E : Set W, Set.indicator (F.elementarySets w) (F.b w) E = 1 := by
  refine ⟨fun hF w ↦ ⟨?_, hF.tsum_elementarySets_eq_one w⟩, fun h ↦ ?_⟩
  · rw [hF.elementarySets_eq_singletons w]
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · rw [isAdditive_iff_tsum_singleton_eq_one]
    intro w
    rw [← tsum_elementarySets_eq_tsum_singleton_of_eq_singletons F w (h w).1]
    exact (h w).2

/-- A subset `X ⊆ W` is *well-defined* at world `w` in a belief neighbourhood frame `F` if its
intersection with the local certainty core `(F.nbhdGe 1).core w` coincides with `F.interior w X`. -/
def IsWellDefinedSet (F : BeliefNbhdFrame W) (w : W) (X : Set W) : Prop :=
  X ∩ (F.nbhdGe 1).core w = F.interior w X

/-- Definitional expansion of `BeliefNbhdFrame.IsWellDefinedSet`. -/
lemma isWellDefinedSet_def (F : BeliefNbhdFrame W) (w : W) (X : Set W) :
    F.IsWellDefinedSet w X = (X ∩ (F.nbhdGe 1).core w = F.interior w X) := rfl

/-- Characterization of `BeliefNbhdFrame.IsWellDefinedSet`. -/
@[simp, grind =] theorem isWellDefinedSet_iff {F : BeliefNbhdFrame W} {w : W} {X : Set W} :
    F.IsWellDefinedSet w X ↔ X ∩ (F.nbhdGe 1).core w = F.interior w X := Iff.rfl

/-- On a finite world carrier `W`, whenever `F.elementarySets w` is pairwise disjoint and sums in
belief to `1`, `X` is well-defined at `w` if and only if every elementary set intersecting `X` is
contained in `X`. -/
theorem isWellDefinedSet_iff_forall_elementarySets [Finite W] (F : BeliefNbhdFrame W) {w : W}
    (hdisj : (F.elementarySets w).PairwiseDisjoint id)
    (hsum : ∑' E : Set W, Set.indicator (F.elementarySets w) (F.b w) E = 1) (X : Set W) :
    F.IsWellDefinedSet w X ↔ ∀ E ∈ F.elementarySets w, (X ∩ E).Nonempty → E ⊆ X := by
  rw [isWellDefinedSet_iff, F.core_nbhdGe_one_eq_sUnion_of_pairwiseDisjoint_of_tsum_eq_one hdisj
    hsum]
  constructor
  · rintro heq E hE ⟨x, hxX, hxE⟩
    have hxint : x ∈ F.interior w X := heq ▸ ⟨hxX, Set.mem_sUnion.mpr ⟨E, hE, hxE⟩⟩
    obtain ⟨E', hE', hE'X, hxE'⟩ := mem_interior_iff.mp hxint
    have hEq : E = E' := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hE hE' hne) hxE hxE'
    exact hEq ▸ hE'X
  · intro hall
    refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · rintro x ⟨hxX, hxU⟩
      obtain ⟨E, hE, hxE⟩ := Set.mem_sUnion.mp hxU
      exact mem_interior_iff.mpr ⟨E, hE, hall E hE ⟨x, hxX, hxE⟩, hxE⟩
    · obtain ⟨E, hE, hEX, hxE⟩ := mem_interior_iff.mp hx
      exact ⟨hEX hxE, Set.mem_sUnion.mpr ⟨E, hE, hxE⟩⟩

/-- On a finite world carrier `W`, every well-defined subset `X` at world `w` satisfies
`F.b w X = F.b w (F.interior w X)`. -/
theorem IsWellDefinedSet.b_eq_b_interior [Finite W] {F : BeliefNbhdFrame W} {w : W} {X : Set W}
    (hwd : F.IsWellDefinedSet w X) : F.b w X = F.b w (F.interior w X) := by
  rw [← F.b_inter_core_nbhdGe_one w X, isWellDefinedSet_iff.mp hwd]

/-- On a finite world carrier `W`, if the elementary-set beliefs at `w` sum to `1`, then the belief
of every subset `X` equals the sum of beliefs of all elementary sets contained in `X`. -/
theorem b_eq_tsum_elementarySets_subset_of_tsum_eq_one [Finite W] (F : BeliefNbhdFrame W) {w : W}
    (hsum : ∑' E : Set W, Set.indicator (F.elementarySets w) (F.b w) E = 1) (X : Set W) :
    F.b w X = ∑' E : Set W, Set.indicator {E ∈ F.elementarySets w | E ⊆ X} (F.b w) E := by
  classical
  cases nonempty_fintype (Set W)
  let m := MeasureTheory.mobiusMass (F.b w)
  have hm := (F.isBelief w).isBasicProbAssignment_mobiusMass
  have hmE : ∀ E ∈ F.elementarySets w, m E = F.b w E := fun E hE ↦
    MeasureTheory.mobiusMass_eq_of_forall_ssubset_eq_zero fun _ hBE ↦
      (mem_elementarySets_iff.mp hE).2 _ hBE
  have h1 : ∑ E : Set W, Set.indicator (F.elementarySets w) m E = ∑ E : Set W, m E := by
    have htot := hm.tsum_eq_one
    rw [tsum_fintype] at hsum htot
    calc ∑ E : Set W, Set.indicator (F.elementarySets w) m E
        = ∑ E : Set W, Set.indicator (F.elementarySets w) (F.b w) E :=
          Finset.sum_congr rfl fun E _ ↦ by
            by_cases hE : E ∈ F.elementarySets w
            · rw [Set.indicator_of_mem hE, Set.indicator_of_mem hE, hmE E hE]
            · rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem hE]
      _ = 1 := hsum
      _ = ∑ E : Set W, m E := htot.symm
  have hle : ∀ E : Set W, Set.indicator (F.elementarySets w) m E ≤ m E := fun E ↦ by
    by_cases hE : E ∈ F.elementarySets w
    · rw [Set.indicator_of_mem hE]
    · rw [Set.indicator_of_notMem hE]; exact hm.nonneg E
  have hsupp := (Finset.sum_eq_sum_iff_of_le fun E _ ↦ hle E).mp h1
  conv_lhs => rw [← MeasureTheory.beliefOfMass_mobiusMass (F.b w)]
  rw [MeasureTheory.beliefOfMass_def, tsum_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  by_cases hE : E ∈ F.elementarySets w
  · by_cases hEX : E ⊆ X
    · have hmem : E ∈ {A ∈ F.elementarySets w | A ⊆ X} := ⟨hE, hEX⟩
      rw [Set.indicator_of_mem hEX, Set.indicator_of_mem hmem]
      exact hmE E hE
    · have hnmem : E ∉ {A ∈ F.elementarySets w | A ⊆ X} := fun h ↦ hEX h.2
      rw [Set.indicator_of_notMem hEX, Set.indicator_of_notMem hnmem]
  · have hm0 : MeasureTheory.mobiusMass (F.b w) E = 0 := by
      have h0 := hsupp E (Finset.mem_univ E)
      rwa [Set.indicator_of_notMem hE, eq_comm] at h0
    have hnmem : E ∉ {A ∈ F.elementarySets w | A ⊆ X} := fun h ↦ hE h.1
    rw [Set.indicator_of_notMem hnmem]
    by_cases hEX : E ⊆ X
    · rw [Set.indicator_of_mem hEX, hm0]
    · rw [Set.indicator_of_notMem hEX]

/-- On a finite world carrier `W`, if the elementary-set beliefs at `w` sum to `1`, then
`F.b w X = F.b w (F.interior w X)` holds for every subset `X ⊆ W`. -/
theorem b_eq_b_interior_of_tsum_eq_one [Finite W] (F : BeliefNbhdFrame W) {w : W}
    (hsum : ∑' E : Set W, Set.indicator (F.elementarySets w) (F.b w) E = 1) (X : Set W) :
    F.b w X = F.b w (F.interior w X) := by
  rw [F.b_eq_tsum_elementarySets_subset_of_tsum_eq_one hsum X,
    F.b_eq_tsum_elementarySets_subset_of_tsum_eq_one hsum (F.interior w X)]
  congr 1
  ext E
  have hiff : (E ∈ F.elementarySets w ∧ E ⊆ X) ↔ E ∈ F.elementarySets w ∧ E ⊆ F.interior w X :=
    ⟨fun ⟨hE, hEX⟩ ↦ ⟨hE, fun x hxE ↦ mem_interior_iff.mpr ⟨E, hE, hEX, hxE⟩⟩,
      fun ⟨hE, hEint⟩ ↦ ⟨hE, hEint.trans (F.interior_subset w X)⟩⟩
  by_cases h : E ∈ F.elementarySets w ∧ E ⊆ X
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]

/-- On a finite world carrier `W`, every subset `X ⊆ W` is well-defined at every world `w` in an
additive belief neighbourhood frame. -/
theorem IsAdditive.isWellDefinedSet [Finite W] {F : BeliefNbhdFrame W} (hF : F.IsAdditive)
    (w : W) (X : Set W) : F.IsWellDefinedSet w X := by
  rw [isWellDefinedSet_iff, hF.core_nbhdGe_one_eq w, interior_def,
    hF.elementarySets_eq_singletons w]
  ext x
  simp [and_comm]

/-- On a finite world carrier `W`, in an additive belief neighbourhood frame, the belief of every
subset `X` coincides with the belief of its interior `F.interior w X`. -/
theorem IsAdditive.b_eq_b_interior [Finite W] {F : BeliefNbhdFrame W} (hF : F.IsAdditive)
    (w : W) (X : Set W) : F.b w X = F.b w (F.interior w X) :=
  (hF.isWellDefinedSet w X).b_eq_b_interior

end AdditiveAndWellDefined

end BeliefNbhdFrame

end Papers.arxiv_2404_15461
