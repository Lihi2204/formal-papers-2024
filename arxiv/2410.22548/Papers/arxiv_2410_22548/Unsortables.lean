module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Parlett, "Fixed Point Homing
   Shuffles", arXiv:2410.22548, https://arxiv.org/abs/2410.22548, DOI:
   https://doi.org/10.46298/dmtcs.14653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.IndecomposablePerm
public import Papers.arxiv_2410_22548.Examples
public import Papers.arxiv_2410_22548.Termination

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.NormNum

/-!
# Sortable Permutations, Prefix Irreducibility, and Universal Unsortables

This module formalizes Section 5 ("Sortable Permutations", `main.tex`, lines 435--625) of
Jonathan Parlett, *Fixed Point Homing Shuffles* (`arXiv:2410.22548`, DMTCS vol. 27:1, 2025, DOI
`10.46298/dmtcs.14653`; offline staged source lacks `arxiv_metadata.json` and a `vN` suffix) in
Lean under standard Lean axioms, reusing `Dynamics.IsIrreduciblePerm` and
`Combinatorics.indecomposablePerms` (`PaperLib.Combinatorics.Enumerative.IndecomposablePerm`).

## Main declarations

- `transpositionShuffle_sorts_iff`, `transpositionShuffle_sorts_iff_cycleList`: characterization
  of permutations sorted by `transpositionShuffle` as the identity or a single cycle moving `0`.
- `prefixStableCuts_nonempty`, `prefixStabilizedRank_eq`, and concrete `Perm (Fin 5)` examples:
  prefix stabilization rank `prefixStabilizedSize` and worked examples on `(3, 2, 1, 5, 4)` and
  `(2, 3, 4, 5, 1)`.
- `IsHomingUnsortable`, `homingUnsortables`, `mem_homingUnsortables_iff`,
  `not_isHomingUnsortable_of_isIrreduciblePerm`, and concrete `Perm (Fin 5)` examples: universal
  homing-unsortable permutations `U_n` and worked examples `(3, 2, 1, 5, 4)`, `(3, 2, 1, 4, 5)`,
  and `(5, 4, 3, 2, 1)`.
- `prefixMinCut_apply_le`, `prefixStabilizedSize_apply_le`, `apply_eq_of_prefixMinCut_lt`,
  `isHomingUnsortable_apply`, `apply_mem_homingUnsortables`, `homingUnsortable_not_homingSorts`:
  monotonicity of `prefixStabilizedSize`, invariance of `homingUnsortables n` under every homing
  shuffle, and universal unsortability of every element of `homingUnsortables n`.
- `card_homingUnsortables_eq`, `irredCount`, `unsortableCount`,
  `card_indecomposablePerms_eq_irredCount`, `card_homingUnsortables_eq_unsortableCount`,
  `table_one_homingUnsortables`, `homingShuffle_small_witnesses`: exact cardinality of `U_n`,
  Table 1 (`n = 1..12`), and small-deck sanity checks (`n = 1..4`).

## Source correspondence

- Section 5, Proposition `sortableT` (`main.tex`, lines 448--454):
  `transpositionShuffle_sorts_iff`, `transpositionShuffle_sorts_iff_cycleList`.
- Section 5, Definition `irredPerms` and examples (`main.tex`, lines 460--472):
  `prefixStabilizedRank_eq`, `reducible_example_five_not_isIrreduciblePerm`,
  `reducible_example_five_prefixStabilizedSize`, `finRotate_five_isIrreduciblePerm`,
  `finRotate_five_prefixStabilizedSize`.
- Section 5, Proposition `prop5` (`main.tex`, lines 476--508): proved in
  `Combinatorics.card_indecomposablePerms_eq_factorial_sub` (`IndecomposablePerm.lean`).
- Section 5, Definition `def5` and examples (`main.tex`, lines 511--523): `IsHomingUnsortable`,
  `homingUnsortables`, `mem_homingUnsortables_iff`,
  `not_isHomingUnsortable_of_isIrreduciblePerm`, `unsortable_example_five_mem`,
  `swap_zero_two_five_not_mem_homingUnsortables`, `revPerm_five_isIrreduciblePerm`,
  `revPerm_five_not_mem_homingUnsortables`.
- Section 5, Lemmas `i-decreases`, `LtoL`, and Theorem `thm.Un-hopeless` (`main.tex`, lines
  527--557): `prefixStabilizedSize_apply_le`, `apply_mem_homingUnsortables`,
  `homingUnsortable_not_homingSorts`.
- Section 5, Theorem `cardUn` and Table 1 (`Un_1-12`, `main.tex`, lines 565--624):
  `card_homingUnsortables_eq`, `irredCount`, `unsortableCount`,
  `card_indecomposablePerms_eq_irredCount`, `card_homingUnsortables_eq_unsortableCount`,
  `table_one_homingUnsortables`, `homingShuffle_small_witnesses`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_22548

open Equiv Equiv.Perm Function Finset

/-! ### Sortables of the transposition shuffle -/

section TranspositionSortables

private lemma iterate_transpositionShuffle_sub_one_eq_one_iff {n : ℕ} [NeZero n]
    (w : Perm (Fin n)) :
    transpositionShuffle^[n - 1] w = 1 ↔ w = 1 ∨ (w.IsCycle ∧ w 0 ≠ 0) := by
  classical
  constructor
  · intro hw1
    by_cases h1 : w = 1
    · exact Or.inl h1
    · refine Or.inr ?_
      have hne : ∃ x : Fin n, w x ≠ x := by
        by_contra hall
        push Not at hall
        exact h1 (Perm.ext hall)
      have hsame : ∀ x : Fin n, w x ≠ x → w.SameCycle 0 x := by
        intro x hx
        by_contra hnot
        have hfix := congrArg (fun f : Perm (Fin n) ↦ f x) hw1
        rw [iterate_transpositionShuffle_apply w le_rfl x, ite_eq_right hnot,
          Perm.one_apply] at hfix
        exact hx hfix
      obtain ⟨y, hy⟩ := hne
      have hy0 : w.SameCycle 0 y := hsame y hy
      have hw0 : w 0 ≠ 0 := fun h0 ↦ hy (hy0.apply_eq_self_iff.mp h0)
      exact ⟨⟨0, hw0, fun z hz ↦ hsame z hz⟩, hw0⟩
  · rintro (rfl | ⟨hc, hw0⟩)
    · have h1 : transpositionShuffle (1 : Perm (Fin n)) = 1 :=
        isHomingShuffle_transpositionShuffle.apply_eq_self_of_apply_zero rfl
      exact Function.iterate_fixed h1 _
    · refine Perm.ext fun x ↦ ?_
      rw [iterate_transpositionShuffle_apply w le_rfl x, Perm.one_apply]
      split_ifs with hsc
      · rfl
      · by_contra hwx
        exact hsc (hc.sameCycle hw0 hwx)

/-- The transposition shuffle sorts `w : Perm (Fin n)` if and only if `w` is either the identity
or a single cycle moving `0`. -/
theorem transpositionShuffle_sorts_iff {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    HomingSorts transpositionShuffle w ↔ w = 1 ∨ (w.IsCycle ∧ w 0 ≠ 0) := by
  rw [isHomingShuffle_transpositionShuffle.homingSorts_iff_iterate_terminationNumber_eq_one,
    transpositionShuffle_terminationNumber, iterate_transpositionShuffle_sub_one_eq_one_iff]

/-- The transposition shuffle sorts `w : Perm (Fin n)` if and only if `w` is the cycle
permutation `l.formPerm` of a nonempty nodup list starting at `0`. -/
theorem transpositionShuffle_sorts_iff_cycleList {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    HomingSorts transpositionShuffle w ↔
      ∃ (l : List (Fin n)) (hl : l ≠ []), l.Nodup ∧ l.head hl = 0 ∧ w = l.formPerm := by
  rw [transpositionShuffle_sorts_iff]
  constructor
  · rintro (rfl | ⟨hc, hw0⟩)
    · exact ⟨[0], List.cons_ne_nil _ _, List.nodup_singleton _, rfl, rfl⟩
    · refine ⟨w.toList 0, ?_, nodup_toList w 0, ?_, ?_⟩
      · rw [ne_eq, toList_eq_nil_iff, Perm.mem_support]
        exact not_not_intro hw0
      · rw [List.head_eq_getElem, toList_getElem_zero w 0 (Perm.mem_support.mpr hw0)]
      · rw [formPerm_toList, hc.cycleOf_eq hw0]
  · rintro ⟨l, hl, hnd, hhd, rfl⟩
    rcases le_or_gt l.length 1 with hlen | hlen
    · exact Or.inl ((List.formPerm_eq_one_iff l hnd).mpr hlen)
    · refine Or.inr ⟨List.isCycle_formPerm hnd hlen, ?_⟩
      rw [List.formPerm_apply_mem_ne_self_iff l hnd 0 (hhd ▸ List.head_mem hl)]
      exact hlen

end TranspositionSortables

/-! ### Prefix stabilization rank and irreducible examples -/

section PrefixIrreducibles

/-- For `n ≥ 1` and `w : Perm (Fin n)`, the set of prefix cuts `k : Fin n` with
`(Finset.Iic k).image w = Finset.Iic k` is nonempty (it always contains `n - 1`). -/
theorem prefixStableCuts_nonempty {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    (Finset.univ.filter (fun k : Fin n ↦ (Finset.Iic k).image w = Finset.Iic k)).Nonempty := by
  refine ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩, Finset.mem_filter.mpr ?_⟩
  refine ⟨Finset.mem_univ _, (image_Iic_eq_iff_forall_le w _).mpr fun x _ ↦ ?_⟩
  exact Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt (w x).isLt)

/-- The 1-based prefix stabilization rank `w.prefixStabilizedSize` equals `k₀ + 1`, where `k₀` is
the least `k : Fin n` satisfying `(Finset.Iic k).image w = Finset.Iic k`. -/
theorem prefixStabilizedRank_eq {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    w.prefixStabilizedSize =
      ((Finset.univ.filter (fun k : Fin n ↦ (Finset.Iic k).image w = Finset.Iic k)).min'
        (prefixStableCuts_nonempty w) : ℕ) + 1 := by
  rw [prefixStabilizedSize_def]
  congr 2
  refine le_antisymm ?_ ?_
  · refine prefixMinCut_le_of_forall ((image_Iic_eq_iff_forall_le w _).mp ?_)
    exact (Finset.mem_filter.mp (Finset.min'_mem _ (prefixStableCuts_nonempty w))).2
  · refine Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    exact image_Iic_prefixMinCut w

/-- The `Perm (Fin 5)` permutation `swap 0 2 * swap 3 4` (1-based `(3, 2, 1, 5, 4)`) is not
prefix-irreducible (`¬ Dynamics.IsIrreduciblePerm`). -/
theorem reducible_example_five_not_isIrreduciblePerm :
    ¬ Dynamics.IsIrreduciblePerm (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 3 4) := by
  rw [isIrreduciblePerm_iff_forall_le]
  push Not
  exact ⟨(2 : Fin 5), by decide, by decide⟩

/-- The `Perm (Fin 5)` permutation `swap 0 2 * swap 3 4` (1-based `(3, 2, 1, 5, 4)`) has prefix
stabilization rank `3`. -/
theorem reducible_example_five_prefixStabilizedSize :
    (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 3 4).prefixStabilizedSize = 3 := by
  have hcut : (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 3 4).prefixMinCut = 2 := by
    rw [prefixMinCut_eq_iff]
    exact ⟨by decide, by decide⟩
  rw [prefixStabilizedSize_def, hcut]
  decide

/-- The 5-cycle `finRotate 5` (1-based `(2, 3, 4, 5, 1)`) is irreducible. -/
theorem finRotate_five_isIrreduciblePerm : Dynamics.IsIrreduciblePerm (finRotate 5) :=
  isIrreduciblePerm_of_apply_last_eq_zero _ (by decide)

/-- The 5-cycle `finRotate 5` (1-based `(2, 3, 4, 5, 1)`) has prefix stabilization rank `5`. -/
theorem finRotate_five_prefixStabilizedSize : (finRotate 5).prefixStabilizedSize = 5 :=
  (isIrreduciblePerm_iff_prefixStabilizedSize (finRotate 5)).mp finRotate_five_isIrreduciblePerm

end PrefixIrreducibles

/-! ### Unsortable permutations and universal unsortability -/

section Unsortables

/-- A permutation `w : Perm (Fin n)` is *homing-unsortable* if it has a non-fixed point strictly
above its minimal prefix cut `w.prefixMinCut`. -/
def IsHomingUnsortable {n : ℕ} [NeZero n] (w : Perm (Fin n)) : Prop :=
  ∃ i : Fin n, w.prefixMinCut < i ∧ w i ≠ i

theorem isHomingUnsortable_def {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    IsHomingUnsortable w ↔ ∃ i : Fin n, w.prefixMinCut < i ∧ w i ≠ i := Iff.rfl

@[grind =] theorem isHomingUnsortable_iff {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    IsHomingUnsortable w ↔ ∃ i : Fin n, w.prefixMinCut < i ∧ w i ≠ i := Iff.rfl

instance instDecidableIsHomingUnsortable {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    Decidable (IsHomingUnsortable w) :=
  inferInstanceAs (Decidable (∃ i : Fin n, w.prefixMinCut < i ∧ w i ≠ i))

@[simp] theorem not_isHomingUnsortable_one {n : ℕ} [NeZero n] :
    ¬ IsHomingUnsortable (1 : Perm (Fin n)) := by
  rintro ⟨i, _, hi⟩
  exact hi rfl

/-- An irreducible permutation is never homing-unsortable. -/
theorem not_isHomingUnsortable_of_isIrreduciblePerm {n : ℕ} [NeZero n] {w : Perm (Fin n)}
    (hw : Dynamics.IsIrreduciblePerm w) : ¬ IsHomingUnsortable w := by
  have hcut : w.prefixMinCut.1 + 1 = n := (isIrreduciblePerm_iff_prefixMinCut_add_one w).mp hw
  rintro ⟨i, hi, _⟩
  have hlt : w.prefixMinCut.1 < i.1 := Fin.lt_def.mp hi
  have hin : i.1 < n := i.isLt
  omega

/-- Every homing shuffle cannot increase `prefixMinCut`. -/
theorem prefixMinCut_apply_le {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}
    (hF : IsHomingShuffle F) (w : Perm (Fin n)) : (F w).prefixMinCut ≤ w.prefixMinCut := by
  refine prefixMinCut_le_of_forall ((image_Iic_eq_iff_forall_le (F w) w.prefixMinCut).mp ?_)
  rw [prop1_prefix_closed hF w (apply_zero_le_prefixMinCut w), image_Iic_prefixMinCut w]

/-- Every homing shuffle cannot increase the prefix stabilization rank of any permutation
(generalizing Lemma `i-decreases`, whose source proof holds without assuming `w ∈ U_n`). -/
theorem prefixStabilizedSize_apply_le {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) (w : Perm (Fin n)) :
    (F w).prefixStabilizedSize ≤ w.prefixStabilizedSize :=
  Nat.succ_le_succ (Fin.le_iff_val_le_val.mp (prefixMinCut_apply_le hF w))

/-- A homing shuffle leaves every position strictly above `w.prefixMinCut` fixed. -/
theorem apply_eq_of_prefixMinCut_lt {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}
    (hF : IsHomingShuffle F) {w : Perm (Fin n)} {i : Fin n} (hi : w.prefixMinCut < i) :
    F w i = w i :=
  hF.apply_of_gt w (lt_of_le_of_lt (apply_zero_le_prefixMinCut w) hi)

/-- `IsHomingUnsortable` is invariant under every fixed-point homing shuffle. -/
theorem isHomingUnsortable_apply {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}
    (hF : IsHomingShuffle F) {w : Perm (Fin n)} (hw : IsHomingUnsortable w) :
    IsHomingUnsortable (F w) := by
  obtain ⟨i, hi, hwi⟩ := hw
  refine ⟨i, lt_of_le_of_lt (prefixMinCut_apply_le hF w) hi, ?_⟩
  rwa [apply_eq_of_prefixMinCut_lt hF hi]

private lemma isHomingUnsortable_iterate {n : ℕ} [NeZero n]
    {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) {w : Perm (Fin n)}
    (hw : IsHomingUnsortable w) (m : ℕ) : IsHomingUnsortable (F^[m] w) := by
  induction m with
  | zero => exact hw
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact isHomingUnsortable_apply hF ih

/-- The finset of universal homing-unsortable permutations in `Perm (Fin n)`. -/
def homingUnsortables (n : ℕ) [NeZero n] : Finset (Perm (Fin n)) :=
  Finset.univ.filter IsHomingUnsortable

theorem homingUnsortables_def (n : ℕ) [NeZero n] :
    homingUnsortables n = Finset.univ.filter IsHomingUnsortable := rfl

@[simp, grind =] theorem mem_homingUnsortables {n : ℕ} [NeZero n] {w : Perm (Fin n)} :
    w ∈ homingUnsortables n ↔ IsHomingUnsortable w := by
  simp [homingUnsortables]

/-- A permutation `w : Perm (Fin n)` lies in `homingUnsortables n` if and only if there is an
index `i : Fin n` with `w.prefixStabilizedSize ≤ i.1` (1-based index strictly above `i_w`) and
`w i ≠ i`. -/
theorem mem_homingUnsortables_iff {n : ℕ} [NeZero n] {w : Perm (Fin n)} :
    w ∈ homingUnsortables n ↔ ∃ i : Fin n, w.prefixStabilizedSize ≤ i.1 ∧ w i ≠ i := by
  rw [mem_homingUnsortables, isHomingUnsortable_iff, prefixStabilizedSize_def]
  refine exists_congr fun i ↦ and_congr_left fun _ ↦ ?_
  rw [Fin.lt_def]
  exact Nat.succ_le_iff.symm

/-- The `Perm (Fin 5)` permutation `swap 0 2 * swap 3 4` (1-based `(3, 2, 1, 5, 4)`) belongs to
`homingUnsortables 5`. -/
theorem unsortable_example_five_mem :
    Equiv.swap (0 : Fin 5) 2 * Equiv.swap 3 4 ∈ homingUnsortables 5 := by
  rw [mem_homingUnsortables_iff]
  refine ⟨3, ?_, by decide⟩
  rw [reducible_example_five_prefixStabilizedSize]
  decide

/-- The `Perm (Fin 5)` transposition `swap 0 2` (1-based `(3, 2, 1, 4, 5)`) does not belong to
`homingUnsortables 5`. -/
theorem swap_zero_two_five_not_mem_homingUnsortables :
    Equiv.swap (0 : Fin 5) 2 ∉ homingUnsortables 5 := by
  have hcut : (Equiv.swap (0 : Fin 5) 2).prefixMinCut = 2 := by
    rw [prefixMinCut_eq_iff]
    exact ⟨by decide, by decide⟩
  rw [mem_homingUnsortables, isHomingUnsortable_iff, hcut]
  decide

/-- The `Perm (Fin 5)` reversal `Fin.revPerm` (1-based `(5, 4, 3, 2, 1)`) is irreducible. -/
theorem revPerm_five_isIrreduciblePerm :
    Dynamics.IsIrreduciblePerm (Fin.revPerm : Perm (Fin 5)) :=
  isIrreduciblePerm_of_apply_last_eq_zero _ (by decide)

/-- The `Perm (Fin 5)` reversal `Fin.revPerm` (1-based `(5, 4, 3, 2, 1)`) does not belong to
`homingUnsortables 5`. -/
theorem revPerm_five_not_mem_homingUnsortables :
    (Fin.revPerm : Perm (Fin 5)) ∉ homingUnsortables 5 := by
  rw [mem_homingUnsortables]
  exact not_isHomingUnsortable_of_isIrreduciblePerm revPerm_five_isIrreduciblePerm

/-- The set `homingUnsortables n` is closed under every fixed-point homing shuffle. -/
theorem apply_mem_homingUnsortables {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}
    (hF : IsHomingShuffle F) {w : Perm (Fin n)} (hw : w ∈ homingUnsortables n) :
    F w ∈ homingUnsortables n :=
  mem_homingUnsortables.mpr (isHomingUnsortable_apply hF (mem_homingUnsortables.mp hw))

/-- No fixed-point homing shuffle can sort any permutation in `homingUnsortables n`. -/
theorem homingUnsortable_not_homingSorts {n : ℕ} [NeZero n] {w : Perm (Fin n)}
    (hw : w ∈ homingUnsortables n) {F : Perm (Fin n) → Perm (Fin n)} (hF : IsHomingShuffle F) :
    ¬ HomingSorts F w := by
  rintro ⟨m, hm⟩
  have hunsort := isHomingUnsortable_iterate hF (mem_homingUnsortables.mp hw) m
  rw [hm] at hunsort
  exact not_isHomingUnsortable_one hunsort

end Unsortables

/-! ### Cardinality of `homingUnsortables n` and Table 1 (`n = 1..12`) -/

section Enumeration

private def prefixGlue {n k : ℕ} (hk : k ≤ n) (u : Perm (Fin k)) (v : Perm (Fin (n - k))) :
    Perm (Fin n) :=
  Equiv.permCongr (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))) (Equiv.sumCongr u v)

private lemma prefixGlue_apply_of_lt {n k : ℕ} (hk : k ≤ n) (u : Perm (Fin k))
    (v : Perm (Fin (n - k))) {x : Fin n} (hx : x.1 < k) :
    prefixGlue hk u v x = ⟨(u ⟨x.1, hx⟩).1, lt_of_lt_of_le (u _).isLt hk⟩ := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  have h0 : prefixGlue hk u v x = prefixGlue hk u v (e (Sum.inl ⟨x.1, hx⟩)) :=
    congrArg (prefixGlue hk u v) (Fin.ext rfl)
  refine h0.trans ?_
  simp only [prefixGlue, permCongr_apply]
  change e (Equiv.sumCongr u v (e.symm (e (Sum.inl ⟨x.1, hx⟩)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private lemma prefixGlue_apply_of_le {n k : ℕ} (hk : k ≤ n) (u : Perm (Fin k))
    (v : Perm (Fin (n - k))) {x : Fin n} (hx : k ≤ x.1) :
    prefixGlue hk u v x =
      ⟨k + (v ⟨x.1 - k, by have := x.isLt; omega⟩).1,
        by have := (v ⟨x.1 - k, by have := x.isLt; omega⟩).isLt; omega⟩ := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  have hx_eq : x = e (Sum.inr ⟨x.1 - k, by have := x.isLt; omega⟩) := by
    ext
    change x.1 = k + (x.1 - k)
    omega
  refine (congrArg (prefixGlue hk u v) hx_eq).trans ?_
  simp only [prefixGlue, permCongr_apply]
  change e (Equiv.sumCongr u v (e.symm (e (Sum.inr ⟨x.1 - k, by have := x.isLt; omega⟩)))) = _
  rw [Equiv.symm_apply_apply]
  ext
  rfl

private lemma prefixMinCut_prefixGlue {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hk : k ≤ n)
    {u : Perm (Fin k)} (hu : Dynamics.IsIrreduciblePerm u) (v : Perm (Fin (n - k))) :
    (prefixGlue hk u v).prefixMinCut = ⟨k - 1, by omega⟩ := by
  have hu' := (isIrreduciblePerm_iff_forall_le u).mp hu
  rw [prefixMinCut_eq_iff]
  refine ⟨fun x hx ↦ ?_, fun j hj hforall ↦ ?_⟩
  · have hx' : x.1 < k := by
      have := Fin.le_iff_val_le_val.mp hx
      dsimp at this
      omega
    rw [prefixGlue_apply_of_lt hk u v hx']
    exact Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt (u _).isLt)
  · have hj' : j.1 < k - 1 := Fin.lt_def.mp hj
    let j' : Fin k := ⟨j.1, by omega⟩
    have hj'_ne : j'.1 + 1 ≠ k := by
      dsimp [j']
      omega
    have hex : ¬ ∀ y ≤ j', u y ≤ j' := fun hall ↦ hj'_ne (hu' j' hall)
    push Not at hex
    obtain ⟨y, hyj, hjy⟩ := hex
    let x : Fin n := ⟨y.1, lt_of_lt_of_le y.isLt hk⟩
    have hx_le : x ≤ j := Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hyj)
    have hgx := hforall x hx_le
    rw [prefixGlue_apply_of_lt hk u v
      (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hyj) (by omega))] at hgx
    have hlt := Fin.lt_def.mp hjy
    have hle := Fin.le_iff_val_le_val.mp hgx
    dsimp [x, j'] at hlt hle
    omega

private lemma prefixGlue_inj {n k : ℕ} (hk : k ≤ n) {u₁ u₂ : Perm (Fin k)}
    {v₁ v₂ : Perm (Fin (n - k))} (h : prefixGlue hk u₁ v₁ = prefixGlue hk u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have heq := (Equiv.permCongr _).injective h
  refine ⟨?_, ?_⟩
  · ext i
    exact congrArg Fin.val (Sum.inl.inj (congrArg (fun f ↦ f (Sum.inl i)) heq))
  · ext j
    exact congrArg Fin.val (Sum.inr.inj (congrArg (fun f ↦ f (Sum.inr j)) heq))

private lemma prefixGlue_k_eq {n k₁ k₂ : ℕ} [NeZero n]
    (hk₁1 : 1 ≤ k₁) (hk₁ : k₁ ≤ n) (hk₂1 : 1 ≤ k₂) (hk₂ : k₂ ≤ n)
    {u₁ : Perm (Fin k₁)} (hu₁ : Dynamics.IsIrreduciblePerm u₁)
    {u₂ : Perm (Fin k₂)} (hu₂ : Dynamics.IsIrreduciblePerm u₂)
    {v₁ : Perm (Fin (n - k₁))} {v₂ : Perm (Fin (n - k₂))}
    (heq : prefixGlue hk₁ u₁ v₁ = prefixGlue hk₂ u₂ v₂) : k₁ = k₂ := by
  have hcut := congrArg (fun g : Perm (Fin n) ↦ g.prefixMinCut.1) heq
  rw [prefixMinCut_prefixGlue hk₁1 hk₁ hu₁ v₁, prefixMinCut_prefixGlue hk₂1 hk₂ hu₂ v₂] at hcut
  dsimp at hcut
  omega

private lemma prefixSplit_of_prefixStabilizedSize {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    ∃ (u : Perm (Fin w.prefixStabilizedSize))
      (v : Perm (Fin (n - w.prefixStabilizedSize))),
      u ∈ Combinatorics.indecomposablePerms w.prefixStabilizedSize ∧
        prefixGlue (prefixStabilizedSize_le w) u v = w := by
  set k : ℕ := w.prefixStabilizedSize
  have hk1 : 1 ≤ k := one_le_prefixStabilizedSize w
  have hk : k ≤ n := prefixStabilizedSize_le w
  have hw_lt : ∀ x : Fin n, x.1 < k → (w x).1 < k := by
    intro x hx
    change x.1 < w.prefixMinCut.1 + 1 at hx
    have hle := Fin.le_iff_val_le_val.mp
      (prefixMinCut_spec w x (Fin.le_iff_val_le_val.mpr (by omega)))
    change (w x).1 < w.prefixMinCut.1 + 1; omega
  have hwinv_lt : ∀ y : Fin n, y.1 < k → (w.symm y).1 < k := by
    intro y hy
    change y.1 < w.prefixMinCut.1 + 1 at hy
    have hy_mem : y ∈ (Finset.Iic w.prefixMinCut).image w := by
      rw [image_Iic_prefixMinCut w, Finset.mem_Iic]; exact Fin.le_iff_val_le_val.mpr (by omega)
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy_mem
    have hxeq : w.symm y = x := hxy ▸ w.symm_apply_apply x
    have hx' := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hx)
    rw [hxeq]; change x.1 < w.prefixMinCut.1 + 1; omega
  have hw_ge : ∀ x : Fin n, k ≤ x.1 → k ≤ (w x).1 := fun x hx ↦ by
    by_contra hlt; have hinv := hwinv_lt (w x) (not_le.mp hlt); rw [w.symm_apply_apply] at hinv
    omega
  have hwinv_ge : ∀ y : Fin n, k ≤ y.1 → k ≤ (w.symm y).1 := fun y hy ↦ by
    by_contra hlt; have hfw := hw_lt (w.symm y) (not_le.mp hlt); rw [w.apply_symm_apply] at hfw
    omega
  let u : Perm (Fin k) :=
    { toFun := fun i ↦ ⟨(w ⟨i.1, lt_of_lt_of_le i.isLt hk⟩).1, hw_lt _ i.isLt⟩
      invFun := fun i ↦ ⟨(w.symm ⟨i.1, lt_of_lt_of_le i.isLt hk⟩).1, hwinv_lt _ i.isLt⟩
      left_inv := fun i ↦ Fin.ext (by
        change (w.symm (w ⟨i.1, lt_of_lt_of_le i.isLt hk⟩)).1 = i.1; rw [w.symm_apply_apply])
      right_inv := fun i ↦ Fin.ext (by
        change (w (w.symm ⟨i.1, lt_of_lt_of_le i.isLt hk⟩)).1 = i.1; rw [w.apply_symm_apply]) }
  have mk_eq : ∀ (σ : Perm (Fin n)) (hσ : ∀ z : Fin n, k ≤ z.1 → k ≤ (σ z).1)
      (j : Fin (n - k)) (hp₁ hp₂),
      (⟨k + ((σ ⟨k + j.1, hp₁⟩).1 - k), hp₂⟩ : Fin n) = σ ⟨k + j.1, hp₁⟩ :=
    fun σ hσ j hp₁ _ ↦ Fin.ext (by
      have := hσ ⟨k + j.1, hp₁⟩ (Nat.le_add_right _ _); dsimp; omega)
  let v : Perm (Fin (n - k)) :=
    { toFun := fun j ↦ ⟨(w ⟨k + j.1, by omega⟩).1 - k, by
        have hlt := (w ⟨k + j.1, by omega⟩).isLt
        have hge := hw_ge ⟨k + j.1, by omega⟩ (Nat.le_add_right _ _); omega⟩
      invFun := fun j ↦ ⟨(w.symm ⟨k + j.1, by omega⟩).1 - k, by
        have hlt := (w.symm ⟨k + j.1, by omega⟩).isLt
        have hge := hwinv_ge ⟨k + j.1, by omega⟩ (Nat.le_add_right _ _); omega⟩
      left_inv := fun j ↦ Fin.ext (by
        change (w.symm _).1 - k = j.1; rw [mk_eq w hw_ge j _ _, w.symm_apply_apply]; dsimp; omega)
      right_inv := fun j ↦ Fin.ext (by
        change (w _).1 - k = j.1; rw [mk_eq w.symm hwinv_ge j _ _, w.apply_symm_apply]
        dsimp; omega) }
  have hu : Dynamics.IsIrreduciblePerm u := by
    rw [isIrreduciblePerm_iff_forall_le]
    intro j hj
    by_contra hjne
    have hj_lt : j.1 < w.prefixMinCut.1 := by change j.1 < k - 1; omega
    have hnot : ¬ ∀ x ≤ ⟨j.1, lt_of_lt_of_le j.isLt hk⟩,
        w x ≤ ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ := fun hall ↦
      hj_lt.not_ge (Fin.le_iff_val_le_val.mp (prefixMinCut_le_of_forall hall))
    push Not at hnot
    obtain ⟨x, hxj, hjx⟩ := hnot
    have hxk : x.1 < k := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hxj) j.isLt
    have hle := Fin.le_iff_val_le_val.mp
      (hj ⟨x.1, hxk⟩ (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hxj)))
    change (w ⟨x.1, lt_of_lt_of_le hxk hk⟩).1 ≤ j.1 at hle
    rw [(Fin.ext rfl : (⟨x.1, lt_of_lt_of_le hxk hk⟩ : Fin n) = x)] at hle
    have hlt := Fin.lt_def.mp hjx; dsimp at hlt; omega
  refine ⟨u, v, Combinatorics.mem_indecomposablePerms.mpr ⟨hk1, hu⟩, ?_⟩
  ext x
  by_cases hx : x.1 < k
  · rw [prefixGlue_apply_of_lt hk u v hx]; rfl
  · have hx' : k ≤ x.1 := not_lt.mp hx
    rw [prefixGlue_apply_of_le hk u v hx']
    have hge := hw_ge x hx'
    change k + ((w ⟨k + (x.1 - k), by have := x.isLt; omega⟩).1 - k) = (w x).1
    rw [(Fin.ext (by dsimp; omega) : (⟨k + (x.1 - k), by have := x.isLt; omega⟩ : Fin n) = x)]
    omega

/-- Exact cardinality of `homingUnsortables n` for `n ≥ 1`:
`|U_n| = n! - ∑_{k=1}^n |I_k|`. -/
theorem card_homingUnsortables_eq (n : ℕ) [NeZero n] :
    (homingUnsortables n).card =
      n.factorial - ∑ k ∈ Finset.Icc 1 n, (Combinatorics.indecomposablePerms k).card := by
  have hcompl : (Finset.univ \ homingUnsortables n).card =
      ∑ k ∈ Finset.Icc 1 n, (Combinatorics.indecomposablePerms k).card := by
    let T := (Finset.Icc 1 n).sigma Combinatorics.indecomposablePerms
    have hT : T.card = ∑ k ∈ Finset.Icc 1 n, (Combinatorics.indecomposablePerms k).card := by
      simp [T, Finset.card_sigma]
    rw [← hT]
    symm
    refine Finset.card_bij
      (fun p hp ↦ prefixGlue (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).2 p.2 1)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun w hw ↦ ?_)
    · obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
      have hu := (Combinatorics.mem_indecomposablePerms.mp (Finset.mem_sigma.mp hp).2).2
      rw [Finset.mem_sdiff, mem_homingUnsortables, isHomingUnsortable_iff]
      refine ⟨Finset.mem_univ _, ?_⟩
      push Not
      intro i hi
      rw [prefixMinCut_prefixGlue hk1 hkn hu 1] at hi
      have hi' : p.1 ≤ i.1 := by
        have := Fin.lt_def.mp hi
        dsimp at this
        omega
      ext
      rw [prefixGlue_apply_of_le hkn p.2 1 hi']
      dsimp
      omega
    · obtain ⟨hk₁, hk₁n⟩ := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₁).1
      obtain ⟨hk₂, hk₂n⟩ := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₂).1
      have hu₁ := (Combinatorics.mem_indecomposablePerms.mp (Finset.mem_sigma.mp hp₁).2).2
      have hu₂ := (Combinatorics.mem_indecomposablePerms.mp (Finset.mem_sigma.mp hp₂).2).2
      have hk_eq := prefixGlue_k_eq hk₁ hk₁n hk₂ hk₂n hu₁ hu₂ heq
      rcases p₁ with ⟨k₁, u₁⟩
      rcases p₂ with ⟨k₂, u₂⟩
      dsimp at hk_eq
      subst hk_eq
      obtain ⟨rfl, _⟩ := prefixGlue_inj hk₁n heq
      rfl
    · rw [Finset.mem_sdiff, mem_homingUnsortables, isHomingUnsortable_iff] at hw
      have hnot := hw.2
      push Not at hnot
      obtain ⟨u, v, hu, hw_eq⟩ := prefixSplit_of_prefixStabilizedSize w
      have hv1 : v = 1 := by
        ext j
        have hk : w.prefixStabilizedSize ≤ n := prefixStabilizedSize_le w
        have hlt : w.prefixMinCut < ⟨w.prefixStabilizedSize + j.1, by omega⟩ := by
          rw [Fin.lt_def]
          change w.prefixMinCut.1 < (w.prefixMinCut.1 + 1) + j.1
          omega
        have hfix := hnot ⟨w.prefixStabilizedSize + j.1, by omega⟩ hlt
        have hfix' : prefixGlue hk u v ⟨w.prefixStabilizedSize + j.1, by omega⟩ =
            ⟨w.prefixStabilizedSize + j.1, by omega⟩ :=
          (congrArg (fun f : Perm (Fin n) ↦ f _) hw_eq).trans hfix
        rw [prefixGlue_apply_of_le hk u v (Nat.le_add_right _ _)] at hfix'
        have hval := congrArg Fin.val hfix'
        dsimp at hval
        have harg : ∀ hp, (⟨w.prefixStabilizedSize + j.1 - w.prefixStabilizedSize, hp⟩ :
            Fin (n - w.prefixStabilizedSize)) = j :=
          fun _ ↦ Fin.ext (Nat.add_sub_cancel_left _ _)
        rw [harg] at hval
        change w.prefixStabilizedSize + (v j).1 = w.prefixStabilizedSize + j.1 at hval
        change (v j).1 = ((1 : Perm (Fin (n - w.prefixStabilizedSize))) j).1
        dsimp
        omega
      refine ⟨⟨_, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr
        ⟨one_le_prefixStabilizedSize _, prefixStabilizedSize_le _⟩, hu⟩, ?_⟩
      simpa [hv1] using hw_eq
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (homingUnsortables n))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hcompl] at hcard
  exact Nat.eq_sub_of_add_eq' hcard

/-- Recursive sequence `irredCount n` computing the number of indecomposable permutations in
`Perm (Fin n)`, with `irredCount 0 = 0` and
`irredCount n = n! - ∑_{i=1}^{n-1} irredCount i * (n - i)!` for `n ≥ 1`. -/
def irredCount (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    n.factorial -
      ∑ i ∈ (Finset.Ico 1 n).attach, irredCount i.1 * (n - i.1).factorial
termination_by n
decreasing_by
  exact (Finset.mem_Ico.mp i.2).2

@[simp] theorem irredCount_zero : irredCount 0 = 0 := by
  rw [irredCount, ite_eq_left rfl]

/-- Unfolding identity for `irredCount n` when `0 < n`. -/
theorem irredCount_eq_of_pos {n : ℕ} (hn : 0 < n) :
    irredCount n =
      n.factorial - ∑ i ∈ Finset.Ico 1 n, irredCount i * (n - i).factorial := by
  rw [irredCount, ite_eq_right hn.ne']
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 n) (fun i ↦ irredCount i * (n - i).factorial)

/-- Closed formula for the number of homing-unsortable permutations in `Perm (Fin n)` via
`irredCount`: `n! - ∑_{k=1}^n irredCount k`. -/
def unsortableCount (n : ℕ) : ℕ :=
  n.factorial - ∑ k ∈ Finset.Icc 1 n, irredCount k

theorem unsortableCount_def (n : ℕ) :
    unsortableCount n = n.factorial - ∑ k ∈ Finset.Icc 1 n, irredCount k := rfl

/-- For every `n : ℕ`, `(Combinatorics.indecomposablePerms n).card` equals `irredCount n`. -/
theorem card_indecomposablePerms_eq_irredCount (n : ℕ) :
    (Combinatorics.indecomposablePerms n).card = irredCount n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Combinatorics.indecomposablePerms_zero, Finset.card_empty, irredCount_zero]
    · rw [Combinatorics.card_indecomposablePerms_eq_factorial_sub hn, irredCount_eq_of_pos hn]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ih i (Finset.mem_Ico.mp hi).2]

/-- For every `n ≥ 1`, `(homingUnsortables n).card` equals `unsortableCount n`. -/
theorem card_homingUnsortables_eq_unsortableCount (n : ℕ) [NeZero n] :
    (homingUnsortables n).card = unsortableCount n := by
  rw [card_homingUnsortables_eq, unsortableCount_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact card_indecomposablePerms_eq_irredCount k

private lemma sum_Ico_one_succ_eq_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Ico 1 (n + 1), f i = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIco : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hIco, Finset.sum_insert (fun h ↦ by simp at h), Finset.sum_range_succ, ih, add_comm]

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ i ∈ Finset.range n, f (i + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    have hIcc : Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, sum_Ico_one_succ_eq_sum_range]

private lemma irredCount_one : irredCount 1 = 1 := by
  rw [irredCount_eq_of_pos (by decide)]
  simp [Nat.factorial]

private lemma irredCount_two : irredCount 2 = 1 := by
  rw [irredCount_eq_of_pos (by decide), sum_Ico_one_succ_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [irredCount_one, Nat.factorial]

private lemma irredCount_three : irredCount 3 = 3 := by
  rw [irredCount_eq_of_pos (by decide), sum_Ico_one_succ_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [irredCount_one, irredCount_two, Nat.factorial]

private lemma irredCount_four : irredCount 4 = 13 := by
  rw [irredCount_eq_of_pos (by decide), sum_Ico_one_succ_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [irredCount_one, irredCount_two, irredCount_three, Nat.factorial]

private lemma irredCount_five : irredCount 5 = 71 := by
  rw [irredCount_eq_of_pos (by decide), sum_Ico_one_succ_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [irredCount_one, irredCount_two, irredCount_three, irredCount_four, Nat.factorial]

private lemma irredCount_six : irredCount 6 = 461 := by
  rw [irredCount_eq_of_pos (by decide), sum_Ico_one_succ_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [irredCount_one, irredCount_two, irredCount_three, irredCount_four, irredCount_five,
    Nat.factorial]

private lemma irredCount_seven : irredCount 7 = 3447 := by
  rw [irredCount_eq_of_pos (by decide), sum_Ico_one_succ_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [irredCount_one, irredCount_two, irredCount_three, irredCount_four, irredCount_five,
    irredCount_six, Nat.factorial]

private lemma irredCount_eight : irredCount 8 = 29093 := by
  rw [irredCount_eq_of_pos (by decide), sum_Ico_one_succ_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [irredCount_one, irredCount_two, irredCount_three, irredCount_four, irredCount_five,
    irredCount_six, irredCount_seven, Nat.factorial]

private lemma irredCount_nine : irredCount 9 = 273343 := by
  rw [irredCount_eq_of_pos (by decide), sum_Ico_one_succ_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [irredCount_one, irredCount_two, irredCount_three, irredCount_four, irredCount_five,
    irredCount_six, irredCount_seven, irredCount_eight, Nat.factorial]

private lemma irredCount_ten : irredCount 10 = 2829325 := by
  rw [irredCount_eq_of_pos (by decide), sum_Ico_one_succ_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [irredCount_one, irredCount_two, irredCount_three, irredCount_four, irredCount_five,
    irredCount_six, irredCount_seven, irredCount_eight, irredCount_nine, Nat.factorial]

private lemma irredCount_eleven : irredCount 11 = 31998903 := by
  rw [irredCount_eq_of_pos (by decide), sum_Ico_one_succ_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [irredCount_one, irredCount_two, irredCount_three, irredCount_four, irredCount_five,
    irredCount_six, irredCount_seven, irredCount_eight, irredCount_nine, irredCount_ten,
    Nat.factorial]

private lemma irredCount_twelve : irredCount 12 = 392743957 := by
  rw [irredCount_eq_of_pos (by decide), sum_Ico_one_succ_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [irredCount_one, irredCount_two, irredCount_three, irredCount_four, irredCount_five,
    irredCount_six, irredCount_seven, irredCount_eight, irredCount_nine, irredCount_ten,
    irredCount_eleven, Nat.factorial]

/-- Exact cardinalities of `homingUnsortables n` for `n = 1` through `12`. -/
theorem table_one_homingUnsortables :
    (homingUnsortables 1).card = 0 ∧
      (homingUnsortables 2).card = 0 ∧
      (homingUnsortables 3).card = 1 ∧
      (homingUnsortables 4).card = 6 ∧
      (homingUnsortables 5).card = 31 ∧
      (homingUnsortables 6).card = 170 ∧
      (homingUnsortables 7).card = 1043 ∧
      (homingUnsortables 8).card = 7230 ∧
      (homingUnsortables 9).card = 56447 ∧
      (homingUnsortables 10).card = 493042 ∧
      (homingUnsortables 11).card = 4782139 ∧
      (homingUnsortables 12).card = 51122982 := by
  simp only [card_homingUnsortables_eq_unsortableCount, unsortableCount_def,
    sum_Icc_one_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [irredCount_one, irredCount_two, irredCount_three, irredCount_four, irredCount_five,
    irredCount_six, irredCount_seven, irredCount_eight, irredCount_nine, irredCount_ten,
    irredCount_eleven, irredCount_twelve, Nat.factorial]

/-- Small-deck witnesses (`n = 1..4`): indecomposable counts `1, 1, 3, 13`, unsortable counts
`0, 0, 1, 6`, distinctness of the three canonical shuffles on `Fin.revPerm : Perm (Fin 4)`, and an
explicit unsortable `Fin 4` permutation with nonzero front card. -/
theorem homingShuffle_small_witnesses :
    (Combinatorics.indecomposablePerms 1).card = 1 ∧
      (Combinatorics.indecomposablePerms 2).card = 1 ∧
      (Combinatorics.indecomposablePerms 3).card = 3 ∧
      (Combinatorics.indecomposablePerms 4).card = 13 ∧
      (homingUnsortables 1).card = 0 ∧
      (homingUnsortables 2).card = 0 ∧
      (homingUnsortables 3).card = 1 ∧
      (homingUnsortables 4).card = 6 ∧
      transpositionShuffle (Fin.revPerm : Perm (Fin 4)) ≠ mckinleyShuffle Fin.revPerm ∧
      transpositionShuffle (Fin.revPerm : Perm (Fin 4)) ≠ topswopsShuffle Fin.revPerm ∧
      mckinleyShuffle (Fin.revPerm : Perm (Fin 4)) ≠ topswopsShuffle Fin.revPerm ∧
      IsHomingUnsortable (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) ∧
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) 0 ≠ 0 := by
  have h1 : (Combinatorics.indecomposablePerms 1).card = 1 := by
    rw [card_indecomposablePerms_eq_irredCount, irredCount_one]
  have h2 : (Combinatorics.indecomposablePerms 2).card = 1 := by
    rw [card_indecomposablePerms_eq_irredCount, irredCount_two]
  have h3 : (Combinatorics.indecomposablePerms 3).card = 3 := by
    rw [card_indecomposablePerms_eq_irredCount, irredCount_three]
  have h4 : (Combinatorics.indecomposablePerms 4).card = 13 := by
    rw [card_indecomposablePerms_eq_irredCount, irredCount_four]
  have t := table_one_homingUnsortables
  exact ⟨h1, h2, h3, h4, t.1, t.2.1, t.2.2.1, t.2.2.2.1,
    by decide, by decide, by decide, by decide, by decide⟩

end Enumeration

end Papers.arxiv_2410_22548
