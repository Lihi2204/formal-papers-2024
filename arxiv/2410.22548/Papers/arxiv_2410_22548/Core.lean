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

public import PaperLib.Combinatorics.Permutation.PermCycle.PrefixReversal
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Core Definitions for Fixed-Point Homing Shuffles (`arXiv:2410.22548`)

This module defines the paper's core homing-shuffle predicates and canonical shuffle operators on
`Equiv.Perm (Fin n)` inside `namespace Papers.arxiv_2410_22548` (covering Section 3 Definition 3.1,
the transposition shuffle, McKinley's shuffle, Conway's topswops via `Equiv.Perm.prefixRevPerm`,
`HomingTerminates`, and `HomingSorts` from Jonathan Parlett, *Fixed Point Homing Shuffles*,
`arXiv:2410.22548`, DMTCS vol. 27:1, 2025, DOI `10.46298/dmtcs.14653`).

## Main declarations

- `IsHomingShuffle`, `isHomingShuffle_iff`, `IsHomingShuffle.apply_eq_self_of_apply_zero`,
  `IsHomingShuffle.apply_eq_self_iff`: fixed-point homing shuffles and fixed-point criterion.
- `transpositionShuffle`, `isHomingShuffle_transpositionShuffle`,
  `instIsHomingShuffleTranspositionShuffle`: the transposition shuffle `w * Equiv.swap 0 (w 0)`.
- `mckinleyShuffle`, `isHomingShuffle_mckinleyShuffle`, `instIsHomingShuffleMckinleyShuffle`:
  McKinley's shuffle `w * Fin.cycleRange (w 0)`.
- `topswopsShuffle`, `isHomingShuffle_topswopsShuffle`, `instIsHomingShuffleTopswopsShuffle`:
  Conway's topswops shuffle `w * prefixRevPerm (w 0)`.
- `HomingTerminates`, `IsHomingShuffle.homingTerminates_iff_iterate_succ_eq`,
  `IsHomingShuffle.iterate_eq_of_homingTerminates`, `IsHomingShuffle.homingTerminates_of_le`,
  `HomingSorts`: homing termination, permanence, and sorting predicates.

## Source correspondence

- Section 3, Definition 3.1 (`main.tex`, lines 135--143): `IsHomingShuffle`, `HomingSorts`.
- Section 3, Example 3.2 (`main.tex`, lines 148--160): `transpositionShuffle`.
- Section 3, McKinley's Shuffle (`main.tex`, lines 172--186): `mckinleyShuffle`.
- Section 3, Topswops (`main.tex`, lines 208--218): `topswopsShuffle`.
- Section 4, Fixpoint & Termination (`main.tex`, lines 276--306): `HomingTerminates` and permanence
  lemmas.
-/

@[expose] public section

namespace Papers.arxiv_2410_22548

open Equiv Equiv.Perm Function PaperLib.Equiv.Perm

/-! ### Fixed-point homing shuffles -/

section HomingShuffle

/-- A permutation transformation `F : Perm (Fin n) → Perm (Fin n)` is a *fixed-point homing
shuffle* if `F w` sends the front-card value `w 0` to `w 0` (homing it to its own position) and
leaves every position strictly greater than `w 0` unchanged. -/
class IsHomingShuffle {n : ℕ} [NeZero n] (F : Perm (Fin n) → Perm (Fin n)) : Prop where
  /-- `F w` fixes the position equal to the front card `w 0`. -/
  apply_apply_zero (w : Perm (Fin n)) : F w (w 0) = w 0
  /-- `F w` agrees with `w` on all positions strictly above `w 0`. -/
  apply_of_gt (w : Perm (Fin n)) {i : Fin n} (hi : w 0 < i) : F w i = w i

/-- Characterization of `IsHomingShuffle` in terms of its two defining laws (`k := w 0`). -/
theorem isHomingShuffle_iff {n : ℕ} [NeZero n] (F : Perm (Fin n) → Perm (Fin n)) :
    IsHomingShuffle F ↔
      ∀ w : Perm (Fin n),
        let k := w 0
        F w k = k ∧ ∀ i : Fin n, k < i → F w i = w i :=
  ⟨fun h w ↦ ⟨h.apply_apply_zero w, fun _ hi ↦ h.apply_of_gt w hi⟩,
    fun h ↦ ⟨fun w ↦ (h w).1, fun w {_} hi ↦ (h w).2 _ hi⟩⟩

namespace IsHomingShuffle

variable {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}

/-- When `w 0 = 0`, any homing shuffle fixes `w`. -/
theorem apply_eq_self_of_apply_zero (hF : IsHomingShuffle F) {w : Perm (Fin n)} (hw : w 0 = 0) :
    F w = w := by
  refine Perm.ext fun i ↦ ?_
  rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hi
  · simpa [hw] using hF.apply_apply_zero w
  · exact hF.apply_of_gt w (hw.symm ▸ hi)

/-- A homing shuffle fixes `w` if and only if `0` is already fixed by `w`. -/
theorem apply_eq_self_iff (hF : IsHomingShuffle F) (w : Perm (Fin n)) :
    F w = w ↔ w 0 = 0 := by
  refine ⟨fun h ↦ w.injective ?_, hF.apply_eq_self_of_apply_zero⟩
  have h0 := hF.apply_apply_zero w
  rwa [h] at h0

end IsHomingShuffle

end HomingShuffle

/-! ### Canonical homing shuffles: transposition, McKinley, and topswops -/

section CanonicalShuffles

/-- The *transposition shuffle* sends `w : Perm (Fin n)` to `w * Equiv.swap 0 (w 0)`, swapping the
front card at position `0` with the card at position `w 0`. -/
def transpositionShuffle {n : ℕ} [NeZero n] (w : Perm (Fin n)) : Perm (Fin n) :=
  w * Equiv.swap 0 (w 0)

theorem transpositionShuffle_def {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    transpositionShuffle w = w * Equiv.swap 0 (w 0) := rfl

@[simp, grind =] theorem transpositionShuffle_apply {n : ℕ} [NeZero n] (w : Perm (Fin n))
    (i : Fin n) : transpositionShuffle w i = w (Equiv.swap 0 (w 0) i) := rfl

theorem transpositionShuffle_apply_zero {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    transpositionShuffle w 0 = w (w 0) := by simp

theorem transpositionShuffle_apply_apply_zero {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    transpositionShuffle w (w 0) = w 0 := by simp

theorem transpositionShuffle_apply_of_ne {n : ℕ} [NeZero n] (w : Perm (Fin n)) {i : Fin n}
    (hi0 : i ≠ 0) (hiw : i ≠ w 0) : transpositionShuffle w i = w i := by
  simp [Equiv.swap_apply_of_ne_of_ne hi0 hiw]

/-- `transpositionShuffle` is a fixed-point homing shuffle. -/
theorem isHomingShuffle_transpositionShuffle {n : ℕ} [NeZero n] :
    IsHomingShuffle (transpositionShuffle (n := n)) where
  apply_apply_zero w := by simp
  apply_of_gt w {i} hi :=
    transpositionShuffle_apply_of_ne w (Fin.pos_iff_ne_zero.mp (lt_of_le_of_lt (Fin.zero_le _) hi))
      hi.ne'

instance instIsHomingShuffleTranspositionShuffle {n : ℕ} [NeZero n] :
    IsHomingShuffle (transpositionShuffle (n := n)) :=
  isHomingShuffle_transpositionShuffle

/-- *McKinley's homing shuffle* sends `w : Perm (Fin n)` to `w * Fin.cycleRange (w 0)`, placing
the front card `w 0` into position `w 0` and shifting positions `1, ..., w 0` left by one. -/
def mckinleyShuffle {n : ℕ} [NeZero n] (w : Perm (Fin n)) : Perm (Fin n) :=
  w * Fin.cycleRange (w 0)

theorem mckinleyShuffle_def {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    mckinleyShuffle w = w * Fin.cycleRange (w 0) := rfl

@[simp, grind =] theorem mckinleyShuffle_apply {n : ℕ} [NeZero n] (w : Perm (Fin n)) (i : Fin n) :
    mckinleyShuffle w i = w (Fin.cycleRange (w 0) i) := rfl

theorem mckinleyShuffle_apply_of_lt {n : ℕ} [NeZero n] (w : Perm (Fin n)) {i : Fin n}
    (hi : i < w 0) : mckinleyShuffle w i = w (i + 1) := by
  simp [Fin.cycleRange_of_lt hi]

theorem mckinleyShuffle_apply_apply_zero {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    mckinleyShuffle w (w 0) = w 0 := by simp

theorem mckinleyShuffle_apply_of_gt {n : ℕ} [NeZero n] (w : Perm (Fin n)) {i : Fin n}
    (hi : w 0 < i) : mckinleyShuffle w i = w i := by
  simp [Fin.cycleRange_of_gt hi]

/-- `mckinleyShuffle` is a fixed-point homing shuffle. -/
theorem isHomingShuffle_mckinleyShuffle {n : ℕ} [NeZero n] :
    IsHomingShuffle (mckinleyShuffle (n := n)) where
  apply_apply_zero w := by simp
  apply_of_gt w {_} hi := mckinleyShuffle_apply_of_gt w hi

instance instIsHomingShuffleMckinleyShuffle {n : ℕ} [NeZero n] :
    IsHomingShuffle (mckinleyShuffle (n := n)) :=
  isHomingShuffle_mckinleyShuffle

/-- Conway's *topswops shuffle* sends `w : Perm (Fin n)` to `w * prefixRevPerm (w 0)`, reversing
the prefix of length `w 0 + 1` in one-line notation. -/
def topswopsShuffle {n : ℕ} [NeZero n] (w : Perm (Fin n)) : Perm (Fin n) :=
  w * prefixRevPerm (w 0)

theorem topswopsShuffle_def {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    topswopsShuffle w = w * prefixRevPerm (w 0) := rfl

@[simp, grind =] theorem topswopsShuffle_apply {n : ℕ} [NeZero n] (w : Perm (Fin n)) (i : Fin n) :
    topswopsShuffle w i = w (prefixRevPerm (w 0) i) := rfl

theorem topswopsShuffle_apply_zero {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    topswopsShuffle w 0 = w (w 0) := by
  simp [prefixRevPerm_apply_of_le (Fin.zero_le _)]

theorem topswopsShuffle_apply_apply_zero {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    topswopsShuffle w (w 0) = w 0 := by
  simp [prefixRevPerm_apply_of_le (le_refl (w 0))]

theorem topswopsShuffle_apply_of_le {n : ℕ} [NeZero n] (w : Perm (Fin n)) {i : Fin n}
    (hi : i ≤ w 0) :
    topswopsShuffle w i =
      w ⟨(w 0).1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (w 0).isLt⟩ := by
  simp [prefixRevPerm_apply_of_le hi]

theorem topswopsShuffle_apply_of_gt {n : ℕ} [NeZero n] (w : Perm (Fin n)) {i : Fin n}
    (hi : w 0 < i) : topswopsShuffle w i = w i := by
  rw [topswopsShuffle_apply, prefixRevPerm_def, ite_eq_right (not_le_of_gt hi)]

/-- `topswopsShuffle` is a fixed-point homing shuffle. -/
theorem isHomingShuffle_topswopsShuffle {n : ℕ} [NeZero n] :
    IsHomingShuffle (topswopsShuffle (n := n)) where
  apply_apply_zero w := topswopsShuffle_apply_apply_zero w
  apply_of_gt w {_} hi := topswopsShuffle_apply_of_gt w hi

instance instIsHomingShuffleTopswopsShuffle {n : ℕ} [NeZero n] :
    IsHomingShuffle (topswopsShuffle (n := n)) :=
  isHomingShuffle_topswopsShuffle

end CanonicalShuffles

/-! ### Termination and sorting predicates -/

section TerminationAndSorting

/-- `HomingTerminates F w m` holds when after `m` iterations of `F` starting from `w`, the
front card is `0` (`(F^[m] w) 0 = 0`). -/
def HomingTerminates {n : ℕ} [NeZero n] (F : Perm (Fin n) → Perm (Fin n))
    (w : Perm (Fin n)) (m : ℕ) : Prop :=
  (F^[m] w) 0 = 0

theorem homingTerminates_def {n : ℕ} [NeZero n] (F : Perm (Fin n) → Perm (Fin n))
    (w : Perm (Fin n)) (m : ℕ) : HomingTerminates F w m ↔ (F^[m] w) 0 = 0 := Iff.rfl

@[simp, grind =] theorem homingTerminates_iff {n : ℕ} [NeZero n]
    (F : Perm (Fin n) → Perm (Fin n)) (w : Perm (Fin n)) (m : ℕ) :
    HomingTerminates F w m ↔ (F^[m] w) 0 = 0 := Iff.rfl

theorem homingTerminates_zero {n : ℕ} [NeZero n] (F : Perm (Fin n) → Perm (Fin n))
    (w : Perm (Fin n)) : HomingTerminates F w 0 ↔ w 0 = 0 := Iff.rfl

namespace IsHomingShuffle

variable {n : ℕ} [NeZero n] {F : Perm (Fin n) → Perm (Fin n)}

/-- Under a homing shuffle, termination at step `m` is equivalent to stationarity
`F^[m + 1] w = F^[m] w`. -/
theorem homingTerminates_iff_iterate_succ_eq (hF : IsHomingShuffle F) (w : Perm (Fin n))
    (m : ℕ) : HomingTerminates F w m ↔ F^[m + 1] w = F^[m] w := by
  rw [Function.iterate_succ_apply' F m w, hF.apply_eq_self_iff, homingTerminates_iff]

/-- Stationarity at the next step when `HomingTerminates F w m` holds. -/
theorem iterate_succ_of_homingTerminates (hF : IsHomingShuffle F) {w : Perm (Fin n)} {m : ℕ}
    (hm : HomingTerminates F w m) : F^[m + 1] w = F^[m] w :=
  (hF.homingTerminates_iff_iterate_succ_eq w m).mp hm

/-- Once a homing shuffle terminates at step `m`, all later iterates `q ≥ m` equal `F^[m] w`. -/
theorem iterate_eq_of_homingTerminates (hF : IsHomingShuffle F) {w : Perm (Fin n)} {m q : ℕ}
    (hm : HomingTerminates F w m) (hq : m ≤ q) : F^[q] w = F^[m] w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [add_comm, Function.iterate_add_apply]
  have hfix : IsFixedPt F (F^[m] w) := by
    rw [IsFixedPt, ← Function.iterate_succ_apply' F m w]
    exact hF.iterate_succ_of_homingTerminates hm
  exact hfix.iterate k

/-- Homing termination is upward closed in the step count `m`. -/
theorem homingTerminates_of_le (hF : IsHomingShuffle F) {w : Perm (Fin n)} {m q : ℕ}
    (hm : HomingTerminates F w m) (hq : m ≤ q) : HomingTerminates F w q := by
  rw [homingTerminates_iff, hF.iterate_eq_of_homingTerminates hm hq]
  exact hm

end IsHomingShuffle

/-- `HomingSorts F w` holds when repeated application of `F` eventually reaches `1`. -/
def HomingSorts {n : ℕ} (F : Perm (Fin n) → Perm (Fin n)) (w : Perm (Fin n)) : Prop :=
  ∃ m : ℕ, F^[m] w = 1

theorem homingSorts_def {n : ℕ} (F : Perm (Fin n) → Perm (Fin n)) (w : Perm (Fin n)) :
    HomingSorts F w ↔ ∃ m : ℕ, F^[m] w = 1 := Iff.rfl

@[grind =] theorem homingSorts_iff {n : ℕ} (F : Perm (Fin n) → Perm (Fin n))
    (w : Perm (Fin n)) : HomingSorts F w ↔ ∃ m : ℕ, F^[m] w = 1 := Iff.rfl

@[simp] theorem homingSorts_one {n : ℕ} (F : Perm (Fin n) → Perm (Fin n)) :
    HomingSorts F 1 := ⟨0, rfl⟩

end TerminationAndSorting

end Papers.arxiv_2410_22548
