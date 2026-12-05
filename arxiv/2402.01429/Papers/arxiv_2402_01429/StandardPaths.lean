module

/- Source paper attribution (adapted work):
   Adapted from: Helmut Prodinger, "Prefixes of Stanley's Catalan paths with odd returns to the
   x-axis -- standard version and skew Catalan-Stanley paths", arXiv:2402.01429 (v1),
   https://arxiv.org/abs/2402.01429. Copyright (c) 2024 Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Standard Prefixes of Stanley's Catalan Paths

Formalization of Section 1 (`\label{fig-5}`) and Section 2 (Figure 2 three-layer automaton and
state recurrences) of Helmut Prodinger, *Prefixes of Stanley's Catalan paths with odd returns to the
$x$-axis -- standard version and skew Catalan-Stanley paths* (`arXiv:2402.01429v1`).

## Main declarations

- `Combinatorics.IsDyckPrefix`, `Combinatorics.dyckHeight`,
  `Combinatorics.isDyckPrefix_iff_exists_dyckWord`: Dyck path prefixes, final height, and
  completion to a `DyckWord`.
- `Combinatorics.trailingDownLen`, `Combinatorics.trailingDownLen_nil`,
  `Combinatorics.trailingDownLen_append_U`, `Combinatorics.trailingDownLen_append_D`: length of
  the longest trailing run of `DyckStep.D` steps.
- `Combinatorics.IsStanleyOddReturns`, `Combinatorics.IsStanleyDyckWord`,
  `Combinatorics.IsStanleyDyckPrefix`,
  `Combinatorics.isStanleyDyckPrefix_iff_exists_prefix_isStanleyDyckWord`: Stanley's odd-return
  condition, Stanley--Dyck words, partial Stanley--Dyck paths, and completion to a Stanley--Dyck
  word.
- `Combinatorics.IsStdFState`, `Combinatorics.IsStdGState`, `Combinatorics.IsStdHState`,
  `Combinatorics.allDyckStepLists`, `Combinatorics.stdFSet`, `Combinatorics.stdGSet`,
  `Combinatorics.stdHSet`, `Combinatorics.stdPrefixSet`, `Combinatorics.stdFCount`,
  `Combinatorics.stdGCount`, `Combinatorics.stdHCount`, `Combinatorics.stdPrefixCount`: Figure 2
  three-layer state partition, finite prefix sets of fixed length, and enumerating counts.
- `Combinatorics.stdFCount_eq_zero_of_lt`, `Combinatorics.stdGCount_eq_zero_of_lt`,
  `Combinatorics.stdHCount_eq_zero_of_lt`, `Combinatorics.stdPrefixCount_eq_sum`,
  `Combinatorics.card_nonempty_stanleyDyckWord_eq_stdHCount`,
  `Combinatorics.stdFCount_succ`, `Combinatorics.stdHCount_succ`, `Combinatorics.stdGCount_zero`,
  `Combinatorics.stdGCount_one_succ`, `Combinatorics.stdGCount_succ_succ`: boundary vanishing,
  layer decomposition, connection to nonempty Stanley--Dyck words, and exact length recurrences.
- `Combinatorics.card_stanleyDyckWord_length_8_eq_5`: enumeration of the 5 Stanley--Dyck paths
  of length 8.

## Source correspondence

- `main.tex` (`arXiv:2402.01429v1`, Sections 1--2):
  - Section 1, Figure 1 (`\label{fig-5}`): `IsStanleyOddReturns`, `IsStanleyDyckWord`,
    `IsStanleyDyckPrefix`, `isStanleyDyckPrefix_iff_exists_prefix_isStanleyDyckWord`,
    `card_stanleyDyckWord_length_8_eq_5`.
  - Section 2, Figure 2 (three-layer state graph $f, g, h$): `IsStdFState`, `IsStdGState`,
    `IsStdHState`, `stdFSet`, `stdGSet`, `stdHSet`, `stdPrefixSet`, `stdPrefixCount_eq_sum`,
    `card_nonempty_stanleyDyckWord_eq_stdHCount`.
  - Section 2, unlabelled recurrences for $f_i$, $h_i$, and $g_{i+1}, g_1, g_0$:
    `stdFCount_succ`, `stdHCount_succ`, `stdGCount_zero`, `stdGCount_one_succ`,
    `stdGCount_succ_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2402_01429

namespace Combinatorics

private lemma count_U_add_count_D (w : List DyckStep) :
    w.count DyckStep.U + w.count DyckStep.D = w.length := by
  induction w with
  | nil => simp
  | cons a l ih => cases a <;> simp <;> omega

@[simp] private lemma count_U_singleton_U :
    ([DyckStep.U] : List DyckStep).count DyckStep.U = 1 := rfl
@[simp] private lemma count_U_singleton_D :
    ([DyckStep.D] : List DyckStep).count DyckStep.U = 0 := rfl
@[simp] private lemma count_D_singleton_U :
    ([DyckStep.U] : List DyckStep).count DyckStep.D = 0 := rfl
@[simp] private lemma count_D_singleton_D :
    ([DyckStep.D] : List DyckStep).count DyckStep.D = 1 := rfl
private lemma count_U_replicate_U (k : ℕ) :
    (List.replicate k DyckStep.U).count DyckStep.U = k := by simp
private lemma count_D_replicate_D (k : ℕ) :
    (List.replicate k DyckStep.D).count DyckStep.D = k := by simp

@[simp] private lemma count_D_replicate_U (k : ℕ) :
    (List.replicate k DyckStep.U).count DyckStep.D = 0 := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]

@[simp] private lemma count_U_replicate_D (k : ℕ) :
    (List.replicate k DyckStep.D).count DyckStep.U = 0 := by
  induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]

private lemma getLast?_dichotomy {w : List DyckStep} (hne : w ≠ []) :
    w.getLast? = some DyckStep.U ∨ w.getLast? = some DyckStep.D := by
  cases h : w.getLast hne <;> simp [List.getLast?_eq_some_getLast hne, h]

/-! ### Dyck Prefixes and Height -/

/-- A list of `DyckStep`s is a Dyck prefix if every prefix has at least as many `U` steps as `D`
steps. -/
def IsDyckPrefix (w : List DyckStep) : Prop :=
  ∀ i, (w.take i).count DyckStep.D ≤ (w.take i).count DyckStep.U

theorem isDyckPrefix_def (w : List DyckStep) :
    IsDyckPrefix w ↔ ∀ i, (w.take i).count DyckStep.D ≤ (w.take i).count DyckStep.U := Iff.rfl

/-- Height of a list of `DyckStep`s, defined as the excess of `U` steps over `D` steps (truncated
at `0` in `ℕ` when `D` exceeds `U`). -/
def dyckHeight (w : List DyckStep) : ℕ := w.count DyckStep.U - w.count DyckStep.D

theorem dyckHeight_def (w : List DyckStep) :
    dyckHeight w = w.count DyckStep.U - w.count DyckStep.D := rfl

/-- Decidability of `IsDyckPrefix`. -/
instance instDecidablePredIsDyckPrefix : DecidablePred IsDyckPrefix := fun w ↦
  decidable_of_iff
    (∀ i : Fin (w.length + 1),
      (w.take i.1).count DyckStep.D ≤ (w.take i.1).count DyckStep.U)
    ⟨fun hw i ↦ by
      rcases le_or_gt i w.length with hi | hi
      · exact hw ⟨i, by omega⟩
      · rw [show w.take i = w.take w.length by rw [List.take_of_length_le hi.le, List.take_length]]
        exact hw ⟨w.length, by omega⟩,
      fun hw i ↦ hw i.1⟩

@[simp] theorem isDyckPrefix_nil : IsDyckPrefix [] := fun i ↦ by simp
@[simp, grind =] theorem dyckHeight_nil : dyckHeight [] = 0 := by simp [dyckHeight]

/-- A Dyck prefix has at least as many `U` steps as `D` steps overall. -/
theorem count_D_le_count_U_of_isDyckPrefix {w : List DyckStep} (hw : IsDyckPrefix w) :
    w.count DyckStep.D ≤ w.count DyckStep.U := by simpa using hw w.length

/-- Any prefix of a Dyck prefix is again a Dyck prefix. -/
theorem isDyckPrefix_of_prefix {u w : List DyckStep} (hw : IsDyckPrefix w) (huv : u <+: w) :
    IsDyckPrefix u := by
  obtain ⟨r, rfl⟩ := huv; intro i
  rcases le_or_gt i u.length with hi | hi
  · simpa [List.take_append_of_le_length hi] using hw i
  · simpa [List.take_of_length_le hi.le, List.take_append_of_le_length le_rfl] using hw u.length

/-- Every initial segment `w.take i` of a Dyck prefix is a Dyck prefix. -/
theorem isDyckPrefix_take {w : List DyckStep} (hw : IsDyckPrefix w) (i : ℕ) :
    IsDyckPrefix (w.take i) := isDyckPrefix_of_prefix hw (List.take_prefix i w)

@[simp] theorem isDyckPrefix_dyckWord (d : DyckWord) : IsDyckPrefix d.toList := d.count_D_le_count_U

@[simp] theorem dyckHeight_dyckWord (d : DyckWord) : dyckHeight d.toList = 0 := by
  simp [dyckHeight, d.count_U_eq_count_D]

/-- The height of any list of `DyckStep`s is at most its length. -/
theorem dyckHeight_le_length (w : List DyckStep) : dyckHeight w ≤ w.length := by
  have hlen := count_U_add_count_D w; rw [dyckHeight]; omega

/-- Length decomposition `2 * count D + dyckHeight = length` for a Dyck prefix. -/
theorem two_mul_count_D_add_dyckHeight {w : List DyckStep} (hw : IsDyckPrefix w) :
    2 * w.count DyckStep.D + dyckHeight w = w.length := by
  have hle := count_D_le_count_U_of_isDyckPrefix hw
  have hlen := count_U_add_count_D w; rw [dyckHeight]; omega

@[simp]
theorem isDyckPrefix_append_U_iff (w : List DyckStep) :
    IsDyckPrefix (w ++ [DyckStep.U]) ↔ IsDyckPrefix w := by
  refine ⟨fun hw ↦ isDyckPrefix_of_prefix hw ⟨[DyckStep.U], rfl⟩, fun hw i ↦ ?_⟩
  rcases le_or_gt i w.length with hi | hi
  · simpa [List.take_append_of_le_length hi] using hw i
  · have hle := count_D_le_count_U_of_isDyckPrefix hw
    rw [List.take_of_length_le (by simp; omega), List.count_append, List.count_append]
    simp only [count_D_singleton_U, count_U_singleton_U, add_zero]; omega

@[simp]
theorem isDyckPrefix_append_D_iff (w : List DyckStep) :
    IsDyckPrefix (w ++ [DyckStep.D]) ↔ IsDyckPrefix w ∧ 1 ≤ dyckHeight w := by
  constructor
  · intro hw
    refine ⟨isDyckPrefix_of_prefix hw ⟨[DyckStep.D], rfl⟩, ?_⟩
    have hstep := hw (w.length + 1)
    rw [List.take_of_length_le (by simp), List.count_append, List.count_append] at hstep
    simp only [count_D_singleton_D, count_U_singleton_D, add_zero] at hstep
    rw [dyckHeight]; omega
  · rintro ⟨hw, hh⟩ i
    rcases le_or_gt i w.length with hi | hi
    · simpa [List.take_append_of_le_length hi] using hw i
    · rw [List.take_of_length_le (by simp; omega), List.count_append, List.count_append]
      rw [dyckHeight] at hh; simp only [count_D_singleton_D, count_U_singleton_D, add_zero]; omega

@[simp]
theorem dyckHeight_append_D (w : List DyckStep) :
    dyckHeight (w ++ [DyckStep.D]) = dyckHeight w - 1 := by
  simp only [dyckHeight, List.count_append, count_U_singleton_D, count_D_singleton_D, add_zero]
  omega

@[simp]
theorem dyckHeight_append_U {w : List DyckStep} (hw : IsDyckPrefix w) :
    dyckHeight (w ++ [DyckStep.U]) = dyckHeight w + 1 := by
  have hle := count_D_le_count_U_of_isDyckPrefix hw
  simp only [dyckHeight, List.count_append, count_U_singleton_U, count_D_singleton_U, add_zero]
  omega

/-- A list of `DyckStep`s is a Dyck prefix if and only if it is a prefix of some `DyckWord`. -/
theorem isDyckPrefix_iff_exists_dyckWord {w : List DyckStep} :
    IsDyckPrefix w ↔ ∃ d : DyckWord, w <+: d.toList := by
  constructor
  · intro hw
    have hle := count_D_le_count_U_of_isDyckPrefix hw
    let h := dyckHeight w
    have hsum : w.count DyckStep.D + h = w.count DyckStep.U := by dsimp [h]; rw [dyckHeight]; omega
    refine ⟨⟨w ++ List.replicate h DyckStep.D, by simp [List.count_append, hsum], fun i ↦ by
      rcases le_or_gt i w.length with hi | hi
      · simpa [List.take_append_of_le_length hi] using hw i
      · rw [List.take_append, List.count_append, List.count_append,
          List.take_of_length_le hi.le, List.take_replicate]
        simp only [count_D_replicate_D, count_U_replicate_D, add_zero]
        have hmin : min (i - w.length) h ≤ h := min_le_right _ _; omega⟩,
      ⟨List.replicate h DyckStep.D, rfl⟩⟩
  · rintro ⟨d, hpref⟩; exact isDyckPrefix_of_prefix (isDyckPrefix_dyckWord d) hpref

/-! ### Trailing Down-Step Runs -/

/-- Length of the longest suffix of `DyckStep.D` steps in `w`. -/
def trailingDownLen (w : List DyckStep) : ℕ :=
  w.foldl (fun acc s ↦ match s with | DyckStep.U => 0 | DyckStep.D => acc + 1) 0

theorem trailingDownLen_def (w : List DyckStep) : trailingDownLen w =
    w.foldl (fun acc s ↦ match s with | DyckStep.U => 0 | DyckStep.D => acc + 1) 0 := rfl

@[simp, grind =] theorem trailingDownLen_nil : trailingDownLen [] = 0 := rfl
@[simp, grind =] theorem trailingDownLen_append_U (w : List DyckStep) :
    trailingDownLen (w ++ [DyckStep.U]) = 0 := by simp [trailingDownLen, List.foldl_append]
@[simp, grind =] theorem trailingDownLen_append_D (w : List DyckStep) :
    trailingDownLen (w ++ [DyckStep.D]) = trailingDownLen w + 1 := by
  simp [trailingDownLen, List.foldl_append]

@[simp] theorem trailingDownLen_append_replicate_D (w : List DyckStep) (k : ℕ) :
    trailingDownLen (w ++ List.replicate k DyckStep.D) = trailingDownLen w + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, trailingDownLen_append_D, ih]; omega

/-- The trailing `D`-run length is bounded by the total length of `w`. -/
theorem trailingDownLen_le_length (w : List DyckStep) : trailingDownLen w ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp | append_singleton w s ih => cases s <;> simp [ih]

/-- The trailing `D`-run length is positive if and only if the last step is `DyckStep.D`. -/
theorem trailingDownLen_pos_iff (w : List DyckStep) :
    0 < trailingDownLen w ↔ w.getLast? = some DyckStep.D := by
  induction w using List.reverseRecOn with
  | nil => simp | append_singleton w s _ => cases s <;> simp

/-- The trailing `D`-run length is zero if and only if `w` is empty or ends with `DyckStep.U`. -/
theorem trailingDownLen_eq_zero_iff (w : List DyckStep) :
    trailingDownLen w = 0 ↔ w = [] ∨ w.getLast? = some DyckStep.U := by
  induction w using List.reverseRecOn with
  | nil => simp | append_singleton w s _ => cases s <;> simp

/-- `w` has a suffix of `trailingDownLen w` consecutive `DyckStep.D` steps. -/
theorem replicate_trailingDownLen_suffix (w : List DyckStep) :
    List.replicate (trailingDownLen w) DyckStep.D <:+ w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w s ih =>
    cases s with
    | U => simp
    | D =>
      rw [trailingDownLen_append_D, List.replicate_succ']
      obtain ⟨t, ht⟩ := ih; exact ⟨t, by rw [← List.append_assoc, ht]⟩

/-- Any suffix of consecutive `DyckStep.D` steps has length at most `trailingDownLen w`. -/
theorem le_trailingDownLen_of_replicate_suffix {w : List DyckStep} {k : ℕ}
    (hk : List.replicate k DyckStep.D <:+ w) : k ≤ trailingDownLen w := by
  induction w using List.reverseRecOn generalizing k with
  | nil =>
    obtain ⟨t, ht⟩ := hk
    have hlen := congrArg List.length ht
    simp only [List.length_append, List.length_replicate, List.length_nil] at hlen; omega
  | append_singleton w s ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [List.replicate_succ'] at hk; obtain ⟨t, ht⟩ := hk; rw [← List.append_assoc] at ht
      have hlast := congrArg List.getLast? ht
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton] at hlast
      cases s with
      | U => contradiction
      | D =>
        rw [trailingDownLen_append_D]
        exact Nat.succ_le_succ (ih ⟨t, List.append_cancel_right ht⟩)

/-! ### Stanley's Odd-Return Paths and Prefixes -/

/-- Stanley's odd-return condition: every nonempty prefix returning to height `0` ends with a
maximal run of `D` steps of odd length. -/
def IsStanleyOddReturns (w : List DyckStep) : Prop :=
  ∀ j, 0 < j → j ≤ w.length →
    (w.take j).count DyckStep.U = (w.take j).count DyckStep.D →
      Odd (trailingDownLen (w.take j))

theorem isStanleyOddReturns_def (w : List DyckStep) :
    IsStanleyOddReturns w ↔
      ∀ j, 0 < j → j ≤ w.length →
        (w.take j).count DyckStep.U = (w.take j).count DyckStep.D →
          Odd (trailingDownLen (w.take j)) := Iff.rfl

/-- Decidability of `IsStanleyOddReturns`. -/
instance instDecidablePredIsStanleyOddReturns : DecidablePred IsStanleyOddReturns := fun w ↦
  decidable_of_iff
    (∀ j : Fin (w.length + 1), 0 < j.1 →
      (w.take j.1).count DyckStep.U = (w.take j.1).count DyckStep.D →
        Odd (trailingDownLen (w.take j.1)))
    ⟨fun hw j hj0 hjlen heq ↦ hw ⟨j, Nat.lt_succ_of_le hjlen⟩ hj0 heq,
      fun hw j hj0 heq ↦ hw j.1 hj0 (Nat.lt_succ_iff.mp j.2) heq⟩

@[simp] theorem isStanleyOddReturns_nil : IsStanleyOddReturns [] := fun j hj0 hjlen ↦ by
  simp only [List.length_nil] at hjlen; omega

/-- Any prefix of a list satisfying `IsStanleyOddReturns` also satisfies `IsStanleyOddReturns`. -/
theorem isStanleyOddReturns_of_prefix {u w : List DyckStep} (hw : IsStanleyOddReturns w)
    (huv : u <+: w) : IsStanleyOddReturns u := by
  obtain ⟨r, rfl⟩ := huv; intro j hj0 hjlen heq
  have hjlen' : j ≤ (u ++ r).length := by simp only [List.length_append]; omega
  rw [← List.take_append_of_le_length hjlen (l₂ := r)] at heq ⊢; exact hw j hj0 hjlen' heq

/-- A `DyckWord` is a Stanley--Dyck word if every return to the x-axis has an odd trailing `D`-run.
-/
def IsStanleyDyckWord (d : DyckWord) : Prop := IsStanleyOddReturns d.toList

theorem isStanleyDyckWord_def (d : DyckWord) :
    IsStanleyDyckWord d ↔ IsStanleyOddReturns d.toList := Iff.rfl

/-- Decidability of `IsStanleyDyckWord`. -/
instance instDecidablePredIsStanleyDyckWord : DecidablePred IsStanleyDyckWord :=
  fun d ↦ inferInstanceAs (Decidable (IsStanleyOddReturns d.toList))

@[simp] theorem isStanleyDyckWord_zero : IsStanleyDyckWord 0 := by
  change IsStanleyOddReturns ([] : List DyckStep); simp

/-- A list of `DyckStep`s is a Stanley--Dyck prefix if it is a Dyck prefix satisfying Stanley's
odd-return condition. -/
def IsStanleyDyckPrefix (w : List DyckStep) : Prop := IsDyckPrefix w ∧ IsStanleyOddReturns w

theorem isStanleyDyckPrefix_def (w : List DyckStep) :
    IsStanleyDyckPrefix w ↔ IsDyckPrefix w ∧ IsStanleyOddReturns w := Iff.rfl

/-- Decidability of `IsStanleyDyckPrefix`. -/
instance instDecidablePredIsStanleyDyckPrefix : DecidablePred IsStanleyDyckPrefix :=
  fun w ↦ inferInstanceAs (Decidable (IsDyckPrefix w ∧ IsStanleyOddReturns w))

@[simp] theorem isStanleyDyckPrefix_nil : IsStanleyDyckPrefix [] :=
  ⟨isDyckPrefix_nil, isStanleyOddReturns_nil⟩

/-- Any prefix of a Stanley--Dyck prefix is again a Stanley--Dyck prefix. -/
theorem isStanleyDyckPrefix_of_prefix {u w : List DyckStep} (hw : IsStanleyDyckPrefix w)
    (huv : u <+: w) : IsStanleyDyckPrefix u :=
  ⟨isDyckPrefix_of_prefix hw.1 huv, isStanleyOddReturns_of_prefix hw.2 huv⟩

@[simp] theorem isStanleyDyckPrefix_append_U_iff (w : List DyckStep) :
    IsStanleyDyckPrefix (w ++ [DyckStep.U]) ↔ IsStanleyDyckPrefix w := by
  refine ⟨fun hw ↦ isStanleyDyckPrefix_of_prefix hw ⟨[DyckStep.U], rfl⟩, fun hw ↦ ?_⟩
  refine ⟨(isDyckPrefix_append_U_iff w).mpr hw.1, fun j hj0 hjlen heq ↦ ?_⟩
  rcases le_or_gt j w.length with hj | hj
  · rw [List.take_append_of_le_length hj] at heq ⊢; exact hw.2 j hj0 hj heq
  · have hj_eq : j = (w ++ [DyckStep.U]).length := by
      simp only [List.length_append, List.length_singleton] at hjlen ⊢; omega
    rw [hj_eq, List.take_length, List.count_append, List.count_append] at heq
    have hle := count_D_le_count_U_of_isDyckPrefix hw.1
    simp only [count_U_singleton_U, count_D_singleton_U, add_zero] at heq; omega

@[simp] theorem isStanleyDyckPrefix_append_D_iff (w : List DyckStep) :
    IsStanleyDyckPrefix (w ++ [DyckStep.D]) ↔
      IsStanleyDyckPrefix w ∧ 1 ≤ dyckHeight w ∧
        (dyckHeight w = 1 → Even (trailingDownLen w)) := by
  constructor
  · intro hw
    have hw_pref := isStanleyDyckPrefix_of_prefix hw ⟨[DyckStep.D], rfl⟩
    have hh : 1 ≤ dyckHeight w := ((isDyckPrefix_append_D_iff w).mp hw.1).2
    refine ⟨hw_pref, hh, fun h1 ↦ ?_⟩
    have hle := count_D_le_count_U_of_isDyckPrefix hw_pref.1; rw [dyckHeight] at h1
    have heq : ((w ++ [DyckStep.D]).take (w ++ [DyckStep.D]).length).count DyckStep.U =
        ((w ++ [DyckStep.D]).take (w ++ [DyckStep.D]).length).count DyckStep.D := by
      simp only [List.take_length, List.count_append, count_U_singleton_D, count_D_singleton_D,
        add_zero]; omega
    have hret := hw.2 (w ++ [DyckStep.D]).length (by simp) le_rfl heq
    rwa [List.take_length, trailingDownLen_append_D, Nat.odd_add_one, Nat.not_odd_iff_even] at hret
  · rintro ⟨hw, hh, heven⟩
    refine ⟨(isDyckPrefix_append_D_iff w).mpr ⟨hw.1, hh⟩, fun j hj0 hjlen heq ↦ ?_⟩
    rcases le_or_gt j w.length with hj | hj
    · rw [List.take_append_of_le_length hj] at heq ⊢; exact hw.2 j hj0 hj heq
    · have hj_eq : j = (w ++ [DyckStep.D]).length := by
        simp only [List.length_append, List.length_singleton] at hjlen ⊢; omega
      rw [hj_eq, List.take_length] at heq ⊢
      have hle := count_D_le_count_U_of_isDyckPrefix hw.1
      simp only [List.count_append, count_U_singleton_D, count_D_singleton_D, add_zero] at heq
      have h1 : dyckHeight w = 1 := by rw [dyckHeight]; omega
      rw [trailingDownLen_append_D, Nat.odd_add_one, Nat.not_odd_iff_even]; exact heven h1

/-- A list of `DyckStep`s is a Stanley--Dyck prefix if and only if it is a prefix of some
Stanley--Dyck word. -/
theorem isStanleyDyckPrefix_iff_exists_prefix_isStanleyDyckWord {w : List DyckStep} :
    IsStanleyDyckPrefix w ↔ ∃ d : DyckWord, IsStanleyDyckWord d ∧ w <+: d.toList := by
  constructor
  · intro hw
    let h := dyckHeight w; let uCnt := if h % 2 = 0 then 1 else 2; let dCnt := h + uCnt
    have hu_pos : 1 ≤ uCnt := by dsimp [uCnt]; split_ifs <;> omega
    have hd_odd : Odd dCnt := by rw [Nat.odd_iff]; dsimp [dCnt, uCnt]; split_ifs <;> omega
    have hle := count_D_le_count_U_of_isDyckPrefix hw.1
    have hsum : w.count DyckStep.D + h = w.count DyckStep.U := by dsimp [h]; rw [dyckHeight]; omega
    let l : List DyckStep := w ++ List.replicate uCnt DyckStep.U ++ List.replicate dCnt DyckStep.D
    have hl_bal : l.count DyckStep.U = l.count DyckStep.D := by
      dsimp [l]
      simp only [List.count_append, count_U_replicate_U, count_U_replicate_D,
        count_D_replicate_U, count_D_replicate_D, add_zero]; omega
    have hl_pref : IsDyckPrefix l := fun i ↦ by
      dsimp [l]
      rcases le_or_gt i w.length with hi | hi
      · rw [List.append_assoc, List.take_append_of_le_length hi]; exact hw.1 i
      · rcases le_or_gt i (w.length + uCnt) with hi' | hi'
        · rw [List.take_append_of_le_length (by simp; omega), List.take_append,
            List.count_append, List.count_append, List.take_of_length_le hi.le, List.take_replicate]
          simp only [count_D_replicate_U, count_U_replicate_U, add_zero]; omega
        · rw [List.take_append, List.count_append, List.count_append,
            List.take_of_length_le (by simp; omega), List.count_append, List.count_append,
            List.take_replicate]
          simp only [count_U_replicate_U, count_D_replicate_U, count_U_replicate_D,
            count_D_replicate_D, add_zero]
          have hmin : min (i - (w ++ List.replicate uCnt DyckStep.U).length) dCnt ≤ dCnt :=
            min_le_right _ _; omega
    let d : DyckWord := ⟨l, hl_bal, hl_pref⟩
    refine ⟨d, fun j hj0 hjlen heq ↦ ?_,
      ⟨List.replicate uCnt DyckStep.U ++ List.replicate dCnt DyckStep.D,
        by simp [d, l, List.append_assoc]⟩⟩
    change j ≤ l.length at hjlen
    change (l.take j).count DyckStep.U = (l.take j).count DyckStep.D at heq
    rcases le_or_gt j w.length with hj | hj
    · rw [show l.take j = w.take j by
        dsimp [l]; rw [List.append_assoc, List.take_append_of_le_length hj]] at heq ⊢
      exact hw.2 j hj0 hj heq
    · rcases le_or_gt j (w.length + uCnt) with hj' | hj'
      · have htake : l.take j = w ++ List.replicate (j - w.length) DyckStep.U := by
          dsimp [l]; rw [List.take_append_of_le_length (by simp; omega), List.take_append,
            List.take_of_length_le hj.le, List.take_replicate, min_eq_left (by omega)]
        rw [htake, List.count_append, List.count_append] at heq
        simp only [count_U_replicate_U, count_D_replicate_U, add_zero] at heq; omega
      · have hlen_l : l.length = w.length + uCnt + dCnt := by simp [l, add_assoc]
        have htake : l.take j = w ++ List.replicate uCnt DyckStep.U ++
            List.replicate (j - (w.length + uCnt)) DyckStep.D := by
          dsimp [l]; rw [List.take_append, List.take_of_length_le (by simp; omega),
            List.take_replicate, List.length_append, List.length_replicate, min_eq_left (by omega)]
        rw [htake] at heq ⊢
        have hjeq : j - (w.length + uCnt) = dCnt := by
          simp only [List.count_append, count_U_replicate_U, count_U_replicate_D,
            count_D_replicate_U, count_D_replicate_D, add_zero] at heq; omega
        have hrep : List.replicate uCnt DyckStep.U =
            List.replicate (uCnt - 1) DyckStep.U ++ [DyckStep.U] := by
          conv_lhs => rw [show uCnt = (uCnt - 1) + 1 by omega, List.replicate_succ']
        rw [hjeq, hrep, ← List.append_assoc, trailingDownLen_append_replicate_D,
          trailingDownLen_append_U, zero_add]; exact hd_odd
  · rintro ⟨d, hd, hpref⟩
    exact ⟨isDyckPrefix_iff_exists_dyckWord.mpr ⟨d, hpref⟩, isStanleyOddReturns_of_prefix hd hpref⟩

/-! ### Three-Layer Automaton States and Finite Prefix Sets -/

/-- Layer `f` state at height `i`: `1 ≤ i`, `w` is a Stanley--Dyck prefix at height `i` ending in
`D` with `i + trailingDownLen w` even. -/
def IsStdFState (i : ℕ) (w : List DyckStep) : Prop :=
  1 ≤ i ∧ IsStanleyDyckPrefix w ∧ dyckHeight w = i ∧
    w.getLast? = some DyckStep.D ∧ Even (i + trailingDownLen w)

/-- Layer `g` state at height `i`: `w` is a Stanley--Dyck prefix at height `i` that is empty when
`i = 0` and ends in `U` when `i ≥ 1`. -/
def IsStdGState (i : ℕ) (w : List DyckStep) : Prop :=
  IsStanleyDyckPrefix w ∧ dyckHeight w = i ∧
    (if i = 0 then w = [] else w.getLast? = some DyckStep.U)

/-- Layer `h` state at height `i`: `w` is a Stanley--Dyck prefix at height `i` ending in `D` with
`i + trailingDownLen w` odd. -/
def IsStdHState (i : ℕ) (w : List DyckStep) : Prop :=
  IsStanleyDyckPrefix w ∧ dyckHeight w = i ∧
    w.getLast? = some DyckStep.D ∧ Odd (i + trailingDownLen w)

theorem isStdFState_def (i : ℕ) (w : List DyckStep) :
    IsStdFState i w ↔
      1 ≤ i ∧ IsStanleyDyckPrefix w ∧ dyckHeight w = i ∧
        w.getLast? = some DyckStep.D ∧ Even (i + trailingDownLen w) := Iff.rfl

theorem isStdGState_def (i : ℕ) (w : List DyckStep) :
    IsStdGState i w ↔
      IsStanleyDyckPrefix w ∧ dyckHeight w = i ∧
        (if i = 0 then w = [] else w.getLast? = some DyckStep.U) := Iff.rfl

theorem isStdHState_def (i : ℕ) (w : List DyckStep) :
    IsStdHState i w ↔
      IsStanleyDyckPrefix w ∧ dyckHeight w = i ∧
        w.getLast? = some DyckStep.D ∧ Odd (i + trailingDownLen w) := Iff.rfl

/-- Decidability of `IsStdFState i`. -/
instance instDecidablePredIsStdFState (i : ℕ) : DecidablePred (IsStdFState i) := fun w ↦
  decidable_of_iff
    (1 ≤ i ∧ IsStanleyDyckPrefix w ∧ dyckHeight w = i ∧
      w.getLast? = some DyckStep.D ∧ (i + trailingDownLen w) % 2 = 0)
    (by
      have hev : ∀ n : ℕ, Even n ↔ n % 2 = 0 := fun n ↦ by
        rw [← Nat.not_odd_iff_even, Nat.odd_iff]; omega
      simp [isStdFState_def, hev])

/-- Decidability of `IsStdGState i`. -/
instance instDecidablePredIsStdGState (i : ℕ) : DecidablePred (IsStdGState i) :=
  fun w ↦ inferInstanceAs (Decidable (IsStanleyDyckPrefix w ∧ dyckHeight w = i ∧
    (if i = 0 then w = [] else w.getLast? = some DyckStep.U)))

/-- Decidability of `IsStdHState i`. -/
instance instDecidablePredIsStdHState (i : ℕ) : DecidablePred (IsStdHState i) :=
  fun w ↦ inferInstanceAs (Decidable (IsStanleyDyckPrefix w ∧ dyckHeight w = i ∧
    w.getLast? = some DyckStep.D ∧ Odd (i + trailingDownLen w)))

/-- Finite set of all `List DyckStep` words of length `n`. -/
def allDyckStepLists : ℕ → Finset (List DyckStep)
  | 0 => {[]}
  | n + 1 =>
    (allDyckStepLists n).map ⟨(· ++ [DyckStep.U]), List.append_left_injective [DyckStep.U]⟩ ∪
      (allDyckStepLists n).map ⟨(· ++ [DyckStep.D]), List.append_left_injective [DyckStep.D]⟩

@[simp]
theorem mem_allDyckStepLists {n : ℕ} {w : List DyckStep} :
    w ∈ allDyckStepLists n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allDyckStepLists]
  | succ n ih =>
    simp only [allDyckStepLists, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [ih.mp hu]
    · intro hlen
      have hne : w ≠ [] := fun hw ↦ by simp [hw] at hlen
      have hdecomp := List.dropLast_append_getLast hne
      have hdlen : w.dropLast.length = n := by simp [List.length_dropLast, hlen]
      cases hlast : w.getLast hne with
      | U => left; exact ⟨w.dropLast, ih.mpr hdlen, by simpa [hlast] using hdecomp⟩
      | D => right; exact ⟨w.dropLast, ih.mpr hdlen, by simpa [hlast] using hdecomp⟩

/-- Finite set of length-`n` Stanley--Dyck prefixes in state `F_i`. -/
def stdFSet (i n : ℕ) : Finset (List DyckStep) := (allDyckStepLists n).filter (IsStdFState i)
/-- Finite set of length-`n` Stanley--Dyck prefixes in state `G_i`. -/
def stdGSet (i n : ℕ) : Finset (List DyckStep) := (allDyckStepLists n).filter (IsStdGState i)
/-- Finite set of length-`n` Stanley--Dyck prefixes in state `H_i`. -/
def stdHSet (i n : ℕ) : Finset (List DyckStep) := (allDyckStepLists n).filter (IsStdHState i)
/-- Finite set of all length-`n` Stanley--Dyck prefixes. -/
def stdPrefixSet (n : ℕ) : Finset (List DyckStep) :=
  (allDyckStepLists n).filter IsStanleyDyckPrefix

@[simp] theorem mem_stdFSet {i n : ℕ} {w : List DyckStep} :
    w ∈ stdFSet i n ↔ w.length = n ∧ IsStdFState i w := by simp [stdFSet]
@[simp] theorem mem_stdGSet {i n : ℕ} {w : List DyckStep} :
    w ∈ stdGSet i n ↔ w.length = n ∧ IsStdGState i w := by simp [stdGSet]
@[simp] theorem mem_stdHSet {i n : ℕ} {w : List DyckStep} :
    w ∈ stdHSet i n ↔ w.length = n ∧ IsStdHState i w := by simp [stdHSet]
@[simp] theorem mem_stdPrefixSet {n : ℕ} {w : List DyckStep} :
    w ∈ stdPrefixSet n ↔ w.length = n ∧ IsStanleyDyckPrefix w := by simp [stdPrefixSet]

/-- Number of length-`n` Stanley--Dyck prefixes in state `F_i`. -/
def stdFCount (i n : ℕ) : ℕ := (stdFSet i n).card
/-- Number of length-`n` Stanley--Dyck prefixes in state `G_i`. -/
def stdGCount (i n : ℕ) : ℕ := (stdGSet i n).card
/-- Number of length-`n` Stanley--Dyck prefixes in state `H_i`. -/
def stdHCount (i n : ℕ) : ℕ := (stdHSet i n).card
/-- Total number of length-`n` Stanley--Dyck prefixes. -/
def stdPrefixCount (n : ℕ) : ℕ := (stdPrefixSet n).card

theorem stdFCount_def (i n : ℕ) : stdFCount i n = (stdFSet i n).card := rfl
theorem stdGCount_def (i n : ℕ) : stdGCount i n = (stdGSet i n).card := rfl
theorem stdHCount_def (i n : ℕ) : stdHCount i n = (stdHSet i n).card := rfl
theorem stdPrefixCount_def (n : ℕ) : stdPrefixCount n = (stdPrefixSet n).card := rfl

/-! ### Vanishing, Layer Partition, and Stanley--Dyck Word Enumeration -/

private lemma card_filter_all_eq_zero {n : ℕ} (P : List DyckStep → Prop) [DecidablePred P]
    (hP : ∀ w, w.length = n → ¬P w) : ((allDyckStepLists n).filter P).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw; rw [Finset.mem_filter, mem_allDyckStepLists] at hw; exact hP w hw.1 hw.2

/-- No length-`n` prefix in state `F_i` exists when `n < i`. -/
theorem stdFCount_eq_zero_of_lt {i n : ℕ} (h : n < i) : stdFCount i n = 0 :=
  card_filter_all_eq_zero (IsStdFState i) fun w _ hf ↦ by
    have hle := dyckHeight_le_length w; have hh := hf.2.2.1; omega

/-- No length-`n` prefix in state `G_i` exists when `n < i`. -/
theorem stdGCount_eq_zero_of_lt {i n : ℕ} (h : n < i) : stdGCount i n = 0 :=
  card_filter_all_eq_zero (IsStdGState i) fun w _ hg ↦ by
    have hle := dyckHeight_le_length w; have hh := hg.2.1; omega

/-- No length-`n` prefix in state `H_i` exists when `n < i`. -/
theorem stdHCount_eq_zero_of_lt {i n : ℕ} (h : n < i) : stdHCount i n = 0 :=
  card_filter_all_eq_zero (IsStdHState i) fun w _ hh ↦ by
    have hle := dyckHeight_le_length w; have hh' := hh.2.1; omega

private lemma isStdGState_zero_iff (w : List DyckStep) : IsStdGState 0 w ↔ w = [] :=
  ⟨fun hw ↦ by simpa using hw.2.2, fun hw ↦ by subst hw; simp [isStdGState_def]⟩

private lemma isStdFState_disj_isStdGState {i j : ℕ} {w : List DyckStep}
    (hf : IsStdFState i w) (hg : IsStdGState j w) : False := by
  have hlast := hf.2.2.2.1; have hg' := hg.2.2
  split_ifs at hg' with hj <;> [subst hg'; rw [hg'] at hlast] <;> simp_all

private lemma isStdHState_disj_isStdGState {i j : ℕ} {w : List DyckStep}
    (hh : IsStdHState i w) (hg : IsStdGState j w) : False := by
  have hlast := hh.2.2.1; have hg' := hg.2.2
  split_ifs at hg' with hj <;> [subst hg'; rw [hg'] at hlast] <;> simp_all

private lemma isStdFState_disj_isStdHState {i j : ℕ} {w : List DyckStep}
    (hf : IsStdFState i w) (hh : IsStdHState j w) : False := by
  have hij : i = j := hf.2.2.1.symm.trans hh.2.1; subst hij
  exact (Nat.not_odd_iff_even.mpr hf.2.2.2.2) hh.2.2.2

private lemma isStanleyDyckPrefix_height_zero_odd {w : List DyckStep}
    (hw : IsStanleyDyckPrefix w) (hh : dyckHeight w = 0) (hne : w ≠ []) :
    Odd (trailingDownLen w) := by
  have hle := count_D_le_count_U_of_isDyckPrefix hw.1; rw [dyckHeight] at hh
  simpa using hw.2 w.length (List.length_pos_of_ne_nil hne) le_rfl (by simpa using (by omega :
    w.count DyckStep.U = w.count DyckStep.D))

private lemma isStanleyDyckPrefix_append_U_height_pos {w : List DyckStep}
    (hw : IsStanleyDyckPrefix w) (hlast : w.getLast? = some DyckStep.U) :
    1 ≤ dyckHeight w := by
  have hdecomp := List.dropLast_append_getLast? DyckStep.U hlast
  have hpref : IsDyckPrefix w.dropLast := isDyckPrefix_of_prefix hw.1 ⟨[DyckStep.U], hdecomp⟩
  rw [← hdecomp, dyckHeight_append_U hpref]; omega

/-- Every length-`n` Stanley--Dyck prefix belongs uniquely to one of the three layers `F_{i+1}`,
`G_i`, or `H_i` for `i ≤ n`. -/
theorem stdPrefixCount_eq_sum (n : ℕ) :
    stdPrefixCount n =
      ∑ i ∈ Finset.range (n + 1), (stdFCount (i + 1) n + stdGCount i n + stdHCount i n) := by
  let layerSet (i : ℕ) : Finset (List DyckStep) :=
    stdFSet (i + 1) n ∪ stdGSet i n ∪ stdHSet i n
  have hpart : stdPrefixSet n = (Finset.range (n + 1)).biUnion layerSet := by
    ext w
    simp only [mem_stdPrefixSet, Finset.mem_biUnion, Finset.mem_range, layerSet,
      Finset.mem_union, mem_stdFSet, mem_stdGSet, mem_stdHSet]
    constructor
    · rintro ⟨hlen, hw⟩
      have hbd : dyckHeight w < n + 1 := Nat.lt_succ_of_le (hlen ▸ dyckHeight_le_length w)
      by_cases hnil : w = []
      · subst hnil; exact ⟨0, Nat.zero_lt_succ n, Or.inl (Or.inr ⟨hlen, by simp [isStdGState_def]⟩)⟩
      · rcases getLast?_dichotomy hnil with hget | hget
        · have hh : dyckHeight w ≠ 0 := by
            have hpos := isStanleyDyckPrefix_append_U_height_pos hw hget; omega
          exact ⟨dyckHeight w, hbd, Or.inl (Or.inr ⟨hlen, hw, rfl, by simp [hh, hget]⟩)⟩
        · by_cases h0 : dyckHeight w = 0
          · refine ⟨0, Nat.zero_lt_succ n, Or.inr ⟨hlen, hw, h0, hget, ?_⟩⟩
            rw [zero_add]; exact isStanleyDyckPrefix_height_zero_odd hw h0 hnil
          · rcases Nat.even_or_odd (dyckHeight w + trailingDownLen w) with hev | hodd
            · refine ⟨dyckHeight w - 1, by omega, Or.inl (Or.inl ⟨hlen, by omega, hw, by omega,
                hget, ?_⟩)⟩
              rwa [Nat.sub_add_cancel (by omega)]
            · exact ⟨dyckHeight w, hbd, Or.inr ⟨hlen, hw, rfl, hget, hodd⟩⟩
    · rintro ⟨i, _, (⟨hlen, hf⟩ | ⟨hlen, hg⟩) | ⟨hlen, hh⟩⟩
      · exact ⟨hlen, hf.2.1⟩
      · exact ⟨hlen, hg.1⟩
      · exact ⟨hlen, hh.1⟩
  have hdisj_FG : ∀ i, Disjoint (stdFSet (i + 1) n) (stdGSet i n) := fun i ↦
    Finset.disjoint_left.mpr fun w hf hg ↦
      isStdFState_disj_isStdGState (mem_stdFSet.mp hf).2 (mem_stdGSet.mp hg).2
  have hdisj_FGH : ∀ i, Disjoint (stdFSet (i + 1) n ∪ stdGSet i n) (stdHSet i n) := fun i ↦
    Finset.disjoint_left.mpr fun w hfg hh ↦ by
      rcases Finset.mem_union.mp hfg with hf | hg
      · exact isStdFState_disj_isStdHState (mem_stdFSet.mp hf).2 (mem_stdHSet.mp hh).2
      · exact isStdHState_disj_isStdGState (mem_stdHSet.mp hh).2 (mem_stdGSet.mp hg).2
  have hdisj_range : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint layerSet := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro w hwi hwj
    simp only [layerSet, Finset.mem_union, mem_stdFSet, mem_stdGSet, mem_stdHSet] at hwi hwj
    rcases hwi with (⟨_, hf⟩ | ⟨_, hg⟩) | ⟨_, hh⟩ <;>
      rcases hwj with (⟨_, hf'⟩ | ⟨_, hg'⟩) | ⟨_, hh'⟩
    · have h1 := hf.2.2.1; have h2 := hf'.2.2.1; omega
    · exact isStdFState_disj_isStdGState hf hg'
    · exact isStdFState_disj_isStdHState hf hh'
    · exact isStdFState_disj_isStdGState hf' hg
    · have h1 := hg.2.1; have h2 := hg'.2.1; omega
    · exact isStdHState_disj_isStdGState hh' hg
    · exact isStdFState_disj_isStdHState hf' hh
    · exact isStdHState_disj_isStdGState hh hg'
    · have h1 := hh.2.1; have h2 := hh'.2.1; omega
  rw [stdPrefixCount, hpart, Finset.card_biUnion hdisj_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  dsimp [layerSet]
  rw [Finset.card_union_of_disjoint (hdisj_FGH i), Finset.card_union_of_disjoint (hdisj_FG i)]; rfl

/-- Fintype instance for `DyckWord`s of fixed length `n`. -/
instance instFintypeDyckWordLengthEq (n : ℕ) : Fintype { d : DyckWord // d.toList.length = n } :=
  Fintype.ofEquiv
    { w : List DyckStep //
      w ∈ (allDyckStepLists n).filter
        (fun w ↦ IsDyckPrefix w ∧ w.count DyckStep.U = w.count DyckStep.D) }
    { toFun := fun w ↦ ⟨⟨w.1, (Finset.mem_filter.mp w.2).2.2, (Finset.mem_filter.mp w.2).2.1⟩,
        mem_allDyckStepLists.mp (Finset.mem_filter.mp w.2).1⟩
      invFun := fun d ↦ ⟨d.1.toList, by
        simp only [Finset.mem_filter, mem_allDyckStepLists]
        exact ⟨d.2, d.1.count_D_le_count_U, d.1.count_U_eq_count_D⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }

/-- Fintype instance for nonempty Stanley--Dyck words of fixed length `n`. -/
instance instFintypeStanleyDyckWordLengthNeZero (n : ℕ) :
    Fintype { d : DyckWord // IsStanleyDyckWord d ∧ d.toList.length = n ∧ d ≠ 0 } :=
  Fintype.ofEquiv { x : { d : DyckWord // d.toList.length = n } // IsStanleyDyckWord x.1 ∧ x.1 ≠ 0 }
    { toFun := fun x ↦ ⟨x.1.1, x.2.1, x.1.2, x.2.2⟩
      invFun := fun d ↦ ⟨⟨d.1, d.2.2.1⟩, d.2.1, d.2.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Fintype instance for Stanley--Dyck words of fixed length `n`. -/
instance instFintypeStanleyDyckWordLength (n : ℕ) :
    Fintype { d : DyckWord // IsStanleyDyckWord d ∧ d.toList.length = n } :=
  Fintype.ofEquiv { x : { d : DyckWord // d.toList.length = n } // IsStanleyDyckWord x.1 }
    { toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, invFun := fun d ↦ ⟨⟨d.1, d.2.2⟩, d.2.1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Nonempty Stanley--Dyck words of length `n` are in bijection with `stdHSet 0 n`. -/
theorem card_nonempty_stanleyDyckWord_eq_stdHCount (n : ℕ) :
    Fintype.card { d : DyckWord // IsStanleyDyckWord d ∧ d.toList.length = n ∧ d ≠ 0 } =
      stdHCount 0 n := by
  rw [stdHCount, ← Fintype.card_coe (stdHSet 0 n)]
  refine Fintype.card_congr
    { toFun := fun d ↦ ⟨d.1.toList, by
        rw [mem_stdHSet, isStdHState_def]
        have hne : d.1.toList ≠ [] := DyckWord.toList_ne_nil.mpr d.2.2.2
        have hget : d.1.toList.getLast? = some DyckStep.D := by
          rw [List.getLast?_eq_some_getLast hne, DyckWord.getLast_eq_D d.1 hne]
        have hodd : Odd (0 + trailingDownLen d.1.toList) := by
          rw [zero_add]; exact isStanleyDyckPrefix_height_zero_odd
            ⟨isDyckPrefix_dyckWord d.1, d.2.1⟩ (dyckHeight_dyckWord d.1) hne
        exact ⟨d.2.2.1, ⟨isDyckPrefix_dyckWord d.1, d.2.1⟩, dyckHeight_dyckWord d.1, hget, hodd⟩⟩
      invFun := fun w ↦
        let hw := mem_stdHSet.mp w.2
        have hh : dyckHeight w.1 = 0 := hw.2.2.1
        have hle := count_D_le_count_U_of_isDyckPrefix hw.2.1.1
        let d : DyckWord := ⟨w.1, by rw [dyckHeight] at hh; omega, hw.2.1.1⟩
        have hne : d ≠ 0 := fun hd0 ↦ by
          have hnil : w.1 = [] := congrArg DyckWord.toList hd0
          have hlast := hw.2.2.2.1; rw [hnil] at hlast; simp at hlast
        ⟨d, hw.2.1.2, hw.1, hne⟩
      left_inv := fun ⟨⟨_, _, _⟩, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-! ### Exact State-Count Recurrences and Length-8 Evaluation -/

private lemma card_filter_allDyckStepLists_succ (P : List DyckStep → Prop) [DecidablePred P]
    (n : ℕ) :
    ((allDyckStepLists (n + 1)).filter P).card =
      ((allDyckStepLists n).filter (fun w ↦ P (w ++ [DyckStep.U]))).card +
        ((allDyckStepLists n).filter (fun w ↦ P (w ++ [DyckStep.D]))).card := by
  let fU : List DyckStep ↪ List DyckStep :=
    ⟨(· ++ [DyckStep.U]), List.append_left_injective [DyckStep.U]⟩
  let fD : List DyckStep ↪ List DyckStep :=
    ⟨(· ++ [DyckStep.D]), List.append_left_injective [DyckStep.D]⟩
  have hdisj : Disjoint ((allDyckStepLists n).map fU) ((allDyckStepLists n).map fD) := by
    rw [Finset.disjoint_left]
    intro x hxU hxD; rw [Finset.mem_map] at hxU hxD
    obtain ⟨u, _, rfl⟩ := hxU; obtain ⟨v, _, heq⟩ := hxD
    have hlast := congrArg List.getLast? heq; dsimp [fU, fD] at hlast; simp at hlast
  change (((allDyckStepLists n).map fU ∪ (allDyckStepLists n).map fD).filter P).card =
    ((allDyckStepLists n).filter (fun w ↦ P (fU w))).card +
      ((allDyckStepLists n).filter (fun w ↦ P (fD w))).card
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]; rfl

private lemma card_filter_disj_or {α : Type*} (s : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ x ∈ s, ¬(P x ∧ Q x)) :
    (s.filter (fun x ↦ P x ∨ Q x)).card = (s.filter P).card + (s.filter Q).card := by
  classical
  have hdisj : Disjoint (s.filter P) (s.filter Q) := Finset.disjoint_left.mpr fun x hxP hxQ ↦
    hPQ x (Finset.mem_filter.mp hxP).1 ⟨(Finset.mem_filter.mp hxP).2, (Finset.mem_filter.mp hxQ).2⟩
  rw [Finset.filter_or, Finset.card_union_of_disjoint hdisj]

private lemma isStdFState_append_D_iff {i : ℕ} (hi : 1 ≤ i) (w : List DyckStep) :
    IsStdFState i (w ++ [DyckStep.D]) ↔
      IsStdFState (i + 1) w ∨ (Odd i ∧ IsStdGState (i + 1) w) := by
  constructor
  · intro hw
    have hpre := (isStanleyDyckPrefix_append_D_iff w).mp hw.2.1
    have hh : dyckHeight w = i + 1 := by
      have h1 := hw.2.2.1; rw [dyckHeight_append_D] at h1; omega
    have hev : Even ((i + 1) + trailingDownLen w) := by
      have h2 := hw.2.2.2.2; rw [trailingDownLen_append_D] at h2
      simpa [add_assoc, add_left_comm, add_comm] using h2
    have hne : w ≠ [] := fun hnil ↦ by simp [hnil] at hh
    rcases getLast?_dichotomy hne with hget | hget
    · have htd := (trailingDownLen_eq_zero_iff w).mpr (Or.inr hget)
      rw [htd, add_zero, ← Nat.not_odd_iff_even, Nat.odd_add_one, not_not] at hev
      exact Or.inr ⟨hev, hpre.1, hh, by simp [hget]⟩
    · exact Or.inl ⟨by omega, hpre.1, hh, hget, hev⟩
  · rintro (hf | ⟨hodd, hg⟩)
    · have hh := hf.2.2.1
      refine ⟨hi, (isStanleyDyckPrefix_append_D_iff w).mpr ⟨hf.2.1, by omega, fun h1 ↦ by omega⟩,
        by simp [hh], by simp, ?_⟩
      rw [trailingDownLen_append_D]; simpa [add_assoc, add_left_comm, add_comm] using hf.2.2.2.2
    · have hh := hg.2.1; have hget : w.getLast? = some DyckStep.U := by simpa using hg.2.2
      have htd := (trailingDownLen_eq_zero_iff w).mpr (Or.inr hget)
      refine ⟨hi, (isStanleyDyckPrefix_append_D_iff w).mpr ⟨hg.1, by omega, fun h1 ↦ by omega⟩,
        by simp [hh], by simp, ?_⟩
      rw [trailingDownLen_append_D, htd, zero_add]; exact hodd.add_odd odd_one

private lemma isStdHState_append_D_iff (i : ℕ) (w : List DyckStep) :
    IsStdHState i (w ++ [DyckStep.D]) ↔
      IsStdHState (i + 1) w ∨ (Even i ∧ IsStdGState (i + 1) w) := by
  constructor
  · intro hw
    have hpre := (isStanleyDyckPrefix_append_D_iff w).mp hw.1
    have hh : dyckHeight w = i + 1 := by
      have h1 := hw.2.1; rw [dyckHeight_append_D] at h1; omega
    have hodd : Odd ((i + 1) + trailingDownLen w) := by
      have h2 := hw.2.2.2; rw [trailingDownLen_append_D] at h2
      simpa [add_assoc, add_left_comm, add_comm] using h2
    have hne : w ≠ [] := fun hnil ↦ by simp [hnil] at hh
    rcases getLast?_dichotomy hne with hget | hget
    · have htd := (trailingDownLen_eq_zero_iff w).mpr (Or.inr hget)
      rw [htd, add_zero, Nat.odd_add_one, Nat.not_odd_iff_even] at hodd
      exact Or.inr ⟨hodd, hpre.1, hh, by simp [hget]⟩
    · exact Or.inl ⟨hpre.1, hh, hget, hodd⟩
  · rintro (hh_st | ⟨hev, hg⟩)
    · have hh := hh_st.2.1; have hodd := hh_st.2.2.2
      have hev1 : dyckHeight w = 1 → Even (trailingDownLen w) := fun h1 ↦ by
        have hi0 : i = 0 := by omega
        subst hi0; rw [zero_add, add_comm, Nat.odd_add_one, Nat.not_odd_iff_even] at hodd
        exact hodd
      refine ⟨(isStanleyDyckPrefix_append_D_iff w).mpr ⟨hh_st.1, by omega, hev1⟩,
        by simp [hh], by simp, ?_⟩
      rw [trailingDownLen_append_D]; simpa [add_assoc, add_left_comm, add_comm] using hodd
    · have hh := hg.2.1; have hget : w.getLast? = some DyckStep.U := by simpa using hg.2.2
      have htd := (trailingDownLen_eq_zero_iff w).mpr (Or.inr hget)
      have hev1 : dyckHeight w = 1 → Even (trailingDownLen w) := fun h1 ↦ by
        rw [htd]; exact Nat.even_iff.mpr rfl
      refine ⟨(isStanleyDyckPrefix_append_D_iff w).mpr ⟨hg.1, by omega, hev1⟩,
        by simp [hh], by simp, ?_⟩
      rw [trailingDownLen_append_D, htd, zero_add]; simpa [add_comm, Nat.odd_add_one] using hev

private lemma isStdGState_one_append_U_iff (w : List DyckStep) :
    IsStdGState 1 (w ++ [DyckStep.U]) ↔ IsStdGState 0 w ∨ IsStdHState 0 w := by
  constructor
  · intro hg
    have hpre := (isStanleyDyckPrefix_append_U_iff w).mp hg.1
    have hh : dyckHeight w = 0 := by
      have h1 := hg.2.1; rw [dyckHeight_append_U hpre.1] at h1; omega
    by_cases hnil : w = []
    · exact Or.inl ((isStdGState_zero_iff w).mpr hnil)
    · rcases getLast?_dichotomy hnil with hget | hget
      · have hpos := isStanleyDyckPrefix_append_U_height_pos hpre hget; omega
      · exact Or.inr ⟨hpre, hh, hget, by
          rw [zero_add]; exact isStanleyDyckPrefix_height_zero_odd hpre hh hnil⟩
  · rintro (hg0 | hh0)
    · have hnil := (isStdGState_zero_iff w).mp hg0; subst hnil
      refine ⟨(isStanleyDyckPrefix_append_U_iff []).mpr isStanleyDyckPrefix_nil, ?_, by simp⟩
      rw [dyckHeight_append_U isDyckPrefix_nil, dyckHeight_nil]
    · refine ⟨(isStanleyDyckPrefix_append_U_iff w).mpr hh0.1, ?_, by simp⟩
      rw [dyckHeight_append_U hh0.1.1, hh0.2.1]

private lemma isStdGState_succ_succ_append_U_iff {i : ℕ} (hi : 1 ≤ i) (w : List DyckStep) :
    IsStdGState (i + 1) (w ++ [DyckStep.U]) ↔
      IsStdFState i w ∨ IsStdGState i w ∨ IsStdHState i w := by
  constructor
  · intro hg
    have hpre := (isStanleyDyckPrefix_append_U_iff w).mp hg.1
    have hh : dyckHeight w = i := by
      have h1 := hg.2.1; rw [dyckHeight_append_U hpre.1] at h1; omega
    have hne : w ≠ [] := fun hnil ↦ by simp [hnil] at hh; omega
    rcases getLast?_dichotomy hne with hget | hget
    · exact Or.inr (Or.inl ⟨hpre, hh, by simp [show i ≠ 0 by omega, hget]⟩)
    · rcases Nat.even_or_odd (i + trailingDownLen w) with hev | hodd
      · exact Or.inl ⟨hi, hpre, hh, hget, hev⟩
      · exact Or.inr (Or.inr ⟨hpre, hh, hget, hodd⟩)
  · rintro (hf | hg | hh_st)
    · refine ⟨(isStanleyDyckPrefix_append_U_iff w).mpr hf.2.1, ?_, by simp⟩
      rw [dyckHeight_append_U hf.2.1.1, hf.2.2.1]
    · refine ⟨(isStanleyDyckPrefix_append_U_iff w).mpr hg.1, ?_, by simp⟩
      rw [dyckHeight_append_U hg.1.1, hg.2.1]
    · refine ⟨(isStanleyDyckPrefix_append_U_iff w).mpr hh_st.1, ?_, by simp⟩
      rw [dyckHeight_append_U hh_st.1.1, hh_st.2.1]

private lemma card_filter_all_succ_of_U_empty (P : List DyckStep → Prop) [DecidablePred P]
    (n : ℕ) (hU : ∀ w, ¬P (w ++ [DyckStep.U])) :
    ((allDyckStepLists (n + 1)).filter P).card =
      ((allDyckStepLists n).filter (fun w ↦ P (w ++ [DyckStep.D]))).card := by
  rw [card_filter_allDyckStepLists_succ, card_filter_all_eq_zero _ fun w _ ↦ hU w, zero_add]

private lemma card_filter_all_succ_of_D_empty (P : List DyckStep → Prop) [DecidablePred P]
    (n : ℕ) (hD : ∀ w, ¬P (w ++ [DyckStep.D])) :
    ((allDyckStepLists (n + 1)).filter P).card =
      ((allDyckStepLists n).filter (fun w ↦ P (w ++ [DyckStep.U]))).card := by
  rw [card_filter_allDyckStepLists_succ, card_filter_all_eq_zero _ fun w _ ↦ hD w, add_zero]

/-- For `i ≥ 1`, `stdFCount i (n + 1) = stdFCount (i + 1) n + [i odd] stdGCount (i + 1) n`. -/
theorem stdFCount_succ {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    stdFCount i (n + 1) = stdFCount (i + 1) n + if Odd i then stdGCount (i + 1) n else 0 := by
  rw [stdFCount, stdFSet, card_filter_all_succ_of_U_empty _ n fun w hf ↦ by
    have hget := hf.2.2.2.1; simp at hget]
  have hD : ((allDyckStepLists n).filter (fun w ↦ IsStdFState i (w ++ [DyckStep.D]))).card =
      ((allDyckStepLists n).filter
        (fun w ↦ IsStdFState (i + 1) w ∨ (Odd i ∧ IsStdGState (i + 1) w))).card := by
    congr 1; ext w; simp [isStdFState_append_D_iff hi]
  rw [hD, card_filter_disj_or]
  · simp only [stdFCount, stdFSet, stdGCount, stdGSet]; by_cases hodd : Odd i <;> simp [hodd]
  · intro w _ ⟨hf, _, hg⟩; exact isStdFState_disj_isStdGState hf hg

/-- For all `i`, `stdHCount i (n + 1) = stdHCount (i + 1) n + [i even] stdGCount (i + 1) n`. -/
theorem stdHCount_succ (i n : ℕ) :
    stdHCount i (n + 1) = stdHCount (i + 1) n + if Even i then stdGCount (i + 1) n else 0 := by
  rw [stdHCount, stdHSet, card_filter_all_succ_of_U_empty _ n fun w hh ↦ by
    have hget := hh.2.2.1; simp at hget]
  have hD : ((allDyckStepLists n).filter (fun w ↦ IsStdHState i (w ++ [DyckStep.D]))).card =
      ((allDyckStepLists n).filter
        (fun w ↦ IsStdHState (i + 1) w ∨ (Even i ∧ IsStdGState (i + 1) w))).card := by
    congr 1; ext w; simp [isStdHState_append_D_iff]
  rw [hD, card_filter_disj_or]
  · simp only [stdHCount, stdHSet, stdGCount, stdGSet]; by_cases hev : Even i <;> simp [hev]
  · intro w _ ⟨hh_st, _, hg⟩; exact isStdHState_disj_isStdGState hh_st hg

/-- At height `0`, `stdGCount 0 n = 1` when `n = 0` and `0` otherwise. -/
theorem stdGCount_zero (n : ℕ) : stdGCount 0 n = if n = 0 then 1 else 0 := by
  rw [stdGCount, stdGSet]
  have hset : (allDyckStepLists n).filter (IsStdGState 0) = if n = 0 then {[]} else ∅ := by
    split_ifs with hn
    · subst hn; ext w; simp [allDyckStepLists, isStdGState_zero_iff]
    · ext w; simp only [Finset.mem_filter, mem_allDyckStepLists, Finset.notMem_empty,
        iff_false, not_and]
      intro hlen hg; rw [isStdGState_zero_iff] at hg; subst hg; exact hn hlen.symm
  rw [hset]; split_ifs <;> simp

/-- At height `1`, `stdGCount 1 (n + 1) = (if n = 0 then 1 else 0) + stdHCount 0 n`. -/
theorem stdGCount_one_succ (n : ℕ) :
    stdGCount 1 (n + 1) = (if n = 0 then 1 else 0) + stdHCount 0 n := by
  rw [stdGCount, stdGSet, card_filter_all_succ_of_D_empty _ n fun w hg ↦ by
    have h := hg.2.2; simp at h]
  have hU : ((allDyckStepLists n).filter (fun w ↦ IsStdGState 1 (w ++ [DyckStep.U]))).card =
      ((allDyckStepLists n).filter (fun w ↦ IsStdGState 0 w ∨ IsStdHState 0 w)).card := by
    congr 1; ext w; simp [isStdGState_one_append_U_iff]
  rw [hU, card_filter_disj_or]
  · change stdGCount 0 n + stdHCount 0 n = _; rw [stdGCount_zero]
  · intro w _ ⟨hg0, hh0⟩; exact isStdHState_disj_isStdGState hh0 hg0

/-- For `i ≥ 1`, `stdGCount (i + 1) (n + 1) = stdFCount i n + stdGCount i n + stdHCount i n`. -/
theorem stdGCount_succ_succ {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    stdGCount (i + 1) (n + 1) = stdFCount i n + stdGCount i n + stdHCount i n := by
  rw [stdGCount, stdGSet, card_filter_all_succ_of_D_empty _ n fun w hg ↦ by
    have h := hg.2.2; simp at h]
  have hU : ((allDyckStepLists n).filter (fun w ↦ IsStdGState (i + 1) (w ++ [DyckStep.U]))).card =
      ((allDyckStepLists n).filter
        (fun w ↦ IsStdFState i w ∨ (IsStdGState i w ∨ IsStdHState i w))).card := by
    congr 1; ext w; simp [isStdGState_succ_succ_append_U_iff hi]
  rw [hU, card_filter_disj_or, card_filter_disj_or]
  · rw [← add_assoc]; rfl
  · intro w _ ⟨hg, hh_st⟩; exact isStdHState_disj_isStdGState hh_st hg
  · intro w _ ⟨hf, hgh⟩
    rcases hgh with hg | hh_st
    · exact isStdFState_disj_isStdGState hf hg
    · exact isStdFState_disj_isStdHState hf hh_st

/-- There are no length-`0` prefixes in state `F_i`. -/
@[simp] theorem stdFCount_zero_right (i : ℕ) : stdFCount i 0 = 0 :=
  card_filter_all_eq_zero _ fun w hlen hf ↦ by
    have hnil := List.eq_nil_of_length_eq_zero hlen
    have hget := hf.2.2.2.1; rw [hnil] at hget; simp at hget

/-- There are no length-`0` prefixes in state `H_i`. -/
@[simp] theorem stdHCount_zero_right (i : ℕ) : stdHCount i 0 = 0 :=
  card_filter_all_eq_zero _ fun w hlen hh ↦ by
    have hnil := List.eq_nil_of_length_eq_zero hlen
    have hget := hh.2.2.1; rw [hnil] at hget; simp at hget

private lemma stdFCount_self (n : ℕ) : stdFCount n n = 0 := by
  cases n with
  | zero => exact stdFCount_zero_right 0
  | succ m =>
    rw [stdFCount_succ (Nat.succ_pos m) m, stdFCount_eq_zero_of_lt (i := m + 2) (n := m)
      (by omega), stdGCount_eq_zero_of_lt (i := m + 2) (n := m) (by omega), zero_add]
    split_ifs <;> rfl

private lemma stdHCount_self (n : ℕ) : stdHCount n n = 0 := by
  cases n with
  | zero => exact stdHCount_zero_right 0
  | succ m =>
    rw [stdHCount_succ (m + 1) m, stdHCount_eq_zero_of_lt (i := m + 2) (n := m) (by omega),
      stdGCount_eq_zero_of_lt (i := m + 2) (n := m) (by omega), zero_add]
    split_ifs <;> rfl

/-- There are exactly 5 Stanley--Dyck words of length 8. -/
theorem card_stanleyDyckWord_length_8_eq_5 :
    Fintype.card { d : DyckWord // IsStanleyDyckWord d ∧ d.toList.length = 8 } = 5 := by
  have hcard :
      Fintype.card { d : DyckWord // IsStanleyDyckWord d ∧ d.toList.length = 8 } =
        Fintype.card { d : DyckWord // IsStanleyDyckWord d ∧ d.toList.length = 8 ∧ d ≠ 0 } :=
    Fintype.card_congr
      { toFun := fun d ↦ ⟨d.1, d.2.1, d.2.2, fun hd0 ↦ by
          have hlen := congrArg (fun x : DyckWord ↦ x.toList.length) hd0; simp [d.2.2] at hlen⟩
        invFun := fun d ↦ ⟨d.1, d.2.1, d.2.2.1⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard, card_nonempty_stanleyDyckWord_eq_stdHCount 8]
  have hh00 := stdHCount_zero_right 0
  have hg11 : stdGCount 1 1 = 1 := by rw [stdGCount_one_succ, hh00]; simp
  have hh11 := stdHCount_self 1; have hf11 := stdFCount_self 1
  have hh02 : stdHCount 0 2 = 1 := by rw [stdHCount_succ 0 1, hh11, hg11]; simp
  have hg22 : stdGCount 2 2 = 1 := by rw [stdGCount_succ_succ le_rfl 1, hf11, hg11, hh11]
  have hf13 : stdFCount 1 3 = 1 := by
    rw [stdFCount_succ le_rfl 2, stdFCount_self 2, hg22]; simp [show Odd 1 by decide]
  have hh13 : stdHCount 1 3 = 0 := by
    rw [stdHCount_succ 1 2, stdHCount_self 2]; simp [show ¬Even 1 by decide]
  have hg13 : stdGCount 1 3 = 1 := by rw [stdGCount_one_succ, hh02]; simp
  have hg33 : stdGCount 3 3 = 1 := by
    rw [stdGCount_succ_succ (by omega : 1 ≤ 2) 2, stdFCount_self 2, hg22, stdHCount_self 2]
  have hh04 : stdHCount 0 4 = 1 := by rw [stdHCount_succ 0 3, hh13, hg13]; simp
  have hf24 : stdFCount 2 4 = 0 := by
    rw [stdFCount_succ (by omega : 1 ≤ 2) 3, stdFCount_self 3]; simp [show ¬Odd 2 by decide]
  have hg24 : stdGCount 2 4 = 2 := by rw [stdGCount_succ_succ le_rfl 3, hf13, hg13, hh13]
  have hh24 : stdHCount 2 4 = 1 := by
    rw [stdHCount_succ 2 3, stdHCount_self 3, hg33]; simp [show Even 2 by decide]
  have hg15 : stdGCount 1 5 = 1 := by rw [stdGCount_one_succ, hh04]; simp
  have hh15 : stdHCount 1 5 = 1 := by rw [stdHCount_succ 1 4, hh24]; simp [show ¬Even 1 by decide]
  have hg35 : stdGCount 3 5 = 3 := by
    rw [stdGCount_succ_succ (by omega : 1 ≤ 2) 4, hf24, hg24, hh24]
  have hh35 : stdHCount 3 5 = 0 := by
    rw [stdHCount_succ 3 4, stdHCount_self 4]; simp [show ¬Even 3 by decide]
  have hh06 : stdHCount 0 6 = 2 := by rw [stdHCount_succ 0 5, hh15, hg15]; simp
  have hh26 : stdHCount 2 6 = 3 := by
    rw [stdHCount_succ 2 5, hh35, hg35]; simp [show Even 2 by decide]
  have hg17 : stdGCount 1 7 = 2 := by rw [stdGCount_one_succ, hh06]; simp
  have hh17 : stdHCount 1 7 = 3 := by rw [stdHCount_succ 1 6, hh26]; simp [show ¬Even 1 by decide]
  rw [stdHCount_succ 0 7, hh17, hg17]; simp

end Combinatorics

end Papers.arxiv_2402_01429
