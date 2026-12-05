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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2410_22548.Examples
public import Papers.arxiv_2410_22548.Termination

/-!
# Topswops Sortables, Valid Tuples, and the Increasing-Tuple Lower Bound

This module formalizes Section 7 ("Concluding discussions", Questions 2 and 3, `main.tex`,
lines 950--970) of Jonathan Parlett, *Fixed Point Homing Shuffles* (`arXiv:2410.22548`, DMTCS
vol. 27:1, 2025, DOI `10.46298/dmtcs.14653`; offline staged source lacks `arxiv_metadata.json`
and a `vN` suffix) in Lean under standard Lean axioms.

## Main declarations

- `IsValidTopswopsTuple`, `isValidTopswopsTuple_iff`, `isValidTopswopsTuple_nil`,
  `isValidTopswopsTuple_singleton`, `isValidTopswopsTuple_cons`,
  `isValidTopswopsTuple_append_singleton`, `isValidTopswopsTuple_iterate_eq_one`,
  `isValidTopswopsTuple_homingSorts`: valid prefix-reversal tuples `ks : List (Fin n)` and their
  reduction under `topswopsShuffle`.
- `homingSorts_topswopsShuffle_iff_exists_tuple_le_terminationNumber`,
  `homingSorts_topswopsShuffle_iff_exists_tuple`: repaired valid-tuple characterizations of
  topswops sortables (`m ≤ terminationNumber topswopsShuffle < 2 ^ (n - 1)`).
- `topswopsSixTuple`, `permTopswopsSix`, `permTopswopsSix_eq_prod`, `permTopswopsSix_oneLineList`,
  `topswopsSixTuple_valid`, `permTopswopsSix_trajectory`, `permTopswopsSix_homingSorts`,
  `permTopswopsSix_not_terminates_five`, `permTopswopsSix_no_short_tuple`: `S_5` counterexample
  (`r_2 r_3 r_4 r_2 r_5 r_4 = (4, 1, 3, 5, 2)`) refuting the `m ≤ n` bound claimed in Question 2.
- `isValidTopswopsTuple_of_sortedLT`, `homingSorts_of_sortedLT`, `increasingTuplePerm`,
  `increasingTuplePerm_homingSorts`, `increasingTuplePerm_injOn`, `topswopsSortables`,
  `mem_topswopsSortables`, `card_topswopsSortables_ge`, `natCard_topswopsSortables_ge`,
  `permTopswopsSix_not_mem_image_increasingTuplePerm`, `card_topswopsSortables_five_gt`,
  `natCard_topswopsSortables_five_gt`, `topswopsShuffle_terminationNumber_lt`: strictly increasing
  tuples yielding at least `2 ^ (n - 1)` distinct topswops sortables (strict for `n = 5`), and the
  universal bound `terminationNumber topswopsShuffle < 2 ^ (n - 1)`.

## Source correspondence

Corresponds to Section 7 (`main.tex`, lines 950--970):
- Question 2 (valid-tuple characterization, repaired bound, and `S_5` counterexample):
  `IsValidTopswopsTuple`, `homingSorts_topswopsShuffle_iff_exists_tuple_le_terminationNumber`,
  `homingSorts_topswopsShuffle_iff_exists_tuple`, `permTopswopsSix`,
  `permTopswopsSix_no_short_tuple`.
- Question 2 (increasing-tuple lower bound `2 ^ (n - 1)` and strictness at `n = 5`):
  `increasingTuplePerm`, `topswopsSortables`, `card_topswopsSortables_ge`,
  `natCard_topswopsSortables_ge`, `card_topswopsSortables_five_gt`,
  `natCard_topswopsSortables_five_gt`.
- Question 3 (universal bound `tn Ts < 2 ^ (n - 1)`): `topswopsShuffle_terminationNumber_lt`.

## Formalization Notes

- Section 7, Question 2 (`main.tex`, line 964): states that if `Ts` sorts `w ∈ S_n`, then
  `w = r_{k_1} ⋯ r_{k_m}` with `k_i` fixed by `r_{k_1} ⋯ r_{k_{i-1}}` for `1 < i ≤ m` and
  `m ≤ n`. In `S_5`, `permTopswopsSix = r_2 r_3 r_4 r_2 r_5 r_4` (line 970) is sorted by
  `topswopsShuffle` in 6 steps (`permTopswopsSix_homingSorts`), fails to terminate by step 5
  (`permTopswopsSix_not_terminates_five`), and admits no valid tuple of length `≤ 5`
  (`permTopswopsSix_no_short_tuple`). Replacing `m ≤ n` with `m < 2 ^ (n - 1)` (from Theorem
  `f-terminates`; in fact `m ≤ terminationNumber topswopsShuffle`) yields the repaired
  equivalence `homingSorts_topswopsShuffle_iff_exists_tuple`.
-/

@[expose] public section

namespace Papers.arxiv_2410_22548

open Equiv Equiv.Perm Finset Function PaperLib.Equiv.Perm

/-! ### Section 7: Topswops sortables, valid tuples, and increasing-tuple bound -/

section Section7Topswops

/-- A tuple `ks : List (Fin n)` is a *valid topswops tuple* when each entry `ks[i]` is a fixed
point of the prefix reversal product `(ks.take i).map prefixRevPerm |>.prod`. (At `i = 0`, the
empty product is `1`, which fixes every element; for `0 < i < ks.length`, this says `k_{i+1}`
is fixed by `r_{k_1} ⋯ r_{k_i}` in 1-based indexing.) -/
def IsValidTopswopsTuple {n : ℕ} (ks : List (Fin n)) : Prop :=
  ∀ i : ℕ, (hi : i < ks.length) →
    ((ks.take i).map prefixRevPerm).prod (ks[i]'hi) = ks[i]'hi

theorem isValidTopswopsTuple_def {n : ℕ} (ks : List (Fin n)) :
    IsValidTopswopsTuple ks ↔
      ∀ i : ℕ, (hi : i < ks.length) →
        ((ks.take i).map prefixRevPerm).prod (ks[i]'hi) = ks[i]'hi :=
  Iff.rfl

@[simp, grind =] theorem isValidTopswopsTuple_iff {n : ℕ} (ks : List (Fin n)) :
    IsValidTopswopsTuple ks ↔
      ∀ i : ℕ, (hi : i < ks.length) →
        ((ks.take i).map prefixRevPerm).prod (ks[i]'hi) = ks[i]'hi :=
  Iff.rfl

instance instDecidableIsValidTopswopsTuple {n : ℕ} (ks : List (Fin n)) :
    Decidable (IsValidTopswopsTuple ks) :=
  inferInstanceAs (Decidable (∀ i : ℕ, (hi : i < ks.length) →
    ((ks.take i).map prefixRevPerm).prod (ks[i]'hi) = ks[i]'hi))

/-- The empty list `[]` is a valid topswops tuple. -/
theorem isValidTopswopsTuple_nil {n : ℕ} :
    IsValidTopswopsTuple ([] : List (Fin n)) := by
  intro i hi
  simp at hi

/-- Every singleton `[k]` is a valid topswops tuple. -/
theorem isValidTopswopsTuple_singleton {n : ℕ} (k : Fin n) :
    IsValidTopswopsTuple [k] := by
  intro i hi
  simp only [List.length_singleton, Nat.lt_one_iff] at hi
  subst hi
  simp

/-- Cons characterization of `IsValidTopswopsTuple`. -/
theorem isValidTopswopsTuple_cons {n : ℕ} (k : Fin n) (ks : List (Fin n)) :
    IsValidTopswopsTuple (k :: ks) ↔
      ∀ i : ℕ, (hi : i < ks.length) →
        (prefixRevPerm k * ((ks.take i).map prefixRevPerm).prod) (ks[i]'hi) = ks[i]'hi := by
  rw [isValidTopswopsTuple_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have h0 := h (i + 1) (Nat.succ_lt_succ hi)
    rw [List.take_succ_cons, List.map_cons, List.prod_cons,
      List.getElem_cons_succ k ks i (Nat.succ_lt_succ hi)] at h0
    exact h0
  · cases i with
    | zero => simp
    | succ i =>
      have hi' : i < ks.length := Nat.lt_of_succ_lt_succ hi
      have h0 := h i hi'
      rw [List.take_succ_cons, List.map_cons, List.prod_cons,
        List.getElem_cons_succ k ks i hi]
      exact h0

/-- Snoc characterization of `IsValidTopswopsTuple`: appending `k` preserves validity iff `k` is
a fixed point of `(ks.map prefixRevPerm).prod`. -/
theorem isValidTopswopsTuple_append_singleton {n : ℕ}
    (ks : List (Fin n)) (k : Fin n) :
    IsValidTopswopsTuple (ks ++ [k]) ↔
      IsValidTopswopsTuple ks ∧ (ks.map prefixRevPerm).prod k = k := by
  rw [isValidTopswopsTuple_iff, isValidTopswopsTuple_iff]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi' : i < (ks ++ [k]).length := by simp [Nat.lt_succ_of_lt hi]
      have h0 := h i hi'
      rwa [List.take_append_of_le_length hi.le, List.getElem_append_left hi] at h0
    · have hlen : ks.length < (ks ++ [k]).length := by simp
      have h0 := h ks.length hlen
      simpa [List.take_left] using h0
  · rintro ⟨hks, hfix⟩ i hi
    have hi' : i < ks.length + 1 := by simpa using hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hilt | rfl
    · rw [List.take_append_of_le_length hilt.le, List.getElem_append_left hilt]
      exact hks i hilt
    · simpa [List.take_left] using hfix

/-- Every valid topswops tuple `ks` reduces to `1` in `ks.length` steps of `topswopsShuffle`. -/
theorem isValidTopswopsTuple_iterate_eq_one {n : ℕ} [NeZero n] (ks : List (Fin n))
    (hks : IsValidTopswopsTuple ks) :
    topswopsShuffle^[ks.length] ((ks.map prefixRevPerm).prod) = 1 := by
  induction ks using List.reverseRecOn with
  | nil => simp
  | append_singleton l k ih =>
    rw [isValidTopswopsTuple_append_singleton] at hks
    obtain ⟨hl, hfix⟩ := hks
    set q : Perm (Fin n) := (l.map prefixRevPerm).prod
    have hw0 : (q * prefixRevPerm k) 0 = k := by
      simp [Perm.mul_apply, prefixRevPerm_apply_of_le (Fin.zero_le _), hfix]
    have hstep : topswopsShuffle (q * prefixRevPerm k) = q := by
      have hmul : prefixRevPerm k * prefixRevPerm k = 1 :=
        Perm.ext (prefixRevPerm_involutive k)
      rw [topswopsShuffle_def, hw0, mul_assoc, hmul, mul_one]
    rw [List.length_append, List.length_singleton, Function.iterate_succ_apply,
      List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, hstep]
    exact ih hl

/-- Every valid topswops tuple yields a permutation sorted by `topswopsShuffle`. -/
theorem isValidTopswopsTuple_homingSorts {n : ℕ} [NeZero n] (ks : List (Fin n))
    (hks : IsValidTopswopsTuple ks) :
    HomingSorts topswopsShuffle ((ks.map prefixRevPerm).prod) :=
  ⟨ks.length, isValidTopswopsTuple_iterate_eq_one ks hks⟩

private lemma exists_validTopswopsTuple_of_iterate_eq_one {n : ℕ} [NeZero n] :
    ∀ (m : ℕ) (w : Perm (Fin n)),
      topswopsShuffle^[m] w = 1 →
      ∃ ks : List (Fin n),
        ks.length = m ∧ IsValidTopswopsTuple ks ∧ w = (ks.map prefixRevPerm).prod := by
  intro m
  induction m with
  | zero =>
    intro w hw
    exact ⟨[], rfl, isValidTopswopsTuple_nil, by simpa using hw⟩
  | succ m ih =>
    intro w hw
    rw [Function.iterate_succ_apply] at hw
    obtain ⟨l, hlen, hl, hu⟩ := ih (topswopsShuffle w) hw
    refine ⟨l ++ [w 0], by simp [hlen], ?_, ?_⟩
    · rw [isValidTopswopsTuple_append_singleton]
      refine ⟨hl, ?_⟩
      rw [← hu]
      exact topswopsShuffle_apply_apply_zero w
    · have hmul : prefixRevPerm (w 0) * prefixRevPerm (w 0) = 1 :=
        Perm.ext (prefixRevPerm_involutive (w 0))
      rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        ← hu, topswopsShuffle_def, mul_assoc, hmul, mul_one]

/-- Sharp characterization of topswops sortables with `m ≤ terminationNumber topswopsShuffle`. -/
theorem homingSorts_topswopsShuffle_iff_exists_tuple_le_terminationNumber {n : ℕ} [NeZero n]
    (w : Perm (Fin n)) :
    HomingSorts topswopsShuffle w ↔
      ∃ ks : List (Fin n),
        IsValidTopswopsTuple ks ∧
          ks.length ≤ terminationNumber (topswopsShuffle (n := n)) ∧
          w = (ks.map prefixRevPerm).prod := by
  constructor
  · intro hw
    have h1 := isHomingShuffle_topswopsShuffle.iterate_eq_one_of_homingSorts hw
    obtain ⟨ks, hlen, hvalid, hprod⟩ :=
      exists_validTopswopsTuple_of_iterate_eq_one _ w h1
    exact ⟨ks, hvalid, hlen.le, hprod⟩
  · rintro ⟨ks, hvalid, _, rfl⟩
    exact isValidTopswopsTuple_homingSorts ks hvalid

/-- Valid-tuple characterization of topswops sortables with length `< 2 ^ (n - 1)`:
`topswopsShuffle` sorts `w` if and only if `w` is the product of prefix reversals of a valid
topswops tuple of length strictly less than `2 ^ (n - 1)`. -/
theorem homingSorts_topswopsShuffle_iff_exists_tuple {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    HomingSorts topswopsShuffle w ↔
      ∃ ks : List (Fin n),
        IsValidTopswopsTuple ks ∧ ks.length < 2 ^ (n - 1) ∧ w = (ks.map prefixRevPerm).prod := by
  rw [homingSorts_topswopsShuffle_iff_exists_tuple_le_terminationNumber]
  refine ⟨?_, ?_⟩
  · rintro ⟨ks, hvalid, hle, hprod⟩
    exact ⟨ks, hvalid,
      lt_of_le_of_lt hle (homingShuffle_terminationNumber_lt isHomingShuffle_topswopsShuffle),
      hprod⟩
  · rintro ⟨ks, hvalid, _, rfl⟩
    have hsorts := isValidTopswopsTuple_homingSorts ks hvalid
    have h1 := isHomingShuffle_topswopsShuffle.iterate_eq_one_of_homingSorts hsorts
    obtain ⟨ks', hlen, hvalid', hprod⟩ :=
      exists_validTopswopsTuple_of_iterate_eq_one _ _ h1
    exact ⟨ks', hvalid', hlen.le, hprod⟩

/-- The `S_5` valid topswops tuple `[1, 2, 3, 1, 4, 3]` (1-based `(2, 3, 4, 2, 5, 4)`). -/
def topswopsSixTuple : List (Fin 5) := [1, 2, 3, 1, 4, 3]

theorem topswopsSixTuple_def : topswopsSixTuple = [1, 2, 3, 1, 4, 3] := rfl

/-- The `S_5` permutation `r_2 r_3 r_4 r_2 r_5 r_4` (1-based one-line `(4, 1, 3, 5, 2)`), which
takes 6 steps of `topswopsShuffle` to reach `1`. -/
def permTopswopsSix : Perm (Fin 5) :=
  prefixRevPerm 1 * prefixRevPerm 2 * prefixRevPerm 3 *
    prefixRevPerm 1 * prefixRevPerm 4 * prefixRevPerm 3

theorem permTopswopsSix_def :
    permTopswopsSix =
      prefixRevPerm 1 * prefixRevPerm 2 * prefixRevPerm 3 *
        prefixRevPerm 1 * prefixRevPerm 4 * prefixRevPerm 3 := rfl

/-- Expresses `permTopswopsSix` as the prefix-reversal product of `topswopsSixTuple`. -/
theorem permTopswopsSix_eq_prod :
    permTopswopsSix = (topswopsSixTuple.map prefixRevPerm).prod := by
  simp only [permTopswopsSix_def, topswopsSixTuple_def, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-- The 1-based one-line list of `permTopswopsSix` is `[4, 1, 3, 5, 2]`. -/
theorem permTopswopsSix_oneLineList :
    oneLineList permTopswopsSix = [4, 1, 3, 5, 2] := by
  decide

/-- `topswopsSixTuple` satisfies `IsValidTopswopsTuple`. -/
theorem topswopsSixTuple_valid : IsValidTopswopsTuple topswopsSixTuple := by
  decide

private lemma permTopswopsSix_step5 :
    topswopsShuffle^[5] permTopswopsSix = prefixRevPerm 1 := by
  have h1 : topswopsShuffle^[1] permTopswopsSix =
      prefixRevPerm 1 * prefixRevPerm 2 * prefixRevPerm 3 *
        prefixRevPerm 1 * prefixRevPerm 4 := by decide
  have h2 : topswopsShuffle^[2] permTopswopsSix =
      prefixRevPerm 1 * prefixRevPerm 2 * prefixRevPerm 3 * prefixRevPerm 1 := by
    rw [Function.iterate_succ_apply', h1]; decide
  have h3 : topswopsShuffle^[3] permTopswopsSix =
      prefixRevPerm 1 * prefixRevPerm 2 * prefixRevPerm 3 := by
    rw [Function.iterate_succ_apply', h2]; decide
  have h4 : topswopsShuffle^[4] permTopswopsSix =
      prefixRevPerm 1 * prefixRevPerm 2 := by
    rw [Function.iterate_succ_apply', h3]; decide
  rw [Function.iterate_succ_apply', h4]
  decide

/-- Full 6-step `topswopsShuffle` trajectory of `permTopswopsSix` in `S_5`. -/
theorem permTopswopsSix_trajectory :
    oneLineList permTopswopsSix = [4, 1, 3, 5, 2] ∧
      oneLineList (topswopsShuffle^[1] permTopswopsSix) = [5, 3, 1, 4, 2] ∧
      oneLineList (topswopsShuffle^[2] permTopswopsSix) = [2, 4, 1, 3, 5] ∧
      oneLineList (topswopsShuffle^[3] permTopswopsSix) = [4, 2, 1, 3, 5] ∧
      oneLineList (topswopsShuffle^[4] permTopswopsSix) = [3, 1, 2, 4, 5] ∧
      oneLineList (topswopsShuffle^[5] permTopswopsSix) = [2, 1, 3, 4, 5] ∧
      oneLineList (topswopsShuffle^[6] permTopswopsSix) = [1, 2, 3, 4, 5] ∧
      topswopsShuffle^[6] permTopswopsSix = 1 ∧
      topswopsShuffle^[5] permTopswopsSix ≠ 1 := by
  have h1 : topswopsShuffle^[1] permTopswopsSix =
      prefixRevPerm 1 * prefixRevPerm 2 * prefixRevPerm 3 *
        prefixRevPerm 1 * prefixRevPerm 4 := by decide
  have h2 : topswopsShuffle^[2] permTopswopsSix =
      prefixRevPerm 1 * prefixRevPerm 2 * prefixRevPerm 3 * prefixRevPerm 1 := by
    rw [Function.iterate_succ_apply', h1]; decide
  have h3 : topswopsShuffle^[3] permTopswopsSix =
      prefixRevPerm 1 * prefixRevPerm 2 * prefixRevPerm 3 := by
    rw [Function.iterate_succ_apply', h2]; decide
  have h4 : topswopsShuffle^[4] permTopswopsSix =
      prefixRevPerm 1 * prefixRevPerm 2 := by
    rw [Function.iterate_succ_apply', h3]; decide
  have h5 : topswopsShuffle^[5] permTopswopsSix = prefixRevPerm 1 := permTopswopsSix_step5
  have h6 : topswopsShuffle^[6] permTopswopsSix = 1 := by
    rw [Function.iterate_succ_apply', h5]; decide
  have h5_ne : topswopsShuffle^[5] permTopswopsSix ≠ 1 := by
    rw [h5]; decide
  refine ⟨permTopswopsSix_oneLineList, ?_, ?_, ?_, ?_, ?_, ?_, h6, h5_ne⟩
  · rw [h1]; decide
  · rw [h2]; decide
  · rw [h3]; decide
  · rw [h4]; decide
  · rw [h5]; decide
  · rw [h6]; decide

/-- `permTopswopsSix` is sorted by `topswopsShuffle`. -/
theorem permTopswopsSix_homingSorts : HomingSorts topswopsShuffle permTopswopsSix :=
  ⟨6, permTopswopsSix_trajectory.2.2.2.2.2.2.2.1⟩

/-- `topswopsShuffle` does not terminate on `permTopswopsSix` after 5 iterations. -/
theorem permTopswopsSix_not_terminates_five :
    (topswopsShuffle^[5] permTopswopsSix) 0 ≠ 0 ∧
      ¬ HomingTerminates topswopsShuffle permTopswopsSix 5 := by
  have h0 : (topswopsShuffle^[5] permTopswopsSix) 0 ≠ 0 := by
    rw [permTopswopsSix_step5]
    decide
  exact ⟨h0, by rw [homingTerminates_iff]; exact h0⟩

/-- In `S_5`, `permTopswopsSix` is sorted by `topswopsShuffle`, yet no valid topswops tuple `ks`
of length `≤ 5` represents `permTopswopsSix`. -/
theorem permTopswopsSix_no_short_tuple :
    ¬ ∃ ks : List (Fin 5),
      ks.length ≤ 5 ∧ IsValidTopswopsTuple ks ∧ permTopswopsSix = (ks.map prefixRevPerm).prod := by
  rintro ⟨ks, hlen, hvalid, hprod⟩
  have hiter : topswopsShuffle^[ks.length] permTopswopsSix = 1 := by
    rw [hprod]
    exact isValidTopswopsTuple_iterate_eq_one ks hvalid
  have hterm : HomingTerminates topswopsShuffle permTopswopsSix ks.length := by
    rw [homingTerminates_iff, hiter]
    rfl
  exact permTopswopsSix_not_terminates_five.2
    (isHomingShuffle_topswopsShuffle.homingTerminates_of_le hterm hlen)

private lemma prod_prefixRevPerm_of_lt {n : ℕ} (l : List (Fin n)) (x : Fin n)
    (hl : ∀ k ∈ l, k < x) : (l.map prefixRevPerm).prod x = x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, Perm.mul_apply,
      ih fun k hk ↦ hl k (List.mem_cons_of_mem a hk),
      prefixRevPerm_def, ite_eq_right (not_le_of_gt (hl a (List.mem_cons_self)))]

/-- Every strictly increasing list `ks : List (Fin n)` is a valid topswops tuple. -/
theorem isValidTopswopsTuple_of_sortedLT {n : ℕ} {ks : List (Fin n)}
    (hks : ks.SortedLT) : IsValidTopswopsTuple ks := by
  rw [isValidTopswopsTuple_iff]
  intro i hi
  refine prod_prefixRevPerm_of_lt (ks.take i) (ks[i]'hi) fun k hk ↦ ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hk
  have hj_lt_i : j < i := lt_of_lt_of_le hj (List.length_take_le i ks)
  rw [List.getElem_take]
  exact (List.sortedLT_iff_getElem_lt_getElem_of_lt.mp hks) hj_lt_i

/-- Every strictly increasing list `ks : List (Fin n)` yields a permutation sorted by
`topswopsShuffle`. -/
theorem homingSorts_of_sortedLT {n : ℕ} [NeZero n] {ks : List (Fin n)} (hks : ks.SortedLT) :
    HomingSorts topswopsShuffle ((ks.map prefixRevPerm).prod) :=
  isValidTopswopsTuple_homingSorts ks (isValidTopswopsTuple_of_sortedLT hks)

/-- The permutation associated to a subset `S : Finset (Fin n)` by multiplying `prefixRevPerm k`
in strictly increasing order of `k ∈ S`. -/
def increasingTuplePerm {n : ℕ} (S : Finset (Fin n)) : Perm (Fin n) :=
  (S.sort.map prefixRevPerm).prod

theorem increasingTuplePerm_def {n : ℕ} (S : Finset (Fin n)) :
    increasingTuplePerm S = (S.sort.map prefixRevPerm).prod := rfl

/-- Every `increasingTuplePerm S` is sorted by `topswopsShuffle`. -/
theorem increasingTuplePerm_homingSorts {n : ℕ} [NeZero n] (S : Finset (Fin n)) :
    HomingSorts topswopsShuffle (increasingTuplePerm S) := by
  rw [increasingTuplePerm_def]
  exact homingSorts_of_sortedLT (Finset.sortedLT_sort S)

private lemma sort_split_le_gt {n : ℕ} (S : Finset (Fin n)) (m : Fin n) :
    S.sort = (S.filter (· ≤ m)).sort ++ (S.filter (m < ·)).sort := by
  refine List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort S) ?_ fun x ↦ ?_
  · rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨(Finset.sortedLT_sort _).pairwise, (Finset.sortedLT_sort _).pairwise, ?_⟩
    intro a ha b hb
    rw [Finset.mem_sort] at ha hb
    exact lt_of_le_of_lt (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  · simp only [List.mem_append, Finset.mem_sort, Finset.mem_filter]
    rcases le_or_gt x m with hx | hx
    · exact ⟨fun hxS ↦ Or.inl ⟨hxS, hx⟩, fun h ↦ h.elim And.left And.left⟩
    · exact ⟨fun hxS ↦ Or.inr ⟨hxS, hx⟩, fun h ↦ h.elim And.left And.left⟩

private lemma sort_split_lt_singleton {n : ℕ} {S : Finset (Fin n)} {m : Fin n} (hm : m ∈ S) :
    (S.filter (· ≤ m)).sort = (S.filter (· < m)).sort ++ [m] := by
  refine List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _) ?_ fun x ↦ ?_
  · rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨(Finset.sortedLT_sort _).pairwise, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [Finset.mem_sort, Finset.mem_filter] at ha
    rw [List.mem_singleton] at hb
    exact hb ▸ ha.2
  · simp only [List.mem_append, List.mem_singleton, Finset.mem_sort, Finset.mem_filter]
    constructor
    · rintro ⟨hxS, hxm⟩
      rcases lt_or_eq_of_le hxm with hlt | rfl
      · exact Or.inl ⟨hxS, hlt⟩
      · exact Or.inr rfl
    · rintro (⟨hxS, hlt⟩ | rfl)
      · exact ⟨hxS, hlt.le⟩
      · exact ⟨hm, le_rfl⟩

/-- Distinct subsets of `Finset.Ioi (0 : Fin n)` produce distinct `increasingTuplePerm`
permutations. -/
theorem increasingTuplePerm_injOn {n : ℕ} [NeZero n] :
    Set.InjOn (increasingTuplePerm (n := n))
      ((Finset.Ioi (0 : Fin n)).powerset : Set (Finset (Fin n))) := by
  intro S₁ hS₁ S₂ hS₂ heq
  by_contra hne
  let D : Finset (Fin n) := symmDiff S₁ S₂
  have hD : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hne (symmDiff_eq_bot.mp h0)
  let m : Fin n := D.max' hD
  have hmD : m ∈ D := D.max'_mem hD
  have hgt_mem : ∀ x : Fin n, m < x → (x ∈ S₁ ↔ x ∈ S₂) := by
    intro x hx
    by_contra hiff
    have hxD : x ∈ D := by
      by_cases hx1 : x ∈ S₁ <;> by_cases hx2 : x ∈ S₂ <;> simp_all [D, Finset.mem_symmDiff]
    exact hx.not_ge (D.le_max' x hxD)
  have hR : S₁.filter (m < ·) = S₂.filter (m < ·) := by
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_left fun hx ↦ hgt_mem x hx
  have helper : ∀ A B : Finset (Fin n),
      A ∈ (Finset.Ioi (0 : Fin n)).powerset →
      m ∈ A → m ∉ B →
      A.filter (m < ·) = B.filter (m < ·) →
      increasingTuplePerm A = increasingTuplePerm B → False := by
    intro A B hA hmA hmB hAB heqAB
    have hm0 : 0 < m := Finset.mem_Ioi.mp ((Finset.mem_powerset.mp hA) hmA)
    have hB_le : B.filter (· ≤ m) = B.filter (· < m) := by
      ext x
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hxB, hxm⟩ ↦ ⟨hxB, lt_of_le_of_ne hxm fun h ↦ hmB (h ▸ hxB)⟩,
        fun ⟨hxB, hxm⟩ ↦ ⟨hxB, hxm.le⟩⟩
    set qA : Perm (Fin n) := ((A.filter (· < m)).sort.map prefixRevPerm).prod
    set qB : Perm (Fin n) := ((B.filter (· < m)).sort.map prefixRevPerm).prod
    set tail : Perm (Fin n) := ((A.filter (m < ·)).sort.map prefixRevPerm).prod
    have hprodA : increasingTuplePerm A = qA * prefixRevPerm m * tail := by
      rw [increasingTuplePerm_def, sort_split_le_gt A m, sort_split_lt_singleton hmA]
      simp [qA, tail, mul_assoc]
    have hprodB : increasingTuplePerm B = qB * tail := by
      rw [increasingTuplePerm_def, sort_split_le_gt B m, hB_le, ← hAB]
      simp [qB, tail]
    have hcancel : qA * prefixRevPerm m = qB :=
      mul_right_cancel (hprodA.symm.trans (heqAB.trans hprodB))
    have hval := congrArg (fun f : Perm (Fin n) ↦ f m) hcancel
    have hself : prefixRevPerm m m = 0 := by
      simp [prefixRevPerm_apply_of_le (le_refl m)]
    rw [Perm.mul_apply, hself] at hval
    have hqAm : qA m = m := prod_prefixRevPerm_of_lt _ m fun k hk ↦ by
      rw [Finset.mem_sort, Finset.mem_filter] at hk
      exact hk.2
    have hqBm : qB m = m := prod_prefixRevPerm_of_lt _ m fun k hk ↦ by
      rw [Finset.mem_sort, Finset.mem_filter] at hk
      exact hk.2
    rw [hqBm, ← hqAm] at hval
    exact hm0.ne (qA.injective hval)
  rcases Finset.mem_symmDiff.mp hmD with ⟨hm1, hm2⟩ | ⟨hm2, hm1⟩
  · exact helper S₁ S₂ hS₁ hm1 hm2 hR heq
  · exact helper S₂ S₁ hS₂ hm2 hm1 hR.symm heq.symm

private lemma card_Ioi_zero (n : ℕ) [NeZero n] :
    (Finset.Ioi (0 : Fin n)).card = n - 1 := by
  have hIoi : Finset.Ioi (0 : Fin n) = Finset.univ.erase 0 := by
    ext x
    simp [Fin.pos_iff_ne_zero]
  rw [hIoi, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- The finset of permutations in `Perm (Fin n)` sorted by `topswopsShuffle`. -/
def topswopsSortables (n : ℕ) [NeZero n] : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun w ↦ topswopsShuffle^[2 ^ (n - 1) - 1] w = 1

theorem topswopsSortables_def (n : ℕ) [NeZero n] :
    topswopsSortables n =
      Finset.univ.filter fun w ↦ topswopsShuffle^[2 ^ (n - 1) - 1] w = 1 := rfl

@[simp, grind =] theorem mem_topswopsSortables {n : ℕ} [NeZero n] {w : Perm (Fin n)} :
    w ∈ topswopsSortables n ↔ HomingSorts topswopsShuffle w := by
  simp only [topswopsSortables_def, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [isHomingShuffle_topswopsShuffle.homingSorts_iff_iterate_terminationNumber_eq_one,
    isHomingShuffle_topswopsShuffle.iterate_terminationNumber_eq
      (Nat.le_sub_one_of_lt (homingShuffle_terminationNumber_lt isHomingShuffle_topswopsShuffle))]

/-- At least `2 ^ (n - 1)` permutations in `Perm (Fin n)` are sorted by `topswopsShuffle`. -/
theorem card_topswopsSortables_ge (n : ℕ) [NeZero n] :
    2 ^ (n - 1) ≤ (topswopsSortables n).card := by
  let P : Finset (Finset (Fin n)) := (Finset.Ioi (0 : Fin n)).powerset
  have hcardP : P.card = 2 ^ (n - 1) := by
    rw [Finset.card_powerset, card_Ioi_zero]
  rw [← hcardP]
  refine Finset.card_le_card_of_injOn increasingTuplePerm (fun S _ ↦ ?_) increasingTuplePerm_injOn
  exact Finset.mem_coe.mpr (mem_topswopsSortables.mpr (increasingTuplePerm_homingSorts S))

/-- Cardinality lower bound `2 ^ (n - 1) ≤ Nat.card {w // HomingSorts topswopsShuffle w}`. -/
theorem natCard_topswopsSortables_ge (n : ℕ) [NeZero n] :
    2 ^ (n - 1) ≤ Nat.card {w : Perm (Fin n) // HomingSorts topswopsShuffle w} := by
  let e : {w : Perm (Fin n) // HomingSorts topswopsShuffle w} ≃ topswopsSortables n :=
    { toFun := fun w ↦ ⟨w.1, mem_topswopsSortables.mpr w.2⟩
      invFun := fun w ↦ ⟨w.1, mem_topswopsSortables.mp w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_topswopsSortables_ge n

/-- In `S_5`, `permTopswopsSix` does not arise from any strictly increasing subset of
`Finset.Ioi (0 : Fin 5)`. -/
theorem permTopswopsSix_not_mem_image_increasingTuplePerm :
    permTopswopsSix ∉
      ((Finset.Ioi (0 : Fin 5)).powerset).image increasingTuplePerm := by
  intro hmem
  obtain ⟨S, hS, hEq⟩ := Finset.mem_image.mp hmem
  have hSsub : S ⊆ Finset.Ioi (0 : Fin 5) := Finset.mem_powerset.mp hS
  have hlen : S.sort.length ≤ 5 := by
    rw [Finset.length_sort]
    exact le_trans (Finset.card_le_card hSsub) (by rw [card_Ioi_zero]; decide)
  exact permTopswopsSix_no_short_tuple
    ⟨S.sort, hlen, isValidTopswopsTuple_of_sortedLT (Finset.sortedLT_sort S),
      by rw [← hEq, increasingTuplePerm_def]⟩

/-- In `S_5`, `topswopsShuffle` sorts strictly more than `2 ^ (5 - 1) = 16` permutations. -/
theorem card_topswopsSortables_five_gt :
    2 ^ (5 - 1) < (topswopsSortables 5).card := by
  let P : Finset (Finset (Fin 5)) := (Finset.Ioi (0 : Fin 5)).powerset
  let img : Finset (Perm (Fin 5)) := P.image increasingTuplePerm
  have himg_card : img.card = 2 ^ (5 - 1) := by
    rw [Finset.card_image_of_injOn increasingTuplePerm_injOn, Finset.card_powerset,
      card_Ioi_zero]
  have hsub : insert permTopswopsSix img ⊆ topswopsSortables 5 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw_img
    · exact mem_topswopsSortables.mpr permTopswopsSix_homingSorts
    · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hw_img
      exact mem_topswopsSortables.mpr (increasingTuplePerm_homingSorts S)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem permTopswopsSix_not_mem_image_increasingTuplePerm,
    himg_card] at hcard
  omega

/-- In `S_5`, `2 ^ (5 - 1) < Nat.card {w // HomingSorts topswopsShuffle w}`. -/
theorem natCard_topswopsSortables_five_gt :
    2 ^ (5 - 1) < Nat.card {w : Perm (Fin 5) // HomingSorts topswopsShuffle w} := by
  let e : {w : Perm (Fin 5) // HomingSorts topswopsShuffle w} ≃ topswopsSortables 5 :=
    { toFun := fun w ↦ ⟨w.1, mem_topswopsSortables.mpr w.2⟩
      invFun := fun w ↦ ⟨w.1, mem_topswopsSortables.mp w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_topswopsSortables_five_gt

/-- Universal exponential upper bound on the termination number of `topswopsShuffle`:
`terminationNumber topswopsShuffle < 2 ^ (n - 1)` (Question 3). -/
theorem topswopsShuffle_terminationNumber_lt (n : ℕ) [NeZero n] :
    terminationNumber (topswopsShuffle (n := n)) < 2 ^ (n - 1) :=
  homingShuffle_terminationNumber_lt isHomingShuffle_topswopsShuffle

end Section7Topswops

end Papers.arxiv_2410_22548
