module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Peng, "Stable Tables",
   arXiv:2411.09716 (v1), https://arxiv.org/abs/2411.09716 (2024). Original paper copyright (c)
   2024 Kenny Peng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2411_09716.SeatDistance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable Tables: Stability Characterization, Uniqueness, and Seat Parity

This module formalizes the core structural equilibrium theorems from Section 4
(`\label{sec:analysis}`) of Kenny Peng, *"Stable Tables"* (`arXiv:2411.09716v1`):

1. **Stability characterization (`isStable_iff_conditions`, `\label{lem:stable-conditions}`)**:
   a table matching $\mu$ is stable under $\pi$ if and only if every natural pair is matched
   together, every preferred seat is matched, and no two distinct adjacent seats are both
   unmatched.
2. **Irregular profiles (`isStable_iff_isPerfect_of_isIrregular_of_even`,
   `not_exists_isStable_of_isIrregular_of_odd`, `isStable_fin_one_emptyMatching`,
   `card_isStable_of_isIrregular_of_two_mul`, `card_isStable_fin_two`)**: for even $n \ge 2$
   and irregular $\pi$, stability is equivalent to perfection, giving two distinct stable
   matchings (`evenParityMatching` and `oddParityMatching`) for $n \ge 4$ and one unique stable
   matching for $n = 2$; for odd $n \ge 3$ and irregular $\pi$, no stable matching exists; for
   $n = 1$, every profile is irregular and `emptyMatching` is uniquely stable.
3. **Regular profiles (`ShouldPairRight`, `uniqueStableMatching`,
   `existsUnique_isStable_of_isRegular`, `isUnmatched_uniqueStableMatching_iff`)**: every regular
   profile $\pi$ admits a unique stable matching $\mu_\pi$, in which seat $i$ is unmatched if and
   only if both $s_\pi(i)$ and $t_\pi(i)$ are even.

## Main declarations

- `Papers.«arxiv-2411.09716».isStable_iff_conditions`: three-condition characterization of
  stability (`\label{lem:stable-conditions}`).
- `Papers.«arxiv-2411.09716».isStable_iff_isPerfect_of_isIrregular_of_even`: irregular even-table
  stability characterization (`\label{prop:stable}`(ii)).
- `Papers.«arxiv-2411.09716».not_exists_isStable_of_isIrregular_of_odd`: nonexistence of stable
  matchings for irregular odd tables of size $n \ge 3$ (`\label{prop:stable}`(iii), repaired).
- `Papers.«arxiv-2411.09716».isStable_fin_one_emptyMatching`,
  `Papers.«arxiv-2411.09716».exists_odd_isIrregular_isStable`: $n = 1$ counterexample to
  unrestricted `\label{prop:stable}`(iii).
- `Papers.«arxiv-2411.09716».evenParityMatching`, `Papers.«arxiv-2411.09716».oddParityMatching`,
  `Papers.«arxiv-2411.09716».card_isStable_of_isIrregular_of_two_mul`: the two perfect stable
  matchings for irregular even tables.
- `Papers.«arxiv-2411.09716».ShouldPairRight`, `Papers.«arxiv-2411.09716».uniqueStableMatching`:
  explicit construction of the unique stable matching $\mu_\pi$ for regular profiles.
- `Papers.«arxiv-2411.09716».existsUnique_isStable_of_isRegular`: existence and uniqueness of
  stable matchings for regular profiles (`\label{prop:stable}`(i)).
- `Papers.«arxiv-2411.09716».isUnmatched_uniqueStableMatching_iff`: parity characterization of
  unmatched seats (`\label{lem:unmatched-conditions}`(i)).

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.09716v1`):

- `sec:analysis` (lines 262–269): `isStable_iff_conditions` (`\label{lem:stable-conditions}`).
- `sec:analysis` (lines 277–292): `existsUnique_isStable_of_isRegular`,
  `isStable_iff_isPerfect_of_isIrregular_of_even`, `not_exists_isStable_of_isIrregular_of_odd`,
  and `card_isStable_of_isIrregular_of_two_mul` (`\label{prop:stable}`).
- `sec:analysis` (lines 300–331): `uniqueStableMatching` and
  `isUnmatched_uniqueStableMatching_iff` (`\label{lem:unmatched-conditions}`(i)).

## Formalization Notes

- In `\label{prop:stable}`(iii) (line 282 of `main.tex`), the paper
  states that if $\pi \in \Pi_n$ is irregular and $n$ is odd, there exists no stable matching. For
  $n = 1$ (which is odd), the sole seat has no distinct neighbor, every profile $\pi \in \Pi_1$ is
  irregular, and `TableMatching.emptyMatching` is vacuously stable
  (`isStable_fin_one_emptyMatching`). The repaired theorem
  `not_exists_isStable_of_isIrregular_of_odd` adds the sharp hypothesis `3 ≤ n`.
-/

@[expose] public section

namespace Papers.arxiv_2411_09716

open scoped Fin.NatCast

section ModularHelpers

private lemma two_le_of_neZero_of_ne_one {n : ℕ} [NeZero n] (hn : n ≠ 1) : 2 ≤ n := by
  have h0 : n ≠ 0 := NeZero.ne n
  omega

private lemma sub_one_ne_self_of_two_le' {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    i - 1 ≠ i := by
  rw [ne_eq, sub_eq_self, Fin.ext_iff, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma add_one_ne_self_of_two_le' {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    i + 1 ≠ i := by
  rw [ne_eq, add_eq_left, Fin.ext_iff, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma val_add_one_of_lt {n : ℕ} [NeZero n] {i : Fin n} (h : i.val + 1 < n) :
    (i + 1).val = i.val + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt h]

private lemma val_sub_one_of_pos {n : ℕ} [NeZero n] {i : Fin n} (h : 1 ≤ i.val) :
    (i - 1).val = i.val - 1 :=
  Fin.val_sub_one_of_ne_zero (fun h0 ↦ by rw [h0, Fin.val_zero] at h; omega)

private lemma neg_one_val_eq {n : ℕ} [NeZero n] (hn : 1 ≤ n) :
    ((-1 : Fin n)).val = n - 1 := by
  have hneg : (-1 : Fin n) = ((n - 1 : ℕ) : Fin n) := by
    rw [neg_eq_iff_add_eq_zero, add_comm]
    norm_cast
    rw [Nat.sub_add_cancel hn, Fin.natCast_self]
  rw [hneg, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma sub_one_sub_one_eq_sub_two {n : ℕ} [NeZero n] (i : Fin n) :
    i - 1 - 1 = i - (2 : Fin n) := by
  rw [sub_sub, one_add_one_eq_two]

private lemma add_one_add_one_eq_add_two {n : ℕ} [NeZero n] (i : Fin n) :
    i + 1 + 1 = i + (2 : Fin n) := by
  rw [add_assoc, one_add_one_eq_two]

private lemma fin_two_sub_two (i : Fin 2) : i - 1 - 1 = i := by
  fin_cases i <;> decide

private lemma fin_two_add_two (i : Fin 2) : i + 1 + 1 = i := by
  fin_cases i <;> decide

private lemma fin_two_sub_one_eq_add_one (i : Fin 2) : i - 1 = i + 1 := by
  fin_cases i <;> decide

end ModularHelpers

/-! ### 1. Three-condition characterization of stability (`lem:stable-conditions`) -/

section StabilityConditions

variable {n : ℕ} [NeZero n]

/-- A table matching `μ` is stable under preferences `π` if and only if:
1. every natural pair `(i, i + 1)` is matched to each other (`μ i = i + 1`),
2. every preferred seat is matched (`¬ μ.IsUnmatched i`), and
3. no two distinct adjacent seats `i` and `i + 1` are both unmatched. -/
theorem isStable_iff_conditions (π : PrefProfile n) (μ : TableMatching n) :
    IsStable π μ ↔
      (∀ i, IsNaturalPair π i → μ i = i + 1) ∧
      (∀ i, IsPreferred π i → ¬ μ.IsUnmatched i) ∧
      (∀ i, i ≠ i + 1 → ¬ (μ.IsUnmatched i ∧ μ.IsUnmatched (i + 1))) := by
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨fun _ ↦ ⟨fun i _ ↦ Subsingleton.elim _ _,
      fun i hp ↦ absurd hp (not_isPreferred_of_eq_one rfl),
      fun i hne ↦ absurd (Subsingleton.elim i (i + 1)) hne⟩,
      fun _ ↦ isStable_of_eq_one rfl⟩
  · have hn2 : 2 ≤ n := two_le_of_neZero_of_ne_one hn1
    rw [isStable_iff_forall_not_isBlockingPair]
    constructor
    · intro hst
      refine ⟨?_, ?_, ?_⟩
      · intro i ⟨hR, hL⟩
        by_contra hne
        exact hst i ((isBlockingPair_iff_of_two_le hn2).mpr ⟨hne, Or.inr hR, Or.inr hL⟩)
      · intro i hp hunm
        rw [isPreferred_iff_of_two_le hn2] at hp
        rcases hp with hL | hR
        · have hne : μ (i - 1) ≠ (i - 1) + 1 := by
            rw [sub_add_cancel]
            intro h
            have hi : μ i = i - 1 := (μ.apply_eq_iff).mp h
            exact sub_one_ne_self_of_two_le' hn2 i (hi.symm.trans hunm)
          refine hst (i - 1) ((isBlockingPair_iff_of_two_le hn2).mpr ⟨hne, Or.inr hL, Or.inl ?_⟩)
          simpa [sub_add_cancel] using hunm
        · have hne : μ i ≠ i + 1 := by
            rw [TableMatching.isUnmatched_iff.mp hunm]
            exact (add_one_ne_self_of_two_le' hn2 i).symm
          exact hst i ((isBlockingPair_iff_of_two_le hn2).mpr ⟨hne, Or.inl hunm, Or.inr hR⟩)
      · intro i _ ⟨hi, hi1⟩
        have hne : μ i ≠ i + 1 := by
          rw [TableMatching.isUnmatched_iff.mp hi]
          exact (add_one_ne_self_of_two_le' hn2 i).symm
        exact hst i ((isBlockingPair_iff_of_two_le hn2).mpr ⟨hne, Or.inl hi, Or.inl hi1⟩)
    · rintro ⟨hnat, hpref, hadj⟩ i hbp
      rw [isBlockingPair_iff_of_two_le hn2] at hbp
      rcases hbp with ⟨hne, hi | hR, hi1 | hL⟩
      · exact hadj i (add_one_ne_self_of_two_le' hn2 i).symm ⟨hi, hi1⟩
      · exact hpref i ((isPreferred_iff_of_two_le hn2).mpr (Or.inr hL)) hi
      · refine hpref (i + 1) ((isPreferred_iff_of_two_le hn2).mpr (Or.inl ?_)) hi1
        simpa using hR
      · exact hne (hnat i ⟨hR, hL⟩)

/-- Specialization of `isStable_iff_conditions` to tables of size at least `2`, where consecutive
seats `i` and `i + 1` are automatically distinct. -/
theorem isStable_iff_conditions_of_two_le {π : PrefProfile n} {μ : TableMatching n} (hn : 2 ≤ n) :
    IsStable π μ ↔
      (∀ i, IsNaturalPair π i → μ i = i + 1) ∧
      (∀ i, IsPreferred π i → ¬ μ.IsUnmatched i) ∧
      (∀ i, ¬ (μ.IsUnmatched i ∧ μ.IsUnmatched (i + 1))) := by
  rw [isStable_iff_conditions]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h i ↦ h i (add_one_ne_self_of_two_le' hn i).symm, fun h i _ ↦ h i⟩

end StabilityConditions

/-! ### 2. Irregular preference profiles (`prop:stable`(ii)–(iii)) -/

section IrregularProfiles

/-- Under an irregular preference profile on an even-sized table, a matching is stable if and only
if every person is matched (`μ.IsPerfect`). -/
theorem isStable_iff_isPerfect_of_isIrregular_of_even {n : ℕ} [NeZero n] {π : PrefProfile n}
    (hirr : IsIrregular π) (heven : Even n) (μ : TableMatching n) :
    IsStable π μ ↔ μ.IsPerfect := by
  have hn1 : n ≠ 1 := by
    rintro rfl
    exact absurd heven (by decide)
  have hn2 : 2 ≤ n := two_le_of_neZero_of_ne_one hn1
  rw [isStable_iff_conditions_of_two_le hn2, TableMatching.isPerfect_def]
  constructor
  · rintro ⟨_, hpref, _⟩ i
    exact hpref i (isPreferred_of_isIrregular hn2 hirr i)
  · intro hperf
    refine ⟨fun i hnat ↦ absurd ⟨i, hnat⟩ (not_exists_isNaturalPair_of_isIrregular hirr),
      fun i _ ↦ hperf i,
      fun i ⟨hi, _⟩ ↦ hperf i hi⟩

/-- Under an irregular preference profile on an odd-sized table with at least `3` people, no stable
matching exists. -/
theorem not_exists_isStable_of_isIrregular_of_odd {n : ℕ} [NeZero n] {π : PrefProfile n}
    (hirr : IsIrregular π) (hodd : Odd n) (hn3 : 3 ≤ n) :
    ¬ ∃ μ : TableMatching n, IsStable π μ := by
  rintro ⟨μ, hst⟩
  have hn2 : 2 ≤ n := by omega
  have hperf : μ.IsPerfect := by
    rw [isStable_iff_conditions_of_two_le hn2] at hst
    exact fun i ↦ hst.2.1 i (isPreferred_of_isIrregular hn2 hirr i)
  exact TableMatching.not_isPerfect_of_odd hodd μ hperf

/-- At a one-person table (`n = 1`), every preference profile is irregular. -/
theorem isIrregular_fin_one (π : PrefProfile 1) : IsIrregular π := by
  rw [isIrregular_iff]
  rcases PrefDir.eq_left_or_eq_right (π 0) with h | h
  · exact Or.inr fun i ↦ Subsingleton.elim i 0 ▸ h
  · exact Or.inl fun i ↦ Subsingleton.elim i 0 ▸ h

/-- At a one-person table (`n = 1`), the empty matching is stable under every preference profile. -/
theorem isStable_fin_one_emptyMatching (π : PrefProfile 1) :
    IsStable π TableMatching.emptyMatching :=
  isStable_of_eq_one rfl

/-- Counterexample at `n = 1` showing that the `3 ≤ n` hypothesis in
`not_exists_isStable_of_isIrregular_of_odd` cannot be omitted. -/
theorem exists_odd_isIrregular_isStable :
    ∃ (n : ℕ) (_ : NeZero n) (π : PrefProfile n) (μ : TableMatching n),
      Odd n ∧ IsIrregular π ∧ IsStable π μ :=
  ⟨1, inferInstance, fun _ ↦ .left, TableMatching.emptyMatching,
    odd_one, isIrregular_fin_one _, isStable_fin_one_emptyMatching _⟩

/-- The even-parity perfect matching on `2 * m` seats pairing `2k ↔ 2k + 1`. -/
def evenParityMatching (m : ℕ) [NeZero (2 * m)] : TableMatching (2 * m) where
  toFun i := if Even i.val then i + 1 else i - 1
  mem_neighbors_or_self i := by
    split_ifs
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  involutive i := by
    have hm : 1 ≤ m := by
      have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m)
      omega
    by_cases hev : Even i.val
    · have hlt : i.val + 1 < 2 * m := by
        obtain ⟨k, hk⟩ := hev
        omega
      have hnot : ¬ Even (i + 1).val := by
        rw [val_add_one_of_lt hlt]
        exact Nat.not_even_iff_odd.mpr hev.add_one
      simp [hev, hnot]
    · have hpos : 1 ≤ i.val := by
        by_contra h0
        exact hev ⟨0, by omega⟩
      have hev' : Even (i - 1).val := by
        rw [val_sub_one_of_pos hpos]
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev
        exact ⟨k, by omega⟩
      simp [hev, hev']

@[simp]
theorem evenParityMatching_apply (m : ℕ) [NeZero (2 * m)] (i : Fin (2 * m)) :
    evenParityMatching m i = if Even i.val then i + 1 else i - 1 := rfl

/-- The odd-parity perfect matching on `2 * m` seats pairing `2k + 1 ↔ 2k + 2`. -/
def oddParityMatching (m : ℕ) [NeZero (2 * m)] : TableMatching (2 * m) where
  toFun i := if Even i.val then i - 1 else i + 1
  mem_neighbors_or_self i := by
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  involutive i := by
    have hm : 1 ≤ m := by
      have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m)
      omega
    by_cases hev : Even i.val
    · by_cases hi0 : i.val = 0
      · have hi : i = 0 := Fin.ext hi0
        subst hi
        have hnot : ¬ Even ((-1 : Fin (2 * m))).val := by
          rw [neg_one_val_eq (by omega)]
          exact Nat.not_even_iff_odd.mpr ⟨m - 1, by omega⟩
        simp [hnot]
      · have hev' : ¬ Even (i - 1).val := by
          rw [val_sub_one_of_pos (by omega)]
          obtain ⟨k, hk⟩ := hev
          exact Nat.not_even_iff_odd.mpr ⟨k - 1, by omega⟩
        simp [hev, hev']
    · by_cases hlt : i.val + 1 < 2 * m
      · have hev' : Even (i + 1).val := by
          rw [val_add_one_of_lt hlt]
          exact (Nat.not_even_iff_odd.mp hev).add_one
        simp [hev, hev']
      · have hi_last : i.val + 1 = 2 * m := by
          have := i.isLt
          omega
        have hi_add_zero : (i + 1).val = 0 := by
          rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
            hi_last, Nat.mod_self]
        have hev' : Even (i + 1).val := hi_add_zero ▸ Even.zero
        simp [hev, hev']

@[simp]
theorem oddParityMatching_apply (m : ℕ) [NeZero (2 * m)] (i : Fin (2 * m)) :
    oddParityMatching m i = if Even i.val then i - 1 else i + 1 := rfl

theorem evenParityMatching_isPerfect (m : ℕ) [NeZero (2 * m)] :
    (evenParityMatching m).IsPerfect := by
  have hm : 1 ≤ m := by
    have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m)
    omega
  intro i
  rw [TableMatching.isUnmatched_iff, evenParityMatching_apply]
  split_ifs
  · exact add_one_ne_self_of_two_le' (by omega) i
  · exact sub_one_ne_self_of_two_le' (by omega) i

theorem oddParityMatching_isPerfect (m : ℕ) [NeZero (2 * m)] :
    (oddParityMatching m).IsPerfect := by
  have hm : 1 ≤ m := by
    have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m)
    omega
  intro i
  rw [TableMatching.isUnmatched_iff, oddParityMatching_apply]
  split_ifs
  · exact sub_one_ne_self_of_two_le' (by omega) i
  · exact add_one_ne_self_of_two_le' (by omega) i

private lemma eq_even_or_odd_parityMatching {m : ℕ} [NeZero (2 * m)]
    {μ : TableMatching (2 * m)} (hperf : μ.IsPerfect) :
    μ = evenParityMatching m ∨ μ = oddParityMatching m := by
  have hm : 1 ≤ m := by
    have h0 : 2 * m ≠ 0 := NeZero.ne (2 * m)
    omega
  have hn2 : 2 ≤ 2 * m := by omega
  rcases μ.apply_eq_sub_one_or_add_one_of_not_isUnmatched (hperf 0) with h0 | h0
  · right
    apply DFunLike.ext
    intro i
    obtain ⟨k, hk_eq, hk⟩ : ∃ k, i.val = k ∧ k < 2 * m := ⟨i.val, rfl, i.isLt⟩
    revert i hk_eq hk
    induction k with
    | zero =>
      intro i hi0 _
      have hi : i = 0 := Fin.ext hi0
      subst hi
      simpa using h0
    | succ k ih =>
      intro i hi_succ hik
      have hprev_lt : k < 2 * m := by omega
      let j : Fin (2 * m) := ⟨k, hprev_lt⟩
      have hj_add : j + 1 = i := by
        ext
        rw [val_add_one_of_lt (by omega)]
        exact hi_succ.symm
      have hi_sub : i - 1 = j := (eq_sub_of_add_eq hj_add).symm
      have hj_eq := ih j rfl hprev_lt
      by_cases hkev : Even k
      · have hnot : ¬ Even i.val := by
          rw [hi_succ]
          exact Nat.not_even_iff_odd.mpr hkev.add_one
        have hj_val : μ j = j - 1 := by simpa [j, hkev] using hj_eq
        have hi_eq : μ i = i + 1 := by
          rcases μ.apply_eq_sub_one_or_add_one_of_not_isUnmatched (hperf i) with h | h
          · have hj_to_i : j - 1 = i := by
              rw [← hj_val]
              exact (μ.apply_eq_iff).mp (hi_sub ▸ h)
            have hsub_add : j - 1 = j + 1 := hj_to_i.trans hj_add.symm
            calc μ i = i - 1 := h
              _ = j := hi_sub
              _ = (j - 1) + 1 := (sub_add_cancel j 1).symm
              _ = (j + 1) + 1 := by rw [hsub_add]
              _ = i + 1 := by rw [hj_add]
          · exact h
        simpa [hnot] using hi_eq
      · have hev : Even i.val := by
          rw [hi_succ]
          exact (Nat.not_even_iff_odd.mp hkev).add_one
        have hj_val : μ j = j + 1 := by simpa [j, hkev] using hj_eq
        have hi_eq : μ i = i - 1 := by
          rw [hi_sub]
          exact (μ.apply_eq_iff).mp (hj_val.trans hj_add)
        simpa [hev] using hi_eq
  · left
    apply DFunLike.ext
    intro i
    obtain ⟨k, hk_eq, hk⟩ : ∃ k, i.val = k ∧ k < 2 * m := ⟨i.val, rfl, i.isLt⟩
    revert i hk_eq hk
    induction k with
    | zero =>
      intro i hi0 _
      have hi : i = 0 := Fin.ext hi0
      subst hi
      simpa using h0
    | succ k ih =>
      intro i hi_succ hik
      have hprev_lt : k < 2 * m := by omega
      let j : Fin (2 * m) := ⟨k, hprev_lt⟩
      have hj_add : j + 1 = i := by
        ext
        rw [val_add_one_of_lt (by omega)]
        exact hi_succ.symm
      have hi_sub : i - 1 = j := (eq_sub_of_add_eq hj_add).symm
      have hj_eq := ih j rfl hprev_lt
      by_cases hkev : Even k
      · have hnot : ¬ Even i.val := by
          rw [hi_succ]
          exact Nat.not_even_iff_odd.mpr hkev.add_one
        have hj_val : μ j = j + 1 := by simpa [j, hkev] using hj_eq
        have hi_eq : μ i = i - 1 := by
          rw [hi_sub]
          exact (μ.apply_eq_iff).mp (hj_val.trans hj_add)
        simpa [hnot] using hi_eq
      · have hev : Even i.val := by
          rw [hi_succ]
          exact (Nat.not_even_iff_odd.mp hkev).add_one
        have hj_val : μ j = j - 1 := by simpa [j, hkev] using hj_eq
        have hi_eq : μ i = i + 1 := by
          rcases μ.apply_eq_sub_one_or_add_one_of_not_isUnmatched (hperf i) with h | h
          · have hj_to_i : j - 1 = i := by
              rw [← hj_val]
              exact (μ.apply_eq_iff).mp (hi_sub ▸ h)
            have hsub_add : j - 1 = j + 1 := hj_to_i.trans hj_add.symm
            calc μ i = i - 1 := h
              _ = j := hi_sub
              _ = (j - 1) + 1 := (sub_add_cancel j 1).symm
              _ = (j + 1) + 1 := by rw [hsub_add]
              _ = i + 1 := by rw [hj_add]
          · exact h
        simpa [hev] using hi_eq

/-- For an irregular profile on an even-sized table of size `2 * m ≥ 4` (`2 ≤ m`), there are
exactly two distinct stable matchings (`evenParityMatching m` and `oddParityMatching m`). -/
theorem card_isStable_of_isIrregular_of_two_mul {m : ℕ} [NeZero (2 * m)] (hm : 2 ≤ m)
    {π : PrefProfile (2 * m)} (hirr : IsIrregular π) :
    Fintype.card {μ : TableMatching (2 * m) // IsStable π μ} = 2 := by
  have hne : evenParityMatching m ≠ oddParityMatching m := by
    intro h
    have h0 : evenParityMatching m 0 = oddParityMatching m 0 := by rw [h]
    simp only [evenParityMatching_apply, oddParityMatching_apply, Fin.val_zero, Even.zero,
      ↓reduceIte, zero_add, zero_sub] at h0
    have hv : (1 : Fin (2 * m)).val = (-1 : Fin (2 * m)).val := congrArg Fin.val h0
    have hneg : ((-1 : Fin (2 * m))).val = 2 * m - 1 := neg_one_val_eq (n := 2 * m) (by omega)
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), hneg] at hv
    omega
  have hev_st : IsStable π (evenParityMatching m) :=
    (isStable_iff_isPerfect_of_isIrregular_of_even hirr ⟨m, two_mul m⟩ _).mpr
      (evenParityMatching_isPerfect m)
  have hodd_st : IsStable π (oddParityMatching m) :=
    (isStable_iff_isPerfect_of_isIrregular_of_even hirr ⟨m, two_mul m⟩ _).mpr
      (oddParityMatching_isPerfect m)
  rw [← Finset.card_univ, Finset.card_eq_two]
  refine ⟨⟨evenParityMatching m, hev_st⟩, ⟨oddParityMatching m, hodd_st⟩,
    fun h ↦ hne (congrArg Subtype.val h), ?_⟩
  ext ⟨μ, hst⟩
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hperf : μ.IsPerfect :=
    (isStable_iff_isPerfect_of_isIrregular_of_even hirr ⟨m, two_mul m⟩ μ).mp hst
  rcases eq_even_or_odd_parityMatching hperf with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

end IrregularProfiles

/-! ### 3. Explicit construction and uniqueness for regular profiles -/

section RegularProfiles

variable {n : ℕ} [NeZero n]

/-- Predicate determining whether seat `i` is matched to its right neighbor `i + 1` in the
unique stable matching of a regular preference profile `π`: `i` is ready to pair right
(`π i = .right ∨ Even (leftDistToRight π i)`) and `i + 1` is ready to pair left
(`π (i + 1) = .left ∨ Even (rightDistToLeft π (i + 1))`). -/
def ShouldPairRight (π : PrefProfile n) (i : Fin n) : Prop :=
  (π i = .right ∨ Even (leftDistToRight π i)) ∧
  (π (i + 1) = .left ∨ Even (rightDistToLeft π (i + 1)))

/-- Definitional unfolding of `ShouldPairRight`. -/
theorem shouldPairRight_def (π : PrefProfile n) (i : Fin n) :
    ShouldPairRight π i =
      ((π i = .right ∨ Even (leftDistToRight π i)) ∧
       (π (i + 1) = .left ∨ Even (rightDistToLeft π (i + 1)))) := rfl

/-- Decidability of `ShouldPairRight`. -/
instance instDecidablePredShouldPairRight (π : PrefProfile n) :
    DecidablePred (ShouldPairRight π) :=
  fun _ ↦ inferInstanceAs (Decidable ((_ ∨ _) ∧ (_ ∨ _)))

private lemma not_shouldPairRight_both {π : PrefProfile n} (hreg : IsRegular π) (i : Fin n) :
    ¬ (ShouldPairRight π (i - 1) ∧ ShouldPairRight π i) := by
  rintro ⟨⟨h1L, h1R⟩, ⟨h2L, h2R⟩⟩
  have sub_add_one : (i - 1) + 1 = i := sub_add_cancel i 1
  rw [sub_add_one] at h1R
  rcases PrefDir.eq_left_or_eq_right (π i) with hiL | hiR
  · rcases h2L with hiR' | hsev
    · exact absurd (hiL.symm.trans hiR') (by decide)
    · rcases PrefDir.eq_left_or_eq_right (π (i - 1)) with hsubL | hsubR
      · have hsev' : Even (leftDistToRight π (i - 1)) := by
          rcases h1L with h | h
          · exact absurd (hsubL.symm.trans h) (by decide)
          · exact h
        have hs_eq : leftDistToRight π i = leftDistToRight π (i - 1) + 1 := by
          simpa [sub_add_one] using hreg.leftDistToRight_add_one_of_eq_left hsubL
        rw [hs_eq] at hsev
        exact Nat.not_even_iff_odd.mpr hsev'.add_one hsev
      · have hs1 : leftDistToRight π i = 1 := by
          simpa [sub_add_one] using leftDistToRight_add_one_of_eq_right (π := π) (i := i - 1) hsubR
        rw [hs1] at hsev
        exact absurd hsev (by decide)
  · rcases h1R with hiL' | htev
    · exact absurd (hiR.symm.trans hiL') (by decide)
    · rcases PrefDir.eq_left_or_eq_right (π (i + 1)) with hi1L | hi1R
      · have ht1 : rightDistToLeft π i = 1 := rightDistToLeft_of_add_one_eq_left hi1L
        rw [ht1] at htev
        exact absurd htev (by decide)
      · have htev' : Even (rightDistToLeft π (i + 1)) := by
          rcases h2R with h | h
          · exact absurd (hi1R.symm.trans h) (by decide)
          · exact h
        have ht_eq : rightDistToLeft π i = rightDistToLeft π (i + 1) + 1 :=
          hreg.rightDistToLeft_of_add_one_eq_right hi1R
        rw [ht_eq] at htev
        exact Nat.not_even_iff_odd.mpr htev'.add_one htev

/-- Explicit unique stable matching $\mu_\pi$ for a regular preference profile `π`. -/
def uniqueStableMatching (π : PrefProfile n) (hreg : IsRegular π) : TableMatching n where
  toFun i :=
    if ShouldPairRight π i then i + 1
    else if ShouldPairRight π (i - 1) then i - 1
    else i
  mem_neighbors_or_self i := by
    split_ifs
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  involutive i := by
    by_cases hR : ShouldPairRight π i
    · have hL : ¬ ShouldPairRight π (i - 1) := fun h ↦ not_shouldPairRight_both hreg i ⟨h, hR⟩
      have hR' : ¬ ShouldPairRight π (i + 1) := fun h ↦
        not_shouldPairRight_both hreg (i + 1) ⟨by simpa using hR, h⟩
      simp [hR, hR']
    · by_cases hL : ShouldPairRight π (i - 1)
      · have hL' : ¬ ShouldPairRight π (i - 1 - 1) := fun h ↦
          not_shouldPairRight_both hreg (i - 1) ⟨h, hL⟩
        simp [hR, hL]
      · simp [hR, hL]

theorem uniqueStableMatching_apply (π : PrefProfile n) (hreg : IsRegular π) (i : Fin n) :
    uniqueStableMatching π hreg i =
      if ShouldPairRight π i then i + 1
      else if ShouldPairRight π (i - 1) then i - 1
      else i := rfl

@[simp]
theorem uniqueStableMatching_apply_of_shouldPairRight {π : PrefProfile n} (hreg : IsRegular π)
    {i : Fin n} (h : ShouldPairRight π i) :
    uniqueStableMatching π hreg i = i + 1 := by
  simp [uniqueStableMatching_apply, h]

theorem uniqueStableMatching_apply_of_shouldPairRight_sub_one {π : PrefProfile n}
    (hreg : IsRegular π) {i : Fin n} (h : ShouldPairRight π (i - 1)) :
    uniqueStableMatching π hreg i = i - 1 := by
  have hnot : ¬ ShouldPairRight π i := fun hR ↦ not_shouldPairRight_both hreg i ⟨h, hR⟩
  simp [uniqueStableMatching_apply, hnot, h]

theorem isUnmatched_uniqueStableMatching_iff_not_shouldPairRight {π : PrefProfile n}
    (hreg : IsRegular π) (i : Fin n) :
    (uniqueStableMatching π hreg).IsUnmatched i ↔
      ¬ ShouldPairRight π i ∧ ¬ ShouldPairRight π (i - 1) := by
  have hn2 : 2 ≤ n := two_le_of_isRegular hreg
  rw [TableMatching.isUnmatched_iff, uniqueStableMatching_apply]
  split_ifs with hR hL
  · simp [hR, add_one_ne_self_of_two_le' hn2 i]
  · simp [hR, hL, sub_one_ne_self_of_two_le' hn2 i]
  · simp [hR, hL]

/-- Person `i` is unmatched in the unique stable matching $\mu_\pi$ of a regular profile `π` if
and only if both $s_\pi(i)$ and $t_\pi(i)$ are even (`\label{lem:unmatched-conditions}`(i)). -/
theorem isUnmatched_uniqueStableMatching_iff {π : PrefProfile n} (hreg : IsRegular π) (i : Fin n) :
    (uniqueStableMatching π hreg).IsUnmatched i ↔
      Even (leftDistToRight π i) ∧ Even (rightDistToLeft π i) := by
  rw [isUnmatched_uniqueStableMatching_iff_not_shouldPairRight]
  have sub_add_one : (i - 1) + 1 = i := sub_add_cancel i 1
  constructor
  · rintro ⟨hnR, hnL⟩
    have h1 : Even (leftDistToRight π i) ∧ (π i = .right ∨ Even (leftDistToRight π i)) := by
      rcases PrefDir.eq_left_or_eq_right (π i) with hiL | hiR
      · have hnotL : ¬ (π (i - 1) = .right ∨ Even (leftDistToRight π (i - 1))) := fun h ↦
          hnL ⟨h, Or.inl (by simpa [sub_add_one] using hiL)⟩
        push Not at hnotL
        have hsubL : π (i - 1) = .left := PrefDir.ne_right_iff_eq_left.mp hnotL.1
        have hs_eq : leftDistToRight π i = leftDistToRight π (i - 1) + 1 := by
          simpa [sub_add_one] using hreg.leftDistToRight_add_one_of_eq_left hsubL
        have hsev : Even (leftDistToRight π i) :=
          hs_eq ▸ hnotL.2.add_one
        exact ⟨hsev, Or.inr hsev⟩
      · have hnotR : ¬ (π (i + 1) = .left ∨ Even (rightDistToLeft π (i + 1))) := fun h ↦
          hnR ⟨Or.inl hiR, h⟩
        push Not at hnotR
        have hi1R : π (i + 1) = .right := PrefDir.ne_left_iff_eq_right.mp hnotR.1
        have htev : Even (rightDistToLeft π i) := by
          rw [hreg.rightDistToLeft_of_add_one_eq_right hi1R]
          exact hnotR.2.add_one
        have hnotL : ¬ (π (i - 1) = .right ∨ Even (leftDistToRight π (i - 1))) := fun h ↦
          hnL ⟨h, Or.inr (by simpa [sub_add_one] using htev)⟩
        push Not at hnotL
        have hsubL : π (i - 1) = .left := PrefDir.ne_right_iff_eq_left.mp hnotL.1
        have hs_eq : leftDistToRight π i = leftDistToRight π (i - 1) + 1 := by
          simpa [sub_add_one] using hreg.leftDistToRight_add_one_of_eq_left hsubL
        have hsev : Even (leftDistToRight π i) :=
          hs_eq ▸ hnotL.2.add_one
        exact ⟨hsev, Or.inl hiR⟩
    have hnotR : ¬ (π (i + 1) = .left ∨ Even (rightDistToLeft π (i + 1))) := fun h ↦
      hnR ⟨h1.2, h⟩
    push Not at hnotR
    have hi1R : π (i + 1) = .right := PrefDir.ne_left_iff_eq_right.mp hnotR.1
    refine ⟨h1.1, ?_⟩
    rw [hreg.rightDistToLeft_of_add_one_eq_right hi1R]
    exact hnotR.2.add_one
  · rintro ⟨hsev, htev⟩
    have hs_ne : leftDistToRight π i ≠ 1 := by
      intro h1
      rw [h1] at hsev
      exact absurd hsev (by decide)
    have ht_ne : rightDistToLeft π i ≠ 1 := by
      intro h1
      rw [h1] at htev
      exact absurd htev (by decide)
    have hnot_pref : ¬ IsPreferred π i := by
      rw [isPreferred_iff_dist_eq_one hreg i]
      exact not_or.mpr ⟨hs_ne, ht_ne⟩
    rw [isPreferred_iff_of_two_le (two_le_of_isRegular hreg), not_or] at hnot_pref
    have hsubL : π (i - 1) = .left := PrefDir.ne_right_iff_eq_left.mp hnot_pref.1
    have hi1R : π (i + 1) = .right := PrefDir.ne_left_iff_eq_right.mp hnot_pref.2
    have hs_eq : leftDistToRight π i = leftDistToRight π (i - 1) + 1 := by
      simpa [sub_add_one] using hreg.leftDistToRight_add_one_of_eq_left hsubL
    have ht_eq : rightDistToLeft π i = rightDistToLeft π (i + 1) + 1 :=
      hreg.rightDistToLeft_of_add_one_eq_right hi1R
    have hsodd_prev : Odd (leftDistToRight π (i - 1)) := by
      rw [hs_eq] at hsev
      exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hsev)
    have htodd_next : Odd (rightDistToLeft π (i + 1)) := by
      rw [ht_eq] at htev
      exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp htev)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h.2 with hL | hE
      · exact absurd (hi1R.symm.trans hL) (by decide)
      · exact Nat.not_even_iff_odd.mpr htodd_next hE
    · rcases h.1 with hR | hE
      · exact absurd (hsubL.symm.trans hR) (by decide)
      · exact Nat.not_even_iff_odd.mpr hsodd_prev hE

/-- For any regular preference profile `π`, `uniqueStableMatching π hreg` is stable. -/
theorem isStable_uniqueStableMatching {π : PrefProfile n} (hreg : IsRegular π) :
    IsStable π (uniqueStableMatching π hreg) := by
  have hn2 : 2 ≤ n := two_le_of_isRegular hreg
  rw [isStable_iff_conditions_of_two_le hn2]
  refine ⟨?_, ?_, ?_⟩
  · intro i ⟨hR, hL⟩
    exact uniqueStableMatching_apply_of_shouldPairRight hreg ⟨Or.inl hR, Or.inl hL⟩
  · intro i hpref hunm
    rw [isUnmatched_uniqueStableMatching_iff hreg i] at hunm
    rw [isPreferred_iff_dist_eq_one hreg i] at hpref
    rcases hpref with hs1 | ht1
    · rw [hs1] at hunm
      exact absurd hunm.1 (by decide)
    · rw [ht1] at hunm
      exact absurd hunm.2 (by decide)
  · intro i ⟨hi, hi1⟩
    rw [isUnmatched_uniqueStableMatching_iff hreg i] at hi
    rw [isUnmatched_uniqueStableMatching_iff hreg (i + 1)] at hi1
    have hs_ne : leftDistToRight π (i + 1) ≠ 1 := by
      intro h1
      rw [h1] at hi1
      exact absurd hi1.1 (by decide)
    have hnot_pref : ¬ IsPreferred π (i + 1) := by
      rw [isPreferred_iff_dist_eq_one hreg (i + 1)]
      refine not_or.mpr ⟨hs_ne, fun ht1 ↦ ?_⟩
      rw [ht1] at hi1
      exact absurd hi1.2 (by decide)
    rw [isPreferred_iff_of_two_le hn2, not_or] at hnot_pref
    have hiL : π i = .left := by
      have : π ((i + 1) - 1) ≠ .right := hnot_pref.1
      rw [add_sub_cancel_right] at this
      exact PrefDir.ne_right_iff_eq_left.mp this
    have hs_eq : leftDistToRight π (i + 1) = leftDistToRight π i + 1 :=
      hreg.leftDistToRight_add_one_of_eq_left hiL
    rw [hs_eq] at hi1
    exact Nat.not_even_iff_odd.mpr hi.1.add_one hi1.1

private lemma eq_two_of_two_eq_zero (hn2 : 2 ≤ n) (h2 : (2 : Fin n) = 0) :
    n = 2 := by
  have hv : ((2 : Fin n)).val = (0 : Fin n).val := by rw [h2]
  rw [Fin.val_zero] at hv
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · rfl
  · have h2val : ((2 : Fin n)).val = 2 := by
      change 2 % n = 2
      exact Nat.mod_eq_of_lt hn3
    omega

private lemma not_apply_eq_sub_one_of_even_leftDistToRight {π : PrefProfile n} (hreg : IsRegular π)
    {μ : TableMatching n} (hst : IsStable π μ) :
    ∀ s : ℕ, ∀ i : Fin n, π i = .left → leftDistToRight π i = s → Even s → μ i ≠ i - 1 := by
  have hn2 : 2 ≤ n := two_le_of_isRegular hreg
  have hcond := (isStable_iff_conditions_of_two_le hn2).mp hst
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i hiL hs_eq hsev
    have hs1 : 1 ≤ leftDistToRight π i := hreg.leftDistToRight_pos i
    have hs2 : 2 ≤ s := by
      rcases eq_or_lt_of_le (hs_eq ▸ hs1) with rfl | hgt
      · exact absurd hsev (by decide)
      · omega
    have hsubL : π (i - 1) = .left := by
      simpa using apply_sub_of_lt_leftDistToRight (π := π) (i := i) le_rfl (by omega)
    have hs_prev : leftDistToRight π i = leftDistToRight π (i - 1) + 1 := by
      simpa [sub_add_cancel] using hreg.leftDistToRight_add_one_of_eq_left hsubL
    by_cases hs_two : s = 2
    · have hsub2R : π (i - 1 - 1) = .right := by
        have h2 : π (i - ((2 : ℕ) : Fin n)) = .right := by
          rw [← hs_two, ← hs_eq]
          exact hreg.apply_sub_leftDistToRight i
        rwa [sub_one_sub_one_eq_sub_two i]
      have hnat : IsNaturalPair π (i - 1 - 1) :=
        ⟨hsub2R, by simpa [sub_add_cancel] using hsubL⟩
      have hpair : μ (i - 1 - 1) = i - 1 := by
        simpa [sub_add_cancel] using hcond.1 (i - 1 - 1) hnat
      intro heq
      have hsub1 : μ (i - 1) = i := (μ.apply_eq_iff).mp heq
      have hsub1' : μ (i - 1) = i - 1 - 1 := (μ.apply_eq_iff).mp hpair
      rw [hsub1] at hsub1'
      have h2zero : (2 : Fin n) = 0 := by
        have hsub2 : i - (2 : Fin n) = i := (sub_one_sub_one_eq_sub_two i).symm.trans hsub1'.symm
        exact sub_eq_self.mp hsub2
      have hn2_eq : n = 2 := eq_two_of_two_eq_zero hn2 h2zero
      subst hn2_eq
      rw [fin_two_sub_two i] at hsub2R
      exact absurd (hiL.symm.trans hsub2R) (by decide)
    · have hs4 : 4 ≤ s := by
        obtain ⟨k, hk⟩ := hsev
        omega
      have hsub2L : π (i - 1 - 1) = .left := by
        have hlt : 2 < leftDistToRight π i := by omega
        have h2 : π (i - ((2 : ℕ) : Fin n)) = .left :=
          apply_sub_of_lt_leftDistToRight (k := 2) (by decide) hlt
        rwa [sub_one_sub_one_eq_sub_two i]
      have hs_prev2 : leftDistToRight π (i - 1) = leftDistToRight π (i - 1 - 1) + 1 := by
        simpa [sub_add_cancel] using hreg.leftDistToRight_add_one_of_eq_left hsub2L
      have hne_sub3 : μ (i - 1 - 1) ≠ i - 1 - 1 - 1 :=
        ih (s - 2) (by omega) (i - 1 - 1) hsub2L (by omega)
          (by obtain ⟨k, hk⟩ := hsev; exact ⟨k - 1, by omega⟩)
      have hpref_sub2 : IsPreferred π (i - 1 - 1) := by
        rw [isPreferred_iff_of_two_le hn2]
        exact Or.inr (by simpa [sub_add_cancel] using hsubL)
      have hnot_unm : ¬ μ.IsUnmatched (i - 1 - 1) := hcond.2.1 (i - 1 - 1) hpref_sub2
      rcases μ.apply_eq_sub_one_or_add_one_of_not_isUnmatched hnot_unm with h | h
      · exact absurd h hne_sub3
      · rw [sub_add_cancel] at h
        intro heq
        have hsub1 : μ (i - 1) = i := (μ.apply_eq_iff).mp heq
        have hsub1' : μ (i - 1) = i - 1 - 1 := (μ.apply_eq_iff).mp h
        rw [hsub1] at hsub1'
        have h2zero : (2 : Fin n) = 0 := by
          have hsub2 : i - (2 : Fin n) = i := (sub_one_sub_one_eq_sub_two i).symm.trans hsub1'.symm
          exact sub_eq_self.mp hsub2
        have hs_le : s ≤ n := hs_eq ▸ leftDistToRight_le π i
        have hn2_eq : n = 2 := eq_two_of_two_eq_zero hn2 h2zero
        omega

private lemma not_apply_eq_add_one_of_even_rightDistToLeft {π : PrefProfile n} (hreg : IsRegular π)
    {μ : TableMatching n} (hst : IsStable π μ) :
    ∀ t : ℕ, ∀ j : Fin n, π j = .right → rightDistToLeft π j = t → Even t → μ j ≠ j + 1 := by
  have hn2 : 2 ≤ n := two_le_of_isRegular hreg
  have hcond := (isStable_iff_conditions_of_two_le hn2).mp hst
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro j hjR ht_eq htev
    have ht1 : 1 ≤ rightDistToLeft π j := hreg.rightDistToLeft_pos j
    have ht2 : 2 ≤ t := by
      rcases eq_or_lt_of_le (ht_eq ▸ ht1) with rfl | hgt
      · exact absurd htev (by decide)
      · omega
    have haddR : π (j + 1) = .right := by
      simpa using apply_add_of_lt_rightDistToLeft (π := π) (i := j) le_rfl (by omega)
    have ht_next : rightDistToLeft π j = rightDistToLeft π (j + 1) + 1 :=
      hreg.rightDistToLeft_of_add_one_eq_right haddR
    by_cases ht_two : t = 2
    · have hadd2L : π (j + 1 + 1) = .left := by
        have h2 : π (j + ((2 : ℕ) : Fin n)) = .left := by
          rw [← ht_two, ← ht_eq]
          exact hreg.apply_add_rightDistToLeft j
        rwa [add_one_add_one_eq_add_two j]
      have hnat : IsNaturalPair π (j + 1) := ⟨haddR, hadd2L⟩
      have hpair : μ (j + 1) = j + 1 + 1 := hcond.1 (j + 1) hnat
      intro heq
      have hadd1 : μ (j + 1) = j := (μ.apply_eq_iff).mp heq
      rw [hadd1] at hpair
      have h2zero : (2 : Fin n) = 0 := by
        have heq2 : j + (2 : Fin n) = j := (add_one_add_one_eq_add_two j).symm.trans hpair.symm
        exact add_eq_left.mp heq2
      have hn2_eq : n = 2 := eq_two_of_two_eq_zero hn2 h2zero
      subst hn2_eq
      rw [fin_two_add_two j] at hadd2L
      exact absurd (hjR.symm.trans hadd2L) (by decide)
    · have ht4 : 4 ≤ t := by
        obtain ⟨k, hk⟩ := htev
        omega
      have hadd2R : π (j + 1 + 1) = .right := by
        have hlt : 2 < rightDistToLeft π j := by omega
        have h2 : π (j + ((2 : ℕ) : Fin n)) = .right :=
          apply_add_of_lt_rightDistToLeft (k := 2) (by decide) hlt
        rwa [add_one_add_one_eq_add_two j]
      have ht_next2 : rightDistToLeft π (j + 1) = rightDistToLeft π (j + 1 + 1) + 1 :=
        hreg.rightDistToLeft_of_add_one_eq_right hadd2R
      have hne_add3 : μ (j + 1 + 1) ≠ j + 1 + 1 + 1 :=
        ih (t - 2) (by omega) (j + 1 + 1) hadd2R (by omega)
          (by obtain ⟨k, hk⟩ := htev; exact ⟨k - 1, by omega⟩)
      have hpref_add2 : IsPreferred π (j + 1 + 1) := by
        rw [isPreferred_iff_of_two_le hn2]
        exact Or.inl (by simpa [add_sub_cancel_right] using haddR)
      have hnot_unm : ¬ μ.IsUnmatched (j + 1 + 1) := hcond.2.1 (j + 1 + 1) hpref_add2
      rcases μ.apply_eq_sub_one_or_add_one_of_not_isUnmatched hnot_unm with h | h
      · rw [add_sub_cancel_right] at h
        intro heq
        have hadd1 : μ (j + 1) = j := (μ.apply_eq_iff).mp heq
        have hadd1' : μ (j + 1) = j + 1 + 1 := (μ.apply_eq_iff).mp h
        rw [hadd1] at hadd1'
        have h2zero : (2 : Fin n) = 0 := by
          have heq2 : j + (2 : Fin n) = j := (add_one_add_one_eq_add_two j).symm.trans hadd1'.symm
          exact add_eq_left.mp heq2
        have ht_le : t ≤ n := ht_eq ▸ rightDistToLeft_le π j
        have hn2_eq : n = 2 := eq_two_of_two_eq_zero hn2 h2zero
        omega
      · exact absurd h hne_add3

private lemma apply_eq_sub_one_of_odd_leftDistToRight {π : PrefProfile n} (hreg : IsRegular π)
    {μ : TableMatching n} (hst : IsStable π μ) {j : Fin n} (hjL : π j = .left)
    (hsodd : Odd (leftDistToRight π j)) : μ j = j - 1 := by
  have hn2 : 2 ≤ n := two_le_of_isRegular hreg
  have hcond := (isStable_iff_conditions_of_two_le hn2).mp hst
  rcases PrefDir.eq_left_or_eq_right (π (j - 1)) with hsubL | hsubR
  · have hs_eq : leftDistToRight π j = leftDistToRight π (j - 1) + 1 := by
      simpa [sub_add_cancel] using hreg.leftDistToRight_add_one_of_eq_left hsubL
    have hsev : Even (leftDistToRight π (j - 1)) := by
      rw [hs_eq] at hsodd
      exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hsodd)
    have hne : μ (j - 1) ≠ j - 1 - 1 :=
      not_apply_eq_sub_one_of_even_leftDistToRight hreg hst _ (j - 1) hsubL rfl hsev
    have hpref : IsPreferred π (j - 1) := by
      rw [isPreferred_iff_of_two_le hn2]
      exact Or.inr (by simpa [sub_add_cancel] using hjL)
    rcases μ.apply_eq_sub_one_or_add_one_of_not_isUnmatched (hcond.2.1 (j - 1) hpref) with h | h
    · exact absurd h hne
    · rw [sub_add_cancel] at h
      exact (μ.apply_eq_iff).mp h
  · have hnat : IsNaturalPair π (j - 1) := ⟨hsubR, by simpa [sub_add_cancel] using hjL⟩
    have hpair : μ (j - 1) = j := by
      simpa [sub_add_cancel] using hcond.1 (j - 1) hnat
    exact (μ.apply_eq_iff).mp hpair

private lemma apply_eq_add_one_of_odd_rightDistToLeft {π : PrefProfile n} (hreg : IsRegular π)
    {μ : TableMatching n} (hst : IsStable π μ) {j : Fin n} (hjR : π j = .right)
    (htodd : Odd (rightDistToLeft π j)) : μ j = j + 1 := by
  have hn2 : 2 ≤ n := two_le_of_isRegular hreg
  have hcond := (isStable_iff_conditions_of_two_le hn2).mp hst
  rcases PrefDir.eq_left_or_eq_right (π (j + 1)) with haddL | haddR
  · exact hcond.1 j ⟨hjR, haddL⟩
  · have ht_eq : rightDistToLeft π j = rightDistToLeft π (j + 1) + 1 :=
      hreg.rightDistToLeft_of_add_one_eq_right haddR
    have htev : Even (rightDistToLeft π (j + 1)) := by
      rw [ht_eq] at htodd
      exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp htodd)
    have hne : μ (j + 1) ≠ j + 1 + 1 :=
      not_apply_eq_add_one_of_even_rightDistToLeft hreg hst _ (j + 1) haddR rfl htev
    have hpref : IsPreferred π (j + 1) := by
      rw [isPreferred_iff_of_two_le hn2]
      exact Or.inl (by simpa [add_sub_cancel_right] using hjR)
    rcases μ.apply_eq_sub_one_or_add_one_of_not_isUnmatched (hcond.2.1 (j + 1) hpref) with h | h
    · rw [add_sub_cancel_right] at h
      exact (μ.apply_eq_iff).mp h
    · exact absurd h hne

/-- Every stable matching under a regular preference profile `π` equals
`uniqueStableMatching π hreg`. -/
theorem eq_uniqueStableMatching_of_isStable {π : PrefProfile n} (hreg : IsRegular π)
    {μ : TableMatching n} (hst : IsStable π μ) :
    μ = uniqueStableMatching π hreg := by
  have hn2 : 2 ≤ n := two_le_of_isRegular hreg
  have hcond := (isStable_iff_conditions_of_two_le hn2).mp hst
  have hpair : ∀ i : Fin n, ShouldPairRight π i → μ i = i + 1 := by
    intro i ⟨hL, hR⟩
    rcases PrefDir.eq_left_or_eq_right (π i) with hiL | hiR <;>
      rcases PrefDir.eq_left_or_eq_right (π (i + 1)) with hi1L | hi1R
    · have hsev : Even (leftDistToRight π i) := by
        rcases hL with h | h
        · exact absurd (hiL.symm.trans h) (by decide)
        · exact h
      have hne : μ i ≠ i - 1 :=
        not_apply_eq_sub_one_of_even_leftDistToRight hreg hst _ i hiL rfl hsev
      have hpref : IsPreferred π i := by
        rw [isPreferred_iff_of_two_le hn2]
        exact Or.inr hi1L
      rcases μ.apply_eq_sub_one_or_add_one_of_not_isUnmatched (hcond.2.1 i hpref) with h | h
      · exact absurd h hne
      · exact h
    · have hsev : Even (leftDistToRight π i) := by
        rcases hL with h | h
        · exact absurd (hiL.symm.trans h) (by decide)
        · exact h
      have htev : Even (rightDistToLeft π (i + 1)) := by
        rcases hR with h | h
        · exact absurd (hi1R.symm.trans h) (by decide)
        · exact h
      have hne_i : μ i ≠ i - 1 :=
        not_apply_eq_sub_one_of_even_leftDistToRight hreg hst _ i hiL rfl hsev
      have hne_i1 : μ (i + 1) ≠ i + 1 + 1 :=
        not_apply_eq_add_one_of_even_rightDistToLeft hreg hst _ (i + 1) hi1R rfl htev
      by_cases hunm : μ.IsUnmatched i
      · have hnot_unm1 : ¬ μ.IsUnmatched (i + 1) := fun h1 ↦ hcond.2.2 i ⟨hunm, h1⟩
        rcases μ.apply_eq_sub_one_or_add_one_of_not_isUnmatched hnot_unm1 with h | h
        · rw [add_sub_cancel_right] at h
          exact (μ.apply_eq_iff).mp h
        · exact absurd h hne_i1
      · rcases μ.apply_eq_sub_one_or_add_one_of_not_isUnmatched hunm with h | h
        · exact absurd h hne_i
        · exact h
    · exact hcond.1 i ⟨hiR, hi1L⟩
    · have htev : Even (rightDistToLeft π (i + 1)) := by
        rcases hR with h | h
        · exact absurd (hi1R.symm.trans h) (by decide)
        · exact h
      have hne : μ (i + 1) ≠ i + 1 + 1 :=
        not_apply_eq_add_one_of_even_rightDistToLeft hreg hst _ (i + 1) hi1R rfl htev
      have hpref : IsPreferred π (i + 1) := by
        rw [isPreferred_iff_of_two_le hn2]
        exact Or.inl (by simpa [add_sub_cancel_right] using hiR)
      rcases μ.apply_eq_sub_one_or_add_one_of_not_isUnmatched (hcond.2.1 (i + 1) hpref) with h | h
      · rw [add_sub_cancel_right] at h
        exact (μ.apply_eq_iff).mp h
      · exact absurd h hne
  apply DFunLike.ext
  intro i
  rw [uniqueStableMatching_apply]
  split_ifs with hR hL
  · exact hpair i hR
  · exact (μ.apply_eq_iff).mp ((hpair (i - 1) hL).trans (sub_add_cancel i 1))
  · have hunm_unique : (uniqueStableMatching π hreg).IsUnmatched i :=
      (isUnmatched_uniqueStableMatching_iff_not_shouldPairRight hreg i).mpr ⟨hR, hL⟩
    obtain ⟨hsev, htev⟩ := (isUnmatched_uniqueStableMatching_iff hreg i).mp hunm_unique
    have hnot_pref : ¬ IsPreferred π i := by
      rw [isPreferred_iff_dist_eq_one hreg i]
      refine not_or.mpr ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
      · rw [h1] at hsev; exact absurd hsev (by decide)
      · rw [h1] at htev; exact absurd htev (by decide)
    rw [isPreferred_iff_of_two_le hn2, not_or] at hnot_pref
    have hsubL : π (i - 1) = .left := PrefDir.ne_right_iff_eq_left.mp hnot_pref.1
    have hi1R : π (i + 1) = .right := PrefDir.ne_left_iff_eq_right.mp hnot_pref.2
    have hsodd_prev : Odd (leftDistToRight π (i - 1)) := by
      have hs_eq : leftDistToRight π i = leftDistToRight π (i - 1) + 1 := by
        simpa [sub_add_cancel] using hreg.leftDistToRight_add_one_of_eq_left hsubL
      rw [hs_eq] at hsev
      exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hsev)
    have htodd_next : Odd (rightDistToLeft π (i + 1)) := by
      have ht_eq : rightDistToLeft π i = rightDistToLeft π (i + 1) + 1 :=
        hreg.rightDistToLeft_of_add_one_eq_right hi1R
      rw [ht_eq] at htev
      exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp htev)
    by_contra hunm
    rcases μ.apply_eq_sub_one_or_add_one_of_not_isUnmatched hunm with h | h
    · have hprev_eq := apply_eq_sub_one_of_odd_leftDistToRight hreg hst hsubL hsodd_prev
      have hprev_i : μ (i - 1) = i := (μ.apply_eq_iff).mp h
      rw [hprev_eq] at hprev_i
      have h2zero : (2 : Fin n) = 0 := by
        have hsub2 : i - (2 : Fin n) = i := (sub_one_sub_one_eq_sub_two i).symm.trans hprev_i
        exact sub_eq_self.mp hsub2
      have hn2_eq : n = 2 := eq_two_of_two_eq_zero hn2 h2zero
      subst hn2_eq
      rw [fin_two_sub_one_eq_add_one i] at hsubL
      exact absurd (hsubL.symm.trans hi1R) (by decide)
    · have hnext_eq := apply_eq_add_one_of_odd_rightDistToLeft hreg hst hi1R htodd_next
      have hnext_i : μ (i + 1) = i := (μ.apply_eq_iff).mp h
      rw [hnext_eq] at hnext_i
      have h2zero : (2 : Fin n) = 0 := by
        have heq2 : i + (2 : Fin n) = i := (add_one_add_one_eq_add_two i).symm.trans hnext_i
        exact add_eq_left.mp heq2
      have hn2_eq : n = 2 := eq_two_of_two_eq_zero hn2 h2zero
      subst hn2_eq
      rw [fin_two_sub_one_eq_add_one i] at hsubL
      exact absurd (hsubL.symm.trans hi1R) (by decide)

/-- Every regular preference profile `π` admits a unique stable matching
(`\label{prop:stable}`(i)). -/
theorem existsUnique_isStable_of_isRegular {π : PrefProfile n} (hreg : IsRegular π) :
    ∃! μ : TableMatching n, IsStable π μ :=
  ⟨uniqueStableMatching π hreg, isStable_uniqueStableMatching hreg,
    fun _ hst ↦ eq_uniqueStableMatching_of_isStable hreg hst⟩

/-- At a two-person table (`n = 2`), every preference profile admits a unique stable matching
(pairing `0 ↔ 1`), because `evenParityMatching 1 = oddParityMatching 1`. -/
theorem card_isStable_fin_two (π : PrefProfile 2) :
    Fintype.card {μ : TableMatching 2 // IsStable π μ} = 1 := by
  by_cases hreg : IsRegular π
  · obtain ⟨μ₀, hst₀, huniq⟩ := existsUnique_isStable_of_isRegular hreg
    rw [← Finset.card_univ, Finset.card_eq_one]
    refine ⟨⟨μ₀, hst₀⟩, ?_⟩
    ext ⟨μ, hst⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (huniq μ hst)
  · have hirr : IsIrregular π := hreg
    have hev_st : IsStable π (evenParityMatching 1) :=
      (isStable_iff_isPerfect_of_isIrregular_of_even hirr ⟨1, rfl⟩ _).mpr
        (evenParityMatching_isPerfect 1)
    have hpar_eq : oddParityMatching 1 = evenParityMatching 1 := by
      apply DFunLike.ext
      intro i
      fin_cases i <;> decide
    rw [← Finset.card_univ, Finset.card_eq_one]
    refine ⟨⟨evenParityMatching 1, hev_st⟩, ?_⟩
    ext ⟨μ, hst⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    have hperf : μ.IsPerfect :=
      (isStable_iff_isPerfect_of_isIrregular_of_even hirr ⟨1, rfl⟩ μ).mp hst
    rcases eq_even_or_odd_parityMatching (m := 1) hperf with h | h
    · exact Subtype.ext h
    · exact Subtype.ext (h.trans hpar_eq)

end RegularProfiles

end Papers.arxiv_2411_09716
