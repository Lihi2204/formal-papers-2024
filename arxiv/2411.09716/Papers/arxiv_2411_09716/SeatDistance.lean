module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Peng, "Stable Tables",
   arXiv:2411.09716 (v1), https://arxiv.org/abs/2411.09716 (2024). Original paper copyright (c)
   2024 Kenny Peng, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2411_09716.Model

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Stable Tables: Directional Seat Distances and Natural-Pair Spacing

This module formalizes the directional seat-distance functions $s_\pi(i)$ and $t_\pi(i)$ from
Section 4 of Kenny Peng, *"Stable Tables"* (`arXiv:2411.09716v1`), together with natural-pair
spacing and the even-spacing predicate from Section 6.

## Main declarations

- **Directional seat distances**:
  - `Papers.«arxiv-2411.09716».leftDistToRight`: minimal positive step count $s_\pi(i) \ge 1$ to
    the left of seat `i` until a seat preferring `.right` (`0` if none exists).
  - `Papers.«arxiv-2411.09716».rightDistToLeft`: minimal positive step count $t_\pi(i) \ge 1$ to
    the right of seat `i` until a seat preferring `.left` (`0` if none exists).
  - `Papers.«arxiv-2411.09716».leftDistToRight_eq_iff`,
    `Papers.«arxiv-2411.09716».rightDistToLeft_eq_iff`: first-hit minimality characterizations.
  - `Papers.«arxiv-2411.09716».isPreferred_iff_dist_eq_one`: a seat in a regular profile is
    preferred if and only if $s_\pi(i) = 1$ or $t_\pi(i) = 1$.
- **Natural-pair spacing**:
  - `Papers.«arxiv-2411.09716».nextNaturalPairDist`: minimal positive clockwise step count from a
    natural pair `(a, a + 1)` to the next natural pair.
  - `Papers.«arxiv-2411.09716».naturalPairGap`: number of seats strictly between consecutive
    natural pairs.
  - `Papers.«arxiv-2411.09716».IsEvenSpaced`: predicate asserting that every consecutive gap
    between natural pairs has even length.
  - `Papers.«arxiv-2411.09716».exampleRRLLLRLRRR`,
    `Papers.«arxiv-2411.09716».exampleLRLLRRLLRR`: ten-person even-spaced benchmark profiles.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.09716v1`):

- Section 4 (lines 296–297): directional distances `leftDistToRight` ($s_\pi(i)$),
  `rightDistToLeft` ($t_\pi(i)$), and `isPreferred_iff_dist_eq_one`.
- Section 6 (lines 372–377): `nextNaturalPairDist`, `naturalPairGap`,
  `IsEvenSpaced`, and the ten-seat even-spaced examples `exampleRRLLLRLRRR` and
  `exampleLRLLRRLLRR`.
-/

public section

namespace Papers.arxiv_2411_09716

open scoped Fin.NatCast

section SeatDistances

variable {n : ℕ} [NeZero n]

/-! ### 1. Left and right directional distances $s_\pi(i)$ and $t_\pi(i)$ -/

/-- A positive step count to the left from `i` hits preference `d` if and only if some seat around
the table has preference `d`. -/
theorem exists_sub_eq_iff (π : PrefProfile n) (i : Fin n) (d : PrefDir) :
    (∃ k : ℕ, 1 ≤ k ∧ π (i - (k : Fin n)) = d) ↔ ∃ j : Fin n, π j = d := by
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨i - (k : Fin n), hk⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  by_cases hij : i - j = 0
  · refine ⟨n, Nat.pos_of_neZero n, ?_⟩
    have hji : i = j := sub_eq_zero.mp hij
    simpa [hji] using hj
  · refine ⟨(i - j).val, Nat.pos_of_ne_zero fun h0 ↦ hij (Fin.ext h0), ?_⟩
    simpa [Fin.cast_val_eq_self] using hj

/-- A positive step count to the right from `i` hits preference `d` if and only if some seat around
the table has preference `d`. -/
theorem exists_add_eq_iff (π : PrefProfile n) (i : Fin n) (d : PrefDir) :
    (∃ k : ℕ, 1 ≤ k ∧ π (i + (k : Fin n)) = d) ↔ ∃ j : Fin n, π j = d := by
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨i + (k : Fin n), hk⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  by_cases hij : j - i = 0
  · refine ⟨n, Nat.pos_of_neZero n, ?_⟩
    have hji : j = i := sub_eq_zero.mp hij
    simpa [← hji] using hj
  · refine ⟨(j - i).val, Nat.pos_of_ne_zero fun h0 ↦ hij (Fin.ext h0), ?_⟩
    simpa [Fin.cast_val_eq_self] using hj

/-- Computable decidability of the existence of a right-preferring seat at positive left distance
from `i`. -/
instance instDecidableExistsSubEq (π : PrefProfile n) (i : Fin n) (d : PrefDir) :
    Decidable (∃ k : ℕ, 1 ≤ k ∧ π (i - (k : Fin n)) = d) :=
  decidable_of_iff (∃ j : Fin n, π j = d) (exists_sub_eq_iff π i d).symm

/-- Computable decidability of the existence of a left-preferring seat at positive right distance
from `i`. -/
instance instDecidableExistsAddEq (π : PrefProfile n) (i : Fin n) (d : PrefDir) :
    Decidable (∃ k : ℕ, 1 ≤ k ∧ π (i + (k : Fin n)) = d) :=
  decidable_of_iff (∃ j : Fin n, π j = d) (exists_add_eq_iff π i d).symm

/-- Number of seats $s_\pi(i) \ge 1$ to the left of `i` until the first seat preferring its right
neighbor (`0` if no seat prefers `.right`). -/
@[expose] def leftDistToRight (π : PrefProfile n) (i : Fin n) : ℕ :=
  if h : ∃ k : ℕ, 1 ≤ k ∧ π (i - (k : Fin n)) = .right then Nat.find h else 0

/-- Definitional unfolding of `leftDistToRight`. -/
theorem leftDistToRight_def (π : PrefProfile n) (i : Fin n) :
    leftDistToRight π i =
      if h : ∃ k : ℕ, 1 ≤ k ∧ π (i - (k : Fin n)) = .right then Nat.find h else 0 := rfl

/-- Number of seats $t_\pi(i) \ge 1$ to the right of `i` until the first seat preferring its left
neighbor (`0` if no seat prefers `.left`). -/
@[expose] def rightDistToLeft (π : PrefProfile n) (i : Fin n) : ℕ :=
  if h : ∃ k : ℕ, 1 ≤ k ∧ π (i + (k : Fin n)) = .left then Nat.find h else 0

/-- Definitional unfolding of `rightDistToLeft`. -/
theorem rightDistToLeft_def (π : PrefProfile n) (i : Fin n) :
    rightDistToLeft π i =
      if h : ∃ k : ℕ, 1 ≤ k ∧ π (i + (k : Fin n)) = .left then Nat.find h else 0 := rfl

/-- When some seat prefers `.right`, `leftDistToRight π i` is at least `1`. -/
theorem leftDistToRight_pos {π : PrefProfile n} (hR : ∃ j, π j = .right) (i : Fin n) :
    1 ≤ leftDistToRight π i := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ π (i - (k : Fin n)) = .right :=
    (exists_sub_eq_iff π i .right).mpr hR
  rw [leftDistToRight]
  split_ifs
  exact (Nat.find_spec hex).1

/-- For a regular profile `π`, `leftDistToRight π i` is at least `1`. -/
theorem IsRegular.leftDistToRight_pos {π : PrefProfile n} (hreg : IsRegular π) (i : Fin n) :
    1 ≤ leftDistToRight π i :=
  Papers.arxiv_2411_09716.leftDistToRight_pos hreg.1 i

/-- If `leftDistToRight π i` is at least `1`, then some seat around the table prefers `.right`. -/
theorem exists_eq_right_of_one_le_leftDistToRight {π : PrefProfile n} {i : Fin n}
    (h : 1 ≤ leftDistToRight π i) : ∃ j, π j = .right := by
  by_contra hno
  rw [leftDistToRight] at h
  split_ifs at h with hex
  · exact hno ((exists_sub_eq_iff π i .right).mp hex)
  · omega

/-- `leftDistToRight π i` never exceeds the table size `n`. -/
theorem leftDistToRight_le (π : PrefProfile n) (i : Fin n) :
    leftDistToRight π i ≤ n := by
  rw [leftDistToRight]
  split_ifs with hex
  · obtain ⟨j, hj⟩ := (exists_sub_eq_iff π i .right).mp hex
    by_cases hij : i - j = 0
    · refine Nat.find_min' hex ⟨Nat.pos_of_neZero n, ?_⟩
      have hji : i = j := sub_eq_zero.mp hij
      simpa [hji] using hj
    · refine (Nat.find_min' hex ⟨Nat.pos_of_ne_zero fun h0 ↦ hij (Fin.ext h0), ?_⟩).trans
        (i - j).isLt.le
      simpa [Fin.cast_val_eq_self] using hj
  · exact Nat.zero_le n

/-- When some seat prefers `.right`, the seat at distance `leftDistToRight π i` to the left of `i`
prefers `.right`. -/
theorem apply_sub_leftDistToRight {π : PrefProfile n} (hR : ∃ j, π j = .right) (i : Fin n) :
    π (i - (leftDistToRight π i : Fin n)) = .right := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ π (i - (k : Fin n)) = .right :=
    (exists_sub_eq_iff π i .right).mpr hR
  rw [leftDistToRight]
  split_ifs
  exact (Nat.find_spec hex).2

/-- For a regular profile `π`, the seat at distance `leftDistToRight π i` to the left of `i`
prefers `.right`. -/
theorem IsRegular.apply_sub_leftDistToRight {π : PrefProfile n} (hreg : IsRegular π) (i : Fin n) :
    π (i - (leftDistToRight π i : Fin n)) = .right :=
  Papers.arxiv_2411_09716.apply_sub_leftDistToRight hreg.1 i

/-- Every seat strictly between `i` and `i - leftDistToRight π i` on the left prefers `.left`. -/
theorem apply_sub_of_lt_leftDistToRight {π : PrefProfile n} {i : Fin n} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < leftDistToRight π i) :
    π (i - (k : Fin n)) = .left := by
  rw [leftDistToRight] at hk
  split_ifs at hk with hex
  · exact PrefDir.ne_right_iff_eq_left.mp fun hR ↦ Nat.find_min hex hk ⟨hk1, hR⟩
  · omega

/-- Characterization of `leftDistToRight π i = s` for positive `s` by first-hit minimality. -/
theorem leftDistToRight_eq_iff {π : PrefProfile n} {i : Fin n} {s : ℕ} (hs1 : 1 ≤ s) :
    leftDistToRight π i = s ↔
      π (i - (s : Fin n)) = .right ∧ ∀ k, 1 ≤ k → k < s → π (i - (k : Fin n)) = .left := by
  constructor
  · intro hs
    have hex : ∃ k : ℕ, 1 ≤ k ∧ π (i - (k : Fin n)) = .right := by
      by_contra hno
      rw [leftDistToRight] at hs
      split_ifs at hs
      omega
    refine ⟨hs ▸ apply_sub_leftDistToRight ((exists_sub_eq_iff π i .right).mp hex) i,
      fun k hk1 hks ↦ apply_sub_of_lt_leftDistToRight hk1 (hs ▸ hks)⟩
  · rintro ⟨hsR, hmin⟩
    have hex : ∃ k : ℕ, 1 ≤ k ∧ π (i - (k : Fin n)) = .right := ⟨s, hs1, hsR⟩
    rw [leftDistToRight]
    split_ifs
    rw [Nat.find_eq_iff]
    refine ⟨⟨hs1, hsR⟩, fun k hks ⟨hk1, hkR⟩ ↦ ?_⟩
    have hkL := hmin k hk1 hks
    exact absurd (hkL.symm.trans hkR) (by decide)

/-- If `π i = .right`, then `leftDistToRight π (i + 1) = 1`. -/
theorem leftDistToRight_add_one_of_eq_right {π : PrefProfile n} {i : Fin n}
    (hπ : π i = .right) : leftDistToRight π (i + 1) = 1 := by
  rw [leftDistToRight_eq_iff le_rfl]
  refine ⟨by simpa using hπ, fun k hk1 hk ↦ by omega⟩

/-- If `π i = .left` and some seat prefers `.right`, moving one seat right increments
`leftDistToRight` by `1`. -/
theorem leftDistToRight_add_one_of_eq_left {π : PrefProfile n} {i : Fin n}
    (hR : ∃ j, π j = .right) (hπ : π i = .left) :
    leftDistToRight π (i + 1) = leftDistToRight π i + 1 := by
  have hs1 : 1 ≤ leftDistToRight π i := leftDistToRight_pos hR i
  rw [leftDistToRight_eq_iff (by omega)]
  refine ⟨?_, fun k hk1 hk ↦ ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
    exact apply_sub_leftDistToRight hR i
  · rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simpa using hπ
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
      exact apply_sub_of_lt_leftDistToRight (by omega) (by omega)

/-- Specialization of `leftDistToRight_add_one_of_eq_left` to regular preference profiles. -/
theorem IsRegular.leftDistToRight_add_one_of_eq_left {π : PrefProfile n} (hreg : IsRegular π)
    {i : Fin n} (hπ : π i = .left) :
    leftDistToRight π (i + 1) = leftDistToRight π i + 1 :=
  Papers.arxiv_2411_09716.leftDistToRight_add_one_of_eq_left hreg.1 hπ

/-- When some seat prefers `.left`, `rightDistToLeft π i` is at least `1`. -/
theorem rightDistToLeft_pos {π : PrefProfile n} (hL : ∃ j, π j = .left) (i : Fin n) :
    1 ≤ rightDistToLeft π i := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ π (i + (k : Fin n)) = .left :=
    (exists_add_eq_iff π i .left).mpr hL
  rw [rightDistToLeft]
  split_ifs
  exact (Nat.find_spec hex).1

/-- For a regular profile `π`, `rightDistToLeft π i` is at least `1`. -/
theorem IsRegular.rightDistToLeft_pos {π : PrefProfile n} (hreg : IsRegular π) (i : Fin n) :
    1 ≤ rightDistToLeft π i :=
  Papers.arxiv_2411_09716.rightDistToLeft_pos hreg.2 i

/-- If `rightDistToLeft π i` is at least `1`, then some seat around the table prefers `.left`. -/
theorem exists_eq_left_of_one_le_rightDistToLeft {π : PrefProfile n} {i : Fin n}
    (h : 1 ≤ rightDistToLeft π i) : ∃ j, π j = .left := by
  by_contra hno
  rw [rightDistToLeft] at h
  split_ifs at h with hex
  · exact hno ((exists_add_eq_iff π i .left).mp hex)
  · omega

/-- `rightDistToLeft π i` never exceeds the table size `n`. -/
theorem rightDistToLeft_le (π : PrefProfile n) (i : Fin n) :
    rightDistToLeft π i ≤ n := by
  rw [rightDistToLeft]
  split_ifs with hex
  · obtain ⟨j, hj⟩ := (exists_add_eq_iff π i .left).mp hex
    by_cases hij : j - i = 0
    · refine Nat.find_min' hex ⟨Nat.pos_of_neZero n, ?_⟩
      have hji : j = i := sub_eq_zero.mp hij
      simpa [← hji] using hj
    · refine (Nat.find_min' hex ⟨Nat.pos_of_ne_zero fun h0 ↦ hij (Fin.ext h0), ?_⟩).trans
        (j - i).isLt.le
      simpa [Fin.cast_val_eq_self] using hj
  · exact Nat.zero_le n

/-- When some seat prefers `.left`, the seat at distance `rightDistToLeft π i` to the right of `i`
prefers `.left`. -/
theorem apply_add_rightDistToLeft {π : PrefProfile n} (hL : ∃ j, π j = .left) (i : Fin n) :
    π (i + (rightDistToLeft π i : Fin n)) = .left := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ π (i + (k : Fin n)) = .left :=
    (exists_add_eq_iff π i .left).mpr hL
  rw [rightDistToLeft]
  split_ifs
  exact (Nat.find_spec hex).2

/-- For a regular profile `π`, the seat at distance `rightDistToLeft π i` to the right of `i`
prefers `.left`. -/
theorem IsRegular.apply_add_rightDistToLeft {π : PrefProfile n} (hreg : IsRegular π) (i : Fin n) :
    π (i + (rightDistToLeft π i : Fin n)) = .left :=
  Papers.arxiv_2411_09716.apply_add_rightDistToLeft hreg.2 i

/-- Every seat strictly between `i` and `i + rightDistToLeft π i` on the right prefers `.right`. -/
theorem apply_add_of_lt_rightDistToLeft {π : PrefProfile n} {i : Fin n} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < rightDistToLeft π i) :
    π (i + (k : Fin n)) = .right := by
  rw [rightDistToLeft] at hk
  split_ifs at hk with hex
  · exact PrefDir.ne_left_iff_eq_right.mp fun hL ↦ Nat.find_min hex hk ⟨hk1, hL⟩
  · omega

/-- Characterization of `rightDistToLeft π i = t` for positive `t` by first-hit minimality. -/
theorem rightDistToLeft_eq_iff {π : PrefProfile n} {i : Fin n} {t : ℕ} (ht1 : 1 ≤ t) :
    rightDistToLeft π i = t ↔
      π (i + (t : Fin n)) = .left ∧ ∀ k, 1 ≤ k → k < t → π (i + (k : Fin n)) = .right := by
  constructor
  · intro ht
    have hex : ∃ k : ℕ, 1 ≤ k ∧ π (i + (k : Fin n)) = .left := by
      by_contra hno
      rw [rightDistToLeft] at ht
      split_ifs at ht
      omega
    refine ⟨ht ▸ apply_add_rightDistToLeft ((exists_add_eq_iff π i .left).mp hex) i,
      fun k hk1 hkt ↦ apply_add_of_lt_rightDistToLeft hk1 (ht ▸ hkt)⟩
  · rintro ⟨htL, hmin⟩
    have hex : ∃ k : ℕ, 1 ≤ k ∧ π (i + (k : Fin n)) = .left := ⟨t, ht1, htL⟩
    rw [rightDistToLeft]
    split_ifs
    rw [Nat.find_eq_iff]
    refine ⟨⟨ht1, htL⟩, fun k hkt ⟨hk1, hkL⟩ ↦ ?_⟩
    have hkR := hmin k hk1 hkt
    exact absurd (hkR.symm.trans hkL) (by decide)

/-- If `π (i + 1) = .left`, then `rightDistToLeft π i = 1`. -/
theorem rightDistToLeft_of_add_one_eq_left {π : PrefProfile n} {i : Fin n}
    (hπ : π (i + 1) = .left) : rightDistToLeft π i = 1 := by
  rw [rightDistToLeft_eq_iff le_rfl]
  refine ⟨by simpa using hπ, fun k hk1 hk ↦ by omega⟩

/-- If `π (i + 1) = .right` and some seat prefers `.left`, then
`rightDistToLeft π i = rightDistToLeft π (i + 1) + 1`. -/
theorem rightDistToLeft_of_add_one_eq_right {π : PrefProfile n} {i : Fin n}
    (hL : ∃ j, π j = .left) (hπ : π (i + 1) = .right) :
    rightDistToLeft π i = rightDistToLeft π (i + 1) + 1 := by
  have ht1 : 1 ≤ rightDistToLeft π (i + 1) := rightDistToLeft_pos hL (i + 1)
  rw [rightDistToLeft_eq_iff (by omega)]
  refine ⟨?_, fun k hk1 hk ↦ ?_⟩
  · have hadd : i + ((rightDistToLeft π (i + 1) + 1 : ℕ) : Fin n) =
        (i + 1) + (rightDistToLeft π (i + 1) : Fin n) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_right_comm]
    rw [hadd]
    exact apply_add_rightDistToLeft hL (i + 1)
  · rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simpa using hπ
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hadd : i + ((m + 1 : ℕ) : Fin n) = (i + 1) + (m : Fin n) := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_right_comm]
      rw [hadd]
      exact apply_add_of_lt_rightDistToLeft (by omega) (by omega)

/-- Specialization of `rightDistToLeft_of_add_one_eq_right` to regular preference profiles. -/
theorem IsRegular.rightDistToLeft_of_add_one_eq_right {π : PrefProfile n} (hreg : IsRegular π)
    {i : Fin n} (hπ : π (i + 1) = .right) :
    rightDistToLeft π i = rightDistToLeft π (i + 1) + 1 :=
  Papers.arxiv_2411_09716.rightDistToLeft_of_add_one_eq_right hreg.2 hπ

/-- Under a regular preference profile `π`, seat `i` is preferred if and only if
`leftDistToRight π i = 1` or `rightDistToLeft π i = 1`. -/
theorem isPreferred_iff_dist_eq_one {π : PrefProfile n} (hreg : IsRegular π) (i : Fin n) :
    IsPreferred π i ↔ leftDistToRight π i = 1 ∨ rightDistToLeft π i = 1 := by
  rw [isPreferred_iff_of_two_le (two_le_of_isRegular hreg),
    leftDistToRight_eq_iff le_rfl, rightDistToLeft_eq_iff le_rfl]
  simp only [Nat.cast_one]
  refine or_congr ⟨fun h ↦ ⟨h, fun _ hk1 hk ↦ by omega⟩, fun h ↦ h.1⟩
    ⟨fun h ↦ ⟨h, fun _ hk1 hk ↦ by omega⟩, fun h ↦ h.1⟩

/-! ### 2. Natural-pair spacing and even-spaced profiles -/

/-- A positive clockwise offset from `a` lands on a natural pair if and only if `π` has at least
one natural pair. -/
theorem exists_add_isNaturalPair_iff (π : PrefProfile n) (a : Fin n) :
    (∃ d : ℕ, 1 ≤ d ∧ IsNaturalPair π (a + (d : Fin n))) ↔ ∃ b : Fin n, IsNaturalPair π b := by
  refine ⟨fun ⟨d, _, hd⟩ ↦ ⟨a + (d : Fin n), hd⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  by_cases hab : b - a = 0
  · refine ⟨n, Nat.pos_of_neZero n, ?_⟩
    have hba : b = a := sub_eq_zero.mp hab
    simpa [← hba] using hb
  · refine ⟨(b - a).val, Nat.pos_of_ne_zero fun h0 ↦ hab (Fin.ext h0), ?_⟩
    simpa [Fin.cast_val_eq_self] using hb

/-- Computable decidability of the existence of a natural pair at positive offset from `a`. -/
instance instDecidableExistsAddIsNaturalPair (π : PrefProfile n) (a : Fin n) :
    Decidable (∃ d : ℕ, 1 ≤ d ∧ IsNaturalPair π (a + (d : Fin n))) :=
  decidable_of_iff (∃ b : Fin n, IsNaturalPair π b) (exists_add_isNaturalPair_iff π a).symm

/-- Minimal positive clockwise step distance `d ≥ 1` from `a` to the next natural pair `a + d`
(equal to `n` when `a` is the unique natural pair, and `0` when no natural pair exists). -/
@[expose] def nextNaturalPairDist (π : PrefProfile n) (a : Fin n) : ℕ :=
  if h : ∃ d : ℕ, 1 ≤ d ∧ IsNaturalPair π (a + (d : Fin n)) then Nat.find h else 0

/-- Definitional unfolding of `nextNaturalPairDist`. -/
theorem nextNaturalPairDist_def (π : PrefProfile n) (a : Fin n) :
    nextNaturalPairDist π a =
      if h : ∃ d : ℕ, 1 ≤ d ∧ IsNaturalPair π (a + (d : Fin n)) then Nat.find h else 0 := rfl

/-- Number of seats strictly between a natural pair `(a, a + 1)` and the next clockwise natural
pair `(a + d, a + d + 1)`, defined as `nextNaturalPairDist π a - 2`. -/
@[expose] def naturalPairGap (π : PrefProfile n) (a : Fin n) : ℕ :=
  nextNaturalPairDist π a - 2

/-- Definitional unfolding of `naturalPairGap`. -/
theorem naturalPairGap_def (π : PrefProfile n) (a : Fin n) :
    naturalPairGap π a = nextNaturalPairDist π a - 2 := rfl

/-- A preference profile is even-spaced when there is an even number of seats strictly between
every natural pair and the next clockwise natural pair. -/
@[expose] def IsEvenSpaced (π : PrefProfile n) : Prop :=
  ∀ a, IsNaturalPair π a → Even (naturalPairGap π a)

/-- Definitional unfolding of `IsEvenSpaced`. -/
theorem isEvenSpaced_def (π : PrefProfile n) :
    IsEvenSpaced π = ∀ a, IsNaturalPair π a → Even (naturalPairGap π a) := rfl

/-- Equivalence characterization of `IsEvenSpaced`. -/
theorem isEvenSpaced_iff {π : PrefProfile n} :
    IsEvenSpaced π ↔ ∀ a, IsNaturalPair π a → Even (naturalPairGap π a) := Iff.rfl

/-- Computable decidability of `IsEvenSpaced`. -/
instance instDecidablePredIsEvenSpaced : DecidablePred (IsEvenSpaced (n := n)) :=
  fun π ↦ inferInstanceAs (Decidable (∀ a, IsNaturalPair π a → Even (naturalPairGap π a)))

/-- From any natural pair `(a, a + 1)`, the next natural pair starts at offset at least `2`
(since `π (a + 1) = .left` precludes `a + 1` from starting a natural pair). -/
theorem two_le_nextNaturalPairDist {π : PrefProfile n} {a : Fin n} (ha : IsNaturalPair π a) :
    2 ≤ nextNaturalPairDist π a := by
  have hex : ∃ d : ℕ, 1 ≤ d ∧ IsNaturalPair π (a + (d : Fin n)) :=
    (exists_add_isNaturalPair_iff π a).mpr ⟨a, ha⟩
  rw [nextNaturalPairDist]
  split_ifs
  obtain ⟨hd1, hpair⟩ := Nat.find_spec hex
  rcases eq_or_lt_of_le hd1 with h1 | h2
  · rw [← h1, Nat.cast_one] at hpair
    exact absurd (ha.2.symm.trans hpair.1) (by decide)
  · exact h2

/-- `nextNaturalPairDist π a` never exceeds the table size `n`. -/
theorem nextNaturalPairDist_le (π : PrefProfile n) (a : Fin n) :
    nextNaturalPairDist π a ≤ n := by
  rw [nextNaturalPairDist]
  split_ifs with hex
  · obtain ⟨b, hb⟩ := (exists_add_isNaturalPair_iff π a).mp hex
    by_cases hab : b - a = 0
    · refine Nat.find_min' hex ⟨Nat.pos_of_neZero n, ?_⟩
      have hba : b = a := sub_eq_zero.mp hab
      simpa [← hba] using hb
    · refine (Nat.find_min' hex ⟨Nat.pos_of_ne_zero fun h0 ↦ hab (Fin.ext h0), ?_⟩).trans
        (b - a).isLt.le
      simpa [Fin.cast_val_eq_self] using hb
  · exact Nat.zero_le n

/-- Starting from a natural pair `a`, shifting by `nextNaturalPairDist π a` yields a natural
pair. -/
theorem isNaturalPair_add_nextNaturalPairDist {π : PrefProfile n} {a : Fin n}
    (ha : IsNaturalPair π a) :
    IsNaturalPair π (a + (nextNaturalPairDist π a : Fin n)) := by
  have hex : ∃ d : ℕ, 1 ≤ d ∧ IsNaturalPair π (a + (d : Fin n)) :=
    (exists_add_isNaturalPair_iff π a).mpr ⟨a, ha⟩
  rw [nextNaturalPairDist]
  split_ifs
  exact (Nat.find_spec hex).2

/-- No intermediate offset `1 ≤ k < nextNaturalPairDist π a` starts a natural pair. -/
theorem not_isNaturalPair_add_of_lt {π : PrefProfile n} {a : Fin n} {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < nextNaturalPairDist π a) :
    ¬ IsNaturalPair π (a + (k : Fin n)) := by
  rw [nextNaturalPairDist] at hk
  split_ifs at hk with hex
  · exact fun hpair ↦ Nat.find_min hex hk ⟨hk1, hpair⟩
  · omega

/-- First-hit characterization of `nextNaturalPairDist π a = d` for `1 ≤ d`. -/
theorem nextNaturalPairDist_eq_iff {π : PrefProfile n} {a : Fin n} {d : ℕ} (hd1 : 1 ≤ d) :
    nextNaturalPairDist π a = d ↔
      IsNaturalPair π (a + (d : Fin n)) ∧
        ∀ k, 1 ≤ k → k < d → ¬ IsNaturalPair π (a + (k : Fin n)) := by
  constructor
  · intro hd
    have hex : ∃ m : ℕ, 1 ≤ m ∧ IsNaturalPair π (a + (m : Fin n)) := by
      by_contra hno
      rw [nextNaturalPairDist] at hd
      split_ifs at hd
      omega
    have hspec : IsNaturalPair π (a + (nextNaturalPairDist π a : Fin n)) := by
      rw [nextNaturalPairDist]
      split_ifs
      exact (Nat.find_spec hex).2
    exact ⟨hd ▸ hspec, fun k hk1 hkd ↦ not_isNaturalPair_add_of_lt hk1 (hd ▸ hkd)⟩
  · rintro ⟨hpair, hmin⟩
    have hex : ∃ m : ℕ, 1 ≤ m ∧ IsNaturalPair π (a + (m : Fin n)) := ⟨d, hd1, hpair⟩
    rw [nextNaturalPairDist]
    split_ifs
    rw [Nat.find_eq_iff]
    exact ⟨⟨hd1, hpair⟩, fun k hkd ⟨hk1, hkpair⟩ ↦ hmin k hk1 hkd hkpair⟩

/-- Guarded subtraction identity `naturalPairGap π a + 2 = nextNaturalPairDist π a` for any
natural pair `a`. -/
theorem naturalPairGap_add_two {π : PrefProfile n} {a : Fin n} (ha : IsNaturalPair π a) :
    naturalPairGap π a + 2 = nextNaturalPairDist π a :=
  Nat.sub_add_cancel (two_le_nextNaturalPairDist ha)

end SeatDistances

/-! ### 3. Ten-seat even-spaced benchmark profiles -/

/-- The ten-person even-spaced profile `RRLLLRLRRR` from Section 6. -/
def exampleRRLLLRLRRR : PrefProfile 10 :=
  ![.right, .right, .left, .left, .left, .right, .left, .right, .right, .right]

/-- `exampleRRLLLRLRRR` is regular and even-spaced. -/
theorem isEvenSpaced_exampleRRLLLRLRRR : IsEvenSpaced exampleRRLLLRLRRR := by
  intro a ha
  fin_cases a <;> simp only [isNaturalPair_iff, exampleRRLLLRLRRR] at ha <;> try contradiction
  · have hd : nextNaturalPairDist exampleRRLLLRLRRR 1 = 4 :=
      (nextNaturalPairDist_eq_iff (by omega)).mpr ⟨by decide, fun k hk1 hk4 ↦ by
        interval_cases k <;> decide⟩
    simp [naturalPairGap, hd]
  · have hd : nextNaturalPairDist exampleRRLLLRLRRR 5 = 6 :=
      (nextNaturalPairDist_eq_iff (by omega)).mpr ⟨by decide, fun k hk1 hk6 ↦ by
        interval_cases k <;> decide⟩
    change Even (nextNaturalPairDist exampleRRLLLRLRRR 5 - 2)
    rw [hd]
    decide

/-- The ten-person even-spaced profile `LRLLRRLLRR` (with wrap-around natural pair `(9, 0)`). -/
def exampleLRLLRRLLRR : PrefProfile 10 :=
  ![.left, .right, .left, .left, .right, .right, .left, .left, .right, .right]

/-- `exampleLRLLRRLLRR` is regular and even-spaced. -/
theorem isEvenSpaced_exampleLRLLRRLLRR : IsEvenSpaced exampleLRLLRRLLRR := by
  intro a ha
  fin_cases a <;> simp only [isNaturalPair_iff, exampleLRLLRRLLRR] at ha <;> try contradiction
  · have hd : nextNaturalPairDist exampleLRLLRRLLRR 1 = 4 :=
      (nextNaturalPairDist_eq_iff (by omega)).mpr ⟨by decide, fun k hk1 hk4 ↦ by
        interval_cases k <;> decide⟩
    simp [naturalPairGap, hd]
  · have hd : nextNaturalPairDist exampleLRLLRRLLRR 5 = 4 :=
      (nextNaturalPairDist_eq_iff (by omega)).mpr ⟨by decide, fun k hk1 hk4 ↦ by
        interval_cases k <;> decide⟩
    simp [naturalPairGap, hd]
  · have hd : nextNaturalPairDist exampleLRLLRRLLRR 9 = 2 :=
      (nextNaturalPairDist_eq_iff (by omega)).mpr ⟨by decide, fun k hk1 hk2 ↦ by
        interval_cases k; decide⟩
    simp [naturalPairGap, hd]

end Papers.arxiv_2411_09716
