module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00209.Combinatorics
public import Papers.arxiv_2410_00209.DominanceMax

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5, Application 2: Longest Substring Repeat Queries

This module formalizes Section 5, Application 2 (*Longest Substring Repeat*, `main.tex:339-354`)
of Dmitry Kosolobov, "Closed Repeats" (`arXiv:2410.00209`): given a string `s` of length `n`,
build an `O(n log n)`-space index answering longest-repeat queries on any substring
`s[i .. i + ℓ)` in `O((log log n)^2)` worst-case time, hence `O(log^ε n)` time for every
constant `ε > 0`.

## Main definitions

* `Papers.arxiv_2410_00209.IsSubstringRepeat`: a non-empty substring `s[p .. p + t)` occurring
  at least twice inside `s[i .. i + ℓ)`.
* `Papers.arxiv_2410_00209.LongestRepeatIndex`: `O(n log n)`-space longest substring repeat
  index combining two `DominanceMax2D` structures (for `s` and `s.reverse`) with per-position
  `StaticYFast` border-successor tries.
* `Papers.arxiv_2410_00209.LongestRepeatIndex.build`,
  `Papers.arxiv_2410_00209.LongestRepeatIndex.query`,
  `Papers.arxiv_2410_00209.LongestRepeatIndex.wordSpace`.

## Main results

* `Papers.arxiv_2410_00209.xabxaby_closedRepeats_insufficient`: concrete witness showing that
  indexing only *closed repeats* in Case 1 (as literally written in `main.tex:347`, sentence 3)
  misses the unique longest repeat `"ab"` of `s[1 .. 7)` in `"xabxaby"`, whereas indexing all
  *right closed repeats* (matching `main.tex:347`, sentence 2) captures it.
* `Papers.arxiv_2410_00209.LongestRepeatIndex.wordSpace_build_le`: explicit `O(n log n)` RAM
  word-space bound.
* `Papers.arxiv_2410_00209.LongestRepeatIndex.query_build_spec`: exact longest substring repeat
  correctness across all three cases (`main.tex:347-353`).
* `Papers.arxiv_2410_00209.LongestRepeatIndex.query_time_le`: explicit `O((log log n)^2)`
  worst-case query time bound.
* `Papers.arxiv_2410_00209.LongestRepeatIndex.query_time_le_rpow`: `O((log₂ n)^ε)` worst-case
  query time bound for every `ε > 0` (`main.tex:341`).
-/

public section

namespace Papers.arxiv_2410_00209

open Cslib.Algorithms.Lean
open scoped BigOperators

/-! ## Substring Repeats and Three-Case Characterization -/

section Combinatorics

variable {α : Type*}

/-- `s[p .. p + t)` is a non-empty repeat inside `s[i .. i + ℓ)`, witnessed by a second occurrence
`q > p` inside `s[i .. i + ℓ)`. -/
@[expose] def IsSubstringRepeat (s : List α) (i ℓ p t : ℕ) : Prop :=
  0 < t ∧ i ≤ p ∧ ∃ q, p < q ∧ q + t ≤ i + ℓ ∧ substring s q t = substring s p t

theorem substring_substring_eq {s : List α} {i ℓ d t : ℕ} (hd : d + t ≤ ℓ) :
    substring (substring s i ℓ) d t = substring s (i + d) t :=
  substring_substring hd

theorem isSubstringRepeat_imp_isRepeat {s : List α} {i ℓ p t : ℕ}
    (hbd : i + ℓ ≤ s.length) (h : IsSubstringRepeat s i ℓ p t) :
    IsRepeat (substring s i ℓ) (substring s p t) ∧ (substring s p t).length = t := by
  obtain ⟨ht, hip, q, hpq, hqt, hsub⟩ := h
  have hlen_w : (substring s i ℓ).length = ℓ := length_substring_of_le hbd
  have hlen_u : (substring s p t).length = t := length_substring_of_le (by omega)
  refine ⟨⟨p - i, q - i, by omega, ?_, ?_⟩, hlen_u⟩
  · refine ⟨by rw [hlen_w, hlen_u]; omega, ?_⟩
    rw [hlen_u, substring_substring_eq (by omega), show i + (p - i) = p by omega]
  · refine ⟨by rw [hlen_w, hlen_u]; omega, ?_⟩
    rw [hlen_u, substring_substring_eq (by omega), show i + (q - i) = q by omega, hsub]

theorem isRepeat_substring_imp_exists {s u : List α} {i ℓ : ℕ}
    (hbd : i + ℓ ≤ s.length) (hu : 0 < u.length) (hrep : IsRepeat (substring s i ℓ) u) :
    ∃ p, IsSubstringRepeat s i ℓ p u.length ∧ substring s p u.length = u := by
  obtain ⟨a, b, hab, ⟨ha_le, ha_eq⟩, ⟨hb_le, hb_eq⟩⟩ := hrep
  have hlen_w : (substring s i ℓ).length = ℓ := length_substring_of_le hbd
  rw [hlen_w] at ha_le hb_le
  rw [substring_substring_eq ha_le] at ha_eq
  rw [substring_substring_eq hb_le] at hb_eq
  exact ⟨i + a, ⟨hu, by omega, i + b, by omega, by omega, hb_eq.trans ha_eq.symm⟩, ha_eq⟩

/-- Case 1 (`main.tex:347`, sentence 2): any maximum-length repeat `(p, q)` in `s[i .. i + ℓ)` with
`q + t < i + ℓ` yields a right closed repeat `(p, t)` in `s` with next occurrence `q₁ ≤ q`. -/
theorem max_repeat_case1 {s : List α} {i ℓ p q t : ℕ}
    (hbd : i + ℓ ≤ s.length) (ht : 0 < t) (hip : i ≤ p) (hpq : p < q) (hqt : q + t < i + ℓ)
    (hsub : substring s q t = substring s p t)
    (hmax : ∀ p' t', IsSubstringRepeat s i ℓ p' t' → t' ≤ t) :
    ∃ q₁, IsRightClosedRepeat s p t ∧ IsNextOcc s p t q₁ ∧ i ≤ p ∧ q₁ + t ≤ i + ℓ := by
  obtain ⟨q₁, hnext, hq₁q⟩ := exists_isNextOcc_of_occ ht hpq (by omega) hsub
  refine ⟨q₁, ⟨q₁, hnext, ?_⟩, hnext, hip, by omega⟩
  intro heq
  have hp1 : p + t < s.length := by have := hnext.left_add_lt; omega
  have hq1 : q₁ + t < s.length := by omega
  have hchar : s[p + t]'hp1 = s[q₁ + t]'hq1 := by
    rw [List.getElem?_eq_getElem hp1, List.getElem?_eq_getElem hq1] at heq
    exact Option.some.inj heq
  have hsub1 : substring s q₁ (t + 1) = substring s p (t + 1) := by
    rw [substring_eq_iff (by omega) (by omega)]
    intro k hk
    by_cases hkt : k < t
    · exact (substring_eq_iff (by omega) (by omega)).mp hnext.sub_eq k hkt
    · have hk_eq : k = t := by omega
      subst hk_eq
      exact hchar.symm
  have hrep1 : IsSubstringRepeat s i ℓ p (t + 1) :=
    ⟨by omega, hip, q₁, hnext.lt, by omega, hsub1⟩
  have := hmax p (t + 1) hrep1
  omega

/-- Case 2 (`main.tex:349`): any maximum-length repeat `(p, q)` in `s[i .. i + ℓ)` with `i < p`
corresponds to a right closed repeat `(p', t)` in `s.reverse` inside
`[|s| - (i + ℓ), ∞) × (-∞, |s| - i]`. -/
theorem max_repeat_case2 {s : List α} {i ℓ p q t : ℕ}
    (hbd : i + ℓ ≤ s.length) (ht : 0 < t) (hip : i < p) (hpq : p < q) (hqt : q + t ≤ i + ℓ)
    (hsub : substring s q t = substring s p t)
    (hmax : ∀ p' t', IsSubstringRepeat s i ℓ p' t' → t' ≤ t) :
    ∃ p' q', IsRightClosedRepeat s.reverse p' t ∧ IsNextOcc s.reverse p' t q' ∧
      s.length - (i + ℓ) ≤ p' ∧ q' + t ≤ s.length - i := by
  set n := s.length
  set i' := n - (i + ℓ)
  set p' := n - (q + t)
  set q' := n - (p + t)
  have hrev_max : ∀ p'' t'', IsSubstringRepeat s.reverse i' ℓ p'' t'' → t'' ≤ t := by
    rintro p'' t'' ⟨ht'', hi'p'', q'', hp''q'', hq''t'', hsub''⟩
    have hq''le : q'' + t'' ≤ n := by omega
    have hp''le : p'' + t'' ≤ n := by omega
    set p0 := n - (q'' + t'')
    set q0 := n - (p'' + t'')
    have hp0_eq : n - (p0 + t'') = q'' := by omega
    have hq0_eq : n - (q0 + t'') = p'' := by omega
    have hsub0 : substring s q0 t'' = substring s p0 t'' := by
      have h1 := (substring_reverse_eq_iff (s := s) (i := p0) (j := q0) (t := t'')
        (by omega) (by omega)).mp (by rw [hp0_eq, hq0_eq]; exact hsub'')
      exact h1.symm
    exact hmax p0 t'' ⟨ht'', by omega, q0, by omega, by omega, hsub0⟩
  have hsub' : substring s.reverse q' t = substring s.reverse p' t := by
    have h1 := (substring_reverse_eq_iff (s := s) (i := p) (j := q) (t := t)
      (by omega) (by omega)).mpr hsub.symm
    exact h1
  obtain ⟨q₁', hR', hnext', hp'ge, hq₁'le⟩ :=
    max_repeat_case1 (s := s.reverse) (i := i') (ℓ := ℓ) (p := p') (q := q') (t := t)
      (by rw [List.length_reverse]; omega) ht (by omega) (by omega) (by omega) hsub' hrev_max
  exact ⟨p', q₁', hR', hnext', hp'ge, by omega⟩

/-- Case 3 (`main.tex:351`): if a maximum-length repeat of `s[i .. i + ℓ)` is a border
(`p = i`, `q + t = i + ℓ`) and no earlier occurrence lies in `(i, q)`, then `(i, t)` extends to a
right closed repeat `(i, t*)` at `i` with the same next occurrence `q` and `i + ℓ ≤ q + t*`. -/
theorem max_repeat_case3 {s : List α} {i ℓ q t : ℕ}
    (hbd : i + ℓ ≤ s.length) (ht : 0 < t) (hiq : i < q) (hqt : q + t = i + ℓ)
    (hsub : substring s q t = substring s i t)
    (hno_mid : ∀ k, i < k → k < q → substring s k t ≠ substring s i t) :
    ∃ tStar, t ≤ tStar ∧ IsRightClosedRepeat s i tStar ∧ IsNextOcc s i tStar q ∧
      i + ℓ ≤ q + tStar := by
  have hnext : IsNextOcc s i t q := ⟨ht, hiq, by omega, hsub, hno_mid⟩
  obtain ⟨r, hnext_r, hR_r⟩ := exists_rightClosedRepeat_of_nextOcc hnext
  exact ⟨t + r, Nat.le_add_right t r, hR_r, hnext_r, by omega⟩

end Combinatorics

/-! ## Case-1 Counterexample for `main.tex:347`, Sentence 3 -/

/-- The 7-character word `"xabxaby"`, refuting the literal "closed repeat" wording in
`main.tex:347`, sentence 3. -/
@[expose] def xabxabyWord : List Char := ['x', 'a', 'b', 'x', 'a', 'b', 'y']

/-- Public counterexample to `main.tex:347`, sentence 3: in `s = "xabxaby"` (`n = 7`), the
substring `s[1 .. 7) = "abxaby"` has unique longest repeat `"ab"` of length `2` (occurring at
positions `1` and `4`), yet:
1. Indexing only *closed repeats* in Case 1 yields zero points in `[1, ∞) × (-∞, 7]` (`"ab"` at
   `p = 1` is right closed but NOT left closed since `s[0] = s[3] = 'x'`).
2. Case 2 (`s.reverse = "ybaxbax"`, range `[0, ∞) × (-∞, 6]`) yields zero right closed repeats.
3. Case 3 (borders at `i = 1` with `q + t ≥ 7`) yields no candidate.
4. Replacing "closed repeat" by "right closed repeat" in Case 1 (matching `main.tex:347`, sentence
   2) yields `(p = 1, t = 2, q = 4)` inside `[1, ∞) × (-∞, 7]`. -/
theorem xabxaby_closedRepeats_insufficient :
    IsSubstringRepeat xabxabyWord 1 6 1 2 ∧
    (∀ p t, IsSubstringRepeat xabxabyWord 1 6 p t → t ≤ 2) ∧
    (∀ p t q, IsClosedRepeat xabxabyWord p t → IsNextOcc xabxabyWord p t q →
      ¬ (1 ≤ p ∧ q + t ≤ 7)) ∧
    (∀ p' t q', IsRightClosedRepeat xabxabyWord.reverse p' t →
      IsNextOcc xabxabyWord.reverse p' t q' → ¬ (0 ≤ p' ∧ q' + t ≤ 6)) ∧
    (∀ t q, IsRightClosedRepeat xabxabyWord 1 t → IsNextOcc xabxabyWord 1 t q →
      ¬ (7 ≤ q + t)) ∧
    (IsRightClosedRepeat xabxabyWord 1 2 ∧ IsNextOcc xabxabyWord 1 2 4 ∧ 1 ≤ 1 ∧ 4 + 2 ≤ 7) := by
  have h1 : IsSubstringRepeat xabxabyWord 1 6 1 2 :=
    ⟨by omega, by omega, 4, by omega, by omega, by decide⟩
  have h2 : ∀ p t, IsSubstringRepeat xabxabyWord 1 6 p t → t ≤ 2 := by
    rintro p t ⟨ht, hp, q, hpq, hqt, hsub⟩
    by_contra hgt
    have h3 : 3 ≤ t := by omega
    have hsub3 : substring xabxabyWord q 3 = substring xabxabyWord p 3 :=
      substring_eq_of_le h3 hsub
    have hp_bd : p < 5 := by omega
    have hq_bd : q < 5 := by omega
    have hdec : ∀ p ∈ List.range 5, ∀ q ∈ List.range 5,
        1 ≤ p → p < q → q + 3 ≤ 7 → substring xabxabyWord q 3 ≠ substring xabxabyWord p 3 := by
      decide
    exact hdec p (List.mem_range.mpr hp_bd) q (List.mem_range.mpr hq_bd) hp hpq (by omega) hsub3
  have h3 : ∀ p t q, IsClosedRepeat xabxabyWord p t → IsNextOcc xabxabyWord p t q →
      ¬ (1 ≤ p ∧ q + t ≤ 7) := by
    intro p t q hC hnext ⟨hp1, hqt⟩
    have hp_lt : p < 7 := by have := hnext.left_add_lt; simp [xabxabyWord] at this; omega
    have ht_lt : t < 8 := by have := hnext.add_le; simp [xabxabyWord] at this; omega
    have hdec : ∀ p ∈ List.range 7, ∀ t ∈ List.range 8,
        1 ≤ p → ¬ IsClosedRepeat xabxabyWord p t := by decide
    exact hdec p (List.mem_range.mpr hp_lt) t (List.mem_range.mpr ht_lt) hp1 hC
  have h4 : ∀ p' t q', IsRightClosedRepeat xabxabyWord.reverse p' t →
      IsNextOcc xabxabyWord.reverse p' t q' → ¬ (0 ≤ p' ∧ q' + t ≤ 6) := by
    intro p' t q' hR hnext ⟨_, hqt⟩
    have hp_lt : p' < 7 := by have := hnext.left_add_lt; simp [xabxabyWord] at this; omega
    have ht_lt : t < 8 := by have := hnext.add_le; simp [xabxabyWord] at this; omega
    have hnext_eq : nextOcc xabxabyWord.reverse p' t = q' := nextOcc_eq_of_isNextOcc hnext
    have hdec : ∀ p' ∈ List.range 7, ∀ t ∈ List.range 8,
        IsRightClosedRepeat xabxabyWord.reverse p' t →
        ¬ (nextOcc xabxabyWord.reverse p' t + t ≤ 6) := by decide
    exact hdec p' (List.mem_range.mpr hp_lt) t (List.mem_range.mpr ht_lt) hR
      (by rwa [hnext_eq])
  have h5 : ∀ t q, IsRightClosedRepeat xabxabyWord 1 t → IsNextOcc xabxabyWord 1 t q →
      ¬ (7 ≤ q + t) := by
    intro t q hR hnext hge
    have ht_lt : t < 8 := by have := hnext.add_le; simp [xabxabyWord] at this; omega
    have hnext_eq : nextOcc xabxabyWord 1 t = q := nextOcc_eq_of_isNextOcc hnext
    have hdec : ∀ t ∈ List.range 8,
        IsRightClosedRepeat xabxabyWord 1 t → ¬ (7 ≤ nextOcc xabxabyWord 1 t + t) := by decide
    exact hdec t (List.mem_range.mpr ht_lt) hR (by rwa [hnext_eq])
  have h6 : IsRightClosedRepeat xabxabyWord 1 2 ∧ IsNextOcc xabxabyWord 1 2 4 ∧
      1 ≤ 1 ∧ 4 + 2 ≤ 7 := by
    have hnext : IsNextOcc xabxabyWord 1 2 4 := nextOcc?_eq_some_iff.mp (by decide)
    exact ⟨⟨4, hnext, by decide⟩, hnext, le_rfl, by omega⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## Longest Substring Repeat Data Structure (`main.tex:339-354`) -/

/-- `O(n log n)`-space index answering longest substring repeat queries in `O((log log n)^2)`
(hence `O((log₂ n)^ε)` for every `ε > 0`) worst-case time (`main.tex:339-354`). -/
structure LongestRepeatIndex where
  /-- Length `n` of the indexed string. -/
  len : ℕ
  /-- Forward 2D dominance maximum index over right closed repeats of `s` (Case 1). -/
  fwdDom : DominanceMax2D ℕ
  /-- Reversed 2D dominance maximum index over right closed repeats of `s.reverse` (Case 2). -/
  revDom : DominanceMax2D ℕ
  /-- Per-position `StaticYFast` border-successor tries over `q + t` (Case 3). -/
  borderTries : Array (StaticYFast (ℕ × ℕ))

namespace LongestRepeatIndex

/-- Bitwidth `w = ⌊log₂(n + 1)⌋ + 1` satisfying `1 ≤ w` and `n < 2 ^ w`. -/
@[expose] def keyBits (n : ℕ) : ℕ :=
  Nat.log 2 (n + 1) + 1

/-- Sorted list of `(q + t, (q, t))` entries for all right closed repeats `(i, t)` starting at
position `i` in `s`, ordered by increasing `t` (hence strictly increasing `q + t` by Lemma 1). -/
@[expose] def borderEntries {α : Type*} [DecidableEq α] (s : List α) (i : ℕ) :
    List (ℕ × (ℕ × ℕ)) :=
  ((List.range (s.length + 1)).filter fun t => decide (IsRightClosedRepeat s i t)).map fun t =>
    let q := nextOcc s i t
    (q + t, (q, t))

/-- Weighted 2D points `(p, q + t)` with weight `t` and payload `p` for all right closed repeats
`(p, t)` of `s` (Case 1, repaired to right closed repeats per `main.tex:347`). -/
@[expose] def fwdPoints {α : Type*} [DecidableEq α] (s : List α) : List (WeightedPoint ℕ) :=
  (List.range s.length).flatMap fun p =>
    ((List.range (s.length + 1)).filter fun t => decide (IsRightClosedRepeat s p t)).map fun t =>
      let q := nextOcc s p t
      { x := p, y := q + t, weight := t, payload := p }

/-- Weighted 2D points `(p', q' + t)` with weight `t` and payload `|s| - (q' + t)` for all right
closed repeats `(p', t)` of `s.reverse` (Case 2, `main.tex:349`). -/
@[expose] def revPoints {α : Type*} [DecidableEq α] (s : List α) : List (WeightedPoint ℕ) :=
  (List.range s.reverse.length).flatMap fun p' =>
    ((List.range (s.reverse.length + 1)).filter fun t =>
        decide (IsRightClosedRepeat s.reverse p' t)).map fun t =>
      let q' := nextOcc s.reverse p' t
      { x := p', y := q' + t, weight := t, payload := s.length - (q' + t) }

/-- Pick the longer of two optional `(pos, len)` repeat candidates. -/
@[expose] def pickBest (c₁ c₂ : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  match c₁, c₂ with
  | none, c => c
  | c, none => c
  | some (p₁, t₁), some (p₂, t₂) => if t₂ ≤ t₁ then some (p₁, t₁) else some (p₂, t₂)

/-- Construct the `O(n log n)`-space longest substring repeat index for `s`. -/
@[expose] noncomputable def build {α : Type*} [DecidableEq α] (s : List α) :
    LongestRepeatIndex :=
  let w := keyBits s.length
  { len := s.length
    fwdDom := DominanceMax2D.build w (fwdPoints s)
    revDom := DominanceMax2D.build w (revPoints s)
    borderTries := ((List.range s.length).map fun i =>
      StaticYFast.build w (borderEntries s i)).toArray }

/-- Query the Case-3 border candidate at position `i` for window `[i, i + ℓ)` (`main.tex:351`). -/
@[expose] def queryBorder (idx : LongestRepeatIndex) (i ℓ : ℕ) : TimeM ℕ (Option (ℕ × ℕ)) :=
  if hi : i < idx.borderTries.size then do
    match ← (idx.borderTries[i]'hi).succ (i + ℓ) with
    | some (_, (q, _)) =>
      if q < i + ℓ then ⟨some (i, i + ℓ - q), 1⟩ else ⟨none, 1⟩
    | none => ⟨none, 1⟩
  else
    ⟨none, 1⟩

/-- Query the longest repeat in `s[i .. i + ℓ)` (`main.tex:347-353`), returning `some (p, t)`
where `s[p .. p + t)` is a longest repeat inside `s[i .. i + ℓ)`, or `none` if none exists. -/
@[expose] def query (idx : LongestRepeatIndex) (i ℓ : ℕ) : TimeM ℕ (Option (ℕ × ℕ)) := do
  let c1 ← idx.fwdDom.query i (i + ℓ)
  let c2 ← idx.revDom.query (idx.len - (i + ℓ)) (idx.len - i)
  let c3 ← idx.queryBorder i ℓ
  let b1 := c1.map fun (t, p) => (p, t)
  let b2 := c2.map fun (t, p) => (p, t)
  ⟨pickBest (pickBest b1 b2) c3, 1⟩

/-- Total RAM word-space charge of `LongestRepeatIndex`. -/
@[expose] def wordSpace (idx : LongestRepeatIndex) : ℕ :=
  1 + idx.fwdDom.wordSpace (fun _ => 1) + idx.revDom.wordSpace (fun _ => 1) +
    idx.borderTries.size +
    idx.borderTries.foldl (fun acc tr => acc + tr.wordSpace (fun _ => 2)) 0

/-! ## Structural Lemmas on `borderEntries`, `fwdPoints`, `revPoints` -/

private theorem keyBits_pos (n : ℕ) : 1 ≤ keyBits n := by
  unfold keyBits; omega

private theorem lt_pow_keyBits (n : ℕ) : n < 2 ^ keyBits n :=
  lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 1))

private theorem borderEntries_sorted {α : Type*} [DecidableEq α] (s : List α) (i : ℕ) :
    ((borderEntries s i).map Prod.fst).Pairwise (· < ·) := by
  unfold borderEntries
  rw [List.map_map, List.pairwise_map]
  have hpw : ((List.range (s.length + 1)).filter fun t =>
      decide (IsRightClosedRepeat s i t)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hmem : ∀ t ∈ (List.range (s.length + 1)).filter fun t =>
      decide (IsRightClosedRepeat s i t), IsRightClosedRepeat s i t := fun t ht => by
    simpa using (List.mem_filter.mp ht).2
  generalize ((List.range (s.length + 1)).filter fun t => decide (IsRightClosedRepeat s i t)) = ts
    at hpw hmem ⊢
  induction ts with
  | nil => simp
  | cons t₁ rest ih =>
    rw [List.pairwise_cons] at hpw ⊢
    refine ⟨fun t₂ ht₂ => ?_, ih hpw.2 (fun t ht => hmem t (List.mem_cons_of_mem _ ht))⟩
    have hR₁ : IsRightClosedRepeat s i t₁ := hmem t₁ List.mem_cons_self
    have hR₂ : IsRightClosedRepeat s i t₂ := hmem t₂ (List.mem_cons_of_mem _ ht₂)
    have ⟨q₁, hnext₁, _⟩ := hR₁
    have ⟨q₂, hnext₂, _⟩ := hR₂
    have hqlt : q₁ < q₂ :=
      rightClosedRepeat_nextOcc_strictMono hR₁ hnext₁ hnext₂ (hpw.1 t₂ ht₂)
    have hlt := hpw.1 t₂ ht₂
    simp only [Function.comp_def, nextOcc_eq_of_isNextOcc hnext₁, nextOcc_eq_of_isNextOcc hnext₂]
    omega

private theorem borderEntries_bound {α : Type*} [DecidableEq α] (s : List α) (i : ℕ) :
    ∀ e ∈ borderEntries s i, e.1 < 2 ^ keyBits s.length := by
  intro e he
  simp only [borderEntries, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at he
  obtain ⟨t, ⟨_, hR⟩, rfl⟩ := he
  have ⟨q, hnext, _⟩ := hR
  rw [nextOcc_eq_of_isNextOcc hnext]
  exact lt_of_le_of_lt hnext.add_le (lt_pow_keyBits s.length)

private theorem mem_borderEntries_iff {α : Type*} [DecidableEq α] {s : List α} {i : ℕ}
    {e : ℕ × (ℕ × ℕ)} :
    e ∈ borderEntries s i ↔
      IsRightClosedRepeat s i e.2.2 ∧ IsNextOcc s i e.2.2 e.2.1 ∧ e.1 = e.2.1 + e.2.2 := by
  simp only [borderEntries, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ⟨_, hR⟩, rfl⟩
    have ⟨q, hnext, _⟩ := hR
    rw [nextOcc_eq_of_isNextOcc hnext]
    exact ⟨hR, hnext, rfl⟩
  · rintro ⟨hR, hnext, he1⟩
    have ht_lt : e.2.2 < s.length + 1 := by have := hnext.add_le; omega
    refine ⟨e.2.2, ⟨ht_lt, hR⟩, ?_⟩
    rw [nextOcc_eq_of_isNextOcc hnext]
    rcases e with ⟨k, ⟨q, t⟩⟩
    dsimp only at he1 ⊢
    rw [he1]

private theorem sum_range_eq_finset_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private theorem sum_length_borderEntries {α : Type*} [DecidableEq α] (s : List α) :
    ((List.range s.length).map fun i => (borderEntries s i).length).sum =
      (rightClosedRepeats s).card := by
  have h1 : ∀ i, (borderEntries s i).length =
      ((Finset.range (s.length + 1)).filter fun t => IsRightClosedRepeat s i t).card := by
    intro i
    simp only [borderEntries, List.length_map]
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1
    ext t
    simp
  simp only [h1]
  rw [sum_range_eq_finset_sum]
  have hbi : rightClosedRepeats s =
      (Finset.range s.length).biUnion fun i =>
        ((Finset.range (s.length + 1)).filter fun t => IsRightClosedRepeat s i t).map
          ⟨fun t => (i, t), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨i, t⟩
    rw [mem_rightClosedRepeats_iff]
    simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hR
      have ⟨q, hq, _⟩ := hR
      have := hq.left_add_lt
      have := hq.add_le
      exact ⟨i, by omega, t, ⟨by omega, hR⟩, rfl⟩
    · rintro ⟨a, _, b, ⟨_, hR⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hR
  rw [hbi, Finset.card_biUnion]
  · simp
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map, Finset.mem_filter] at hx₁ hx₂
    obtain ⟨t₁, _, rfl⟩ := hx₁
    obtain ⟨t₂, _, hEq⟩ := hx₂
    exact hne (Prod.mk.inj hEq).1.symm

private theorem length_fwdPoints {α : Type*} [DecidableEq α] (s : List α) :
    (fwdPoints s).length = (rightClosedRepeats s).card := by
  unfold fwdPoints
  rw [List.length_flatMap]
  simpa [borderEntries] using sum_length_borderEntries s

private theorem length_revPoints {α : Type*} [DecidableEq α] (s : List α) :
    (revPoints s).length = (rightClosedRepeats s.reverse).card := by
  unfold revPoints
  rw [List.length_flatMap]
  simpa [borderEntries] using sum_length_borderEntries s.reverse

private theorem fwdPoints_bound {α : Type*} [DecidableEq α] (s : List α) :
    ∀ pt ∈ fwdPoints s, pt.x < 2 ^ keyBits s.length ∧ pt.y < 2 ^ keyBits s.length := by
  intro pt hpt
  simp only [fwdPoints, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hpt
  obtain ⟨p, hp, t, ⟨_, hR⟩, rfl⟩ := hpt
  have ⟨q, hnext, _⟩ := hR
  dsimp only
  rw [nextOcc_eq_of_isNextOcc hnext]
  exact ⟨lt_trans hp (lt_pow_keyBits s.length),
    lt_of_le_of_lt hnext.add_le (lt_pow_keyBits s.length)⟩

private theorem revPoints_bound {α : Type*} [DecidableEq α] (s : List α) :
    ∀ pt ∈ revPoints s, pt.x < 2 ^ keyBits s.length ∧ pt.y < 2 ^ keyBits s.length := by
  intro pt hpt
  simp only [revPoints, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hpt
  obtain ⟨p', hp', t, ⟨_, hR⟩, rfl⟩ := hpt
  have ⟨q', hnext, _⟩ := hR
  dsimp only
  rw [nextOcc_eq_of_isNextOcc hnext]
  have hlen : s.reverse.length = s.length := List.length_reverse
  have hq'le : q' + t ≤ s.length := hlen ▸ hnext.add_le
  exact ⟨lt_trans (hlen ▸ hp') (lt_pow_keyBits s.length),
    lt_of_le_of_lt hq'le (lt_pow_keyBits s.length)⟩

private theorem mem_fwdPoints_iff {α : Type*} [DecidableEq α] {s : List α}
    {pt : WeightedPoint ℕ} :
    pt ∈ fwdPoints s ↔
      ∃ q, IsRightClosedRepeat s pt.x pt.weight ∧ IsNextOcc s pt.x pt.weight q ∧
        pt.y = q + pt.weight ∧ pt.payload = pt.x := by
  simp only [fwdPoints, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨p, _, t, ⟨_, hR⟩, rfl⟩
    have ⟨q, hnext, _⟩ := hR
    exact ⟨q, hR, hnext, by simp [nextOcc_eq_of_isNextOcc hnext], rfl⟩
  · rintro ⟨q, hR, hnext, hy, hpay⟩
    have hp_lt : pt.x < s.length := by have := hnext.left_add_lt; omega
    have ht_lt : pt.weight < s.length + 1 := by have := hnext.add_le; omega
    refine ⟨pt.x, hp_lt, pt.weight, ⟨ht_lt, hR⟩, ?_⟩
    rw [nextOcc_eq_of_isNextOcc hnext]
    ext <;> simp [hy, hpay]

private theorem mem_revPoints_iff {α : Type*} [DecidableEq α] {s : List α}
    {pt : WeightedPoint ℕ} :
    pt ∈ revPoints s ↔
      ∃ q', IsRightClosedRepeat s.reverse pt.x pt.weight ∧ IsNextOcc s.reverse pt.x pt.weight q' ∧
        pt.y = q' + pt.weight ∧ pt.payload = s.length - (q' + pt.weight) := by
  simp only [revPoints, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨p', _, t, ⟨_, hR⟩, rfl⟩
    have ⟨q', hnext, _⟩ := hR
    exact ⟨q', hR, hnext, by simp [nextOcc_eq_of_isNextOcc hnext],
      by simp [nextOcc_eq_of_isNextOcc hnext]⟩
  · rintro ⟨q', hR, hnext, hy, hpay⟩
    have hp_lt : pt.x < s.reverse.length := by have := hnext.left_add_lt; omega
    have ht_lt : pt.weight < s.reverse.length + 1 := by have := hnext.add_le; omega
    refine ⟨pt.x, hp_lt, pt.weight, ⟨ht_lt, hR⟩, ?_⟩
    rw [nextOcc_eq_of_isNextOcc hnext]
    ext <;> simp [hy, hpay]

/-! ## Main Space Bound (`O(n log n)`) -/

private theorem list_sum_map_le {α : Type*} {l : List α} {f g : α → ℕ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem list_sum_add_const {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x => f x + c).sum = (l.map f).sum + c * l.length := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

private theorem list_sum_const_mul {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Explicit `O(n log n)` RAM word-space bound for `LongestRepeatIndex.build` (`main.tex:341`). -/
theorem wordSpace_build_le {α : Type*} [DecidableEq α] (s : List α) :
    (build s).wordSpace ≤ 1744 * s.length * Nat.log 2 s.length + 2 * s.length + 131 := by
  set n := s.length
  set w := keyBits n
  have hw : 1 ≤ w := keyBits_pos n
  have hrc_fwd : (rightClosedRepeats s).card ≤ 2 * n * Nat.log 2 n := card_rightClosedRepeats_le s
  have hrc_rev : (rightClosedRepeats s.reverse).card ≤ 2 * n * Nat.log 2 n := by
    simpa [List.length_reverse] using card_rightClosedRepeats_le s.reverse
  have hfwd_sp : (DominanceMax2D.build w (fwdPoints s)).wordSpace (fun _ => 1) ≤
      844 * n * Nat.log 2 n + 65 := by
    have h1 := DominanceMax2D.wordSpace_build_le (fun _ : ℕ => 1) hw (fwdPoints_bound s)
    have h2 : ((fwdPoints s).map fun _ => (1 : ℕ)).sum = (fwdPoints s).length := by simp
    have h3 : (fwdPoints s).length = (rightClosedRepeats s).card := length_fwdPoints s
    nlinarith
  have hrev_sp : (DominanceMax2D.build w (revPoints s)).wordSpace (fun _ => 1) ≤
      844 * n * Nat.log 2 n + 65 := by
    have h1 := DominanceMax2D.wordSpace_build_le (fun _ : ℕ => 1) hw (revPoints_bound s)
    have h2 : ((revPoints s).map fun _ => (1 : ℕ)).sum = (revPoints s).length := by simp
    have h3 : (revPoints s).length = (rightClosedRepeats s.reverse).card := length_revPoints s
    nlinarith
  set arr := ((List.range n).map fun i => StaticYFast.build w (borderEntries s i)).toArray
  have harr_sz : arr.size = n := by simp [arr]
  have hbor_sp : arr.foldl (fun acc tr => acc + tr.wordSpace (fun _ => 2)) 0 ≤
      56 * n * Nat.log 2 n + n := by
    rw [array_foldl_add_eq_sum, Nat.zero_add]
    simp only [arr, List.map_map]
    have hterm : ∀ i ∈ List.range n,
        (StaticYFast.build w (borderEntries s i)).wordSpace (fun _ => 2) ≤
          28 * (borderEntries s i).length + 1 := by
      intro i _
      have hyf := StaticYFast.wordSpace_build_le (fun _ : ℕ × ℕ => 2) hw (borderEntries s i)
      simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hyf
      omega
    calc _ ≤ ((List.range n).map fun i => 28 * (borderEntries s i).length + 1).sum :=
          list_sum_map_le hterm
      _ = 28 * ((List.range n).map fun i => (borderEntries s i).length).sum + 1 * n := by
          rw [list_sum_add_const, list_sum_const_mul, List.length_range]
      _ = 28 * (rightClosedRepeats s).card + n := by rw [sum_length_borderEntries s]; omega
      _ ≤ 56 * n * Nat.log 2 n + n := by nlinarith
  change 1 + (DominanceMax2D.build w (fwdPoints s)).wordSpace (fun _ => 1) +
      (DominanceMax2D.build w (revPoints s)).wordSpace (fun _ => 1) + arr.size +
      arr.foldl (fun acc tr => acc + tr.wordSpace (fun _ => 2)) 0 ≤
    1744 * n * Nat.log 2 n + 2 * n + 131
  nlinarith

/-! ## Exact Longest Substring Repeat Correctness (`main.tex:347-353`) -/

private theorem pickBest_some_cases {c₁ c₂ : Option (ℕ × ℕ)} {p t : ℕ}
    (h : pickBest c₁ c₂ = some (p, t)) :
    (c₁ = some (p, t) ∨ c₂ = some (p, t)) ∧
    (∀ p₁ t₁, c₁ = some (p₁, t₁) → t₁ ≤ t) ∧
    (∀ p₂ t₂, c₂ = some (p₂, t₂) → t₂ ≤ t) := by
  cases c₁ with
  | none =>
    simp only [pickBest] at h
    exact ⟨Or.inr h, fun _ _ hc => by simp at hc, fun _ _ hc => by
      rw [hc] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact le_rfl⟩
  | some a =>
    rcases a with ⟨p₁, t₁⟩
    cases c₂ with
    | none =>
      simp only [pickBest] at h
      exact ⟨Or.inl h, fun _ _ hc => by
        rw [hc] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact le_rfl,
        fun _ _ hc => by simp at hc⟩
    | some b =>
      rcases b with ⟨p₂, t₂⟩
      simp only [pickBest] at h
      split_ifs at h with hle
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine ⟨Or.inl rfl, fun _ _ hc => ?_, fun _ _ hc => ?_⟩
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hc); exact le_rfl
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hc); exact hle
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        refine ⟨Or.inr rfl, fun _ _ hc => ?_, fun _ _ hc => ?_⟩
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hc); omega
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hc); exact le_rfl

private theorem pickBest_eq_none_iff {c₁ c₂ : Option (ℕ × ℕ)} :
    pickBest c₁ c₂ = none ↔ c₁ = none ∧ c₂ = none := by
  cases c₁ with
  | none => simp [pickBest]
  | some a =>
    rcases a with ⟨p₁, t₁⟩
    cases c₂ with
    | none => simp [pickBest]
    | some b =>
      rcases b with ⟨p₂, t₂⟩
      simp only [pickBest]
      split_ifs <;> simp

/-- Exact correctness of `LongestRepeatIndex.query` (`main.tex:347-353`): for every valid
substring `s[i .. i + ℓ)` (`i + ℓ ≤ |s|`),
* if `query` returns `some (p, t)`, then `s[p .. p + t)` is a repeat in `s[i .. i + ℓ)` of
  maximum possible length among all repeats of `s[i .. i + ℓ)`;
* `query` returns `none` iff `s[i .. i + ℓ)` has no non-empty repeat. -/
theorem query_build_spec {α : Type*} [DecidableEq α] (s : List α) {i ℓ : ℕ}
    (hbd : i + ℓ ≤ s.length) :
    (∀ p t, ((build s).query i ℓ).ret = some (p, t) →
      IsSubstringRepeat s i ℓ p t ∧
      (∀ p' t', IsSubstringRepeat s i ℓ p' t' → t' ≤ t) ∧
      IsRepeat (substring s i ℓ) (substring s p t) ∧
      (∀ u, IsRepeat (substring s i ℓ) u → u.length ≤ t)) ∧
    (((build s).query i ℓ).ret = none ↔
      ∀ u, 0 < u.length → ¬ IsRepeat (substring s i ℓ) u) := by
  set n := s.length
  set w := keyBits n
  have hw : 1 ≤ w := keyBits_pos n
  obtain ⟨hfwd_some, hfwd_none⟩ :=
    DominanceMax2D.query_build_spec hw (fwdPoints_bound s) i (i + ℓ)
  obtain ⟨hrev_some, hrev_none⟩ :=
    DominanceMax2D.query_build_spec hw (revPoints_bound s) (n - (i + ℓ)) (n - i)
  set c1 := ((DominanceMax2D.build w (fwdPoints s)).query i (i + ℓ)).ret
  set c2 := ((DominanceMax2D.build w (revPoints s)).query (n - (i + ℓ)) (n - i)).ret
  set bTries := ((List.range n).map fun j => StaticYFast.build w (borderEntries s j)).toArray
  set c3 := ((build s).queryBorder i ℓ).ret
  set b1 := c1.map fun (t, p) => (p, t)
  set b2 := c2.map fun (t, p) => (p, t)
  have hret_eq : ((build s).query i ℓ).ret = pickBest (pickBest b1 b2) c3 := by
    unfold query
    simp only [TimeM.ret_bind]
    rfl
  -- Soundness of each of the 3 candidates
  have hb1_sound : ∀ p t, b1 = some (p, t) → IsSubstringRepeat s i ℓ p t := by
    intro p t hb1
    cases hc1 : c1 with
    | none => simp [b1, hc1] at hb1
    | some tp =>
      rcases tp with ⟨t', p'⟩
      simp only [b1, hc1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb1
      obtain ⟨rfl, rfl⟩ := hb1
      obtain ⟨⟨pt, hpt_mem, hpt_x, hpt_y, hpt_wt, hpt_pay⟩, _⟩ := hfwd_some t' p' hc1
      obtain ⟨q, _, hnext, hy, hpay⟩ := mem_fwdPoints_iff.mp hpt_mem
      refine ⟨by rw [← hpt_wt]; exact hnext.pos_len, by omega, q, ?_, ?_, ?_⟩
      · have := hnext.lt; omega
      · omega
      · have hx : pt.x = p' := by omega
        have hwt : pt.weight = t' := hpt_wt
        rw [← hx, ← hwt]; exact hnext.sub_eq
  have hb2_sound : ∀ p t, b2 = some (p, t) → IsSubstringRepeat s i ℓ p t := by
    intro p t hb2
    cases hc2 : c2 with
    | none => simp [b2, hc2] at hb2
    | some tp =>
      rcases tp with ⟨t', p'⟩
      simp only [b2, hc2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      obtain ⟨⟨pt, hpt_mem, hpt_x, hpt_y, hpt_wt, hpt_pay⟩, _⟩ := hrev_some t' p' hc2
      obtain ⟨q', _, hnext', hy', hpay'⟩ := mem_revPoints_iff.mp hpt_mem
      have hlen_rev : s.reverse.length = n := List.length_reverse
      have hq'le : q' + pt.weight ≤ n := hlen_rev ▸ hnext'.add_le
      have hp'lt : pt.x < q' := hnext'.lt
      set qOrig := n - (pt.x + pt.weight)
      have hsub_orig : substring s qOrig pt.weight = substring s p' pt.weight := by
        have h1 : n - (p' + pt.weight) = q' := by omega
        have h2 : n - (qOrig + pt.weight) = pt.x := by omega
        have h3 := (substring_reverse_eq_iff (s := s) (i := p') (j := qOrig) (t := pt.weight)
          (by omega) (by omega)).mp (by rw [h1, h2]; exact hnext'.sub_eq)
        exact h3.symm
      refine ⟨by rw [← hpt_wt]; exact hnext'.pos_len, by omega, qOrig, by omega, by omega, ?_⟩
      rw [← hpt_wt]; exact hsub_orig
  have hb3_sound : ∀ p t, c3 = some (p, t) → IsSubstringRepeat s i ℓ p t := by
    intro p t hc3
    change (queryBorder (build s) i ℓ).ret = some (p, t) at hc3
    unfold queryBorder build at hc3
    dsimp only at hc3
    change (if hi : i < bTries.size then do
        match ← (bTries[i]'hi).succ (i + ℓ) with
        | some (_, (q, _)) => if q < i + ℓ then ⟨some (i, i + ℓ - q), 1⟩ else ⟨none, 1⟩
        | none => ⟨none, 1⟩
      else ⟨none, 1⟩ : TimeM ℕ (Option (ℕ × ℕ))).ret = some (p, t) at hc3
    by_cases hi : i < bTries.size
    · simp only [hi, ↓reduceDIte, TimeM.ret_bind] at hc3
      have hi_n : i < n := by simpa [bTries] using hi
      have hget : bTries[i]'hi = StaticYFast.build w (borderEntries s i) := by simp [bTries]
      rw [hget] at hc3
      obtain ⟨hsucc_some, _⟩ := StaticYFast.succ_build_spec hw (borderEntries_sorted s i)
        (borderEntries_bound s i) (i + ℓ)
      cases hs : ((StaticYFast.build w (borderEntries s i)).succ (i + ℓ)).ret with
      | none => rw [hs] at hc3; simp at hc3
      | some entry =>
        rcases entry with ⟨k, ⟨q, tx⟩⟩
        rw [hs] at hc3
        dsimp only at hc3
        by_cases hqlt : q < i + ℓ
        · simp only [hqlt, ↓reduceIte] at hc3
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc3)
          obtain ⟨hmem, hge, _⟩ := (hsucc_some (k, (q, tx))).mp hs
          obtain ⟨_, hnext, hk_eq⟩ := mem_borderEntries_iff.mp hmem
          dsimp only at hnext hk_eq hge
          refine ⟨by omega, le_rfl, q, hnext.lt, by omega, ?_⟩
          exact substring_eq_of_le (by omega : i + ℓ - q ≤ tx) hnext.sub_eq
        · simp only [hqlt, ↓reduceIte] at hc3; simp at hc3
    · simp only [hi, ↓reduceDIte] at hc3; simp at hc3
  have hsound_all : ∀ p t, pickBest (pickBest b1 b2) c3 = some (p, t) →
      IsSubstringRepeat s i ℓ p t := by
    intro p t h
    obtain ⟨h12 | h3, _, _⟩ := pickBest_some_cases h
    · obtain ⟨h1 | h2, _, _⟩ := pickBest_some_cases h12
      · exact hb1_sound p t h1
      · exact hb2_sound p t h2
    · exact hb3_sound p t h3
  -- Completeness: if any repeat exists in `s[i .. i + ℓ)`, take one of maximum length `tMax`
  -- and show one of `b1`, `b2`, `c3` achieves length `≥ tMax`.
  have hcomplete : ∀ p0 t0, IsSubstringRepeat s i ℓ p0 t0 →
      ∃ p t, pickBest (pickBest b1 b2) c3 = some (p, t) ∧ t0 ≤ t := by
    intro p0 t0 hrep0
    -- Take maximum repeat length `tMax` in `s[i .. i + ℓ)`
    classical
    let Tset := (Finset.range (ℓ + 1)).filter fun t => ∃ p, IsSubstringRepeat s i ℓ p t
    have ht0_mem : t0 ∈ Tset := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, p0, hrep0⟩
      obtain ⟨_, hip0, q0, hpq0, hqt0, _⟩ := hrep0; omega
    have hTne : Tset.Nonempty := ⟨t0, ht0_mem⟩
    let tMax := Tset.max' hTne
    have htMax_mem : tMax ∈ Tset := Finset.max'_mem Tset hTne
    have ht0_le : t0 ≤ tMax := Finset.le_max' Tset t0 ht0_mem
    obtain ⟨pMax, hpMax⟩ := (Finset.mem_filter.mp htMax_mem).2
    have hmax_all : ∀ p' t', IsSubstringRepeat s i ℓ p' t' → t' ≤ tMax := by
      intro p' t' hrep'
      have ht'mem : t' ∈ Tset := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, p', hrep'⟩
        obtain ⟨_, hip', q', hpq', hqt', _⟩ := hrep'; omega
      exact Finset.le_max' Tset t' ht'mem
    obtain ⟨htMax_pos, hipMax, qMax, hpqMax, hqtMax, hsubMax⟩ := hpMax
    -- Helper: if any of b1, b2, c3 returns some (_, t) with tMax ≤ t, pickBest returns ≥ tMax
    have hlift : (∃ p t, b1 = some (p, t) ∧ tMax ≤ t) ∨
        (∃ p t, b2 = some (p, t) ∧ tMax ≤ t) ∨
        (∃ p t, c3 = some (p, t) ∧ tMax ≤ t) →
        ∃ p t, pickBest (pickBest b1 b2) c3 = some (p, t) ∧ t0 ≤ t := by
      intro hor
      cases hres : pickBest (pickBest b1 b2) c3 with
      | none =>
        obtain ⟨h12, h3⟩ := pickBest_eq_none_iff.mp hres
        obtain ⟨h1, h2⟩ := pickBest_eq_none_iff.mp h12
        rcases hor with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
        · rw [h1] at h; simp at h
        · rw [h2] at h; simp at h
        · rw [h3] at h; simp at h
      | some pt =>
        rcases pt with ⟨p, t⟩
        obtain ⟨_, h12_le, h3_le⟩ := pickBest_some_cases hres
        refine ⟨p, t, rfl, ?_⟩
        rcases hor with ⟨p₁, t₁, h1, ht1⟩ | ⟨p₂, t₂, h2, ht2⟩ | ⟨p₃, t₃, h3, ht3⟩
        · cases h12 : pickBest b1 b2 with
          | none => rw [(pickBest_eq_none_iff.mp h12).1] at h1; simp at h1
          | some ab =>
            have hab := (pickBest_some_cases h12).2.1 p₁ t₁ h1
            have ht_ge := h12_le ab.1 ab.2 h12
            omega
        · cases h12 : pickBest b1 b2 with
          | none => rw [(pickBest_eq_none_iff.mp h12).2] at h2; simp at h2
          | some ab =>
            have hab := (pickBest_some_cases h12).2.2 p₂ t₂ h2
            have ht_ge := h12_le ab.1 ab.2 h12
            omega
        · have ht_ge := h3_le p₃ t₃ h3; omega
    apply hlift
    -- Split into Case 1 (`qMax + tMax < i + ℓ`), Case 2 (`i < pMax`), and
    -- Case 3 (`pMax = i ∧ qMax + tMax = i + ℓ`).
    by_cases hcase1 : qMax + tMax < i + ℓ
    · left
      obtain ⟨q₁, hR₁, hnext₁, hip₁, hq₁t⟩ :=
        max_repeat_case1 hbd htMax_pos hipMax hpqMax hcase1 hsubMax hmax_all
      set pt₁ : WeightedPoint ℕ := { x := pMax, y := q₁ + tMax, weight := tMax, payload := pMax }
      have hpt₁_mem : pt₁ ∈ fwdPoints s :=
        mem_fwdPoints_iff.mpr ⟨q₁, hR₁, hnext₁, rfl, rfl⟩
      cases hc1 : c1 with
      | none =>
        have hno := hfwd_none.mp hc1 pt₁ hpt₁_mem hip₁
        dsimp only [pt₁] at hno; omega
      | some tp =>
        rcases tp with ⟨t', p'⟩
        have hge := (hfwd_some t' p' hc1).2 pt₁ hpt₁_mem hip₁ hq₁t
        exact ⟨p', t', by simp [b1, hc1], hge⟩
    · by_cases hcase2 : i < pMax
      · right; left
        obtain ⟨p', q', hR', hnext', hp'ge, hq'le⟩ :=
          max_repeat_case2 hbd htMax_pos hcase2 hpqMax hqtMax hsubMax hmax_all
        set pt₂ : WeightedPoint ℕ :=
          { x := p', y := q' + tMax, weight := tMax, payload := n - (q' + tMax) }
        have hpt₂_mem : pt₂ ∈ revPoints s :=
          mem_revPoints_iff.mpr ⟨q', hR', hnext', rfl, rfl⟩
        cases hc2 : c2 with
        | none =>
          have hno := hrev_none.mp hc2 pt₂ hpt₂_mem hp'ge
          dsimp only [pt₂] at hno; omega
        | some tp =>
          rcases tp with ⟨t', pOrig⟩
          have hge := (hrev_some t' pOrig hc2).2 pt₂ hpt₂_mem hp'ge hq'le
          exact ⟨pOrig, t', by simp [b2, hc2], hge⟩
      · have hp_eq : pMax = i := by omega
        have hqt_eq : qMax + tMax = i + ℓ := by omega
        subst pMax
        -- Check whether there is an intermediate occurrence `k ∈ (i, qMax)` (if so, Case 1!)
        by_cases hmid : ∃ k, i < k ∧ k < qMax ∧ substring s k tMax = substring s i tMax
        · left
          obtain ⟨k, hik, hkq, hsubk⟩ := hmid
          obtain ⟨q₁, hR₁, hnext₁, hip₁, hq₁t⟩ :=
            max_repeat_case1 hbd htMax_pos le_rfl hik (by omega) hsubk hmax_all
          set pt₁ : WeightedPoint ℕ := { x := i, y := q₁ + tMax, weight := tMax, payload := i }
          have hpt₁_mem : pt₁ ∈ fwdPoints s :=
            mem_fwdPoints_iff.mpr ⟨q₁, hR₁, hnext₁, rfl, rfl⟩
          cases hc1 : c1 with
          | none =>
            have hno := hfwd_none.mp hc1 pt₁ hpt₁_mem hip₁
            dsimp only [pt₁] at hno; omega
          | some tp =>
            rcases tp with ⟨t', p'⟩
            have hge := (hfwd_some t' p' hc1).2 pt₁ hpt₁_mem hip₁ hq₁t
            exact ⟨p', t', by simp [b1, hc1], hge⟩
        · right; right
          push Not at hmid
          obtain ⟨tStar, htStar_ge, hR_star, hnext_star, hqt_star⟩ :=
            max_repeat_case3 hbd htMax_pos hpqMax hqt_eq hsubMax hmid
          have hi_n : i < n := by omega
          have hi_sz : i < bTries.size := by simp [bTries, hi_n]
          have hget : bTries[i]'hi_sz = StaticYFast.build w (borderEntries s i) := by simp [bTries]
          obtain ⟨hsucc_some, hsucc_none⟩ := StaticYFast.succ_build_spec hw
            (borderEntries_sorted s i) (borderEntries_bound s i) (i + ℓ)
          set eStar : ℕ × (ℕ × ℕ) := (qMax + tStar, (qMax, tStar))
          have heStar_mem : eStar ∈ borderEntries s i :=
            mem_borderEntries_iff.mpr ⟨hR_star, hnext_star, rfl⟩
          cases hs : ((StaticYFast.build w (borderEntries s i)).succ (i + ℓ)).ret with
          | none =>
            have hlt := hsucc_none.mp hs eStar heStar_mem
            dsimp only [eStar] at hlt; omega
          | some entry =>
            rcases entry with ⟨kx, ⟨qx, tx⟩⟩
            obtain ⟨hmem_x, hge_x, hmin_x⟩ := (hsucc_some (kx, (qx, tx))).mp hs
            obtain ⟨hR_x, hnext_x, hkx_eq⟩ := mem_borderEntries_iff.mp hmem_x
            dsimp only at hR_x hnext_x hkx_eq hge_x hmin_x
            have hkx_le : qx + tx ≤ qMax + tStar := by
              have := hmin_x eStar heStar_mem hqt_star
              dsimp only [eStar] at this; omega
            have hqx_le : qx ≤ qMax := by
              by_contra hgt
              have hq_gt : qMax < qx := by omega
              rcases lt_trichotomy tx tStar with hlt | rfl | hgt_t
              · have := rightClosedRepeat_nextOcc_strictMono hR_x hnext_x hnext_star hlt; omega
              · obtain rfl := hnext_x.unique hnext_star; omega
              · omega
            have hqx_lt : qx < i + ℓ := by omega
            refine ⟨i, i + ℓ - qx, ?_, by omega⟩
            change (queryBorder (build s) i ℓ).ret = some (i, i + ℓ - qx)
            unfold queryBorder build
            dsimp only
            change (if hi : i < bTries.size then do
                match ← (bTries[i]'hi).succ (i + ℓ) with
                | some (_, (q, _)) => if q < i + ℓ then ⟨some (i, i + ℓ - q), 1⟩ else ⟨none, 1⟩
                | none => ⟨none, 1⟩
              else ⟨none, 1⟩ : TimeM ℕ (Option (ℕ × ℕ))).ret = some (i, i + ℓ - qx)
            simp only [hi_sz, ↓reduceDIte, TimeM.ret_bind, hget, hs, hqx_lt, ↓reduceIte]
  -- Combine soundness + completeness
  rw [hret_eq]
  refine ⟨fun p t hres => ?_, ?_⟩
  · have hrep := hsound_all p t hres
    have hmax_rep : ∀ p' t', IsSubstringRepeat s i ℓ p' t' → t' ≤ t := by
      intro p' t' hrep'
      obtain ⟨p₂, t₂, hres₂, ht'le⟩ := hcomplete p' t' hrep'
      rw [hres] at hres₂
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hres₂)
      exact ht'le
    have hrepeat_u := (isSubstringRepeat_imp_isRepeat hbd hrep).1
    have hmax_u : ∀ u, IsRepeat (substring s i ℓ) u → u.length ≤ t := by
      intro u hu
      by_cases h0 : u.length = 0
      · omega
      · obtain ⟨p', hrep', _⟩ := isRepeat_substring_imp_exists hbd (by omega) hu
        exact hmax_rep p' u.length hrep'
    exact ⟨hrep, hmax_rep, hrepeat_u, hmax_u⟩
  · constructor
    · intro hnone u hu hrep
      obtain ⟨p', hrep', _⟩ := isRepeat_substring_imp_exists hbd hu hrep
      obtain ⟨p₂, t₂, hres₂, _⟩ := hcomplete p' u.length hrep'
      rw [hnone] at hres₂; simp at hres₂
    · intro hno
      cases hres : pickBest (pickBest b1 b2) c3 with
      | none => rfl
      | some pt =>
        rcases pt with ⟨p, t⟩
        have hrep := hsound_all p t hres
        have ⟨hrepeat, hlen⟩ := isSubstringRepeat_imp_isRepeat hbd hrep
        exact absurd hrepeat (hno (substring s p t) (by rw [hlen]; exact hrep.1))

/-! ## Worst-Case Query Time Bounds (`O((log log n)^2)` and `O(log^ε n)`) -/

private theorem log_keyBits_succ_le (n : ℕ) :
    Nat.log 2 (keyBits n + 1) + 1 ≤ Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1 := by
  unfold keyBits
  have h1 : Nat.log 2 (n + 1) + 1 + 1 ≤ Nat.log 2 (n + 2) + 2 :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 2
  exact Nat.add_le_add_right (Nat.log_mono_right h1) 1

private theorem log_log_pts_le {n m : ℕ} (hm : m ≤ 2 * n * Nat.log 2 n) :
    Nat.log 2 (Nat.log 2 (2 * m + 1) + 2) + 1 ≤
      Nat.log 2 (Nat.log 2 (n + 2) + 2) + 3 := by
  have hm_sq : 2 * m + 1 ≤ 4 * (n + 2) * (n + 2) := by
    have hlog_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    have h1 : 2 * n * Nat.log 2 n ≤ 2 * n * n := Nat.mul_le_mul_left (2 * n) hlog_le
    nlinarith
  have hlog1 : Nat.log 2 (2 * m + 1) ≤ 2 * Nat.log 2 (n + 2) + 4 := by
    have hlt : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 2)
    have hpow : 4 * (n + 2) * (n + 2) < 2 ^ (2 * Nat.log 2 (n + 2) + 4) := by
      have hmul : (n + 2) * (n + 2) <
          2 ^ (Nat.log 2 (n + 2) + 1) * 2 ^ (Nat.log 2 (n + 2) + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      have hexp : 2 ^ (2 * Nat.log 2 (n + 2) + 4) =
          4 * (2 ^ (Nat.log 2 (n + 2) + 1) * 2 ^ (Nat.log 2 (n + 2) + 1)) := by
        rw [← pow_add, show 4 = 2 ^ 2 by norm_num, ← pow_add]
        congr 1; omega
      nlinarith
    have hlt2 : 2 * m + 1 < 2 ^ (2 * Nat.log 2 (n + 2) + 4) := lt_of_le_of_lt hm_sq hpow
    have hlt_log := Nat.log_lt_of_lt_pow (by omega) hlt2
    omega
  have hlog2 : Nat.log 2 (Nat.log 2 (2 * m + 1) + 2) ≤
      Nat.log 2 (Nat.log 2 (n + 2) + 2) + 2 := by
    calc Nat.log 2 (Nat.log 2 (2 * m + 1) + 2)
        ≤ Nat.log 2 ((Nat.log 2 (n + 2) + 2) * 2 * 2) := Nat.log_mono_right (by omega)
      _ = Nat.log 2 (Nat.log 2 (n + 2) + 2) + 2 := by
          rw [Nat.log_mul_base (by omega) (by omega), Nat.log_mul_base (by omega) (by omega)]
  omega

/-- Explicit `O((log log n)^2)` worst-case query time bound for `LongestRepeatIndex.query`. -/
theorem query_time_le {α : Type*} [DecidableEq α] (s : List α) (i ℓ : ℕ) :
    ((build s).query i ℓ).time ≤
      3200 * (Nat.log 2 (Nat.log 2 (s.length + 2) + 2) + 1) ^ 2 := by
  set n := s.length
  set w := keyBits n
  have hw : 1 ≤ w := keyBits_pos n
  set L := Nat.log 2 (Nat.log 2 (n + 2) + 2) + 1
  have hL1 : 1 ≤ L := by omega
  have hLw : Nat.log 2 (w + 1) + 1 ≤ L := log_keyBits_succ_le n
  have hL_fwd : Nat.log 2 (Nat.log 2 (2 * (fwdPoints s).length + 1) + 2) + 1 ≤ L + 2 := by
    apply log_log_pts_le
    rw [length_fwdPoints]; exact card_rightClosedRepeats_le s
  have hL_rev : Nat.log 2 (Nat.log 2 (2 * (revPoints s).length + 1) + 2) + 1 ≤ L + 2 := by
    apply log_log_pts_le
    rw [length_revPoints]
    simpa [List.length_reverse] using card_rightClosedRepeats_le s.reverse
  have ht1 : ((DominanceMax2D.build w (fwdPoints s)).query i (i + ℓ)).time ≤
      260 * L * (L + 2) + 24 := by
    have h1 := DominanceMax2D.query_time_le hw (fwdPoints_bound s) i (i + ℓ)
    have hmul : (Nat.log 2 (w + 1) + 1) *
        (Nat.log 2 (Nat.log 2 (2 * (fwdPoints s).length + 1) + 2) + 1) ≤ L * (L + 2) :=
      Nat.mul_le_mul hLw hL_fwd
    nlinarith
  have ht2 : ((DominanceMax2D.build w (revPoints s)).query (n - (i + ℓ)) (n - i)).time ≤
      260 * L * (L + 2) + 24 := by
    have h1 := DominanceMax2D.query_time_le hw (revPoints_bound s) (n - (i + ℓ)) (n - i)
    have hmul : (Nat.log 2 (w + 1) + 1) *
        (Nat.log 2 (Nat.log 2 (2 * (revPoints s).length + 1) + 2) + 1) ≤ L * (L + 2) :=
      Nat.mul_le_mul hLw hL_rev
    nlinarith
  set bTries := ((List.range n).map fun j => StaticYFast.build w (borderEntries s j)).toArray
  have ht3 : ((build s).queryBorder i ℓ).time ≤ 5 * L + 15 := by
    unfold queryBorder build
    dsimp only
    change (if hi : i < bTries.size then do
        match ← (bTries[i]'hi).succ (i + ℓ) with
        | some (_, (q, _)) => if q < i + ℓ then ⟨some (i, i + ℓ - q), 1⟩ else ⟨none, 1⟩
        | none => ⟨none, 1⟩
      else ⟨none, 1⟩ : TimeM ℕ (Option (ℕ × ℕ))).time ≤ 5 * L + 15
    by_cases hi : i < bTries.size
    · simp only [hi, ↓reduceDIte, TimeM.time_bind]
      have hget : bTries[i]'hi = StaticYFast.build w (borderEntries s i) := by simp [bTries]
      rw [hget]
      have hs := StaticYFast.succ_time_le hw (borderEntries s i) (i + ℓ)
      cases ((StaticYFast.build w (borderEntries s i)).succ (i + ℓ)).ret with
      | none => change _ + 1 ≤ _; omega
      | some entry =>
        rcases entry with ⟨_, ⟨q, _⟩⟩
        dsimp only
        split_ifs <;> (change _ + 1 ≤ _; omega)
    · simp only [hi, ↓reduceDIte]; omega
  unfold query
  simp only [TimeM.time_bind]
  change ((DominanceMax2D.build w (fwdPoints s)).query i (i + ℓ)).time +
      (((DominanceMax2D.build w (revPoints s)).query (n - (i + ℓ)) (n - i)).time +
        (((build s).queryBorder i ℓ).time + 1)) ≤
    3200 * L ^ 2
  nlinarith

/-- Theorem (`main.tex:341`): for every constant `ε > 0`, there exists `C > 0` such that
`LongestRepeatIndex.query` runs in at most `C * (log₂ n)^ε` worst-case time on every string `s`
of length `n ≥ 2` and every substring `s[i .. i + ℓ)`. -/
theorem query_time_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type*} [DecidableEq α] (s : List α), 2 ≤ s.length → ∀ i ℓ,
      (((build s).query i ℓ).time : ℝ) ≤ C * (Real.logb 2 (s.length : ℝ)) ^ ε := by
  obtain ⟨C₀, hC₀, hbound⟩ := polyloglog_le_rpow_log hε
  refine ⟨3200 * C₀, by positivity, fun s hs i ℓ => ?_⟩
  have ht : (((build s).query i ℓ).time : ℝ) ≤
      3200 * (((Nat.log 2 (Nat.log 2 (s.length + 2) + 2) + 1 : ℕ) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast query_time_le s i ℓ
  have h2 := hbound s.length hs
  nlinarith

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Ground witness on `xabxabyWord`: querying `s[1 .. 7) = "abxaby"` finds the unique longest
repeat `"ab"` of length `2` at position `1` (Case 1). -/
theorem xabxaby_longestRepeat_witness :
    ∃ p, ((build xabxabyWord).query 1 6).ret = some (p, 2) ∧
      IsSubstringRepeat xabxabyWord 1 6 p 2 := by
  obtain ⟨h1, h2, _, _, _, _⟩ := xabxaby_closedRepeats_insufficient
  obtain ⟨hsome, hnone⟩ := query_build_spec xabxabyWord (i := 1) (ℓ := 6) (by decide)
  cases hres : ((build xabxabyWord).query 1 6).ret with
  | none =>
    have hrep := isSubstringRepeat_imp_isRepeat (by decide) h1
    exact absurd hrep.1 (hnone.mp hres _ (by rw [hrep.2]; omega))
  | some pt =>
    rcases pt with ⟨p, t⟩
    obtain ⟨hrep, hmax, _, _⟩ := hsome p t hres
    have ht_eq : t = 2 := le_antisymm (h2 p t hrep) (hmax 1 2 h1)
    subst ht_eq
    exact ⟨p, rfl, hrep⟩

/-- Ground witness on `bananaWord`: querying the full string `"banana"` finds a repeat of length
`3` (`"ana"`). -/
theorem banana_longestRepeat_witness :
    ∃ p, ((build bananaWord).query 0 6).ret = some (p, 3) ∧
      IsSubstringRepeat bananaWord 0 6 p 3 := by
  have h3 : IsSubstringRepeat bananaWord 0 6 1 3 :=
    ⟨by omega, by omega, 3, by omega, by omega, by decide⟩
  have hmax3 : ∀ p t, IsSubstringRepeat bananaWord 0 6 p t → t ≤ 3 := by
    rintro p t ⟨ht, _, q, hpq, hqt, hsub⟩
    by_contra hgt
    have h4 : 4 ≤ t := by omega
    have hsub4 : substring bananaWord q 4 = substring bananaWord p 4 :=
      substring_eq_of_le h4 hsub
    have hp_lt : p < 3 := by omega
    have hq_lt : q < 3 := by omega
    have hdec : ∀ p ∈ List.range 3, ∀ q ∈ List.range 3,
        p < q → substring bananaWord q 4 ≠ substring bananaWord p 4 := by decide
    exact hdec p (List.mem_range.mpr hp_lt) q (List.mem_range.mpr hq_lt) hpq hsub4
  obtain ⟨hsome, hnone⟩ := query_build_spec bananaWord (i := 0) (ℓ := 6) (by decide)
  cases hres : ((build bananaWord).query 0 6).ret with
  | none =>
    have hrep := isSubstringRepeat_imp_isRepeat (by decide) h3
    exact absurd hrep.1 (hnone.mp hres _ (by rw [hrep.2]; omega))
  | some pt =>
    rcases pt with ⟨p, t⟩
    obtain ⟨hrep, hmax, _, _⟩ := hsome p t hres
    have ht_eq : t = 3 := le_antisymm (hmax3 p t hrep) (hmax 1 3 h3)
    subst ht_eq
    exact ⟨p, rfl, hrep⟩

/-- Ground Case-3 border witness on `"abca"`: the unique non-empty repeat is the border `"a"` of
length `1` at `p = 0, q = 3`, exercising the `borderTries` successor path. -/
theorem abca_border_longestRepeat_witness :
    let w : List Char := ['a', 'b', 'c', 'a']
    ((build w).query 0 4).ret = some (0, 1) := by
  dsimp only
  set w : List Char := ['a', 'b', 'c', 'a']
  have h1 : IsSubstringRepeat w 0 4 0 1 :=
    ⟨by omega, by omega, 3, by omega, by omega, by decide⟩
  have huniq : ∀ p t, IsSubstringRepeat w 0 4 p t → p = 0 ∧ t = 1 := by
    rintro p t ⟨ht, _, q, hpq, hqt, hsub⟩
    have hp_lt : p < 4 := by omega
    have hq_lt : q < 4 := by omega
    have ht_lt : t < 5 := by omega
    have hdec : ∀ p ∈ List.range 4, ∀ q ∈ List.range 4, ∀ t ∈ List.range 5,
        0 < t → p < q → q + t ≤ 4 → substring w q t = substring w p t → p = 0 ∧ t = 1 := by
      decide
    exact hdec p (List.mem_range.mpr hp_lt) q (List.mem_range.mpr hq_lt)
      t (List.mem_range.mpr ht_lt) ht hpq hqt hsub
  obtain ⟨hsome, hnone⟩ := query_build_spec w (i := 0) (ℓ := 4) (by decide)
  cases hres : ((build w).query 0 4).ret with
  | none =>
    have hrep := isSubstringRepeat_imp_isRepeat (by decide) h1
    exact absurd hrep.1 (hnone.mp hres _ (by rw [hrep.2]; omega))
  | some pt =>
    rcases pt with ⟨p, t⟩
    obtain ⟨hrep, _, _, _⟩ := hsome p t hres
    obtain ⟨rfl, rfl⟩ := huniq p t hrep
    rfl

end LongestRepeatIndex

end Papers.arxiv_2410_00209
