module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.EquivFin

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Find

/-!
# Closed Repeats: Core Definitions and Fundamental Properties

This module formalizes Section 2 (`sec:closed-repeats`, `main.tex:135-152`) of Dmitry Kosolobov,
"Closed Repeats" (`arXiv:2410.00209`).

Strings are represented as `List α` with 0-based half-open substrings `substring s i t = s[i..i+t)`
(corresponding to 1-based closed substrings `s[i+1 .. i+t]` in the source paper).

## Main definitions

* `Papers.arxiv_2410_00209.substring`: half-open substring `s[i .. i + t)`.
* `Papers.arxiv_2410_00209.OccursAt`, `Papers.arxiv_2410_00209.IsRepeat`: occurrences and
  repeats in a string.
* `Papers.arxiv_2410_00209.IsNextOcc`, `Papers.arxiv_2410_00209.nextOcc?`: the closest
  occurrence of `s[i .. i + t)` strictly to the right of `i`.
* `Papers.arxiv_2410_00209.IsRightClosedRepeat`, `Papers.arxiv_2410_00209.IsLeftClosedRepeat`,
  `Papers.arxiv_2410_00209.IsClosedRepeat`: Main definition (`main.tex:140-142`).
* `Papers.arxiv_2410_00209.rightClosedRepeats`, `Papers.arxiv_2410_00209.leftClosedRepeats`,
  `Papers.arxiv_2410_00209.closedRepeats`: finite sets of all (right/left) closed repeat pairs
  `(i, t)`.

## Main results

* `Papers.arxiv_2410_00209.exists_rightClosedRepeat_of_nextOcc`,
  `Papers.arxiv_2410_00209.exists_leftClosedRepeat_of_nextOcc`,
  `Papers.arxiv_2410_00209.exists_closedRepeat_of_nextOcc`: every non-rightmost occurrence of a
  repeat extends to a right closed, left closed, and closed repeat (`main.tex:151`).
* `Papers.arxiv_2410_00209.leftClosedRepeatsEquivReverse`: exact bijection between left closed
  repeats of `s` and right closed repeats of `s.reverse` (`main.tex:183`).
* `Papers.arxiv_2410_00209.banana_closedRepeats`,
  `Papers.arxiv_2410_00209.banana_rightClosedRepeats`,
  `Papers.arxiv_2410_00209.banana_leftClosedRepeats`: the `banana` example (`main.tex:146-148`).
* `Papers.arxiv_2410_00209.abcababc_rightClosedRepeats`: non-uniqueness of right closed repeat
  extensions (`main.tex:151`).
-/

public section

namespace Papers.arxiv_2410_00209

section Substring

variable {α : Type*}

/-- Half-open substring `s[i .. i + t)` of `s`, implemented as `(s.drop i).take t`. -/
@[expose] def substring (s : List α) (i t : ℕ) : List α :=
  (s.drop i).take t

@[simp]
theorem substring_zero (s : List α) (i : ℕ) : substring s i 0 = [] := by
  simp [substring]

@[simp]
theorem substring_nil (i t : ℕ) : substring ([] : List α) i t = [] := by
  simp [substring]

theorem length_substring (s : List α) (i t : ℕ) :
    (substring s i t).length = min t (s.length - i) := by
  simp [substring]

theorem length_substring_of_le {s : List α} {i t : ℕ} (h : i + t ≤ s.length) :
    (substring s i t).length = t := by
  rw [length_substring]
  omega

theorem getElem_substring {s : List α} {i t k : ℕ} (hk : k < (substring s i t).length) :
    (substring s i t)[k]'hk = s[i + k]'(by rw [length_substring] at hk; omega) := by
  simp [substring]

theorem getElem?_substring {s : List α} {i t k : ℕ} (hk : k < t) :
    (substring s i t)[k]? = s[i + k]? := by
  simp [substring, List.getElem?_take_of_lt hk, List.getElem?_drop]

/-- Taking a prefix of a substring yields a shorter substring at the same start position. -/
theorem take_substring (s : List α) (i t k : ℕ) :
    (substring s i t).take k = substring s i (min k t) := by
  simp [substring, List.take_take]

/-- Taking at most `t` elements from `substring s i t` yields `substring s i k`. -/
theorem take_substring_of_le {s : List α} {i t k : ℕ} (h : k ≤ t) :
    (substring s i t).take k = substring s i k := by
  rw [take_substring, Nat.min_eq_left h]

/-- Dropping `d` elements from `substring s i t` shifts the start by `d` and shrinks length by `d`.
-/
theorem drop_substring (s : List α) (i t d : ℕ) :
    (substring s i t).drop d = substring s (i + d) (t - d) := by
  simp [substring, List.drop_take, List.drop_drop]

/-- A sub-window of a substring is the corresponding substring of the outer string. -/
theorem substring_substring {s : List α} {i ℓ d t : ℕ} (hd : d + t ≤ ℓ) :
    substring (substring s i ℓ) d t = substring s (i + d) t := by
  simp only [substring, List.drop_take, List.drop_drop, List.take_take]
  congr 1
  omega

/-- Two in-bounds substrings of the same length coincide iff they agree at every offset `k < t`. -/
theorem substring_eq_iff {s : List α} {i j t : ℕ}
    (hi : i + t ≤ s.length) (hj : j + t ≤ s.length) :
    substring s i t = substring s j t ↔
      ∀ k, (hk : k < t) → s[i + k]'(by omega) = s[j + k]'(by omega) := by
  constructor
  · intro heq k hk
    have h1 : k < (substring s i t).length := by rw [length_substring_of_le hi]; exact hk
    have h2 : k < (substring s j t).length := by rw [length_substring_of_le hj]; exact hk
    have := congrArg (fun l => l[k]?) heq
    rw [getElem?_substring hk, getElem?_substring hk,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  · intro hall
    apply List.ext_getElem
    · rw [length_substring_of_le hi, length_substring_of_le hj]
    · intro k h1 h2
      rw [getElem_substring h1, getElem_substring h2]
      exact hall k (by rw [length_substring_of_le hi] at h1; exact h1)

/-- Equality of substrings passes to any shorter prefix length. -/
theorem substring_eq_of_le {s : List α} {i j t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (heq : substring s i t₂ = substring s j t₂) :
    substring s i t₁ = substring s j t₁ := by
  have h1 : (substring s i t₂).take t₁ = substring s i t₁ := by
    simp [substring, List.take_take, Nat.min_eq_left ht]
  have h2 : (substring s j t₂).take t₁ = substring s j t₁ := by
    simp [substring, List.take_take, Nat.min_eq_left ht]
  rw [← h1, ← h2, heq]

/-- Equality of substrings passes to any interior sub-window. -/
theorem substring_eq_of_sub {s : List α} {i j t d t' : ℕ} (hsub : d + t' ≤ t)
    (heq : substring s i t = substring s j t) :
    substring s (i + d) t' = substring s (j + d) t' := by
  have h1 : ((substring s i t).drop d).take t' = substring s (i + d) t' := by
    simp only [substring, List.drop_take, List.drop_drop, List.take_take]
    congr 1
    omega
  have h2 : ((substring s j t).drop d).take t' = substring s (j + d) t' := by
    simp only [substring, List.drop_take, List.drop_drop, List.take_take]
    congr 1
    omega
  rw [← h1, ← h2, heq]

/-- Reversing a substring of `s` gives the mirror substring of `s.reverse`. -/
theorem reverse_substring {s : List α} {i t : ℕ} (h : i + t ≤ s.length) :
    (substring s i t).reverse = substring s.reverse (s.length - (i + t)) t := by
  apply List.ext_getElem
  · rw [List.length_reverse, length_substring_of_le h,
      length_substring_of_le (by rw [List.length_reverse]; omega)]
  · intro k h1 h2
    have hk : k < t := by
      rw [List.length_reverse, length_substring_of_le h] at h1
      exact h1
    rw [List.getElem_reverse h1, getElem_substring, getElem_substring h2, List.getElem_reverse]
    congr 1
    rw [length_substring_of_le h]
    omega

/-- Equality of reversed substrings is equivalent to equality of the original substrings. -/
theorem substring_reverse_eq_iff {s : List α} {i j t : ℕ}
    (hi : i + t ≤ s.length) (hj : j + t ≤ s.length) :
    substring s.reverse (s.length - (i + t)) t = substring s.reverse (s.length - (j + t)) t ↔
      substring s i t = substring s j t := by
  rw [← reverse_substring hi, ← reverse_substring hj, List.reverse_inj]

/-- `u` occurs in `s` at 0-based position `i` (`main.tex:138`). -/
@[expose] def OccursAt (s u : List α) (i : ℕ) : Prop :=
  i + u.length ≤ s.length ∧ substring s i u.length = u

/-- Characterization of `OccursAt` via bounds and substring equality. -/
theorem occursAt_iff {s u : List α} {i : ℕ} :
    OccursAt s u i ↔ i + u.length ≤ s.length ∧ substring s i u.length = u :=
  Iff.rfl

instance [DecidableEq α] (s u : List α) (i : ℕ) : Decidable (OccursAt s u i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `u` is a repeat in `s` if it occurs in `s` at least twice (`main.tex:138`). -/
@[expose] def IsRepeat (s u : List α) : Prop :=
  ∃ i j, i < j ∧ OccursAt s u i ∧ OccursAt s u j

/-- `q` is the *next occurrence* of the non-empty substring `s[i .. i + t)`:
the smallest position `q > i` where `s[i .. i + t)` occurs again (`main.tex:140-142`). -/
@[expose] def IsNextOcc (s : List α) (i t q : ℕ) : Prop :=
  0 < t ∧ i < q ∧ q + t ≤ s.length ∧
    substring s q t = substring s i t ∧
    ∀ k, i < k → k < q → substring s k t ≠ substring s i t

theorem IsNextOcc.pos_len {s : List α} {i t q : ℕ} (h : IsNextOcc s i t q) : 0 < t := h.1

theorem IsNextOcc.lt {s : List α} {i t q : ℕ} (h : IsNextOcc s i t q) : i < q := h.2.1

theorem IsNextOcc.add_le {s : List α} {i t q : ℕ} (h : IsNextOcc s i t q) : q + t ≤ s.length :=
  h.2.2.1

theorem IsNextOcc.left_add_lt {s : List α} {i t q : ℕ} (h : IsNextOcc s i t q) :
    i + t < s.length := by
  have := h.lt
  have := h.add_le
  omega

theorem IsNextOcc.sub_eq {s : List α} {i t q : ℕ} (h : IsNextOcc s i t q) :
    substring s q t = substring s i t :=
  h.2.2.2.1

theorem IsNextOcc.minimal {s : List α} {i t q : ℕ} (h : IsNextOcc s i t q)
    {k : ℕ} (hik : i < k) (hkq : k < q) : substring s k t ≠ substring s i t :=
  h.2.2.2.2 k hik hkq

theorem IsNextOcc.le_of_occ {s : List α} {i t q k : ℕ} (h : IsNextOcc s i t q)
    (hik : i < k) (heq : substring s k t = substring s i t) : q ≤ k := by
  by_contra hlt
  exact h.minimal hik (Nat.lt_of_not_ge hlt) heq

/-- The next occurrence of `s[i .. i + t)` is unique. -/
theorem IsNextOcc.unique {s : List α} {i t q₁ q₂ : ℕ}
    (h₁ : IsNextOcc s i t q₁) (h₂ : IsNextOcc s i t q₂) : q₁ = q₂ :=
  le_antisymm (h₁.le_of_occ h₂.lt h₂.sub_eq) (h₂.le_of_occ h₁.lt h₁.sub_eq)

/-- Two strings of equal length that agree on all length-`t` substrings in `[i, q]` have the same
`IsNextOcc` relation at `(i, t, q)`. -/
theorem isNextOcc_congr {s s' : List α} {i t q : ℕ}
    (hlen : s.length = s'.length)
    (hsub : ∀ p, i ≤ p → p ≤ q → substring s p t = substring s' p t) :
    IsNextOcc s i t q ↔ IsNextOcc s' i t q := by
  unfold IsNextOcc
  constructor
  · rintro ⟨ht, hiq, hle, heq, hmin⟩
    refine ⟨ht, hiq, hlen ▸ hle, ?_, fun k hik hkq => ?_⟩
    · rw [← hsub q (by omega) le_rfl, ← hsub i le_rfl (by omega)]; exact heq
    · rw [← hsub k (by omega) (by omega), ← hsub i le_rfl (by omega)]
      exact hmin k hik hkq
  · rintro ⟨ht, hiq, hle, heq, hmin⟩
    refine ⟨ht, hiq, hlen.symm ▸ hle, ?_, fun k hik hkq => ?_⟩
    · rw [hsub q (by omega) le_rfl, hsub i le_rfl (by omega)]; exact heq
    · rw [hsub k (by omega) (by omega), hsub i le_rfl (by omega)]
      exact hmin k hik hkq

/-- Any later occurrence of a non-empty substring induces a unique next occurrence. -/
theorem exists_isNextOcc_of_occ {s : List α} {i t j : ℕ}
    (ht : 0 < t) (hij : i < j) (hj : j + t ≤ s.length)
    (heq : substring s j t = substring s i t) :
    ∃ q, IsNextOcc s i t q ∧ q ≤ j := by
  classical
  have hex : ∃ q, i < q ∧ q + t ≤ s.length ∧ substring s q t = substring s i t :=
    ⟨j, hij, hj, heq⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex ⟨hij, hj, heq⟩⟩
  obtain ⟨hq1, hq2, hq3⟩ := Nat.find_spec hex
  refine ⟨ht, hq1, hq2, hq3, fun k hik hkq hsub => ?_⟩
  exact Nat.find_min hex hkq ⟨hik, by omega, hsub⟩

/-- Computable search for the next occurrence of `s[i .. i + t)`. -/
@[expose] def nextOcc? [DecidableEq α] (s : List α) (i t : ℕ) : Option ℕ :=
  if 0 < t then
    (List.range s.length).find? fun q =>
      decide (i < q ∧ q + t ≤ s.length ∧ substring s q t = substring s i t)
  else none

theorem nextOcc?_eq_some_iff [DecidableEq α] {s : List α} {i t q : ℕ} :
    nextOcc? s i t = some q ↔ IsNextOcc s i t q := by
  unfold nextOcc?
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte, List.find?_eq_some_iff_append]
    constructor
    · rintro ⟨hq, xs, ys, hrange, hmin⟩
      simp only [decide_eq_true_eq] at hq
      refine ⟨ht, hq.1, hq.2.1, hq.2.2, fun k hik hkq hsub => ?_⟩
      have hkx : k ∈ xs := by
        have hklt : k < s.length := by omega
        have hmem : k ∈ xs ++ q :: ys := hrange ▸ List.mem_range.mpr hklt
        rcases List.mem_append.mp hmem with h | h
        · exact h
        · exfalso
          have hnodup : (xs ++ q :: ys).Pairwise (· < ·) :=
            hrange ▸ List.pairwise_lt_range
          have hqle : q ≤ k := by
            rcases List.mem_cons.mp h with rfl | hys
            · exact le_rfl
            · exact ((List.pairwise_append.mp hnodup).2.1 |> List.pairwise_cons.mp).1 k hys |>.le
          omega
      have hfalse := hmin k hkx
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and] at hfalse
      exact hfalse hik (by omega) hsub
    · intro h
      have hqlt : q < s.length := by have := h.pos_len; have := h.add_le; omega
      refine ⟨decide_eq_true_eq.mpr ⟨h.lt, h.add_le, h.sub_eq⟩, List.range q,
        List.range' (q + 1) (s.length - (q + 1)), ?_, ?_⟩
      · apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          rw [List.getElem_range]
          by_cases hidx : idx < q
          · rw [List.getElem_append_left (by simp [hidx]), List.getElem_range]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_range]
            by_cases hidxq : idx = q
            · subst hidxq; simp
            · apply Option.some.inj
              rw [← List.getElem?_eq_getElem]
              rw [show idx - q = (idx - q - 1) + 1 by omega, List.getElem?_cons_succ,
                List.getElem?_range' (by simp at h1; omega)]
              simp; omega
      · intro k hk
        rw [List.mem_range] at hk
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and]
        intro hik _
        exact h.minimal hik hk
  · simp only [ht, ↓reduceIte, reduceCtorEq, false_iff]
    intro h
    exact ht h.pos_len

theorem nextOcc?_eq_none_iff [DecidableEq α] {s : List α} {i t : ℕ} :
    nextOcc? s i t = none ↔ ∀ q, ¬ IsNextOcc s i t q := by
  constructor
  · intro h q hq
    rw [← nextOcc?_eq_some_iff] at hq
    simp [h] at hq
  · intro h
    cases hne : nextOcc? s i t with
    | none => rfl
    | some q => exact absurd (nextOcc?_eq_some_iff.mp hne) (h q)

theorem nextOcc?_eq_some_of_isNextOcc [DecidableEq α] {s : List α} {i t q : ℕ}
    (h : IsNextOcc s i t q) : nextOcc? s i t = some q :=
  nextOcc?_eq_some_iff.mpr h

/-- Computable next occurrence position of `s[i .. i + t)` (defaulting to `0` when absent). -/
@[expose] def nextOcc [DecidableEq α] (s : List α) (i t : ℕ) : ℕ :=
  (nextOcc? s i t).getD 0

theorem nextOcc_eq_of_isNextOcc [DecidableEq α] {s : List α} {i t q : ℕ}
    (h : IsNextOcc s i t q) : nextOcc s i t = q := by
  simp [nextOcc, nextOcc?_eq_some_of_isNextOcc h]

/-- Main definition (`main.tex:140-142`): `s[i .. i + t)` is a *right closed repeat* if it has a
next occurrence `q > i` that cannot be extended to the right (`q + t = |s|` or
`s[i + t] ≠ s[q + t]`). -/
@[expose] def IsRightClosedRepeat (s : List α) (i t : ℕ) : Prop :=
  ∃ q, IsNextOcc s i t q ∧ s[i + t]? ≠ s[q + t]?

/-- Main definition (`main.tex:140-142`): `s[i .. i + t)` is a *left closed repeat* if it has a
next occurrence `q > i` that cannot be extended to the left (`i = 0` or `s[i - 1] ≠ s[q - 1]`). -/
@[expose] def IsLeftClosedRepeat (s : List α) (i t : ℕ) : Prop :=
  ∃ q, IsNextOcc s i t q ∧ (i = 0 ∨ s[i - 1]? ≠ s[q - 1]?)

/-- Main definition (`main.tex:140-142`): `s[i .. i + t)` is a *closed repeat* if it is both
left closed and right closed. -/
@[expose] def IsClosedRepeat (s : List α) (i t : ℕ) : Prop :=
  IsLeftClosedRepeat s i t ∧ IsRightClosedRepeat s i t

/-- Equivalent disjunction characterization matching the literal wording of `main.tex:141`. -/
theorem isRightClosedRepeat_iff_or {s : List α} {i t : ℕ} :
    IsRightClosedRepeat s i t ↔
      ∃ q, IsNextOcc s i t q ∧
        (q + t = s.length ∨
          ∃ (hi : i + t < s.length) (hq : q + t < s.length), s[i + t]'hi ≠ s[q + t]'hq) := by
  constructor
  · rintro ⟨q, hq, hne⟩
    refine ⟨q, hq, ?_⟩
    by_cases hlen : q + t = s.length
    · exact Or.inl hlen
    · right
      have hqlt : q + t < s.length := Nat.lt_of_le_of_ne hq.add_le hlen
      have hilt : i + t < s.length := hq.left_add_lt
      refine ⟨hilt, hqlt, ?_⟩
      intro heq
      apply hne
      rw [List.getElem?_eq_getElem hilt, List.getElem?_eq_getElem hqlt, heq]
  · rintro ⟨q, hq, hor⟩
    refine ⟨q, hq, ?_⟩
    rcases hor with hlen | ⟨hilt, hqlt, hne⟩
    · rw [List.getElem?_eq_getElem hq.left_add_lt, List.getElem?_eq_none (by omega)]
      simp
    · rw [List.getElem?_eq_getElem hilt, List.getElem?_eq_getElem hqlt]
      exact fun h => hne (Option.some.inj h)

/-- Equivalent disjunction characterization of left closed repeats matching `main.tex:141`. -/
theorem isLeftClosedRepeat_iff_or {s : List α} {i t : ℕ} :
    IsLeftClosedRepeat s i t ↔
      ∃ q, IsNextOcc s i t q ∧
        (i = 0 ∨
          ∃ (hi : i - 1 < s.length) (hq : q - 1 < s.length), s[i - 1]'hi ≠ s[q - 1]'hq) := by
  constructor
  · rintro ⟨q, hq, hor⟩
    refine ⟨q, hq, ?_⟩
    rcases hor with rfl | hne
    · exact Or.inl rfl
    · right
      have hilt : i - 1 < s.length := by have := hq.left_add_lt; omega
      have hqlt : q - 1 < s.length := by have := hq.pos_len; have := hq.add_le; omega
      refine ⟨hilt, hqlt, ?_⟩
      intro heq
      apply hne
      rw [List.getElem?_eq_getElem hilt, List.getElem?_eq_getElem hqlt, heq]
  · rintro ⟨q, hq, hor⟩
    refine ⟨q, hq, ?_⟩
    rcases hor with rfl | ⟨hilt, hqlt, hne⟩
    · exact Or.inl rfl
    · right
      rw [List.getElem?_eq_getElem hilt, List.getElem?_eq_getElem hqlt]
      exact fun h => hne (Option.some.inj h)

/-- A closed repeat shares a single next occurrence `q` failing both left and right extension. -/
theorem isClosedRepeat_iff_exists_nextOcc {s : List α} {i t : ℕ} :
    IsClosedRepeat s i t ↔
      ∃ q, IsNextOcc s i t q ∧ (i = 0 ∨ s[i - 1]? ≠ s[q - 1]?) ∧ s[i + t]? ≠ s[q + t]? := by
  constructor
  · rintro ⟨⟨q₁, hq₁, hL⟩, ⟨q₂, hq₂, hR⟩⟩
    obtain rfl := hq₁.unique hq₂
    exact ⟨q₁, hq₁, hL, hR⟩
  · rintro ⟨q, hq, hL, hR⟩
    exact ⟨⟨q, hq, hL⟩, ⟨q, hq, hR⟩⟩

instance instDecidableIsRightClosedRepeat [DecidableEq α] (s : List α) (i t : ℕ) :
    Decidable (IsRightClosedRepeat s i t) :=
  decidable_of_iff
    ((match nextOcc? s i t with
      | none => false
      | some q => decide (s[i + t]? ≠ s[q + t]?)) = true)
    (by
      cases hq : nextOcc? s i t with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨q, hnext, _⟩
        exact nextOcc?_eq_none_iff.mp hq q hnext
      | some q =>
        have hnext := nextOcc?_eq_some_iff.mp hq
        simp only [decide_eq_true_eq]
        constructor
        · exact fun hne => ⟨q, hnext, hne⟩
        · rintro ⟨q', hnext', hne⟩
          obtain rfl := hnext.unique hnext'
          exact hne)

instance instDecidableIsLeftClosedRepeat [DecidableEq α] (s : List α) (i t : ℕ) :
    Decidable (IsLeftClosedRepeat s i t) :=
  decidable_of_iff
    ((match nextOcc? s i t with
      | none => false
      | some q => decide (i = 0 ∨ s[i - 1]? ≠ s[q - 1]?)) = true)
    (by
      cases hq : nextOcc? s i t with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨q, hnext, _⟩
        exact nextOcc?_eq_none_iff.mp hq q hnext
      | some q =>
        have hnext := nextOcc?_eq_some_iff.mp hq
        simp only [decide_eq_true_eq]
        constructor
        · exact fun hL => ⟨q, hnext, hL⟩
        · rintro ⟨q', hnext', hL⟩
          obtain rfl := hnext.unique hnext'
          exact hL)

instance instDecidableIsClosedRepeat [DecidableEq α] (s : List α) (i t : ℕ) :
    Decidable (IsClosedRepeat s i t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Finite set of all right closed repeat pairs `(i, t)` in `s`. -/
def rightClosedRepeats [DecidableEq α] (s : List α) : Finset (ℕ × ℕ) :=
  (Finset.range s.length ×ˢ Finset.range (s.length + 1)).filter fun p =>
    IsRightClosedRepeat s p.1 p.2

/-- Finite set of all left closed repeat pairs `(i, t)` in `s`. -/
def leftClosedRepeats [DecidableEq α] (s : List α) : Finset (ℕ × ℕ) :=
  (Finset.range s.length ×ˢ Finset.range (s.length + 1)).filter fun p =>
    IsLeftClosedRepeat s p.1 p.2

/-- Finite set of all closed repeat pairs `(i, t)` in `s`. -/
def closedRepeats [DecidableEq α] (s : List α) : Finset (ℕ × ℕ) :=
  (Finset.range s.length ×ˢ Finset.range (s.length + 1)).filter fun p =>
    IsClosedRepeat s p.1 p.2

theorem mem_rightClosedRepeats_iff [DecidableEq α] {s : List α} {p : ℕ × ℕ} :
    p ∈ rightClosedRepeats s ↔ IsRightClosedRepeat s p.1 p.2 := by
  simp only [rightClosedRepeats, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  rintro ⟨q, hq, _⟩
  have := hq.pos_len
  have := hq.left_add_lt
  omega

theorem mem_leftClosedRepeats_iff [DecidableEq α] {s : List α} {p : ℕ × ℕ} :
    p ∈ leftClosedRepeats s ↔ IsLeftClosedRepeat s p.1 p.2 := by
  simp only [leftClosedRepeats, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  rintro ⟨q, hq, _⟩
  have := hq.pos_len
  have := hq.left_add_lt
  omega

theorem mem_closedRepeats_iff [DecidableEq α] {s : List α} {p : ℕ × ℕ} :
    p ∈ closedRepeats s ↔ IsClosedRepeat s p.1 p.2 := by
  simp only [closedRepeats, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  rintro ⟨_, ⟨q, hq, _⟩⟩
  have := hq.pos_len
  have := hq.left_add_lt
  omega

theorem closedRepeats_subset_rightClosedRepeats [DecidableEq α] (s : List α) :
    closedRepeats s ⊆ rightClosedRepeats s := fun _ hp =>
  mem_rightClosedRepeats_iff.mpr (mem_closedRepeats_iff.mp hp).2

theorem closedRepeats_subset_leftClosedRepeats [DecidableEq α] (s : List α) :
    closedRepeats s ⊆ leftClosedRepeats s := fun _ hp =>
  mem_leftClosedRepeats_iff.mpr (mem_closedRepeats_iff.mp hp).1

/-! ## Reversal Duality (`main.tex:183`) -/

/-- Reversing `s` maps a next occurrence `q` of `(i, t)` to a next occurrence `|s| - (i + t)` of
`(|s| - (q + t), t)` in `s.reverse`. -/
theorem isNextOcc_reverse_iff {s : List α} {i t q : ℕ}
    (hq : q + t ≤ s.length) (hiq : i < q) :
    IsNextOcc s.reverse (s.length - (q + t)) t (s.length - (i + t)) ↔ IsNextOcc s i t q := by
  have hi : i + t ≤ s.length := by omega
  constructor
  · rintro ⟨ht, _, _, hsub, hmin⟩
    refine ⟨ht, hiq, hq, ?_, ?_⟩
    · have := (substring_reverse_eq_iff hi hq).mp hsub
      exact this.symm
    · intro k hik hkq hkeq
      have hk : k + t ≤ s.length := by omega
      have hrev := (substring_reverse_eq_iff hk hi).mpr hkeq
      exact hmin (s.length - (k + t)) (by omega) (by omega)
        (hrev.trans hsub)
  · rintro ⟨ht, _, _, hsub, hmin⟩
    refine ⟨ht, by omega, by rw [List.length_reverse]; omega, ?_, ?_⟩
    · exact (substring_reverse_eq_iff hi hq).mpr hsub.symm
    · intro k' hk1 hk2 hkeq
      set k := s.length - (k' + t)
      have hk' : k' = s.length - (k + t) := by omega
      have hk : k + t ≤ s.length := by omega
      rw [hk'] at hkeq
      have horig := (substring_reverse_eq_iff hk hq).mp hkeq
      exact hmin k (by omega) (by omega) (horig.trans hsub)

/-- Left closedness of `(i, t)` with next occurrence `q` in `s` is equivalent to right closedness
of `(|s| - (q + t), t)` in `s.reverse` (`main.tex:183`). -/
theorem isLeftClosedRepeat_iff_reverse_rightClosed {s : List α} {i t q : ℕ}
    (hnext : IsNextOcc s i t q) :
    IsLeftClosedRepeat s i t ↔ IsRightClosedRepeat s.reverse (s.length - (q + t)) t := by
  have hrevNext : IsNextOcc s.reverse (s.length - (q + t)) t (s.length - (i + t)) :=
    (isNextOcc_reverse_iff hnext.add_le hnext.lt).mpr hnext
  have hleft_iff : IsLeftClosedRepeat s i t ↔ (i = 0 ∨ s[i - 1]? ≠ s[q - 1]?) := by
    constructor
    · rintro ⟨q', hq', hL⟩; obtain rfl := hnext.unique hq'; exact hL
    · exact fun hL => ⟨q, hnext, hL⟩
  have hright_iff : IsRightClosedRepeat s.reverse (s.length - (q + t)) t ↔
      s.reverse[s.length - (q + t) + t]? ≠ s.reverse[s.length - (i + t) + t]? := by
    constructor
    · rintro ⟨q', hq', hR⟩; obtain rfl := hrevNext.unique hq'; exact hR
    · exact fun hR => ⟨s.length - (i + t), hrevNext, hR⟩
  rw [hleft_iff, hright_iff]
  have hqlen : s.length - (q + t) + t = s.length - q := by have := hnext.add_le; omega
  have hilen : s.length - (i + t) + t = s.length - i := by have := hnext.left_add_lt; omega
  rw [hqlen, hilen]
  have hqpos : 0 < q := by have := hnext.lt; omega
  have hrev_q : s.reverse[s.length - q]? = s[q - 1]? := by
    have h1 : s.length - q < s.reverse.length := by
      rw [List.length_reverse]; have := hnext.add_le; omega
    have h2 : q - 1 < s.length := by have := hnext.pos_len; have := hnext.add_le; omega
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, List.getElem_reverse]
    congr 2
    omega
  rw [hrev_q]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Nat.sub_zero, true_or, true_iff]
    have hrev_none : s.reverse[s.length]? = none := List.getElem?_eq_none (by simp)
    have hq1lt : q - 1 < s.length := by have := hnext.pos_len; have := hnext.add_le; omega
    have hsq_some : s[q - 1]? = some (s[q - 1]'hq1lt) := List.getElem?_eq_getElem hq1lt
    rw [hrev_none, hsq_some]
    simp
  · simp only [hi0, false_or]
    have hrev_i : s.reverse[s.length - i]? = s[i - 1]? := by
      have hilt : i < s.length := by have := hnext.pos_len; have := hnext.left_add_lt; omega
      have h1 : s.length - i < s.reverse.length := by rw [List.length_reverse]; omega
      have h2 : i - 1 < s.length := by omega
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, List.getElem_reverse]
      congr 2
      omega
    rw [hrev_i, ne_comm]

/-- Exact bijection between `leftClosedRepeats s` and `rightClosedRepeats s.reverse`
(`main.tex:183`). -/
def leftClosedRepeatsEquivReverse [DecidableEq α] (s : List α) :
    { p // p ∈ leftClosedRepeats s } ≃ { p // p ∈ rightClosedRepeats s.reverse } where
  toFun x :=
    ⟨(s.length - (nextOcc s x.1.1 x.1.2 + x.1.2), x.1.2), by
      have hL : IsLeftClosedRepeat s x.1.1 x.1.2 := mem_leftClosedRepeats_iff.mp x.2
      have ⟨q₀, hq₀, _⟩ := hL
      rw [mem_rightClosedRepeats_iff, nextOcc_eq_of_isNextOcc hq₀]
      exact (isLeftClosedRepeat_iff_reverse_rightClosed hq₀).mp hL⟩
  invFun y :=
    ⟨(s.length - (nextOcc s.reverse y.1.1 y.1.2 + y.1.2), y.1.2), by
      have hR : IsRightClosedRepeat s.reverse y.1.1 y.1.2 := mem_rightClosedRepeats_iff.mp y.2
      have ⟨q₀', hq₀', _⟩ := hR
      rw [mem_leftClosedRepeats_iff, nextOcc_eq_of_isNextOcc hq₀']
      have hlen : s.reverse.length = s.length := List.length_reverse
      have hq₀'le : q₀' + y.1.2 ≤ s.length := hlen ▸ hq₀'.add_le
      have hi'le : y.1.1 + y.1.2 ≤ s.length := by have := hq₀'.lt; omega
      set i := s.length - (q₀' + y.1.2)
      set q := s.length - (y.1.1 + y.1.2)
      have hi_eq : s.length - (i + y.1.2) = q₀' := by omega
      have hq_eq : s.length - (q + y.1.2) = y.1.1 := by omega
      have hnext : IsNextOcc s i y.1.2 q := by
        rw [← isNextOcc_reverse_iff (by omega) (by have := hq₀'.lt; omega), hi_eq, hq_eq]
        exact hq₀'
      rw [isLeftClosedRepeat_iff_reverse_rightClosed hnext, hq_eq]
      exact hR⟩
  left_inv x := by
    ext
    · dsimp only
      obtain ⟨q₀, hq₀, _⟩ := mem_leftClosedRepeats_iff.mp x.2
      have hrevNext := (isNextOcc_reverse_iff hq₀.add_le hq₀.lt).mpr hq₀
      rw [nextOcc_eq_of_isNextOcc hq₀, nextOcc_eq_of_isNextOcc hrevNext]
      have := hq₀.left_add_lt
      omega
    · rfl
  right_inv y := by
    ext
    · dsimp only
      obtain ⟨q₀', hq₀', _⟩ := mem_rightClosedRepeats_iff.mp y.2
      rw [nextOcc_eq_of_isNextOcc hq₀']
      have hlen : s.reverse.length = s.length := List.length_reverse
      have hq₀'le : q₀' + y.1.2 ≤ s.length := hlen ▸ hq₀'.add_le
      set i := s.length - (q₀' + y.1.2)
      set q := s.length - (y.1.1 + y.1.2)
      have hi_eq : s.length - (i + y.1.2) = q₀' := by omega
      have hq_eq : s.length - (q + y.1.2) = y.1.1 := by have := hq₀'.lt; omega
      have hnext : IsNextOcc s i y.1.2 q := by
        rw [← isNextOcc_reverse_iff (by omega) (by have := hq₀'.lt; omega), hi_eq, hq_eq]
        exact hq₀'
      rw [nextOcc_eq_of_isNextOcc hnext]
      exact hq_eq
    · rfl

theorem card_leftClosedRepeats_eq_reverse [DecidableEq α] (s : List α) :
    (leftClosedRepeats s).card = (rightClosedRepeats s.reverse).card := by
  have := Fintype.card_congr (leftClosedRepeatsEquivReverse s)
  simpa only [Fintype.card_coe] using this

/-! ## Extension to Right/Left/Closed Repeats (`main.tex:151`) -/

/-- Every non-rightmost occurrence `s[i .. i + t)` with next occurrence `q` extends to a right
closed repeat `s[i .. i + t + r)` with the *same* next occurrence `q` (`main.tex:151`). -/
theorem exists_rightClosedRepeat_of_nextOcc {s : List α} {i t q : ℕ}
    (hnext : IsNextOcc s i t q) :
    ∃ r, IsNextOcc s i (t + r) q ∧ IsRightClosedRepeat s i (t + r) := by
  classical
  let P : ℕ → Prop := fun r =>
    q + (t + r) ≤ s.length ∧ substring s q (t + r) = substring s i (t + r)
  have h0 : P 0 := ⟨by simpa using hnext.add_le, by simpa using hnext.sub_eq⟩
  have hbound : ∀ r, P r → r ≤ s.length := fun r hr => by omega
  let S := (Finset.range (s.length + 1)).filter P
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩⟩
  let r := S.max' hS
  have hrS : r ∈ S := Finset.max'_mem S hS
  have hrP : P r := (Finset.mem_filter.mp hrS).2
  have hnext_r : IsNextOcc s i (t + r) q := by
    refine ⟨by have := hnext.pos_len; omega, hnext.lt, hrP.1, hrP.2, fun k hik hkq hsub => ?_⟩
    exact hnext.minimal hik hkq (substring_eq_of_le (Nat.le_add_right t r) hsub)
  refine ⟨r, hnext_r, q, hnext_r, ?_⟩
  intro heq
  have hqlt : q + (t + r) < s.length := by
    by_contra hge
    have hqeq : q + (t + r) = s.length := by omega
    rw [List.getElem?_eq_getElem hnext_r.left_add_lt, List.getElem?_eq_none (by omega)] at heq
    simp at heq
  have hilt : i + (t + r) < s.length := hnext_r.left_add_lt
  have hchar : s[i + (t + r)]'hilt = s[q + (t + r)]'hqlt := by
    rw [List.getElem?_eq_getElem hilt, List.getElem?_eq_getElem hqlt] at heq
    exact Option.some.inj heq
  have hPsucc : P (r + 1) := by
    refine ⟨by omega, ?_⟩
    rw [substring_eq_iff (by omega) (by omega)]
    intro k hk
    by_cases hkr : k < t + r
    · exact (substring_eq_iff (by omega) (by omega)).mp hrP.2 k hkr
    · have hk_eq : k = t + r := by omega
      subst hk_eq
      exact hchar.symm
  have hsuccS : r + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound _ hPsucc; omega), hPsucc⟩
  have hle : r + 1 ≤ r := Finset.le_max' S (r + 1) hsuccS
  omega

/-- Every non-rightmost occurrence `s[i .. i + t)` extends to the left to a left closed repeat
`s[i - ℓ .. i + t)` (`main.tex:151`). -/
theorem exists_leftClosedRepeat_of_nextOcc {s : List α} {i t q : ℕ}
    (hnext : IsNextOcc s i t q) :
    ∃ ℓ, ℓ ≤ i ∧ IsLeftClosedRepeat s (i - ℓ) (t + ℓ) := by
  have hrevNext : IsNextOcc s.reverse (s.length - (q + t)) t (s.length - (i + t)) :=
    (isNextOcc_reverse_iff hnext.add_le hnext.lt).mpr hnext
  obtain ⟨ℓ, hrevNext', hrevR⟩ := exists_rightClosedRepeat_of_nextOcc hrevNext
  have hℓle : ℓ ≤ i := by
    have := hrevNext'.add_le
    rw [List.length_reverse] at this
    have := hnext.left_add_lt
    omega
  refine ⟨ℓ, hℓle, ?_⟩
  have hqle : ℓ ≤ q := by have := hnext.lt; omega
  have hqsub : (q - ℓ) + (t + ℓ) = q + t := by omega
  have hisub : (i - ℓ) + (t + ℓ) = i + t := by omega
  have hnext' : IsNextOcc s (i - ℓ) (t + ℓ) (q - ℓ) := by
    rw [← isNextOcc_reverse_iff (by rw [hqsub]; exact hnext.add_le) (by have := hnext.lt; omega),
      hqsub, hisub]
    exact hrevNext'
  rw [isLeftClosedRepeat_iff_reverse_rightClosed hnext', hqsub]
  exact hrevR

/-- Every non-rightmost occurrence `s[i .. i + t)` is contained in a closed repeat
`s[i - ℓ .. i + t + r)` (`main.tex:151`). -/
theorem exists_closedRepeat_of_nextOcc {s : List α} {i t q : ℕ}
    (hnext : IsNextOcc s i t q) :
    ∃ ℓ r, ℓ ≤ i ∧ IsClosedRepeat s (i - ℓ) (t + ℓ + r) := by
  obtain ⟨r, hnext_r, hR⟩ := exists_rightClosedRepeat_of_nextOcc hnext
  have hrevNext : IsNextOcc s.reverse (s.length - (q + (t + r))) (t + r)
      (s.length - (i + (t + r))) :=
    (isNextOcc_reverse_iff hnext_r.add_le hnext_r.lt).mpr hnext_r
  obtain ⟨ℓ, hrevNext', hrevR⟩ := exists_rightClosedRepeat_of_nextOcc hrevNext
  have hℓle : ℓ ≤ i := by
    have := hrevNext'.add_le
    rw [List.length_reverse] at this
    have := hnext_r.left_add_lt
    omega
  have hqle : ℓ ≤ q := by have := hnext_r.lt; omega
  have hlen_eq : t + ℓ + r = t + r + ℓ := by omega
  have hqsub : (q - ℓ) + (t + r + ℓ) = q + (t + r) := by omega
  have hisub : (i - ℓ) + (t + r + ℓ) = i + (t + r) := by omega
  have hnext_lr : IsNextOcc s (i - ℓ) (t + r + ℓ) (q - ℓ) := by
    rw [← isNextOcc_reverse_iff (by rw [hqsub]; exact hnext_r.add_le)
      (by have := hnext_r.lt; omega), hqsub, hisub]
    exact hrevNext'
  refine ⟨ℓ, r, hℓle, ?_⟩
  rw [hlen_eq]
  refine ⟨?_, ?_⟩
  · rw [isLeftClosedRepeat_iff_reverse_rightClosed hnext_lr, hqsub]
    exact hrevR
  · obtain ⟨q', hq', hne⟩ := hR
    obtain rfl := hnext_r.unique hq'
    refine ⟨q - ℓ, hnext_lr, ?_⟩
    rw [hisub, hqsub]
    exact hne

/-! ## Concrete Examples (`main.tex:146-151`) -/

/-- The string `"banana"` as a list of characters (`main.tex:147`). -/
@[expose] def bananaWord : List Char := ['b', 'a', 'n', 'a', 'n', 'a']

/-- Example (`main.tex:146-148`): `"banana"` has the unique closed repeat `s[2..4] = "ana"`
(0-based `(1, 3)`). -/
theorem banana_closedRepeats : closedRepeats bananaWord = {(1, 3)} := by
  decide

/-- Example (`main.tex:146-148`): `"banana"` has exactly three right closed repeats
`s[2..4]`, `s[3..4]`, `s[4..4]` (0-based `(1, 3)`, `(2, 2)`, `(3, 1)`). -/
theorem banana_rightClosedRepeats : rightClosedRepeats bananaWord = {(1, 3), (2, 2), (3, 1)} := by
  decide

/-- Example (`main.tex:146-148`): `"banana"` has exactly three left closed repeats
`s[2..2]`, `s[2..3]`, `s[2..4]` (0-based `(1, 1)`, `(1, 2)`, `(1, 3)`). -/
theorem banana_leftClosedRepeats : leftClosedRepeats bananaWord = {(1, 1), (1, 2), (1, 3)} := by
  decide

/-- The string `"abcababc"` (`main.tex:151`). -/
@[expose] def abcababcWord : List Char := ['a', 'b', 'c', 'a', 'b', 'a', 'b', 'c']

/-- Non-uniqueness example (`main.tex:151`): in `"abcababc"`, position `0` (`s[1..1] = "a"`) is
contained in two distinct right closed repeats `s[1..2] = "ab"` `(0, 2)` and `s[1..3] = "abc"`
`(0, 3)`. -/
theorem abcababc_rightClosedRepeats :
    IsRightClosedRepeat abcababcWord 0 2 ∧ IsRightClosedRepeat abcababcWord 0 3 := by
  decide

end Substring

end Papers.arxiv_2410_00209
