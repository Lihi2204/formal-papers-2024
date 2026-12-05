module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_00209.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Relations Between Closed Repeats and Other Repetitive Structures

This module formalizes the second half of Section 2 (`sec:closed-repeats`, `main.tex:153-166`)
of Dmitry Kosolobov, "Closed Repeats" (`arXiv:2410.00209`), relating closed repeats to:

1. **Maximal repeats** (`main.tex:156`),
2. **Runs / maximal repetitions** (`main.tex:159`, reusing `Cslib.Algorithms.Lean.KMP`),
3. **Maximal closed substrings** (`main.tex:162`, reusing `Cslib.Algorithms.Lean.KMP`), and
4. **Maximal α-gapped repeats** (`main.tex:164`).

## Main definitions

* `Papers.arxiv_2410_00209.occPositions`, `Papers.arxiv_2410_00209.occCount`,
  `Papers.arxiv_2410_00209.IsMaximalRepeat`: maximal repeats (`main.tex:156`).
* `Papers.arxiv_2410_00209.IsRun`: runs / maximal repetitions (`main.tex:159`).
* `Papers.arxiv_2410_00209.IsClosedSubstring`,
  `Papers.arxiv_2410_00209.IsMaximalClosedSubstring`,
  `Papers.arxiv_2410_00209.maximalClosedSubstrings`: maximal closed substrings (`main.tex:162`).
* `Papers.arxiv_2410_00209.IsMaximalAlphaGappedRepeat`: maximal α-gapped repeats (`main.tex:164`).

## Main results

* `Papers.arxiv_2410_00209.IsClosedRepeat.isMaximalRepeat`,
  `Papers.arxiv_2410_00209.IsMaximalRepeat.exists_rightClosedRepeat`,
  `Papers.arxiv_2410_00209.IsMaximalRepeat.exists_leftClosedRepeat`,
  `Papers.arxiv_2410_00209.bacacab_maximalRepeat_not_closed`.
* `Papers.arxiv_2410_00209.not_occursAt_between_of_minPeriod`,
  `Papers.arxiv_2410_00209.IsRun.isClosedRepeat_and_nextOcc`.
* `Papers.arxiv_2410_00209.IsClosedRepeat.isMaximalClosedSubstring`,
  `Papers.arxiv_2410_00209.IsMaximalClosedSubstring.isClosedRepeat`,
  `Papers.arxiv_2410_00209.closedRepeatsEquivMaximalClosedSubstrings`.
* `Papers.arxiv_2410_00209.IsClosedRepeat.isMaximalAlphaGappedRepeat`,
  `Papers.arxiv_2410_00209.abaa_alphaGapped_not_closed`.
-/

public section

namespace Papers.arxiv_2410_00209

open Cslib.Algorithms.Lean

section MaximalRepeats

variable {α : Type*} [DecidableEq α]

/-- The finite set of all starting positions in `s` where `u` occurs. -/
def occPositions (s u : List α) : Finset ℕ :=
  (Finset.range (s.length + 1)).filter fun i => OccursAt s u i

/-- The number of occurrences of `u` in `s`. -/
def occCount (s u : List α) : ℕ :=
  (occPositions s u).card

theorem mem_occPositions_iff {s u : List α} {i : ℕ} :
    i ∈ occPositions s u ↔ OccursAt s u i := by
  simp only [occPositions, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  have := h.1
  omega

/-- A string `u` is a *maximal repeat* of `s` if it occurs at least twice and every one-letter
left or right extension `a :: u` or `u ++ [a]` has strictly fewer occurrences (`main.tex:156`). -/
@[expose] def IsMaximalRepeat (s u : List α) : Prop :=
  2 ≤ occCount s u ∧
    ∀ a : α, occCount s (a :: u) < occCount s u ∧ occCount s (u ++ [a]) < occCount s u

private theorem occPositions_cons_image_subset (s u : List α) (a : α) :
    (occPositions s (a :: u)).image (· + 1) ⊆ occPositions s u := by
  intro j hj
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
  have hocc := mem_occPositions_iff.mp hk
  rw [mem_occPositions_iff]
  refine ⟨by have := hocc.1; simp only [List.length_cons] at this; omega, ?_⟩
  have h1 : (substring s k (a :: u).length).drop 1 = u := by
    rw [hocc.2]; rfl
  have hdrop : (substring s k (a :: u).length).drop 1 = substring s (k + 1) u.length := by
    rw [drop_substring]; simp
  rw [← hdrop, h1]

private theorem occPositions_append_subset (s u : List α) (a : α) :
    occPositions s (u ++ [a]) ⊆ occPositions s u := by
  intro k hk
  have hocc := mem_occPositions_iff.mp hk
  rw [mem_occPositions_iff]
  refine ⟨by have := hocc.1; simp only [List.length_append, List.length_singleton] at this; omega,
    ?_⟩
  have h1 : (substring s k (u ++ [a]).length).take u.length = u := by
    rw [hocc.2, List.take_left]
  calc
    substring s k u.length = (substring s k (u ++ [a]).length).take u.length := by
      simp only [List.length_append, List.length_singleton]
      exact (take_substring_of_le (Nat.le_succ u.length)).symm
    _ = u := h1

/-- Every closed repeat in `s`, viewed as a string, is a maximal repeat of `s` (`main.tex:156`). -/
theorem IsClosedRepeat.isMaximalRepeat {s : List α} {i t : ℕ}
    (h : IsClosedRepeat s i t) : IsMaximalRepeat s (substring s i t) := by
  obtain ⟨q, hnext, hL, hR⟩ := isClosedRepeat_iff_exists_nextOcc.mp h
  set u := substring s i t
  have hlen : u.length = t := length_substring_of_le (by have := hnext.left_add_lt; omega)
  have hi_mem : i ∈ occPositions s u :=
    mem_occPositions_iff.mpr ⟨by have := hnext.left_add_lt; omega, by rw [hlen]⟩
  have hq_mem : q ∈ occPositions s u :=
    mem_occPositions_iff.mpr ⟨by have := hnext.add_le; omega, by rw [hlen]; exact hnext.sub_eq⟩
  refine ⟨?_, fun a => ⟨?_, ?_⟩⟩
  · have hpair : ({i, q} : Finset ℕ) ⊆ occPositions s u := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hi_mem
      · rw [Finset.mem_singleton.mp hx]; exact hq_mem
    have hcard : ({i, q} : Finset ℕ).card = 2 :=
      Finset.card_pair (ne_of_lt hnext.lt)
    exact hcard ▸ Finset.card_le_card hpair
  · -- Left extension `a :: u` misses at least one of `i` or `q`
    have hsub := occPositions_cons_image_subset s u a
    have hcard_img : ((occPositions s (a :: u)).image (· + 1)).card = occCount s (a :: u) :=
      Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)
    rw [← hcard_img]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro heq
    rcases hL with rfl | hne
    · have h0 : 0 ∈ (occPositions s (a :: u)).image (· + 1) := heq ▸ hi_mem
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h0
      omega
    · have hi' : i ∈ (occPositions s (a :: u)).image (· + 1) := heq ▸ hi_mem
      have hq' : q ∈ (occPositions s (a :: u)).image (· + 1) := heq ▸ hq_mem
      obtain ⟨ki, hki, hki_eq⟩ := Finset.mem_image.mp hi'
      obtain ⟨kq, hkq, hkq_eq⟩ := Finset.mem_image.mp hq'
      have hki_occ := mem_occPositions_iff.mp hki
      have hkq_occ := mem_occPositions_iff.mp hkq
      have hsi : s[i - 1]? = some a := by
        have h0 := congrArg (fun l => l[0]?) hki_occ.2
        rw [getElem?_substring (by simp)] at h0
        simpa [show ki + 0 = i - 1 by omega] using h0
      have hsq : s[q - 1]? = some a := by
        have h0 := congrArg (fun l => l[0]?) hkq_occ.2
        rw [getElem?_substring (by simp)] at h0
        simpa [show kq + 0 = q - 1 by omega] using h0
      exact hne (hsi.trans hsq.symm)
  · -- Right extension `u ++ [a]` misses at least one of `i` or `q`
    have hsub := occPositions_append_subset s u a
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro heq
    have hi' : i ∈ occPositions s (u ++ [a]) := heq ▸ hi_mem
    have hq' : q ∈ occPositions s (u ++ [a]) := heq ▸ hq_mem
    have hi_occ := mem_occPositions_iff.mp hi'
    have hq_occ := mem_occPositions_iff.mp hq'
    have hsi : s[i + t]? = some a := by
      have ht := congrArg (fun l => l[t]?) hi_occ.2
      rw [getElem?_substring (by simp [hlen])] at ht
      simpa [hlen] using ht
    have hsq : s[q + t]? = some a := by
      have ht := congrArg (fun l => l[t]?) hq_occ.2
      rw [getElem?_substring (by simp [hlen])] at ht
      simpa [hlen] using ht
    exact hR (hsi.trans hsq.symm)

/-- Every non-empty maximal repeat has at least one occurrence that is a right closed repeat
(`main.tex:156`). -/
theorem IsMaximalRepeat.exists_rightClosedRepeat {s u : List α} (hu : 0 < u.length)
    (hmax : IsMaximalRepeat s u) :
    ∃ i, OccursAt s u i ∧ IsRightClosedRepeat s i u.length := by
  by_contra hnone
  push Not at hnone
  set S := occPositions s u
  have hS2 : 2 ≤ S.card := hmax.1
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let m := S.min' hSne
  have hm_mem : m ∈ S := Finset.min'_mem S hSne
  have hm_occ : OccursAt s u m := mem_occPositions_iff.mp hm_mem
  have hex_gt : ∃ j ∈ S, m < j := by
    by_contra h
    push Not at h
    have hsub : S ⊆ {m} := fun x hx =>
      Finset.mem_singleton.mpr (le_antisymm (h x hx) (Finset.min'_le S x hx))
    have := Finset.card_le_card hsub
    simp at this
    omega
  obtain ⟨j₀, hj₀S, hmj₀⟩ := hex_gt
  have hj₀_occ := mem_occPositions_iff.mp hj₀S
  have hm_next : ∃ q, IsNextOcc s m u.length q := by
    obtain ⟨q, hq, _⟩ := exists_isNextOcc_of_occ hu hmj₀ hj₀_occ.1
      (by rw [hj₀_occ.2, hm_occ.2])
    exact ⟨q, hq⟩
  obtain ⟨q₀, hq₀⟩ := hm_next
  have hm_not_rcr := hnone m hm_occ
  have hsm_eq : s[m + u.length]? = s[q₀ + u.length]? := by
    by_contra hne
    exact hm_not_rcr ⟨q₀, hq₀, hne⟩
  have hmlt : m + u.length < s.length := hq₀.left_add_lt
  let a := s[m + u.length]'hmlt
  -- Prove by strong induction on `i ∈ S` that every occurrence in `S` is followed by `a`
  have hall : ∀ i ∈ S, s[i + u.length]? = some a := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hiS
      by_cases him : i = m
      · subst him
        exact List.getElem?_eq_getElem hmlt
      · have hmi : m < i := lt_of_le_of_ne (Finset.min'_le S i hiS) (Ne.symm him)
        -- Take the largest occurrence strictly less than `i`
        let P := S.filter (· < i)
        have hPne : P.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm_mem, hmi⟩⟩
        let p := P.max' hPne
        have hpP : p ∈ P := Finset.max'_mem P hPne
        have hpS : p ∈ S := (Finset.mem_filter.mp hpP).1
        have hpi : p < i := (Finset.mem_filter.mp hpP).2
        have hp_occ := mem_occPositions_iff.mp hpS
        have hi_occ := mem_occPositions_iff.mp hiS
        have hnext_pi : IsNextOcc s p u.length i := by
          refine ⟨hu, hpi, hi_occ.1, by rw [hi_occ.2, hp_occ.2], fun k hpk hki hkeq => ?_⟩
          have hkS : k ∈ S := mem_occPositions_iff.mpr
            ⟨by have := hi_occ.1; omega, hkeq.trans hp_occ.2⟩
          have hkP : k ∈ P := Finset.mem_filter.mpr ⟨hkS, hki⟩
          have hle := Finset.le_max' P k hkP
          omega
        have hp_not_rcr := hnone p hp_occ
        have hchar_eq : s[p + u.length]? = s[i + u.length]? := by
          by_contra hne
          exact hp_not_rcr ⟨i, hnext_pi, hne⟩
        rw [← hchar_eq]
        exact ih p hpi hpS
  -- Then every occurrence of `u` is an occurrence of `u ++ [a]`, contradicting maximality
  have hsub : occPositions s u ⊆ occPositions s (u ++ [a]) := by
    intro i hiS
    have hi_occ := mem_occPositions_iff.mp hiS
    have hsa := hall i hiS
    have hilt : i + u.length < s.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsa
      simp at hsa
    rw [mem_occPositions_iff]
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    apply List.ext_getElem
    · rw [length_substring_of_le (by simp only [List.length_append, List.length_singleton]; omega)]
    · intro k h1 h2
      rw [getElem_substring h1]
      by_cases hku : k < u.length
      · rw [List.getElem_append_left hku]
        have := congrArg (fun l => l[k]?) hi_occ.2
        rw [getElem?_substring hku, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem hku] at this
        exact Option.some.inj this
      · have hkeq : k = u.length := by
          simp only [List.length_append, List.length_singleton] at h2
          omega
        subst hkeq
        rw [List.getElem_append_right (le_rfl)]
        simp only [Nat.sub_self, List.getElem_singleton]
        rw [List.getElem?_eq_getElem hilt] at hsa
        exact Option.some.inj hsa
  have hle : occCount s u ≤ occCount s (u ++ [a]) := Finset.card_le_card hsub
  have hlt := (hmax.2 a).2
  omega

/-- Every non-empty maximal repeat has at least one occurrence that is a left closed repeat
(`main.tex:156`). -/
theorem IsMaximalRepeat.exists_leftClosedRepeat {s u : List α} (hu : 0 < u.length)
    (hmax : IsMaximalRepeat s u) :
    ∃ i, OccursAt s u i ∧ IsLeftClosedRepeat s i u.length := by
  -- Prove via reversal duality using `exists_rightClosedRepeat` on `s.reverse` and `u.reverse`
  have hrev_count : ∀ w : List α, occCount s.reverse w.reverse = occCount s w := by
    intro w
    apply Finset.card_bij (fun i _ => s.length - (i + w.length))
    · intro i hi
      have hocc := mem_occPositions_iff.mp hi
      rw [mem_occPositions_iff]
      have hle : i + w.length ≤ s.length := by
        simpa [List.length_reverse] using hocc.1
      refine ⟨by omega, ?_⟩
      have hrev := reverse_substring (s := s.reverse) (i := i) (t := w.length)
        (by rw [List.length_reverse]; exact hle)
      rw [List.reverse_reverse, List.length_reverse] at hrev
      have hw : substring s.reverse i w.length = w.reverse := by
        simpa [List.length_reverse] using hocc.2
      rw [← hrev, hw, List.reverse_reverse]
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (mem_occPositions_iff.mp hi₁).1
      have h2 := (mem_occPositions_iff.mp hi₂).1
      rw [List.length_reverse, List.length_reverse] at h1 h2
      omega
    · intro j hj
      have hocc := mem_occPositions_iff.mp hj
      refine ⟨s.length - (j + w.length), ?_, by have := hocc.1; omega⟩
      rw [mem_occPositions_iff]
      refine ⟨by rw [List.length_reverse, List.length_reverse]; have := hocc.1; omega, ?_⟩
      rw [List.length_reverse, ← reverse_substring hocc.1, hocc.2]
  have hmax_rev : IsMaximalRepeat s.reverse u.reverse := by
    refine ⟨by rw [hrev_count]; exact hmax.1, fun a => ⟨?_, ?_⟩⟩
    · have h1 : a :: u.reverse = (u ++ [a]).reverse := by simp
      rw [h1, hrev_count, hrev_count]
      exact (hmax.2 a).2
    · have h2 : u.reverse ++ [a] = (a :: u).reverse := by simp
      rw [h2, hrev_count, hrev_count]
      exact (hmax.2 a).1
  obtain ⟨i', hi'occ, hR⟩ := hmax_rev.exists_rightClosedRepeat (by simpa using hu)
  have hlen_u : u.reverse.length = u.length := List.length_reverse
  rw [hlen_u] at hR
  have ⟨q', hq'next, _⟩ := hR
  have hq'le : q' + u.length ≤ s.length := by
    have := hq'next.add_le
    rw [List.length_reverse] at this
    exact this
  set i := s.length - (q' + u.length)
  set q := s.length - (i' + u.length)
  have hi_eq : s.length - (i + u.length) = q' := by omega
  have hq_eq : s.length - (q + u.length) = i' := by have := hq'next.lt; omega
  have hnext : IsNextOcc s i u.length q := by
    rw [← isNextOcc_reverse_iff (by omega) (by have := hq'next.lt; omega), hi_eq, hq_eq]
    exact hq'next
  refine ⟨i, ⟨by have := hnext.left_add_lt; omega, ?_⟩, ?_⟩
  · have hrev_sub := reverse_substring (s := s) (i := i) (t := u.length) (by omega)
    rw [hi_eq] at hrev_sub
    have hi'eq : substring s.reverse i' u.length = u.reverse := by
      simpa [hlen_u] using hi'occ.2
    have hq'eq : substring s.reverse q' u.length = u.reverse := hq'next.sub_eq.trans hi'eq
    rw [hq'eq] at hrev_sub
    exact List.reverse_inj.mp hrev_sub
  · rw [isLeftClosedRepeat_iff_reverse_rightClosed hnext, hq_eq]
    exact hR

/-- The string `"bacacab"` (`main.tex:156`). -/
@[expose] def bacacabWord : List Char := ['b', 'a', 'c', 'a', 'c', 'a', 'b']

/-- Counterexample (`main.tex:156`): `"a"` is a maximal repeat of `"bacacab"`, yet none of its
occurrences is a closed repeat. -/
theorem bacacab_maximalRepeat_not_closed :
    IsMaximalRepeat bacacabWord ['a'] ∧
      ∀ i, OccursAt bacacabWord ['a'] i → ¬ IsClosedRepeat bacacabWord i 1 := by
  refine ⟨⟨by decide, fun a => ?_⟩, ?_⟩
  · by_cases ha : a = 'b' ∨ a = 'c' ∨ a = 'a'
    · rcases ha with rfl | rfl | rfl <;> decide
    · have hnot_mem : ∀ c ∈ bacacabWord, c ≠ a := by
        intro c hc
        simp only [bacacabWord, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
      have h0L : occCount bacacabWord [a, 'a'] = 0 := by
        rw [occCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hocc := mem_occPositions_iff.mp hi
        have h0 := congrArg (fun l => l[0]?) hocc.2
        have hlt0 : i + 0 < bacacabWord.length := by have := hocc.1; simp at this; omega
        rw [getElem?_substring (by simp), List.getElem?_eq_getElem hlt0] at h0
        exact hnot_mem _ (List.getElem_mem _) (Option.some.inj h0)
      have h0R : occCount bacacabWord ['a', a] = 0 := by
        rw [occCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hocc := mem_occPositions_iff.mp hi
        have h1 := congrArg (fun l => l[1]?) hocc.2
        have hlt1 : i + 1 < bacacabWord.length := by have := hocc.1; simp at this; omega
        rw [getElem?_substring (by simp), List.getElem?_eq_getElem hlt1] at h1
        exact hnot_mem _ (List.getElem_mem _) (Option.some.inj h1)
      have hcnt : occCount bacacabWord ['a'] = 3 := by decide
      change occCount bacacabWord [a, 'a'] < occCount bacacabWord ['a'] ∧
        occCount bacacabWord ['a', a] < occCount bacacabWord ['a']
      rw [h0L, h0R, hcnt]
      omega
  · intro i hi
    have hlt : i < 7 := by have := hi.1; simp [bacacabWord] at this; omega
    revert hi
    revert i
    decide

end MaximalRepeats

section Runs

variable {α : Type*} [DecidableEq α]

/-- Key periodicity lemma (`main.tex:159`, `main.tex:272`): if `p` is the minimal period of
`w = s[i .. i + ℓ)` with `2 * p ≤ ℓ`, then the border `s[i .. i + ℓ - p)` cannot occur at any
position strictly between `i` and `i + p`. -/
theorem not_occursAt_between_of_minPeriod {s : List α} {i ℓ k : ℕ}
    (hbound : i + ℓ ≤ s.length)
    (h2p : 2 * KMP.minPeriod (substring s i ℓ) ≤ ℓ)
    (hik : i < k) (hkip : k < i + KMP.minPeriod (substring s i ℓ)) :
    substring s k (ℓ - KMP.minPeriod (substring s i ℓ)) ≠
      substring s i (ℓ - KMP.minPeriod (substring s i ℓ)) := by
  set w := substring s i ℓ
  set p := KMP.minPeriod w
  have hwlen : w.length = ℓ := length_substring_of_le hbound
  have hp_pos : 0 < p := KMP.minPeriod_pos (by omega)
  have hp_per : KMP.IsPeriod w p := KMP.isPeriod_minPeriod (by omega)
  intro heq
  set q := k - i
  have hq_pos : 0 < q := by omega
  have hqp : q < p := by omega
  -- Show `q` is a smaller positive period of `w`, contradicting minimality of `p`
  have hq_per : KMP.IsPeriod w q := by
    intro x hx
    rw [hwlen] at hx
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases hxlp : x < ℓ - p
      · have hget := (substring_eq_iff (by omega) (by omega)).mp heq x hxlp
        rw [getElem_substring, getElem_substring]
        simpa [show k + x = i + (x + q) by omega] using hget.symm
      · have hxp : p ≤ x := by omega
        have h1 : w[x - p]'(by omega) = w[x]'(by omega) := by
          simpa [Nat.sub_add_cancel hxp] using hp_per (x - p) (by omega)
        have h2 : w[x - p + q]'(by omega) = w[x + q]'(by omega) := by
          simpa [show x - p + q + p = x + q by omega] using hp_per (x - p + q) (by omega)
        rw [← h1, ← h2]
        exact ih (x - p) (by omega) (by omega) (by omega)
  have hmin := KMP.minPeriod_le_of_isPeriod hq_pos hq_per
  omega

/-- A *run* (maximal repetition) in `s` (`main.tex:159`): a non-empty substring `s[i .. i + ℓ)`
whose minimal period `p` satisfies `2 * p ≤ ℓ` and neither `s[i - 1 .. i + ℓ)` (if `i > 0`) nor
`s[i .. i + ℓ + 1)` (if `i + ℓ < |s|`) has period `p`. -/
@[expose] def IsRun (s : List α) (i ℓ : ℕ) : Prop :=
  i + ℓ ≤ s.length ∧ 0 < ℓ ∧
    let p := KMP.minPeriod (substring s i ℓ)
    2 * p ≤ ℓ ∧
      (0 < i → ¬ KMP.IsPeriod (substring s (i - 1) (ℓ + 1)) p) ∧
      (i + ℓ < s.length → ¬ KMP.IsPeriod (substring s i (ℓ + 1)) p)

/-- Runs as a special case of closed repeats (`main.tex:159`): for any run `s[i .. i + ℓ)` with
minimal period `p`, the substring `s[i .. i + ℓ - p)` is a closed repeat whose next occurrence
is `s[i + p .. i + ℓ)`. -/
theorem IsRun.isClosedRepeat_and_nextOcc {s : List α} {i ℓ : ℕ} (hrun : IsRun s i ℓ) :
    let p := KMP.minPeriod (substring s i ℓ)
    IsClosedRepeat s i (ℓ - p) ∧ IsNextOcc s i (ℓ - p) (i + p) := by
  rcases hrun with ⟨hbound, hℓpos, h2p, hnoL, hnoR⟩
  set w := substring s i ℓ
  set p := KMP.minPeriod w
  have hwlen : w.length = ℓ := length_substring_of_le hbound
  have hp_pos : 0 < p := KMP.minPeriod_pos (by omega)
  have hp_per : KMP.IsPeriod w p := KMP.isPeriod_minPeriod (by omega)
  have hsub_eq : substring s (i + p) (ℓ - p) = substring s i (ℓ - p) := by
    rw [substring_eq_iff (by omega) (by omega)]
    intro x hx
    have hpx := hp_per x (by omega)
    rw [getElem_substring, getElem_substring] at hpx
    simpa [Nat.add_assoc, Nat.add_comm p x] using hpx.symm
  have hnext : IsNextOcc s i (ℓ - p) (i + p) :=
    ⟨by omega, by omega, by omega, hsub_eq, fun k hik hkip =>
      not_occursAt_between_of_minPeriod hbound h2p hik hkip⟩
  refine ⟨isClosedRepeat_iff_exists_nextOcc.mpr ⟨i + p, hnext, ?_, ?_⟩, hnext⟩
  · -- Left closedness from left-maximality of the run
    by_cases hi0 : i = 0
    · exact Or.inl hi0
    · right
      intro heq
      apply hnoL (by omega)
      intro x hx
      rw [length_substring_of_le (by omega)] at hx
      rw [getElem_substring, getElem_substring]
      by_cases hx0 : x = 0
      · subst hx0
        have h1 : i - 1 < s.length := by omega
        have h2 : i + p - 1 < s.length := by omega
        rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at heq
        have hch := Option.some.inj heq
        simp only [Nat.add_zero, Nat.zero_add]
        convert hch using 2
        omega
      · have hpx := hp_per (x - 1) (by omega)
        rw [getElem_substring, getElem_substring] at hpx
        simpa [show i + (x - 1) = i - 1 + x by omega,
          show i + (x - 1 + p) = i - 1 + (x + p) by omega] using hpx
  · -- Right closedness from right-maximality of the run
    intro heq
    by_cases hend : i + ℓ = s.length
    · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_none (by omega)] at heq
      simp at heq
    · have hilt : i + ℓ < s.length := by omega
      apply hnoR hilt
      intro x hx
      rw [length_substring_of_le (by omega)] at hx
      rw [getElem_substring, getElem_substring]
      by_cases hxlt : x + p < ℓ
      · have hpx := hp_per x (by omega)
        rw [getElem_substring, getElem_substring] at hpx
        exact hpx
      · have hxeq : x = ℓ - p := by omega
        subst hxeq
        have h1 : i + (ℓ - p) < s.length := by omega
        have h2 : i + p + (ℓ - p) < s.length := by omega
        rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at heq
        simpa [show i + (ℓ - p + p) = i + p + (ℓ - p) by omega] using Option.some.inj heq

end Runs

section MaximalClosedSubstrings

variable {α : Type*}

/-- A substring `s[i .. i + ℓ)` is a *closed substring* (of length ≥ 2) if it has a non-empty
proper border `b` that occurs in `s[i .. i + ℓ)` only as a prefix and suffix (`main.tex:162`). -/
@[expose] def IsClosedSubstring (s : List α) (i ℓ : ℕ) : Prop :=
  i + ℓ ≤ s.length ∧
    ∃ b, 0 < b ∧ KMP.IsProperBorderLen (substring s i ℓ) b ∧
      ∀ k, i < k → k < i + ℓ - b → substring s k b ≠ substring s i b

/-- Characterization of closed substrings in terms of `IsNextOcc`. -/
theorem isClosedSubstring_iff_exists_nextOcc {s : List α} {i ℓ : ℕ} :
    IsClosedSubstring s i ℓ ↔
      i + ℓ ≤ s.length ∧ ∃ b, b < ℓ ∧ IsNextOcc s i b (i + ℓ - b) := by
  constructor
  · rintro ⟨hbound, b, hbpos, hbord, hno⟩
    rw [KMP.isProperBorderLen_iff_take_eq_drop] at hbord
    have hwlen : (substring s i ℓ).length = ℓ := length_substring_of_le hbound
    rw [hwlen] at hbord
    have hsub : substring s (i + ℓ - b) b = substring s i b := by
      have htake : (substring s i ℓ).take b = substring s i b :=
        take_substring_of_le hbord.1.le
      have hdrop : (substring s i ℓ).drop (ℓ - b) = substring s (i + ℓ - b) b := by
        rw [drop_substring, show i + (ℓ - b) = i + ℓ - b by omega, show ℓ - (ℓ - b) = b by omega]
      rw [← hdrop, ← htake, hbord.2]
    exact ⟨hbound, b, hbord.1, hbpos, by omega, by omega, hsub, hno⟩
  · rintro ⟨hbound, b, hbℓ, hnext⟩
    refine ⟨hbound, b, hnext.pos_len, ?_, fun k => hnext.minimal⟩
    rw [KMP.isProperBorderLen_iff_take_eq_drop, length_substring_of_le hbound]
    refine ⟨hbℓ, ?_⟩
    have htake : (substring s i ℓ).take b = substring s i b :=
      take_substring_of_le hbℓ.le
    have hdrop : (substring s i ℓ).drop (ℓ - b) = substring s (i + ℓ - b) b := by
      rw [drop_substring, show i + (ℓ - b) = i + ℓ - b by omega, show ℓ - (ℓ - b) = b by omega]
    rw [htake, hdrop, hnext.sub_eq]

/-- A *maximal closed substring* of `s` is a closed substring `s[i .. i + ℓ)` such that neither
`s[i - 1 .. i + ℓ)` (if `i > 0`) nor `s[i .. i + ℓ + 1)` (if `i + ℓ < |s|`) is closed
(`main.tex:162`). -/
@[expose] def IsMaximalClosedSubstring (s : List α) (i ℓ : ℕ) : Prop :=
  IsClosedSubstring s i ℓ ∧
    (0 < i → ¬ IsClosedSubstring s (i - 1) (ℓ + 1)) ∧
    (i + ℓ < s.length → ¬ IsClosedSubstring s i (ℓ + 1))

/-- In any closed substring `s[i .. i + ℓ)`, the witnessing border length `b` is unique and
equals `maxBorderLen (substring s i ℓ)` (`main.tex:162`). -/
theorem eq_maxBorderLen_of_isNextOcc [DecidableEq α] {s : List α} {i ℓ b : ℕ}
    (hbound : i + ℓ ≤ s.length) (hbℓ : b < ℓ) (hnext : IsNextOcc s i b (i + ℓ - b)) :
    KMP.maxBorderLen (substring s i ℓ) = b := by
  have hbord : KMP.IsProperBorderLen (substring s i ℓ) b := by
    rw [KMP.isProperBorderLen_iff_take_eq_drop, length_substring_of_le hbound]
    refine ⟨hbℓ, ?_⟩
    have htake : (substring s i ℓ).take b = substring s i b :=
      take_substring_of_le hbℓ.le
    have hdrop : (substring s i ℓ).drop (ℓ - b) = substring s (i + ℓ - b) b := by
      rw [drop_substring, show i + (ℓ - b) = i + ℓ - b by omega, show ℓ - (ℓ - b) = b by omega]
    rw [htake, hdrop, hnext.sub_eq]
  have hge : b ≤ KMP.maxBorderLen (substring s i ℓ) :=
    KMP.le_maxBorderLen_of_isProperBorderLen hbord
  have hle : KMP.maxBorderLen (substring s i ℓ) ≤ b := by
    by_contra hgt
    push Not at hgt
    set m := KMP.maxBorderLen (substring s i ℓ)
    have hmbord := KMP.isProperBorderLen_maxBorderLen (w := substring s i ℓ)
      (by rw [length_substring_of_le hbound]; omega)
    rw [KMP.isProperBorderLen_iff_take_eq_drop, length_substring_of_le hbound] at hmbord
    have hsub_m : substring s (i + ℓ - m) m = substring s i m := by
      have htake : (substring s i ℓ).take m = substring s i m :=
        take_substring_of_le hmbord.1.le
      have hdrop : (substring s i ℓ).drop (ℓ - m) = substring s (i + ℓ - m) m := by
        rw [drop_substring, show i + (ℓ - m) = i + ℓ - m by omega, show ℓ - (ℓ - m) = m by omega]
      rw [← hdrop, ← htake, hmbord.2]
    have hsub_b : substring s (i + ℓ - m) b = substring s i b :=
      substring_eq_of_le (Nat.le_of_lt hgt) hsub_m
    exact hnext.minimal (by omega) (by omega) hsub_b
  exact le_antisymm hle hge

/-- Forward direction of the 1-to-1 correspondence (`main.tex:162`): if `s[i .. i + t)` is a
closed repeat with next occurrence `q`, then `s[i .. q + t)` is a maximal closed substring and
`t` is its longest proper border length. -/
theorem IsClosedRepeat.isMaximalClosedSubstring [DecidableEq α] {s : List α} {i t q : ℕ}
    (hcr : IsClosedRepeat s i t) (hnext : IsNextOcc s i t q) :
    IsMaximalClosedSubstring s i (q + t - i) ∧
      KMP.maxBorderLen (substring s i (q + t - i)) = t := by
  obtain ⟨q', hq', hL, hR⟩ := isClosedRepeat_iff_exists_nextOcc.mp hcr
  obtain rfl := hnext.unique hq'
  set ℓ := q + t - i
  have hbound : i + ℓ ≤ s.length := by have := hnext.lt; have := hnext.add_le; omega
  have htℓ : t < ℓ := by have := hnext.lt; omega
  have hqeq : i + ℓ - t = q := by have := hnext.lt; omega
  have hclosed : IsClosedSubstring s i ℓ :=
    isClosedSubstring_iff_exists_nextOcc.mpr ⟨hbound, t, htℓ, hqeq.symm ▸ hnext⟩
  have hmaxB : KMP.maxBorderLen (substring s i ℓ) = t :=
    eq_maxBorderLen_of_isNextOcc hbound htℓ (hqeq.symm ▸ hnext)
  refine ⟨⟨hclosed, ?_, ?_⟩, hmaxB⟩
  · -- Cannot extend left to `s[i - 1 .. q + t)`
    intro hipos hclL
    rw [isClosedSubstring_iff_exists_nextOcc] at hclL
    obtain ⟨_, m, hmℓ, hmnext⟩ := hclL
    have hm_pos := hmnext.pos_len
    have hendL : i - 1 + (ℓ + 1) = q + t := by have := hnext.lt; omega
    rw [hendL] at hmnext
    by_cases hmt : m ≤ t
    · -- `m ≤ t`: the suffix of length `m` also occurs inside `s[i .. i + t)` at `i + t - m`
      have hsub_u : substring s (i + t - m) m = substring s (q + t - m) m := by
        have := substring_eq_of_sub (d := t - m) (t' := m) (by omega) hnext.sub_eq
        simpa [show q + (t - m) = q + t - m by omega,
          show i + (t - m) = i + t - m by omega] using this.symm
      exact hmnext.minimal (by omega) (by have := hnext.lt; omega) (hsub_u.trans hmnext.sub_eq)
    · by_cases hmeq : m = t + 1
      · subst hmeq
        have h0 := (substring_eq_iff (by omega) (by omega)).mp hmnext.sub_eq 0 (by omega)
        have hq1 : q + t - (t + 1) + 0 = q - 1 := by have := hnext.lt; omega
        have hi1 : i - 1 + 0 = i - 1 := by omega
        rcases hL with rfl | hne
        · omega
        · apply hne
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
          congr 1
          simpa [hq1, hi1] using h0.symm
      · -- `m > t + 1`: `s[i .. i + t)` occurs at `i - 1 + (m - t)` strictly between `i` and `q`
        have hgt : t + 1 < m := by omega
        have hsub_t := substring_eq_of_sub (d := m - t) (t' := t) (by omega) hmnext.sub_eq
        have h1 : q + t - m + (m - t) = q := by omega
        have h2 : i - 1 + (m - t) = i + m - t - 1 := by omega
        rw [h1, h2] at hsub_t
        exact hnext.minimal (by omega) (by omega) (hsub_t.symm.trans hnext.sub_eq)
  · -- Cannot extend right to `s[i .. q + t + 1)`
    intro hlt hclR
    rw [isClosedSubstring_iff_exists_nextOcc] at hclR
    obtain ⟨_, m, hmℓ, hmnext⟩ := hclR
    have hm_pos := hmnext.pos_len
    have hendR : i + (ℓ + 1) = q + t + 1 := by have := hnext.lt; omega
    rw [hendR] at hmnext
    by_cases hmt : m ≤ t
    · -- `m ≤ t`: the prefix of length `m` also occurs at `q`, strictly between `i` and `q+t+1-m`
      have hsub_u : substring s q m = substring s i m :=
        substring_eq_of_le hmt hnext.sub_eq
      exact hmnext.minimal hnext.lt (by omega) hsub_u
    · by_cases hmeq : m = t + 1
      · subst hmeq
        have ht0 := (substring_eq_iff (by omega) (by omega)).mp hmnext.sub_eq t (by omega)
        have hq1 : q + t + 1 - (t + 1) + t = q + t := by omega
        apply hR
        rw [List.getElem?_eq_getElem hnext.left_add_lt, List.getElem?_eq_getElem (by omega)]
        congr 1
        simpa [hq1] using ht0.symm
      · -- `m > t + 1`: `s[i .. i + t)` occurs at `q + t + 1 - m` strictly between `i` and `q`
        have hgt : t + 1 < m := by omega
        have hsub_t : substring s (q + t + 1 - m) t = substring s i t :=
          substring_eq_of_le (by omega) hmnext.sub_eq
        exact hnext.minimal (by omega) (by omega) hsub_t

/-- Converse direction of the 1-to-1 correspondence (`main.tex:162`): if `s[i .. i + ℓ)` is a
maximal closed substring and `t = maxBorderLen (substring s i ℓ)`, then `s[i .. i + t)` is a
closed repeat whose next occurrence is `i + ℓ - t`. -/
theorem IsMaximalClosedSubstring.isClosedRepeat [DecidableEq α] {s : List α} {i ℓ : ℕ}
    (hmcs : IsMaximalClosedSubstring s i ℓ) :
    let t := KMP.maxBorderLen (substring s i ℓ)
    IsClosedRepeat s i t ∧ IsNextOcc s i t (i + ℓ - t) := by
  rcases hmcs with ⟨hcl, hnoL, hnoR⟩
  rw [isClosedSubstring_iff_exists_nextOcc] at hcl
  obtain ⟨hbound, b, hbℓ, hnext⟩ := hcl
  have hmax_eq : KMP.maxBorderLen (substring s i ℓ) = b :=
    eq_maxBorderLen_of_isNextOcc hbound hbℓ hnext
  dsimp only
  rw [hmax_eq]
  refine ⟨isClosedRepeat_iff_exists_nextOcc.mpr ⟨i + ℓ - b, hnext, ?_, ?_⟩, hnext⟩
  · -- Left closedness from left-maximality of the closed substring
    by_cases hi0 : i = 0
    · exact Or.inl hi0
    · right
      intro heq
      apply hnoL (by omega)
      rw [isClosedSubstring_iff_exists_nextOcc]
      refine ⟨by omega, b + 1, by omega, ?_⟩
      have hpos_eq : i - 1 + (ℓ + 1) - (b + 1) = i + ℓ - b - 1 := by omega
      rw [hpos_eq]
      have h1 : i - 1 < s.length := by omega
      have h2 : i + ℓ - b - 1 < s.length := by omega
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at heq
      have hchar := Option.some.inj heq
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · rw [substring_eq_iff (by omega) (by omega)]
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0; simpa using hchar.symm
        · have hk' := (substring_eq_iff (by omega) (by omega)).mp hnext.sub_eq (k - 1) (by omega)
          simpa [show i + ℓ - b - 1 + k = i + ℓ - b + (k - 1) by omega,
            show i - 1 + k = i + (k - 1) by omega] using hk'
      · intro k hk1 hk2 hkeq
        have hsub := substring_eq_of_sub (d := 1) (t' := b) (by omega) hkeq
        have hstep : substring s (i - 1 + 1) b = substring s i b := by
          rw [show i - 1 + 1 = i by omega]
        rw [hstep] at hsub
        exact hnext.minimal (by omega) (by omega) hsub
  · -- Right closedness from right-maximality of the closed substring
    intro heq
    by_cases hend : i + ℓ = s.length
    · rw [List.getElem?_eq_getElem hnext.left_add_lt, List.getElem?_eq_none (by omega)] at heq
      simp at heq
    · apply hnoR (by omega)
      rw [isClosedSubstring_iff_exists_nextOcc]
      refine ⟨by omega, b + 1, by omega, ?_⟩
      have hpos_eq : i + (ℓ + 1) - (b + 1) = i + ℓ - b := by omega
      rw [hpos_eq]
      have h1 : i + b < s.length := hnext.left_add_lt
      have h2 : i + ℓ - b + b < s.length := by omega
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at heq
      have hchar := Option.some.inj heq
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · rw [substring_eq_iff (by omega) (by omega)]
        intro k hk
        by_cases hkb : k < b
        · exact (substring_eq_iff (by omega) (by omega)).mp hnext.sub_eq k hkb
        · have hkeq : k = b := by omega
          subst hkeq
          exact hchar.symm
      · intro k hk1 hk2 hkeq
        exact hnext.minimal hk1 hk2 (substring_eq_of_le (Nat.le_succ b) hkeq)

/-- Computable decidability of `IsClosedSubstring`. -/
instance instDecidableIsClosedSubstring [DecidableEq α] (s : List α) (i ℓ : ℕ) :
    Decidable (IsClosedSubstring s i ℓ) :=
  decidable_of_iff
    (i + ℓ ≤ s.length ∧ ∃ b ∈ List.range ℓ, nextOcc? s i b = some (i + ℓ - b))
    (by
      rw [isClosedSubstring_iff_exists_nextOcc]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨b, hb, hq⟩
        exact ⟨b, List.mem_range.mp hb, nextOcc?_eq_some_iff.mp hq⟩
      · rintro ⟨b, hb, hq⟩
        exact ⟨b, List.mem_range.mpr hb, nextOcc?_eq_some_iff.mpr hq⟩)

/-- Computable decidability of `IsMaximalClosedSubstring`. -/
instance instDecidableIsMaximalClosedSubstring [DecidableEq α] (s : List α) (i ℓ : ℕ) :
    Decidable (IsMaximalClosedSubstring s i ℓ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Finite set of all maximal closed substring pairs `(i, ℓ)` in `s`. -/
def maximalClosedSubstrings [DecidableEq α] (s : List α) : Finset (ℕ × ℕ) :=
  (Finset.range s.length ×ˢ Finset.range (s.length + 1)).filter fun p =>
    IsMaximalClosedSubstring s p.1 p.2

theorem mem_maximalClosedSubstrings_iff [DecidableEq α] {s : List α} {p : ℕ × ℕ} :
    p ∈ maximalClosedSubstrings s ↔ IsMaximalClosedSubstring s p.1 p.2 := by
  simp only [maximalClosedSubstrings, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h
  have hcl := isClosedSubstring_iff_exists_nextOcc.mp h.1
  obtain ⟨hbound, b, hbℓ, hnext⟩ := hcl
  have := hnext.pos_len
  omega

/-- Exact 1-to-1 correspondence (`Equiv`) between closed repeats and maximal closed substrings
(`main.tex:162`). -/
def closedRepeatsEquivMaximalClosedSubstrings [DecidableEq α] (s : List α) :
    { p // p ∈ closedRepeats s } ≃ { p // p ∈ maximalClosedSubstrings s } where
  toFun x :=
    ⟨(x.1.1, nextOcc s x.1.1 x.1.2 + x.1.2 - x.1.1), by
      have hcr : IsClosedRepeat s x.1.1 x.1.2 := mem_closedRepeats_iff.mp x.2
      have ⟨q₀, hq₀, _, _⟩ := isClosedRepeat_iff_exists_nextOcc.mp hcr
      rw [mem_maximalClosedSubstrings_iff, nextOcc_eq_of_isNextOcc hq₀]
      exact (hcr.isMaximalClosedSubstring hq₀).1⟩
  invFun y :=
    ⟨(y.1.1, KMP.maxBorderLen (substring s y.1.1 y.1.2)), by
      rw [mem_closedRepeats_iff]
      exact (mem_maximalClosedSubstrings_iff.mp y.2).isClosedRepeat.1⟩
  left_inv x := by
    ext
    · rfl
    · dsimp only
      have hcr : IsClosedRepeat s x.1.1 x.1.2 := mem_closedRepeats_iff.mp x.2
      have ⟨q₀, hq₀, _, _⟩ := isClosedRepeat_iff_exists_nextOcc.mp hcr
      rw [nextOcc_eq_of_isNextOcc hq₀]
      exact (hcr.isMaximalClosedSubstring hq₀).2
  right_inv y := by
    ext
    · rfl
    · dsimp only
      have hmcs : IsMaximalClosedSubstring s y.1.1 y.1.2 := mem_maximalClosedSubstrings_iff.mp y.2
      have hnext := hmcs.isClosedRepeat.2
      rw [nextOcc_eq_of_isNextOcc hnext]
      have hlt := hnext.lt
      have hpos := hnext.pos_len
      omega

end MaximalClosedSubstrings

section AlphaGappedRepeats

variable {α : Type*}

/-- A *maximal α-gapped repeat* (`main.tex:164`) for `α_gap > 1`: a pair of occurrences
`s[i .. i + t) = s[i' .. i' + t)` with `i < i'`, distance `i' - i ≤ α_gap * t`, and neither left
nor right extensibility. -/
@[expose] def IsMaximalAlphaGappedRepeat (s : List α) (α_gap : ℝ) (i i' t : ℕ) : Prop :=
  1 < α_gap ∧ 0 < t ∧ i < i' ∧ i' + t ≤ s.length ∧
    substring s i' t = substring s i t ∧
    ((i' - i : ℕ) : ℝ) ≤ α_gap * (t : ℝ) ∧
    (i = 0 ∨ s[i - 1]? ≠ s[i' - 1]?) ∧
    s[i + t]? ≠ s[i' + t]?

/-- Every closed repeat `s[i .. i + t)` with next occurrence `i'` forms a maximal `α`-gapped
repeat whenever `α > 1` and `α ≥ (i' - i) / t` (`main.tex:164`). -/
theorem IsClosedRepeat.isMaximalAlphaGappedRepeat {s : List α} {i t i' : ℕ} {α_gap : ℝ}
    (hcr : IsClosedRepeat s i t) (hnext : IsNextOcc s i t i')
    (hα1 : 1 < α_gap) (hα : ((i' - i : ℕ) : ℝ) / (t : ℝ) ≤ α_gap) :
    IsMaximalAlphaGappedRepeat s α_gap i i' t := by
  obtain ⟨q, hq, hL, hR⟩ := isClosedRepeat_iff_exists_nextOcc.mp hcr
  obtain rfl := hnext.unique hq
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr hnext.pos_len
  refine ⟨hα1, hnext.pos_len, hnext.lt, hnext.add_le, hnext.sub_eq, ?_, hL, hR⟩
  exact (div_le_iff₀ htpos).mp hα

/-- The string `"abaa"` (`main.tex:164`). -/
@[expose] def abaaWord : List Char := ['a', 'b', 'a', 'a']

/-- Example (`main.tex:164`): `(0, 3, 1)` is a maximal `4`-gapped repeat in `"abaa"`, yet no
closed repeat at position `0` has next occurrence at position `3` (since `'a'` also occurs at
position `2`). -/
theorem abaa_alphaGapped_not_closed :
    IsMaximalAlphaGappedRepeat abaaWord 4 0 3 1 ∧
      ∀ t, ¬ (IsClosedRepeat abaaWord 0 t ∧ IsNextOcc abaaWord 0 t 3) := by
  refine ⟨⟨by norm_num, by omega, by omega, by decide, by decide, by norm_num,
      Or.inl rfl, by decide⟩, ?_⟩
  intro t ⟨_, hnext⟩
  have ht1 : t ≤ 1 := by have := hnext.add_le; simp [abaaWord] at this; omega
  have htpos := hnext.pos_len
  have hteq : t = 1 := by omega
  subst hteq
  exact hnext.minimal (k := 2) (by omega) (by omega) (by decide)

end AlphaGappedRepeats

end Papers.arxiv_2410_00209
