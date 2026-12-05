module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "Repetitive
   Finite Automata With Translucent Letters", arXiv:2409.06975,
   https://arxiv.org/abs/2409.06975, DOI: https://doi.org/10.4204/EPTCS.407.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Function.Basic

import Mathlib.Data.List.Basic

/-!
# Abstract `k`-Queue Model for Translucent-Letter Deletion

This module formalizes the combinatorial queue invariant underlying the Nagy–Kovács `O(n log n)`
membership algorithm for `RDFAwtl` (Corollary `CorMembership`, Section 4) in František Mráz and
Friedrich Otto, *Repetitive Finite Automata With Translucent Letters* (`arXiv:2409.06975`).

Given an input word `w : List (Fin k)`, storing the increasing list of occurrence indices
`posList w a` for each letter `a : Fin k` and tracking the popped-count vector `hd : Fin k → ℕ`
faithfully tracks the remaining tape word `dropCounts hd w`: the first non-translucent letter is
always the non-translucent letter whose queue front holds the minimum position index.

## Main definitions

* `posListPrefix`, `posList`: increasing lists of positions of each letter in `w`.
* `dropCounts`: remaining word after deleting the first `hd a` occurrences of each letter `a`.

## Main results

* `all_mem_tau_of_empty_queues`: if every non-translucent queue is exhausted, all remaining
  letters are translucent.
* `firstNonTau_of_minPos`: the non-translucent letter with minimum queue-front position is the
  leftmost non-translucent letter of `dropCounts hd w`, and deleting it advances `hd a₀` by `1`.
-/

public section

namespace Papers.arxiv_2409_06975

/-- Strictly increasing list of positions `< i` in `w` carrying letter `a`. -/
def posListPrefix {k : ℕ} (w : List (Fin k)) : ℕ → Fin k → List ℕ
  | 0, _ => []
  | i + 1, a =>
    if w[i]? = some a then posListPrefix w i a ++ [i] else posListPrefix w i a

/-- All positions in `w` carrying letter `a`, in increasing order. -/
def posList {k : ℕ} (w : List (Fin k)) (a : Fin k) : List ℕ :=
  posListPrefix w w.length a

/-- Base case of `posListPrefix`. -/
theorem posListPrefix_zero {k : ℕ} (w : List (Fin k)) (a : Fin k) :
    posListPrefix w 0 a = [] := by rfl

/-- Step equation of `posListPrefix`. -/
theorem posListPrefix_succ {k : ℕ} (w : List (Fin k)) (i : ℕ) (a : Fin k) :
    posListPrefix w (i + 1) a =
      if w[i]? = some a then posListPrefix w i a ++ [i] else posListPrefix w i a := by rfl

/-- `posList w a` equals `posListPrefix w w.length a`. -/
theorem posList_eq_posListPrefix {k : ℕ} (w : List (Fin k)) (a : Fin k) :
    posList w a = posListPrefix w w.length a := by rfl

/-- At most `i` positions `< i` carry letter `a`. -/
theorem posListPrefix_length_le {k : ℕ} (w : List (Fin k)) (i : ℕ) (a : Fin k) :
    (posListPrefix w i a).length ≤ i := by
  induction i with
  | zero => exact Nat.le_refl 0
  | succ i ih =>
    rw [posListPrefix_succ]
    split_ifs
    · simp only [List.length_append, List.length_singleton]; omega
    · omega

/-- Every letter occurs at most `w.length` times. -/
theorem posList_length_le {k : ℕ} (w : List (Fin k)) (a : Fin k) :
    (posList w a).length ≤ w.length :=
  posListPrefix_length_le w w.length a

/-- Every index in `posListPrefix w i a` is `< i`. -/
theorem posListPrefix_lt {k : ℕ} (w : List (Fin k)) (i : ℕ) (a : Fin k) :
    ∀ x ∈ posListPrefix w i a, x < i := by
  induction i with
  | zero => intro _ h; cases h
  | succ i ih =>
    intro x hx
    rw [posListPrefix_succ] at hx
    split_ifs at hx with h
    · rcases List.mem_append.mp hx with h1 | h2
      · exact Nat.lt_succ_of_lt (ih x h1)
      · rw [List.mem_singleton.mp h2]; exact Nat.lt_succ_self i
    · exact Nat.lt_succ_of_lt (ih x hx)

/-- Every index stored in `posList w a` is strictly less than `w.length`. -/
theorem posList_lt_length {k : ℕ} (w : List (Fin k)) (a : Fin k)
    {t : ℕ} (ht : t < (posList w a).length) : (posList w a)[t] < w.length :=
  posListPrefix_lt w w.length a _ (List.getElem_mem ht)

private theorem posListPrefix_cons_self {k : ℕ} (c : Fin k) (ws : List (Fin k)) (i : ℕ) :
    posListPrefix (c :: ws) (i + 1) c = 0 :: (posListPrefix ws i c).map (· + 1) := by
  induction i with
  | zero => simp [posListPrefix]
  | succ i ih =>
    rw [posListPrefix_succ (c :: ws) (i + 1) c, List.getElem?_cons_succ, ih,
      posListPrefix_succ ws i c]
    split_ifs <;> simp

private theorem posListPrefix_cons_ne {k : ℕ} {c a : Fin k} (hne : a ≠ c) (ws : List (Fin k))
    (i : ℕ) : posListPrefix (c :: ws) (i + 1) a = (posListPrefix ws i a).map (· + 1) := by
  induction i with
  | zero => simp [posListPrefix, hne.symm]
  | succ i ih =>
    rw [posListPrefix_succ (c :: ws) (i + 1) a, List.getElem?_cons_succ, ih,
      posListPrefix_succ ws i a]
    split_ifs <;> simp

private theorem posList_nil {k : ℕ} (a : Fin k) : posList ([] : List (Fin k)) a = [] := rfl

private theorem posList_cons_self {k : ℕ} (c : Fin k) (ws : List (Fin k)) :
    posList (c :: ws) c = 0 :: (posList ws c).map (· + 1) :=
  posListPrefix_cons_self c ws ws.length

private theorem posList_cons_ne {k : ℕ} {c a : Fin k} (hne : a ≠ c) (ws : List (Fin k)) :
    posList (c :: ws) a = (posList ws a).map (· + 1) :=
  posListPrefix_cons_ne hne ws ws.length

/-- Word remaining after deleting the first `hd a` occurrences of each letter `a` from `w`. -/
def dropCounts {k : ℕ} : (Fin k → ℕ) → List (Fin k) → List (Fin k)
  | _, [] => []
  | hd, c :: ws =>
    if hd c = 0 then c :: dropCounts hd ws
    else dropCounts (Function.update hd c (hd c - 1)) ws

/-- Deleting zero occurrences of every letter leaves `w` unchanged. -/
theorem dropCounts_zero {k : ℕ} (w : List (Fin k)) :
    dropCounts (fun _ => 0) w = w := by
  induction w with
  | nil => rfl
  | cons c ws ih => simp [dropCounts, ih]

/-- A letter remains in `dropCounts hd w` iff its queue still has unpopped indices. -/
theorem mem_dropCounts_iff {k : ℕ} (hd : Fin k → ℕ) (w : List (Fin k)) (a : Fin k) :
    a ∈ dropCounts hd w ↔ hd a < (posList w a).length := by
  induction w generalizing hd with
  | nil => simp [dropCounts, posList_nil]
  | cons c ws ih =>
    simp only [dropCounts]
    split_ifs with h0
    · by_cases hac : a = c
      · subst hac
        simp [posList_cons_self, h0]
      · simp only [List.mem_cons, hac, false_or, ih, posList_cons_ne hac, List.length_map]
    · rw [ih]
      by_cases hac : a = c
      · subst hac
        simp only [Function.update_self, posList_cons_self, List.length_cons, List.length_map]
        omega
      · simp only [Function.update_of_ne hac, posList_cons_ne hac, List.length_map]

/-- If every non-translucent letter's queue is exhausted, then all remaining letters in
`dropCounts hd w` are translucent. -/
theorem all_mem_tau_of_empty_queues {k : ℕ} {τ : Set (Fin k)} (hd : Fin k → ℕ)
    (w : List (Fin k)) (h : ∀ a : Fin k, a ∉ τ → (posList w a).length ≤ hd a) :
    ∀ x ∈ dropCounts hd w, x ∈ τ := by
  intro x hx
  by_contra hnt
  have hlt := (mem_dropCounts_iff hd w x).mp hx
  have hle := h x hnt
  omega

/-- If `a₀ ∉ τ` minimizes the front queue index `(posList w a)[hd a]` among all non-translucent
letters with nonempty queues, then `a₀` is the leftmost non-translucent letter of `dropCounts hd w`
and deleting it yields `dropCounts (Function.update hd a₀ (hd a₀ + 1)) w`. -/
theorem firstNonTau_of_minPos {k : ℕ} {τ : Set (Fin k)} (hd : Fin k → ℕ)
    (w : List (Fin k)) {a₀ : Fin k} (ha₀ : a₀ ∉ τ) (hlt : hd a₀ < (posList w a₀).length)
    (hmin : ∀ a : Fin k, a ∉ τ → (ha : hd a < (posList w a).length) →
      (posList w a₀)[hd a₀] ≤ (posList w a)[hd a]) :
    ∃ u v, dropCounts hd w = u ++ a₀ :: v ∧ (∀ x ∈ u, x ∈ τ) ∧
      u ++ v = dropCounts (Function.update hd a₀ (hd a₀ + 1)) w := by
  induction w generalizing hd with
  | nil => simp [posList_nil] at hlt
  | cons c ws ih =>
    by_cases hc0 : hd c = 0
    · by_cases hca : c = a₀
      · subst hca
        refine ⟨[], dropCounts hd ws, (by simp [dropCounts, hc0]), (fun _ h => nomatch h), ?_⟩
        have hupd : Function.update hd c 0 = hd := by
          funext x
          by_cases hx : x = c
          · subst hx; simp [hc0]
          · simp [Function.update_of_ne hx]
        simp [dropCounts, hc0, hupd]
      · have hne : a₀ ≠ c := fun h => hca h.symm
        have hc_tau : c ∈ τ := by
          by_contra hnt
          have hltc : hd c < (posList (c :: ws) c).length := by simp [posList_cons_self, hc0]
          have hle := hmin c hnt hltc
          have h0 : (posList (c :: ws) c)[hd c]'hltc = 0 := by simp [posList_cons_self, hc0]
          have hpos : 0 < (posList (c :: ws) a₀)[hd a₀]'hlt := by
            have h1 : (posList (c :: ws) a₀)[hd a₀]'hlt =
                (posList ws a₀)[hd a₀]'(by simpa [posList_cons_ne hne] using hlt) + 1 := by
              simp [posList_cons_ne hne]
            omega
          omega
        have hlt' : hd a₀ < (posList ws a₀).length := by simpa [posList_cons_ne hne] using hlt
        have hmin' : ∀ a : Fin k, a ∉ τ → (ha : hd a < (posList ws a).length) →
            (posList ws a₀)[hd a₀]'hlt' ≤ (posList ws a)[hd a]'ha := by
          intro a hant ha
          have hac : a ≠ c := fun h => hant (h ▸ hc_tau)
          have ha' : hd a < (posList (c :: ws) a).length := by simpa [posList_cons_ne hac] using ha
          have hle := hmin a hant ha'
          simp only [posList_cons_ne hne, posList_cons_ne hac, List.getElem_map] at hle
          omega
        obtain ⟨u', v', hdrop, hu', huv'⟩ := ih hd hlt' hmin'
        refine ⟨c :: u', v', ?_, ?_, ?_⟩
        · simp [dropCounts, hc0, hdrop]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxu
          · exact hc_tau
          · exact hu' x hxu
        · simp [dropCounts, Function.update_of_ne hca, hc0, huv']
    · set hd' := Function.update hd c (hd c - 1)
      have hlt_shift : ∀ a : Fin k, (ha : hd a < (posList (c :: ws) a).length) →
          ∃ ha' : hd' a < (posList ws a).length,
            (posList (c :: ws) a)[hd a]'ha = (posList ws a)[hd' a]'ha' + 1 := by
        intro a ha
        by_cases hac : a = c
        · subst hac
          have h1 : hd a - 1 < (posList ws a).length := by
            simp only [posList_cons_self, List.length_cons, List.length_map] at ha; omega
          have hhd' : hd' a = hd a - 1 := Function.update_self a (hd a - 1) hd
          refine ⟨by rwa [hhd'], ?_⟩
          obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hc0)
          simp only [posList_cons_self, ht, List.getElem_cons_succ, List.getElem_map, hhd',
            Nat.add_sub_cancel]
        · have hhd' : hd' a = hd a := Function.update_of_ne hac _ _
          have h1 : hd' a < (posList ws a).length := by
            simpa [posList_cons_ne hac, hhd'] using ha
          refine ⟨h1, ?_⟩
          simp [posList_cons_ne hac, hhd']
      obtain ⟨hlt', hval₀⟩ := hlt_shift a₀ hlt
      have hmin' : ∀ a : Fin k, a ∉ τ → (ha' : hd' a < (posList ws a).length) →
          (posList ws a₀)[hd' a₀]'hlt' ≤ (posList ws a)[hd' a]'ha' := by
        intro a hant ha'
        have ha : hd a < (posList (c :: ws) a).length := by
          by_cases hac : a = c
          · subst hac
            simp only [hd', Function.update_self] at ha'
            simp only [posList_cons_self, List.length_cons, List.length_map]
            omega
          · simp only [hd', Function.update_of_ne hac] at ha'
            simpa [posList_cons_ne hac] using ha'
        obtain ⟨ha'', hval⟩ := hlt_shift a ha
        have hle := hmin a hant ha
        omega
      obtain ⟨u, v, hdrop, hu, huv⟩ := ih hd' hlt' hmin'
      have hupd_comm : Function.update hd' a₀ (hd' a₀ + 1) =
          Function.update (Function.update hd a₀ (hd a₀ + 1)) c
            ((Function.update hd a₀ (hd a₀ + 1)) c - 1) := by
        funext x
        by_cases hxa : x = a₀ <;> by_cases hxc : x = c
        · subst hxa; subst hxc
          simp only [hd', Function.update_self]; omega
        · subst hxa
          simp only [hd', Function.update_self, Function.update_of_ne hxc]
        · subst hxc
          simp only [hd', Function.update_self, Function.update_of_ne hxa]
        · simp only [hd', Function.update_of_ne hxa, Function.update_of_ne hxc]
      have hne0 : (Function.update hd a₀ (hd a₀ + 1)) c ≠ 0 := by
        by_cases hca : c = a₀
        · subst hca; simp
        · rw [Function.update_of_ne hca]; exact hc0
      refine ⟨u, v, ?_, hu, ?_⟩
      · simp [dropCounts, hc0, hd', hdrop]
      · simp only [dropCounts, hne0, ↓reduceIte, ← hupd_comm, huv]

end Papers.arxiv_2409_06975

end
