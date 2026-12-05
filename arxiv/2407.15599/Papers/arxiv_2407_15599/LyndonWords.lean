module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Whittington, "Online String
   Attractors", arXiv:2407.15599, https://arxiv.org/abs/2407.15599. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Rotate
public import Papers.arxiv_2407_15599.SpoonFeedingDefs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.TakeDrop

/-!
# Lyndon Words, Necklaces, and De Bruijn Definitions

Foundational definitions and structural lemmas on circular subwords, de Bruijn sequences,
necklaces, and Lyndon words for Section 5.2 of Philip Whittington, *"Online String Attractors"*
(`arXiv:2407.15599`, `main.tex:795-824`).

## Main definitions

* `Papers.arxiv_2407_15599.circularSubword`: cyclic subword of length `k` at offset `i`.
* `Papers.arxiv_2407_15599.IsDeBruijnSeq`: Definition `definition:dB` (`main.tex:795-797`).
* `Papers.arxiv_2407_15599.IsNecklace`, `Papers.arxiv_2407_15599.IsLyndon`: necklaces and
  Lyndon words (`main.tex:802-806`).
* `Papers.arxiv_2407_15599.repeatWord`, `Papers.arxiv_2407_15599.lyndonWordsOfDiv`,
  `Papers.arxiv_2407_15599.lyndonDeBruijn`, `Papers.arxiv_2407_15599.unfoldedDeBruijn`,
  `Papers.arxiv_2407_15599.revUnfoldedDeBruijn`.

## Main results

* `Papers.arxiv_2407_15599.IsLyndon.border_free`: Lyndon words have no nonempty proper border.
* `Papers.arxiv_2407_15599.existsUnique_lyndon_root`: unique primitive Lyndon root bijection.
* `Papers.arxiv_2407_15599.repeatWord_lt_iff_of_isLyndon`: order isomorphism between Lyndon
  words of lengths dividing `k` and their length-`k` repetitions.
* `Papers.arxiv_2407_15599.length_lyndonDeBruijn`: `|L(k, Σ)| = |Σ| ^ k` for `k ≥ 1`.
-/

namespace Papers.arxiv_2407_15599

public section

section BasicDefs

variable {α : Type*}

/-- The cyclic subword of length `k` starting at 0-based position `i` in circular string `S`. -/
@[expose] def circularSubword (S : List α) (i k : ℕ) : List α :=
  if h : 0 < S.length then
    List.ofFn (fun t : Fin k ↦ S[(i + t.1) % S.length]'(Nat.mod_lt _ h))
  else
    []

theorem circularSubword_nil (i k : ℕ) : circularSubword ([] : List α) i k = [] := by
  simp [circularSubword]

theorem circularSubword_length {S : List α} (hS : 0 < S.length) (i k : ℕ) :
    (circularSubword S i k).length = k := by
  simp [circularSubword, hS]

theorem circularSubword_getElem {S : List α} (hS : 0 < S.length) (i k t : ℕ) (ht : t < k) :
    (circularSubword S i k)[t]'(by rw [circularSubword_length hS]; exact ht) =
      S[(i + t) % S.length]'(Nat.mod_lt _ hS) := by
  simp [circularSubword, hS]

/-- **Definition `definition:dB` (`main.tex:795-797`)**: a circular string `S` over `α` is a
de Bruijn sequence of order `k` if every word `w : List α` of length `k` occurs as
`circularSubword S i k` for a unique position `i < S.length`. -/
def IsDeBruijnSeq (k : ℕ) (S : List α) : Prop :=
  ∀ w : List α, w.length = k → ∃! i, i < S.length ∧ circularSubword S i k = w

theorem isDeBruijnSeq_iff {k : ℕ} {S : List α} :
    IsDeBruijnSeq k S ↔
      ∀ w : List α, w.length = k → ∃! i, i < S.length ∧ circularSubword S i k = w :=
  Iff.rfl

/-- A word `w` is a necklace if it is lexicographically minimal among all its circular rotations. -/
def IsNecklace [LinearOrder α] (w : List α) : Prop :=
  ∀ i : ℕ, w ≤ w.rotate i

theorem isNecklace_iff [LinearOrder α] {w : List α} :
    IsNecklace w ↔ ∀ i : ℕ, w ≤ w.rotate i :=
  Iff.rfl

theorem IsNecklace.le_rotate [LinearOrder α] {w : List α} (h : IsNecklace w) (i : ℕ) :
    w ≤ w.rotate i :=
  h i

/-- **Definition (Lyndon words, `main.tex:802-806`)**: a word `w` is Lyndon if it is nonempty and
strictly smaller lexicographically than every proper circular rotation `w.rotate i`
(`0 < i < w.length`). -/
def IsLyndon [LinearOrder α] (w : List α) : Prop :=
  w ≠ [] ∧ ∀ i : ℕ, 0 < i → i < w.length → w < w.rotate i

theorem isLyndon_iff [LinearOrder α] {w : List α} :
    IsLyndon w ↔ w ≠ [] ∧ ∀ i : ℕ, 0 < i → i < w.length → w < w.rotate i :=
  Iff.rfl

theorem IsLyndon.ne_nil [LinearOrder α] {w : List α} (h : IsLyndon w) : w ≠ [] :=
  h.1

theorem IsLyndon.lt_rotate [LinearOrder α] {w : List α} (h : IsLyndon w) {i : ℕ}
    (hi1 : 0 < i) (hi2 : i < w.length) : w < w.rotate i :=
  h.2 i hi1 hi2

theorem isLyndon_singleton [LinearOrder α] (a : α) : IsLyndon [a] :=
  ⟨by simp, fun _ h1 h2 ↦ by simp at h2; omega⟩

/-- `m`-fold concatenation `v^m` of a word `v`. -/
@[expose] def repeatWord (v : List α) (m : ℕ) : List α :=
  (List.replicate m v).flatten

theorem repeatWord_length (v : List α) (m : ℕ) :
    (repeatWord v m).length = m * v.length := by
  simp [repeatWord]

theorem repeatWord_zero (v : List α) : repeatWord v 0 = [] := rfl

theorem repeatWord_succ (v : List α) (m : ℕ) :
    repeatWord v (m + 1) = v ++ repeatWord v m := by
  simp [repeatWord, List.replicate_succ]

theorem repeatWord_one (v : List α) : repeatWord v 1 = v := by
  simp [repeatWord]

theorem repeatWord_singleton (a : α) (m : ℕ) : repeatWord [a] m = List.replicate m a := by
  simp [repeatWord, List.flatten_replicate_singleton]

theorem repeatWord_getElem {v : List α} (hv : 0 < v.length) (m t : ℕ)
    (ht : t < (repeatWord v m).length) :
    (repeatWord v m)[t] = v[t % v.length]'(Nat.mod_lt _ hv) := by
  induction m generalizing t with
  | zero => simp [repeatWord] at ht
  | succ m ih =>
    have hlt : t < v.length + (repeatWord v m).length := by
      simpa [repeatWord_succ, List.length_append] using ht
    by_cases htv : t < v.length
    · have hmod : t % v.length = t := Nat.mod_eq_of_lt htv
      simp only [repeatWord_succ, List.getElem_append_left htv, hmod]
    · have hge : v.length ≤ t := by omega
      have hsub : t - v.length < (repeatWord v m).length := by omega
      have hmod : (t - v.length) % v.length = t % v.length := by
        have h1 : t = (t - v.length) + v.length := by omega
        conv_rhs => rw [h1, Nat.add_mod_right]
      simp only [repeatWord_succ, List.getElem_append_right hge]
      rw [ih (t - v.length) hsub]
      simp only [hmod]

theorem repeatWord_rotate (v : List α) (m r : ℕ) :
    (repeatWord v m).rotate r = repeatWord (v.rotate r) m := by
  rcases Nat.eq_zero_or_pos v.length with hv0 | hv
  · have hvnil : v = [] := List.eq_nil_of_length_eq_zero hv0
    subst hvnil
    simp [repeatWord]
  · refine List.ext_getElem (by simp [repeatWord_length]) fun t ht1 ht2 ↦ ?_
    rw [List.getElem_rotate, repeatWord_getElem hv,
      repeatWord_getElem (by rw [List.length_rotate]; exact hv), List.getElem_rotate]
    have hlen : (repeatWord v m).length = m * v.length := repeatWord_length v m
    have hmod1 : (t + r) % (repeatWord v m).length % v.length = (t + r) % v.length := by
      rw [hlen]
      exact Nat.mod_mod_of_dvd (t + r) (dvd_mul_left v.length m)
    have hmod2 : (t % v.length + r) % v.length = (t + r) % v.length := Nat.mod_add_mod _ _ _
    simp only [List.length_rotate, hmod1, hmod2]

/-- Boolean decision procedure for `IsLyndon`. -/
@[expose] def isLyndonBool [LinearOrder α] (w : List α) : Bool :=
  decide (w ≠ [] ∧ ∀ i ∈ List.range w.length, 0 < i → w < w.rotate i)

theorem isLyndonBool_eq_true_iff [LinearOrder α] {w : List α} :
    isLyndonBool w = true ↔ IsLyndon w := by
  simp only [isLyndonBool, decide_eq_true_eq, List.mem_range, isLyndon_iff]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun i hi1 hi2 ↦ h i hi2 hi1⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, fun i hi2 hi1 ↦ h i hi1 hi2⟩⟩

/-- Finite set of all Lyndon words over `α` whose lengths divide `k`. -/
@[expose] def lyndonWordsOfDivSet (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) :
    Finset (List α) :=
  (((List.range (k + 1)).filter (fun d ↦ 0 < d ∧ d ∣ k)).flatMap
    (fun d ↦ (allWordsOfLen α d).filter isLyndonBool)).toFinset

/-- All Lyndon words over `α` of lengths dividing `k`, in strictly increasing lexicographic
order (`main.tex:808-810`). -/
@[expose] def lyndonWordsOfDiv (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) : List (List α) :=
  (lyndonWordsOfDivSet α k).sort (· ≤ ·)

/-- The Lyndon-generated circular de Bruijn sequence `L(k, Σ)` (`main.tex:808-813`). -/
@[expose] def lyndonDeBruijn (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) : List α :=
  (lyndonWordsOfDiv α k).flatten

theorem lyndonDeBruijn_eq_flatten (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) :
    lyndonDeBruijn α k = (lyndonWordsOfDiv α k).flatten :=
  rfl

/-- Unfolded Lyndon de Bruijn sequence `dB(k, Σ)` (`main.tex:813`), appending the first `k - 1`
cyclic characters of `L(k, Σ)` to `L(k, Σ)`. -/
@[expose] def unfoldedDeBruijn (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) : List α :=
  let S := lyndonDeBruijn α k
  S ++ circularSubword S 0 (k - 1)

theorem unfoldedDeBruijn_eq_append (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) :
    unfoldedDeBruijn α k =
      lyndonDeBruijn α k ++ circularSubword (lyndonDeBruijn α k) 0 (k - 1) :=
  rfl

/-- Reverse-unfolded Lyndon de Bruijn sequence `dB'(k, Σ)` (`main.tex:845, 857`), prepending the
last `k - 1` cyclic characters of `L(k, Σ)` to `L(k, Σ)`. -/
@[expose] def revUnfoldedDeBruijn (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) : List α :=
  let S := lyndonDeBruijn α k
  circularSubword S ((S.length * k - (k - 1)) % S.length) (k - 1) ++ S

theorem revUnfoldedDeBruijn_eq_append (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) :
    revUnfoldedDeBruijn α k =
      circularSubword (lyndonDeBruijn α k)
        (((lyndonDeBruijn α k).length * k - (k - 1)) % (lyndonDeBruijn α k).length) (k - 1) ++
        lyndonDeBruijn α k :=
  rfl

theorem mem_lyndonWordsOfDiv [Fintype α] [LinearOrder α] {k : ℕ} (hk : 1 ≤ k) {v : List α} :
    v ∈ lyndonWordsOfDiv α k ↔ IsLyndon v ∧ v.length ∣ k := by
  simp only [lyndonWordsOfDiv, Finset.mem_sort, lyndonWordsOfDivSet, List.mem_toFinset,
    List.mem_flatMap, List.mem_filter, List.mem_range, mem_allWordsOfLen,
    isLyndonBool_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨d, ⟨_, _, hdk⟩, hlen, hlyn⟩
    exact ⟨hlyn, hlen ▸ hdk⟩
  · rintro ⟨hlyn, hdvd⟩
    have hpos : 0 < v.length := List.length_pos_of_ne_nil hlyn.1
    have hle : v.length ≤ k := Nat.le_of_dvd (by omega) hdvd
    exact ⟨v.length, ⟨by omega, hpos, hdvd⟩, rfl, hlyn⟩

theorem nodup_lyndonWordsOfDiv [Fintype α] [LinearOrder α] (k : ℕ) :
    (lyndonWordsOfDiv α k).Nodup :=
  Finset.sort_nodup _ _

theorem pairwise_lt_lyndonWordsOfDiv [Fintype α] [LinearOrder α] (k : ℕ) :
    (lyndonWordsOfDiv α k).Pairwise (· < ·) := by
  have hle : (lyndonWordsOfDiv α k).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hne : (lyndonWordsOfDiv α k).Pairwise (· ≠ ·) :=
    List.nodup_iff_pairwise_ne.mp (nodup_lyndonWordsOfDiv k)
  exact (hle.and hne).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

end BasicDefs

section LexHelpers

variable {α : Type*} [LinearOrder α]

theorem list_lt_append_left_iff (s : List α) {x y : List α} :
    s ++ x < s ++ y ↔ x < y := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.cons_append]
    exact Iff.trans List.lex_cons_iff ih

private theorem list_le_append_left_iff (s : List α) {x y : List α} :
    s ++ x ≤ s ++ y ↔ x ≤ y := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, list_lt_append_left_iff, List.append_cancel_left_eq]

theorem list_lt_of_getElem_lt {x y : List α} {j : ℕ}
    (hx : j < x.length) (hy : j < y.length)
    (heq : ∀ t (ht : t < j), x[t]'(by omega) = y[t]'(by omega))
    (hlt : x[j] < y[j]) : x < y := by
  induction j generalizing x y with
  | zero =>
    cases x with
    | nil => simp at hx
    | cons a xs =>
      cases y with
      | nil => simp at hy
      | cons b ys => exact List.Lex.rel hlt
  | succ j ih =>
    cases x with
    | nil => simp at hx
    | cons a xs =>
      cases y with
      | nil => simp at hy
      | cons b ys =>
        have hab : a = b := heq 0 (by omega)
        subst hab
        refine List.Lex.cons (ih (by simpa using hx) (by simpa using hy) ?_ (by simpa using hlt))
        intro t ht
        exact heq (t + 1) (by omega)

theorem exists_diff_of_lt_of_length_eq {x y : List α}
    (hlen : x.length = y.length) (h : x < y) :
    ∃ (j : ℕ) (hx : j < x.length) (hy : j < y.length),
      (∀ t (ht : t < j), x[t]'(by omega) = y[t]'(by omega)) ∧ x[j] < y[j] := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact absurd h (lt_irrefl _)
    | cons _ _ => simp at hlen
  | cons a xs ih =>
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      cases h with
      | rel hab => exact ⟨0, by simp, by simp, fun t ht ↦ by omega, hab⟩
      | cons htail =>
        obtain ⟨j, hx, hy, heq, hlt⟩ := ih (by simpa using hlen) htail
        refine ⟨j + 1, by simpa using hx, by simpa using hy, ?_, by simpa using hlt⟩
        intro t ht
        cases t with
        | zero => rfl
        | succ t => exact heq t (by omega)

theorem list_lt_of_prefix_lt {x y u v : List α}
    (hlen : x.length = y.length) (h : x < y) : x ++ u < y ++ v := by
  obtain ⟨j, hx, hy, heq, hlt⟩ := exists_diff_of_lt_of_length_eq hlen h
  refine list_lt_of_getElem_lt (j := j) (by simp; omega) (by simp; omega) ?_ ?_
  · intro t ht
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    exact heq t ht
  · rw [List.getElem_append_left hx, List.getElem_append_left hy]
    exact hlt

theorem list_le_of_prefix_le {x y u v : List α}
    (hlen : x.length = y.length) (h : x ≤ y) (huv : u ≤ v) : x ++ u ≤ y ++ v := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact (list_le_append_left_iff x).mpr huv
  · exact (list_lt_of_prefix_lt hlen hlt).le

theorem list_take_le_of_le {x y : List α} (h : x ≤ y) (m : ℕ) :
    x.take m ≤ y.take m := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    cases x with
    | nil =>
      cases y with
      | nil => simp
      | cons _ _ => exact le_of_lt (show [] < _ from List.Lex.nil)
    | cons a xs =>
      cases y with
      | nil => exact absurd h (not_le_of_gt List.Lex.nil)
      | cons b ys =>
        rcases eq_or_lt_of_le h with hEq | hlt
        · rw [hEq]
        · cases hlt with
          | rel hab =>
            simp only [List.take_succ_cons]
            exact le_of_lt (show a :: xs.take m < b :: ys.take m from List.Lex.rel hab)
          | cons htail =>
            simp only [List.take_succ_cons]
            exact List.cons_le_cons a (ih (le_of_lt (show xs < ys from htail)))

theorem list_lt_of_take_lt {x y : List α} {m : ℕ}
    (h : x.take m < y.take m) : x < y := by
  by_contra hge
  push Not at hge
  exact not_lt_of_ge (list_take_le_of_le hge m) h

theorem repeatWord_lt_repeatWord {x y : List α} {m : ℕ} (hm : 1 ≤ m)
    (hlen : x.length = y.length) (h : x < y) : repeatWord x m < repeatWord y m := by
  cases m with
  | zero => omega
  | succ m =>
    rw [repeatWord_succ, repeatWord_succ]
    exact list_lt_of_prefix_lt hlen h

theorem repeatWord_le_repeatWord {x y : List α} (m : ℕ)
    (hlen : x.length = y.length) (h : x ≤ y) : repeatWord x m ≤ repeatWord y m := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · cases m with
    | zero => simp [repeatWord]
    | succ m => exact (repeatWord_lt_repeatWord (by omega) hlen hlt).le

theorem list_lt_of_proper_prefix {x y : List α} (hpre : x <+: y)
    (hlen : x.length < y.length) : x < y := by
  obtain ⟨t, rfl⟩ := hpre
  cases t with
  | nil => simp at hlen
  | cons a ts =>
    simpa [List.append_nil] using
      (list_lt_append_left_iff x).mpr (show ([] : List α) < a :: ts from .nil)

theorem list_lt_of_lt_not_prefix {x y : List α} (hlt : x < y) (hnp : ¬ (x <+: y))
    (u v : List α) : x ++ u < y ++ v := by
  induction x generalizing y with
  | nil => exact (hnp List.nil_prefix).elim
  | cons a xs ih =>
    cases y with
    | nil => exact absurd hlt (by intro h; cases h)
    | cons b ys =>
      cases hlt with
      | rel hab => exact List.Lex.rel hab
      | cons htail =>
        have hnp' : ¬ (xs <+: ys) := fun h ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        exact List.Lex.cons (ih htail hnp')

end LexHelpers

section LyndonStructure

variable {α : Type*} [LinearOrder α]

/-- Every Lyndon word is border-free: it cannot have a nonempty proper prefix that is also a
suffix. -/
theorem IsLyndon.border_free {w p t u : List α} (hw : IsLyndon w)
    (hp0 : 0 < p.length) (hplt : p.length < w.length)
    (h1 : w = p ++ t) (h2 : w = u ++ p) : False := by
  have htlen : t.length = u.length := by
    have := congrArg List.length (h1.symm.trans h2)
    simp only [List.length_append] at this
    omega
  have hrot1 : w < t ++ p := by
    have h := hw.2 p.length hp0 hplt
    conv_rhs at h => rw [h1, List.rotate_append_length_eq]
    exact h
  have hut : u < t := by
    by_contra hge
    push Not at hge
    have hle : t ++ p ≤ u ++ p := list_le_of_prefix_le htlen hge le_rfl
    rw [← h2] at hle
    exact not_lt_of_ge hle hrot1
  have hpu : p ++ u < w := by
    rw [h1]
    exact (list_lt_append_left_iff p).mpr hut
  have hu0 : 0 < u.length := by
    have := congrArg List.length h2
    simp only [List.length_append] at this
    omega
  have hult : u.length < w.length := by
    have := congrArg List.length h2
    simp only [List.length_append] at this
    omega
  have hrot2 : w < p ++ u := by
    have h := hw.2 u.length hu0 hult
    conv_rhs at h => rw [h2, List.rotate_append_length_eq]
    exact h
  exact lt_asymm hpu hrot2

/-- If `v` is Lyndon, then `v^m` is a necklace. -/
theorem IsLyndon.repeatWord_isNecklace {v : List α} (hv : IsLyndon v) (m : ℕ) :
    IsNecklace (repeatWord v m) := by
  intro r
  rw [repeatWord_rotate, ← List.rotate_mod]
  rcases Nat.eq_zero_or_pos (r % v.length) with h0 | hpos
  · rw [h0, List.rotate_zero]
  · have hlt : r % v.length < v.length := Nat.mod_lt _ (List.length_pos_of_ne_nil hv.1)
    exact repeatWord_le_repeatWord m (by simp) (hv.2 _ hpos hlt).le

theorem IsLyndon.repeatWord_rotate_eq_iff {v : List α} (hv : IsLyndon v) {m : ℕ} (hm : 1 ≤ m)
    (r : ℕ) : (repeatWord v m).rotate r = repeatWord v m ↔ v.length ∣ r := by
  rw [repeatWord_rotate, ← List.rotate_mod]
  constructor
  · intro h
    by_contra hndvd
    have hpos : 0 < r % v.length := Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hlt : r % v.length < v.length := Nat.mod_lt _ (List.length_pos_of_ne_nil hv.1)
    have hstrict := repeatWord_lt_repeatWord hm (by simp) (hv.2 _ hpos hlt)
    exact (ne_of_lt hstrict) h.symm
  · intro hdvd
    rw [Nat.mod_eq_zero_of_dvd hdvd, List.rotate_zero]

omit [LinearOrder α] in
private theorem rotate_mul_eq_self {w : List α} {d : ℕ} (hd : w.rotate d = w) (q : ℕ) :
    w.rotate (d * q) = w := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, hd]

/-- **Primitive Lyndon root bijection**: every nonempty word `w` of length `k ≥ 1` has a unique
representation `w = (repeatWord v (k / v.length)).rotate j` with `IsLyndon v`, `v.length ∣ k`,
and `j < v.length`. -/
theorem existsUnique_lyndon_root {w : List α} (hw : 1 ≤ w.length) :
    ∃! p : List α × ℕ,
      IsLyndon p.1 ∧ p.1.length ∣ w.length ∧ p.2 < p.1.length ∧
        w = (repeatWord p.1 (w.length / p.1.length)).rotate p.2 := by
  set k := w.length
  let rots : Finset (List α) := (Finset.range k).image (fun r ↦ w.rotate r)
  have hrots_ne : rots.Nonempty :=
    ⟨w.rotate 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hw, rfl⟩⟩
  let m := rots.min' hrots_ne
  have hm_mem : m ∈ rots := Finset.min'_mem rots hrots_ne
  obtain ⟨r₀, hr₀, hm_eq⟩ := Finset.mem_image.mp hm_mem
  have hr₀_lt : r₀ < k := Finset.mem_range.mp hr₀
  have hm_len : m.length = k := by rw [← hm_eq, List.length_rotate]
  have hm_neck : IsNecklace m := by
    intro s
    have hmem : m.rotate s ∈ rots := by
      rw [← hm_eq, List.rotate_rotate, ← List.rotate_mod]
      exact Finset.mem_image.mpr ⟨(r₀ + s) % k, Finset.mem_range.mpr (Nat.mod_lt _ hw), rfl⟩
    exact Finset.min'_le rots _ hmem
  have hex_per : ∃ p, 0 < p ∧ m.rotate p = m :=
    ⟨k, hw, by rw [← hm_len, List.rotate_length]⟩
  classical
  let d := Nat.find hex_per
  have hd_spec : 0 < d ∧ m.rotate d = m := Nat.find_spec hex_per
  have hd_pos : 0 < d := hd_spec.1
  have hd_rot : m.rotate d = m := hd_spec.2
  have hd_dvd : d ∣ k := by
    by_contra hndvd
    set rem := k % d
    have hrem_pos : 0 < rem := Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hrem_lt : rem < d := Nat.mod_lt _ hd_pos
    have hrot_rem : m.rotate rem = m := by
      have h1 : m.rotate (d * (k / d) + rem) = m := by
        rw [Nat.div_add_mod, ← hm_len, List.rotate_length]
      rw [← List.rotate_rotate, rotate_mul_eq_self hd_rot] at h1
      exact h1
    exact Nat.find_min hex_per hrem_lt ⟨hrem_pos, hrot_rem⟩
  have hd_le : d ≤ k := Nat.le_of_dvd hw hd_dvd
  let v := m.take d
  have hv_len : v.length = d := by simp [v, hm_len, hd_le]
  have hm_rep : m = repeatWord v (k / d) := by
    have hlen_rep : (repeatWord v (k / d)).length = k := by
      rw [repeatWord_length, hv_len, Nat.div_mul_cancel hd_dvd]
    refine List.ext_getElem (by omega) fun t ht1 ht2 ↦ ?_
    rw [repeatWord_getElem (by omega : 0 < v.length)]
    have hmod_lt : t % d < d := Nat.mod_lt _ hd_pos
    have htake : v[t % v.length]'(Nat.mod_lt _ (by omega)) = m[t % d]'(by omega) := by
      simp only [hv_len, v, List.getElem_take]
    rw [htake]
    have hrot_q : m.rotate (d * (t / d)) = m := rotate_mul_eq_self hd_rot (t / d)
    have hget := congrArg (fun l : List α ↦ l[t % d]?) hrot_q
    rw [List.getElem?_rotate (by omega : t % d < m.length)] at hget
    have hsum : (t % d + d * (t / d)) % m.length = t := by
      rw [Nat.add_comm, Nat.div_add_mod, Nat.mod_eq_of_lt ht1]
    rw [hsum, List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem (by omega)] at hget
    exact Option.some.inj hget
  have hv_lyn : IsLyndon v := by
    refine ⟨List.ne_nil_of_length_pos (by omega), fun i hi1 hi2 ↦ ?_⟩
    have hi_lt : i < d := by omega
    have hne_rot : m.rotate i ≠ m := fun h ↦ Nat.find_min hex_per hi_lt ⟨hi1, h⟩
    have hlt_rot : m < m.rotate i := lt_of_le_of_ne (hm_neck i) hne_rot.symm
    rw [hm_rep, repeatWord_rotate] at hlt_rot
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (repeatWord_le_repeatWord (k / d) (by simp) hge) hlt_rot
  have hw_eq : w = (repeatWord v (k / v.length)).rotate ((k - r₀) % d) := by
    rw [show k / v.length = k / d by rw [hv_len], ← hm_rep, ← hm_eq, List.rotate_rotate]
    have hdiv : r₀ + (k - r₀) = (r₀ + (k - r₀) % d) + d * ((k - r₀) / d) := by
      have := Nat.div_add_mod (k - r₀) d; omega
    have hrot_d : (w.rotate (r₀ + (k - r₀) % d)).rotate (d * ((k - r₀) / d)) =
        w.rotate (r₀ + (k - r₀) % d) := by
      rw [List.rotate_rotate, Nat.add_right_comm, ← List.rotate_rotate, ← List.rotate_rotate,
        hm_eq, rotate_mul_eq_self hd_rot, ← hm_eq, List.rotate_rotate]
    rw [← hrot_d, List.rotate_rotate, ← hdiv, Nat.add_sub_of_le hr₀_lt.le, List.rotate_length]
  refine ⟨(v, (k - r₀) % d), ⟨hv_lyn, hv_len ▸ hd_dvd, by rw [hv_len]; exact Nat.mod_lt _ hd_pos,
    hw_eq⟩, ?_⟩
  -- Uniqueness: any `(v', j')` has `repeatWord v' (k / |v'|)` equal to `m`.
  rintro ⟨v', j'⟩ ⟨hv'_lyn, hdvd', hj'_lt, hw'⟩
  dsimp only at hv'_lyn hdvd' hj'_lt hw'
  set m' := repeatWord v' (k / v'.length)
  have hv'_pos : 0 < v'.length := List.length_pos_of_ne_nil hv'_lyn.1
  have hq'_pos : 1 ≤ k / v'.length := Nat.div_pos (Nat.le_of_dvd hw hdvd') hv'_pos
  have hm'_len : m'.length = k := by
    rw [repeatWord_length, Nat.div_mul_cancel hdvd']
  have hm'_rot_k : m'.rotate k = m' := by rw [← hm'_len, List.rotate_length]
  have hm'_neck : IsNecklace m' := hv'_lyn.repeatWord_isNecklace (k / v'.length)
  have hm'_eq_m : m' = m := by
    have hm'_le : m' ≤ m := by
      rw [← hm_eq, hw', List.rotate_rotate]
      exact hm'_neck _
    have hm_le : m ≤ m' := by
      have hrot_back : w.rotate (k - j' % k) = m' := by
        rw [hw', List.rotate_rotate, ← List.rotate_mod, hm'_len]
        have hmod : (j' + (k - j' % k)) % k = 0 := by
          rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.mod_lt _ hw).le, Nat.mod_self]
        rw [hmod, List.rotate_zero]
      have hmem : m' ∈ rots := by
        rw [← hrot_back, ← List.rotate_mod]
        exact Finset.mem_image.mpr ⟨(k - j' % k) % k, Finset.mem_range.mpr (Nat.mod_lt _ hw), rfl⟩
      exact Finset.min'_le rots _ hmem
    exact le_antisymm hm'_le hm_le
  have hv'_len_eq : v'.length = d := by
    have h1 : d ∣ v'.length := by
      have hrot : m.rotate v'.length = m := by
        rw [← hm'_eq_m]
        exact (hv'_lyn.repeatWord_rotate_eq_iff hq'_pos v'.length).mpr dvd_rfl
      by_contra hndvd
      have hrem_pos : 0 < v'.length % d :=
        Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
      have hrem_lt : v'.length % d < d := Nat.mod_lt _ hd_pos
      have hrot_rem : m.rotate (v'.length % d) = m := by
        have hdiv : m.rotate (d * (v'.length / d) + v'.length % d) = m := by
          rw [Nat.div_add_mod]; exact hrot
        rw [← List.rotate_rotate, rotate_mul_eq_self hd_rot] at hdiv
        exact hdiv
      exact Nat.find_min hex_per hrem_lt ⟨hrem_pos, hrot_rem⟩
    have h2 : v'.length ∣ d := by
      rw [← hv'_lyn.repeatWord_rotate_eq_iff hq'_pos d]
      change m'.rotate d = m'
      rw [hm'_eq_m]
      exact hd_rot
    exact Nat.dvd_antisymm h2 h1
  have hv'_eq : v' = v := by
    have htake : m'.take v'.length = v' := by
      change (repeatWord v' (k / v'.length)).take v'.length = v'
      rw [show k / v'.length = (k / v'.length - 1) + 1 by omega, repeatWord_succ, List.take_left]
    rw [← htake, hm'_eq_m, hv'_len_eq]
  have hj'_eq : j' = (k - r₀) % d := by
    have hrot_eq : m'.rotate j' = m'.rotate ((k - r₀) % d) := by
      rw [← hw', hw_eq, hm'_eq_m, hm_rep, hv_len]
    have hj_lt : j' < d := hv'_len_eq ▸ hj'_lt
    have hr_lt : (k - r₀) % d < d := Nat.mod_lt _ hd_pos
    rcases lt_trichotomy j' ((k - r₀) % d) with hlt | heq | hgt
    · exfalso
      have hdiff : m'.rotate ((k - r₀) % d - j') = m' := by
        have := congrArg (fun l : List α ↦ l.rotate (k - j')) hrot_eq
        simp only [List.rotate_rotate] at this
        have h1 : m'.rotate (j' + (k - j')) = m' := by
          rw [Nat.add_sub_of_le (by omega), hm'_rot_k]
        rw [h1] at this
        have h2 : (k - r₀) % d + (k - j') = k + ((k - r₀) % d - j') := by omega
        rw [h2, ← List.rotate_rotate, hm'_rot_k] at this
        exact this.symm
      have hdvd := (hv'_lyn.repeatWord_rotate_eq_iff hq'_pos _).mp hdiff
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · exact heq
    · exfalso
      have hdiff : m'.rotate (j' - (k - r₀) % d) = m' := by
        have := congrArg (fun l : List α ↦ l.rotate (k - (k - r₀) % d)) hrot_eq
        simp only [List.rotate_rotate] at this
        have h1 : m'.rotate ((k - r₀) % d + (k - (k - r₀) % d)) = m' := by
          rw [Nat.add_sub_of_le (by omega), hm'_rot_k]
        rw [h1] at this
        have h2 : j' + (k - (k - r₀) % d) = k + (j' - (k - r₀) % d) := by omega
        rw [h2, ← List.rotate_rotate, hm'_rot_k] at this
        exact this
      have hdvd := (hv'_lyn.repeatWord_rotate_eq_iff hq'_pos _).mp hdiff
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  exact Prod.ext hv'_eq hj'_eq

/-- Order isomorphism between Lyndon words of lengths dividing `k` and their length-`k`
repetitions. -/
theorem repeatWord_lt_iff_of_isLyndon {k : ℕ} (hk : 1 ≤ k) {v₁ v₂ : List α}
    (hv₁ : IsLyndon v₁) (hd₁ : v₁.length ∣ k) (hv₂ : IsLyndon v₂) (hd₂ : v₂.length ∣ k) :
    repeatWord v₁ (k / v₁.length) < repeatWord v₂ (k / v₂.length) ↔ v₁ < v₂ := by
  have hfwd : ∀ {x y : List α}, IsLyndon x → x.length ∣ k → IsLyndon y → y.length ∣ k →
      x < y → repeatWord x (k / x.length) < repeatWord y (k / y.length) := by
    intro x y hx hdx hy hdy hxy
    have hx_pos : 0 < x.length := List.length_pos_of_ne_nil hx.1
    have hy_pos : 0 < y.length := List.length_pos_of_ne_nil hy.1
    have hqx : 1 ≤ k / x.length := Nat.div_pos (Nat.le_of_dvd hk hdx) hx_pos
    have hqy : 1 ≤ k / y.length := Nat.div_pos (Nat.le_of_dvd hk hdy) hy_pos
    have hx_rep : repeatWord x (k / x.length) = x ++ repeatWord x (k / x.length - 1) := by
      conv_lhs => rw [show k / x.length = (k / x.length - 1) + 1 by omega, repeatWord_succ]
    have hy_rep : repeatWord y (k / y.length) = y ++ repeatWord y (k / y.length - 1) := by
      conv_lhs => rw [show k / y.length = (k / y.length - 1) + 1 by omega, repeatWord_succ]
    by_cases hpre : x <+: y
    · set X := repeatWord x (k / x.length)
      set Y := repeatWord y (k / y.length)
      have hX_len : X.length = k := by
        rw [repeatWord_length, Nat.div_mul_cancel hdx]
      have hY_len : Y.length = k := by
        rw [repeatWord_length, Nat.div_mul_cancel hdy]
      have hy_le_k : y.length ≤ k := Nat.le_of_dvd hk hdy
      have hx_lt_y : x.length < y.length := by
        obtain ⟨t, ht⟩ := hpre
        cases t with
        | nil => simp only [List.append_nil] at ht; exact absurd hxy (by rw [ht]; exact lt_irrefl _)
        | cons _ _ => rw [← ht]; simp
      have hnot_pre : ∃ j, ∃ hj : j < y.length,
          X[j]'(by rw [hX_len]; omega) ≠ y[j]'hj := by
        by_contra hall
        push Not at hall
        have hdrop_eq : y.drop x.length = y.take (y.length - x.length) := by
          refine List.ext_getElem (by simp) fun t ht1 ht2 ↦ ?_
          rw [List.getElem_drop, List.getElem_take]
          have h1 := hall (x.length + t) (by simp at ht1; omega)
          have h2 := hall t (by simp at ht1; omega)
          rw [← h1, ← h2, repeatWord_getElem hx_pos, repeatWord_getElem hx_pos]
          simp [Nat.add_mod_left]
        have h1 : y = y.take (y.length - x.length) ++ y.drop (y.length - x.length) :=
          (List.take_append_drop _ _).symm
        have h2 : y = y.take x.length ++ y.take (y.length - x.length) := by
          rw [← hdrop_eq, List.take_append_drop]
        exact hy.border_free (by simp; omega) (by simp; omega) h1 h2
      classical
      let j := Nat.find hnot_pre
      have hj_spec := Nat.find_spec hnot_pre
      obtain ⟨hj_lt, hj_ne⟩ := hj_spec
      have hj_min : ∀ t (ht : t < j), X[t]'(by rw [hX_len]; omega) = y[t]'(by omega) := by
        intro t ht
        by_contra hne
        exact Nat.find_min hnot_pre ht ⟨by omega, hne⟩
      have hj_ge : x.length ≤ j := by
        by_contra hlt
        obtain ⟨u, hu⟩ := hpre
        have h1 : X[j]'(by rw [hX_len]; omega) = x[j]'(by omega) := by
          rw [repeatWord_getElem hx_pos]
          simp [Nat.mod_eq_of_lt (by omega : j < x.length)]
        have h2 : y[j]'(by omega) = x[j]'(by omega) := by
          subst hu; rw [List.getElem_append_left (by omega)]
        exact hj_ne (h1.trans h2.symm)
      set q := j / x.length
      set r := j % x.length
      have hq_pos : 0 < q := Nat.div_pos hj_ge hx_pos
      have hqd_pos : 0 < q * x.length := Nat.mul_pos hq_pos hx_pos
      have hqd_add_r : r + q * x.length = j := by
        rw [Nat.add_comm, Nat.mul_comm]; exact Nat.div_add_mod j x.length
      have hqd_le : q * x.length ≤ j := by omega
      have hrot_lt : y < y.rotate (q * x.length) := hy.2 (q * x.length) hqd_pos (by omega)
      have hmatch_r : ∀ t (ht : t < r),
          y[t]'(by omega) = (y.rotate (q * x.length))[t]'(by simp; omega) := by
        intro t ht
        rw [List.getElem_rotate]
        have hqt_lt : q * x.length + t < j := by omega
        have hmod_lt : (t + q * x.length) % y.length = q * x.length + t := by
          rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod_lt]
        rw [← hj_min (q * x.length + t) hqt_lt, ← hj_min t (by omega)]
        rw [repeatWord_getElem hx_pos, repeatWord_getElem hx_pos]
        simp [Nat.mul_comm q x.length]
      have hX_at_j : X[j]'(by rw [hX_len]; omega) = y[r]'(by omega) := by
        rw [← hj_min r (by omega), repeatWord_getElem hx_pos, repeatWord_getElem hx_pos]
        simp [r]
      have hrot_at_r : (y.rotate (q * x.length))[r]'(by simp; omega) = y[j]'(by omega) := by
        rw [List.getElem_rotate]
        have hsum : (r + q * x.length) % y.length = j := by
          rw [hqd_add_r, Nat.mod_eq_of_lt hj_lt]
        simp only [hsum]
      have hX_lt_y : X[j]'(by rw [hX_len]; omega) < y[j]'(by omega) := by
        rcases lt_or_gt_of_ne hj_ne with h | h
        · exact h
        · exfalso
          have hrev : y.rotate (q * x.length) < y :=
            list_lt_of_getElem_lt (j := r) (by simp; omega) (by omega)
              (fun t ht ↦ (hmatch_r t ht).symm) (by rw [hrot_at_r, ← hX_at_j]; exact h)
          exact lt_asymm hrot_lt hrev
      refine list_lt_of_getElem_lt (j := j) (by rw [hX_len]; omega) (by rw [hY_len]; omega) ?_ ?_
      · intro t ht
        rw [hj_min t ht, repeatWord_getElem hy_pos]
        simp [Nat.mod_eq_of_lt (by omega : t < y.length)]
      · have hYj : Y[j]'(by rw [hY_len]; omega) = y[j]'hj_lt := by
          dsimp only [Y]
          rw [repeatWord_getElem hy_pos]
          simp only [Nat.mod_eq_of_lt (show j < y.length from hj_lt)]
        rw [hYj]
        exact hX_lt_y
    · rw [hx_rep, hy_rep]
      exact list_lt_of_lt_not_prefix hxy hpre _ _
  refine ⟨fun h ↦ ?_, hfwd hv₁ hd₁ hv₂ hd₂⟩
  rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · exact hlt
  · exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (hfwd hv₂ hd₂ hv₁ hd₁ hgt)).elim

/-- **Length of `L(k, Σ)`**: `|L(k, Σ)| = |Σ| ^ k` for every `k ≥ 1`. -/
theorem length_lyndonDeBruijn [Fintype α] {k : ℕ} (hk : 1 ≤ k) :
    (lyndonDeBruijn α k).length = Fintype.card α ^ k := by
  classical
  let S : Finset (List α) := lyndonWordsOfDivSet α k
  let D : Finset ((v : List α) × Fin v.length) :=
    S.sigma (fun v ↦ (Finset.univ : Finset (Fin v.length)))
  let W : Finset (List α) := (allWordsOfLen α k).toFinset
  have hcard_W : W.card = Fintype.card α ^ k := by
    rw [List.toFinset_card_of_nodup (nodup_allWordsOfLen k), length_allWordsOfLen]
  have hcard_D : D.card = (lyndonDeBruijn α k).length := by
    rw [Finset.card_sigma]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [lyndonDeBruijn, List.length_flatten]
    have hto : (lyndonWordsOfDiv α k).toFinset = S := by
      ext v; simp [lyndonWordsOfDiv, S]
    rw [← hto, List.sum_toFinset _ (nodup_lyndonWordsOfDiv k)]
  rw [← hcard_D, ← hcard_W]
  refine Finset.card_bij (fun p _ ↦ (repeatWord p.1 (k / p.1.length)).rotate p.2.1) ?_ ?_ ?_
  · rintro ⟨v, j⟩ hp
    have hv_mem : v ∈ lyndonWordsOfDiv α k := by
      simpa [lyndonWordsOfDiv, S] using (Finset.mem_sigma.mp hp).1
    obtain ⟨_, hdvd⟩ := (mem_lyndonWordsOfDiv hk).mp hv_mem
    simp only [W, List.mem_toFinset, mem_allWordsOfLen, List.length_rotate, repeatWord_length,
      Nat.div_mul_cancel hdvd]
  · rintro ⟨v₁, j₁⟩ hp₁ ⟨v₂, j₂⟩ hp₂ hEq
    have hv₁_mem : v₁ ∈ lyndonWordsOfDiv α k := by
      simpa [lyndonWordsOfDiv, S] using (Finset.mem_sigma.mp hp₁).1
    have hv₂_mem : v₂ ∈ lyndonWordsOfDiv α k := by
      simpa [lyndonWordsOfDiv, S] using (Finset.mem_sigma.mp hp₂).1
    obtain ⟨hlyn₁, hdvd₁⟩ := (mem_lyndonWordsOfDiv hk).mp hv₁_mem
    obtain ⟨hlyn₂, hdvd₂⟩ := (mem_lyndonWordsOfDiv hk).mp hv₂_mem
    set w := (repeatWord v₁ (k / v₁.length)).rotate j₁.1
    have hw_len : w.length = k := by
      simp [w, repeatWord_length, Nat.div_mul_cancel hdvd₁]
    obtain ⟨_, _, hp_uniq⟩ := existsUnique_lyndon_root (w := w) (by omega)
    have h1 := hp_uniq (v₁, j₁.1) ⟨hlyn₁, hw_len ▸ hdvd₁, j₁.2, by rw [hw_len]⟩
    have h2 := hp_uniq (v₂, j₂.1) ⟨hlyn₂, hw_len ▸ hdvd₂, j₂.2, by rw [hw_len, ← hEq]⟩
    have h12 := h1.trans h2.symm
    have hv_eq : v₁ = v₂ := congrArg Prod.fst h12
    have hj_eq : j₁.1 = j₂.1 := congrArg Prod.snd h12
    cases hv_eq
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hj_eq))
  · intro w hw
    have hw_len : w.length = k := mem_allWordsOfLen.mp (List.mem_toFinset.mp hw)
    obtain ⟨⟨v, j⟩, ⟨hlyn, hdvd, hj, heq⟩, _⟩ := existsUnique_lyndon_root (w := w) (by omega)
    rw [hw_len] at hdvd heq
    have hv_mem : v ∈ S := by
      have := (mem_lyndonWordsOfDiv hk).mpr ⟨hlyn, hdvd⟩
      simpa [lyndonWordsOfDiv, S] using this
    exact ⟨⟨v, ⟨j, hj⟩⟩, Finset.mem_sigma.mpr ⟨hv_mem, Finset.mem_univ _⟩, heq.symm⟩

end LyndonStructure

section TrailingAndNecklaceClosure

private def leadingCount {α : Type*} [DecidableEq α] (z : α) : List α → ℕ
  | [] => 0
  | a :: t => if a = z then 1 + leadingCount z t else 0

private theorem leadingCount_le {α : Type*} [DecidableEq α] (z : α) (l : List α) :
    leadingCount z l ≤ l.length := by
  induction l with
  | nil => simp [leadingCount]
  | cons a t ih =>
    simp only [leadingCount, List.length_cons]
    split_ifs <;> omega

private theorem leadingCount_getElem_eq {α : Type*} [DecidableEq α] (z : α) (l : List α)
    {i : ℕ} (hi : i < leadingCount z l) :
    l[i]'(lt_of_lt_of_le hi (leadingCount_le z l)) = z := by
  induction l generalizing i with
  | nil => simp [leadingCount] at hi
  | cons a t ih =>
    simp only [leadingCount] at hi
    split_ifs at hi with ha
    · cases i with
      | zero => exact ha
      | succ i => exact ih (by omega)
    · omega

private theorem leadingCount_boundary_ne {α : Type*} [DecidableEq α] (z : α) (l : List α)
    (hlt : leadingCount z l < l.length) :
    l[leadingCount z l]'hlt ≠ z := by
  induction l with
  | nil => simp at hlt
  | cons a t ih =>
    simp only [leadingCount] at hlt ⊢
    split_ifs with ha
    · simp only [ha, ↓reduceIte, List.length_cons] at hlt
      have hget : (a :: t)[1 + leadingCount z t]'hlt =
          t[leadingCount z t]'(by omega) := by
        simp only [Nat.add_comm 1, List.getElem_cons_succ]
      rw [hget]
      exact ih (by omega)
    · exact ha

/-- Number of trailing occurrences of symbol `z` in `w`. -/
def trailingCount {α : Type*} [DecidableEq α] (z : α) (w : List α) : ℕ :=
  leadingCount z w.reverse

theorem trailingCount_le {α : Type*} [DecidableEq α] (z : α) (w : List α) :
    trailingCount z w ≤ w.length := by
  simpa [trailingCount] using leadingCount_le z w.reverse

theorem trailingCount_getElem_eq {α : Type*} [DecidableEq α] (z : α) (w : List α)
    {t : ℕ} (ht1 : w.length - trailingCount z w ≤ t) (ht2 : t < w.length) :
    w[t] = z := by
  have hrev_lt : w.length - 1 - t < leadingCount z w.reverse := by
    simp only [trailingCount] at ht1; omega
  have h1 := leadingCount_getElem_eq z w.reverse hrev_lt
  rw [List.getElem_reverse] at h1
  have hidx : w.length - 1 - (w.length - 1 - t) = t := by omega
  simpa [hidx] using h1

theorem trailingCount_boundary_ne {α : Type*} [DecidableEq α] (z : α) (w : List α)
    (hlt : trailingCount z w < w.length) :
    w[w.length - 1 - trailingCount z w]'(by omega) ≠ z := by
  have h1 := leadingCount_boundary_ne z w.reverse (by simpa [trailingCount] using hlt)
  rw [List.getElem_reverse] at h1
  exact h1

theorem trailingCount_lt_of_exists_ne {α : Type*} [DecidableEq α] (z : α) (w : List α)
    (hex : ∃ (t : ℕ) (ht : t < w.length), w[t] ≠ z) :
    trailingCount z w < w.length := by
  by_contra hge
  obtain ⟨t, ht, hne⟩ := hex
  exact hne (trailingCount_getElem_eq z w (by omega) ht)

theorem trailingCount_repeatWord {α : Type*} [DecidableEq α] (z : α) {v : List α}
    {m : ℕ} (hm : 1 ≤ m) (hlt : trailingCount z v < v.length) :
    trailingCount z (repeatWord v m) = trailingCount z v := by
  set r := trailingCount z v
  set V := repeatWord v m
  have hv_pos : 0 < v.length := by omega
  have hV_len : V.length = m * v.length := repeatWord_length v m
  have hV_ge : v.length ≤ V.length := by
    rw [hV_len]; exact Nat.le_mul_of_pos_left v.length hm
  have htail_eq : ∀ t (ht : t < v.length),
      V[V.length - v.length + t]'(by omega) = v[t] := by
    intro t ht
    rw [repeatWord_getElem hv_pos]
    have hmod : (V.length - v.length + t) % v.length = t := by
      have h1 : V.length - v.length = (m - 1) * v.length := by
        rw [hV_len, Nat.sub_mul, one_mul]
      rw [h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    simp [hmod]
  have hle : trailingCount z V ≤ r := by
    by_contra hgt
    have h1 := trailingCount_getElem_eq z V (t := V.length - 1 - r) (by omega) (by omega)
    have hidx : V.length - 1 - r = V.length - v.length + (v.length - 1 - r) := by omega
    simp only [hidx] at h1
    rw [htail_eq (v.length - 1 - r) (by omega)] at h1
    exact trailingCount_boundary_ne z v hlt h1
  have hge : r ≤ trailingCount z V := by
    by_contra hltV
    have hne := trailingCount_boundary_ne z V (by omega)
    have hidx : V.length - 1 - trailingCount z V =
        V.length - v.length + (v.length - 1 - trailingCount z V) := by omega
    simp only [hidx] at hne
    rw [htail_eq (v.length - 1 - trailingCount z V) (by omega)] at hne
    exact hne (trailingCount_getElem_eq z v (by omega) (by omega))
  omega

/-- Key necklace closure lemma: if `V` is a necklace of length `k` over `Fin σ` (`σ ≥ 2`), `z`
is the maximum symbol, `0 < a < k`, and `V[0] < z`, then `(V.take (k - a)) ++ z^a` is a necklace. -/
theorem isNecklace_take_append_replicate_max {σ k a : ℕ} (hσ : 2 ≤ σ)
    (ha1 : 0 < a) (hak : a < k) {V : List (Fin σ)} (hV_len : V.length = k)
    (hV_neck : IsNecklace V) (hV0 : V[0]'(by omega) < ⟨σ - 1, by omega⟩) :
    IsNecklace (V.take (k - a) ++ List.replicate a ⟨σ - 1, by omega⟩) := by
  let z : Fin σ := ⟨σ - 1, by omega⟩
  have hle_z : ∀ c : Fin σ, c ≤ z := fun c ↦ by simp only [z, Fin.le_def]; omega
  set s := V.take (k - a)
  have hs_len : s.length = k - a := by simp [s, hV_len]
  set X := s ++ List.replicate a z
  have hX_len : X.length = k := by simp [X, hs_len]; omega
  have hs0 : s[0]'(by omega) < z := by simpa [s, List.getElem_take] using hV0
  intro t
  rw [← List.rotate_mod, hX_len]
  set t' := t % k
  have ht'_lt : t' < k := Nat.mod_lt _ (by omega)
  rcases Nat.eq_zero_or_pos t' with ht0 | ht_pos
  · rw [ht0, List.rotate_zero]
  · by_cases ht_ge : k - a ≤ t'
    · refine (list_lt_of_getElem_lt (j := 0) (by omega) (by simp [hX_len]; omega)
        (fun _ h ↦ by omega) ?_).le
      rw [List.getElem_rotate]
      have hX0 : X[0]'(by omega) = s[0]'(by omega) := List.getElem_append_left (by omega)
      have hXt : X[(0 + t') % X.length]'(Nat.mod_lt _ (by omega)) = z := by
        have hidx : (0 + t') % X.length = t' := by
          rw [Nat.zero_add, hX_len, Nat.mod_eq_of_lt ht'_lt]
        simp only [hidx]
        rw [List.getElem_append_right (by omega), List.getElem_replicate]
      rw [hX0, hXt]
      exact hs0
    · set m := k - a - t'
      have hm_pos : 0 < m := by omega
      have hXm : X.take m = V.take m := by
        simp only [X, s, List.take_append_of_le_length (by omega : m ≤ s.length), List.take_take,
          Nat.min_eq_left (by omega : m ≤ k - a)]
      have hXrot_m : (X.rotate t').take m = (V.rotate t').take m := by
        refine List.ext_getElem (by simp [hX_len, hV_len]) fun j hj1 hj2 ↦ ?_
        simp only [List.length_take, List.length_rotate, hX_len] at hj1
        have hjm : j < m := by omega
        rw [List.getElem_take, List.getElem_take, List.getElem_rotate, List.getElem_rotate]
        have hidx1 : (j + t') % X.length = j + t' := by rw [hX_len, Nat.mod_eq_of_lt (by omega)]
        have hidx2 : (j + t') % V.length = j + t' := by rw [hV_len, Nat.mod_eq_of_lt (by omega)]
        simp only [hidx1, hidx2]
        rw [List.getElem_append_left (by omega : j + t' < s.length)]
        simp [s]
      have hm_le : X.take m ≤ (X.rotate t').take m := by
        rw [hXm, hXrot_m]
        exact list_take_le_of_le (hV_neck t') m
      rcases lt_or_eq_of_le hm_le with hlt_m | heq_m
      · exact (list_lt_of_take_lt hlt_m).le
      · have hrot_z : ∀ r (hr : r < a),
            (X.rotate t')[m + r]'(by simp [hX_len]; omega) = z := by
          intro r hr
          rw [List.getElem_rotate]
          have hidx : (m + r + t') % X.length = k - a + r := by
            rw [hX_len, show m + r + t' = k - a + r by omega, Nat.mod_eq_of_lt (by omega)]
          simp only [hidx]
          rw [List.getElem_append_right (by omega), List.getElem_replicate]
        by_cases hall_z : ∀ r (hr : r < a), X[m + r]'(by omega) = z
        · by_cases hta : t' ≤ a
          · exfalso
            have hs_per : ∀ r (hr : r < m), s[r]'(by omega) = s[r + t']'(by omega) := by
              intro r hr
              have h1 := congrArg (fun l : List (Fin σ) ↦ l[r]?) heq_m
              rw [List.getElem?_take_of_lt hr, List.getElem?_take_of_lt hr,
                List.getElem?_eq_getElem (by omega),
                List.getElem?_rotate (by omega : r < X.length),
                List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))] at h1
              have h2 := Option.some.inj h1
              have hidx : (r + t') % X.length = r + t' := by
                rw [hX_len, Nat.mod_eq_of_lt (by omega)]
              simp only [hidx] at h2
              rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at h2
              exact h2
            have hs_all_z : ∀ d, d < k - a → s[k - a - 1 - d]'(by omega) = z := by
              intro d
              induction d using Nat.strongRecOn with
              | ind d ih =>
                intro hd
                by_cases hdt : d < t'
                · have h1 := hall_z (t' - 1 - d) (by omega)
                  have hidx : m + (t' - 1 - d) = k - a - 1 - d := by omega
                  simp only [hidx] at h1
                  rw [List.getElem_append_left (by omega)] at h1
                  exact h1
                · have h1 := hs_per (k - a - 1 - d) (by omega)
                  have hidx : k - a - 1 - d + t' = k - a - 1 - (d - t') := by omega
                  rw [h1]
                  simp only [hidx]
                  exact ih (d - t') (by omega) (by omega)
            have hs0_eq : s[0]'(by omega) = z := by
              have h1 := hs_all_z (k - a - 1) (by omega)
              have hidx : k - a - 1 - (k - a - 1) = 0 := by omega
              simpa [hidx] using h1
            exact ne_of_lt hs0 hs0_eq
          · have hV_z : ∀ r (hr : r < a), V[k - a + r]'(by omega) = z := by
              intro r hr
              by_contra hne
              have hlt_z : V[k - a + r]'(by omega) < z :=
                lt_of_le_of_ne (hle_z _) hne
              have hex : ∃ r', ∃ hr' : r' < a, V[k - a + r']'(by omega) < z := ⟨r, hr, hlt_z⟩
              classical
              let r0 := Nat.find hex
              obtain ⟨hr0_lt, hr0_val⟩ := Nat.find_spec hex
              have hV_rot_lt : V.rotate t' < V := by
                refine list_lt_of_getElem_lt (j := m + r0) (by simp [hV_len]; omega)
                  (by omega) ?_ ?_
                · intro j hj
                  by_cases hjm : j < m
                  · have h1 := congrArg (fun l : List (Fin σ) ↦ l[j]?)
                      (hXm.symm.trans (heq_m.trans hXrot_m))
                    rw [List.getElem?_take_of_lt hjm, List.getElem?_take_of_lt hjm,
                      List.getElem?_eq_getElem (by omega),
                      List.getElem?_eq_getElem (by simp [hV_len]; omega)] at h1
                    exact (Option.some.inj h1).symm
                  · have hr' : j - m < r0 := by omega
                    have hnot : ¬ (V[k - a + (j - m)]'(by omega) < z) := fun h ↦
                      Nat.find_min hex hr' ⟨by omega, h⟩
                    have hveq : V[k - a + (j - m)]'(by omega) = z :=
                      le_antisymm (hle_z _) (not_lt.mp hnot)
                    rw [List.getElem_rotate]
                    have hidx : (j + t') % V.length = k - a + (j - m) := by
                      rw [hV_len, show j + t' = k - a + (j - m) by omega,
                        Nat.mod_eq_of_lt (by omega)]
                    simp only [hidx]
                    have hXeq := hall_z (j - m) (by omega)
                    have hmj : m + (j - m) = j := by omega
                    simp only [hmj] at hXeq
                    rw [List.getElem_append_left (by omega : j < s.length),
                      List.getElem_take] at hXeq
                    exact hveq.trans hXeq.symm
                · rw [List.getElem_rotate]
                  have hidx : (m + r0 + t') % V.length = k - a + r0 := by
                    rw [hV_len, show m + r0 + t' = k - a + r0 by omega,
                      Nat.mod_eq_of_lt (by omega)]
                  simp only [hidx]
                  have hXeq := hall_z r0 hr0_lt
                  rw [List.getElem_append_left (by omega : m + r0 < s.length),
                    List.getElem_take] at hXeq
                  rw [hXeq]
                  exact hr0_val
              exact not_lt_of_ge (hV_neck t') hV_rot_lt
            have hXV : X = V := by
              refine List.ext_getElem (by omega) fun j hj1 hj2 ↦ ?_
              by_cases hjs : j < k - a
              · rw [List.getElem_append_left (by omega), List.getElem_take]
              · rw [List.getElem_append_right (by omega), List.getElem_replicate]
                have h1 := hV_z (j - (k - a)) (by omega)
                have hidx : k - a + (j - (k - a)) = j := by omega
                simpa [hidx] using h1.symm
            rw [hXV]
            exact hV_neck t'
        · push Not at hall_z
          classical
          let r0 := Nat.find hall_z
          have hr0_lt : r0 < a := (Nat.find_spec hall_z).1
          have hr0_ne : X[m + r0]'(by omega) ≠ z := (Nat.find_spec hall_z).2
          refine (list_lt_of_getElem_lt (j := m + r0) (by omega) (by simp [hX_len]; omega)
            ?_ ?_).le
          · intro j hj
            by_cases hjm : j < m
            · have h1 := congrArg (fun l : List (Fin σ) ↦ l[j]?) heq_m
              rw [List.getElem?_take_of_lt hjm, List.getElem?_take_of_lt hjm,
                List.getElem?_eq_getElem (by omega),
                List.getElem?_eq_getElem (by simp [hX_len]; omega)] at h1
              exact Option.some.inj h1
            · have hnot := Nat.find_min hall_z (show j - m < r0 by omega)
              push Not at hnot
              have hXz := hnot (by omega)
              have hrz := hrot_z (j - m) (by omega)
              have hidx : m + (j - m) = j := by omega
              simpa [hidx] using hXz.trans hrz.symm
          · rw [hrot_z r0 hr0_lt]
            exact lt_of_le_of_ne (hle_z _) hr0_ne

end TrailingAndNecklaceClosure

end

end Papers.arxiv_2407_15599
