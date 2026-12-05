module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted
   run-lengths", arXiv:2410.18458 (v1), https://arxiv.org/abs/2410.18458v1, DOI:
   https://doi.org/10.1007/s40314-024-03055-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.RunLength
public import PaperLib.Combinatorics.Words.Smirnov
public import Papers.arxiv_2410_18458.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic Carlitz Words and Cyclically Run-Length-Restricted Words

Formalizes the cyclic Carlitz word preliminaries from Section 2 (`\label{sec:preliminaries}`,
L82–L85) and the cyclic run-length definitions, boundary run-length properties, and exact word
enumeration from the first part of Section 4 (`\label{sec:rll}`, L400–L425) of Lidija Stanovnik,
Miha Moškon, and Miha Mraz, *"On maximal almost balanced non-overlapping codes and
non-overlapping codes with restricted run-lengths"* (`arXiv:2410.18458v1`), under standard Lean
axioms:

1. **Concatenation and boundary run-length API**: `longestRun_append`,
   `longestRun_append_of_getLast?_ne_or_head?_ne`, `longestRun_reverse`,
   `replicate_infix_of_lt_longestRun`, and `longestRun_eq_length_iff`.
2. **Cyclic run-length restriction and code definitions**: `hasCyclicMaxRun`,
   `hasCyclicMaxRun_of_nonOverlapping`, `longestRun_lt_of_nonOverlapping_le`, `cyclicRLLWords`
   ($L_{q,l}^n$), `primitiveCyclicRLLWords`, `rllNonOverlappingCodes`, and
   `maxRLLNonOverlappingCard` ($S_l(q, n)$).
3. **Smirnov and cyclic Carlitz enumeration**: `smirnovWordsOfLen`, `cyclicCarlitzWords`,
   `card_smirnovWordsOfLen`, and `card_cyclicCarlitzWords`.
4. **Exact enumeration of $L_{q,l}^n$**: `dvd_mul_boundedCompCount`,
   `card_cyclicRLLWords_repaired`, and `card_cyclicRLLWords_l_eq_one`.

## Main declarations

- `Papers.arxiv_2410_18458.longestRun_append`,
  `Papers.arxiv_2410_18458.longestRun_append_of_getLast?_ne_or_head?_ne`,
  `Papers.arxiv_2410_18458.longestRun_reverse`,
  `Papers.arxiv_2410_18458.longestRun_eq_length_iff`:
  exact concatenation and reversal laws for `List.longestRun`.
- `Papers.arxiv_2410_18458.hasCyclicMaxRun`,
  `Papers.arxiv_2410_18458.hasCyclicMaxRun_of_nonOverlapping`,
  `Papers.arxiv_2410_18458.longestRun_lt_of_nonOverlapping_le`,
  `Papers.arxiv_2410_18458.cyclicRLLWords`,
  `Papers.arxiv_2410_18458.primitiveCyclicRLLWords`,
  `Papers.arxiv_2410_18458.rllNonOverlappingCodes`,
  `Papers.arxiv_2410_18458.maxRLLNonOverlappingCard`.
- `Papers.arxiv_2410_18458.smirnovWordsOfLen`,
  `Papers.arxiv_2410_18458.cyclicCarlitzWords`,
  `Papers.arxiv_2410_18458.card_cyclicCarlitzWords`:
  exact count `(q - 1)^k + (-1)^k (q - 1)` of cyclic Carlitz words of length `k ≥ 2`.
- `Papers.arxiv_2410_18458.dvd_mul_boundedCompCount`,
  `Papers.arxiv_2410_18458.card_cyclicRLLWords_repaired`,
  `Papers.arxiv_2410_18458.card_cyclicRLLWords_l_eq_one`:
  exact enumeration of `cyclicRLLWords α l n`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (`\label{sec:preliminaries}`, L82–L85) — Smirnov and cyclic Carlitz words and their
  generating function $F_q(z) = q(q-1)z^2 / ((z+1)(1 - (q-1)z))$: `smirnovWordsOfLen`,
  `cyclicCarlitzWords`, `mem_cyclicCarlitzWords_iff_forall_rotate`, `card_cyclicCarlitzWords`.
- Section 4 (`\label{sec:rll}`, L400–L402) — cyclic shift run-length preservation and run-length
  bound for non-overlapping codes, plus $L_{q,l}^n$ and $S_l(q, n)$: `hasCyclicMaxRun`,
  `hasCyclicMaxRun_of_nonOverlapping`, `longestRun_lt_of_nonOverlapping_le`, `cyclicRLLWords`,
  `primitiveCyclicRLLWords`, `rllNonOverlappingCodes`, `maxRLLNonOverlappingCard`.
- Section 4 first proposition (`\label{sec:rll}`, L403–L425, Proposition 11) — enumeration of
  $L_{q,l}^n$: `dvd_mul_boundedCompCount`, `card_cyclicRLLWords_repaired`,
  `card_cyclicRLLWords_l_eq_one`.

## Formalization Notes

- Section 4 first proposition (L403–L425, Proposition 11): in `arXiv:2410.18458v1`, the algebraic
  simplification of $L_{q,l}(x)$ at L414 drops a factor and omits both the monochromatic words
  ($q$ words when $n \le l$), the parity term $(-1)^k (q - 1)$ in the cyclic Carlitz count
  $C_q(k) = (q - 1)^k + (-1)^k (q - 1)$, and the cyclic rotation multiplicity $n / k$ relating
  run-aligned words to arbitrary cyclic shifts. `card_cyclicRLLWords_repaired` proves the exact
  repaired count; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Run-length concatenation, reversal, collapse, and rotation lemmas -/

section RunHelpers

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
lemma getLast_eq_getLastD {d : α} {xs : List α} (hne : xs ≠ []) :
    xs.getLast hne = xs.getLastD d := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a ys ih => cases ys with | nil => rfl | cons b zs => exact ih (List.cons_ne_nil b zs)

omit [DecidableEq α] in
lemma getElem_length_sub_one_eq_getLast {xs : List α} (hne : xs ≠ []) :
    xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) =
      xs.getLast hne := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a ys ih => cases ys with | nil => rfl | cons b zs => exact ih (List.cons_ne_nil b zs)

omit [DecidableEq α] in
lemma rotate_sub_mod_eq_self {w : List α} {n : ℕ} (hw : w.length = n) (hn : 1 ≤ n)
    (r : ℕ) : (w.rotate r).rotate (n - r % n) = w := by
  have hr_lt : r % n < n := Nat.mod_lt _ hn
  have hmod : (r + (n - r % n)) % n = 0 := by
    rw [show (r + (n - r % n)) % n = (r % n + (n - r % n)) % n by simp [Nat.add_mod],
      show r % n + (n - r % n) = n by omega, Nat.mod_self]
  rw [List.rotate_rotate, ← hw, ← List.rotate_mod, hw, hmod, List.rotate_zero]

/-- If `v` does not begin with `a`, appending `v` does not change `leadingRun a u`. -/
lemma leadingRun_append_of_head?_ne {a : α} (u : List α) {v : List α}
    (hv : v.head? ≠ some a) : List.leadingRun a (u ++ v) = List.leadingRun a u := by
  induction u with
  | nil => simp [(List.leadingRun_eq_zero_iff a v).mpr hv]
  | cons b u ih => by_cases hba : b = a <;> simp [hba, ih]

/-- If `v` does not begin with `a`, the longest run of `a` in `u ++ v` is the maximum of the
longest runs in `u` and `v`. -/
lemma longestRun_append_of_head?_ne {a : α} (u : List α) {v : List α}
    (hv : v.head? ≠ some a) :
    List.longestRun a (u ++ v) = max (List.longestRun a u) (List.longestRun a v) := by
  induction u with
  | nil => simp
  | cons b u ih =>
    have hlead : List.leadingRun a ((b :: u) ++ v) = List.leadingRun a (b :: u) :=
      leadingRun_append_of_head?_ne (b :: u) hv
    have hcons : (b :: u) ++ v = b :: (u ++ v) := rfl
    rw [hcons, List.longestRun_cons a b (u ++ v), ← hcons, hlead, ih,
      List.longestRun_cons a b u, max_assoc]

/-- If a nonempty list `u` does not end with `a`, appending `v` does not change
`leadingRun a u`. -/
lemma leadingRun_append_of_getLast?_ne {a : α} {u : List α} (hu_ne : u ≠ [])
    (hu : u.getLast? ≠ some a) (v : List α) :
    List.leadingRun a (u ++ v) = List.leadingRun a u := by
  induction u with
  | nil => exact absurd rfl hu_ne
  | cons b u ih =>
    cases u with
    | nil => simp [List.leadingRun_cons_of_ne (by simpa using hu : b ≠ a)]
    | cons c u' =>
      have hu' : (c :: u').getLast? ≠ some a := by simpa using hu
      by_cases hba : b = a
      · rw [hba]; simpa [List.cons_append] using ih (List.cons_ne_nil c u') hu'
      · simp [hba]

/-- If `u` does not end with `a`, the longest run of `a` in `u ++ v` is the maximum of the
longest runs in `u` and `v`. -/
lemma longestRun_append_of_getLast?_ne {a : α} {u : List α}
    (hu : u.getLast? ≠ some a) (v : List α) :
    List.longestRun a (u ++ v) = max (List.longestRun a u) (List.longestRun a v) := by
  induction u with
  | nil => simp
  | cons b u ih =>
    cases u with
    | nil => simp [List.longestRun_cons_of_ne (by simpa using hu : b ≠ a)]
    | cons c u' =>
      have hu' : (c :: u').getLast? ≠ some a := by simpa using hu
      have hlead : List.leadingRun a ((b :: c :: u') ++ v) = List.leadingRun a (b :: c :: u') :=
        leadingRun_append_of_getLast?_ne (List.cons_ne_nil b (c :: u')) hu v
      have hcons : (b :: c :: u') ++ v = b :: ((c :: u') ++ v) := rfl
      rw [hcons, List.longestRun_cons a b ((c :: u') ++ v), ← hcons, hlead, ih hu',
        List.longestRun_cons a b (c :: u'), max_assoc]

/-- Whenever the boundary between `u` and `v` does not merge two `a`-runs, the longest run of `a`
in `u ++ v` equals `max (u.longestRun a) (v.longestRun a)`. -/
theorem longestRun_append_of_getLast?_ne_or_head?_ne {a : α} {u v : List α}
    (h : u.getLast? ≠ some a ∨ v.head? ≠ some a) :
    List.longestRun a (u ++ v) = max (List.longestRun a u) (List.longestRun a v) := by
  rcases h with hu | hv
  · exact longestRun_append_of_getLast?_ne hu v
  · exact longestRun_append_of_head?_ne u hv

lemma eq_replicate_leadingRun_append_drop (a : α) (w : List α) :
    w = List.replicate (List.leadingRun a w) a ++ w.drop (List.leadingRun a w) ∧
      (w.drop (List.leadingRun a w)).head? ≠ some a := by
  induction w with
  | nil => simp
  | cons b w ih =>
    by_cases hba : b = a
    · rw [hba, List.leadingRun_cons_self, List.replicate_succ, List.cons_append,
        List.drop_succ_cons]
      exact ⟨congrArg (a :: ·) ih.1, ih.2⟩
    · simp [List.leadingRun_cons_of_ne hba, hba]

/-- Exact formula for the longest run of `a` in a concatenation `u ++ v`, accounting for the
merged boundary run `u.reverse.leadingRun a + v.leadingRun a`. -/
theorem longestRun_append (a : α) (u v : List α) :
    List.longestRun a (u ++ v) =
      max (max (List.longestRun a u) (List.longestRun a v))
        (List.leadingRun a u.reverse + List.leadingRun a v) := by
  obtain ⟨hrep_u, hu₀_head⟩ := eq_replicate_leadingRun_append_drop a u.reverse
  obtain ⟨hv_eq, hv₀_head⟩ := eq_replicate_leadingRun_append_drop a v
  set t := List.leadingRun a u.reverse
  set s := List.leadingRun a v
  let u₀ := (u.reverse.drop t).reverse
  have hu_eq : u = u₀ ++ List.replicate t a := by
    have hr := congrArg List.reverse hrep_u
    simpa [u₀, t, List.reverse_append, List.reverse_replicate] using hr
  have hu₀_last : u₀.getLast? ≠ some a := by rwa [List.getLast?_reverse]
  have hlu : List.longestRun a u = max (List.longestRun a u₀) t := by
    conv_lhs => rw [hu_eq]
    rw [longestRun_append_of_getLast?_ne hu₀_last, List.longestRun_replicate]
  have hlv : List.longestRun a v = max s (List.longestRun a (v.drop s)) := by
    conv_lhs => rw [hv_eq]
    rw [longestRun_append_of_head?_ne _ hv₀_head, List.longestRun_replicate]
  have huv : u ++ v = u₀ ++ (List.replicate (t + s) a ++ v.drop s) := by
    calc
      u ++ v = (u₀ ++ List.replicate t a) ++ (List.replicate s a ++ v.drop s) := by
        rw [← hu_eq, ← hv_eq]
      _ = u₀ ++ (List.replicate t a ++ (List.replicate s a ++ v.drop s)) := by
        rw [List.append_assoc]
      _ = u₀ ++ ((List.replicate t a ++ List.replicate s a) ++ v.drop s) := by
        rw [List.append_assoc (List.replicate t a)]
      _ = u₀ ++ (List.replicate (t + s) a ++ v.drop s) := by rw [← List.replicate_add]
  rw [huv, longestRun_append_of_getLast?_ne hu₀_last,
    longestRun_append_of_head?_ne _ hv₀_head, List.longestRun_replicate, hlu, hlv]
  omega

/-- Reversing a word preserves the longest run length of every symbol `a`. -/
@[simp] theorem longestRun_reverse (a : α) (w : List α) :
    List.longestRun a w.reverse = List.longestRun a w := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.reverse_cons, longestRun_append, ih, List.reverse_reverse, List.longestRun_cons]
    by_cases hba : b = a
    · subst hba
      simp only [List.longestRun_cons, List.longestRun_nil, List.leadingRun_cons_self,
        List.leadingRun_nil]
      omega
    · simp only [List.longestRun_cons_of_ne hba, List.longestRun_nil,
        List.leadingRun_cons_of_ne hba, add_zero]
      have := List.leadingRun_le_longestRun a w
      omega

lemma longestRun_le_append_left (a : α) (u v : List α) :
    List.longestRun a u ≤ List.longestRun a (u ++ v) := by
  rw [longestRun_append]; omega

lemma longestRun_le_append_right (a : α) (u v : List α) :
    List.longestRun a v ≤ List.longestRun a (u ++ v) := by
  rw [longestRun_append]; omega

/-- If `w` has a run of `a` strictly longer than `l`, then `replicate (l + 1) a` occurs as a
contiguous infix of `w`. -/
lemma replicate_infix_of_lt_longestRun {a : α} {l : ℕ} {w : List α}
    (h : l < List.longestRun a w) : List.replicate (l + 1) a <:+: w := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    rw [List.longestRun_cons] at h
    rcases lt_or_ge l (List.longestRun a w) with hlt | hge
    · rcases ih hlt with ⟨u, v, rfl⟩
      exact ⟨b :: u, v, by simp [List.cons_append]⟩
    · set m := List.leadingRun a (b :: w)
      have hlead : l + 1 ≤ m := by omega
      obtain ⟨hrep, _⟩ := eq_replicate_leadingRun_append_drop a (b :: w)
      refine ⟨[], List.replicate (m - (l + 1)) a ++ (b :: w).drop m, ?_⟩
      simp only [List.nil_append]
      rw [← List.append_assoc, ← List.replicate_add,
        ← show m = (l + 1) + (m - (l + 1)) by omega]
      exact hrep.symm

/-- The longest run of `a` in `w` equals `w.length` if and only if `w` consists solely of copies
of `a`. -/
theorem longestRun_eq_length_iff (a : α) (w : List α) :
    List.longestRun a w = w.length ↔ w = List.replicate w.length a := by
  constructor
  · induction w with
    | nil => simp
    | cons b w ih =>
      intro h
      rw [List.longestRun_cons, List.length_cons] at h
      have hle_w : List.longestRun a w ≤ w.length := List.longestRun_le_length a w
      have hlead : List.leadingRun a (b :: w) = w.length + 1 := by omega
      have hba : b = a := by
        by_contra hne
        rw [List.leadingRun_cons_of_ne hne] at hlead
        omega
      rw [hba, List.leadingRun_cons_self] at hlead
      have hlw : List.longestRun a w = w.length :=
        le_antisymm hle_w (by have := List.leadingRun_le_longestRun a w; omega)
      rw [hba, List.length_cons, List.replicate_succ]
      exact congrArg (a :: ·) (ih hlw)
  · intro h
    conv_lhs => rw [h]
    exact List.longestRun_replicate a w.length

lemma collapse_eq_singleton_iff {w : List α} {a : α} :
    w.collapse = [a] ↔ w ≠ [] ∧ w = List.replicate w.length a := by
  induction w using List.twoStepInduction with
  | nil => simp
  | singleton b =>
    simp only [List.collapse_singleton, List.cons.injEq, and_true, ne_eq,
      List.cons_ne_nil, not_false_eq_true, List.length_singleton, List.replicate_one, true_and]
  | cons_cons b c xs _ ih =>
    rw [List.collapse_cons_cons]
    split_ifs with hbc
    · cases hbc
      rw [ih b]
      simp only [ne_eq, List.cons_ne_nil, not_false_eq_true, List.length_cons,
        List.replicate_succ, List.cons.injEq, true_and]
      tauto
    · simp only [List.cons.injEq, List.collapse_eq_nil_iff, List.cons_ne_nil, and_false,
        ne_eq, not_false_eq_true, List.length_cons, List.replicate_succ, true_and, false_iff]
      rintro ⟨rfl, rfl, _⟩
      exact hbc rfl

lemma collapse_length_eq_one_iff {w : List α} {n : ℕ} (hw : w.length = n) (hn : 1 ≤ n) :
    w.collapse.length = 1 ↔ ∃ a : α, w = List.replicate n a := by
  constructor
  · intro hcol1
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hcol1
    obtain ⟨_, hrep⟩ := collapse_eq_singleton_iff.mp ha
    exact ⟨a, hw ▸ hrep⟩
  · rintro ⟨a, rfl⟩
    have h1 : (List.replicate n a).collapse = [a] :=
      collapse_eq_singleton_iff.mpr ⟨List.ne_nil_of_length_pos (by simp; omega), by simp⟩
    rw [h1]; rfl

end RunHelpers

/-! ### Cyclic run-length restriction and run-length-limited non-overlapping codes -/

/-- Predicate asserting that no run of any symbol in `w` or in any of its cyclic shifts exceeds
length `l`. -/
def hasCyclicMaxRun {α : Type*} [DecidableEq α] (l : ℕ) (w : List α) : Prop :=
  ∀ k < w.length, ∀ a : α, List.HasMaxRun a l (w.rotate k)

lemma hasCyclicMaxRun_def {α : Type*} [DecidableEq α] (l : ℕ) (w : List α) :
    hasCyclicMaxRun l w = (∀ k < w.length, ∀ a : α, List.HasMaxRun a l (w.rotate k)) := by rfl

@[simp, grind =] lemma hasCyclicMaxRun_iff {α : Type*} [DecidableEq α] {l : ℕ} {w : List α} :
    hasCyclicMaxRun l w ↔ ∀ k < w.length, ∀ a : α, List.HasMaxRun a l (w.rotate k) := Iff.rfl

instance instDecidableHasCyclicMaxRun {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (w : List α) : Decidable (hasCyclicMaxRun l w) :=
  decidable_of_iff (∀ k ∈ Finset.range w.length, ∀ a : α, List.HasMaxRun a l (w.rotate k))
    (by simp)

lemma hasCyclicMaxRun_rotate_iff {α : Type*} [DecidableEq α] {l : ℕ} {w : List α} (r : ℕ) :
    hasCyclicMaxRun l (w.rotate r) ↔ hasCyclicMaxRun l w := by
  cases w with
  | nil => simp
  | cons b ws =>
    set w := b :: ws
    have hn : 0 < w.length := by simp [w]
    simp only [hasCyclicMaxRun_iff, List.length_rotate]
    constructor
    · intro h k hk a
      let j := (k + w.length - r % w.length) % w.length
      have hj : j < w.length := Nat.mod_lt _ hn
      have hmod : (r + j) % w.length = k := by
        have hr_lt : r % w.length < w.length := Nat.mod_lt _ hn
        have h1 : (r + j) % w.length =
            (r % w.length + (k + w.length - r % w.length)) % w.length := by
          simp [j, Nat.add_mod]
        have h2 : r % w.length + (k + w.length - r % w.length) = k + w.length := by omega
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      have hrot : (w.rotate r).rotate j = w.rotate k := by
        rw [List.rotate_rotate, ← List.rotate_mod, hmod]
      simpa [hrot] using h j hj a
    · intro h k hk a
      rw [List.rotate_rotate, ← List.rotate_mod]
      exact h ((r + k) % w.length) (Nat.mod_lt _ hn) a

/-- If the first and last letters of `w` are distinct, bounding all runs in `w` by `l` implies
that every cyclic shift of `w` also has all runs bounded by `l`. -/
lemma hasCyclicMaxRun_of_head?_ne_getLast? {α : Type*} [DecidableEq α] {l : ℕ}
    {w : List α} (hne : w.head? ≠ w.getLast?) (hl : ∀ a : α, List.HasMaxRun a l w) :
    hasCyclicMaxRun l w := by
  rw [hasCyclicMaxRun_iff]
  intro k hk a
  rw [List.hasMaxRun_def]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa [List.hasMaxRun_def] using hl a
  · rw [List.rotate_eq_drop_append_take hk.le]
    have hdrop_ne : w.drop k ≠ [] := by
      intro hnil; have := congrArg List.length hnil; simp at this; omega
    have hdrop_last : (w.drop k).getLast? = w.getLast? := by
      conv_rhs => rw [← List.take_append_drop k w]
      exact (List.getLast?_append_of_ne_nil (w.take k) hdrop_ne).symm
    have htake_head : (w.take k).head? = w.head? := by
      cases w with
      | nil => simp at hk
      | cons b ws => cases k with | zero => omega | succ k' => simp
    have hor : (w.drop k).getLast? ≠ some a ∨ (w.take k).head? ≠ some a := by
      rw [hdrop_last, htake_head]
      by_contra hboth; push Not at hboth
      exact hne (hboth.2.trans hboth.1.symm)
    rw [longestRun_append_of_getLast?_ne_or_head?_ne hor]
    have h1 : List.longestRun a (w.drop k) ≤ List.longestRun a w := by
      conv_rhs => rw [← List.take_append_drop k w]
      exact longestRun_le_append_right a (w.take k) (w.drop k)
    have h2 : List.longestRun a (w.take k) ≤ List.longestRun a w := by
      conv_rhs => rw [← List.take_append_drop k w]
      exact longestRun_le_append_left a (w.take k) (w.drop k)
    have hlw : List.longestRun a w ≤ l := (List.hasMaxRun_def a l w).mp (hl a)
    exact max_le (h1.trans hlw) (h2.trans hlw)

/-- Since the first and last letters of any codeword in a non-overlapping code of block length
`n ≥ 2` are distinct, bounding runs in `w` automatically bounds runs in every cyclic shift of
`w`. -/
theorem hasCyclicMaxRun_of_nonOverlapping {α : Type*} [DecidableEq α] {n l : ℕ}
    (hn : 2 ≤ n) {C : Finset (List α)} (hC : IsNonOverlapping n C) {w : List α} (hw : w ∈ C)
    (hl : ∀ a : α, List.HasMaxRun a l w) : hasCyclicMaxRun l w :=
  hasCyclicMaxRun_of_head?_ne_getLast? (hC.first_ne_last hn hw hw) hl

/-- No codeword in a non-overlapping code of block length `n ≥ 2` can contain a run of length
`l ≥ n`. -/
theorem longestRun_lt_of_nonOverlapping_le {α : Type*} [DecidableEq α] {n l : ℕ}
    (hn : 2 ≤ n) {C : Finset (List α)} (hC : IsNonOverlapping n C) {w : List α} (hw : w ∈ C)
    (hnl : n ≤ l) (a : α) : w.longestRun a < l := by
  have hw_len : w.length = n := hC.length_eq hw
  have hle : w.longestRun a ≤ n := hw_len ▸ List.longestRun_le_length a w
  have hne : w.longestRun a ≠ n := by
    intro heq
    have hrep : w = List.replicate n a :=
      hw_len ▸ (longestRun_eq_length_iff a w).mp (hw_len.symm ▸ heq)
    have hhead : w.head? = some a := by
      rw [hrep]; cases n with | zero => omega | succ m => simp [List.replicate_succ]
    have hlast : w.getLast? = some a := by
      rw [hrep]
      cases n with
      | zero => omega
      | succ m =>
        rw [← List.reverse_replicate, List.getLast?_reverse]
        simp [List.replicate_succ]
    exact hC.first_ne_last hn hw hw (hhead.trans hlast.symm)
  omega

/-- Finite set of words of length `n` over `α` in which no run in the word or in any of its
cyclic shifts has length exceeding `l`. -/
def cyclicRLLWords (α : Type*) [Fintype α] [DecidableEq α] (l n : ℕ) : Finset (List α) :=
  (List.wordsOfLength α n).filter (hasCyclicMaxRun l)

lemma cyclicRLLWords_def (α : Type*) [Fintype α] [DecidableEq α] (l n : ℕ) :
    cyclicRLLWords α l n = (List.wordsOfLength α n).filter (hasCyclicMaxRun l) := by rfl

@[simp, grind =] lemma mem_cyclicRLLWords_iff {α : Type*} [Fintype α] [DecidableEq α]
    {l n : ℕ} {w : List α} :
    w ∈ cyclicRLLWords α l n ↔ w.length = n ∧ hasCyclicMaxRun l w := by
  rw [cyclicRLLWords_def, Finset.mem_filter, List.mem_wordsOfLength]

/-- Finite set of primitive words of length `n` over `α` whose cyclic shifts all have maximum
run length at most `l`. -/
noncomputable def primitiveCyclicRLLWords (α : Type*) [Fintype α] [DecidableEq α] (l n : ℕ) :
    Finset (List α) := by
  classical
  exact (cyclicRLLWords α l n).filter List.IsPrimitive

lemma primitiveCyclicRLLWords_def (α : Type*) [Fintype α] [DecidableEq α] (l n : ℕ) :
    primitiveCyclicRLLWords α l n = by
      classical
      exact (cyclicRLLWords α l n).filter List.IsPrimitive := by rfl

@[simp, grind =] lemma mem_primitiveCyclicRLLWords_iff {α : Type*} [Fintype α] [DecidableEq α]
    {l n : ℕ} {w : List α} :
    w ∈ primitiveCyclicRLLWords α l n ↔ w ∈ cyclicRLLWords α l n ∧ w.IsPrimitive := by
  classical
  change w ∈ (cyclicRLLWords α l n).filter List.IsPrimitive ↔ _
  exact Finset.mem_filter

/-- Finite set of non-overlapping codes of block length `n` over `α` whose codewords have
maximum run length at most `l` for every symbol. -/
noncomputable def rllNonOverlappingCodes (α : Type*) [Fintype α] [DecidableEq α] (l n : ℕ) :
    Finset (Finset (List α)) := by
  classical
  exact (nonOverlappingCodes α n).filter fun C ↦ ∀ w ∈ C, ∀ a : α, List.HasMaxRun a l w

lemma rllNonOverlappingCodes_def (α : Type*) [Fintype α] [DecidableEq α] (l n : ℕ) :
    rllNonOverlappingCodes α l n = by
      classical
      exact (nonOverlappingCodes α n).filter fun C ↦ ∀ w ∈ C, ∀ a : α, List.HasMaxRun a l w := by
  rfl

@[simp, grind =] lemma mem_rllNonOverlappingCodes_iff {α : Type*} [Fintype α] [DecidableEq α]
    {l n : ℕ} {C : Finset (List α)} :
    C ∈ rllNonOverlappingCodes α l n ↔
      IsNonOverlapping n C ∧ ∀ w ∈ C, ∀ a : α, List.HasMaxRun a l w := by
  classical
  change
    C ∈ (nonOverlappingCodes α n).filter (fun C ↦ ∀ w ∈ C, ∀ a : α, List.HasMaxRun a l w) ↔ _
  rw [Finset.mem_filter, mem_nonOverlappingCodes_iff]

/-- Maximum cardinality of a `q`-ary non-overlapping code of block length `n` with maximum run
length at most `l` (modeled canonically on `Fin q`). -/
noncomputable def maxRLLNonOverlappingCard (q l n : ℕ) : ℕ :=
  (rllNonOverlappingCodes (Fin q) l n).sup Finset.card

lemma maxRLLNonOverlappingCard_def (q l n : ℕ) :
    maxRLLNonOverlappingCard q l n = (rllNonOverlappingCodes (Fin q) l n).sup Finset.card := by
  rfl

lemma card_le_maxRLLNonOverlappingCard {α : Type*} [Fintype α] [DecidableEq α] {l n : ℕ}
    {C : Finset (List α)} (hC : IsNonOverlapping n C)
    (hl : ∀ w ∈ C, ∀ a : α, List.HasMaxRun a l w) :
    C.card ≤ maxRLLNonOverlappingCard (Fintype.card α) l n := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let C' : Finset (List (Fin (Fintype.card α))) := C.image (List.map e)
  have hinj : Function.Injective (List.map e) := List.map_injective_iff.mpr e.injective
  have hcomp : ∀ xs : List (Fin (Fintype.card α)), (xs.map e.symm).map e = xs := by
    intro xs
    rw [List.map_map]
    have hfn : (e ∘ e.symm) = id := funext e.apply_symm_apply
    simp [hfn]
  have hC' : IsNonOverlapping n C' := by
    rw [isNonOverlapping_iff] at hC ⊢
    refine ⟨fun w hw ↦ ?_, fun u hu v hv p hp_ne hp_lt hp_pref hp_suff ↦ ?_⟩
    · rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      simp [hC.1 u hu]
    · rcases Finset.mem_image.mp hu with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨v₀, hv₀, rfl⟩
      have hpref0 : p.map e.symm <+: u₀ := by
        rcases hp_pref with ⟨r, hr⟩
        refine ⟨r.map e.symm, hinj ?_⟩
        rw [List.map_append, hcomp p, hcomp r, hr]
      have hsuff0 : p.map e.symm <:+ v₀ := by
        rcases hp_suff with ⟨s, hs⟩
        refine ⟨s.map e.symm, hinj ?_⟩
        rw [List.map_append, hcomp s, hcomp p, hs]
      exact hC.2 u₀ hu₀ v₀ hv₀ (p.map e.symm) (by simpa using hp_ne)
        (by simpa using hp_lt) hpref0 hsuff0
  have hl' : ∀ w ∈ C', ∀ b : Fin (Fintype.card α), List.HasMaxRun b l w := by
    intro w hw b
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    rw [← e.apply_symm_apply b, List.hasMaxRun_map_of_injective e.injective]
    exact hl u hu (e.symm b)
  rw [← Finset.card_image_of_injective C hinj, maxRLLNonOverlappingCard_def]
  exact Finset.le_sup (f := Finset.card) (mem_rllNonOverlappingCodes_iff.mpr ⟨hC', hl'⟩)

lemma exists_maxRLLNonOverlappingCode (q l n : ℕ) :
    ∃ C : Finset (List (Fin q)),
      IsNonOverlapping n C ∧ (∀ w ∈ C, ∀ a : Fin q, List.HasMaxRun a l w) ∧
        C.card = maxRLLNonOverlappingCard q l n := by
  have hne : (rllNonOverlappingCodes (Fin q) l n).Nonempty :=
    ⟨∅, mem_rllNonOverlappingCodes_iff.mpr
      ⟨isNonOverlapping_iff.mpr ⟨by simp, by simp⟩, by simp⟩⟩
  obtain ⟨C, hCmem, hCmax⟩ :=
    Finset.exists_max_image (rllNonOverlappingCodes (Fin q) l n) Finset.card hne
  rcases mem_rllNonOverlappingCodes_iff.mp hCmem with ⟨hC, hl⟩
  refine ⟨C, hC, hl, le_antisymm ?_ ?_⟩
  · rw [maxRLLNonOverlappingCard_def]; exact Finset.le_sup (f := Finset.card) hCmem
  · rw [maxRLLNonOverlappingCard_def]; exact Finset.sup_le fun D hD ↦ hCmax D hD

/-! ### Smirnov and cyclic Carlitz words -/

/-- Finite set of Smirnov (Carlitz) words of length `k` over `α`, i.e., words of length `k` with
no two adjacent equal letters. -/
def smirnovWordsOfLen (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    Finset (List α) :=
  (List.wordsOfLength α k).filter (·.IsChain (· ≠ ·))

lemma smirnovWordsOfLen_def (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    smirnovWordsOfLen α k = (List.wordsOfLength α k).filter (·.IsChain (· ≠ ·)) := by rfl

@[simp, grind =] lemma mem_smirnovWordsOfLen_iff {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {w : List α} :
    w ∈ smirnovWordsOfLen α k ↔ w.length = k ∧ w.IsChain (· ≠ ·) := by
  rw [smirnovWordsOfLen_def, Finset.mem_filter, List.mem_wordsOfLength]

/-- Finite set of cyclic Carlitz words of length `k` over `α`, i.e., Smirnov words of length `k`
whose first and last symbols are distinct (so every cyclic shift is Smirnov). -/
def cyclicCarlitzWords (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    Finset (List α) :=
  (smirnovWordsOfLen α k).filter fun c ↦ c.head? ≠ c.getLast?

lemma cyclicCarlitzWords_def (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    cyclicCarlitzWords α k =
      (smirnovWordsOfLen α k).filter fun c ↦ c.head? ≠ c.getLast? := by rfl

@[simp, grind =] lemma mem_cyclicCarlitzWords_iff {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {c : List α} :
    c ∈ cyclicCarlitzWords α k ↔ c.length = k ∧ c.IsChain (· ≠ ·) ∧ c.head? ≠ c.getLast? := by
  rw [cyclicCarlitzWords_def, Finset.mem_filter, mem_smirnovWordsOfLen_iff, and_assoc]

/-- For length `k ≥ 2`, a word belongs to `cyclicCarlitzWords α k` if and only if it has length
`k` and every cyclic shift is a Smirnov word. -/
lemma mem_cyclicCarlitzWords_iff_forall_rotate {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 2 ≤ k) {w : List α} :
    w ∈ cyclicCarlitzWords α k ↔
      w.length = k ∧ ∀ r < k, (w.rotate r).IsChain (· ≠ ·) := by
  rw [mem_cyclicCarlitzWords_iff]
  constructor
  · rintro ⟨hlen, hch, hne⟩
    refine ⟨hlen, fun r hr ↦ ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simpa using hch
    · rw [List.rotate_eq_drop_append_take (by omega)]
      refine List.IsChain.append (hch.drop r) (hch.take r) fun x hx y hy ↦ ?_
      have hdrop_ne : w.drop r ≠ [] := by
        intro hnil; have := congrArg List.length hnil; simp [hlen] at this; omega
      have hx' : some x = w.getLast? := by
        rw [← Option.mem_def.mp hx]
        conv_rhs => rw [← List.take_append_drop r w]
        exact (List.getLast?_append_of_ne_nil (w.take r) hdrop_ne).symm
      have hy' : some y = w.head? := by
        rw [← Option.mem_def.mp hy]
        cases w with
        | nil => simp at hlen; omega
        | cons b ws => cases r with | zero => omega | succ r' => simp
      intro hxy
      exact hne (hy'.symm.trans ((congrArg some hxy.symm).trans hx'))
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, by simpa using hall 0 (by omega), fun heq ↦ ?_⟩
    have hrot1 := hall (k - 1) (by omega)
    rw [List.rotate_eq_drop_append_take (by omega)] at hrot1
    have hdrop1 : (w.drop (k - 1)).length = 1 := by simp [hlen]; omega
    obtain ⟨lastSym, hlast_eq⟩ := List.length_eq_one_iff.mp hdrop1
    have htake_ne : w.take (k - 1) ≠ [] := by
      intro hnil; have := congrArg List.length hnil; simp [hlen] at this; omega
    cases ht : w.take (k - 1) with
    | nil => exact htake_ne ht
    | cons firstSym rest =>
      rw [hlast_eq, ht, List.singleton_append, List.isChain_cons_cons] at hrot1
      have hhead : w.head? = some firstSym := by
        conv_lhs => rw [← List.take_append_drop (k - 1) w, ht]
        rfl
      have hlast : w.getLast? = some lastSym := by
        conv_lhs => rw [← List.take_append_drop (k - 1) w]
        rw [List.getLast?_append_of_ne_nil _ (by simp [hlast_eq]), hlast_eq]
        rfl
      rw [hhead, hlast, Option.some.injEq] at heq
      exact hrot1.1 heq.symm

private lemma head?_dropLast_of_two_le {α : Type*} {xs : List α} (h : 2 ≤ xs.length) :
    xs.dropLast.head? = xs.head? := by
  rcases xs with _ | ⟨a, _ | ⟨b, ys⟩⟩ <;> simp at h ⊢

/-- Exact count `q * (q - 1) ^ (k - 1)` of Smirnov words of length `k ≥ 1` over a finite alphabet
`α` of cardinality `q`. -/
theorem card_smirnovWordsOfLen (α : Type*) [Fintype α] [DecidableEq α] :
    ∀ {k : ℕ}, 1 ≤ k →
      (smirnovWordsOfLen α k).card = Fintype.card α * (Fintype.card α - 1) ^ (k - 1)
  | 0, hk => by omega
  | 1, _ => by
    have heq : smirnovWordsOfLen α 1 = List.wordsOfLength α 1 := by
      ext w
      simp only [mem_smirnovWordsOfLen_iff, List.mem_wordsOfLength, and_iff_left_iff_imp]
      intro hlen
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
      exact List.isChain_singleton a
    rw [heq, List.card_wordsOfLength]
    simp
  | k + 2, _ => by
    have heq : smirnovWordsOfLen α (k + 2) =
        (smirnovWordsOfLen α (k + 1)).biUnion fun w ↦
          ((Finset.univ : Finset α).filter fun a ↦ w.head? ≠ some a).image fun a ↦ a :: w := by
      ext w
      simp only [mem_smirnovWordsOfLen_iff, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlen, hch⟩
        rcases w with _ | ⟨a, _ | ⟨b, ys⟩⟩ <;>
          simp only [List.length_cons, List.length_nil] at hlen
        · omega
        · omega
        · rw [List.isChain_cons_cons] at hch
          exact ⟨b :: ys, ⟨by simp; omega, hch.2⟩, a, by simp [Ne.symm hch.1], rfl⟩
      · rintro ⟨w', ⟨hlen', hch'⟩, a, hhead, rfl⟩
        rcases w' with _ | ⟨b, ys⟩
        · simp only [List.length_nil] at hlen'; omega
        · simp only [List.head?_cons, ne_eq, Option.some.injEq] at hhead
          exact ⟨by simp [hlen'], List.isChain_cons_cons.mpr ⟨Ne.symm hhead, hch'⟩⟩
    rw [heq, Finset.card_biUnion]
    · have hterm : ∀ w ∈ smirnovWordsOfLen α (k + 1),
          (((Finset.univ : Finset α).filter fun a ↦ w.head? ≠ some a).image
            (fun a ↦ a :: w)).card = Fintype.card α - 1 := by
        intro w hw
        rw [Finset.card_image_of_injective _ (fun a₁ a₂ h ↦ (List.cons.inj h).1)]
        have hlen := (mem_smirnovWordsOfLen_iff.mp hw).1
        rcases w with _ | ⟨b, ys⟩
        · simp only [List.length_nil] at hlen; omega
        · have hf : ((Finset.univ : Finset α).filter fun a ↦ (b :: ys).head? ≠ some a) =
              (Finset.univ : Finset α).erase b := by ext a; simp [eq_comm]
          rw [hf, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        card_smirnovWordsOfLen α (by omega : 1 ≤ k + 1),
        show k + 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega, pow_succ]
      ring
    · intro w₁ _ w₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨_, _, hcons⟩
      exact hne (List.cons.inj hcons).2.symm

/-- Exact count `(q - 1) ^ k + (-1) ^ k * (q - 1)` of cyclic Carlitz words of length `k ≥ 2` over
a finite alphabet `α` of cardinality `q = Fintype.card α`. -/
theorem card_cyclicCarlitzWords (α : Type*) [Fintype α] [DecidableEq α] :
    ∀ {k : ℕ}, 2 ≤ k →
      (#(cyclicCarlitzWords α k) : ℤ) =
        ((Fintype.card α : ℤ) - 1) ^ k + (-1 : ℤ) ^ k * ((Fintype.card α : ℤ) - 1)
  | 0, hk | 1, hk => by omega
  | 2, _ => by
    have heq : cyclicCarlitzWords α 2 = smirnovWordsOfLen α 2 := by
      ext c; simp only [mem_cyclicCarlitzWords_iff, mem_smirnovWordsOfLen_iff]
      refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hlen, hch⟩ ↦ ⟨hlen, hch, ?_⟩⟩
      rcases c with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
      rw [List.isChain_cons_cons] at hch; simp [hch.1]
    rw [heq, card_smirnovWordsOfLen α (by omega : 1 ≤ 2)]
    rcases Nat.eq_zero_or_pos (Fintype.card α) with hq0 | hq1
    · simp [hq0]
    · zify [hq1]; ring
  | k + 3, _ => by
    have hk2 : 2 ≤ k + 2 := by omega
    let sameEnds := (smirnovWordsOfLen α (k + 3)).filter fun c ↦ ¬ (c.head? ≠ c.getLast?)
    have hpart : (cyclicCarlitzWords α (k + 3)).card + sameEnds.card =
        (smirnovWordsOfLen α (k + 3)).card := Finset.card_filter_add_card_filter_not _
    have hbij : sameEnds.card = (cyclicCarlitzWords α (k + 2)).card := by
      refine Finset.card_bij (fun c _ ↦ c.dropLast) ?_ ?_ ?_
      · intro c hc
        simp only [sameEnds, Finset.mem_filter, not_not, mem_smirnovWordsOfLen_iff] at hc
        rcases hc with ⟨⟨hlen, hch⟩, heq⟩
        have hc_ne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hdl_ne : c.dropLast ≠ [] := by
          intro hnil; have := congrArg List.length hnil; simp [hlen] at this
        rw [mem_cyclicCarlitzWords_iff]
        refine ⟨by simp [hlen], hch.prefix (List.dropLast_prefix c), fun hdl_eq ↦ ?_⟩
        let a := c.dropLast.getLast hdl_ne
        have hdl_last : c.dropLast.getLast? = some a := List.getLast?_eq_some_getLast hdl_ne
        have hc_head : c.head? = some a := by
          rw [← head?_dropLast_of_two_le (by omega), hdl_eq, hdl_last]
        have h1 : c = c.dropLast ++ [c.getLast hc_ne] := (List.dropLast_append_getLast hc_ne).symm
        have h2 : c.dropLast = c.dropLast.dropLast ++ [a] :=
          (List.dropLast_append_getLast hdl_ne).symm
        have h3 : c.getLast hc_ne = a := Option.some.inj
          ((List.getLast?_eq_some_getLast hc_ne).symm.trans (heq.symm.trans hc_head))
        have hc_decomp : c = c.dropLast.dropLast ++ [a, a] := by
          calc
            c = c.dropLast ++ [c.getLast hc_ne] := h1
            _ = (c.dropLast.dropLast ++ [a]) ++ [a] := by rw [h3, ← h2]
            _ = c.dropLast.dropLast ++ [a, a] := by simp [List.append_assoc]
        rw [hc_decomp] at hch
        have hpair : List.IsChain (· ≠ ·) [a, a] :=
          hch.suffix (List.suffix_append c.dropLast.dropLast [a, a])
        exact (List.isChain_cons_cons.mp hpair).1 rfl
      · intro c₁ hc₁ c₂ hc₂ hdl
        simp only [sameEnds, Finset.mem_filter, not_not, mem_smirnovWordsOfLen_iff] at hc₁ hc₂
        have hc₁_ne : c₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hc₂_ne : c₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hhead_eq : c₁.head? = c₂.head? := by
          rw [← head?_dropLast_of_two_le (by omega : 2 ≤ c₁.length),
            ← head?_dropLast_of_two_le (by omega : 2 ≤ c₂.length), hdl]
        have hlast_eq : c₁.getLast hc₁_ne = c₂.getLast hc₂_ne := Option.some.inj (by
          rw [← List.getLast?_eq_some_getLast hc₁_ne, ← List.getLast?_eq_some_getLast hc₂_ne,
            ← hc₁.2, ← hc₂.2, hhead_eq])
        rw [← List.dropLast_append_getLast hc₁_ne, ← List.dropLast_append_getLast hc₂_ne,
          hdl, hlast_eq]
      · intro c' hc'
        rw [mem_cyclicCarlitzWords_iff] at hc'
        rcases hc' with ⟨hlen', hch', hne'⟩
        have hc'_ne : c' ≠ [] := List.ne_nil_of_length_pos (by omega)
        let a := c'.head hc'_ne
        have hhead' : c'.head? = some a := List.head?_eq_some_head hc'_ne
        refine ⟨c' ++ [a], ?_, List.dropLast_concat⟩
        simp only [sameEnds, Finset.mem_filter, not_not, mem_smirnovWordsOfLen_iff]
        have hhead_new : (c' ++ [a]).head? = some a := by
          cases c' with | nil => exact absurd rfl hc'_ne | cons _ _ => exact hhead'
        refine ⟨⟨by simp [hlen'], ?_⟩, hhead_new.trans (by simp)⟩
        refine List.IsChain.append hch' (List.isChain_singleton a) fun x hx y hy ↦ ?_
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy; intro hxa; apply hne'; rw [hhead', Option.mem_def.mp hx, hxa]
    have hsm := card_smirnovWordsOfLen α (by omega : 1 ≤ k + 3)
    have hih := card_cyclicCarlitzWords α hk2
    rcases Nat.eq_zero_or_pos (Fintype.card α) with hq0 | hq1
    · have hem : cyclicCarlitzWords α (k + 3) = ∅ := by
        ext c; simp only [mem_cyclicCarlitzWords_iff, Finset.notMem_empty, iff_false]
        rintro ⟨hlen, _, _⟩
        have hne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
        have : IsEmpty α := Fintype.card_eq_zero_iff.mp hq0
        exact isEmptyElim (c.head hne)
      rw [hem, Finset.card_empty, hq0]; simp only [Nat.cast_zero, zero_sub]; ring
    · have hpartZ :
          (#(cyclicCarlitzWords α (k + 3)) : ℤ) + (#sameEnds : ℤ) =
            (#(smirnovWordsOfLen α (k + 3)) : ℤ) := by exact_mod_cast hpart
      have hbijZ : (#sameEnds : ℤ) = (#(cyclicCarlitzWords α (k + 2)) : ℤ) := by
        exact_mod_cast hbij
      have hsmZ : (#(smirnovWordsOfLen α (k + 3)) : ℤ) =
          (Fintype.card α : ℤ) * ((Fintype.card α : ℤ) - 1) ^ (k + 2) := by
        have hsm' : #(smirnovWordsOfLen α (k + 3)) =
            Fintype.card α * (Fintype.card α - 1) ^ (k + 2) := by
          simpa [show k + 3 - 1 = k + 2 by omega] using hsm
        rw [hsm']; push_cast; rw [Nat.cast_sub hq1]; norm_num
      linarith [show ((Fintype.card α : ℤ) - 1) ^ (k + 3) +
        (-1 : ℤ) ^ (k + 3) * ((Fintype.card α : ℤ) - 1) =
        (Fintype.card α : ℤ) * ((Fintype.card α : ℤ) - 1) ^ (k + 2) -
          (((Fintype.card α : ℤ) - 1) ^ (k + 2) +
            (-1 : ℤ) ^ (k + 2) * ((Fintype.card α : ℤ) - 1)) by ring]

/-! ### Alignment rotations and exact count of `cyclicRLLWords` -/

private lemma runLengths_replicate_succ_append {α : Type*} [DecidableEq α] (m : ℕ) (a : α)
    {u : List α} (hu : u.head? ≠ some a) :
    (List.replicate (m + 1) a ++ u).runLengths = (m + 1) :: u.runLengths := by
  induction m with
  | zero =>
    cases u with
    | nil => rfl
    | cons b ys =>
      simp only [List.head?_cons, ne_eq, Option.some.injEq] at hu
      simp [List.runLengths_cons_cons, Ne.symm hu]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append,
      List.runLengths_cons_cons, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← List.cons_append,
      ← List.replicate_succ, ih]

private lemma longestRun_le_iff_mem_runLengths_le {α : Type*} [DecidableEq α] (w : List α)
    (l : ℕ) : (∀ a : α, w.longestRun a ≤ l) ↔ ∀ m ∈ w.runLengths, m ≤ l := by
  suffices h : ∀ k : ℕ, ∀ w : List α, w.length = k →
      ((∀ a : α, w.longestRun a ≤ l) ↔ ∀ m ∈ w.runLengths, m ≤ l) from h w.length w rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w rfl
    cases w with
    | nil => simp
    | cons b ws =>
      let w := b :: ws
      let r := List.leadingRun b w
      have hw_pos : 0 < w.length := by simp [w]
      have hr1 : 1 ≤ r := by simp [r, w]
      obtain ⟨hrep, hu_head⟩ := eq_replicate_leadingRun_append_drop b w
      change w = List.replicate r b ++ w.drop r at hrep
      change (w.drop r).head? ≠ some b at hu_head
      have hrl : w.runLengths = r :: (w.drop r).runLengths := by
        have hr_succ : r = (r - 1) + 1 := by omega
        calc
          w.runLengths = (List.replicate r b ++ w.drop r).runLengths :=
            congrArg List.runLengths hrep
          _ = (List.replicate ((r - 1) + 1) b ++ w.drop r).runLengths := by rw [← hr_succ]
          _ = ((r - 1) + 1) :: (w.drop r).runLengths :=
            runLengths_replicate_succ_append (r - 1) b hu_head
          _ = r :: (w.drop r).runLengths := by rw [← hr_succ]
      have hdrop_lt : (w.drop r).length < w.length := by rw [List.length_drop]; omega
      have hih := ih (w.drop r).length hdrop_lt (w.drop r) rfl
      change (∀ a : α, w.longestRun a ≤ l) ↔ ∀ m ∈ w.runLengths, m ≤ l
      rw [hrl]
      constructor
      · intro hall m hm
        rcases List.mem_cons.mp hm with rfl | hmu
        · exact (List.leadingRun_le_longestRun b w).trans (hall b)
        · refine hih.mp (fun a ↦ ?_) m hmu
          calc
            (w.drop r).longestRun a ≤ (List.replicate r b ++ w.drop r).longestRun a :=
              longestRun_le_append_right a _ _
            _ = w.longestRun a := by rw [← hrep]
            _ ≤ l := hall a
      · intro hmem a
        have hr_le : r ≤ l := hmem r List.mem_cons_self
        have hu_le : (w.drop r).longestRun a ≤ l :=
          hih.mpr (fun m hm ↦ hmem m (List.mem_cons_of_mem r hm)) a
        conv_lhs => rw [hrep]
        by_cases hab : a = b
        · subst hab
          rw [longestRun_append_of_head?_ne _ hu_head, List.longestRun_replicate]
          exact max_le hr_le hu_le
        · have hlast_ne : (List.replicate r b).getLast? ≠ some a := by
            rw [← List.reverse_replicate, List.getLast?_reverse]
            cases hreq : r with
            | zero => omega
            | succ r' => simp [List.replicate_succ, Ne.symm hab]
          rw [longestRun_append_of_getLast?_ne hlast_ne]
          have hrep0 : List.longestRun a (List.replicate r b) = 0 := by
            rw [List.longestRun_eq_zero_iff, List.mem_replicate]
            rintro ⟨_, hba⟩
            exact hab hba
          rw [hrep0]
          exact max_le (Nat.zero_le l) hu_le

/-- Cyclic shift indices `r < w.length` for which the rotated word `w.rotate r` has distinct
first and last symbols (splitting `w` strictly between runs). -/
def alignedRotations {α : Type*} [DecidableEq α] (w : List α) : Finset ℕ :=
  (Finset.range w.length).filter fun r ↦ (w.rotate r).head? ≠ (w.rotate r).getLast?

lemma alignedRotations_def {α : Type*} [DecidableEq α] (w : List α) :
    alignedRotations w =
      (Finset.range w.length).filter fun r ↦ (w.rotate r).head? ≠ (w.rotate r).getLast? := by rfl

private lemma add_mod_of_lt {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show a + b = (a + b - n) + n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

lemma card_alignedRotations_rotate {α : Type*} [DecidableEq α] (w : List α) (s : ℕ) :
    (alignedRotations (w.rotate s)).card = (alignedRotations w).card := by
  cases w with
  | nil => simp [alignedRotations_def]
  | cons b ws =>
    set w := b :: ws
    have hn : 0 < w.length := by simp [w]
    refine Finset.card_bij (fun r _ ↦ (s + r) % w.length) ?_ ?_ ?_
    · intro r hr
      simp only [alignedRotations_def, Finset.mem_filter, Finset.mem_range,
        List.length_rotate] at hr ⊢
      have hrot : (w.rotate s).rotate r = w.rotate ((s + r) % w.length) := by
        rw [List.rotate_rotate, List.rotate_mod]
      exact ⟨Nat.mod_lt _ hn, hrot ▸ hr.2⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [alignedRotations_def, Finset.mem_filter, Finset.mem_range,
        List.length_rotate] at hr₁ hr₂
      have hs_lt : s % w.length < w.length := Nat.mod_lt s hn
      have hmod : (s % w.length + r₁) % w.length = (s % w.length + r₂) % w.length := by
        simpa [Nat.add_mod] using heq
      rw [add_mod_of_lt hs_lt hr₁.1, add_mod_of_lt hs_lt hr₂.1] at hmod
      split_ifs at hmod <;> omega
    · intro j hj
      simp only [alignedRotations_def, Finset.mem_filter, Finset.mem_range,
        List.length_rotate] at hj ⊢
      let r := (j + w.length - s % w.length) % w.length
      have hmod : (s + r) % w.length = j := by
        have hs_lt : s % w.length < w.length := Nat.mod_lt _ hn
        have h1 : (s + r) % w.length =
            (s % w.length + (j + w.length - s % w.length)) % w.length := by simp [r, Nat.add_mod]
        rw [h1, show s % w.length + (j + w.length - s % w.length) = j + w.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj.1]
      have hrot : (w.rotate s).rotate r = w.rotate j := by
        rw [List.rotate_rotate, ← List.rotate_mod, hmod]
      exact ⟨r, ⟨Nat.mod_lt _ hn, hrot.symm ▸ hj.2⟩, hmod⟩

private lemma one_add_card_take_drop_ne_eq_collapse_length {α : Type*} [DecidableEq α] :
    ∀ {w : List α}, w ≠ [] →
      1 + ((Finset.Ico 1 w.length).filter fun r ↦
        (w.drop r).head? ≠ (w.take r).getLast?).card = w.collapse.length
  | [], hne => absurd rfl hne
  | [a], _ => by simp
  | a :: b :: xs, _ => by
    let S := (Finset.Ico 1 (a :: b :: xs).length).filter fun r ↦
      ((a :: b :: xs).drop r).head? ≠ ((a :: b :: xs).take r).getLast?
    let T := (Finset.Ico 1 (b :: xs).length).filter fun s ↦
      ((b :: xs).drop s).head? ≠ ((b :: xs).take s).getLast?
    have hsplit : S = (if b ≠ a then {1} else ∅) ∪ T.image (· + 1) := by
      ext r
      simp only [S, T, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, Finset.mem_image,
        List.length_cons]
      constructor
      · rintro ⟨⟨hr1, hr_lt⟩, hne⟩
        rcases eq_or_lt_of_le hr1 with rfl | hr2
        · left
          have hba : b ≠ a := by simpa using hne
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hba h)]
          exact Finset.mem_singleton_self 1
        · right
          refine ⟨r - 1, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
          have hr_eq : r = (r - 1) + 1 := by omega
          have hdrop : (a :: b :: xs).drop r = (b :: xs).drop (r - 1) := by
            conv_lhs => rw [hr_eq]
            exact List.drop_succ_cons
          have htake_ne : (b :: xs).take (r - 1) ≠ [] := by
            rw [show r - 1 = (r - 2) + 1 by omega]
            exact List.cons_ne_nil _ _
          have htake :
              ((a :: b :: xs).take r).getLast? = ((b :: xs).take (r - 1)).getLast? := by
            rw [hr_eq, List.take_succ_cons]
            exact List.getLast?_cons_of_ne_nil htake_ne
          rwa [← hdrop, ← htake]
      · rintro (h1 | ⟨s, ⟨⟨hs1, hs_lt⟩, hne_s⟩, rfl⟩)
        · split_ifs at h1 with hba
          · simp only [Finset.mem_singleton] at h1
            subst h1
            exact ⟨⟨le_rfl, by omega⟩, by simp [hba]⟩
          · simp at h1
        · have htake_ne : (b :: xs).take s ≠ [] := by
            rw [show s = (s - 1) + 1 by omega]
            exact List.cons_ne_nil _ _
          have htake :
              ((a :: b :: xs).take (s + 1)).getLast? = ((b :: xs).take s).getLast? := by
            rw [List.take_succ_cons]
            exact List.getLast?_cons_of_ne_nil htake_ne
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [List.drop_succ_cons, htake]
          exact hne_s
    have hdisj : Disjoint (if b ≠ a then ({1} : Finset ℕ) else ∅) (T.image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_image] at hr2
      rcases hr2 with ⟨s, hsT, rfl⟩
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hsT).1).1
      split_ifs at hr1 <;> simp at hr1
      omega
    have hcard_S : S.card = (if b ≠ a then 1 else 0) + T.card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun x y h ↦ by omega)]
      split_ifs <;> simp
    have hih := one_add_card_take_drop_ne_eq_collapse_length (List.cons_ne_nil b xs)
    change 1 + T.card = (b :: xs).collapse.length at hih
    change 1 + S.card = (a :: b :: xs).collapse.length
    rw [hcard_S, List.collapse_cons_cons]
    by_cases hab : a = b
    · subst hab; simp [hih]
    · have hba : b ≠ a := Ne.symm hab
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hba h), ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
        List.length_cons]
      omega

lemma card_alignedRotations_of_head?_ne_getLast? {α : Type*} [DecidableEq α]
    {w : List α} (hw : w ≠ []) (hne : w.head? ≠ w.getLast?) :
    (alignedRotations w).card = w.collapse.length := by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
  have hsplit : alignedRotations w =
      insert 0 ((Finset.Ico 1 w.length).filter fun r ↦
        (w.drop r).head? ≠ (w.take r).getLast?) := by
    ext r
    simp only [alignedRotations_def, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_Ico]
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp [hpos, hne]
    · have hr1 : 1 ≤ r := hr0
      simp only [Nat.ne_of_gt hr0, false_or, hr1, true_and]
      refine and_congr_right fun hr_lt ↦ ?_
      rw [List.rotate_eq_drop_append_take hr_lt.le]
      have hdrop_ne : w.drop r ≠ [] := by
        intro hnil; have := congrArg List.length hnil; simp at this; omega
      have htake_ne : w.take r ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp [List.length_take_of_le hr_lt.le] at this
        omega
      have hh : (w.drop r ++ w.take r).head? = (w.drop r).head? := by
        cases hd : w.drop r with
        | nil => exact absurd hd hdrop_ne
        | cons _ _ => rfl
      rw [hh, List.getLast?_append_of_ne_nil (w.drop r) htake_ne]
  rw [hsplit, Finset.card_insert_of_notMem (by simp), add_comm,
    one_add_card_take_drop_ne_eq_collapse_length hw]

private lemma getLast?_take_succ {α : Type*} :
    ∀ (xs : List α) {i : ℕ}, i < xs.length → (xs.take (i + 1)).getLast? = xs[i]?
  | [], _, hi => by simp at hi
  | c :: ys, 0, _ => by simp
  | c :: ys, j + 1, hi => by
    simp only [List.length_cons] at hi
    have hne : ys.take (j + 1) ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp [List.length_take_of_le (by omega : j + 1 ≤ ys.length)] at this
    rw [List.take_succ_cons, List.getLast?_cons_of_ne_nil hne,
      getLast?_take_succ ys (by omega)]
    simp

lemma two_le_card_alignedRotations_of_two_le_collapse {α : Type*} [DecidableEq α]
    {w : List α} (hc2 : 2 ≤ w.collapse.length) : 2 ≤ (alignedRotations w).card := by
  have hw_ne : w ≠ [] := by rintro rfl; simp at hc2
  have hex : (alignedRotations w).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    cases w with
    | nil => exact hw_ne rfl
    | cons a xs =>
      set w := a :: xs
      have hall : ∀ r < w.length, (w.rotate r).head? = (w.rotate r).getLast? := by
        intro r hr
        by_contra hne
        have hmem : r ∈ alignedRotations w :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hne⟩
        rw [hem] at hmem
        simp at hmem
      have hconst : ∀ i < w.length, w[i]? = some a := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          have hrot := hall (i + 1) hi
          rw [List.rotate_eq_drop_append_take hi.le] at hrot
          have hdrop_ne : w.drop (i + 1) ≠ [] := by
            intro hnil; have := congrArg List.length hnil; simp at this; omega
          have htake_ne : w.take (i + 1) ≠ [] := List.cons_ne_nil _ _
          have hh : (w.drop (i + 1) ++ w.take (i + 1)).head? = (w.drop (i + 1)).head? := by
            cases hd : w.drop (i + 1) with
            | nil => exact absurd hd hdrop_ne
            | cons _ _ => rfl
          rw [hh, List.getLast?_append_of_ne_nil _ htake_ne, List.head?_drop,
            getLast?_take_succ w (by omega), ih (by omega)] at hrot
          exact hrot
      have hw_rep : w = List.replicate w.length a := by
        refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
        have h1 := hconst i hi1
        rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at h1
        simpa using h1
      have hcol1 := (collapse_length_eq_one_iff rfl (by simp [w])).mpr ⟨a, hw_rep⟩
      omega
  obtain ⟨r, hr⟩ := hex
  have hne_rot : (w.rotate r).head? ≠ (w.rotate r).getLast? := (Finset.mem_filter.mp hr).2
  have hw_rot_ne : w.rotate r ≠ [] := by simpa using hw_ne
  rw [← card_alignedRotations_rotate w r,
    card_alignedRotations_of_head?_ne_getLast? hw_rot_ne hne_rot]
  by_contra hlt2
  have hcol_pos : 1 ≤ (w.rotate r).collapse.length :=
    List.length_pos_of_ne_nil (by simp [List.collapse_eq_nil_iff, hw_rot_ne])
  obtain ⟨a, hrot_rep⟩ :=
    (collapse_length_eq_one_iff rfl (List.length_pos_of_ne_nil hw_rot_ne)).mp (by omega)
  rw [List.length_rotate] at hrot_rep
  have hw_rep : w = List.replicate w.length a := by
    have h1 := congrArg (·.rotate (w.length - r % w.length)) hrot_rep
    rwa [rotate_sub_mod_eq_self rfl (List.length_pos_of_ne_nil hw_ne) r,
      List.rotate_replicate] at h1
  have hcol1 := (collapse_length_eq_one_iff rfl (List.length_pos_of_ne_nil hw_ne)).mpr ⟨a, hw_rep⟩
  omega

lemma card_mono_cyclicRLLWords (α : Type*) [Fintype α] [DecidableEq α]
    {l n : ℕ} (hn : 1 ≤ n) :
    (((cyclicRLLWords α l n).filter fun w ↦ w.collapse.length = 1).card : ℤ) =
      if n ≤ l then (Fintype.card α : ℤ) else 0 := by
  let mono := (cyclicRLLWords α l n).filter fun w ↦ w.collapse.length = 1
  change (mono.card : ℤ) = if n ≤ l then (Fintype.card α : ℤ) else 0
  by_cases hnl : n ≤ l
  · simp only [hnl, ↓reduceIte]
    have heq : mono = (Finset.univ : Finset α).image fun a ↦ List.replicate n a := by
      ext w
      simp only [mono, Finset.mem_filter, mem_cyclicRLLWords_iff, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hlen, _⟩, hcol1⟩
        rcases (collapse_length_eq_one_iff hlen hn).mp hcol1 with ⟨a, ha⟩
        exact ⟨a, ha.symm⟩
      · rintro ⟨a, rfl⟩
        refine ⟨⟨List.length_replicate, ?_⟩,
          (collapse_length_eq_one_iff List.length_replicate hn).mpr ⟨a, rfl⟩⟩
        rw [hasCyclicMaxRun_iff]
        intro k _ b
        rw [List.rotate_replicate, List.hasMaxRun_def]
        by_cases hba : b = a
        · subst hba; rw [List.longestRun_replicate]; exact hnl
        · have h0 : List.longestRun b (List.replicate n a) = 0 := by
            rw [List.longestRun_eq_zero_iff, List.mem_replicate]
            rintro ⟨_, hab⟩
            exact hba hab
          omega
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by
      rw [show n = (n - 1) + 1 by omega] at h; exact (List.cons.inj h).1), Finset.card_univ]
  · simp only [hnl, ↓reduceIte]
    have hem : mono = ∅ := by
      ext w
      simp only [mono, Finset.mem_filter, mem_cyclicRLLWords_iff, Finset.notMem_empty,
        iff_false, not_and]
      rintro ⟨hlen, hcyc⟩ hcol1
      obtain ⟨a, rfl⟩ := (collapse_length_eq_one_iff hlen hn).mp hcol1
      have h0 :=
        (List.hasMaxRun_def a l ((List.replicate n a).rotate 0)).mp (hcyc 0 (by omega) a)
      rw [List.rotate_zero, List.longestRun_replicate] at h0
      omega
    rw [hem, Finset.card_empty]
    rfl

/-- Divisibility identity `k ∣ n * c(n, k, l)` for all `1 ≤ k`, proved via cyclic rotation
symmetry of bounded positive compositions. -/
theorem dvd_mul_boundedCompCount {n k l : ℕ} (hk : 1 ≤ k) :
    (k : ℤ) ∣ (n : ℤ) * boundedCompCount n k l := by
  rw [← card_boundedPosCompositions n k l]
  norm_cast
  let S := boundedPosCompositions n k l
  have hrot_mem : ∀ {K : List ℕ} (hK : K ∈ S) (r : ℕ), K.rotate r ∈ S := by
    intro K hK r
    rw [mem_boundedPosCompositions_iff] at hK ⊢
    refine ⟨by simp [hK.1], fun a ha ↦ hK.2.1 a ((List.rotate_perm K r).subset ha), ?_⟩
    rw [(List.rotate_perm K r).sum_eq, hK.2.2]
  have hsum_eq :
      ∑ r ∈ Finset.range k, ∑ K ∈ S, (K.rotate r).headD 0 =
        ∑ K ∈ S, ∑ r ∈ Finset.range k, (K.rotate r).headD 0 := Finset.sum_comm
  have hlhs :
      ∑ r ∈ Finset.range k, ∑ K ∈ S, (K.rotate r).headD 0 = k * ∑ K ∈ S, K.headD 0 := by
    have hterm : ∀ r ∈ Finset.range k,
        ∑ K ∈ S, (K.rotate r).headD 0 = ∑ K ∈ S, K.headD 0 := by
      intro r _
      refine Finset.sum_bij (fun K _ ↦ K.rotate r)
        (fun K hK ↦ hrot_mem hK r) ?_ ?_ (fun _ _ ↦ rfl)
      · intro K₁ hK₁ K₂ hK₂ heq
        have h1 := congrArg (·.rotate (k - r % k)) heq
        rwa [rotate_sub_mod_eq_self (mem_boundedPosCompositions_iff.mp hK₁).1 hk r,
          rotate_sub_mod_eq_self (mem_boundedPosCompositions_iff.mp hK₂).1 hk r] at h1
      · intro K' hK'
        refine ⟨K'.rotate (k - r % k), hrot_mem hK' _, ?_⟩
        have hlen' : K'.length = k := (mem_boundedPosCompositions_iff.mp hK').1
        have hmod : ((k - r % k) + r) % k = 0 := by
          have hr_lt : r % k < k := Nat.mod_lt _ hk
          have ha : ((k - r % k) + r) % k = ((k - r % k) + r % k) % k := by simp [Nat.add_mod]
          have hs : (k - r % k) + r % k = k := by omega
          rw [ha, hs, Nat.mod_self]
        rw [List.rotate_rotate, ← hlen', ← List.rotate_mod, hlen', hmod, List.rotate_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hrhs : ∑ K ∈ S, ∑ r ∈ Finset.range k, (K.rotate r).headD 0 = n * S.card := by
    have hterm : ∀ K ∈ S, ∑ r ∈ Finset.range k, (K.rotate r).headD 0 = n := by
      intro K hK
      obtain ⟨hlen, _, hsum⟩ := mem_boundedPosCompositions_iff.mp hK
      rw [← hlen, ← Fin.sum_univ_eq_sum_range (fun r ↦ (K.rotate r).headD 0)]
      have hidx : ∀ r : Fin K.length, (K.rotate r.1).headD 0 = K[r.1] := by
        intro r
        rw [List.rotate_eq_drop_append_take r.2.le]
        have hdrop_ne : K.drop r.1 ≠ [] := by
          intro hnil; have := congrArg List.length hnil; simp at this; omega
        cases hd : K.drop r.1 with
        | nil => exact absurd hd hdrop_ne
        | cons x xs =>
          have hget : K[r.1] = x := by
            have h1 : (K.drop r.1)[0]? = some x := by simp [hd]
            rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem r.2,
              Option.some.injEq] at h1
            exact h1
          simp [hget]
      simp_rw [hidx]
      rw [← List.sum_ofFn, List.ofFn_getElem, hsum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨∑ K ∈ S, K.headD 0, by linarith⟩

private lemma expandRuns_congr {α : Type*} {c₁ c₂ : List α} {r₁ r₂ : List ℕ}
    (hc : c₁ = c₂) (hr : r₁ = r₂) (h₁ : c₁.length ≤ r₁.length) (h₂ : c₂.length ≤ r₂.length) :
    List.expandRuns c₁ (fun t ↦ r₁[t.1]'(lt_of_lt_of_le t.2 h₁)) =
      List.expandRuns c₂ (fun t ↦ r₂[t.1]'(lt_of_lt_of_le t.2 h₂)) := by
  subst hc hr; rfl

/-- Exact count of `q`-ary words of length `n ≥ 1` whose cyclic shifts all have maximum run
length at most `l`, accounting for monochromatic words (`n ≤ l`) and cyclic wrap-around runs via
`((q - 1) ^ k + (-1) ^ k * (q - 1)) * (n * boundedCompCount n k l / k)` for `2 ≤ k ≤ n`. -/
theorem card_cyclicRLLWords_repaired (α : Type*) [Fintype α] [DecidableEq α]
    {l n : ℕ} (hn : 1 ≤ n) :
    (#(cyclicRLLWords α l n) : ℤ) =
      (if n ≤ l then (Fintype.card α : ℤ) else 0) +
        ∑ k ∈ Finset.Icc 2 n,
          (((Fintype.card α : ℤ) - 1) ^ k + (-1 : ℤ) ^ k * ((Fintype.card α : ℤ) - 1)) *
            ((n : ℤ) * boundedCompCount n k l / (k : ℤ)) := by
  let L := cyclicRLLWords α l n
  let mono := L.filter fun w ↦ w.collapse.length = 1
  let nonMono := L.filter fun w ↦ ¬ (w.collapse.length = 1)
  have hpart : mono.card + nonMono.card = L.card := Finset.card_filter_add_card_filter_not _
  have hmono_card : (mono.card : ℤ) = if n ≤ l then (Fintype.card α : ℤ) else 0 :=
    card_mono_cyclicRLLWords α hn
  have hnonMono_mem : ∀ {w : List α},
      w ∈ nonMono ↔ w.length = n ∧ hasCyclicMaxRun l w ∧ 2 ≤ w.collapse.length := by
    intro w
    simp only [nonMono, L, Finset.mem_filter, mem_cyclicRLLWords_iff]
    constructor
    · rintro ⟨⟨hlen, hcyc⟩, hne1⟩
      have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hcol_pos : 1 ≤ w.collapse.length :=
        List.length_pos_of_ne_nil (by simp [List.collapse_eq_nil_iff, hw_ne])
      exact ⟨hlen, hcyc, by omega⟩
    · rintro ⟨hlen, hcyc, hc2⟩; exact ⟨⟨hlen, hcyc⟩, by omega⟩
  let S (k : ℕ) : Finset (List α) := nonMono.filter fun w ↦ (alignedRotations w).card = k
  let B (k : ℕ) : Finset (List α) :=
    (cyclicRLLWords α l n).filter fun u ↦ u.head? ≠ u.getLast? ∧ u.collapse.length = k
  have hB_card : ∀ k ∈ Finset.Icc 2 n,
      (B k).card = (cyclicCarlitzWords α k).card * (boundedPosCompositions n k l).card := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [← Finset.card_product]
    refine Finset.card_bij (fun u _ ↦ (u.collapse, u.runLengths)) ?_ ?_ ?_
    · intro u hu
      simp only [B, Finset.mem_filter, mem_cyclicRLLWords_iff] at hu
      rcases hu with ⟨⟨hlen, hcyc⟩, hne_ends, hcol_len⟩
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [mem_cyclicCarlitzWords_iff]
        refine ⟨hcol_len, List.isChain_ne_collapse u, ?_⟩
        rwa [List.collapse_head?, List.collapse_getLast?]
      · rw [mem_boundedPosCompositions_iff]
        refine ⟨by rw [List.runLengths_length, hcol_len], fun m hm ↦ ?_,
          by rw [List.sum_runLengths, hlen]⟩
        refine ⟨List.one_le_of_mem_runLengths u hm, ?_⟩
        refine (longestRun_le_iff_mem_runLengths_le u l).mp (fun a ↦ ?_) m hm
        have h0 := (List.hasMaxRun_def a l (u.rotate 0)).mp (hcyc 0 (by omega) a)
        simpa using h0
    · intro u₁ _ u₂ _ heq
      have hpair := Prod.mk.inj heq
      calc
        u₁ = List.expandRuns u₁.collapse
            (fun t ↦ u₁.runLengths[t.1]'(by rw [List.runLengths_length]; exact t.isLt)) :=
          (List.expandRuns_runLengths u₁).symm
        _ = List.expandRuns u₂.collapse
            (fun t ↦ u₂.runLengths[t.1]'(by rw [List.runLengths_length]; exact t.isLt)) :=
          expandRuns_congr hpair.1 hpair.2 (List.runLengths_length u₁).ge
            (List.runLengths_length u₂).ge
        _ = u₂ := List.expandRuns_runLengths u₂
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hc, hK⟩
      rw [mem_cyclicCarlitzWords_iff] at hc
      rcases hc with ⟨hc_len, hc_chain, hc_ends⟩
      rw [mem_boundedPosCompositions_iff] at hK
      rcases hK with ⟨hK_len, hK_bd, hK_sum⟩
      let ρ : Fin p.1.length → ℕ := fun t ↦ p.2[t.1]'(by have := t.2; omega)
      have hρ_pos : ∀ t, 1 ≤ ρ t := fun t ↦ (hK_bd _ (List.getElem_mem _)).1
      let u := List.expandRuns p.1 ρ
      have hu_col : u.collapse = p.1 := List.collapse_expandRuns hc_chain hρ_pos
      have hu_rl : u.runLengths = p.2 := by
        rw [List.runLengths_expandRuns hc_chain hρ_pos]
        exact List.ext_getElem (by simp [hc_len, hK_len]) fun i hi1 hi2 ↦ by simp [ρ]
      have hu_ends : u.head? ≠ u.getLast? := by
        rwa [← List.collapse_head?, ← List.collapse_getLast?, hu_col]
      have hu_rll : ∀ a : α, List.HasMaxRun a l u := fun a ↦
        (List.hasMaxRun_def a l u).mpr
          ((longestRun_le_iff_mem_runLengths_le u l).mpr (fun m hm ↦ (hK_bd m (hu_rl ▸ hm)).2) a)
      refine ⟨u, ?_, Prod.ext hu_col hu_rl⟩
      simp only [B, Finset.mem_filter, mem_cyclicRLLWords_iff]
      exact ⟨⟨by rw [← List.sum_runLengths, hu_rl, hK_sum],
        hasCyclicMaxRun_of_head?_ne_getLast? hu_ends hu_rll⟩, hu_ends, by rw [hu_col, hc_len]⟩
  have hSk_rel : ∀ k ∈ Finset.Icc 2 n, k * (S k).card = n * (B k).card := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    let P := (S k ×ˢ Finset.range n).filter fun p ↦
      (p.1.rotate p.2).head? ≠ (p.1.rotate p.2).getLast?
    have hP_left : P.card = k * (S k).card := by
      have heq : P = (S k).biUnion fun w ↦ (alignedRotations w).image fun r ↦ (w, r) := by
        ext ⟨w, r⟩
        simp only [P, alignedRotations_def, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨⟨hwS, hr_lt⟩, hne⟩
          have hw_len : w.length = n := (hnonMono_mem.mp (Finset.mem_filter.mp hwS).1).1
          exact ⟨w, hwS, r, ⟨by omega, hne⟩, rfl⟩
        · rintro ⟨w', hwS, r', ⟨hr_lt, hne⟩, hpair⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          have hw_len : w'.length = n := (hnonMono_mem.mp (Finset.mem_filter.mp hwS).1).1
          exact ⟨⟨hwS, by omega⟩, hne⟩
      rw [heq, Finset.card_biUnion]
      · have hterm : ∀ w ∈ S k, ((alignedRotations w).image fun r ↦ (w, r)).card = k := by
          intro w hw
          rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ (Prod.mk.inj h).2)]
          exact (Finset.mem_filter.mp hw).2
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro w₁ _ w₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hP_right : P.card = n * (B k).card := by
      rw [← Finset.card_range n, mul_comm, ← Finset.card_product]
      refine Finset.card_bij (fun p _ ↦ (p.1.rotate p.2, p.2)) ?_ ?_ ?_
      · intro ⟨w, r⟩ hp
        simp only [P, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        rcases hp with ⟨⟨⟨hwNM, halign⟩, hr_lt⟩, hne⟩
        obtain ⟨hw_len, hw_cyc, _⟩ := hnonMono_mem.mp hwNM
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr hr_lt⟩
        simp only [B, Finset.mem_filter, mem_cyclicRLLWords_iff]
        refine ⟨⟨by simp [hw_len], (hasCyclicMaxRun_rotate_iff r).mpr hw_cyc⟩, hne, ?_⟩
        have hw_rot_ne : w.rotate r ≠ [] := by
          intro hnil; have := congrArg List.length hnil; simp [hw_len] at this; omega
        rw [← card_alignedRotations_of_head?_ne_getLast? hw_rot_ne hne,
          card_alignedRotations_rotate w r, halign]
      · intro ⟨w₁, r₁⟩ hp₁ ⟨w₂, r₂⟩ hp₂ heq
        obtain ⟨hrot, rfl⟩ := Prod.mk.inj heq
        simp only [P, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
        have h1 := congrArg (·.rotate (n - r₁ % n)) hrot
        rw [rotate_sub_mod_eq_self (hnonMono_mem.mp hp₁.1.1.1).1 hn r₁,
          rotate_sub_mod_eq_self (hnonMono_mem.mp hp₂.1.1.1).1 hn r₁] at h1
        exact Prod.ext h1 rfl
      · intro ⟨u, r⟩ hur
        rcases Finset.mem_product.mp hur with ⟨huB, hr⟩
        rw [Finset.mem_range] at hr
        simp only [B, Finset.mem_filter, mem_cyclicRLLWords_iff] at huB
        rcases huB with ⟨⟨hu_len, hu_cyc⟩, hu_ends, hu_col⟩
        let w := u.rotate (n - r)
        have hw_rot : w.rotate r = u := by
          have hs : (n - r) + r = n := by omega
          have hmod : ((n - r) + r) % n = 0 := by rw [hs, Nat.mod_self]
          rw [List.rotate_rotate, ← hu_len, ← List.rotate_mod, hu_len, hmod, List.rotate_zero]
        have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
        have halign_w : (alignedRotations w).card = k := by
          rw [← card_alignedRotations_rotate w r, hw_rot,
            card_alignedRotations_of_head?_ne_getLast? hu_ne hu_ends, hu_col]
        refine ⟨(w, r), ?_, Prod.ext hw_rot rfl⟩
        simp only [P, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨⟨hnonMono_mem.mpr ⟨by simp [w, hu_len],
          (hasCyclicMaxRun_rotate_iff (n - r)).mpr hu_cyc, ?_⟩, halign_w⟩, hr⟩, ?_⟩
        · by_contra hlt2
          have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by simp [w]; omega)
          have hcol_pos : 1 ≤ w.collapse.length :=
            List.length_pos_of_ne_nil (by simp [List.collapse_eq_nil_iff, hw_ne])
          obtain ⟨a, hw_rep⟩ :=
            (collapse_length_eq_one_iff (show w.length = n by simp [w, hu_len]) hn).mp (by omega)
          have hu_rep : u = List.replicate n a := by
            rw [← hw_rot, hw_rep, List.rotate_replicate]
          have hcol1 := (collapse_length_eq_one_iff hu_len hn).mpr ⟨a, hu_rep⟩
          omega
        · rwa [hw_rot]
    omega
  have hnonMono_part : nonMono = (Finset.Icc 2 n).biUnion S := by
    ext w
    simp only [S, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hw
      obtain ⟨hlen, _, hc2⟩ := hnonMono_mem.mp hw
      refine ⟨(alignedRotations w).card,
        ⟨two_le_card_alignedRotations_of_two_le_collapse hc2, ?_⟩, hw, rfl⟩
      exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_range, hlen])
    · rintro ⟨_, _, hw, _⟩; exact hw
  have hnonMono_card :
      (nonMono.card : ℤ) =
        ∑ k ∈ Finset.Icc 2 n,
          (((Fintype.card α : ℤ) - 1) ^ k + (-1 : ℤ) ^ k * ((Fintype.card α : ℤ) - 1)) *
            ((n : ℤ) * boundedCompCount n k l / (k : ℤ)) := by
    rw [hnonMono_part, Finset.card_biUnion]
    · push_cast
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_bounds := Finset.mem_Icc.mp hk
      have hdvd_k : (k : ℤ) ∣ (n : ℤ) * boundedCompCount n k l :=
        dvd_mul_boundedCompCount (by omega)
      have hcast_rel : ((k : ℤ) * ((S k).card : ℤ)) = (n : ℤ) * ((B k).card : ℤ) := by
        exact_mod_cast hSk_rel k hk
      have hSk_int : ((S k).card : ℤ) = ((n : ℤ) * ((B k).card : ℤ)) / (k : ℤ) := by
        rw [← hcast_rel, mul_comm, Int.mul_ediv_cancel _ (by omega)]
      rw [hSk_int, hB_card k hk]; push_cast; rw [card_boundedPosCompositions n k l]
      have hmul_assoc :
          (n : ℤ) * ((#(cyclicCarlitzWords α k) : ℤ) * boundedCompCount n k l) =
            (#(cyclicCarlitzWords α k) : ℤ) * ((n : ℤ) * boundedCompCount n k l) := by ring
      rw [hmul_assoc, Int.mul_ediv_assoc _ hdvd_k, card_cyclicCarlitzWords α hk_bounds.1]
    · intro k₁ _ k₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      exact hne ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2)
  zify at hpart; linarith

/-- Specialization of `card_cyclicRLLWords_repaired` to `l = 1` and `n ≥ 2`, where
`cyclicRLLWords α 1 n` coincides with the cyclic Carlitz words of length `n`. -/
theorem card_cyclicRLLWords_l_eq_one (α : Type*) [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 2 ≤ n) :
    (#(cyclicRLLWords α 1 n) : ℤ) =
      ((Fintype.card α : ℤ) - 1) ^ n + (-1 : ℤ) ^ n * ((Fintype.card α : ℤ) - 1) := by
  rw [card_cyclicRLLWords_repaired α (by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add]
  have hle_sum_of_le_one : ∀ L : List ℕ, (∀ b ∈ L, b ≤ 1) → L.sum ≤ L.length := by
    intro L hbd
    induction L with
    | nil => simp
    | cons a xs ih =>
      have ha1 := hbd a List.mem_cons_self
      have ih' := ih (fun b hb ↦ hbd b (List.mem_cons_of_mem a hb))
      simp only [List.sum_cons, List.length_cons]; omega
  have hzero : ∀ k ∈ Finset.Icc 2 n, k ≠ n →
      (((Fintype.card α : ℤ) - 1) ^ k + (-1 : ℤ) ^ k * ((Fintype.card α : ℤ) - 1)) *
        ((n : ℤ) * boundedCompCount n k 1 / (k : ℤ)) = 0 := by
    intro k hk _
    rw [Finset.mem_Icc] at hk
    have hem : boundedPosCompositions n k 1 = ∅ := by
      ext K; simp only [mem_boundedPosCompositions_iff, Finset.notMem_empty, iff_false]
      rintro ⟨hlen, hbd, hsum⟩
      have hle := hle_sum_of_le_one K (fun b hb ↦ (hbd b hb).2)
      omega
    have hbc : boundedCompCount n k 1 = 0 := by rw [← card_boundedPosCompositions, hem]; simp
    simp [hbc]
  rw [Finset.sum_eq_single n hzero (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hnot)]
  have hsingle : boundedPosCompositions n n 1 = {List.replicate n 1} := by
    ext K; simp only [mem_boundedPosCompositions_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, hbd, _⟩
      refine List.ext_getElem (by simp [hlen]) fun i hi1 _ ↦ ?_
      have hi_mem := List.getElem_mem hi1
      have h1 := (hbd _ hi_mem).1; have h2 := (hbd _ hi_mem).2
      simp only [List.getElem_replicate]; omega
    · rintro rfl
      exact ⟨List.length_replicate, fun a ha ↦ by rw [List.mem_replicate] at ha; omega, by simp⟩
  have hbc_n : boundedCompCount n n 1 = 1 := by rw [← card_boundedPosCompositions, hsingle]; simp
  rw [hbc_n, mul_one, Int.ediv_self (by omega), mul_one]

end Papers.arxiv_2410_18458
