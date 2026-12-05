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

public import PaperLib.Combinatorics.Enumerative.Narayana
public import PaperLib.Combinatorics.Words.RunLength
public import Papers.arxiv_2410_18458.BilottaDyck

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_18458.CyclicRunLength

/-!
# Run-Length-Restricted Dyck Words and Bilotta–Pergola–Pinzani Codes

Formalizes the restricted Dyck word sets, the run-length-restricted Bilotta–Pergola–Pinzani code
construction, and the enumerations from Section 5 (`\label{sec:balanced_rll}`, L521–L580)
of Lidija Stanovnik, Miha Moškon, and Miha Mraz, *"On maximal almost balanced non-overlapping
codes and non-overlapping codes with restricted run-lengths"* (`arXiv:2410.18458v1`), under
standard Lean axioms:

1. **Restricted Dyck words (`dyckRLLWords`, `dyckRLLHatWords`)**: balanced Dyck words of
   semilength `m` with all contiguous runs of length at most `l` (`\mathcal{D}_{2m, l}`), and the
   border-restricted subset (`\hat{\mathcal{D}}_{2m, l}`) whose leading `true`-run and trailing
   `false`-run have length at most `l - 1`.
2. **Construction 7 and Proposition 13 (`bilottaEvenRLL`)**: run-length-restricted even-length
   Dyck-path code `D_{2m+2, l}`, equivalence with the run-length filter of `bilottaEven m` for
   `1 ≤ l`, non-overlapping and polarity-balance properties, exact cardinality formulas, and the
   Table 2 sanity check `|D_{6, 2}| = 2`.
3. **Proposition 14**: exact formulas for `|\mathcal{D}_{2n, 1}| = 1`,
   `|\hat{\mathcal{D}}_{2n, 2}| = |\mathcal{D}_{2n-4, 2}|` for `2 ≤ n` (together with the sharp
   boundary `|\hat{\mathcal{D}}_{2, 2}| = 1`),
   `|\mathcal{D}_{2n, n-1}| = catalan n - 1` for `1 ≤ n`, and the sandwich inequality
   `|\mathcal{D}_{2n, l-1}| ≤ |\hat{\mathcal{D}}_{2n, l}| ≤ |\mathcal{D}_{2n, l}|`.
4. **Proposition 15 (Donaghey 1980 erratum repaired via Narayana numbers)**: bijective enumeration
   `|\mathcal{D}_{2n, 2}| = ∑_{k=0}^n N(n + 1 - k, k + 1)` via run-length pair interleaving and
   André prefix-reflection, together with concrete values for `n = 0..4` and the `n = 3`
   counterexample to L578's printed formula.

## Main declarations

- Restricted Dyck words: `dyckRLLWords`, `dyckRLLHatWords`, `dyckRLLWords_zero`,
  `dyckRLLHatWords_zero`.
- Construction 7 & Prop 13: `bilottaEvenRLLSlice`, `bilottaEvenRLLExcluded`, `bilottaEvenRLL`,
  `bilottaEvenRLL_eq_filter`, `bilottaEvenRLL_subset_bilottaEven`,
  `bilottaEvenRLL_isNonOverlapping`, `bilottaEvenRLL_isPolarityBalanced`,
  `bilottaEvenRLL_hasMaxRun`, `card_bilottaEvenRLL`, `card_bilottaEvenRLL_even`,
  `card_bilottaEvenRLL_odd`, `card_bilottaEvenRLL_two_two`.
- Prop 14 & Prop 15: `card_dyckRLLWords_one`, `card_dyckRLLHatWords_two`,
  `card_dyckRLLHatWords_one_two`, `card_dyckRLLWords_sub_one`, `card_dyckRLLWords_le_hat_le`,
  `card_dyckRLLWords_two_repaired`, `card_dyckRLLWords_two_examples`,
  `card_dyckRLLWords_two_ne_paper_three`.

## Source correspondence

Corresponds to `main.tex`:
- Restricted Dyck words `\mathcal{D}_{2n,l}` and `\hat{\mathcal{D}}_{2n,l}` (L521) —
  `dyckRLLWords`, `dyckRLLHatWords`.
- Construction 7 (`\label{construction:bilotta_rll}`, L523–L538) — `bilottaEvenRLLSlice`,
  `bilottaEvenRLLExcluded`, `bilottaEvenRLL`, `bilottaEvenRLL_eq_filter`,
  `bilottaEvenRLL_isNonOverlapping`, `bilottaEvenRLL_hasMaxRun`.
- Proposition 13 (`\label{proposition:bilotta_rll_size}`, L542–L558) — `card_bilottaEvenRLL`,
  `card_bilottaEvenRLL_even`, `card_bilottaEvenRLL_odd`.
- Proposition 14 (`\label{prop:restricted_dyck}`, L560–L573) —
  `card_dyckRLLWords_one`, `card_dyckRLLHatWords_two`, `card_dyckRLLWords_sub_one`,
  `card_dyckRLLWords_le_hat_le`.
- Proposition 15 (`\label{prop:d2n2}`, L575–L580) — `card_dyckRLLWords_two_repaired`,
  `card_dyckRLLWords_two_examples`, `card_dyckRLLWords_two_ne_paper_three`.
- Table 2 (`\label{tab:rll}`, L609) — `card_bilottaEvenRLL_two_two`.

## Formalization Notes

- Proposition 14, Eq. `\eqref{eq:1}` (L563): requires `2 ≤ n` so `2n - 4 ≥ 0`; at `n = 1` the
  border-restricted set `\hat{\mathcal{D}}_{2, 2} = {[true, false]}` has cardinality `1` without
  decomposition `[true, false] ++ b ++ [true, false]` (`card_dyckRLLHatWords_one_two`).
- Proposition 15 (`\label{prop:d2n2}`, L578): `arXiv:2410.18458v1` prints
  `\sum_{k=0}^{n-1} \frac{1}{n-k}\binom{n-k}{k+1}\binom{n-k}{k}`, which equals
  `|\mathcal{D}_{2(n-1), 2}|` rather than `|\mathcal{D}_{2n, 2}|` (at `n = 3` it gives `2 ≠ 4`);
  the exact count is `\sum_{k=0}^n N(n + 1 - k, k + 1)` (`card_dyckRLLWords_two_repaired`); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Restricted Dyck words -/

/-- Finite set of balanced binary Dyck words of semilength `m` having no contiguous run of `false`
or `true` longer than `l`. -/
def dyckRLLWords (m l : ℕ) : Finset (List Bool) :=
  (dyckBoolWords m).filter fun w ↦ List.HasMaxRun false l w ∧ List.HasMaxRun true l w

lemma dyckRLLWords_def (m l : ℕ) :
    dyckRLLWords m l =
      (dyckBoolWords m).filter fun w ↦ List.HasMaxRun false l w ∧ List.HasMaxRun true l w :=
  by rfl

@[simp, grind =] lemma mem_dyckRLLWords_iff {m l : ℕ} {w : List Bool} :
    w ∈ dyckRLLWords m l ↔
      w ∈ dyckBoolWords m ∧ List.HasMaxRun false l w ∧ List.HasMaxRun true l w := by
  rw [dyckRLLWords_def, Finset.mem_filter]

/-- Border-restricted subset of `dyckRLLWords m l` consisting of Dyck words whose leading
`true`-run and trailing `false`-run each have length at most `l - 1`. -/
def dyckRLLHatWords (m l : ℕ) : Finset (List Bool) :=
  (dyckRLLWords m l).filter fun w ↦
    List.leadingRun true w ≤ l - 1 ∧ List.leadingRun false w.reverse ≤ l - 1

lemma dyckRLLHatWords_def (m l : ℕ) :
    dyckRLLHatWords m l =
      (dyckRLLWords m l).filter fun w ↦
        List.leadingRun true w ≤ l - 1 ∧ List.leadingRun false w.reverse ≤ l - 1 := by rfl

@[simp, grind =] lemma mem_dyckRLLHatWords_iff {m l : ℕ} {w : List Bool} :
    w ∈ dyckRLLHatWords m l ↔
      w ∈ dyckRLLWords m l ∧
        List.leadingRun true w ≤ l - 1 ∧ List.leadingRun false w.reverse ≤ l - 1 := by
  rw [dyckRLLHatWords_def, Finset.mem_filter]

private lemma dyckBoolWords_zero : dyckBoolWords 0 = {[]} := by
  ext w; simp only [Finset.mem_singleton]
  refine ⟨fun hw ↦ List.eq_nil_of_length_eq_zero ?_, fun h ↦ h ▸ nil_mem_dyckBoolWords⟩
  simpa using length_of_mem_dyckBoolWords hw

private lemma dyckBoolWords_one : dyckBoolWords 1 = {[true, false]} := by
  refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
  · simp only [Finset.mem_singleton] at hw; subst hw
    simpa using replicate_append_mem_dyckBoolWords 1
  · rw [card_dyckBoolWords 1, catalan_one, Finset.card_singleton]

/-- At semilength `0`, `dyckRLLWords 0 l = {[]}` for every `l : ℕ`. -/
@[simp] lemma dyckRLLWords_zero (l : ℕ) : dyckRLLWords 0 l = {[]} := by
  ext w; simp only [mem_dyckRLLWords_iff, dyckBoolWords_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ List.hasMaxRun_nil _ _, h ▸ List.hasMaxRun_nil _ _⟩⟩

/-- At semilength `0`, `dyckRLLHatWords 0 l = {[]}` for every `l : ℕ`. -/
@[simp] lemma dyckRLLHatWords_zero (l : ℕ) : dyckRLLHatWords 0 l = {[]} := by
  ext w; simp only [mem_dyckRLLHatWords_iff, dyckRLLWords_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h], by simp [h]⟩⟩

private lemma dyckRLLWords_zero_right {m : ℕ} (hm : 1 ≤ m) : dyckRLLWords m 0 = ∅ := by
  ext w; simp only [mem_dyckRLLWords_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hw, hf, _⟩
  have hcf := count_false_of_mem_dyckBoolWords hw
  have hmem : false ∈ w := List.count_pos_iff.mp (by omega)
  have hpos : List.longestRun false w ≠ 0 := by
    rw [ne_eq, List.longestRun_eq_zero_iff]; exact fun hn ↦ hn hmem
  rw [List.hasMaxRun_def] at hf; omega

private lemma dyckRLLHatWords_zero_right {m : ℕ} (hm : 1 ≤ m) : dyckRLLHatWords m 0 = ∅ := by
  ext w; simp [mem_dyckRLLHatWords_iff, dyckRLLWords_zero_right hm]

private lemma head?_ne_some_false_of_mem_dyckBoolWords {m : ℕ} {w : List Bool}
    (hw : w ∈ dyckBoolWords m) : w.head? ≠ some false := by
  cases w with
  | nil => simp
  | cons b tl =>
    intro h; simp only [List.head?_cons, Option.some.injEq] at h; subst h
    have h1 := count_take_false_le_true_of_mem_dyckBoolWords hw 1; simp at h1

private lemma getLast?_ne_some_true_of_mem_dyckBoolWords {m : ℕ} {w : List Bool}
    (hw : w ∈ dyckBoolWords m) : w.getLast? ≠ some true := by
  cases w using List.reverseRecOn with
  | nil => simp
  | append_singleton u b =>
    intro h
    rw [List.getLast?_append_of_ne_nil u (List.cons_ne_nil b [])] at h
    simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h
    have hpref := count_take_false_le_true_of_mem_dyckBoolWords hw u.length
    rw [List.take_left] at hpref
    have ht := count_true_of_mem_dyckBoolWords hw
    have hf := count_false_of_mem_dyckBoolWords hw
    simp only [List.count_append, List.count_cons_self,
      List.count_cons_of_ne (by decide : true ≠ false), List.count_nil] at ht hf
    omega

private lemma longestRun_singleton_self (a : Bool) : List.longestRun a [a] = 1 := by
  simp [List.longestRun_cons, List.leadingRun_cons]

private lemma longestRun_false_nest_append (a b : List Bool) :
    List.longestRun false (a ++ [true] ++ b ++ [false]) =
      max (List.longestRun false a)
        (max (List.longestRun false b) (List.leadingRun false b.reverse + 1)) := by
  have heq : a ++ [true] ++ b ++ [false] = a ++ (true :: (b ++ [false])) := by
    simp [List.append_assoc]
  rw [heq, longestRun_append_of_head?_ne a (by simp), List.longestRun_cons_of_ne (by decide),
    longestRun_append false b [false], longestRun_singleton_self false,
    List.leadingRun_cons_self, List.leadingRun_nil]
  omega

private lemma longestRun_true_nest_append {i : ℕ} {a : List Bool} (b : List Bool)
    (ha : a ∈ dyckBoolWords i) :
    List.longestRun true (a ++ [true] ++ b ++ [false]) =
      max (List.longestRun true a)
        (max (List.longestRun true b) (List.leadingRun true b + 1)) := by
  have heq : a ++ [true] ++ b ++ [false] = (a ++ (true :: b)) ++ [false] := by
    simp [List.append_assoc]
  have hcons : true :: b = [true] ++ b := rfl
  rw [heq, longestRun_append_of_head?_ne (a ++ (true :: b)) (by simp),
    List.longestRun_cons_of_ne (by decide), List.longestRun_nil, Nat.max_zero,
    longestRun_append_of_getLast?_ne (getLast?_ne_some_true_of_mem_dyckBoolWords ha) (true :: b),
    hcons, longestRun_append true [true] b, longestRun_singleton_self true,
    List.reverse_singleton, List.leadingRun_cons_self, List.leadingRun_nil]
  have := List.leadingRun_le_longestRun true b
  omega

private lemma hasMaxRun_nest_append_iff {i j l : ℕ} (hl : 1 ≤ l) {a b : List Bool}
    (ha : a ∈ dyckBoolWords i) (hb : b ∈ dyckBoolWords j) :
    (List.HasMaxRun false l (a ++ [true] ++ b ++ [false]) ∧
      List.HasMaxRun true l (a ++ [true] ++ b ++ [false])) ↔
      a ∈ dyckRLLWords i l ∧ b ∈ dyckRLLHatWords j l := by
  rw [List.hasMaxRun_def, List.hasMaxRun_def, longestRun_false_nest_append a b,
    longestRun_true_nest_append b ha, mem_dyckRLLHatWords_iff, mem_dyckRLLWords_iff,
    mem_dyckRLLWords_iff, List.hasMaxRun_def, List.hasMaxRun_def, List.hasMaxRun_def,
    List.hasMaxRun_def]
  simp only [ha, hb, true_and]
  omega

/-! ### Construction 7 & Proposition 13: Run-length-restricted Bilotta even code -/

/-- The `i`th run-length-restricted Dyck-pair slice
`{a ++ [true] ++ b ++ [false] | a ∈ D_{2i, l}, b ∈ Dhat_{2(m-i), l}}`. -/
def bilottaEvenRLLSlice (m i l : ℕ) : Finset (List Bool) :=
  (dyckRLLWords i l ×ˢ dyckRLLHatWords (m - i) l).image fun p ↦ p.1 ++ [true] ++ p.2 ++ [false]

lemma bilottaEvenRLLSlice_def (m i l : ℕ) :
    bilottaEvenRLLSlice m i l =
      (dyckRLLWords i l ×ˢ dyckRLLHatWords (m - i) l).image fun p ↦
        p.1 ++ [true] ++ p.2 ++ [false] := by rfl

@[simp, grind =] lemma mem_bilottaEvenRLLSlice_iff {m i l : ℕ} {w : List Bool} :
    w ∈ bilottaEvenRLLSlice m i l ↔
      ∃ a ∈ dyckRLLWords i l, ∃ b ∈ dyckRLLHatWords (m - i) l,
        a ++ [true] ++ b ++ [false] = w := by
  simp only [bilottaEvenRLLSlice_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, heq⟩ ↦ ⟨a, ha, b, hb, heq⟩,
    fun ⟨a, ha, b, hb, heq⟩ ↦ ⟨a, b, ⟨ha, hb⟩, heq⟩⟩

/-- Excluded middle-slice subset `{[true] ++ a' ++ [false, true] ++ b' ++ [false]}` removed from
`bilottaEvenRLL m l` when `m` is odd (and empty when `m` is even). -/
def bilottaEvenRLLExcluded (m l : ℕ) : Finset (List Bool) :=
  if Odd m then
    (dyckRLLHatWords ((m - 1) / 2) l ×ˢ dyckRLLHatWords ((m - 1) / 2) l).image fun p ↦
      [true] ++ p.1 ++ [false, true] ++ p.2 ++ [false]
  else ∅

lemma bilottaEvenRLLExcluded_def (m l : ℕ) :
    bilottaEvenRLLExcluded m l =
      if Odd m then
        (dyckRLLHatWords ((m - 1) / 2) l ×ˢ dyckRLLHatWords ((m - 1) / 2) l).image fun p ↦
          [true] ++ p.1 ++ [false, true] ++ p.2 ++ [false]
      else ∅ := by rfl

lemma mem_bilottaEvenRLLExcluded_iff {m l : ℕ} {w : List Bool} :
    w ∈ bilottaEvenRLLExcluded m l ↔
      Odd m ∧ ∃ a' ∈ dyckRLLHatWords ((m - 1) / 2) l,
        ∃ b' ∈ dyckRLLHatWords ((m - 1) / 2) l,
          [true] ++ a' ++ [false, true] ++ b' ++ [false] = w := by
  rw [bilottaEvenRLLExcluded_def]
  split_ifs with hm
  · simp only [hm, true_and, Finset.mem_image, Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨a', b', ⟨ha', hb'⟩, heq⟩ ↦ ⟨a', ha', b', hb', heq⟩,
      fun ⟨a', ha', b', hb', heq⟩ ↦ ⟨a', b', ⟨ha', hb'⟩, heq⟩⟩
  · simp [hm]

/-- Run-length-restricted even-length Dyck-path code of block length `2 * m + 2` with maximum run
length `l`. -/
def bilottaEvenRLL (m l : ℕ) : Finset (List Bool) :=
  ((Finset.Icc 0 (if Even m then m / 2 else (m + 1) / 2)).biUnion
    (bilottaEvenRLLSlice m · l)) \ bilottaEvenRLLExcluded m l

lemma bilottaEvenRLL_def (m l : ℕ) :
    bilottaEvenRLL m l =
      ((Finset.Icc 0 (if Even m then m / 2 else (m + 1) / 2)).biUnion
        (bilottaEvenRLLSlice m · l)) \ bilottaEvenRLLExcluded m l := by rfl

lemma bilottaEvenRLL_eq_sdiff (m l : ℕ) :
    bilottaEvenRLL m l =
      ((Finset.Icc 0 (if Even m then m / 2 else (m + 1) / 2)).biUnion
        (bilottaEvenRLLSlice m · l)) \ bilottaEvenRLLExcluded m l := by rfl

private lemma index_le_of_mem_bilottaBound {m i : ℕ}
    (hi : i ∈ Finset.Icc 0 (if Even m then m / 2 else (m + 1) / 2)) :
    i ≤ m := by
  rw [Finset.mem_Icc] at hi
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte] at hi; omega
  · simp only [hm, ↓reduceIte] at hi
    rcases Nat.not_even_iff_odd.mp hm with ⟨r, rfl⟩; omega

private lemma dyckRLLWords_subset_dyckBoolWords (m l : ℕ) :
    dyckRLLWords m l ⊆ dyckBoolWords m := by
  rw [dyckRLLWords_def]; exact Finset.filter_subset _ _

private lemma dyckRLLHatWords_subset_dyckRLLWords (m l : ℕ) :
    dyckRLLHatWords m l ⊆ dyckRLLWords m l := by
  rw [dyckRLLHatWords_def]; exact Finset.filter_subset _ _

private lemma dyckRLLHatWords_subset_dyckBoolWords (m l : ℕ) :
    dyckRLLHatWords m l ⊆ dyckBoolWords m :=
  (dyckRLLHatWords_subset_dyckRLLWords m l).trans (dyckRLLWords_subset_dyckBoolWords m l)

private lemma bilottaEvenRLLSlice_eq_filter {m i l : ℕ} (hl : 1 ≤ l) :
    bilottaEvenRLLSlice m i l =
      (bilottaEvenSlice m i).filter fun w ↦
        List.HasMaxRun false l w ∧ List.HasMaxRun true l w := by
  ext w; rw [Finset.mem_filter, mem_bilottaEvenRLLSlice_iff, mem_bilottaEvenSlice_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have ha0 := dyckRLLWords_subset_dyckBoolWords _ _ ha
    have hb0 := dyckRLLHatWords_subset_dyckBoolWords _ _ hb
    exact ⟨⟨a, ha0, b, hb0, rfl⟩, (hasMaxRun_nest_append_iff hl ha0 hb0).mpr ⟨ha, hb⟩⟩
  · rintro ⟨⟨a, ha0, b, hb0, rfl⟩, hrun⟩
    obtain ⟨ha, hb⟩ := (hasMaxRun_nest_append_iff hl ha0 hb0).mp hrun
    exact ⟨a, ha, b, hb, rfl⟩

private lemma bilottaEvenRLLExcluded_eq_filter {m l : ℕ} (hl : 1 ≤ l) :
    bilottaEvenRLLExcluded m l =
      (bilottaEvenExcluded m).filter fun w ↦
        List.HasMaxRun false l w ∧ List.HasMaxRun true l w := by
  ext w; rw [Finset.mem_filter, mem_bilottaEvenRLLExcluded_iff, mem_bilottaEvenExcluded_iff]
  constructor
  · rintro ⟨hm, a', ha', b', hb', rfl⟩
    have ha0 := dyckRLLHatWords_subset_dyckBoolWords _ _ ha'
    have hb0 := dyckRLLHatWords_subset_dyckBoolWords _ _ hb'
    have heq : [true] ++ a' ++ [false, true] ++ b' ++ [false] =
        ([true] ++ a' ++ [false]) ++ [true] ++ b' ++ [false] := by simp [List.append_assoc]
    have ha_wrap : [true] ++ a' ++ [false] ∈ dyckRLLWords ((m - 1) / 2 + 1) l := by
      have := (hasMaxRun_nest_append_iff hl nil_mem_dyckBoolWords ha0).mpr
        ⟨by simp [dyckRLLWords_zero], ha'⟩
      simpa using mem_dyckRLLWords_iff.mpr
        ⟨by simpa using nest_mem_dyckBoolWords ha0, this.1, this.2⟩
    have hrun := (hasMaxRun_nest_append_iff hl (nest_mem_dyckBoolWords ha0) hb0).mpr
      ⟨ha_wrap, hb'⟩
    rw [← heq] at hrun
    exact ⟨⟨hm, a', ha0, b', hb0, rfl⟩, hrun⟩
  · rintro ⟨⟨hm, a', ha0, b', hb0, rfl⟩, hrun⟩
    have heq : [true] ++ a' ++ [false, true] ++ b' ++ [false] =
        ([true] ++ a' ++ [false]) ++ [true] ++ b' ++ [false] := by simp [List.append_assoc]
    rw [heq] at hrun
    obtain ⟨ha_wrap, hb'⟩ :=
      (hasMaxRun_nest_append_iff hl (nest_mem_dyckBoolWords ha0) hb0).mp hrun
    have ha_run : List.HasMaxRun false l ([] ++ [true] ++ a' ++ [false]) ∧
        List.HasMaxRun true l ([] ++ [true] ++ a' ++ [false]) := by
      simpa using (mem_dyckRLLWords_iff.mp ha_wrap).2
    obtain ⟨_, ha'⟩ := (hasMaxRun_nest_append_iff hl nil_mem_dyckBoolWords ha0).mp ha_run
    exact ⟨hm, a', ha', b', hb', rfl⟩

/-- For `1 ≤ l`, `bilottaEvenRLL m l` equals the subset of words in `bilottaEven m` whose maximum
`false`-run and `true`-run lengths are both at most `l`. -/
theorem bilottaEvenRLL_eq_filter {m l : ℕ} (hl : 1 ≤ l) :
    bilottaEvenRLL m l =
      (bilottaEven m).filter fun w ↦ List.HasMaxRun false l w ∧ List.HasMaxRun true l w := by
  ext w
  simp only [bilottaEvenRLL_eq_sdiff, bilottaEven_eq_sdiff, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_biUnion]
  have h1 : (∃ i ∈ Finset.Icc 0 (if Even m then m / 2 else (m + 1) / 2),
      w ∈ bilottaEvenRLLSlice m i l) ↔
      (∃ i ∈ Finset.Icc 0 (if Even m then m / 2 else (m + 1) / 2), w ∈ bilottaEvenSlice m i) ∧
        (List.HasMaxRun false l w ∧ List.HasMaxRun true l w) := by
    simp only [bilottaEvenRLLSlice_eq_filter hl, Finset.mem_filter]
    exact ⟨fun ⟨i, hi, hwi, hr⟩ ↦ ⟨⟨i, hi, hwi⟩, hr⟩,
      fun ⟨⟨i, hi, hwi⟩, hr⟩ ↦ ⟨i, hi, hwi, hr⟩⟩
  have h2 : w ∈ bilottaEvenRLLExcluded m l ↔
      w ∈ bilottaEvenExcluded m ∧ (List.HasMaxRun false l w ∧ List.HasMaxRun true l w) := by
    rw [bilottaEvenRLLExcluded_eq_filter hl, Finset.mem_filter]
  constructor
  · rintro ⟨hw1, hw2⟩
    obtain ⟨hmem, hrun⟩ := h1.mp hw1
    exact ⟨⟨hmem, fun hex ↦ hw2 (h2.mpr ⟨hex, hrun⟩)⟩, hrun⟩
  · rintro ⟨⟨hmem, hex⟩, hrun⟩
    exact ⟨h1.mpr ⟨hmem, hrun⟩, fun hw2 ↦ hex (h2.mp hw2).1⟩

private lemma bilottaEvenRLL_zero_right {m : ℕ} (hm : 1 ≤ m) : bilottaEvenRLL m 0 = ∅ := by
  ext w
  simp only [bilottaEvenRLL_eq_sdiff, Finset.mem_sdiff, Finset.mem_biUnion,
    mem_bilottaEvenRLLSlice_iff, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨i, hi, a, ha, b, hb, _⟩ _
  have := index_le_of_mem_bilottaBound hi
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · rw [Nat.sub_zero, dyckRLLHatWords_zero_right hm] at hb; simp at hb
  · rw [dyckRLLWords_zero_right hi_pos] at ha; simp at ha

/-- Every word in `bilottaEvenRLL m l` belongs to `bilottaEven m`. -/
theorem bilottaEvenRLL_subset_bilottaEven (m l : ℕ) :
    bilottaEvenRLL m l ⊆ bilottaEven m := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · intro w hw
      rw [bilottaEvenRLL_eq_sdiff, Finset.mem_sdiff, Finset.mem_biUnion] at hw
      rcases hw with ⟨⟨i, hi, hwi⟩, _⟩
      have hi0 : i = 0 := by have := index_le_of_mem_bilottaBound hi; omega
      subst hi0; rcases mem_bilottaEvenRLLSlice_iff.mp hwi with ⟨a, ha, b, hb, rfl⟩
      simp only [Nat.sub_zero, dyckRLLWords_zero, dyckRLLHatWords_zero,
        Finset.mem_singleton] at ha hb
      subst ha hb
      rw [bilottaEven_eq_sdiff, Finset.mem_sdiff]
      exact ⟨Finset.mem_biUnion.mpr ⟨0, by simp, mem_bilottaEvenSlice_iff.mpr
        ⟨[], nil_mem_dyckBoolWords, [], nil_mem_dyckBoolWords, rfl⟩⟩,
        by simp [bilottaEvenExcluded_def]⟩
    · rw [bilottaEvenRLL_zero_right hm_pos]; exact Finset.empty_subset _
  · rw [bilottaEvenRLL_eq_filter hl]; exact Finset.filter_subset _ _

/-- `bilottaEvenRLL m l` is a non-overlapping code of block length `2 * m + 2`. -/
theorem bilottaEvenRLL_isNonOverlapping (m l : ℕ) :
    IsNonOverlapping (2 * m + 2) (bilottaEvenRLL m l) :=
  (bilottaEven_isNonOverlapping m).subset (bilottaEvenRLL_subset_bilottaEven m l)

/-- Every codeword in `bilottaEvenRLL m l` is polarity-balanced relative to `{true}`. -/
theorem bilottaEvenRLL_isPolarityBalanced {m l : ℕ} {w : List Bool}
    (hw : w ∈ bilottaEvenRLL m l) : IsPolarityBalanced ({true} : Finset Bool) w :=
  bilottaEven_isPolarityBalanced (bilottaEvenRLL_subset_bilottaEven m l hw)

/-- For `1 ≤ l`, every codeword in `bilottaEvenRLL m l` has maximum `false`-run and `true`-run
lengths at most `l`. -/
theorem bilottaEvenRLL_hasMaxRun {m l : ℕ} (hl : 1 ≤ l) {w : List Bool}
    (hw : w ∈ bilottaEvenRLL m l) : List.HasMaxRun false l w ∧ List.HasMaxRun true l w := by
  rw [bilottaEvenRLL_eq_filter hl, Finset.mem_filter] at hw
  exact hw.2

private lemma disjoint_bilottaEvenRLLSlice {m i₁ i₂ l : ℕ}
    (hi₁ : i₁ ≤ m) (hi₂ : i₂ ≤ m) (hne : i₁ ≠ i₂) :
    Disjoint (bilottaEvenRLLSlice m i₁ l) (bilottaEvenRLLSlice m i₂ l) := by
  refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
  rcases mem_bilottaEvenRLLSlice_iff.mp hw₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases mem_bilottaEvenRLLSlice_iff.mp hw₂ with ⟨a₂, ha₂, b₂, hb₂, heq⟩
  exact hne (dyck_append_true_append_false_inj hi₁ hi₂
    (dyckRLLWords_subset_dyckBoolWords _ _ ha₁) (dyckRLLHatWords_subset_dyckBoolWords _ _ hb₁)
    (dyckRLLWords_subset_dyckBoolWords _ _ ha₂) (dyckRLLHatWords_subset_dyckBoolWords _ _ hb₂)
    heq.symm).1

private lemma card_bilottaEvenRLLSlice {m i l : ℕ} (hi : i ≤ m) :
    (bilottaEvenRLLSlice m i l).card =
      (dyckRLLWords i l).card * (dyckRLLHatWords (m - i) l).card := by
  rw [bilottaEvenRLLSlice_def, Finset.card_image_of_injOn, Finset.card_product]
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
  obtain ⟨_, rfl, rfl⟩ := dyck_append_true_append_false_inj hi hi
    (dyckRLLWords_subset_dyckBoolWords _ _ h₁.1)
    (dyckRLLHatWords_subset_dyckBoolWords _ _ h₁.2)
    (dyckRLLWords_subset_dyckBoolWords _ _ h₂.1)
    (dyckRLLHatWords_subset_dyckBoolWords _ _ h₂.2) heq
  rfl

private lemma bilottaEvenRLLExcluded_subset_slice_odd {m l : ℕ} (hm : Odd m) (hl : 1 ≤ l) :
    bilottaEvenRLLExcluded m l ⊆ bilottaEvenRLLSlice m ((m + 1) / 2) l := by
  intro w hw
  rw [bilottaEvenRLLExcluded_eq_filter hl, Finset.mem_filter] at hw
  rw [bilottaEvenRLLSlice_eq_filter hl, Finset.mem_filter]
  exact ⟨bilottaEvenExcluded_subset_slice_odd hm hw.1, hw.2⟩

private lemma card_bilottaEvenRLLExcluded_of_odd {m l : ℕ} (hm : Odd m) :
    (bilottaEvenRLLExcluded m l).card = (dyckRLLHatWords ((m - 1) / 2) l).card ^ 2 := by
  rw [bilottaEvenRLLExcluded_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  rw [Finset.card_image_of_injOn, Finset.card_product, sq]
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
  dsimp only at heq
  have h1 : [true] ++ (a₁ ++ ([false, true] ++ b₁)) =
      [true] ++ (a₂ ++ ([false, true] ++ b₂)) := by
    simpa only [List.append_assoc] using List.append_cancel_right heq
  have ha₁_len := length_of_mem_dyckBoolWords (dyckRLLHatWords_subset_dyckBoolWords _ _ h₁.1)
  have ha₂_len := length_of_mem_dyckBoolWords (dyckRLLHatWords_subset_dyckBoolWords _ _ h₂.1)
  obtain ⟨rfl, h2⟩ := List.append_inj (List.append_cancel_left h1) (ha₁_len.trans ha₂_len.symm)
  rw [List.append_cancel_left h2]

/-- Exact cardinality of `bilottaEvenRLL m l`. -/
theorem card_bilottaEvenRLL (m l : ℕ) :
    (bilottaEvenRLL m l).card =
      if Even m then
        ∑ i ∈ Finset.Icc 0 (m / 2), (dyckRLLWords i l).card * (dyckRLLHatWords (m - i) l).card
      else
        (∑ i ∈ Finset.Icc 0 ((m + 1) / 2),
          (dyckRLLWords i l).card * (dyckRLLHatWords (m - i) l).card) -
          (dyckRLLHatWords ((m - 1) / 2) l).card ^ 2 := by
  rw [bilottaEvenRLL_eq_sdiff]
  let U := Finset.Icc 0 (if Even m then m / 2 else (m + 1) / 2)
  have hbiUnion_card : (U.biUnion (bilottaEvenRLLSlice m · l)).card =
      ∑ i ∈ U, (dyckRLLWords i l).card * (dyckRLLHatWords (m - i) l).card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i hi ↦
        card_bilottaEvenRLLSlice (index_le_of_mem_bilottaBound hi)
    · exact fun _ hi₁ _ hi₂ hne ↦ disjoint_bilottaEvenRLLSlice
        (index_le_of_mem_bilottaBound hi₁) (index_le_of_mem_bilottaBound hi₂) hne
  by_cases hm : Even m
  · rw [show bilottaEvenRLLExcluded m l = ∅ by
        simp [bilottaEvenRLLExcluded_def, Nat.not_odd_iff_even.mpr hm],
      Finset.sdiff_empty, hbiUnion_card]
    simp [U, hm]
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have hm_pos : 1 ≤ m := by rcases hodd with ⟨r, rfl⟩; omega
      have hcard0 : (bilottaEvenRLL m 0).card = 0 := by
        rw [bilottaEvenRLL_zero_right hm_pos, Finset.card_empty]
      rw [← bilottaEvenRLL_eq_sdiff, hcard0, ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      have hsum0 : ∑ i ∈ Finset.Icc 0 ((m + 1) / 2),
          (dyckRLLWords i 0).card * (dyckRLLHatWords (m - i) 0).card = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have him : i ≤ m := by rcases hodd with ⟨r, rfl⟩; rw [Finset.mem_Icc] at hi; omega
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · simp [dyckRLLHatWords_zero_right hm_pos]
        · simp [dyckRLLWords_zero_right hi_pos]
      rw [hsum0, Nat.zero_sub]
    · have hsub : bilottaEvenRLLExcluded m l ⊆ U.biUnion (bilottaEvenRLLSlice m · l) :=
        (bilottaEvenRLLExcluded_subset_slice_odd hodd hl).trans
          (Finset.subset_biUnion_of_mem (bilottaEvenRLLSlice m · l) (by simp [U, hm]))
      rw [Finset.card_sdiff_of_subset hsub, hbiUnion_card,
        card_bilottaEvenRLLExcluded_of_odd hodd]
      simp [U, hm]

/-- For even `m`, `(bilottaEvenRLL m l).card` equals
`∑ i ∈ Finset.Icc 0 (m / 2), (dyckRLLWords i l).card * (dyckRLLHatWords (m - i) l).card`. -/
theorem card_bilottaEvenRLL_even {m : ℕ} (hm : Even m) (l : ℕ) :
    (bilottaEvenRLL m l).card =
      ∑ i ∈ Finset.Icc 0 (m / 2), (dyckRLLWords i l).card * (dyckRLLHatWords (m - i) l).card := by
  rw [card_bilottaEvenRLL, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

/-- For odd `m`, `(bilottaEvenRLL m l).card` equals the slice sum minus
`(dyckRLLHatWords ((m - 1) / 2) l).card ^ 2`. -/
theorem card_bilottaEvenRLL_odd {m : ℕ} (hm : Odd m) (l : ℕ) :
    (bilottaEvenRLL m l).card =
      (∑ i ∈ Finset.Icc 0 ((m + 1) / 2),
        (dyckRLLWords i l).card * (dyckRLLHatWords (m - i) l).card) -
        (dyckRLLHatWords ((m - 1) / 2) l).card ^ 2 := by
  rw [card_bilottaEvenRLL,
    ite_eq_right_iff.mpr fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hm)]

/-! ### Proposition 14: Exact enumerations and bounds for restricted Dyck words -/

private def altDyck (n : ℕ) : List Bool := (List.replicate n [true, false]).flatten

private lemma longestRun_tf (a : Bool) : List.longestRun a [true, false] = 1 := by
  cases a <;> simp [List.longestRun_cons, List.leadingRun_cons]

private lemma altDyck_mem_dyckRLLWords (n : ℕ) : altDyck n ∈ dyckRLLWords n 1 := by
  induction n with
  | zero => simp [altDyck]
  | succ n ih =>
    rw [mem_dyckRLLWords_iff] at ih ⊢; rcases ih with ⟨ih_d, ih_f, ih_t⟩
    have h1 : [true, false] ∈ dyckBoolWords 1 := by
      simpa using replicate_append_mem_dyckBoolWords 1
    have hhead : (altDyck n).head? ≠ some false := by
      cases n with | zero => simp [altDyck] | succ n => simp [altDyck, List.replicate_succ]
    rw [show altDyck (n + 1) = [true, false] ++ altDyck n by simp [altDyck, List.replicate_succ]]
    refine ⟨Nat.add_comm 1 n ▸ append_mem_dyckBoolWords h1 ih_d, ?_, ?_⟩
    · rw [List.hasMaxRun_def, longestRun_append_of_head?_ne [true, false] hhead,
        longestRun_tf false]
      rw [List.hasMaxRun_def] at ih_f; omega
    · rw [List.hasMaxRun_def, longestRun_append_of_getLast?_ne (by simp) (altDyck n),
        longestRun_tf true]
      rw [List.hasMaxRun_def] at ih_t; omega

private lemma mem_dyckBoolWords_of_cons_tf {k : ℕ} {v : List Bool}
    (h : [true, false] ++ v ∈ dyckBoolWords (k + 1)) : v ∈ dyckBoolWords k := by
  rw [mem_dyckBoolWords_iff_counts]
  have ht := count_true_of_mem_dyckBoolWords h
  have hf := count_false_of_mem_dyckBoolWords h
  simp only [List.cons_append, List.nil_append, List.count_cons_self,
    List.count_cons_of_ne (by decide : false ≠ true),
    List.count_cons_of_ne (by decide : true ≠ false)] at ht hf
  refine ⟨by omega, by omega, fun m ↦ ?_⟩
  have hp := count_take_false_le_true_of_mem_dyckBoolWords h (m + 2)
  change ((true :: false :: v).take (m + 2)).count false ≤
    ((true :: false :: v).take (m + 2)).count true at hp
  have htk : (true :: false :: v).take (m + 2) = true :: false :: v.take m := rfl
  rw [htk] at hp
  simp only [List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
    List.count_cons_of_ne (by decide : true ≠ false)] at hp
  omega

private lemma mem_dyckBoolWords_of_append_tf {k : ℕ} {v : List Bool}
    (h : v ++ [true, false] ∈ dyckBoolWords (k + 1)) : v ∈ dyckBoolWords k := by
  rw [mem_dyckBoolWords_iff_counts]
  have ht := count_true_of_mem_dyckBoolWords h
  have hf := count_false_of_mem_dyckBoolWords h
  simp only [List.count_append, List.count_cons_self,
    List.count_cons_of_ne (by decide : false ≠ true),
    List.count_cons_of_ne (by decide : true ≠ false), List.count_nil] at ht hf
  refine ⟨by omega, by omega, fun m ↦ ?_⟩
  by_cases hm : m ≤ v.length
  · have hp := count_take_false_le_true_of_mem_dyckBoolWords h m
    rwa [List.take_append_of_le_length hm] at hp
  · rw [List.take_of_length_le (by omega)]; omega

private lemma eq_altDyck_of_mem_dyckRLLWords_one :
    ∀ (n : ℕ) {w : List Bool}, w ∈ dyckRLLWords n 1 → w = altDyck n
  | 0, w, hw => by rw [dyckRLLWords_zero, Finset.mem_singleton] at hw; exact hw
  | n + 1, w, hw => by
    rw [mem_dyckRLLWords_iff] at hw; rcases hw with ⟨hw_d, hw_f, hw_t⟩
    have hw_len := length_of_mem_dyckBoolWords hw_d
    rcases w with _ | ⟨a, _ | ⟨b, w₂⟩⟩
    · simp at hw_len
    · simp at hw_len; omega
    · have ha : a = true := by
        have := head?_ne_some_false_of_mem_dyckBoolWords hw_d; cases a <;> simp_all
      subst ha
      have hb : b = false := by
        cases b
        · rfl
        · exfalso
          have hlead : 2 ≤ List.leadingRun true (true :: true :: w₂) := by
            simp [List.leadingRun_cons]
          have hle := (List.leadingRun_le_longestRun true (true :: true :: w₂)).trans
            ((List.hasMaxRun_def _ _ _).mp hw_t)
          omega
      subst hb
      have hw₂_mem : w₂ ∈ dyckRLLWords n 1 := by
        rw [mem_dyckRLLWords_iff, List.hasMaxRun_def, List.hasMaxRun_def]
        rw [List.hasMaxRun_def] at hw_f hw_t
        exact ⟨mem_dyckBoolWords_of_cons_tf hw_d,
          (longestRun_le_append_right false [true, false] w₂).trans hw_f,
          (longestRun_le_append_right true [true, false] w₂).trans hw_t⟩
      rw [show altDyck (n + 1) = [true, false] ++ altDyck n by
        simp [altDyck, List.replicate_succ]]
      exact congrArg ([true, false] ++ ·) (eq_altDyck_of_mem_dyckRLLWords_one n hw₂_mem)

/-- For every `n : ℕ`, `dyckRLLWords n 1` has cardinality `1`. -/
theorem card_dyckRLLWords_one (n : ℕ) : (dyckRLLWords n 1).card = 1 := by
  have hsing : dyckRLLWords n 1 = {altDyck n} := by
    ext w; rw [Finset.mem_singleton]
    exact ⟨eq_altDyck_of_mem_dyckRLLWords_one n, fun h ↦ h ▸ altDyck_mem_dyckRLLWords n⟩
  rw [hsing, Finset.card_singleton]

/-- At semilength `1`, `dyckRLLHatWords 1 2 = {[true, false]}` has cardinality `1` (showing that
`2 ≤ n` in `card_dyckRLLHatWords_two` is sharp). -/
theorem card_dyckRLLHatWords_one_two : (dyckRLLHatWords 1 2).card = 1 := by
  have hsing : dyckRLLHatWords 1 2 = {[true, false]} := by
    ext w; rw [mem_dyckRLLHatWords_iff, mem_dyckRLLWords_iff, dyckBoolWords_one,
      Finset.mem_singleton]
    refine ⟨fun h ↦ h.1.1, fun h ↦ ?_⟩; subst h
    refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩ <;> simp [List.hasMaxRun_def, List.longestRun_cons,
      List.leadingRun_cons]
  rw [hsing, Finset.card_singleton]

/-- For `2 ≤ n`, `(dyckRLLHatWords n 2).card = (dyckRLLWords (n - 2) 2).card`. -/
theorem card_dyckRLLHatWords_two {n : ℕ} (hn : 2 ≤ n) :
    (dyckRLLHatWords n 2).card = (dyckRLLWords (n - 2) 2).card := by
  symm
  refine Finset.card_bij (fun b _ ↦ [true, false] ++ b ++ [true, false]) ?_ ?_ ?_
  · intro b hb
    rw [mem_dyckRLLWords_iff] at hb; rcases hb with ⟨hb_d, hb_f, hb_t⟩
    have htf : [true, false] ∈ dyckBoolWords 1 := by
      simpa using replicate_append_mem_dyckBoolWords 1
    have hw_d : [true, false] ++ b ++ [true, false] ∈ dyckBoolWords n := by
      have h2 := append_mem_dyckBoolWords (append_mem_dyckBoolWords htf hb_d) htf
      rwa [show 1 + (n - 2) + 1 = n by omega] at h2
    have hbf_head : (b ++ [true, false]).head? ≠ some false := by
      cases b with | nil => simp | cons x xs =>
        simpa using head?_ne_some_false_of_mem_dyckBoolWords hb_d
    have htb_last : ([true, false] ++ b).getLast? ≠ some true := by
      cases b using List.reverseRecOn with
      | nil => simp
      | append_singleton xs x =>
        rw [List.getLast?_append_of_ne_nil [true, false] (by simp)]
        simpa using getLast?_ne_some_true_of_mem_dyckBoolWords hb_d
    have hlr_f : List.longestRun false ([true, false] ++ b ++ [true, false]) ≤ 2 := by
      rw [show [true, false] ++ b ++ [true, false] = [true, false] ++ (b ++ [true, false]) by
          rw [List.append_assoc], longestRun_append_of_head?_ne [true, false] hbf_head,
        longestRun_append_of_head?_ne b (by simp), longestRun_tf false]
      rw [List.hasMaxRun_def] at hb_f; omega
    have hlr_t : List.longestRun true ([true, false] ++ b ++ [true, false]) ≤ 2 := by
      rw [longestRun_append_of_getLast?_ne htb_last [true, false],
        longestRun_append_of_getLast?_ne (by simp) b, longestRun_tf true]
      rw [List.hasMaxRun_def] at hb_t; omega
    have hlead_t : List.leadingRun true ([true, false] ++ b ++ [true, false]) ≤ 1 := by
      change List.leadingRun true (true :: false :: (b ++ [true, false])) ≤ 1
      simp [List.leadingRun_cons]
    have hlead_f : List.leadingRun false ([true, false] ++ b ++ [true, false]).reverse ≤ 1 := by
      rw [List.reverse_append, List.reverse_append]
      change List.leadingRun false (false :: true :: (b.reverse ++ [false, true])) ≤ 1
      simp [List.leadingRun_cons]
    exact mem_dyckRLLHatWords_iff.mpr
      ⟨mem_dyckRLLWords_iff.mpr ⟨hw_d, hlr_f, hlr_t⟩, hlead_t, hlead_f⟩
  · intro b₁ _ b₂ _ heq; exact List.append_cancel_left (List.append_cancel_right heq)
  · intro w hw
    rw [mem_dyckRLLHatWords_iff, mem_dyckRLLWords_iff] at hw
    rcases hw with ⟨⟨hw_d, hw_f, hw_t⟩, hlead_t, hlead_f⟩
    have hw_len := length_of_mem_dyckBoolWords hw_d
    rcases w with _ | ⟨a₁, _ | ⟨a₂, u⟩⟩
    · simp at hw_len; omega
    · simp at hw_len; omega
    · have ha₁ : a₁ = true := by
        have := head?_ne_some_false_of_mem_dyckBoolWords hw_d; cases a₁ <;> simp_all
      subst ha₁
      have ha₂ : a₂ = false := by
        cases a₂
        · rfl
        · exfalso
          have : 2 ≤ List.leadingRun true (true :: true :: u) := by simp [List.leadingRun_cons]
          omega
      subst ha₂
      have hu_len : u.length = 2 * n - 2 := by
        simp only [List.length_cons] at hw_len; omega
      obtain ⟨v, c₁, c₂, hv_eq⟩ : ∃ v c₁ c₂, u = v ++ [c₁, c₂] := by
        match hrev : u.reverse with
        | [] => have := congrArg List.length hrev; simp [hu_len] at this; omega
        | [_] => have := congrArg List.length hrev; simp [hu_len] at this; omega
        | c₂ :: c₁ :: v' =>
          exact ⟨v'.reverse, c₁, c₂, by
            simpa [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse hrev⟩
      have hw_decomp : true :: false :: u = [true, false] ++ v ++ [c₁, c₂] := by
        rw [hv_eq]; simp
      have hc₂ : c₂ = false := by
        have hlast := getLast?_ne_some_true_of_mem_dyckBoolWords hw_d
        rw [hw_decomp, show [true, false] ++ v ++ [c₁, c₂] = ([true, false] ++ v ++ [c₁]) ++ [c₂]
          by simp, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at hlast
        cases c₂ <;> simp_all
      subst hc₂
      have hc₁ : c₁ = true := by
        rw [hw_decomp, List.reverse_append, List.reverse_append] at hlead_f
        change List.leadingRun false (false :: c₁ :: (v.reverse ++ [false, true])) ≤ 1 at hlead_f
        cases c₁
        · exfalso
          have : 2 ≤ List.leadingRun false (false :: false :: (v.reverse ++ [false, true])) := by
            simp [List.leadingRun_cons]
          omega
        · rfl
      subst hc₁
      rw [hw_decomp] at hw_d hw_f hw_t
      have hv_d : v ∈ dyckBoolWords (n - 2) := mem_dyckBoolWords_of_cons_tf
        (mem_dyckBoolWords_of_append_tf (by rwa [show n - 2 + 1 + 1 = n by omega]))
      rw [List.hasMaxRun_def] at hw_f hw_t
      refine ⟨v, mem_dyckRLLWords_iff.mpr ⟨hv_d,
        (longestRun_le_append_right false [true, false] v).trans
          ((longestRun_le_append_left false ([true, false] ++ v) [true, false]).trans hw_f),
        (longestRun_le_append_right true [true, false] v).trans
          ((longestRun_le_append_left true ([true, false] ++ v) [true, false]).trans hw_t)⟩,
        hw_decomp.symm⟩

private lemma eq_replicate_of_count_neg_zero {a : Bool} :
    ∀ {v : List Bool}, v.count (!a) = 0 → v = List.replicate v.length a
  | [], _ => rfl
  | b :: v, h => by
    simp only [List.count_cons] at h
    have hba : b = a := by cases a <;> cases b <;> simp at h ⊢
    subst hba
    simpa [List.replicate_succ] using eq_replicate_of_count_neg_zero (by omega : v.count (!b) = 0)

/-- For `1 ≤ n`, `dyckRLLWords n (n - 1)` omits only `true^n ++ false^n` from `dyckBoolWords n`,
giving cardinality `catalan n - 1`. -/
theorem card_dyckRLLWords_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (dyckRLLWords n (n - 1)).card = catalan n - 1 := by
  let singleBlock := List.replicate n true ++ List.replicate n false
  have hsingle_mem : singleBlock ∈ dyckBoolWords n := replicate_append_mem_dyckBoolWords n
  have hsingle_not : singleBlock ∉ dyckRLLWords n (n - 1) := by
    rw [mem_dyckRLLWords_iff]; rintro ⟨_, _, ht⟩; rw [List.hasMaxRun_def] at ht
    have hlead : List.leadingRun true singleBlock = n := by
      rw [leadingRun_append_of_head?_ne (List.replicate n true) (by
        simp [List.head?_replicate, show n ≠ 0 by omega]), List.leadingRun_replicate]
    have := List.leadingRun_le_longestRun true singleBlock; omega
  have herase : dyckRLLWords n (n - 1) = (dyckBoolWords n).erase singleBlock := by
    ext w; rw [Finset.mem_erase, mem_dyckRLLWords_iff]
    refine ⟨fun ⟨hw, hf, ht⟩ ↦ ⟨fun h ↦ hsingle_not (h ▸ mem_dyckRLLWords_iff.mpr ⟨hw, hf, ht⟩),
      hw⟩, fun ⟨hne, hw⟩ ↦ ⟨hw, ?_, ?_⟩⟩
    · by_contra hf; rw [List.hasMaxRun_def, not_le] at hf
      obtain ⟨u, v, heq⟩ := replicate_infix_of_lt_longestRun hf
      rw [show n - 1 + 1 = n by omega] at heq
      have hcf := count_false_of_mem_dyckBoolWords hw; rw [← heq] at hcf
      simp only [List.count_append, List.count_replicate_self] at hcf
      have hv_nil : v = [] := by
        by_contra hvn
        have hl := getLast?_ne_some_true_of_mem_dyckBoolWords hw
        rw [← heq, List.getLast?_append_of_ne_nil _ hvn,
          eq_replicate_of_count_neg_zero (a := true) (v := v)
            (by simpa using (by omega : v.count false = 0)), List.getLast?_replicate] at hl
        simp only [(List.length_pos_of_ne_nil hvn).ne', ↓reduceIte] at hl; exact hl rfl
      subst hv_nil
      have hlen := length_of_mem_dyckBoolWords hw; rw [← heq] at hlen
      simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
      have hu_rep := eq_replicate_of_count_neg_zero (a := true)
        (by simpa using (by omega : u.count false = 0))
      rw [show u.length = n by omega] at hu_rep
      exact hne (by rw [← heq, hu_rep]; simp [singleBlock])
    · by_contra ht; rw [List.hasMaxRun_def, not_le] at ht
      obtain ⟨u, v, heq⟩ := replicate_infix_of_lt_longestRun ht
      rw [show n - 1 + 1 = n by omega] at heq
      have hct := count_true_of_mem_dyckBoolWords hw; rw [← heq] at hct
      simp only [List.count_append, List.count_replicate_self] at hct
      have hu_nil : u = [] := by
        by_contra hun
        have hh := head?_ne_some_false_of_mem_dyckBoolWords hw
        rw [← heq, List.append_assoc, List.head?_append_of_ne_nil _ hun,
          eq_replicate_of_count_neg_zero (a := false) (v := u)
            (by simpa using (by omega : u.count true = 0)), List.head?_replicate] at hh
        simp only [(List.length_pos_of_ne_nil hun).ne', ↓reduceIte] at hh; exact hh rfl
      subst hu_nil
      have hlen := length_of_mem_dyckBoolWords hw; rw [← heq] at hlen
      simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
      have hv_rep := eq_replicate_of_count_neg_zero (a := false)
        (by simpa using (by omega : v.count true = 0))
      rw [show v.length = n by omega] at hv_rep
      exact hne (by rw [← heq, hv_rep]; simp [singleBlock])
  rw [herase, Finset.card_erase_of_mem hsingle_mem, card_dyckBoolWords]

/-- Sandwich inequality `(dyckRLLWords n (l - 1)).card ≤ (dyckRLLHatWords n l).card` and
`(dyckRLLHatWords n l).card ≤ (dyckRLLWords n l).card`. -/
theorem card_dyckRLLWords_le_hat_le (n l : ℕ) :
    (dyckRLLWords n (l - 1)).card ≤ (dyckRLLHatWords n l).card ∧
      (dyckRLLHatWords n l).card ≤ (dyckRLLWords n l).card := by
  refine ⟨Finset.card_le_card fun w hw ↦ ?_,
    Finset.card_le_card (dyckRLLHatWords_subset_dyckRLLWords n l)⟩
  rw [mem_dyckRLLWords_iff] at hw; rcases hw with ⟨hw_d, hw_f, hw_t⟩
  rw [List.hasMaxRun_def] at hw_f hw_t
  rw [mem_dyckRLLHatWords_iff, mem_dyckRLLWords_iff, List.hasMaxRun_def, List.hasMaxRun_def]
  exact ⟨⟨hw_d, by omega, by omega⟩, (List.leadingRun_le_longestRun true w).trans hw_t,
    (List.leadingRun_le_longestRun false w.reverse).trans
      (by simpa [longestRun_reverse] using hw_f)⟩

/-! ### Proposition 15: Exact Narayana enumeration of `dyckRLLWords n 2` -/

private def twoTrueRunsCount : List Bool → ℕ
  | [] => 0
  | true :: true :: rest => 1 + twoTrueRunsCount rest
  | _ :: rest => twoTrueRunsCount rest

private lemma two_mul_twoTrueRunsCount_le (w : List Bool) :
    2 * twoTrueRunsCount w ≤ w.count true := by
  match w with
  | [] => simp [twoTrueRunsCount]
  | [true] => simp [twoTrueRunsCount]
  | true :: true :: rest =>
    simp only [twoTrueRunsCount, List.count_cons_self]
    have := two_mul_twoTrueRunsCount_le rest; omega
  | true :: false :: rest =>
    simp only [twoTrueRunsCount, List.count_cons_self,
      List.count_cons_of_ne (by decide : false ≠ true)]
    have := two_mul_twoTrueRunsCount_le rest; omega
  | false :: rest =>
    simp only [twoTrueRunsCount, List.count_cons_of_ne (by decide : false ≠ true)]
    have := two_mul_twoTrueRunsCount_le rest; omega
termination_by w.length

private def interleaveRuns : List Bool → List Bool → List Bool
  | a :: x, b :: y =>
    (if a then [true, true] else [true]) ++
      (if b then [false, false] else [false]) ++ interleaveRuns x y
  | _, _ => []

private lemma interleaveRuns_head?_ne_some_false (x y : List Bool) :
    (interleaveRuns x y).head? ≠ some false := by
  cases x with | nil => simp [interleaveRuns] | cons a x' =>
    cases y with | nil => simp [interleaveRuns] | cons b y' => cases a <;> simp [interleaveRuns]

private lemma interleaveRuns_count_true :
    ∀ {x y : List Bool}, x.length = y.length →
      (interleaveRuns x y).count true = x.length + x.count true
  | [], [], _ => by simp [interleaveRuns]
  | a :: x, b :: y, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := interleaveRuns_count_true h
    cases a <;> cases b <;> simp [interleaveRuns, ih] <;> omega

private lemma interleaveRuns_count_false :
    ∀ {x y : List Bool}, x.length = y.length →
      (interleaveRuns x y).count false = y.length + y.count true
  | [], [], _ => by simp [interleaveRuns]
  | a :: x, b :: y, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := interleaveRuns_count_false h
    cases a <;> cases b <;> simp [interleaveRuns, ih] <;> omega

private lemma interleaveRuns_hasMaxRun :
    ∀ {x y : List Bool}, x.length = y.length →
      List.HasMaxRun false 2 (interleaveRuns x y) ∧
        List.HasMaxRun true 2 (interleaveRuns x y)
  | [], [], _ => by simp [interleaveRuns]
  | a :: x, b :: y, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := interleaveRuns_hasMaxRun h
    rw [List.hasMaxRun_def, List.hasMaxRun_def] at ih ⊢
    let ta := if a then [true, true] else [true]
    let fb := if b then [false, false] else [false]
    have hta_last : ta.getLast? = some true := by cases a <;> simp [ta]
    have hfb_head : fb.head? = some false := by cases b <;> simp [fb]
    have hfb_last : fb.getLast? = some false := by cases b <;> simp [fb]
    have hta_f : List.longestRun false ta = 0 := by cases a <;> simp [ta]
    have hfb_t : List.longestRun true fb = 0 := by cases b <;> simp [fb]
    have hta_t : List.longestRun true ta ≤ 2 := by
      cases a <;> simp [ta, List.longestRun_cons, List.leadingRun_cons]
    have hfb_f : List.longestRun false fb ≤ 2 := by
      cases b <;> simp [fb, List.longestRun_cons, List.leadingRun_cons]
    have hrun_f : List.longestRun false (interleaveRuns (a :: x) (b :: y)) ≤ 2 := by
      change List.longestRun false ((ta ++ fb) ++ interleaveRuns x y) ≤ 2
      rw [List.append_assoc, longestRun_append_of_getLast?_ne (by simp [hta_last]),
        hta_f, Nat.zero_max,
        longestRun_append_of_head?_ne fb (interleaveRuns_head?_ne_some_false x y)]
      omega
    have hrun_t : List.longestRun true (interleaveRuns (a :: x) (b :: y)) ≤ 2 := by
      change List.longestRun true ((ta ++ fb) ++ interleaveRuns x y) ≤ 2
      have htf_last : (ta ++ fb).getLast? ≠ some true := by
        rw [List.getLast?_append_of_ne_nil _ (by cases b <;> simp [fb]), hfb_last]; simp
      rw [longestRun_append_of_getLast?_ne htf_last,
        longestRun_append_of_head?_ne ta (by simp [hfb_head]), hfb_t, Nat.max_zero]
      omega
    exact ⟨hrun_f, hrun_t⟩

private lemma twoTrueRunsCount_interleaveRuns :
    ∀ {x y : List Bool}, x.length = y.length →
      twoTrueRunsCount (interleaveRuns x y) = x.count true
  | [], [], _ => by simp [interleaveRuns, twoTrueRunsCount]
  | a :: x, b :: y, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := twoTrueRunsCount_interleaveRuns h
    cases a <;> cases b <;> simp [interleaveRuns, twoTrueRunsCount, ih] <;> omega

private lemma interleaveRuns_take_append :
    ∀ (t : ℕ) {x y : List Bool}, x.length = y.length →
      interleaveRuns x y =
        interleaveRuns (x.take t) (y.take t) ++ interleaveRuns (x.drop t) (y.drop t)
  | 0, x, y, _ => by simp [interleaveRuns]
  | _ + 1, [], [], _ => by simp [interleaveRuns]
  | t + 1, a :: x, b :: y, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := interleaveRuns_take_append t h
    simp only [List.take_succ_cons, List.drop_succ_cons, interleaveRuns, List.append_assoc]
    rw [ih]

private lemma count_true_cons (c : Bool) (l : List Bool) :
    (c :: l).count true = l.count true + if c then 1 else 0 := by
  cases c <;> simp

private lemma interleaveRuns_prefix_credit :
    ∀ {x y : List Bool} (d : ℕ), x.length = y.length →
      (∀ t : ℕ, (y.take t).count true ≤ d + (x.take t).count true) →
      ∀ i : ℕ, ((interleaveRuns x y).take i).count false ≤
        d + ((interleaveRuns x y).take i).count true
  | [], [], d, _, _, i => by simp [interleaveRuns]
  | a :: x, b :: y, d, hlen, hpref, i => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    let ta := if a then [true, true] else [true]
    let fb := if b then [false, false] else [false]
    have h1 := hpref 1
    simp only [List.take_succ_cons, List.take_zero, count_true_cons, List.count_nil,
      zero_add] at h1
    have ha_t : ta.count true = 1 + (if a then 1 else 0) := by cases a <;> simp [ta]
    have ha_f : ta.count false = 0 := by cases a <;> simp [ta]
    have hb_t : fb.count true = 0 := by cases b <;> simp [fb]
    have hb_f : fb.count false = 1 + (if b then 1 else 0) := by cases b <;> simp [fb]
    let d' := d + (if a then 1 else 0) - (if b then 1 else 0)
    have hpref' : ∀ t : ℕ, (y.take t).count true ≤ d' + (x.take t).count true := fun t ↦ by
      have ht := hpref (t + 1)
      simp only [List.take_succ_cons, count_true_cons] at ht
      omega
    have ih := interleaveRuns_prefix_credit d' hlen hpref' (i - (ta ++ fb).length)
    change ((ta ++ fb ++ interleaveRuns x y).take i).count false ≤
      d + ((ta ++ fb ++ interleaveRuns x y).take i).count true
    by_cases hi1 : i ≤ ta.length
    · rw [List.append_assoc, List.take_append_of_le_length hi1]
      have hsub := (List.take_sublist i ta).count_le false
      omega
    · by_cases hi2 : i ≤ (ta ++ fb).length
      · rw [List.take_append_of_le_length hi2, List.take_append,
          List.take_of_length_le (by omega)]
        simp only [List.count_append, ha_f, ha_t, zero_add]
        have hsub := (List.take_sublist (i - ta.length) fb).count_le false
        omega
      · rw [List.take_append, List.take_of_length_le (by omega)]
        simp only [List.count_append, ha_f, ha_t, hb_f, hb_t, zero_add, add_zero]
        omega

private lemma interleaveRuns_prefix_iff {x y : List Bool} (hlen : x.length = y.length) :
    (∀ i : ℕ, ((interleaveRuns x y).take i).count false ≤
        ((interleaveRuns x y).take i).count true) ↔
      (∀ t : ℕ, (y.take t).count true ≤ (x.take t).count true) := by
  constructor
  · intro h i
    have hsp := interleaveRuns_take_append i hlen
    let k := (interleaveRuns (x.take i) (y.take i)).length
    have htk : (interleaveRuns x y).take k = interleaveRuns (x.take i) (y.take i) := by
      conv_lhs => rw [hsp]
      exact List.take_left
    have hi := h k; rw [htk] at hi
    have hlen_i : (x.take i).length = (y.take i).length := by simp [hlen]
    rw [interleaveRuns_count_false hlen_i, interleaveRuns_count_true hlen_i, hlen_i] at hi
    omega
  · intro h i; simpa using interleaveRuns_prefix_credit 0 hlen (by simpa using h) i

private lemma interleaveRuns_inj :
    ∀ {x₁ y₁ x₂ y₂ : List Bool}, x₁.length = y₁.length → x₂.length = y₂.length →
      interleaveRuns x₁ y₁ = interleaveRuns x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂
  | [], [], [], [], _, _, _ => ⟨rfl, rfl⟩
  | [], [], _ :: _, _ :: _, _, _, heq => by
    exfalso; simp only [interleaveRuns] at heq; split_ifs at heq <;> simp at heq
  | _ :: _, _ :: _, [], [], _, _, heq => by
    exfalso; simp only [interleaveRuns] at heq; split_ifs at heq <;> simp at heq
  | a₁ :: x₁, b₁ :: y₁, a₂ :: x₂, b₂ :: y₂, h₁, h₂, heq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
    have ha : a₁ = a₂ := by
      cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [interleaveRuns] at heq <;> rfl
    subst ha
    have heq' : (if b₁ then [false, false] else [false]) ++ interleaveRuns x₁ y₁ =
        (if b₂ then [false, false] else [false]) ++ interleaveRuns x₂ y₂ := by
      cases a₁ <;> simp only [interleaveRuns, List.cons_append, List.nil_append, List.cons.injEq,
        true_and, ↓reduceIte, Bool.false_eq_true] at heq <;> exact heq
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append] at heq'
        exact interleaveRuns_head?_ne_some_false x₁ y₁
          (congrArg List.head? (List.cons.inj heq').2)
      · exfalso
        simp only [↓reduceIte, List.cons_append, List.nil_append] at heq'
        exact interleaveRuns_head?_ne_some_false x₂ y₂
          (congrArg List.head? (List.cons.inj heq'.symm).2)
      · rfl
    subst hb
    have hrest : interleaveRuns x₁ y₁ = interleaveRuns x₂ y₂ := by
      cases b₁ <;> simp only [↓reduceIte, Bool.false_eq_true, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at heq' <;> exact heq'
    obtain ⟨rfl, rfl⟩ := interleaveRuns_inj h₁ h₂ hrest
    exact ⟨rfl, rfl⟩

private lemma exists_interleaveRuns_of_rll :
    ∀ (w : List Bool), w.head? ≠ some false → w.getLast? ≠ some true →
      List.HasMaxRun false 2 w → List.HasMaxRun true 2 w →
      ∃ x y : List Bool, x.length = y.length ∧ interleaveRuns x y = w
  | [], _, _, _, _ => ⟨[], [], rfl, rfl⟩
  | c :: w₁, hhead, hlast, hf, ht => by
    have hc : c = true := by cases c <;> simp_all
    subst hc
    have hw₁_ne : w₁ ≠ [] := by rintro rfl; simp at hlast
    obtain ⟨a, w', hw'_eq, hw'_head⟩ :
        ∃ a : Bool, ∃ w' : List Bool,
          true :: w₁ = (if a then [true, true] else [true]) ++ w' ∧ w'.head? ≠ some true := by
      cases w₁ with
      | nil => exact absurd rfl hw₁_ne
      | cons d w₂ =>
        cases d
        · exact ⟨false, false :: w₂, rfl, by simp⟩
        · refine ⟨true, w₂, rfl, fun hh ↦ ?_⟩
          cases w₂ with
          | nil => simp at hh
          | cons e w₃ =>
            simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
            have hlead : 3 ≤ List.leadingRun true (true :: true :: true :: w₃) := by
              simp [List.leadingRun_cons]
            have hle := (List.leadingRun_le_longestRun true _).trans
              ((List.hasMaxRun_def _ _ _).mp ht)
            omega
    have hw'_ne : w' ≠ [] := by
      intro hnil; subst hnil; rw [hw'_eq] at hlast; cases a <;> simp at hlast
    obtain ⟨b, rest, hrest_eq, hrest_head⟩ :
        ∃ b : Bool, ∃ rest : List Bool,
          w' = (if b then [false, false] else [false]) ++ rest ∧ rest.head? ≠ some false := by
      cases w' with
      | nil => exact absurd rfl hw'_ne
      | cons d w₃ =>
        have hd : d = false := by cases d <;> simp_all
        subst hd
        cases w₃ with
        | nil => exact ⟨false, [], rfl, by simp⟩
        | cons e w₄ =>
          cases e
          · refine ⟨true, w₄, rfl, fun hh ↦ ?_⟩
            cases w₄ with
            | nil => simp at hh
            | cons f w₅ =>
              simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
              have hinf : [false, false, false] <:+: true :: w₁ :=
                ⟨if a then [true, true] else [true], w₅, by rw [hw'_eq]; simp⟩
              rcases hinf with ⟨p, q, hpq⟩
              have hsub : List.longestRun false [false, false, false] ≤
                  List.longestRun false (true :: w₁) := by
                rw [← hpq]
                exact (longestRun_le_append_right false p _).trans
                  (longestRun_le_append_left false (p ++ [false, false, false]) q)
              have h3 : List.longestRun false [false, false, false] = 3 := by
                simp [List.longestRun_cons, List.leadingRun_cons]
              rw [List.hasMaxRun_def] at hf; omega
          · exact ⟨false, true :: w₄, rfl, by simp⟩
    have hdecomp : true :: w₁ =
        ((if a then [true, true] else [true]) ++ (if b then [false, false] else [false])) ++
          rest := by rw [hw'_eq, hrest_eq, List.append_assoc]
    have hrest_last : rest.getLast? ≠ some true := by
      cases rest with
      | nil => simp
      | cons r₀ rs =>
        rw [hdecomp] at hlast
        rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil r₀ rs)] at hlast
    have hrest_f : List.HasMaxRun false 2 rest := by
      rw [List.hasMaxRun_def] at hf ⊢; rw [hdecomp] at hf
      exact (longestRun_le_append_right false _ rest).trans hf
    have hrest_t : List.HasMaxRun true 2 rest := by
      rw [List.hasMaxRun_def] at ht ⊢; rw [hdecomp] at ht
      exact (longestRun_le_append_right true _ rest).trans ht
    have hrest_lt : rest.length < (true :: w₁).length := by
      have hl := congrArg List.length hdecomp
      have hpos : 1 ≤ ((if a then [true, true] else [true]) ++
          (if b then [false, false] else [false])).length := by
        cases a <;> cases b <;> decide
      rw [List.length_append] at hl; omega
    obtain ⟨x', y', hxlen, hxy⟩ :=
      exists_interleaveRuns_of_rll rest hrest_head hrest_last hrest_f hrest_t
    exact ⟨a :: x', b :: y', by simp [hxlen], by rw [interleaveRuns, hxy, hdecomp]⟩
termination_by w => w.length
decreasing_by simpa [List.length_cons] using hrest_lt

private lemma count_true_ofFn :
    ∀ (r : ℕ) (f : Fin r → Bool), (List.ofFn f).count true = ∑ i : Fin r, if f i then 1 else 0
  | 0, f => by simp
  | r + 1, f => by
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, count_true_ofFn r]
    cases f 0 <;> simp; omega

private def wordSliceCount (r k : ℕ) : Finset (List Bool) :=
  (List.wordsOfLength Bool r).filter fun x ↦ x.count true = k

private lemma mem_wordSliceCount_iff {r k : ℕ} {x : List Bool} :
    x ∈ wordSliceCount r k ↔ x.length = r ∧ x.count true = k := by
  simp [wordSliceCount, List.mem_wordsOfLength]

private lemma card_wordSliceCount (r k : ℕ) : (wordSliceCount r k).card = r.choose k := by
  have hch : r.choose k = ((Finset.univ : Finset (Fin r)).powersetCard k).card := by simp
  rw [hch]
  symm
  refine Finset.card_bij (fun S _ ↦ List.ofFn fun i : Fin r ↦ decide (i ∈ S)) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [mem_wordSliceCount_iff, List.length_ofFn, count_true_ofFn]
    exact ⟨rfl, by simpa [Finset.sum_boole] using hS.2⟩
  · intro S₁ _ S₂ _ heq; ext i
    have hget := congrArg (fun xs : List Bool ↦ xs[i.1]?) heq
    simp only [List.length_ofFn, i.2, getElem?_pos, List.getElem_ofFn, Fin.eta,
      Option.some.injEq, decide_eq_decide] at hget
    exact hget
  · intro x hx
    rw [mem_wordSliceCount_iff] at hx; rcases hx with ⟨hxlen, hxct⟩
    let S : Finset (Fin r) := Finset.univ.filter fun i ↦ x[i.1]'(by omega) = true
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, ?_⟩, ?_⟩
    · have hx_eq : x = List.ofFn fun i : Fin r ↦ x[i.1]'(by omega) := by
        subst hxlen; exact (List.ofFn_getElem (xs := x)).symm
      conv_rhs => rw [← hxct, hx_eq, count_true_ofFn]
      simp only [S, Finset.card_filter]
    · refine List.ext_getElem (by simp [hxlen]) fun i hi₁ hi₂ ↦ ?_
      simp [S]

private def allRunPairs (r k : ℕ) : Finset (List Bool × List Bool) :=
  wordSliceCount r k ×ˢ wordSliceCount r k

private def goodRunPairs (r k : ℕ) : Finset (List Bool × List Bool) :=
  (allRunPairs r k).filter fun p ↦
    ∀ t : Fin (r + 1), (p.2.take t.1).count true ≤ (p.1.take t.1).count true

private def badRunPairs (r k : ℕ) : Finset (List Bool × List Bool) :=
  (allRunPairs r k).filter fun p ↦
    ∃ t : Fin (r + 1), (p.1.take t.1).count true < (p.2.take t.1).count true

private def reflTargetPairs (r k : ℕ) : Finset (List Bool × List Bool) :=
  if 1 ≤ k then wordSliceCount r (k + 1) ×ˢ wordSliceCount r (k - 1) else ∅

private lemma take_count_true_le_iff_Fin {x y : List Bool} {r : ℕ}
    (hx : x.length = r) (hy : y.length = r) :
    (∀ t : ℕ, (y.take t).count true ≤ (x.take t).count true) ↔
      (∀ t : Fin (r + 1), (y.take t.1).count true ≤ (x.take t.1).count true) := by
  constructor
  · intro h t; exact h t.1
  · intro h t
    by_cases ht : t ≤ r
    · exact h ⟨t, by omega⟩
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      have hr := h ⟨r, Nat.lt_succ_self r⟩
      dsimp only at hr
      rwa [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hr

private def exceedSet (a b : List Bool) : Finset ℕ :=
  (Finset.Icc 0 a.length).filter fun t ↦ (a.take t).count true < (b.take t).count true

private def firstExceed (a b : List Bool) : ℕ :=
  if h : (exceedSet a b).Nonempty then (exceedSet a b).min' h else 0

private def reflectPair (p : List Bool × List Bool) : List Bool × List Bool :=
  let t₀ := firstExceed p.1 p.2
  (p.2.take t₀ ++ p.1.drop t₀, p.1.take t₀ ++ p.2.drop t₀)

private lemma take_append_take_le {α : Type*} {a b : List α} {t u : ℕ}
    (hu : u ≤ t) (ht : t ≤ a.length) :
    (a.take t ++ b).take u = a.take u := by
  rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
    min_eq_left hu]

private lemma drop_append_take_eq {α : Type*} {a b : List α} {t : ℕ} (ht : t ≤ a.length) :
    (a.take t ++ b).drop t = b := by
  rw [List.drop_append_of_le_length (by rw [List.length_take]; omega),
    List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.nil_append]

private lemma count_true_take_succ_of_lt {a : List Bool} {i : ℕ} (hi : i < a.length) :
    (a.take (i + 1)).count true = (a.take i).count true + if a[i] then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hi, List.count_append]
  cases a[i] <;> simp

private lemma firstExceed_mem {a b : List Bool} (hne : (exceedSet a b).Nonempty) :
    firstExceed a b ∈ exceedSet a b ∧ ∀ t ∈ exceedSet a b, firstExceed a b ≤ t := by
  rw [firstExceed]; split_ifs
  exact ⟨Finset.min'_mem _ hne, fun t ht ↦ Finset.min'_le _ t ht⟩

private lemma firstExceed_eq {a b : List Bool} {t₀ : ℕ}
    (ht₀ : t₀ ∈ exceedSet a b) (hmin : ∀ t ∈ exceedSet a b, t₀ ≤ t) :
    firstExceed a b = t₀ := by
  obtain ⟨h1, h2⟩ := firstExceed_mem ⟨t₀, ht₀⟩
  exact le_antisymm (h2 t₀ ht₀) (hmin _ h1)

private lemma reflectPair_at {a b : List Bool} {t₀ : ℕ} (hlen : a.length = b.length)
    (ht₀_mem : t₀ ∈ exceedSet a b) (ht₀_min : ∀ t ∈ exceedSet a b, t₀ ≤ t) :
    let a' := b.take t₀ ++ a.drop t₀
    let b' := a.take t₀ ++ b.drop t₀
    a'.length = a.length ∧ b'.length = b.length ∧
      a'.count true = a.count true + 1 ∧ b'.count true + 1 = b.count true ∧
      firstExceed b' a' = t₀ ∧
      (∃ t : Fin (b'.length + 1), (b'.take t.1).count true < (a'.take t.1).count true) ∧
      reflectPair (b', a') = (b, a) := by
  intro a' b'
  rw [exceedSet, Finset.mem_filter, Finset.mem_Icc] at ht₀_mem
  rcases ht₀_mem with ⟨⟨_, ht₀_le⟩, hlt_t₀⟩
  have ht₀_pos : 1 ≤ t₀ := by
    by_contra h0; have h0' : t₀ = 0 := by omega
    rw [h0'] at hlt_t₀; simp at hlt_t₀
  have hprev : (b.take (t₀ - 1)).count true ≤ (a.take (t₀ - 1)).count true := by
    by_contra hlt_prev
    have hm : t₀ - 1 ∈ exceedSet a b :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
    have := ht₀_min (t₀ - 1) hm; omega
  have hstep_a := count_true_take_succ_of_lt (by omega : t₀ - 1 < a.length)
  have hstep_b := count_true_take_succ_of_lt (by omega : t₀ - 1 < b.length)
  rw [show t₀ - 1 + 1 = t₀ by omega] at hstep_a hstep_b
  have heq_t₀ : (b.take t₀).count true = (a.take t₀).count true + 1 := by
    split_ifs at hstep_a hstep_b <;> omega
  have ha'_len : a'.length = a.length := by
    dsimp only [a']; rw [List.length_append, List.length_take, List.length_drop]; omega
  have hb'_len : b'.length = b.length := by
    dsimp only [b']; rw [List.length_append, List.length_take, List.length_drop]; omega
  have ha'_ct : a'.count true = a.count true + 1 := by
    have ha_sp := congrArg (List.count true) (List.take_append_drop t₀ a)
    dsimp only [a']; rw [List.count_append] at *; omega
  have hb'_ct : b'.count true + 1 = b.count true := by
    have hb_sp := congrArg (List.count true) (List.take_append_drop t₀ b)
    dsimp only [b']; rw [List.count_append] at *; omega
  have ha'_tk : ∀ t ≤ t₀, a'.take t = b.take t := fun t ht ↦
    take_append_take_le ht (by omega)
  have hb'_tk : ∀ t ≤ t₀, b'.take t = a.take t := fun t ht ↦
    take_append_take_le ht ht₀_le
  have hlt' : (b'.take t₀).count true < (a'.take t₀).count true := by
    rw [ha'_tk t₀ le_rfl, hb'_tk t₀ le_rfl]; exact hlt_t₀
  have hex' : ∃ t : Fin (b'.length + 1), (b'.take t.1).count true < (a'.take t.1).count true :=
    ⟨⟨t₀, by omega⟩, hlt'⟩
  have hfirst' : firstExceed b' a' = t₀ := by
    refine firstExceed_eq
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hlt'⟩) fun t ht ↦ ?_
    rw [exceedSet, Finset.mem_filter, Finset.mem_Icc] at ht
    by_contra hlt_t
    have htle : t < t₀ := by omega
    rw [ha'_tk t htle.le, hb'_tk t htle.le] at ht
    have hm : t ∈ exceedSet a b :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ht.2⟩
    have := ht₀_min t hm; omega
  have hswap : reflectPair (b', a') = (b, a) := by
    change (a'.take (firstExceed b' a') ++ b'.drop (firstExceed b' a'),
      b'.take (firstExceed b' a') ++ a'.drop (firstExceed b' a')) = (b, a)
    rw [hfirst', ha'_tk t₀ le_rfl, hb'_tk t₀ le_rfl,
      drop_append_take_eq ht₀_le, drop_append_take_eq (by omega : t₀ ≤ b.length),
      List.take_append_drop, List.take_append_drop]
  exact ⟨ha'_len, hb'_len, ha'_ct, hb'_ct, hfirst', hex', hswap⟩

private lemma reflectPair_spec {a b : List Bool} (hlen : a.length = b.length)
    (hex : ∃ t ∈ Finset.Icc 0 a.length, (a.take t).count true < (b.take t).count true) :
    (reflectPair (a, b)).1.length = a.length ∧
      (reflectPair (a, b)).2.length = b.length ∧
      (reflectPair (a, b)).1.count true = a.count true + 1 ∧
      (reflectPair (a, b)).2.count true + 1 = b.count true ∧
      firstExceed (reflectPair (a, b)).2 (reflectPair (a, b)).1 = firstExceed a b ∧
      (∃ t : Fin ((reflectPair (a, b)).2.length + 1),
        ((reflectPair (a, b)).2.take t.1).count true <
          ((reflectPair (a, b)).1.take t.1).count true) ∧
      reflectPair (reflectPair (a, b)).swap = (b, a) := by
  obtain ⟨t, ht, hlt⟩ := hex
  obtain ⟨hm, hmin⟩ := firstExceed_mem ⟨t, Finset.mem_filter.mpr ⟨ht, hlt⟩⟩
  exact reflectPair_at hlen hm hmin

private lemma badRunPairs_eq_sdiff (r k : ℕ) :
    goodRunPairs r k = allRunPairs r k \ badRunPairs r k := by
  ext p
  simp only [goodRunPairs, badRunPairs, Finset.mem_sdiff, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hgood⟩
    exact ⟨hp, fun ⟨_, t, hlt⟩ ↦ absurd hlt (not_lt.mpr (hgood t))⟩
  · rintro ⟨hp, hbad⟩
    refine ⟨hp, fun t ↦ ?_⟩
    by_contra hlt
    exact hbad ⟨hp, t, Nat.lt_of_not_le hlt⟩

private lemma card_badRunPairs (r k : ℕ) :
    (badRunPairs r k).card = r.choose (k + 1) * (if k = 0 then 0 else r.choose (k - 1)) := by
  by_cases hk : k = 0
  · subst hk
    have hem : badRunPairs r 0 = ∅ := by
      ext p
      simp only [badRunPairs, allRunPairs, Finset.mem_filter, Finset.mem_product,
        mem_wordSliceCount_iff, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, ⟨_, hyc⟩⟩ ⟨t, hlt⟩
      have := (List.take_sublist t.1 p.2).count_le true
      omega
    simp [hem]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hcard_refl : (reflTargetPairs r k).card = r.choose (k + 1) * r.choose (k - 1) := by
      simp [reflTargetPairs, hk1, Finset.card_product, card_wordSliceCount]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, ← hcard_refl]
    refine Finset.card_bij (fun p _ ↦ reflectPair p) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [badRunPairs, allRunPairs, Finset.mem_filter, Finset.mem_product,
        mem_wordSliceCount_iff] at hp
      rcases hp with ⟨⟨⟨hxlen, hxct⟩, ⟨hylen, hyct⟩⟩, ⟨t, hlt⟩⟩
      obtain ⟨ha'len, hb'len, ha'ct, hb'ct, _, _, _⟩ :=
        reflectPair_spec (by omega : x.length = y.length)
          ⟨t.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hlt⟩
      simp only [reflTargetPairs, hk1, ↓reduceIte, Finset.mem_product, mem_wordSliceCount_iff]
      exact ⟨⟨ha'len.trans hxlen, ha'ct.trans (congrArg (· + 1) hxct)⟩,
        ⟨hb'len.trans hylen, by omega⟩⟩
    · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
      simp only [badRunPairs, allRunPairs, Finset.mem_filter, Finset.mem_product,
        mem_wordSliceCount_iff] at hp₁ hp₂
      rcases hp₁ with ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, ⟨t₁, ht₁⟩⟩
      rcases hp₂ with ⟨⟨⟨hx2, _⟩, ⟨hy2, _⟩⟩, ⟨t₂, ht₂⟩⟩
      obtain ⟨_, _, _, _, _, _, hsw₁⟩ := reflectPair_spec (by omega : x₁.length = y₁.length)
        ⟨t₁.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ht₁⟩
      obtain ⟨_, _, _, _, _, _, hsw₂⟩ := reflectPair_spec (by omega : x₂.length = y₂.length)
        ⟨t₂.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ht₂⟩
      have hsw_eq : (y₁, x₁) = (y₂, x₂) := by rw [← hsw₁, ← hsw₂, heq]
      exact Prod.ext (congrArg Prod.snd hsw_eq) (congrArg Prod.fst hsw_eq)
    · rintro ⟨x', y'⟩ hq
      simp only [reflTargetPairs, hk1, ↓reduceIte, Finset.mem_product,
        mem_wordSliceCount_iff] at hq
      rcases hq with ⟨⟨hq1len, hq1ct⟩, ⟨hq2len, hq2ct⟩⟩
      have hex_q : ∃ t ∈ Finset.Icc 0 y'.length,
          (y'.take t).count true < (x'.take t).count true :=
        ⟨r, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]; omega⟩
      obtain ⟨ha'len, hb'len, ha'ct, hb'ct, _, ⟨t', ht'⟩, hsw⟩ :=
        reflectPair_spec (by omega : y'.length = x'.length) hex_q
      refine ⟨(reflectPair (y', x')).swap, ?_, hsw⟩
      simp only [badRunPairs, allRunPairs, Finset.mem_filter, Finset.mem_product,
        mem_wordSliceCount_iff, Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨⟨hb'len.trans hq1len, by omega⟩, ⟨ha'len.trans hq2len, by omega⟩⟩,
        ⟨⟨t'.1, by omega⟩, ht'⟩⟩

open PaperLib

private lemma card_goodRunPairs (r k : ℕ) :
    (goodRunPairs r k).card = Nat.narayanaNumber (r + 1) (k + 1) := by
  have hsub : badRunPairs r k ⊆ allRunPairs r k := Finset.filter_subset _ _
  have hall : (allRunPairs r k).card = r.choose k ^ 2 := by
    rw [allRunPairs, Finset.card_product, card_wordSliceCount, sq]
  rw [badRunPairs_eq_sdiff, Finset.card_sdiff_of_subset hsub, hall,
    card_badRunPairs, Nat.narayanaNumber_succ_succ_eq_choose_sq_sub]

private def twoRunSlice (n k : ℕ) : Finset (List Bool) :=
  (dyckRLLWords n 2).filter fun w ↦ twoTrueRunsCount w = k

private lemma card_twoRunSlice {n k : ℕ} (hk : k ≤ n) :
    (twoRunSlice n k).card = (goodRunPairs (n - k) k).card := by
  symm
  refine Finset.card_bij (fun p _ ↦ interleaveRuns p.1 p.2) ?_ ?_ ?_
  · intro p hp
    simp only [goodRunPairs, allRunPairs, Finset.mem_filter, Finset.mem_product,
      mem_wordSliceCount_iff] at hp
    rcases hp with ⟨⟨⟨hxlen, hxct⟩, ⟨hylen, hyct⟩⟩, hpref⟩
    have hxy_len : p.1.length = p.2.length := by omega
    have hw_d : interleaveRuns p.1 p.2 ∈ dyckBoolWords n := by
      rw [mem_dyckBoolWords_iff_counts]
      refine ⟨?_, ?_, ?_⟩
      · rw [interleaveRuns_count_true hxy_len, hxlen, hxct]; omega
      · rw [interleaveRuns_count_false hxy_len, hylen, hyct]; omega
      · rw [interleaveRuns_prefix_iff hxy_len]
        exact (take_count_true_le_iff_Fin hxlen hylen).mpr hpref
    obtain ⟨hf, ht⟩ := interleaveRuns_hasMaxRun hxy_len
    rw [twoRunSlice, Finset.mem_filter, mem_dyckRLLWords_iff]
    exact ⟨⟨hw_d, hf, ht⟩, by rw [twoTrueRunsCount_interleaveRuns hxy_len, hxct]⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [goodRunPairs, allRunPairs, Finset.mem_filter, Finset.mem_product,
      mem_wordSliceCount_iff] at hp₁ hp₂
    obtain ⟨h1, h2⟩ := interleaveRuns_inj
      (by omega : p₁.1.length = p₁.2.length) (by omega : p₂.1.length = p₂.2.length) heq
    exact Prod.ext h1 h2
  · intro w hw
    rw [twoRunSlice, Finset.mem_filter, mem_dyckRLLWords_iff] at hw
    rcases hw with ⟨⟨hw_d, hw_f, hw_t⟩, htw⟩
    obtain ⟨x, y, hxy_len, rfl⟩ := exists_interleaveRuns_of_rll w
      (head?_ne_some_false_of_mem_dyckBoolWords hw_d)
      (getLast?_ne_some_true_of_mem_dyckBoolWords hw_d) hw_f hw_t
    have hct := count_true_of_mem_dyckBoolWords hw_d
    have hcf := count_false_of_mem_dyckBoolWords hw_d
    rw [interleaveRuns_count_true hxy_len] at hct
    rw [interleaveRuns_count_false hxy_len] at hcf
    rw [twoTrueRunsCount_interleaveRuns hxy_len] at htw
    have hxlen : x.length = n - k := by omega
    have hylen : y.length = n - k := by omega
    have hyct : y.count true = k := by omega
    have hpref : ∀ t : ℕ, (y.take t).count true ≤ (x.take t).count true :=
      (interleaveRuns_prefix_iff hxy_len).mp (count_take_false_le_true_of_mem_dyckBoolWords hw_d)
    refine ⟨(x, y), ?_, rfl⟩
    simp only [goodRunPairs, allRunPairs, Finset.mem_filter, Finset.mem_product,
      mem_wordSliceCount_iff]
    exact ⟨⟨⟨hxlen, htw⟩, ⟨hylen, hyct⟩⟩,
      (take_count_true_le_iff_Fin hxlen hylen).mp hpref⟩

/-- Exact Narayana-sum enumeration of `dyckRLLWords n 2`:
`(dyckRLLWords n 2).card = ∑ k ∈ Finset.range (n + 1), Nat.narayanaNumber (n + 1 - k) (k + 1)`. -/
theorem card_dyckRLLWords_two_repaired (n : ℕ) :
    (dyckRLLWords n 2).card =
      ∑ k ∈ Finset.range (n + 1), Nat.narayanaNumber (n + 1 - k) (k + 1) := by
  have hpart : (dyckRLLWords n 2).card = ∑ k ∈ Finset.range (n + 1), (twoRunSlice n k).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := twoTrueRunsCount) (t := Finset.range (n + 1))]
    · rfl
    · intro w hw
      rw [Finset.mem_coe, mem_dyckRLLWords_iff] at hw
      have hct := count_true_of_mem_dyckBoolWords hw.1
      have hle := two_mul_twoTrueRunsCount_le w
      rw [Finset.mem_coe, Finset.mem_range]; omega
  rw [hpart]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [card_twoRunSlice (by omega), card_goodRunPairs, show n - k + 1 = n + 1 - k by omega]

/-- Concrete values of `(dyckRLLWords n 2).card` for `n = 0, 1, 2, 3, 4`: `1, 1, 2, 4, 8`. -/
theorem card_dyckRLLWords_two_examples :
    (dyckRLLWords 0 2).card = 1 ∧ (dyckRLLWords 1 2).card = 1 ∧
      (dyckRLLWords 2 2).card = 2 ∧ (dyckRLLWords 3 2).card = 4 ∧
      (dyckRLLWords 4 2).card = 8 := by
  simp only [card_dyckRLLWords_two_repaired]
  decide

/-- At `n = 3`, the sum printed in the paper evaluates to `2`, whereas
`(dyckRLLWords 3 2).card = 4`. -/
theorem card_dyckRLLWords_two_ne_paper_three :
    (∑ k ∈ Finset.range 3, (3 - k).choose (k + 1) * (3 - k).choose k / (3 - k)) ≠
      (dyckRLLWords 3 2).card := by
  rw [card_dyckRLLWords_two_repaired]
  decide

/-- Table 2 sanity check: `(bilottaEvenRLL 2 2).card = 2` (block length `2 * 2 + 2 = 6`, maximum
run length `2`). -/
theorem card_bilottaEvenRLL_two_two : (bilottaEvenRLL 2 2).card = 2 := by
  rw [card_bilottaEvenRLL_even (by decide) 2]
  have h1 : (dyckRLLWords 1 2).card = 1 := card_dyckRLLWords_two_examples.2.1
  have hhat1 : (dyckRLLHatWords 1 2).card = 1 := card_dyckRLLHatWords_one_two
  have hhat2 : (dyckRLLHatWords 2 2).card = 1 := by
    rw [card_dyckRLLHatWords_two (le_refl 2)]; simp
  rw [show Finset.Icc 0 (2 / 2) = {0, 1} by decide, Finset.sum_pair (by decide)]
  simp [h1, hhat1, hhat2]

end Papers.arxiv_2410_18458
