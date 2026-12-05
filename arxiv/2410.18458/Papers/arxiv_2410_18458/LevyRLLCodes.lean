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

public import Papers.arxiv_2410_18458.LevyCodes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Levy–Yaakobi Polarity-Balanced Non-Overlapping Codes with Restricted Run-Lengths

Formalizes Construction 8 (`\label{construction:levy_rll}`, L584–L587), Proposition 16
(L589–L598), and the expanded sandwich construction (L600) of Lidija Stanovnik, Miha Moškon, and
Miha Mraz, *"On maximal almost balanced non-overlapping codes and non-overlapping codes with
restricted run-lengths"* (`arXiv:2410.18458v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Construction 8 (`levyRLLCode`)**: the polarity-balanced non-overlapping `l`-RLL code
   `C(n, k, l)` of words `0^k 1 c 1` where `c` has length `n - k - 2`, `n / 2 - 2` ones (`true`),
   maximum `false`-run at most `k - 1`, and maximum `true`-run at most `l - 1`. Includes
   non-overlapping, polarity-balance, maximum run-length `l` (`k ≤ l`), emptiness for `k = 1`,
   and nonemptiness for `2 ≤ k ≤ n / 2`, `k ≤ l`.
2. **Proposition 16 (`card_levyRLLCode_eq_sum_boundedCompCount`, `card_levyRLLCode_repaired`)**:
   exact cardinality formula expressed via `boundedCompCount` and `macaulayRamp` over
   `r ∈ Finset.Icc (⌈n / (2k)⌉ - 1) (n / 2 - k)` and `i ∈ {-1, 0, 1}`, expanded triple-sum form,
   concrete evaluations matching Table 2 (`(6, 2, 2) ↦ 2`, `(6, 3, 3) ↦ 1`, `(8, 2, 2) ↦ 2`,
   `(8, 2, 3) ↦ 3`), and separation witnesses against the printed formula.
3. **Expanded sandwich (`expandedLevyRLLCode`)**: the strictly larger code relaxing interior
   `true`-runs of `c` to at most `l` while constraining leading and trailing `true`-runs of `c` to
   at most `l - 1`, proving `C(n, k, l) ⊆ expandedLevyRLLCode n k l ⊆ C(n, k, l + 1)`,
   non-overlapping, polarity-balance, maximum run-length `l`, and strict separation at
   `(8, 2, 2)` (`2 < 3`).

## Main declarations

- `Papers.arxiv_2410_18458.levyRLLCode`, `Papers.arxiv_2410_18458.levyRLLCode_def`,
  `Papers.arxiv_2410_18458.mem_levyRLLCode_iff`,
  `Papers.arxiv_2410_18458.levyRLLCode_subset_levyCode`,
  `Papers.arxiv_2410_18458.levyRLLCode_isNonOverlapping`,
  `Papers.arxiv_2410_18458.levyRLLCode_isPolarityBalanced`,
  `Papers.arxiv_2410_18458.levyRLLCode_hasMaxRun`,
  `Papers.arxiv_2410_18458.levyRLLCode_one_eq_empty`,
  `Papers.arxiv_2410_18458.levyRLLCode_nonempty`.
- `Papers.arxiv_2410_18458.card_levyRLLCode_eq_sum_boundedCompCount`,
  `Papers.arxiv_2410_18458.card_levyRLLCode_repaired`,
  `Papers.arxiv_2410_18458.card_levyRLLCode_six_two_two`,
  `Papers.arxiv_2410_18458.card_levyRLLCode_six_three_three`,
  `Papers.arxiv_2410_18458.card_levyRLLCode_eight_two_two`,
  `Papers.arxiv_2410_18458.card_levyRLLCode_eight_two_three`,
  `Papers.arxiv_2410_18458.card_levyRLLCode_errata_witness`.
- `Papers.arxiv_2410_18458.expandedLevyRLLCode`,
  `Papers.arxiv_2410_18458.expandedLevyRLLCode_def`,
  `Papers.arxiv_2410_18458.mem_expandedLevyRLLCode_iff`,
  `Papers.arxiv_2410_18458.levyRLLCode_subset_expandedLevyRLLCode`,
  `Papers.arxiv_2410_18458.expandedLevyRLLCode_subset_levyRLLCode_succ`,
  `Papers.arxiv_2410_18458.expandedLevyRLLCode_subset_levyCode`,
  `Papers.arxiv_2410_18458.expandedLevyRLLCode_isNonOverlapping`,
  `Papers.arxiv_2410_18458.expandedLevyRLLCode_isPolarityBalanced`,
  `Papers.arxiv_2410_18458.expandedLevyRLLCode_hasMaxRun`,
  `Papers.arxiv_2410_18458.card_levyRLLCode_le_expanded`,
  `Papers.arxiv_2410_18458.card_expanded_le_levyRLLCode_succ`,
  `Papers.arxiv_2410_18458.expandedLevyRLLCode_eight_two_two_card`.

## Source correspondence

Corresponds to `main.tex` (Section 5, L582–L639):
- Construction 8 (`\label{construction:levy_rll}`, L584–L587) — `levyRLLCode` and properties.
- Proposition 16 (L589–L598) and Table 2 (`\label{tab:rll}`, L602–L639) —
  `card_levyRLLCode_eq_sum_boundedCompCount`, `card_levyRLLCode_repaired`, concrete evaluations,
  and `card_levyRLLCode_errata_witness`.
- Expanded sandwich paragraph (L600) — `expandedLevyRLLCode` and sandwich/property theorems.

## Formalization Notes

In `arXiv:2410.18458v1`:
1. Construction 8 (`\label{construction:levy_rll}`, L586) and Proposition 16 (L590) require `n` to
   be even (`Even n`) for polarity balance, and Proposition 16 (L590) covers `k = 1` where
   `C(n, 1, l) = ∅` for even `n > 4`.
2. Proposition 16 (L592) writes `c(n / 2 - 2, r, l - 1)` instead of
   `c(n / 2 - 2, ⟨r + i⟩, l - 1)` with Macaulay ramp `⟨r + i⟩`, differing from `|C(n, k, l)|` at
   `(6, 2, 2)` (`2 ≠ 4`) and `(6, 3, 3)` (`1 ≠ 0`) (`card_levyRLLCode_errata_witness`).
3. Line 600 describes the initial run constraint on `c` as a zero run of length at most `l - 1`;
   since `c` is preceded by `1` in `0^k 1 c 1`, the run-length bound on `true`-runs requires `c`
   to begin (and end) with at most `l - 1` ones (`List.leadingRun true c ≤ l - 1` and
   `List.leadingRun true c.reverse ≤ l - 1`).
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Run-length helpers for framed and alternating words -/

private lemma count_true_add_count_false (w : List Bool) :
    w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp <;> omega

private lemma leadingRun_replicate_append {α : Type*} [DecidableEq α]
    (a : α) (k : ℕ) (r : List α) :
    k ≤ List.leadingRun a (List.replicate k a ++ r) := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.cons_append, List.leadingRun_cons_self]; omega

private lemma longestRun_append_right_le {α : Type*} [DecidableEq α]
    (a : α) (u v : List α) :
    List.longestRun a v ≤ List.longestRun a (u ++ v) := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [List.cons_append, List.longestRun_cons]; exact ih.trans (le_max_right _ _)

private lemma le_longestRun_of_replicate_infix {α : Type*} [DecidableEq α]
    {a : α} {k : ℕ} {l r : List α} :
    k ≤ List.longestRun a (l ++ List.replicate k a ++ r) := by
  rw [List.append_assoc]
  exact (leadingRun_replicate_append a k r).trans
    ((List.leadingRun_le_longestRun a _).trans (longestRun_append_right_le a l _))

private lemma take_leadingRun_eq_replicate (a : Bool) (u : List Bool) :
    u.take (List.leadingRun a u) = List.replicate (List.leadingRun a u) a := by
  induction u with
  | nil => simp
  | cons b u ih =>
    by_cases hba : b = a
    · subst hba
      rw [List.leadingRun_cons_self, List.take_succ_cons, List.replicate_succ]
      exact congrArg (b :: ·) ih
    · rw [List.leadingRun_cons_of_ne hba]; simp

private lemma leadingRun_reverse_le_longestRun (a : Bool) (w : List Bool) :
    List.leadingRun a w.reverse ≤ List.longestRun a w := by
  let m := List.leadingRun a w.reverse
  have htake : w.reverse.take m = List.replicate m a := take_leadingRun_eq_replicate a w.reverse
  have hrev_eq : List.replicate m a ++ w.reverse.drop m = w.reverse := by
    rw [← htake, List.take_append_drop]
  have hw_eq : (w.reverse.drop m).reverse ++ List.replicate m a ++ [] = w := by
    have hrev := congrArg List.reverse hrev_eq
    simp only [List.reverse_append, List.reverse_replicate, List.reverse_reverse] at hrev
    simpa only [List.append_nil] using hrev
  have hlen : m ≤ List.longestRun a ((w.reverse.drop m).reverse ++ List.replicate m a ++ []) :=
    le_longestRun_of_replicate_infix
  rwa [hw_eq] at hlen

private lemma leadingRun_append_of_mem_ne {a : Bool} {c : List Bool}
    (hc : ∃ x ∈ c, x ≠ a) (rest : List Bool) :
    List.leadingRun a (c ++ rest) = List.leadingRun a c := by
  induction c with
  | nil => simp at hc
  | cons b c ih =>
    by_cases hba : b = a
    · subst hba
      rcases hc with ⟨x, hx, hxa⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd rfl hxa
      · rw [List.cons_append, List.leadingRun_cons_self, List.leadingRun_cons_self,
          ih ⟨x, hx', hxa⟩]
    · rw [List.cons_append, List.leadingRun_cons_of_ne hba, List.leadingRun_cons_of_ne hba]

private lemma leadingRun_append_singleton_of_ne {a b : Bool} (hba : b ≠ a) (c : List Bool) :
    List.leadingRun a (c ++ [b]) = List.leadingRun a c := by
  induction c with
  | nil => simp [List.leadingRun_cons_of_ne hba]
  | cons d c ih =>
    by_cases hda : d = a
    · subst hda
      rw [List.cons_append, List.leadingRun_cons_self, List.leadingRun_cons_self, ih]
    · rw [List.cons_append, List.leadingRun_cons_of_ne hda, List.leadingRun_cons_of_ne hda]

private lemma longestRun_append_singleton_self (a : Bool) (c : List Bool) :
    List.longestRun a (c ++ [a]) ≤
      max (List.longestRun a c) (List.leadingRun a c.reverse + 1) := by
  induction c with
  | nil => simp
  | cons b c ih =>
    by_cases hall : ∀ x ∈ b :: c, x = a
    · have hrep : b :: c = List.replicate (c.length + 1) a :=
        List.eq_replicate_iff.mpr ⟨by simp, hall⟩
      rw [hrep, List.reverse_replicate, List.leadingRun_replicate,
        ← List.replicate_succ', List.longestRun_replicate]
      exact le_max_right _ _
    · push Not at hall
      by_cases hba : b = a
      · subst hba
        rcases hall with ⟨x, hx, hxa⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hxa
        · have hmem_c : ∃ x ∈ c, x ≠ b := ⟨x, hx', hxa⟩
          have hmem_rev : ∃ x ∈ c.reverse, x ≠ b := ⟨x, List.mem_reverse.mpr hx', hxa⟩
          have hlead_rev : List.leadingRun b (b :: c).reverse = List.leadingRun b c.reverse := by
            rw [List.reverse_cons]
            exact leadingRun_append_of_mem_ne hmem_rev [b]
          have hsub : List.longestRun b c ≤ List.longestRun b (b :: c) := by
            rw [List.longestRun_cons]
            exact le_max_right _ _
          rw [List.cons_append, List.longestRun_cons, List.leadingRun_cons_self,
            leadingRun_append_of_mem_ne hmem_c [b], hlead_rev]
          refine max_le ?_ ?_
          · rw [← List.leadingRun_cons_self b c]
            exact (List.leadingRun_le_longestRun b (b :: c)).trans (le_max_left _ _)
          · exact ih.trans (max_le (hsub.trans (le_max_left _ _)) (le_max_right _ _))
      · have hlead_rev : List.leadingRun a (b :: c).reverse = List.leadingRun a c.reverse := by
          rw [List.reverse_cons]
          exact leadingRun_append_singleton_of_ne hba c.reverse
        rw [List.cons_append, List.longestRun_cons_of_ne hba,
          List.longestRun_cons_of_ne hba, hlead_rev]
        exact ih

private lemma longestRun_true_framed_le {n k l : ℕ} (heven : Even n) (hn : 4 ≤ n)
    (hkn : k ≤ n / 2) (hkl : k ≤ l) (hk1 : 1 ≤ k)
    {c : List Bool} (hcl : c.length = n - k - 2) (hct : c.count true = n / 2 - 2)
    (hrun : List.HasMaxRun true l c)
    (hlead : List.leadingRun true c ≤ l - 1)
    (htail : List.leadingRun true c.reverse ≤ l - 1) :
    List.HasMaxRun true l (List.replicate k false ++ [true] ++ c ++ [true]) := by
  rw [List.hasMaxRun_def, longestRun_true_levyWord]
  have hev_eq : 2 * (n / 2) = n := by rcases heven with ⟨m, rfl⟩; omega
  by_cases hkeq : k = n / 2
  · have hcf : c.count false = 0 := by
      have hsum := count_true_add_count_false c
      omega
    have hc_rep : c = List.replicate (n / 2 - 2) true := by
      refine List.eq_replicate_iff.mpr ⟨by omega, fun b hb ↦ ?_⟩
      cases b with
      | true => rfl
      | false => exact absurd (List.count_pos_iff.mpr hb) (by omega)
    have hfull : [true] ++ c ++ [true] = List.replicate (n / 2) true := by
      rw [hc_rep, show [true] ++ List.replicate (n / 2 - 2) true ++ [true] =
        true :: (List.replicate (n / 2 - 2) true ++ [true]) by simp,
        ← List.replicate_succ', ← List.replicate_succ]
      congr 1; omega
    rw [hfull, List.longestRun_replicate]
    omega
  · have hcf_pos : 0 < c.count false := by
      have hsum := count_true_add_count_false c
      omega
    have hmem_false : ∃ x ∈ c, x ≠ true :=
      ⟨false, List.count_pos_iff.mp hcf_pos, by decide⟩
    rw [show [true] ++ c ++ [true] = true :: (c ++ [true]) by simp,
      List.longestRun_cons, List.leadingRun_cons_self,
      leadingRun_append_of_mem_ne hmem_false [true]]
    rw [List.hasMaxRun_def] at hrun
    have hl1 : 1 ≤ l := by omega
    refine max_le (by omega) ?_
    exact (longestRun_append_singleton_self true c).trans (max_le hrun (by omega))

private lemma longestRun_false_alternating_append_trues (t m : ℕ) :
    List.longestRun false
      (List.flatten (List.replicate t [false, true]) ++ List.replicate m true) ≤ 1 := by
  induction t with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, List.nil_append]
    rw [(List.longestRun_eq_zero_iff false _).mpr (by simp)]; omega
  | succ t iht =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    rw [List.longestRun_cons, List.leadingRun_cons_self,
      List.leadingRun_cons_of_ne (by decide), List.longestRun_cons_of_ne (by decide)]
    exact max_le le_rfl iht

private lemma longestRun_true_alternating_append_trues (t m : ℕ) :
    List.longestRun true
      (List.flatten (List.replicate t [false, true]) ++ List.replicate m true) ≤ m + 1 := by
  induction t with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, List.nil_append, List.longestRun_replicate]
    omega
  | succ t iht =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
    rw [List.longestRun_cons_of_ne (by decide), List.longestRun_cons, List.leadingRun_cons_self]
    refine max_le ?_ iht
    cases t with
    | zero => simp
    | succ t' =>
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
      rw [List.leadingRun_cons_of_ne (by decide : false ≠ true)]
      omega

/-! ### Construction 8: Levy–Yaakobi RLL code `C(n, k, l)` -/

/-- Levy–Yaakobi run-length-restricted polarity-balanced code `C(n, k, l)` consisting of binary
words `0^k 1 c 1` of length `n` where `c` has length `n - k - 2`, `n / 2 - 2` ones (`true`),
maximum `false`-run at most `k - 1`, and maximum `true`-run at most `l - 1`. -/
def levyRLLCode (n k l : ℕ) : Finset (List Bool) :=
  if k + 2 ≤ n then
    ((List.wordsOfLength Bool (n - k - 2)).filter fun c ↦
      c.count true = n / 2 - 2 ∧ List.HasMaxRun false (k - 1) c ∧
        List.HasMaxRun true (l - 1) c).image fun c ↦
      List.replicate k false ++ [true] ++ c ++ [true]
  else ∅

lemma levyRLLCode_def (n k l : ℕ) :
    levyRLLCode n k l =
      if k + 2 ≤ n then
        ((List.wordsOfLength Bool (n - k - 2)).filter fun c ↦
          c.count true = n / 2 - 2 ∧ List.HasMaxRun false (k - 1) c ∧
            List.HasMaxRun true (l - 1) c).image fun c ↦
          List.replicate k false ++ [true] ++ c ++ [true]
      else ∅ := by rfl

@[simp, grind =] lemma mem_levyRLLCode_iff {n k l : ℕ} {w : List Bool} :
    w ∈ levyRLLCode n k l ↔
      w.length = n ∧
        ∃ c : List Bool,
          c.length = n - k - 2 ∧ c.count true = n / 2 - 2 ∧
            List.HasMaxRun false (k - 1) c ∧ List.HasMaxRun true (l - 1) c ∧
            List.replicate k false ++ [true] ++ c ++ [true] = w := by
  rw [levyRLLCode_def]
  split_ifs with hkn
  · simp only [Finset.mem_image, Finset.mem_filter, List.mem_wordsOfLength]
    constructor
    · rintro ⟨c, ⟨hcl, hct, hr0, hr1⟩, rfl⟩
      exact ⟨by simp [hcl]; omega, c, hcl, hct, hr0, hr1, rfl⟩
    · rintro ⟨_, c, hcl, hct, hr0, hr1, rfl⟩
      exact ⟨c, ⟨hcl, hct, hr0, hr1⟩, rfl⟩
  · simp only [Finset.notMem_empty, false_iff, not_and, not_exists]
    intro hw_len c _ _ _ _ heq
    have := congrArg List.length heq
    simp only [List.length_append, List.length_replicate, List.length_singleton, hw_len] at this
    omega

/-- Every codeword in `levyRLLCode n k l` is a codeword of `levyCode n k`. -/
lemma levyRLLCode_subset_levyCode {n k l : ℕ} : levyRLLCode n k l ⊆ levyCode n k := by
  intro w hw
  rcases mem_levyRLLCode_iff.mp hw with ⟨hw_len, c, hcl, hct, hr0, _, rfl⟩
  exact mem_levyCode_iff.mpr ⟨hw_len, c, hcl, hct, hr0, rfl⟩

/-- For `1 ≤ k`, `levyRLLCode n k l` is a non-overlapping code of block length `n`. -/
theorem levyRLLCode_isNonOverlapping {n k l : ℕ} (hk : 1 ≤ k) :
    IsNonOverlapping n (levyRLLCode n k l) :=
  (levyCode_isNonOverlapping hk).subset levyRLLCode_subset_levyCode

/-- For even `n ≥ 4`, every codeword in `levyRLLCode n k l` is polarity-balanced relative to
`{true}`. -/
theorem levyRLLCode_isPolarityBalanced {n k l : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {w : List Bool} (hw : w ∈ levyRLLCode n k l) :
    IsPolarityBalanced ({true} : Finset Bool) w :=
  levyCode_isPolarityBalanced heven hn (levyRLLCode_subset_levyCode hw)

/-- For even `n ≥ 4` and `1 ≤ k ≤ n / 2`, `k ≤ l`, every codeword in `levyRLLCode n k l` has
maximum `b`-run length at most `l` for both `b : Bool`. -/
theorem levyRLLCode_hasMaxRun {n k l : ℕ} (heven : Even n) (hn : 4 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n / 2) (hkl : k ≤ l)
    {w : List Bool} (hw : w ∈ levyRLLCode n k l) (b : Bool) :
    List.HasMaxRun b l w := by
  cases b with
  | false =>
    have hrun := levyCode_hasMaxRun_false hk1 (levyRLLCode_subset_levyCode hw)
    rw [List.hasMaxRun_def] at hrun ⊢
    omega
  | true =>
    rcases (mem_levyRLLCode_iff.mp hw).2 with ⟨c, hcl, hct, _, hr1, rfl⟩
    rw [List.hasMaxRun_def] at hr1
    exact longestRun_true_framed_le heven hn hkn hkl hk1 hcl hct
      (by rw [List.hasMaxRun_def]; omega)
      ((List.leadingRun_le_longestRun true c).trans hr1)
      ((leadingRun_reverse_le_longestRun true c).trans hr1)

/-- When `k = 1`, `n` is even, and `4 < n`, `levyRLLCode n 1 l` is empty. -/
theorem levyRLLCode_one_eq_empty {n l : ℕ} (heven : Even n) (hn : 4 < n) :
    levyRLLCode n 1 l = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  have hw' := levyRLLCode_subset_levyCode hw
  have h0 := Finset.card_eq_zero.mp (card_levyCode_one heven hn)
  rw [h0] at hw'
  exact Finset.notMem_empty w hw'

/-- For every even `n ≥ 4`, `2 ≤ k ≤ n / 2`, and `k ≤ l`, `levyRLLCode n k l` is nonempty. -/
theorem levyRLLCode_nonempty {n k l : ℕ} (heven : Even n) (hn : 4 ≤ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n / 2) (hkl : k ≤ l) :
    (levyRLLCode n k l).Nonempty := by
  let A := n / 2 - k
  let B := n / 2 - 2
  let c := List.flatten (List.replicate A [false, true]) ++ List.replicate (B - A) true
  have hev_eq : 2 * (n / 2) = n := by rcases heven with ⟨m, rfl⟩; omega
  have hc_len : c.length = n - k - 2 := by
    simp only [c, List.length_append, List.length_flatten, List.map_replicate, List.length_cons,
      List.length_nil, List.sum_replicate, smul_eq_mul, List.length_replicate]; omega
  have hc_true : c.count true = B := by
    have hfl_t : ∀ t : ℕ, (List.flatten (List.replicate t [false, true])).count true = t := by
      intro t; induction t with
      | zero => simp
      | succ t iht => simp [List.replicate_succ, iht]
    simp only [c, List.count_append, hfl_t, List.count_replicate_self]; omega
  have hc_run0 : List.HasMaxRun false (k - 1) c := by
    rw [List.hasMaxRun_def]
    exact (longestRun_false_alternating_append_trues A (B - A)).trans (by omega)
  have hc_run1 : List.HasMaxRun true (l - 1) c := by
    rw [List.hasMaxRun_def]
    have hba : B - A = k - 2 := by dsimp [A, B]; omega
    exact (longestRun_true_alternating_append_trues A (B - A)).trans (by omega)
  exact ⟨List.replicate k false ++ [true] ++ c ++ [true],
    mem_levyRLLCode_iff.mpr ⟨by simp [hc_len]; omega, c, hc_len, hc_true, hc_run0, hc_run1, rfl⟩⟩

/-! ### Proposition 16: Exact cardinality of `levyRLLCode n k l` -/

/-- Exact cardinality of `levyRLLCode n k l` for even `n > 4` and `1 ≤ k ≤ n / 2`, expressed via
`boundedCompCount` and `macaulayRamp` over `r ∈ Finset.Icc (⌈n / (2k)⌉ - 1) (n / 2 - k)`. -/
theorem card_levyRLLCode_eq_sum_boundedCompCount {n k l : ℕ} (heven : Even n) (hn : 4 < n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n / 2) :
    ((levyRLLCode n k l).card : ℤ) =
      ∑ r ∈ Finset.Icc (⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ - 1) (n / 2 - k),
        (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) * boundedCompCount (n / 2 - 2) (macaulayRamp ((r : ℤ) + i)) (l - 1)) *
          boundedCompCount (n / 2 - k) r (k - 1) := by
  have hev_eq : 2 * (n / 2) = n := by rcases heven with ⟨m, rfl⟩; omega
  have hkn_add : k + 2 ≤ n := by omega
  let B := n / 2 - 2
  let A := n / 2 - k
  have hB : 1 ≤ B := by omega
  have hcard_eq_core :
      (levyRLLCode n k l).card = (boundedRunCoreWords B A (k - 1) (l - 1)).card := by
    rw [levyRLLCode_def, ite_eq_left_iff.mpr fun h ↦ absurd hkn_add h]
    have hfilter :
        ((List.wordsOfLength Bool (n - k - 2)).filter fun c ↦
          c.count true = B ∧ List.HasMaxRun false (k - 1) c ∧ List.HasMaxRun true (l - 1) c) =
          boundedRunCoreWords B A (k - 1) (l - 1) := by
      ext c
      simp only [Finset.mem_filter, List.mem_wordsOfLength, mem_boundedRunCoreWords_iff,
        show A + B = n - k - 2 by omega]
    rw [hfilter, Finset.card_image_of_injOn]
    intro c₁ _ c₂ _ heq
    simp only [List.append_assoc, List.append_cancel_left_eq] at heq
    exact List.append_cancel_right heq
  rw [hcard_eq_core, card_boundedRunCoreWords_macaulayRamp hB]
  exact sum_Icc_zero_mul_boundedCompCount_eq heven hk1 hkn _

/-- Repaired expanded triple-sum cardinality formula for `levyRLLCode n k l` across all
`1 ≤ k ≤ n / 2` when `n` is even and `4 < n`. -/
theorem card_levyRLLCode_repaired {n k l : ℕ} (heven : Even n) (hn : 4 < n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n / 2) :
    ((levyRLLCode n k l).card : ℤ) =
      if k = 1 then 0
      else
        ∑ r ∈ Finset.Icc (⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ - 1) (n / 2 - k),
          ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
            ∑ j ∈ Finset.range ((n / 2 - k - r) / (k - 1) + 1),
              (-1 : ℤ) ^ j * (2 - |i|) *
                boundedCompCount (n / 2 - 2) (macaulayRamp ((r : ℤ) + i)) (l - 1) *
                (r.choose j : ℤ) * ((n / 2 - k - (k - 1) * j - 1).choose (r - 1) : ℤ) := by
  by_cases hk_one : k = 1
  · subst hk_one
    simp [levyRLLCode_one_eq_empty heven hn]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_one]
    rw [card_levyRLLCode_eq_sum_boundedCompCount heven hn hk1 hkn]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    have hk2 : 2 ≤ k := by omega
    have hbcc :
        boundedCompCount (n / 2 - k) r (k - 1) =
          ∑ j ∈ Finset.range ((n / 2 - k - r) / (k - 1) + 1),
            (-1 : ℤ) ^ j * (r.choose j : ℤ) *
              ((n / 2 - k - (k - 1) * j - 1).choose (r - 1) : ℤ) := by
      by_cases hkeq : k = n / 2
      · have hr0 : r = 0 := by omega
        subst hr0
        simp [hkeq]
      · have hev_eq : 2 * (n / 2) = n := by rcases heven with ⟨m, rfl⟩; omega
        have hgt1 : (1 : ℝ) < (n : ℝ) / (2 * (k : ℝ)) := by
          rw [one_lt_div (by positivity)]
          exact_mod_cast (show 2 * k < n by omega)
        have hceil_ge2 : 2 ≤ ⌈(n : ℝ) / (2 * (k : ℝ))⌉₊ := by
          by_contra hlt
          have hle1 : (n : ℝ) / (2 * (k : ℝ)) ≤ ((1 : ℕ) : ℝ) := Nat.ceil_le.mp (by omega)
          simp only [Nat.cast_one] at hle1; linarith
        have hr1 : 1 ≤ r := by omega
        rw [boundedCompCount_def, ite_eq_right_iff.mpr fun h ↦ by omega,
          ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]
    rw [hbcc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

private lemma sum_Icc_neg_one_one (f : ℤ → ℤ) :
    ∑ i ∈ Finset.Icc (-1 : ℤ) 1, (2 - |i|) * f i = f (-1) + 2 * f 0 + f 1 := by
  rw [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide,
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
  norm_num; ring

/-- Concrete evaluation at `(n, k, l) = (6, 2, 2)`: `|levyRLLCode 6 2 2| = 2`. -/
theorem card_levyRLLCode_six_two_two : (levyRLLCode 6 2 2).card = 2 := by
  have h := card_levyRLLCode_eq_sum_boundedCompCount (n := 6) (k := 2) (l := 2)
    (by decide) (by omega) (by omega) (by omega)
  have hceil : ⌈((6 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [hceil] at h
  change ((levyRLLCode 6 2 2).card : ℤ) =
    ∑ r ∈ Finset.Icc (1 : ℕ) 1,
      (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
        (2 - |i|) * boundedCompCount 1 (macaulayRamp ((r : ℤ) + i)) 1) *
        boundedCompCount 1 r 1 at h
  have hbcc01 : boundedCompCount 1 0 1 = 0 := by simp [boundedCompCount_def]
  have hbcc11 : boundedCompCount 1 1 1 = 1 := by simp [boundedCompCount_def]
  have hbcc21 : boundedCompCount 1 2 1 = 0 := by simp [boundedCompCount_def]
  rw [show Finset.Icc (1 : ℕ) 1 = {1} by decide, Finset.sum_singleton,
    sum_Icc_neg_one_one (fun i ↦ boundedCompCount 1 (macaulayRamp (((1 : ℕ) : ℤ) + i)) 1),
    Nat.cast_one, show (1 : ℤ) + -1 = 0 by norm_num, show (1 : ℤ) + 0 = (1 : ℕ) by norm_num,
    show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by norm_num, macaulayRamp_of_le_zero le_rfl,
    macaulayRamp_natCast, macaulayRamp_natCast, hbcc01, hbcc11, hbcc21] at h
  norm_num at h
  exact_mod_cast h

/-- Concrete evaluation at `(n, k, l) = (6, 3, 3)`: `|levyRLLCode 6 3 3| = 1`. -/
theorem card_levyRLLCode_six_three_three : (levyRLLCode 6 3 3).card = 1 := by
  have h := card_levyRLLCode_eq_sum_boundedCompCount (n := 6) (k := 3) (l := 3)
    (by decide) (by omega) (by omega) (by omega)
  have hceil : ⌈((6 : ℕ) : ℝ) / (2 * ((3 : ℕ) : ℝ))⌉₊ = 1 := by
    rw [show ((6 : ℕ) : ℝ) / (2 * ((3 : ℕ) : ℝ)) = ((1 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  rw [hceil] at h
  change ((levyRLLCode 6 3 3).card : ℤ) =
    ∑ r ∈ Finset.Icc (0 : ℕ) 0,
      (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
        (2 - |i|) * boundedCompCount 1 (macaulayRamp ((r : ℤ) + i)) 2) *
        boundedCompCount 0 r 2 at h
  have hbcc00 : boundedCompCount 0 0 2 = 1 := by simp [boundedCompCount_def]
  have hbcc10 : boundedCompCount 1 0 2 = 0 := by simp [boundedCompCount_def]
  have hbcc11 : boundedCompCount 1 1 2 = 1 := by simp [boundedCompCount_def]
  rw [show Finset.Icc (0 : ℕ) 0 = {0} by decide, Finset.sum_singleton,
    sum_Icc_neg_one_one (fun i ↦ boundedCompCount 1 (macaulayRamp (((0 : ℕ) : ℤ) + i)) 2),
    Nat.cast_zero, show (0 : ℤ) + -1 = -1 by norm_num, show (0 : ℤ) + 0 = 0 by norm_num,
    show (0 : ℤ) + 1 = ((1 : ℕ) : ℤ) by norm_num,
    macaulayRamp_of_le_zero (by omega), macaulayRamp_of_le_zero le_rfl,
    macaulayRamp_natCast, hbcc00, hbcc10, hbcc11] at h
  norm_num at h
  exact_mod_cast h

/-- Concrete evaluation at `(n, k, l) = (8, 2, 2)`: `|levyRLLCode 8 2 2| = 2`,
matching Table 2. -/
theorem card_levyRLLCode_eight_two_two : (levyRLLCode 8 2 2).card = 2 := by
  have h := card_levyRLLCode_eq_sum_boundedCompCount (n := 8) (k := 2) (l := 2)
    (by decide) (by omega) (by omega) (by omega)
  have hceil : ⌈((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ = 2 := by
    rw [show ((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  rw [hceil] at h
  change ((levyRLLCode 8 2 2).card : ℤ) =
    ∑ r ∈ Finset.Icc (1 : ℕ) 2,
      (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
        (2 - |i|) * boundedCompCount 2 (macaulayRamp ((r : ℤ) + i)) 1) *
        boundedCompCount 2 r 1 at h
  have hbcc21 : boundedCompCount 2 1 1 = 0 := boundedCompCount_eq_zero_of_mul_lt (by omega)
  have hbcc22 : boundedCompCount 2 2 1 = 1 := by simp [boundedCompCount_def]
  have hbcc23 : boundedCompCount 2 3 1 = 0 := by simp [boundedCompCount_def]
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    hbcc21, mul_zero, zero_add,
    sum_Icc_neg_one_one (fun i ↦ boundedCompCount 2 (macaulayRamp (((2 : ℕ) : ℤ) + i)) 1),
    Nat.cast_ofNat, show (2 : ℤ) + -1 = ((1 : ℕ) : ℤ) by norm_num,
    show (2 : ℤ) + 0 = ((2 : ℕ) : ℤ) by norm_num,
    show (2 : ℤ) + 1 = ((3 : ℕ) : ℤ) by norm_num,
    macaulayRamp_natCast, macaulayRamp_natCast, macaulayRamp_natCast,
    hbcc21, hbcc22, hbcc23] at h
  norm_num at h
  exact_mod_cast h

/-- Concrete evaluation at `(n, k, l) = (8, 2, 3)`: `|levyRLLCode 8 2 3| = 3`,
matching Table 2. -/
theorem card_levyRLLCode_eight_two_three : (levyRLLCode 8 2 3).card = 3 := by
  have h := card_levyRLLCode_eq_sum_boundedCompCount (n := 8) (k := 2) (l := 3)
    (by decide) (by omega) (by omega) (by omega)
  have hceil : ⌈((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ = 2 := by
    rw [show ((8 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  rw [hceil] at h
  change ((levyRLLCode 8 2 3).card : ℤ) =
    ∑ r ∈ Finset.Icc (1 : ℕ) 2,
      (∑ i ∈ Finset.Icc (-1 : ℤ) 1,
        (2 - |i|) * boundedCompCount 2 (macaulayRamp ((r : ℤ) + i)) 2) *
        boundedCompCount 2 r 1 at h
  have hbcc21_1 : boundedCompCount 2 1 1 = 0 := boundedCompCount_eq_zero_of_mul_lt (by omega)
  have hbcc22_1 : boundedCompCount 2 2 1 = 1 := by simp [boundedCompCount_def]
  have hbcc21_2 : boundedCompCount 2 1 2 = 1 := by simp [boundedCompCount_def]
  have hbcc22_2 : boundedCompCount 2 2 2 = 1 := by simp [boundedCompCount_def]
  have hbcc23_2 : boundedCompCount 2 3 2 = 0 := by simp [boundedCompCount_def]
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
    hbcc21_1, mul_zero, zero_add,
    sum_Icc_neg_one_one (fun i ↦ boundedCompCount 2 (macaulayRamp (((2 : ℕ) : ℤ) + i)) 2),
    Nat.cast_ofNat, show (2 : ℤ) + -1 = ((1 : ℕ) : ℤ) by norm_num,
    show (2 : ℤ) + 0 = ((2 : ℕ) : ℤ) by norm_num,
    show (2 : ℤ) + 1 = ((3 : ℕ) : ℤ) by norm_num,
    macaulayRamp_natCast, macaulayRamp_natCast, macaulayRamp_natCast,
    hbcc22_1, hbcc21_2, hbcc22_2, hbcc23_2] at h
  norm_num at h
  exact_mod_cast h

/-- Errata witness for Proposition 16 (L592): replacing `macaulayRamp ((r : ℤ) + i)` by `r` in
`boundedCompCount (n / 2 - 2) _ (l - 1)` disagrees with `|(levyRLLCode n k l).card|` at
`(6, 2, 2)` (`2 ≠ 4`) and `(6, 3, 3)` (`1 ≠ 0`). -/
theorem card_levyRLLCode_errata_witness :
    ((levyRLLCode 6 2 2).card : ℤ) ≠
      (∑ r ∈ Finset.Icc (⌈((6 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ - 1) (6 / 2 - 2),
        ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) * boundedCompCount (6 / 2 - 2) r (2 - 1) *
            boundedCompCount (6 / 2 - 2) r (2 - 1)) ∧
    ((levyRLLCode 6 3 3).card : ℤ) ≠
      (∑ r ∈ Finset.Icc (⌈((6 : ℕ) : ℝ) / (2 * ((3 : ℕ) : ℝ))⌉₊ - 1) (6 / 2 - 3),
        ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) * boundedCompCount (6 / 2 - 3) r (3 - 1) *
            boundedCompCount (6 / 2 - 2) r (3 - 1)) := by
  have hceil1 : ⌈((6 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ))⌉₊ = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hceil2 : ⌈((6 : ℕ) : ℝ) / (2 * ((3 : ℕ) : ℝ))⌉₊ = 1 := by
    rw [show ((6 : ℕ) : ℝ) / (2 * ((3 : ℕ) : ℝ)) = ((1 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have hbcc11_1 : boundedCompCount 1 1 1 = 1 := by simp [boundedCompCount_def]
  have hbcc00_2 : boundedCompCount 0 0 2 = 1 := by simp [boundedCompCount_def]
  have hbcc10_2 : boundedCompCount 1 0 2 = 0 := by simp [boundedCompCount_def]
  rw [card_levyRLLCode_six_two_two, card_levyRLLCode_six_three_three, hceil1, hceil2]
  constructor
  · change (2 : ℤ) ≠
      ∑ r ∈ Finset.Icc (1 : ℕ) 1,
        ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) * boundedCompCount 1 r 1 * boundedCompCount 1 r 1
    rw [show Finset.Icc (1 : ℕ) 1 = {1} by decide, Finset.sum_singleton,
      show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide,
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
      Finset.sum_singleton, hbcc11_1]
    norm_num
  · change (1 : ℤ) ≠
      ∑ r ∈ Finset.Icc (0 : ℕ) 0,
        ∑ i ∈ Finset.Icc (-1 : ℤ) 1,
          (2 - |i|) * boundedCompCount 0 r 2 * boundedCompCount 1 r 2
    rw [show Finset.Icc (0 : ℕ) 0 = {0} by decide, Finset.sum_singleton,
      show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} by decide,
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)),
      Finset.sum_singleton, hbcc00_2, hbcc10_2]
    norm_num

/-! ### Expanded sandwich construction (L600) -/

/-- Expanded Levy–Yaakobi RLL code allowing interior `true`-runs in `c` of length up to `l`
while requiring the leading and trailing `true`-runs of `c` to have length at most `l - 1`. -/
def expandedLevyRLLCode (n k l : ℕ) : Finset (List Bool) :=
  if k + 2 ≤ n then
    ((List.wordsOfLength Bool (n - k - 2)).filter fun c ↦
      c.count true = n / 2 - 2 ∧ List.HasMaxRun false (k - 1) c ∧
        List.HasMaxRun true l c ∧ List.leadingRun true c ≤ l - 1 ∧
        List.leadingRun true c.reverse ≤ l - 1).image fun c ↦
      List.replicate k false ++ [true] ++ c ++ [true]
  else ∅

lemma expandedLevyRLLCode_def (n k l : ℕ) :
    expandedLevyRLLCode n k l =
      if k + 2 ≤ n then
        ((List.wordsOfLength Bool (n - k - 2)).filter fun c ↦
          c.count true = n / 2 - 2 ∧ List.HasMaxRun false (k - 1) c ∧
            List.HasMaxRun true l c ∧ List.leadingRun true c ≤ l - 1 ∧
            List.leadingRun true c.reverse ≤ l - 1).image fun c ↦
          List.replicate k false ++ [true] ++ c ++ [true]
      else ∅ := by rfl

@[simp, grind =] lemma mem_expandedLevyRLLCode_iff {n k l : ℕ} {w : List Bool} :
    w ∈ expandedLevyRLLCode n k l ↔
      w.length = n ∧
        ∃ c : List Bool,
          c.length = n - k - 2 ∧ c.count true = n / 2 - 2 ∧
            List.HasMaxRun false (k - 1) c ∧ List.HasMaxRun true l c ∧
            List.leadingRun true c ≤ l - 1 ∧ List.leadingRun true c.reverse ≤ l - 1 ∧
            List.replicate k false ++ [true] ++ c ++ [true] = w := by
  rw [expandedLevyRLLCode_def]
  split_ifs with hkn
  · simp only [Finset.mem_image, Finset.mem_filter, List.mem_wordsOfLength]
    constructor
    · rintro ⟨c, ⟨hcl, hct, hr0, hr1, hlead, htail⟩, rfl⟩
      exact ⟨by simp [hcl]; omega, c, hcl, hct, hr0, hr1, hlead, htail, rfl⟩
    · rintro ⟨_, c, hcl, hct, hr0, hr1, hlead, htail, rfl⟩
      exact ⟨c, ⟨hcl, hct, hr0, hr1, hlead, htail⟩, rfl⟩
  · simp only [Finset.notMem_empty, false_iff, not_and, not_exists]
    intro hw_len c _ _ _ _ _ _ heq
    have := congrArg List.length heq
    simp only [List.length_append, List.length_replicate, List.length_singleton, hw_len] at this
    omega

/-- Lower sandwich inclusion: `levyRLLCode n k l ⊆ expandedLevyRLLCode n k l`. -/
theorem levyRLLCode_subset_expandedLevyRLLCode {n k l : ℕ} :
    levyRLLCode n k l ⊆ expandedLevyRLLCode n k l := by
  intro w hw
  rcases mem_levyRLLCode_iff.mp hw with ⟨hw_len, c, hcl, hct, hr0, hr1, rfl⟩
  rw [List.hasMaxRun_def] at hr1
  exact mem_expandedLevyRLLCode_iff.mpr ⟨hw_len, c, hcl, hct, hr0,
    by rw [List.hasMaxRun_def]; omega,
    (List.leadingRun_le_longestRun true c).trans hr1,
    (leadingRun_reverse_le_longestRun true c).trans hr1, rfl⟩

/-- Upper sandwich inclusion: `expandedLevyRLLCode n k l ⊆ levyRLLCode n k (l + 1)`. -/
theorem expandedLevyRLLCode_subset_levyRLLCode_succ {n k l : ℕ} :
    expandedLevyRLLCode n k l ⊆ levyRLLCode n k (l + 1) := by
  intro w hw
  rcases mem_expandedLevyRLLCode_iff.mp hw with ⟨hw_len, c, hcl, hct, hr0, hr1, _, _, rfl⟩
  exact mem_levyRLLCode_iff.mpr ⟨hw_len, c, hcl, hct, hr0, by simpa using hr1, rfl⟩

/-- Every codeword in `expandedLevyRLLCode n k l` belongs to `levyCode n k`. -/
lemma expandedLevyRLLCode_subset_levyCode {n k l : ℕ} :
    expandedLevyRLLCode n k l ⊆ levyCode n k := by
  intro w hw
  rcases mem_expandedLevyRLLCode_iff.mp hw with ⟨hw_len, c, hcl, hct, hr0, _, _, _, rfl⟩
  exact mem_levyCode_iff.mpr ⟨hw_len, c, hcl, hct, hr0, rfl⟩

/-- For `1 ≤ k`, `expandedLevyRLLCode n k l` is a non-overlapping code of block length `n`. -/
theorem expandedLevyRLLCode_isNonOverlapping {n k l : ℕ} (hk : 1 ≤ k) :
    IsNonOverlapping n (expandedLevyRLLCode n k l) :=
  (levyCode_isNonOverlapping hk).subset expandedLevyRLLCode_subset_levyCode

/-- For even `n ≥ 4`, every codeword in `expandedLevyRLLCode n k l` is polarity-balanced relative
to `{true}`. -/
theorem expandedLevyRLLCode_isPolarityBalanced {n k l : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {w : List Bool} (hw : w ∈ expandedLevyRLLCode n k l) :
    IsPolarityBalanced ({true} : Finset Bool) w :=
  levyCode_isPolarityBalanced heven hn (expandedLevyRLLCode_subset_levyCode hw)

/-- For even `n ≥ 4` and `1 ≤ k ≤ n / 2`, `k ≤ l`, every codeword in `expandedLevyRLLCode n k l`
has maximum `b`-run length at most `l` for both `b : Bool`. -/
theorem expandedLevyRLLCode_hasMaxRun {n k l : ℕ} (heven : Even n) (hn : 4 ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n / 2) (hkl : k ≤ l)
    {w : List Bool} (hw : w ∈ expandedLevyRLLCode n k l) (b : Bool) :
    List.HasMaxRun b l w := by
  cases b with
  | false =>
    have hrun := levyCode_hasMaxRun_false hk1 (expandedLevyRLLCode_subset_levyCode hw)
    rw [List.hasMaxRun_def] at hrun ⊢
    omega
  | true =>
    rcases (mem_expandedLevyRLLCode_iff.mp hw).2 with ⟨c, hcl, hct, _, hr1, hlead, htail, rfl⟩
    exact longestRun_true_framed_le heven hn hkn hkl hk1 hcl hct hr1 hlead htail

/-- Sandwich cardinality lower bound `|levyRLLCode n k l| ≤ |expandedLevyRLLCode n k l|`. -/
theorem card_levyRLLCode_le_expanded {n k l : ℕ} :
    (levyRLLCode n k l).card ≤ (expandedLevyRLLCode n k l).card :=
  Finset.card_le_card levyRLLCode_subset_expandedLevyRLLCode

/-- Sandwich cardinality upper bound `|expandedLevyRLLCode n k l| ≤ |levyRLLCode n k (l + 1)|`. -/
theorem card_expanded_le_levyRLLCode_succ {n k l : ℕ} :
    (expandedLevyRLLCode n k l).card ≤ (levyRLLCode n k (l + 1)).card :=
  Finset.card_le_card expandedLevyRLLCode_subset_levyRLLCode_succ

/-- Strict separation witness at `(n, k, l) = (8, 2, 2)`: `|expandedLevyRLLCode 8 2 2| = 3`,
strictly exceeding `|levyRLLCode 8 2 2| = 2`. -/
theorem expandedLevyRLLCode_eight_two_two_card :
    (expandedLevyRLLCode 8 2 2).card = 3 := by
  have heq : expandedLevyRLLCode 8 2 2 = levyCode 8 2 := by
    refine Finset.Subset.antisymm expandedLevyRLLCode_subset_levyCode fun w hw ↦ ?_
    rcases mem_levyCode_iff.mp hw with ⟨hw_len, c, hcl, hct, hrun0, rfl⟩
    have hcl4 : c.length = 4 := by omega
    have hct2 : c.count true = 2 := by omega
    have hrun0' : List.HasMaxRun false 1 c := hrun0
    match c with
    | [b0, b1, b2, b3] =>
      refine mem_expandedLevyRLLCode_iff.mpr ⟨hw_len, [b0, b1, b2, b3], hcl, hct, hrun0, ?_, ?_,
        ?_, rfl⟩
      · rw [List.hasMaxRun_def]
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
          revert hct2 hrun0' <;> decide
      · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
          revert hct2 hrun0' <;> decide
      · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
          revert hct2 hrun0' <;> decide
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [List.length_nil, List.length_cons] at hcl4
      omega
  rw [heq, card_levyCode_eight_two]

/-- Strict cardinality gap `(levyRLLCode 8 2 2).card < (expandedLevyRLLCode 8 2 2).card`
(`2 < 3`). -/
theorem levyRLLCode_eight_two_two_card_lt_expanded :
    (levyRLLCode 8 2 2).card < (expandedLevyRLLCode 8 2 2).card := by
  rw [card_levyRLLCode_eight_two_two, expandedLevyRLLCode_eight_two_two_card]
  decide

end Papers.arxiv_2410_18458
