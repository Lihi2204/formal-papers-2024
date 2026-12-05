module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakashima, Dominik Köppl, Mitsuru
   Funakoshi, Shunsuke Inenaga, Hideo Bannai, "Edit and Alphabet-Ordering Sensitivity of
   Lex-parse", arXiv:2402.19223, https://arxiv.org/abs/2402.19223. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import CslibFrontier.Foundations.Data.List.Lex
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Edit and Alphabet-Ordering Sensitivity of Lex-parse

This module defines the fundamental stringology objects used in
*Edit and Alphabet-Ordering Sensitivity of Lex-parse* (`arXiv:2402.19223`), built directly on
upstream `CslibFrontier` and `Mathlib` carriers:

- Longest common prefixes (`List.lcpLen`), suffix arrays
  (`Cslib.Algorithms.Lean.SuffixArray.suffixArray`), and unit-cost Levenshtein edit distance
  (`Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`).
- Word powers, primitivity, borders, substring occurrences, Lyndon words, Lyndon factorizations,
  and significant suffixes.
- The greedy left-to-right **lex-parse** `lexParse` and its size `lexParseSize` (`v(w)`),
  along with its characterization via lexicographic predecessor suffixes.
- Finite Fibonacci words `fibWord` (`F_k`), their swapped companions `fibG` (`G_k`),
  the infinite Fibonacci word `infFibWord` (`ℱ`), the Fibonacci morphism `fibMorphism` (`σ`),
  Melançon's Lyndon morphism `lyndonMorphism` (`φ`), and the edited Fibonacci word families.
- Worst-case multiplicative edit sensitivity (`msSub`, `msIns`, `msDel`) and alphabet-ordering
  sensitivity (`aos`), shown to be attained maxima over finite sets of ratios.

All declarations live in `namespace Papers.arxiv_2402_19223`.
-/

public section

namespace Papers.arxiv_2402_19223

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.EditDistance

/-! ## Basic String Combinatorics -/

/-- `k`-fold concatenation `w^k` of a word `w`. -/
def wordPow {α : Type*} (w : List α) (k : ℕ) : List α :=
  (List.replicate k w).flatten

@[simp]
theorem wordPow_zero {α : Type*} (w : List α) : wordPow w 0 = [] := by
  simp [wordPow]

@[simp]
theorem wordPow_one {α : Type*} (w : List α) : wordPow w 1 = w := by
  simp [wordPow]

theorem wordPow_succ {α : Type*} (w : List α) (k : ℕ) :
    wordPow w (k + 1) = w ++ wordPow w k := by
  simp [wordPow, List.replicate_succ]

theorem wordPow_two {α : Type*} (w : List α) : wordPow w 2 = w ++ w := by
  simp [wordPow]

@[simp]
theorem length_wordPow {α : Type*} (w : List α) (k : ℕ) :
    (wordPow w k).length = k * w.length := by
  induction k with
  | zero => simp
  | succ k ih => rw [wordPow_succ, List.length_append, ih, Nat.succ_mul]; omega

theorem wordPow_add {α : Type*} (w : List α) (m n : ℕ) :
    wordPow w (m + n) = wordPow w m ++ wordPow w n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, wordPow_succ, wordPow_succ, ih, List.append_assoc]

/-- A word `w` is *primitive* if it is nonempty and cannot be written as `x^k` for any nonempty
word `x` and integer `k ≥ 2`. -/
structure IsPrimitive {α : Type*} (w : List α) : Prop where
  /-- A primitive word is nonempty. -/
  ne_nil : w ≠ []
  /-- A primitive word is not a proper power `x^k` with `k ≥ 2`. -/
  not_pow : ∀ (x : List α) (k : ℕ), x ≠ [] → 2 ≤ k → w ≠ wordPow x k

/-- Starting position `i` (`0`-based) is an occurrence of `u` in `w` if `u` is a prefix of
`w.drop i` and `i + u.length ≤ w.length`. -/
structure IsOccAt {α : Type*} (u w : List α) (i : ℕ) : Prop where
  /-- The occurrence fits within `w`. -/
  le_length : i + u.length ≤ w.length
  /-- `u` is a prefix of `w.drop i`. -/
  prefix_drop : u <+: w.drop i

theorem isOccAt_iff_extract {α : Type*} {u w : List α} {i : ℕ} :
    IsOccAt u w i ↔ i + u.length ≤ w.length ∧ (w.drop i).take u.length = u := by
  constructor
  · rintro ⟨hlen, hpref⟩
    refine ⟨hlen, ?_⟩
    obtain ⟨t, ht⟩ := hpref
    rw [← ht, List.take_left]
  · rintro ⟨hlen, htake⟩
    refine ⟨hlen, ?_⟩
    rw [← htake]
    exact List.take_prefix u.length (w.drop i)

instance instDecidableIsOccAt {α : Type*} [DecidableEq α] (u w : List α) (i : ℕ) :
    Decidable (IsOccAt u w i) :=
  decidable_of_iff (i + u.length ≤ w.length ∧ (w.drop i).take u.length = u)
    isOccAt_iff_extract.symm

/-- The list of all `0`-based starting positions where `u` occurs in `w`, in increasing order. -/
def occPositions {α : Type*} [DecidableEq α] (u w : List α) : List ℕ :=
  (List.range (w.length + 1)).filter (fun i ↦ decide (IsOccAt u w i))

theorem mem_occPositions {α : Type*} [DecidableEq α] {u w : List α} {i : ℕ} :
    i ∈ occPositions u w ↔ IsOccAt u w i := by
  simp only [occPositions, List.mem_filter, List.mem_range, decide_eq_true_eq,
    and_iff_right_iff_imp]
  intro h
  have := h.le_length
  omega

theorem nodup_occPositions {α : Type*} [DecidableEq α] (u w : List α) :
    (occPositions u w).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem pairwise_lt_occPositions {α : Type*} [DecidableEq α] (u w : List α) :
    (occPositions u w).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem occPositions_eq_iff {α : Type*} [DecidableEq α] {u w : List α} {ps : List ℕ}
    (hsort : ps.Pairwise (· < ·)) (hmem : ∀ i, i ∈ ps ↔ IsOccAt u w i) :
    occPositions u w = ps := by
  apply List.Perm.eq_of_pairwise (le := (· < ·))
    (fun _ _ _ _ h1 h2 ↦ absurd (lt_trans h1 h2) (lt_irrefl _))
  · exact List.Pairwise.filter _ List.pairwise_lt_range
  · exact hsort
  · rw [List.perm_ext_iff_of_nodup (nodup_occPositions u w) (hsort.imp fun h ↦ ne_of_lt h)]
    intro i
    rw [mem_occPositions, hmem]

/-- A word `b` is a *border* of `w` if it is a proper prefix and a suffix of `w`. -/
structure IsBorder {α : Type*} (b w : List α) : Prop where
  /-- A border is strictly shorter than `w`. -/
  length_lt : b.length < w.length
  /-- A border is a prefix of `w`. -/
  isPrefix : b <+: w
  /-- A border is a suffix of `w`. -/
  isSuffix : b <:+ w

/-- The length of the longest border of `w` (`0` if `w` is empty or borderless). -/
def longestBorderLen {α : Type*} [DecidableEq α] (w : List α) : ℕ :=
  ((List.range w.length).filter (fun L ↦ decide (w.take L = w.drop (w.length - L)))).foldl max 0

private theorem foldl_max_ge {l : List ℕ} {a : ℕ} : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (le_max_left a x) ih

private theorem le_foldl_max_of_mem {l : List ℕ} {a x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · exact le_trans (le_max_right a x) foldl_max_ge
    · exact ih hys

private theorem foldl_max_le {l : List ℕ} {a b : ℕ} (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih (max_le ha (hl y (List.mem_cons_self ..)))
      (fun x hx ↦ hl x (List.mem_cons_of_mem y hx))

private theorem foldl_max_mem {P : ℕ → Prop} :
    ∀ (l : List ℕ) (a : ℕ), P a → (∀ x ∈ l, P x) → P (l.foldl max a)
  | [], _, ha, _ => ha
  | y :: ys, a, ha, hl => by
    simp only [List.foldl_cons]
    have hy : P y := hl y (List.mem_cons_self ..)
    have hys : ∀ x ∈ ys, P x := fun x hx ↦ hl x (List.mem_cons_of_mem y hx)
    rcases le_total a y with hay | hya
    · rw [max_eq_right hay]
      exact foldl_max_mem ys y hy hys
    · rw [max_eq_left hya]
      exact foldl_max_mem ys a ha hys

/-- `longestBorderLen w = L` iff `L` is the greatest border length of `w` (for `w ≠ []`). -/
theorem longestBorderLen_eq_iff {α : Type*} [DecidableEq α] {w : List α} (hw : w ≠ []) {L : ℕ} :
    longestBorderLen w = L ↔
      (L < w.length ∧ w.take L = w.drop (w.length - L)) ∧
        ∀ L', L' < w.length → w.take L' = w.drop (w.length - L') → L' ≤ L := by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
  let S := (List.range w.length).filter (fun k ↦ decide (w.take k = w.drop (w.length - k)))
  have hmemS : ∀ k, k ∈ S ↔ k < w.length ∧ w.take k = w.drop (w.length - k) := by
    intro k
    simp [S]
  have h0S : 0 ∈ S := (hmemS 0).mpr ⟨hpos, by simp⟩
  have hfold_mem : S.foldl max 0 ∈ S :=
    foldl_max_mem (P := (· ∈ S)) S 0 h0S (fun _ hx ↦ hx)
  constructor
  · intro hEq
    change S.foldl max 0 = L at hEq
    refine ⟨(hmemS L).mp (hEq ▸ hfold_mem), fun L' hL' htake ↦ ?_⟩
    rw [← hEq]
    exact le_foldl_max_of_mem ((hmemS L').mpr ⟨hL', htake⟩)
  · rintro ⟨⟨hL, htake⟩, hmax⟩
    change S.foldl max 0 = L
    apply le_antisymm
    · exact foldl_max_le (Nat.zero_le L) fun x hx ↦ by
        obtain ⟨hx1, hx2⟩ := (hmemS x).mp hx
        exact hmax x hx1 hx2
    · exact le_foldl_max_of_mem ((hmemS L).mpr ⟨hL, htake⟩)

/-! ## Lex-parse -/

/-- The `0`-based starting index of the lexicographic predecessor suffix of `w.drop i` in `w`,
or `none` if `w.drop i` is the lexicographically smallest nonempty suffix of `w` (or `i ≥ |w|`). -/
def prevSuffixPos {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) : Option ℕ :=
  match (suffixArray w).idxOf? i with
  | some (r + 1) => (suffixArray w)[r]?
  | _ => none

/-- Specification of `prevSuffixPos w i = some j`: `j < |w|`, `w.drop j < w.drop i`, and no
suffix of `w` lies strictly between `w.drop j` and `w.drop i`. -/
structure IsPrevSuffix {α : Type*} [LinearOrder α] (w : List α) (i j : ℕ) : Prop where
  /-- The predecessor index is in bounds. -/
  lt_length : j < w.length
  /-- The predecessor suffix is strictly smaller than `w.drop i`. -/
  drop_lt : w.drop j < w.drop i
  /-- No suffix of `w` lies strictly between `w.drop j` and `w.drop i`. -/
  max_lt : ∀ m < w.length, w.drop m < w.drop i → w.drop m ≤ w.drop j

theorem prevSuffixPos_eq_none_iff {α : Type*} [LinearOrder α] {w : List α} {i : ℕ}
    (hi : i < w.length) :
    prevSuffixPos w i = none ↔ ∀ m < w.length, w.drop i ≤ w.drop m := by
  have hsa : IsSuffixArray w (suffixArray w) := isSuffixArray_suffixArray w
  obtain ⟨r, hr, hri⟩ := hsa.exists_getElem_eq hi
  have hidx : (suffixArray w).idxOf? i = some r := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hr, hri, fun k hk hki ↦ ?_⟩
    have : k = r := (hsa.getElem_eq_getElem_iff (lt_trans hk hr) hr).mp (hki.trans hri.symm)
    omega
  simp only [prevSuffixPos, hidx]
  cases r with
  | zero =>
    simp only [true_iff]
    intro m hm
    obtain ⟨rm, hrm, hrm_eq⟩ := hsa.exists_getElem_eq hm
    rw [← hri, ← hrm_eq]
    rcases Nat.eq_zero_or_pos rm with rfl | hpos
    · exact le_rfl
    · exact le_of_lt (hsa.drop_lt_drop hpos hrm)
  | succ r' =>
    have hr' : r' < (suffixArray w).length := by omega
    simp only [List.getElem?_eq_getElem hr', reduceCtorEq, false_iff, not_forall, not_le]
    refine ⟨(suffixArray w)[r'], hsa.getElem_lt hr', ?_⟩
    rw [← hri]
    exact hsa.drop_lt_drop (Nat.lt_succ_self r') hr

theorem prevSuffixPos_eq_some_iff {α : Type*} [LinearOrder α] {w : List α} {i j : ℕ}
    (hi : i < w.length) :
    prevSuffixPos w i = some j ↔ IsPrevSuffix w i j := by
  have hsa : IsSuffixArray w (suffixArray w) := isSuffixArray_suffixArray w
  obtain ⟨r, hr, hri⟩ := hsa.exists_getElem_eq hi
  have hidx : (suffixArray w).idxOf? i = some r := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hr, hri, fun k hk hki ↦ ?_⟩
    have : k = r := (hsa.getElem_eq_getElem_iff (lt_trans hk hr) hr).mp (hki.trans hri.symm)
    omega
  simp only [prevSuffixPos, hidx]
  cases r with
  | zero =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hj, hlt, _⟩
    obtain ⟨rj, hrj, hrj_eq⟩ := hsa.exists_getElem_eq hj
    rw [← hri, ← hrj_eq] at hlt
    have : rj < 0 := (hsa.lt_iff_drop_lt hrj hr).mpr hlt
    omega
  | succ r' =>
    have hr' : r' < (suffixArray w).length := by omega
    simp only [List.getElem?_eq_getElem hr', Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨hsa.getElem_lt hr', hri ▸ hsa.drop_lt_drop (Nat.lt_succ_self r') hr,
        fun m hm hlt ↦ ?_⟩
      obtain ⟨rm, hrm, hrm_eq⟩ := hsa.exists_getElem_eq hm
      rw [← hri, ← hrm_eq] at hlt
      have hrm_lt : rm < r' + 1 := (hsa.lt_iff_drop_lt hrm hr).mpr hlt
      rw [← hrm_eq]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hrm_lt) with hlt' | rfl
      · exact le_of_lt (hsa.drop_lt_drop hlt' hr')
      · exact le_rfl
    · rintro ⟨hj, hlt, hmax⟩
      have h1 : w.drop (suffixArray w)[r'] < w.drop i :=
        hri ▸ hsa.drop_lt_drop (Nat.lt_succ_self r') hr
      have h2 : w.drop (suffixArray w)[r'] ≤ w.drop j := hmax _ (hsa.getElem_lt hr') h1
      obtain ⟨rj, hrj, hrj_eq⟩ := hsa.exists_getElem_eq hj
      have h3 : rj < r' + 1 :=
        (hsa.lt_iff_drop_lt hrj hr).mpr (by rw [hrj_eq, hri]; exact hlt)
      have h4 : r' ≤ rj := by
        by_contra hlt'
        push Not at hlt'
        have := hsa.drop_lt_drop hlt' hr'
        rw [hrj_eq] at this
        exact not_lt_of_ge h2 this
      have : rj = r' := by omega
      subst this
      exact hrj_eq

/-- Length of the longest common prefix of `w.drop i` with its previous suffix (`0` if none). -/
def lexLcp {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) : ℕ :=
  match prevSuffixPos w i with
  | none => 0
  | some j => List.lcpLen (w.drop i) (w.drop j)

/-- Length of the lex-parse phrase starting at position `i`: `max 1 (lexLcp w i)`. -/
def lexStep {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) : ℕ :=
  max 1 (lexLcp w i)

theorem lexStep_eq_max {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    lexStep w i = max 1 (lexLcp w i) := by
  simp [lexStep]

theorem one_le_lexStep {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    1 ≤ lexStep w i :=
  le_max_left 1 _

theorem lexLcp_le_remaining {α : Type*} [LinearOrder α] {w : List α} {i : ℕ} :
    lexLcp w i ≤ w.length - i := by
  unfold lexLcp
  cases prevSuffixPos w i with
  | none => exact Nat.zero_le _
  | some j =>
    calc List.lcpLen (w.drop i) (w.drop j) ≤ (w.drop i).length := List.lcpLen_le_length_left _ _
      _ = w.length - i := List.length_drop

theorem lexStep_le_remaining {α : Type*} [LinearOrder α] {w : List α} {i : ℕ}
    (hi : i < w.length) :
    lexStep w i ≤ w.length - i := by
  unfold lexStep
  exact max_le (by omega) lexLcp_le_remaining

theorem lexLcp_eq_of_isPrevSuffix {α : Type*} [LinearOrder α] {w : List α} {i j : ℕ}
    (hi : i < w.length) (hprev : IsPrevSuffix w i j) :
    lexLcp w i = List.lcpLen (w.drop i) (w.drop j) := by
  unfold lexLcp
  rw [(prevSuffixPos_eq_some_iff hi).mpr hprev]

theorem lexLcp_eq_zero_of_min {α : Type*} [LinearOrder α] {w : List α} {i : ℕ}
    (hi : i < w.length) (hmin : ∀ m < w.length, w.drop i ≤ w.drop m) :
    lexLcp w i = 0 := by
  unfold lexLcp
  rw [(prevSuffixPos_eq_none_iff hi).mpr hmin]

/-- Lex-parse of `w` starting from position `i` (`0`-based), defined by well-founded recursion on
the remaining length `w.length - i`. -/
def lexParseFrom {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) : List (List α) :=
  if i < w.length then
    let step := lexStep w i
    ((w.drop i).take step) :: lexParseFrom w (i + step)
  else
    []
termination_by w.length - i
decreasing_by
  have h1 : 1 ≤ lexStep w i := one_le_lexStep w i
  omega

/-- The greedy left-to-right **lex-parse** of a string `w`. -/
def lexParse {α : Type*} [LinearOrder α] (w : List α) : List (List α) :=
  lexParseFrom w 0

/-- The size `v(w)` (number of phrases) of the lex-parse of `w`. -/
def lexParseSize {α : Type*} [LinearOrder α] (w : List α) : ℕ :=
  (lexParse w).length

theorem lexParse_eq_from_zero {α : Type*} [LinearOrder α] (w : List α) :
    lexParse w = lexParseFrom w 0 := by
  simp [lexParse]

theorem lexParseSize_eq_length {α : Type*} [LinearOrder α] (w : List α) :
    lexParseSize w = (lexParse w).length := by
  simp [lexParseSize]

theorem lexParseFrom_of_ge {α : Type*} [LinearOrder α] {w : List α} {i : ℕ}
    (hi : w.length ≤ i) : lexParseFrom w i = [] := by
  rw [lexParseFrom]
  simp [not_lt_of_ge hi]

theorem lexParseFrom_of_lt {α : Type*} [LinearOrder α] {w : List α} {i : ℕ}
    (hi : i < w.length) :
    lexParseFrom w i = (w.drop i).take (lexStep w i) :: lexParseFrom w (i + lexStep w i) := by
  rw [lexParseFrom]
  simp [hi]

@[simp]
theorem lexParse_nil {α : Type*} [LinearOrder α] : lexParse ([] : List α) = [] := by
  simp [lexParse, lexParseFrom_of_ge]

@[simp]
theorem lexParseSize_nil {α : Type*} [LinearOrder α] : lexParseSize ([] : List α) = 0 := by
  simp [lexParseSize]

theorem flatten_lexParseFrom {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    (lexParseFrom w i).flatten = w.drop i := by
  by_cases hi : i < w.length
  · rw [lexParseFrom_of_lt hi, List.flatten_cons, flatten_lexParseFrom w (i + lexStep w i),
      ← List.drop_drop, List.take_append_drop]
  · rw [lexParseFrom_of_ge (not_lt.mp hi), List.flatten_nil,
      List.drop_eq_nil_of_le (not_lt.mp hi)]
termination_by w.length - i
decreasing_by
  have h1 : 1 ≤ lexStep w i := one_le_lexStep w i
  omega

/-- The phrases of `lexParse w` concatenate to `w`. -/
theorem flatten_lexParse {α : Type*} [LinearOrder α] (w : List α) :
    (lexParse w).flatten = w := by
  simpa [lexParse] using flatten_lexParseFrom w 0

theorem ne_nil_of_mem_lexParseFrom {α : Type*} [LinearOrder α] {w : List α} {i : ℕ}
    {p : List α} (hp : p ∈ lexParseFrom w i) : p ≠ [] := by
  by_cases hi : i < w.length
  · rw [lexParseFrom_of_lt hi, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_take, List.length_drop, List.length_nil] at hlen
      have h1 := one_le_lexStep w i
      omega
    · exact ne_nil_of_mem_lexParseFrom hp'
  · rw [lexParseFrom_of_ge (not_lt.mp hi)] at hp
    cases hp
termination_by w.length - i
decreasing_by
  have h1 : 1 ≤ lexStep w i := one_le_lexStep w i
  omega

theorem length_lexParseFrom_le {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    (lexParseFrom w i).length ≤ w.length - i := by
  by_cases hi : i < w.length
  · rw [lexParseFrom_of_lt hi, List.length_cons]
    have ih := length_lexParseFrom_le w (i + lexStep w i)
    have h1 := one_le_lexStep w i
    omega
  · rw [lexParseFrom_of_ge (not_lt.mp hi), List.length_nil]
    exact Nat.zero_le _
termination_by w.length - i
decreasing_by
  have h1 : 1 ≤ lexStep w i := one_le_lexStep w i
  omega

theorem lexParseSize_le_length {α : Type*} [LinearOrder α] (w : List α) :
    lexParseSize w ≤ w.length := by
  simpa [lexParseSize, lexParse] using length_lexParseFrom_le w 0

theorem lexParseSize_pos {α : Type*} [LinearOrder α] {w : List α} (hw : w ≠ []) :
    0 < lexParseSize w := by
  have hi : 0 < w.length := List.length_pos_of_ne_nil hw
  simp [lexParseSize, lexParse, lexParseFrom_of_lt hi]

/-- A phrase starting at `i` is *explicit* if `lexLcp w i = 0`. -/
def IsExplicitAt {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) : Prop :=
  i < w.length ∧ lexLcp w i = 0

theorem isExplicitAt_iff {α : Type*} [LinearOrder α] {w : List α} {i : ℕ} :
    IsExplicitAt w i ↔ i < w.length ∧ lexLcp w i = 0 :=
  Iff.rfl

/-- A suffix `w.drop i` is explicit iff it is the lexicographically smallest suffix starting with
`w[i]`. -/
theorem isExplicitAt_iff_min_with_head {α : Type*} [LinearOrder α] {w : List α} {i : ℕ}
    (hi : i < w.length) :
    IsExplicitAt w i ↔ ∀ m (hm : m < w.length), w[m] = w[i] → w.drop i ≤ w.drop m := by
  unfold IsExplicitAt
  simp only [hi, true_and]
  constructor
  · intro hlcp m hm hhead
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj⟩ : ∃ j, prevSuffixPos w i = some j := by
      cases h : prevSuffixPos w i with
      | none =>
        have hmin := (prevSuffixPos_eq_none_iff hi).mp h m hm
        exact absurd hmin (not_le_of_gt hlt)
      | some j => exact ⟨j, rfl⟩
    have hprev := (prevSuffixPos_eq_some_iff hi).mp hj
    have hmj : w.drop m ≤ w.drop j := hprev.max_lt m hm hlt
    have h1 : 1 ≤ List.lcpLen (w.drop m) (w.drop i) := by
      rw [List.drop_eq_getElem_cons hm, List.drop_eq_getElem_cons hi, List.lcpLen_cons_cons, hhead]
      simp
    have h2 : List.lcpLen (w.drop m) (w.drop i) ≤ List.lcpLen (w.drop j) (w.drop i) :=
      List.lcpLen_le_lcpLen_of_le_of_le_right hmj (le_of_lt hprev.drop_lt)
    rw [lexLcp_eq_of_isPrevSuffix hi hprev, List.lcpLen_comm] at hlcp
    omega
  · intro hmin
    cases h : prevSuffixPos w i with
    | none => simp [lexLcp, h]
    | some j =>
      have hprev := (prevSuffixPos_eq_some_iff hi).mp h
      have hj : j < w.length := hprev.lt_length
      rw [lexLcp_eq_of_isPrevSuffix hi hprev]
      rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hj, List.lcpLen_cons_cons]
      have hne : w[i] ≠ w[j] := by
        intro heq
        have := hmin j hj heq.symm
        exact not_lt_of_ge this hprev.drop_lt
      simp [hne]

/-- For `m ≥ 3` copies of `b` prepended to a nonempty word `w` whose letters are `≤ b`,
whose first letter is `< b`, and which contains no `bb`, the lex-parse peels off `b^(m-1)` and
then agrees with `lexParse (b :: w)`. -/
theorem lexParse_replicate_append_ge_three {α : Type*} [LinearOrder α] {b : α} {w : List α} {m : ℕ}
    (hm : 3 ≤ m) (hhead : ∀ a ∈ w.head?, a < b) (hmax : ∀ c ∈ w, c ≤ b)
    (hnobb : ¬([b, b] <:+: w)) (hhead_ne : w ≠ []) :
    lexParse (List.replicate m b ++ w) =
      List.replicate (m - 1) b :: lexParse (b :: w) := by
  let u := List.replicate m b ++ w
  have hu_len : u.length = m + w.length := by simp [u]
  obtain ⟨a₀, w', rfl⟩ := List.exists_cons_of_ne_nil hhead_ne
  have ha₀ : a₀ < b := hhead a₀ (by simp)
  have hu_drop : ∀ k ≤ m, u.drop k = List.replicate (m - k) b ++ (a₀ :: w') := by
    intro k hk
    simp only [u, List.drop_append_of_le_length (by simp; omega : k ≤ (List.replicate m b).length),
      List.drop_replicate]
  have hsuf_lt : ∀ j k, j < m - 1 → m - 1 ≤ k → k < u.length → u.drop k < u.drop j := by
    intro j k hj hk hku
    have hdj : u.drop j = b :: b :: (List.replicate (m - j - 2) b ++ (a₀ :: w')) := by
      rw [hu_drop j (by omega)]
      have h2 : m - j = 2 + (m - j - 2) := by omega
      conv_lhs => rw [h2]
      rw [List.replicate_add, List.replicate_succ, List.replicate_one, List.append_assoc,
        List.cons_append, List.singleton_append]
    rw [hdj]
    rcases eq_or_lt_of_le hk with rfl | hkm
    · rw [hu_drop (m - 1) (by omega)]
      have h1 : m - (m - 1) = 1 := by omega
      rw [h1, List.replicate_one, List.singleton_append]
      exact List.Lex.cons (List.Lex.rel ha₀)
    · have hkm' : m ≤ k := by omega
      have hdk : u.drop k = (a₀ :: w').drop (k - m) := by
        simp only [u, List.drop_append, List.length_replicate]
        rw [List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
      rw [hdk]
      set r := k - m
      have hr : r < (a₀ :: w').length := by
        have : k < m + (a₀ :: w').length := hu_len ▸ hku
        omega
      rw [List.drop_eq_getElem_cons hr]
      have hle : (a₀ :: w')[r] ≤ b := hmax _ (List.getElem_mem hr)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact List.Lex.rel hlt
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with hlast | hr1
        · rw [heq, List.drop_eq_nil_of_le (by omega)]
          exact List.Lex.cons List.Lex.nil
        · rw [heq, List.drop_eq_getElem_cons hr1]
          have hne_b : (a₀ :: w')[r + 1] ≠ b := by
            intro h2
            apply hnobb
            refine ⟨(a₀ :: w').take r, (a₀ :: w').drop (r + 2), ?_⟩
            have hdrop_eq : (a₀ :: w').drop r = b :: b :: (a₀ :: w').drop (r + 2) := by
              rw [List.drop_eq_getElem_cons hr, List.drop_eq_getElem_cons hr1, heq, h2]
            calc (a₀ :: w').take r ++ [b, b] ++ (a₀ :: w').drop (r + 2)
                = (a₀ :: w').take r ++ (b :: b :: (a₀ :: w').drop (r + 2)) := by simp
              _ = (a₀ :: w').take r ++ (a₀ :: w').drop r := by rw [← hdrop_eq]
              _ = a₀ :: w' := List.take_append_drop r (a₀ :: w')
          have hle1 : (a₀ :: w')[r + 1] ≤ b := hmax _ (List.getElem_mem hr1)
          exact List.Lex.cons (List.Lex.rel (lt_of_le_of_ne hle1 hne_b))
  have hprefix_anti : ∀ j₁ j₂, j₁ < j₂ → j₂ ≤ m - 1 → u.drop j₂ < u.drop j₁ := by
    intro j₁ j₂ h12 h2m
    rw [hu_drop j₁ (by omega), hu_drop j₂ (by omega)]
    have hsplit : m - j₁ = (m - j₂) + (j₂ - j₁) := by omega
    rw [hsplit, List.replicate_add, List.append_assoc]
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j₂ - j₁ ≠ 0)
    rw [hd, List.replicate_succ]
    induction (m - j₂) with
    | zero => simpa using List.Lex.rel ha₀
    | succ t ih => exact List.Lex.cons ih
  have hprev0 : IsPrevSuffix u 0 1 := by
    refine ⟨by simp [hu_len]; omega, hprefix_anti 0 1 (by omega) (by omega), fun k hku hlt ↦ ?_⟩
    rcases lt_or_ge k (m - 1) with hk | hk
    · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · exact absurd hlt (lt_irrefl _)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkpos) with rfl | hk1
        · exact le_rfl
        · exact le_of_lt (hprefix_anti 1 k hk1 (by omega))
    · exact le_of_lt (hsuf_lt 1 k (by omega) hk hku)
  have hlcp0 : lexLcp u 0 = m - 1 := by
    rw [lexLcp_eq_of_isPrevSuffix (by simp only [hu_len]; omega) hprev0]
    rw [hu_drop 0 (by omega), hu_drop 1 (by omega), Nat.sub_zero]
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    rw [List.replicate_add, List.replicate_one, List.append_assoc, List.singleton_append]
    have hrec : ∀ t, List.lcpLen (List.replicate t b ++ b :: a₀ :: w')
        (List.replicate t b ++ a₀ :: w') = t := by
      intro t
      induction t with
      | zero => simp [List.lcpLen_cons_cons, ne_of_gt ha₀]
      | succ t ih =>
        rw [List.replicate_succ, List.cons_append, List.cons_append,
          List.lcpLen_cons_cons_self, ih]
    exact hrec (m - 1)
  have hstep0 : lexStep u 0 = m - 1 := by
    rw [lexStep, hlcp0, max_eq_right (by omega)]
  have htake0 : (u.drop 0).take (m - 1) = List.replicate (m - 1) b := by
    rw [List.drop_zero]
    have hu_split : u = List.replicate (m - 1) b ++ (b :: a₀ :: w') := by
      simp only [u]
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1]
      rw [List.replicate_add, List.replicate_one, List.append_assoc, List.singleton_append]
    rw [hu_split, List.take_left' (by simp)]
  have hdrop_shift : ∀ r, u.drop (m - 1 + r) = (b :: a₀ :: w').drop r := by
    intro r
    rw [← List.drop_drop]
    congr 1
    rw [hu_drop (m - 1) (by omega)]
    have : m - (m - 1) = 1 := by omega
    rw [this]; rfl
  have hlcp_shift : ∀ r, r < (b :: a₀ :: w').length →
      lexLcp u (m - 1 + r) = lexLcp (b :: a₀ :: w') r := by
    intro r hr
    have hru : m - 1 + r < u.length := by simp [hu_len] at *; omega
    cases h : prevSuffixPos (b :: a₀ :: w') r with
    | none =>
      have hmin := (prevSuffixPos_eq_none_iff hr).mp h
      rw [lexLcp_eq_zero_of_min hr hmin]
      refine lexLcp_eq_zero_of_min hru fun k hku ↦ ?_
      rcases lt_or_ge k (m - 1) with hk | hk
      · exact le_of_lt (hsuf_lt k (m - 1 + r) hk (by omega) hru)
      · have hkr : k - (m - 1) < (b :: a₀ :: w').length := by
          have : k < m + (a₀ :: w').length := hu_len ▸ hku
          simp only [List.length_cons] at *
          omega
        have hk_eq : m - 1 + (k - (m - 1)) = k := by omega
        rw [hdrop_shift r, ← hk_eq, hdrop_shift (k - (m - 1))]
        exact hmin (k - (m - 1)) hkr
    | some j =>
      have hprev := (prevSuffixPos_eq_some_iff hr).mp h
      rw [lexLcp_eq_of_isPrevSuffix hr hprev]
      have hprev_u : IsPrevSuffix u (m - 1 + r) (m - 1 + j) := by
        refine ⟨by have := hprev.lt_length; simp [hu_len] at this ⊢; omega, ?_, ?_⟩
        · rw [hdrop_shift j, hdrop_shift r]
          exact hprev.drop_lt
        · intro k hku hlt
          rcases lt_or_ge k (m - 1) with hk | hk
          · exact absurd hlt (not_lt_of_gt (hsuf_lt k (m - 1 + r) hk (by omega) hru))
          · have hkr : k - (m - 1) < (b :: a₀ :: w').length := by
              have : k < m + (a₀ :: w').length := hu_len ▸ hku
              simp only [List.length_cons] at *
              omega
            have hk_eq : m - 1 + (k - (m - 1)) = k := by omega
            rw [← hk_eq, hdrop_shift (k - (m - 1)), hdrop_shift j]
            rw [← hk_eq, hdrop_shift (k - (m - 1)), hdrop_shift r] at hlt
            exact hprev.max_lt (k - (m - 1)) hkr hlt
      rw [lexLcp_eq_of_isPrevSuffix hru hprev_u, hdrop_shift r, hdrop_shift j]
  have hparse_shift : ∀ d r, (b :: a₀ :: w').length - r ≤ d →
      lexParseFrom u (m - 1 + r) = lexParseFrom (b :: a₀ :: w') r := by
    intro d
    induction d with
    | zero =>
      intro r hr
      have hge : (b :: a₀ :: w').length ≤ r := by omega
      rw [lexParseFrom_of_ge hge, lexParseFrom_of_ge (by simp [hu_len] at hge ⊢; omega)]
    | succ d ih =>
      intro r hr
      by_cases hrlt : r < (b :: a₀ :: w').length
      · have hru : m - 1 + r < u.length := by simp [hu_len] at hrlt ⊢; omega
        have hstep_eq : lexStep u (m - 1 + r) = lexStep (b :: a₀ :: w') r := by
          simp [lexStep, hlcp_shift r hrlt]
        rw [lexParseFrom_of_lt hru, lexParseFrom_of_lt hrlt, hstep_eq, hdrop_shift r]
        congr 1
        rw [Nat.add_assoc]
        exact ih (r + lexStep (b :: a₀ :: w') r) (by
          have := one_le_lexStep (b :: a₀ :: w') r
          omega)
      · rw [lexParseFrom_of_ge (not_lt.mp hrlt),
          lexParseFrom_of_ge (by have := not_lt.mp hrlt; simp [hu_len] at this ⊢; omega)]
  change lexParseFrom u 0 = _
  rw [lexParseFrom_of_lt (by simp only [hu_len]; omega), hstep0, htake0, Nat.zero_add]
  congr 1
  simpa [lexParse] using hparse_shift (b :: a₀ :: w').length 0 le_rfl

/-! ## Lyndon Words and Factorizations -/

/-- A word `w` is a *Lyndon word* if it is nonempty and strictly lexicographically smaller than
all its nonempty proper suffixes. -/
structure IsLyndon {α : Type*} [LinearOrder α] (w : List α) : Prop where
  /-- A Lyndon word is nonempty. -/
  ne_nil : w ≠ []
  /-- A Lyndon word is strictly smaller than every nonempty proper suffix. -/
  lt_drop : ∀ i, 0 < i → i < w.length → w < w.drop i

/-- `fs` is the (expanded) Lyndon factorization of `w` if its factors concatenate to `w`, every
factor is a Lyndon word, and the factors are non-increasing in lexicographic order. -/
structure IsLyndonFactorization {α : Type*} [LinearOrder α] (w : List α)
    (fs : List (List α)) : Prop where
  /-- The factors concatenate to `w`. -/
  flatten_eq : fs.flatten = w
  /-- Every factor is a Lyndon word. -/
  mem_isLyndon : ∀ u ∈ fs, IsLyndon u
  /-- The factors are non-increasing in lexicographic order. -/
  chain_ge : fs.IsChain (fun u v ↦ v ≤ u)

/-- Grouped (run-length) Lyndon factorization `λ_1^{p_1}, ..., λ_m^{p_m}` of `w`, matching
Section 2 of `arXiv:2402.19223`. -/
structure IsGroupedLyndonFactorization {α : Type*} [LinearOrder α]
    (w : List α) (gs : List (List α × ℕ)) : Prop where
  /-- The expanded run-length powers concatenate to `w`. -/
  flatten_eq : (gs.map (fun p ↦ wordPow p.1 p.2)).flatten = w
  /-- Every factor is a Lyndon word with positive multiplicity. -/
  mem_spec : ∀ p ∈ gs, IsLyndon p.1 ∧ 1 ≤ p.2
  /-- Consecutive base Lyndon factors strictly decrease. -/
  chain_gt : gs.IsChain (fun p q ↦ q.1 < p.1)

/-- A suffix `x` of `w` is *significant* with respect to a grouped Lyndon factorization `gs` if
`x = λ_i^{p_i} ··· λ_m^{p_m}` and for every `j` with `i ≤ j < m`, `λ_{j+1}^{p_{j+1}} ··· λ_m^{p_m}`
is a prefix of `λ_j^{p_j}`. -/
def IsSignificantSuffix {α : Type*} [LinearOrder α] (w x : List α) : Prop :=
  ∃ gs : List (List α × ℕ), IsGroupedLyndonFactorization w gs ∧
    ∃ i < gs.length,
      x = ((gs.drop i).map (fun p ↦ wordPow p.1 p.2)).flatten ∧
      ∀ j, i ≤ j → (hj : j + 1 < gs.length) →
        ((gs.drop (j + 1)).map (fun p ↦ wordPow p.1 p.2)).flatten <+:
          wordPow (gs[j]'(by omega)).1 (gs[j]'(by omega)).2

theorem isSignificantSuffix_iff {α : Type*} [LinearOrder α] {w x : List α} :
    IsSignificantSuffix w x ↔
      ∃ gs : List (List α × ℕ), IsGroupedLyndonFactorization w gs ∧
        ∃ i < gs.length,
          x = ((gs.drop i).map (fun p ↦ wordPow p.1 p.2)).flatten ∧
          ∀ j, i ≤ j → (hj : j + 1 < gs.length) →
            ((gs.drop (j + 1)).map (fun p ↦ wordPow p.1 p.2)).flatten <+:
              wordPow (gs[j]'(by omega)).1 (gs[j]'(by omega)).2 :=
  Iff.rfl

/-! ## Fibonacci Words and Morphisms -/

/-- The `k`-th finite Fibonacci word `F_k` over `{a, b}`: `F_1 = b`, `F_2 = a`, and
`F_k = F_{k-1} · F_{k-2}` for `k ≥ 3` (with `F_0 = []` for totality). -/
def fibWord {α : Type*} (a b : α) : ℕ → List α
  | 0 => []
  | 1 => [b]
  | 2 => [a]
  | n + 3 => fibWord a b (n + 2) ++ fibWord a b (n + 1)

@[simp] theorem fibWord_zero {α : Type*} (a b : α) : fibWord a b 0 = [] := by
  simp [fibWord]
@[simp] theorem fibWord_one {α : Type*} (a b : α) : fibWord a b 1 = [b] := by
  simp [fibWord]
@[simp] theorem fibWord_two {α : Type*} (a b : α) : fibWord a b 2 = [a] := by
  simp [fibWord]
theorem fibWord_add_three {α : Type*} (a b : α) (n : ℕ) :
    fibWord a b (n + 3) = fibWord a b (n + 2) ++ fibWord a b (n + 1) := by
  rw [fibWord]

theorem fibWord_succ_succ {α : Type*} (a b : α) {k : ℕ} (hk : 3 ≤ k) :
    fibWord a b k = fibWord a b (k - 1) ++ fibWord a b (k - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  exact fibWord_add_three a b n

/-- The length of `F_k` is `Nat.fib k` for every `k : ℕ`. -/
@[simp]
theorem length_fibWord {α : Type*} (a b : α) (k : ℕ) :
    (fibWord a b k).length = Nat.fib k := by
  match k with
  | 0 => simp [fibWord]
  | 1 => simp [fibWord]
  | 2 => simp [fibWord]
  | n + 3 =>
    rw [fibWord_add_three, List.length_append, length_fibWord a b (n + 2),
      length_fibWord a b (n + 1)]
    have hfib : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
      Nat.fib_add_two (n := n + 1)
    omega

/-- The companion word `G_k = F_{k-2} · F_{k-1}` (for `k ≥ 3`; `[]` otherwise). -/
def fibG {α : Type*} (a b : α) (k : ℕ) : List α :=
  if 3 ≤ k then fibWord a b (k - 2) ++ fibWord a b (k - 1) else []

theorem fibG_of_ge_three {α : Type*} (a b : α) {k : ℕ} (hk : 3 ≤ k) :
    fibG a b k = fibWord a b (k - 2) ++ fibWord a b (k - 1) := by
  simp [fibG, hk]

theorem length_fibG {α : Type*} (a b : α) {k : ℕ} (hk : 3 ≤ k) :
    (fibG a b k).length = Nat.fib k := by
  rw [fibG_of_ge_three a b hk, List.length_append, length_fibWord, length_fibWord]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  have hfib : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) :=
    Nat.fib_add_two (n := n + 1)
  have h1 : n + 3 - 2 = n + 1 := by omega
  have h2 : n + 3 - 1 = n + 2 := by omega
  rw [h1, h2, hfib]

/-- Predicate asserting that every symbol of `w` is either `a` or `b`. -/
structure IsBinary {α : Type*} (a b : α) (w : List α) : Prop where
  /-- Every character of `w` equals `a` or `b`. -/
  mem : ∀ c ∈ w, c = a ∨ c = b

theorem isBinary_fibWord {α : Type*} (a b : α) (k : ℕ) :
    IsBinary a b (fibWord a b k) := by
  refine ⟨?_⟩
  match k with
  | 0 => intro _ hc; simp at hc
  | 1 => intro c hc; simp only [fibWord_one, List.mem_singleton] at hc; exact Or.inr hc
  | 2 => intro c hc; simp only [fibWord_two, List.mem_singleton] at hc; exact Or.inl hc
  | n + 3 =>
    intro c hc
    rw [fibWord_add_three, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact (isBinary_fibWord a b (n + 2)).mem c h1
    · exact (isBinary_fibWord a b (n + 1)).mem c h2

/-- The standard Fibonacci morphism `σ(a) = ab`, `σ(b) = a` (on `{a, b}`). -/
def fibMorphism {α : Type*} [DecidableEq α] (a b : α) (w : List α) : List α :=
  w.flatMap fun c ↦ if c = a then [a, b] else [a]

@[simp]
theorem fibMorphism_nil {α : Type*} [DecidableEq α] (a b : α) :
    fibMorphism a b [] = [] := by
  simp [fibMorphism]

theorem fibMorphism_cons {α : Type*} [DecidableEq α] (a b c : α) (w : List α) :
    fibMorphism a b (c :: w) = (if c = a then [a, b] else [a]) ++ fibMorphism a b w := by
  simp [fibMorphism]

theorem fibMorphism_append {α : Type*} [DecidableEq α] (a b : α) (u v : List α) :
    fibMorphism a b (u ++ v) = fibMorphism a b u ++ fibMorphism a b v := by
  simp [fibMorphism]

/-- Melançon's Lyndon morphism `φ(a) = aab`, `φ(b) = ab` (on `{a, b}`). -/
def lyndonMorphism {α : Type*} [DecidableEq α] (a b : α) (w : List α) : List α :=
  w.flatMap fun c ↦ if c = a then [a, a, b] else [a, b]

@[simp]
theorem lyndonMorphism_nil {α : Type*} [DecidableEq α] (a b : α) :
    lyndonMorphism a b [] = [] := by
  simp [lyndonMorphism]

theorem lyndonMorphism_cons {α : Type*} [DecidableEq α] (a b c : α) (w : List α) :
    lyndonMorphism a b (c :: w) =
      (if c = a then [a, a, b] else [a, b]) ++ lyndonMorphism a b w := by
  simp [lyndonMorphism]

theorem lyndonMorphism_append {α : Type*} [DecidableEq α] (a b : α) (u v : List α) :
    lyndonMorphism a b (u ++ v) = lyndonMorphism a b u ++ lyndonMorphism a b v := by
  simp [lyndonMorphism]

/-- The `m`-th Lyndon factor `ℓ_m` (`m ≥ 1`) of the infinite Fibonacci word: `ℓ_1 = ab`,
`ℓ_{m+1} = φ(ℓ_m)` (with `ℓ_0 = []` for totality). -/
def lyndonFib {α : Type*} [DecidableEq α] (a b : α) : ℕ → List α
  | 0 => []
  | 1 => [a, b]
  | n + 2 => lyndonMorphism a b (lyndonFib a b (n + 1))

@[simp]
theorem lyndonFib_zero {α : Type*} [DecidableEq α] (a b : α) : lyndonFib a b 0 = [] := by
  simp [lyndonFib]

@[simp]
theorem lyndonFib_one {α : Type*} [DecidableEq α] (a b : α) : lyndonFib a b 1 = [a, b] := by
  simp [lyndonFib]

theorem lyndonFib_add_two {α : Type*} [DecidableEq α] (a b : α) (n : ℕ) :
    lyndonFib a b (n + 2) = lyndonMorphism a b (lyndonFib a b (n + 1)) := by
  rw [lyndonFib]

theorem fib_gt_sub_three (n : ℕ) : n < Nat.fib (n + 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpos : 1 ≤ Nat.fib (n + 2) := Nat.fib_pos.mpr (by omega)
    have hstep : Nat.fib (n + 1 + 3) = Nat.fib (n + 2) + Nat.fib (n + 3) :=
      Nat.fib_add_two (n := n + 2)
    omega

/-- The infinite Fibonacci word `ℱ = lim_{k → ∞} F_k`, represented as `ℕ → α`. -/
def infFibWord {α : Type*} (a b : α) (n : ℕ) : α :=
  (fibWord a b (n + 3))[n]'(by rw [length_fibWord]; exact fib_gt_sub_three n)

theorem infFibWord_eq_getElem {α : Type*} (a b : α) (n : ℕ) :
    infFibWord a b n =
      (fibWord a b (n + 3))[n]'(by rw [length_fibWord]; exact fib_gt_sub_three n) := by
  simp [infFibWord]

/-- Drop the last character of `w` (`w' = w[1..|w|-1]`). -/
def dropLast1 {α : Type*} (w : List α) : List α :=
  w.take (w.length - 1)

/-- Drop the last two characters of `w` (`w'' = w[1..|w|-2]`). -/
def dropLast2 {α : Type*} (w : List α) : List α :=
  w.take (w.length - 2)

theorem dropLast1_eq_take {α : Type*} (w : List α) :
    dropLast1 w = w.take (w.length - 1) := by
  simp [dropLast1]

theorem dropLast2_eq_take {α : Type*} (w : List α) :
    dropLast2 w = w.take (w.length - 2) := by
  simp [dropLast2]

@[simp]
theorem length_dropLast1 {α : Type*} (w : List α) :
    (dropLast1 w).length = w.length - 1 := by
  simp [dropLast1]

@[simp]
theorem length_dropLast2 {α : Type*} (w : List α) :
    (dropLast2 w).length = w.length - 2 := by
  simp [dropLast2]

/-- The substituted Fibonacci word `T_k = F''_k · aa`. For even `2k`, this substitutes the
rightmost `b` of `F_{2k}` with `a`. -/
def editedFibSub {α : Type*} (a b : α) (k : ℕ) : List α :=
  dropLast2 (fibWord a b k) ++ [a, a]

theorem editedFibSub_eq {α : Type*} (a b : α) (k : ℕ) :
    editedFibSub a b k = dropLast2 (fibWord a b k) ++ [a, a] := by
  simp [editedFibSub]

/-- The deletion-edited Fibonacci word `D_k = F''_k · a`. For even `2k`, this deletes the
rightmost `b` of `F_{2k}`. -/
def editedFibDel {α : Type*} (a b : α) (k : ℕ) : List α :=
  dropLast2 (fibWord a b k) ++ [a]

theorem editedFibDel_eq {α : Type*} (a b : α) (k : ℕ) :
    editedFibDel a b k = dropLast2 (fibWord a b k) ++ [a] := by
  simp [editedFibDel]

/-- The binary insertion-edited Fibonacci word `F''_k · aba`. For even `2k`, this inserts `a`
immediately before the rightmost `b` of `F_{2k}`. -/
def editedFibInsBin {α : Type*} (a b : α) (k : ℕ) : List α :=
  dropLast2 (fibWord a b k) ++ [a, b, a]

theorem editedFibInsBin_eq {α : Type*} (a b : α) (k : ℕ) :
    editedFibInsBin a b k = dropLast2 (fibWord a b k) ++ [a, b, a] := by
  simp [editedFibInsBin]

/-- The sentinel insertion-edited Fibonacci word `F''_k · sba` (inserting `s < a < b` immediately
before the rightmost `b` of `F_{2k}`, as in Section 4 of `arXiv:2402.19223`). -/
def editedFibInsSentinel {α : Type*} (s a b : α) (k : ℕ) : List α :=
  dropLast2 (fibWord a b k) ++ [s, b, a]

theorem editedFibInsSentinel_eq {α : Type*} (s a b : α) (k : ℕ) :
    editedFibInsSentinel s a b k = dropLast2 (fibWord a b k) ++ [s, b, a] := by
  simp [editedFibInsSentinel]

/-! ## Edit Distance and Compression Sensitivity Measures -/

/-- Unit-cost Levenshtein edit distance `ed(w₁, w₂)`, reusing
`Cslib.Algorithms.Lean.EditDistance.editDist Costs.unit`. -/
abbrev editDistUnit {α : Type*} [DecidableEq α] (w₁ w₂ : List α) : ℕ :=
  editDist Costs.unit w₁ w₂

/-- Set of substitution sensitivity ratios for a single word `w₁`. -/
def msSubWordSet {α : Type*} [LinearOrder α] (w₁ : List α) : Set ℝ :=
  { r : ℝ | ∃ w₂ : List α, w₂.length = w₁.length ∧ editDistUnit w₁ w₂ = 1 ∧
      r = (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ) }

/-- Multiplicative sensitivity of lex-parse on `w₁` under a single substitution
(`MS_sub(v, w₁)`). -/
noncomputable def msSubWord {α : Type*} [LinearOrder α] (w₁ : List α) : ℝ :=
  sSup (msSubWordSet w₁)

/-- Set of all substitution sensitivity ratios over words of length `n`. -/
def msSubRatios (α : Type*) [LinearOrder α] (n : ℕ) : Set ℝ :=
  { r : ℝ | ∃ w₁ w₂ : List α, w₁.length = n ∧ w₂.length = n ∧ editDistUnit w₁ w₂ = 1 ∧
      r = (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ) }

/-- Worst-case multiplicative substitution sensitivity `MS_sub(v, n)`. -/
noncomputable def msSub (α : Type*) [LinearOrder α] (n : ℕ) : ℝ :=
  sSup (msSubRatios α n)

/-- Set of all insertion sensitivity ratios over words of length `n`. -/
def msInsRatios (α : Type*) [LinearOrder α] (n : ℕ) : Set ℝ :=
  { r : ℝ | ∃ w₁ w₂ : List α, w₁.length = n ∧ w₂.length = n + 1 ∧ editDistUnit w₁ w₂ = 1 ∧
      r = (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ) }

/-- Worst-case multiplicative insertion sensitivity `MS_ins(v, n)`. -/
noncomputable def msIns (α : Type*) [LinearOrder α] (n : ℕ) : ℝ :=
  sSup (msInsRatios α n)

/-- Set of all deletion sensitivity ratios over words of length `n`. -/
def msDelRatios (α : Type*) [LinearOrder α] (n : ℕ) : Set ℝ :=
  { r : ℝ | ∃ w₁ w₂ : List α, w₁.length = n ∧ w₂.length = n - 1 ∧ editDistUnit w₁ w₂ = 1 ∧
      r = (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ) }

/-- Worst-case multiplicative deletion sensitivity `MS_del(v, n)`. -/
noncomputable def msDel (α : Type*) [LinearOrder α] (n : ℕ) : ℝ :=
  sSup (msDelRatios α n)

/-- Set of alphabet-ordering sensitivity ratios for a single word `w`. -/
def aosWordSet {α : Type*} (w : List α) : Set ℝ :=
  { r : ℝ | ∃ (lo₁ lo₂ : LinearOrder α),
      r = (@lexParseSize α lo₂ w : ℝ) / (@lexParseSize α lo₁ w : ℝ) }

/-- Alphabet-ordering sensitivity of lex-parse on a word `w` (`AOS(v, w)`). -/
noncomputable def aosWord {α : Type*} (w : List α) : ℝ :=
  sSup (aosWordSet w)

/-- Set of all alphabet-ordering sensitivity ratios over words of length `n`. -/
def aosRatios (α : Type*) (n : ℕ) : Set ℝ :=
  { r : ℝ | ∃ (w : List α) (lo₁ lo₂ : LinearOrder α), w.length = n ∧
      r = (@lexParseSize α lo₂ w : ℝ) / (@lexParseSize α lo₁ w : ℝ) }

/-- Worst-case alphabet-ordering sensitivity `AOS(v, n)`. -/
noncomputable def aos (α : Type*) (n : ℕ) : ℝ :=
  sSup (aosRatios α n)

theorem msSubWord_eq_sSup {α : Type*} [LinearOrder α] (w₁ : List α) :
    msSubWord w₁ = sSup (msSubWordSet w₁) := by
  simp [msSubWord]

theorem msSub_eq_sSup (α : Type*) [LinearOrder α] (n : ℕ) :
    msSub α n = sSup (msSubRatios α n) := by
  simp [msSub]

theorem msIns_eq_sSup (α : Type*) [LinearOrder α] (n : ℕ) :
    msIns α n = sSup (msInsRatios α n) := by
  simp [msIns]

theorem msDel_eq_sSup (α : Type*) [LinearOrder α] (n : ℕ) :
    msDel α n = sSup (msDelRatios α n) := by
  simp [msDel]

theorem aosWord_eq_sSup {α : Type*} (w : List α) :
    aosWord w = sSup (aosWordSet w) := by
  simp [aosWord]

theorem aos_eq_sSup (α : Type*) (n : ℕ) :
    aos α n = sSup (aosRatios α n) := by
  simp [aos]

theorem mem_msSubRatios {α : Type*} [LinearOrder α] {n : ℕ} {r : ℝ} :
    r ∈ msSubRatios α n ↔ ∃ w₁ w₂ : List α, w₁.length = n ∧ w₂.length = n ∧
      editDistUnit w₁ w₂ = 1 ∧ r = (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ) :=
  Iff.rfl

theorem mem_msInsRatios {α : Type*} [LinearOrder α] {n : ℕ} {r : ℝ} :
    r ∈ msInsRatios α n ↔ ∃ w₁ w₂ : List α, w₁.length = n ∧ w₂.length = n + 1 ∧
      editDistUnit w₁ w₂ = 1 ∧ r = (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ) :=
  Iff.rfl

theorem mem_msDelRatios {α : Type*} [LinearOrder α] {n : ℕ} {r : ℝ} :
    r ∈ msDelRatios α n ↔ ∃ w₁ w₂ : List α, w₁.length = n ∧ w₂.length = n - 1 ∧
      editDistUnit w₁ w₂ = 1 ∧ r = (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ) :=
  Iff.rfl

theorem mem_aosRatios {α : Type*} {n : ℕ} {r : ℝ} :
    r ∈ aosRatios α n ↔ ∃ (w : List α) (lo₁ lo₂ : LinearOrder α), w.length = n ∧
      r = (@lexParseSize α lo₂ w : ℝ) / (@lexParseSize α lo₁ w : ℝ) :=
  Iff.rfl

private theorem finite_ratio_set (M N : ℕ) :
    ({ r : ℝ | ∃ a ≤ M, ∃ b ≤ N, r = (b : ℝ) / (a : ℝ) }).Finite := by
  let S : Finset ℝ :=
    ((Finset.range (M + 1)) ×ˢ (Finset.range (N + 1))).image
      (fun p ↦ (p.2 : ℝ) / (p.1 : ℝ))
  refine S.finite_toSet.subset ?_
  rintro r ⟨a, ha, b, hb, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, rfl⟩)

theorem finite_msSubRatios (α : Type*) [LinearOrder α] (n : ℕ) :
    (msSubRatios α n).Finite := by
  refine (finite_ratio_set n n).subset ?_
  rintro r ⟨w₁, w₂, h1, h2, _, rfl⟩
  exact ⟨lexParseSize w₁, h1 ▸ lexParseSize_le_length w₁,
    lexParseSize w₂, h2 ▸ lexParseSize_le_length w₂, rfl⟩

theorem finite_msInsRatios (α : Type*) [LinearOrder α] (n : ℕ) :
    (msInsRatios α n).Finite := by
  refine (finite_ratio_set n (n + 1)).subset ?_
  rintro r ⟨w₁, w₂, h1, h2, _, rfl⟩
  exact ⟨lexParseSize w₁, h1 ▸ lexParseSize_le_length w₁,
    lexParseSize w₂, h2 ▸ lexParseSize_le_length w₂, rfl⟩

theorem finite_msDelRatios (α : Type*) [LinearOrder α] (n : ℕ) :
    (msDelRatios α n).Finite := by
  refine (finite_ratio_set n (n - 1)).subset ?_
  rintro r ⟨w₁, w₂, h1, h2, _, rfl⟩
  exact ⟨lexParseSize w₁, h1 ▸ lexParseSize_le_length w₁,
    lexParseSize w₂, h2 ▸ lexParseSize_le_length w₂, rfl⟩

theorem finite_aosRatios (α : Type*) (n : ℕ) :
    (aosRatios α n).Finite := by
  refine (finite_ratio_set n n).subset ?_
  rintro r ⟨w, lo₁, lo₂, hw, rfl⟩
  exact ⟨@lexParseSize α lo₁ w, hw ▸ @lexParseSize_le_length α lo₁ w,
    @lexParseSize α lo₂ w, hw ▸ @lexParseSize_le_length α lo₂ w, rfl⟩

theorem bddAbove_msSubRatios (α : Type*) [LinearOrder α] (n : ℕ) :
    BddAbove (msSubRatios α n) :=
  (finite_msSubRatios α n).bddAbove

theorem bddAbove_msInsRatios (α : Type*) [LinearOrder α] (n : ℕ) :
    BddAbove (msInsRatios α n) :=
  (finite_msInsRatios α n).bddAbove

theorem bddAbove_msDelRatios (α : Type*) [LinearOrder α] (n : ℕ) :
    BddAbove (msDelRatios α n) :=
  (finite_msDelRatios α n).bddAbove

theorem bddAbove_aosRatios (α : Type*) (n : ℕ) :
    BddAbove (aosRatios α n) :=
  (finite_aosRatios α n).bddAbove

theorem le_msSub_of_mem {α : Type*} [LinearOrder α] {n : ℕ} {w₁ w₂ : List α}
    (h1 : w₁.length = n) (h2 : w₂.length = n) (hed : editDistUnit w₁ w₂ = 1) :
    (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ) ≤ msSub α n :=
  le_csSup (bddAbove_msSubRatios α n) ⟨w₁, w₂, h1, h2, hed, rfl⟩

theorem le_msIns_of_mem {α : Type*} [LinearOrder α] {n : ℕ} {w₁ w₂ : List α}
    (h1 : w₁.length = n) (h2 : w₂.length = n + 1) (hed : editDistUnit w₁ w₂ = 1) :
    (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ) ≤ msIns α n :=
  le_csSup (bddAbove_msInsRatios α n) ⟨w₁, w₂, h1, h2, hed, rfl⟩

theorem le_msDel_of_mem {α : Type*} [LinearOrder α] {n : ℕ} {w₁ w₂ : List α}
    (h1 : w₁.length = n) (h2 : w₂.length = n - 1) (hed : editDistUnit w₁ w₂ = 1) :
    (lexParseSize w₂ : ℝ) / (lexParseSize w₁ : ℝ) ≤ msDel α n :=
  le_csSup (bddAbove_msDelRatios α n) ⟨w₁, w₂, h1, h2, hed, rfl⟩

theorem le_aos_of_mem {α : Type*} {n : ℕ} {w : List α} (lo₁ lo₂ : LinearOrder α)
    (hw : w.length = n) :
    (@lexParseSize α lo₂ w : ℝ) / (@lexParseSize α lo₁ w : ℝ) ≤ aos α n :=
  le_csSup (bddAbove_aosRatios α n) ⟨w, lo₁, lo₂, hw, rfl⟩

theorem msSub_nonneg (α : Type*) [LinearOrder α] (n : ℕ) : 0 ≤ msSub α n := by
  by_cases hne : (msSubRatios α n).Nonempty
  · obtain ⟨r, hr⟩ := hne
    have hr0 : 0 ≤ r := by
      obtain ⟨w₁, w₂, _, _, _, hEq⟩ := hr
      rw [hEq]; positivity
    exact le_trans hr0 (le_csSup (bddAbove_msSubRatios α n) hr)
  · rw [msSub, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

theorem msIns_nonneg (α : Type*) [LinearOrder α] (n : ℕ) : 0 ≤ msIns α n := by
  by_cases hne : (msInsRatios α n).Nonempty
  · obtain ⟨r, hr⟩ := hne
    have hr0 : 0 ≤ r := by
      obtain ⟨w₁, w₂, _, _, _, hEq⟩ := hr
      rw [hEq]; positivity
    exact le_trans hr0 (le_csSup (bddAbove_msInsRatios α n) hr)
  · rw [msIns, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

theorem msDel_nonneg (α : Type*) [LinearOrder α] (n : ℕ) : 0 ≤ msDel α n := by
  by_cases hne : (msDelRatios α n).Nonempty
  · obtain ⟨r, hr⟩ := hne
    have hr0 : 0 ≤ r := by
      obtain ⟨w₁, w₂, _, _, _, hEq⟩ := hr
      rw [hEq]; positivity
    exact le_trans hr0 (le_csSup (bddAbove_msDelRatios α n) hr)
  · rw [msDel, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

theorem aos_nonneg (α : Type*) (n : ℕ) : 0 ≤ aos α n := by
  by_cases hne : (aosRatios α n).Nonempty
  · obtain ⟨r, hr⟩ := hne
    have hr0 : 0 ≤ r := by
      obtain ⟨w, lo₁, lo₂, _, hEq⟩ := hr
      rw [hEq]; positivity
    exact le_trans hr0 (le_csSup (bddAbove_aosRatios α n) hr)
  · rw [aos, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

private theorem editScript_id_src {α : Type*} (l : List α) :
    EditScript.src (l.map fun c ↦ EditOp.sub c c) = l := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [EditOp.src, ih]

private theorem editScript_id_tgt {α : Type*} (l : List α) :
    EditScript.tgt (l.map fun c ↦ EditOp.sub c c) = l := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [EditOp.tgt, ih]

private theorem editScript_id_cost {α : Type*} [DecidableEq α] (l : List α) :
    EditScript.cost Costs.unit (l.map fun c ↦ EditOp.sub c c) = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [EditOp.cost, ih]

private theorem editScript_src_eq_tgt_of_cost_zero {α : Type*} [DecidableEq α]
    (s : EditScript α) (hs : s.cost Costs.unit = 0) : s.src = s.tgt := by
  induction s with
  | nil => simp
  | cons o s ih =>
    rw [EditScript.cost_cons] at hs
    cases o with
    | del x => simp [EditOp.cost] at hs
    | ins y => simp [EditOp.cost] at hs
    | sub x y =>
      simp only [EditOp.cost, Costs.unit_sub] at hs
      split_ifs at hs with hxy
      · subst hxy
        simp [EditOp.src, EditOp.tgt, ih (by omega)]
      · omega

/-- Edit distance `1` witness for a single-character substitution. -/
theorem editDistUnit_eq_one_of_sub {α : Type*} [DecidableEq α] {u v : List α} {a b : α}
    (hab : a ≠ b) :
    editDistUnit (u ++ [a] ++ v) (u ++ [b] ++ v) = 1 := by
  have hle : editDistUnit (u ++ [a] ++ v) (u ++ [b] ++ v) ≤ 1 := by
    let s : EditScript α :=
      u.map (fun c ↦ .sub c c) ++ [.sub a b] ++ v.map (fun c ↦ .sub c c)
    have hsrc : s.src = u ++ [a] ++ v := by
      simp [s, EditScript.src_append, EditOp.src, editScript_id_src]
    have htgt : s.tgt = u ++ [b] ++ v := by
      simp [s, EditScript.tgt_append, EditOp.tgt, editScript_id_tgt]
    have hcost : s.cost Costs.unit = 1 := by
      simp [s, EditScript.cost_append, EditOp.cost, hab, editScript_id_cost]
    simpa only [editDistUnit, hsrc, htgt, hcost] using editDist_le_cost Costs.unit s
  have hne : editDistUnit (u ++ [a] ++ v) (u ++ [b] ++ v) ≠ 0 := by
    intro h0
    have hspec := optScript_spec Costs.unit (u ++ [a] ++ v) (u ++ [b] ++ v)
    rw [show editDist Costs.unit (u ++ [a] ++ v) (u ++ [b] ++ v) = 0 from h0] at hspec
    have hsame : u ++ [a] ++ v = u ++ [b] ++ v :=
      hspec.1.symm.trans ((editScript_src_eq_tgt_of_cost_zero _ hspec.2.2).trans hspec.2.1)
    simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
      List.cons.injEq] at hsame
    exact hab hsame.1
  omega

/-- Edit distance `1` witness for a single-character deletion. -/
theorem editDistUnit_eq_one_of_del {α : Type*} [DecidableEq α] (u v : List α) (a : α) :
    editDistUnit (u ++ [a] ++ v) (u ++ v) = 1 := by
  have hle : editDistUnit (u ++ [a] ++ v) (u ++ v) ≤ 1 := by
    let s : EditScript α :=
      u.map (fun c ↦ .sub c c) ++ [.del a] ++ v.map (fun c ↦ .sub c c)
    have hsrc : s.src = u ++ [a] ++ v := by
      simp [s, EditScript.src_append, EditOp.src, editScript_id_src]
    have htgt : s.tgt = u ++ v := by
      simp [s, EditScript.tgt_append, EditOp.tgt, editScript_id_tgt]
    have hcost : s.cost Costs.unit = 1 := by
      simp [s, EditScript.cost_append, EditOp.cost, editScript_id_cost]
    simpa only [editDistUnit, hsrc, htgt, hcost] using editDist_le_cost Costs.unit s
  have hne : editDistUnit (u ++ [a] ++ v) (u ++ v) ≠ 0 := by
    intro h0
    have hspec := optScript_spec Costs.unit (u ++ [a] ++ v) (u ++ v)
    rw [show editDist Costs.unit (u ++ [a] ++ v) (u ++ v) = 0 from h0] at hspec
    have hsame : u ++ [a] ++ v = u ++ v :=
      hspec.1.symm.trans ((editScript_src_eq_tgt_of_cost_zero _ hspec.2.2).trans hspec.2.1)
    have hlen := congrArg List.length hsame
    simp at hlen
  omega

/-- Edit distance `1` witness for a single-character insertion. -/
theorem editDistUnit_eq_one_of_ins {α : Type*} [DecidableEq α] (u v : List α) (b : α) :
    editDistUnit (u ++ v) (u ++ [b] ++ v) = 1 := by
  have hle : editDistUnit (u ++ v) (u ++ [b] ++ v) ≤ 1 := by
    let s : EditScript α :=
      u.map (fun c ↦ .sub c c) ++ [.ins b] ++ v.map (fun c ↦ .sub c c)
    have hsrc : s.src = u ++ v := by
      simp [s, EditScript.src_append, EditOp.src, editScript_id_src]
    have htgt : s.tgt = u ++ [b] ++ v := by
      simp [s, EditScript.tgt_append, EditOp.tgt, editScript_id_tgt]
    have hcost : s.cost Costs.unit = 1 := by
      simp [s, EditScript.cost_append, EditOp.cost, editScript_id_cost]
    simpa only [editDistUnit, hsrc, htgt, hcost] using editDist_le_cost Costs.unit s
  have hne : editDistUnit (u ++ v) (u ++ [b] ++ v) ≠ 0 := by
    intro h0
    have hspec := optScript_spec Costs.unit (u ++ v) (u ++ [b] ++ v)
    rw [show editDist Costs.unit (u ++ v) (u ++ [b] ++ v) = 0 from h0] at hspec
    have hsame : u ++ v = u ++ [b] ++ v :=
      hspec.1.symm.trans ((editScript_src_eq_tgt_of_cost_zero _ hspec.2.2).trans hspec.2.1)
    have hlen := congrArg List.length hsame
    simp at hlen
  omega

end Papers.arxiv_2402_19223
