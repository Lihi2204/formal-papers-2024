module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geyang Wang, Qi Wang, "On the maximum size
   of variable-length non-overlapping codes", arXiv:2402.18896 (v1),
   https://arxiv.org/abs/2402.18896v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.NonOverlapping
public import Mathlib.Data.Finset.Powerset
public import Mathlib.InformationTheory.Coding.PrefixFree

import Mathlib.Data.Fintype.BigOperators

/-!
# Preliminaries: Word Prefixes, Suffixes, Non-Overlapping Codes, and Prefix Codes

This module formalizes Section 2 of Geyang Wang and Qi Wang, *On the maximum size of
variable-length non-overlapping codes* (`arXiv:2402.18896v1`):

- Length-$k$ prefixes $\mathrm{Pre}(\boldsymbol{s}, k)$ (`wordPrefix`) and suffixes
  $\mathrm{Suf}(\boldsymbol{s}, k)$ (`wordSuffix`), together with the finite sets of nontrivial
  prefixes $\mathrm{Pre}(\boldsymbol{s})$ (`properPrefixes`) and nontrivial suffixes
  $\mathrm{Suf}(\boldsymbol{s})$ (`properSuffixes`).
- Equivalence of the index-slice subword condition
  $\boldsymbol{u} = (v_{j+1}, v_{j+2}, \dots, v_{j+|\boldsymbol{u}|})$ for
  $0 \le j \le |\boldsymbol{v}| - |\boldsymbol{u}|$ with `List.IsInfix` (`<:+:`).
- Fixed-length and variable-length $q$-ary code ambient spaces $\mathbb{Z}_q^n$
  (`List.wordsOfLength (Fin q) n`) and $\bigcup_{i=2}^n \mathbb{Z}_q^i$ (`varLenWords`),
  non-overlapping codes on the canonical `List.IsStrongNonOverlappingSet` carrier (proven
  equivalent to Definition 1 via `isStrongNonOverlappingSet_iff_disjoint_and_not_isInfix`),
  maximal and maximum non-overlapping codes, the maximum fixed-length code cardinality $C(n, q)$
  (`maxFixedCodeSize`), the two-alphabet prefix/suffix construction `prefixSuffixFixedCode`
  witnessing $C(m, q) \ge k (q - k)^{m - 1}$, and the paper's classic construction
  `classicFixedCode` witnessing $C(m, q) \ge (q - 1)^{m - 1}$.
- Prefix codes (`IsPaperPrefixCode`), equivalence with `InformationTheory.IsPrefixFree`, and the
  inclusion of non-overlapping codes into prefix codes.

## Main declarations

- `Papers.arxiv_2402_18896.wordPrefix`, `Papers.arxiv_2402_18896.wordSuffix`,
  `Papers.arxiv_2402_18896.properPrefixes`, `Papers.arxiv_2402_18896.properSuffixes`:
  length-$k$ prefixes/suffixes and nontrivial prefix/suffix sets of a codeword.
- `Papers.arxiv_2402_18896.varLenWords`, `Papers.arxiv_2402_18896.IsVarLenCode`,
  `Papers.arxiv_2402_18896.IsFixedLenCode`: bounded variable-length and fixed-length code
  predicates.
- `Papers.arxiv_2402_18896.isStrongNonOverlappingSet_iff_disjoint_and_not_isInfix`,
  `Papers.arxiv_2402_18896.IsVarLenNonOverlapping`,
  `Papers.arxiv_2402_18896.IsFixedLenNonOverlapping`: Definition 1 equivalence on canonical
  `List.IsStrongNonOverlappingSet` and variable- and fixed-length non-overlapping code predicates.
- `Papers.arxiv_2402_18896.IsMaximalVarLenNonOverlapping`,
  `Papers.arxiv_2402_18896.IsMaximumVarLenNonOverlapping`,
  `Papers.arxiv_2402_18896.IsMaximalFixedLenNonOverlapping`,
  `Papers.arxiv_2402_18896.IsMaximumFixedLenNonOverlapping`,
  `Papers.arxiv_2402_18896.maxFixedCodeSize`,
  `Papers.arxiv_2402_18896.prefixSuffixFixedCode`,
  `Papers.arxiv_2402_18896.classicFixedCode`:
  maximal and maximum non-overlapping codes, $C(n, q)$, and explicit fixed-length constructions.
- `Papers.arxiv_2402_18896.IsPaperPrefixCode`,
  `Papers.arxiv_2402_18896.isPaperPrefixCode_of_isStrongNonOverlappingSet`,
  `Papers.arxiv_2402_18896.isPrefixFree_of_isStrongNonOverlappingSet`: prefix code definition
  (Definition 2) and proof that every non-overlapping code is a prefix code.

## Source correspondence

Corresponds to `maxsize_arxiv.tex`:
- Lines 115–123 ($\mathrm{Pre}(\boldsymbol{s}, k)$, $\mathrm{Suf}(\boldsymbol{s}, k)$,
  $\mathrm{Pre}(\boldsymbol{s})$, $\mathrm{Suf}(\boldsymbol{s})$) — `wordPrefix`, `wordSuffix`,
  `properPrefixes`, `properSuffixes`.
- `\label{def-noc}` (Definition 1, lines 125–131) — `List.IsStrongNonOverlappingSet`,
  `isStrongNonOverlappingSet_iff_disjoint_and_not_isInfix`, `IsVarLenNonOverlapping`,
  `IsFixedLenNonOverlapping`, `isInfix_iff_exists_slice`.
- Line 91 & line 133 (fixed-length simplification, concrete binary examples, maximal and maximum
  codes, $C(n, q)$) — `isFixedLenNonOverlapping_iff_disjoint`,
  `not_isStrongNonOverlappingSet_singleton_1001`,
  `not_isStrongNonOverlappingSet_pair_1100_10`,
  `isStrongNonOverlappingSet_pair_11000_11010`, `IsMaximalVarLenNonOverlapping`,
  `IsMaximumVarLenNonOverlapping`, `IsMaximalFixedLenNonOverlapping`,
  `IsMaximumFixedLenNonOverlapping`, `maxFixedCodeSize`.
- `\label{def-pc}` (Definition 2, lines 135–141) — `IsPaperPrefixCode`,
  `isPaperPrefixCode_iff_isPrefixFree`, `isPaperPrefixCode_of_isStrongNonOverlappingSet`,
  `isPrefixFree_of_isStrongNonOverlappingSet`.
- Lines 374–381 (classic fixed-length non-overlapping code construction) — `classicFixedCode`,
  `isFixedLenNonOverlapping_classicFixedCode`, `card_classicFixedCode`,
  `pow_sub_one_le_maxFixedCodeSize`, and the generalized `prefixSuffixFixedCode` /
  `mul_pow_le_maxFixedCodeSize`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_18896

open InformationTheory List

section PrefixesAndSuffixes

variable {α : Type*}

/-- The prefix $\mathrm{Pre}(\boldsymbol{s}, k)$ of length $k$ of a word `s : List α`, defined as
`s.take k`. -/
def wordPrefix (s : List α) (k : ℕ) : List α := s.take k

lemma wordPrefix_def (s : List α) (k : ℕ) : wordPrefix s k = s.take k := rfl

@[simp, grind =]
lemma wordPrefix_zero (s : List α) : wordPrefix s 0 = [] := rfl

@[simp, grind =]
lemma wordPrefix_length (s : List α) : wordPrefix s s.length = s := take_length

@[simp, grind =]
lemma length_wordPrefix (s : List α) (k : ℕ) : (wordPrefix s k).length = min k s.length :=
  length_take

lemma length_wordPrefix_of_le {s : List α} {k : ℕ} (hk : k ≤ s.length) :
    (wordPrefix s k).length = k :=
  length_take_of_le hk

lemma wordPrefix_isPrefix (s : List α) (k : ℕ) : wordPrefix s k <+: s :=
  take_prefix k s

lemma wordPrefix_append_of_le {u v : List α} {k : ℕ} (hk : k ≤ u.length) :
    wordPrefix (u ++ v) k = wordPrefix u k :=
  take_append_of_le_length hk

/-- The suffix $\mathrm{Suf}(\boldsymbol{s}, k)$ of length $k$ of a word `s : List α`, defined as
`s.drop (s.length - k)`. -/
def wordSuffix (s : List α) (k : ℕ) : List α := s.drop (s.length - k)

lemma wordSuffix_def (s : List α) (k : ℕ) : wordSuffix s k = s.drop (s.length - k) := rfl

@[simp, grind =]
lemma wordSuffix_zero (s : List α) : wordSuffix s 0 = [] := by
  simp [wordSuffix]

@[simp, grind =]
lemma wordSuffix_length (s : List α) : wordSuffix s s.length = s := by
  simp [wordSuffix]

@[simp, grind =]
lemma length_wordSuffix (s : List α) (k : ℕ) : (wordSuffix s k).length = min k s.length := by
  simp only [wordSuffix, length_drop]
  omega

lemma length_wordSuffix_of_le {s : List α} {k : ℕ} (hk : k ≤ s.length) :
    (wordSuffix s k).length = k := by
  simp only [length_wordSuffix, Nat.min_eq_left hk]

lemma wordSuffix_isSuffix (s : List α) (k : ℕ) : wordSuffix s k <:+ s :=
  drop_suffix (s.length - k) s

lemma wordPrefix_append_wordSuffix (s : List α) (k : ℕ) :
    wordPrefix s (s.length - k) ++ wordSuffix s k = s :=
  take_append_drop (s.length - k) s

lemma wordSuffix_append_of_le {u v : List α} {k : ℕ} (hk : k ≤ v.length) :
    wordSuffix (u ++ v) k = wordSuffix v k := by
  simp only [wordSuffix, length_append]
  have hsub : u.length + v.length - k = u.length + (v.length - k) := by omega
  rw [hsub, ← drop_drop, drop_left]

lemma wordSuffix_wordSuffix_of_le {s : List α} {k m : ℕ} (hkm : k ≤ m) (hms : m ≤ s.length) :
    wordSuffix (wordSuffix s m) k = wordSuffix s k := by
  simp only [wordSuffix, length_drop]
  have h1 : s.length - (s.length - m) - k = m - k := by omega
  have h2 : s.length - m + (m - k) = s.length - k := by omega
  rw [h1, drop_drop, h2]

lemma wordPrefix_wordSuffix_append {u v : List α} {k m : ℕ}
    (hkv : k ≤ v.length) (hm : k < m) (hmu : m ≤ u.length + k) :
    wordPrefix (wordSuffix (u ++ wordSuffix v k) m) (m - k) = wordSuffix u (m - k) := by
  have hv_len : (wordSuffix v k).length = k := length_wordSuffix_of_le hkv
  have hsplit : wordSuffix (u ++ wordSuffix v k) m =
      wordSuffix u (m - k) ++ wordSuffix v k := by
    rw [wordSuffix_def (u ++ wordSuffix v k), length_append, hv_len]
    have hsub : u.length + k - m = u.length - (m - k) := by omega
    rw [hsub, drop_append_of_le_length (by omega), ← wordSuffix_def]
  rw [hsplit]
  have hu_len : (wordSuffix u (m - k)).length = m - k :=
    length_wordSuffix_of_le (by omega)
  rw [wordPrefix_def, take_append_of_le_length hu_len.ge, take_of_length_le hu_len.le]

/-- Exact characterization of `List.IsInfix` (`u <:+: v`) via contiguous index slices
$(v_{j+1}, \dots, v_{j+|u|}) = (v.\mathrm{drop}\ j).\mathrm{take}\ |u|$ for
$0 \le j \le |v| - |u|$, matching Condition 2) of Definition 1. -/
theorem isInfix_iff_exists_slice {u v : List α} :
    u <:+: v ↔ u.length ≤ v.length ∧ ∃ j ≤ v.length - u.length, u = (v.drop j).take u.length := by
  constructor
  · rintro ⟨l, r, rfl⟩
    refine ⟨by simp only [length_append]; omega, l.length,
      by simp only [length_append]; omega, ?_⟩
    rw [append_assoc, drop_left, take_left]
  · rintro ⟨_, j, _, hu⟩
    refine ⟨v.take j, (v.drop j).drop u.length, ?_⟩
    calc
      v.take j ++ u ++ (v.drop j).drop u.length
        = v.take j ++ ((v.drop j).take u.length ++ (v.drop j).drop u.length) := by
          rw [append_assoc, ← hu]
      _ = v := by rw [take_append_drop, take_append_drop]

end PrefixesAndSuffixes

section ProperPrefixSuffixSets

variable {α : Type*} [DecidableEq α]

/-- The finite set $\mathrm{Pre}(\boldsymbol{s}) =
\{\mathrm{Pre}(\boldsymbol{s}, k) : k = 1, \dots, |\boldsymbol{s}| - 1\}$ of all nontrivial
prefixes of a codeword `s : List α`. -/
def properPrefixes (s : List α) : Finset (List α) :=
  (Finset.Ico 1 s.length).image (wordPrefix s)

lemma properPrefixes_def (s : List α) :
    properPrefixes s = (Finset.Ico 1 s.length).image (wordPrefix s) := rfl

@[simp, grind =]
lemma mem_properPrefixes_iff {w s : List α} :
    w ∈ properPrefixes s ↔ 1 ≤ w.length ∧ w.length < s.length ∧ wordPrefix s w.length = w := by
  rw [properPrefixes_def, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_Ico] at hk
    have hlen : (wordPrefix s k).length = k := length_wordPrefix_of_le hk.2.le
    rw [hlen]
    exact ⟨hk.1, hk.2, rfl⟩
  · rintro ⟨h1, h2, hw⟩
    exact ⟨w.length, Finset.mem_Ico.mpr ⟨h1, h2⟩, hw⟩

lemma mem_properPrefixes_iff_isPrefix {w s : List α} :
    w ∈ properPrefixes s ↔ w ≠ [] ∧ w.length < s.length ∧ w <+: s := by
  rw [mem_properPrefixes_iff]
  constructor
  · rintro ⟨h1, h2, hw⟩
    exact ⟨ne_nil_of_length_pos h1, h2, hw ▸ wordPrefix_isPrefix s w.length⟩
  · rintro ⟨hne, hlt, ⟨r, rfl⟩⟩
    exact ⟨length_pos_of_ne_nil hne, hlt, take_left⟩

/-- The finite set $\mathrm{Suf}(\boldsymbol{s}) =
\{\mathrm{Suf}(\boldsymbol{s}, k) : k = 1, \dots, |\boldsymbol{s}| - 1\}$ of all nontrivial
suffixes of a codeword `s : List α`. -/
def properSuffixes (s : List α) : Finset (List α) :=
  (Finset.Ico 1 s.length).image (wordSuffix s)

lemma properSuffixes_def (s : List α) :
    properSuffixes s = (Finset.Ico 1 s.length).image (wordSuffix s) := rfl

@[simp, grind =]
lemma mem_properSuffixes_iff {w s : List α} :
    w ∈ properSuffixes s ↔ 1 ≤ w.length ∧ w.length < s.length ∧ wordSuffix s w.length = w := by
  rw [properSuffixes_def, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_Ico] at hk
    have hlen : (wordSuffix s k).length = k := length_wordSuffix_of_le hk.2.le
    rw [hlen]
    exact ⟨hk.1, hk.2, rfl⟩
  · rintro ⟨h1, h2, hw⟩
    exact ⟨w.length, Finset.mem_Ico.mpr ⟨h1, h2⟩, hw⟩

lemma mem_properSuffixes_iff_isSuffix {w s : List α} :
    w ∈ properSuffixes s ↔ w ≠ [] ∧ w.length < s.length ∧ w <:+ s := by
  rw [mem_properSuffixes_iff]
  constructor
  · rintro ⟨h1, h2, hw⟩
    exact ⟨ne_nil_of_length_pos h1, h2, hw ▸ wordSuffix_isSuffix s w.length⟩
  · rintro ⟨hne, hlt, ⟨l, rfl⟩⟩
    refine ⟨length_pos_of_ne_nil hne, hlt, ?_⟩
    simp only [wordSuffix, length_append, Nat.add_sub_cancel, drop_left]

lemma mem_properPrefixes_inter_properSuffixes_iff {w u v : List α} :
    w ∈ properPrefixes u ∩ properSuffixes v ↔
      1 ≤ w.length ∧ w.length < u.length ∧ w.length < v.length ∧
        wordPrefix u w.length = w ∧ wordSuffix v w.length = w := by
  simp only [Finset.mem_inter, mem_properPrefixes_iff, mem_properSuffixes_iff]
  tauto

lemma isInfix_of_mem_properPrefixes {w s : List α} (h : w ∈ properPrefixes s) : w <:+: s :=
  (mem_properPrefixes_iff_isPrefix.mp h).2.2.isInfix

lemma isInfix_of_mem_properSuffixes {w s : List α} (h : w ∈ properSuffixes s) : w <:+: s :=
  (mem_properSuffixes_iff_isSuffix.mp h).2.2.isInfix

end ProperPrefixSuffixSets

section NonOverlappingCodes

variable {α : Type*}

/-- The ambient finite set $\bigcup_{i=2}^n A^i$ of codewords over a finite alphabet `α` with
length between $2$ and $n$. -/
def varLenWords (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) : Finset (List α) :=
  (Finset.Icc 2 n).biUnion (wordsOfLength α)

lemma varLenWords_def (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) :
    varLenWords α n = (Finset.Icc 2 n).biUnion (wordsOfLength α) := rfl

@[simp, grind =]
lemma mem_varLenWords_iff [Fintype α] [DecidableEq α] {n : ℕ} {w : List α} :
    w ∈ varLenWords α n ↔ 2 ≤ w.length ∧ w.length ≤ n := by
  simp only [varLenWords_def, Finset.mem_biUnion, Finset.mem_Icc, mem_wordsOfLength]
  exact ⟨fun ⟨i, hi, hw⟩ ↦ hw ▸ hi, fun h ↦ ⟨w.length, h, rfl⟩⟩

/-- Predicate asserting that $S$ is a variable-length code with codeword lengths in $[2, n]$,
i.e., $S \subseteq \bigcup_{i=2}^n A^i$. -/
def IsVarLenCode (n : ℕ) (S : Finset (List α)) : Prop :=
  ∀ s ∈ S, 2 ≤ s.length ∧ s.length ≤ n

@[simp, grind =]
lemma isVarLenCode_iff {n : ℕ} {S : Finset (List α)} :
    IsVarLenCode n S ↔ ∀ s ∈ S, 2 ≤ s.length ∧ s.length ≤ n := Iff.rfl

lemma isVarLenCode_iff_subset_varLenWords [Fintype α] [DecidableEq α] {n : ℕ}
    {S : Finset (List α)} :
    IsVarLenCode n S ↔ S ⊆ varLenWords α n := by
  simp only [IsVarLenCode, Finset.subset_iff, mem_varLenWords_iff]

/-- Predicate asserting that $S$ is a fixed-length code of codeword length $n$, i.e.,
$S \subseteq A^n$. -/
def IsFixedLenCode (n : ℕ) (S : Finset (List α)) : Prop :=
  ∀ s ∈ S, s.length = n

@[simp, grind =]
lemma isFixedLenCode_iff {n : ℕ} {S : Finset (List α)} :
    IsFixedLenCode n S ↔ ∀ s ∈ S, s.length = n := Iff.rfl

lemma isFixedLenCode_iff_subset_wordsOfLength [Fintype α] [DecidableEq α] {n : ℕ}
    {S : Finset (List α)} :
    IsFixedLenCode n S ↔ S ⊆ wordsOfLength α n := by
  simp only [IsFixedLenCode, Finset.subset_iff, mem_wordsOfLength]

lemma IsFixedLenCode.isVarLenCode {n : ℕ} {S : Finset (List α)} (hn : 2 ≤ n)
    (hS : IsFixedLenCode n S) : IsVarLenCode n S :=
  fun s hs ↦ ⟨by rw [hS s hs]; exact hn, by rw [hS s hs]⟩

/-- **Definition 1 equivalence**: The canonical
`List.IsStrongNonOverlappingSet (S : Set (List α))` predicate from
`PaperLib.Combinatorics.Words.NonOverlapping` coincides exactly with Definition 1 of the paper:
1) For all $\boldsymbol{u}, \boldsymbol{v} \in S$ (possibly identical),
   $\mathrm{Pre}(\boldsymbol{u}) \cap \mathrm{Suf}(\boldsymbol{v}) = \emptyset$;
2) For all distinct $\boldsymbol{u}, \boldsymbol{v} \in S$ with
   $|\boldsymbol{u}| \le |\boldsymbol{v}|$, $\boldsymbol{v}$ does not contain $\boldsymbol{u}$ as
   a contiguous subword. -/
theorem isStrongNonOverlappingSet_iff_disjoint_and_not_isInfix [DecidableEq α]
    {S : Finset (List α)} :
    IsStrongNonOverlappingSet (S : Set (List α)) ↔
      (∀ u ∈ S, ∀ v ∈ S, Disjoint (properPrefixes u) (properSuffixes v)) ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u.length ≤ v.length → ¬ (u <:+: v) := by
  constructor
  · intro hS
    refine ⟨fun u hu v hv ↦ ?_, fun u hu v hv hne _ ⟨l, r, hlr⟩ ↦ ?_⟩
    · rw [Finset.disjoint_left]
      intro w hwu hwv
      rcases mem_properPrefixes_iff_isPrefix.mp hwu with ⟨hw_ne, hwu_lt, hwu_pre⟩
      rcases mem_properSuffixes_iff_isSuffix.mp hwv with ⟨_, hwv_lt, hwv_suf⟩
      exact ((hS u hu v hv).isNonOverlapping.isCrossBifixFree w hw_ne hwu_lt hwv_lt).1
        ⟨hwu_pre, hwv_suf⟩
    · have hlr_ne : l ≠ [] ∨ r ≠ [] := by
        by_contra hnil
        rw [not_or, not_not, not_not] at hnil
        exact hne (by simpa [hnil.1, hnil.2] using hlr)
      exact ((hS u hu v hv).2 l r hlr_ne).1 hlr.symm
  · rintro ⟨hdisj, hinf⟩ u hu v hv
    have hcross : ∀ x ∈ S, ∀ y ∈ S, IsCrossBifixFree x y := by
      intro x hx y hy p hp hpx hpy
      refine ⟨fun ⟨hpre, hsuf⟩ ↦ ?_, fun ⟨hpre, hsuf⟩ ↦ ?_⟩
      · exact Finset.disjoint_left.mp (hdisj x hx y hy)
          (mem_properPrefixes_iff_isPrefix.mpr ⟨hp, hpx, hpre⟩)
          (mem_properSuffixes_iff_isSuffix.mpr ⟨hp, hpy, hsuf⟩)
      · exact Finset.disjoint_left.mp (hdisj y hy x hx)
          (mem_properPrefixes_iff_isPrefix.mpr ⟨hp, hpy, hpre⟩)
          (mem_properSuffixes_iff_isSuffix.mpr ⟨hp, hpx, hsuf⟩)
    have hno : List.IsNonOverlapping u v :=
      ⟨isCrossBifixFree_self_iff_isBifixFree.mp (hcross u hu u hu),
        isCrossBifixFree_self_iff_isBifixFree.mp (hcross v hv v hv),
        hcross u hu v hv⟩
    refine ⟨hno, fun l r hne ↦ ⟨fun hv_eq ↦ ?_, fun hu_eq ↦ ?_⟩⟩
    · have hpos : 0 < l.length + r.length := by
        rcases hne with hl | hr
        · have := length_pos_of_ne_nil hl; omega
        · have := length_pos_of_ne_nil hr; omega
      have hlen_lt : u.length < v.length := by
        have hvlen := congrArg length hv_eq
        simp only [length_append] at hvlen
        omega
      exact hinf u hu v hv (fun h ↦ hlen_lt.ne (congrArg length h)) hlen_lt.le ⟨l, r, hv_eq.symm⟩
    · have hpos : 0 < l.length + r.length := by
        rcases hne with hl | hr
        · have := length_pos_of_ne_nil hl; omega
        · have := length_pos_of_ne_nil hr; omega
      have hlen_lt : v.length < u.length := by
        have hulen := congrArg length hu_eq
        simp only [length_append] at hulen
        omega
      exact hinf v hv u hu (fun h ↦ hlen_lt.ne (congrArg length h)) hlen_lt.le ⟨l, r, hu_eq.symm⟩

lemma not_mem_properPrefixes_and_properSuffixes_of_isStrongNonOverlappingSet [DecidableEq α]
    {S : Finset (List α)} (hS : IsStrongNonOverlappingSet (S : Set (List α)))
    {u v w : List α} (hu : u ∈ S) (hv : v ∈ S)
    (hwu : w ∈ properPrefixes u) (hwv : w ∈ properSuffixes v) : False :=
  Finset.disjoint_left.mp
    ((isStrongNonOverlappingSet_iff_disjoint_and_not_isInfix.mp hS).1 u hu v hv) hwu hwv

lemma not_isInfix_of_isStrongNonOverlappingSet {S : Finset (List α)}
    (hS : IsStrongNonOverlappingSet (S : Set (List α)))
    {u v : List α} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    ¬ (u <:+: v) := by
  rintro ⟨l, r, hlr⟩
  have hlr_ne : l ≠ [] ∨ r ≠ [] := by
    by_contra hnil
    rw [not_or, not_not, not_not] at hnil
    exact hne (by simpa [hnil.1, hnil.2] using hlr)
  exact ((hS u hu v hv).2 l r hlr_ne).1 hlr.symm

lemma eq_of_isInfix_of_isStrongNonOverlappingSet {S : Finset (List α)}
    (hS : IsStrongNonOverlappingSet (S : Set (List α)))
    {u v : List α} (hu : u ∈ S) (hv : v ∈ S) (hinf : u <:+: v) :
    u = v := by
  by_contra hne
  exact not_isInfix_of_isStrongNonOverlappingSet hS hu hv hne hinf

/-- A variable-length non-overlapping code $S \subseteq \bigcup_{i=2}^n A^i$ (Definition 1). -/
def IsVarLenNonOverlapping (n : ℕ) (S : Finset (List α)) : Prop :=
  IsVarLenCode n S ∧ IsStrongNonOverlappingSet (S : Set (List α))

@[simp, grind =]
lemma isVarLenNonOverlapping_iff {n : ℕ} {S : Finset (List α)} :
    IsVarLenNonOverlapping n S ↔
      IsVarLenCode n S ∧ IsStrongNonOverlappingSet (S : Set (List α)) := Iff.rfl

/-- A fixed-length non-overlapping code $S \subseteq A^n$ of codeword length $n$. -/
def IsFixedLenNonOverlapping (n : ℕ) (S : Finset (List α)) : Prop :=
  IsFixedLenCode n S ∧ IsStrongNonOverlappingSet (S : Set (List α))

@[simp, grind =]
lemma isFixedLenNonOverlapping_iff {n : ℕ} {S : Finset (List α)} :
    IsFixedLenNonOverlapping n S ↔
      IsFixedLenCode n S ∧ IsStrongNonOverlappingSet (S : Set (List α)) := Iff.rfl

lemma IsFixedLenNonOverlapping.isVarLenNonOverlapping {n : ℕ} {S : Finset (List α)} (hn : 2 ≤ n)
    (hS : IsFixedLenNonOverlapping n S) : IsVarLenNonOverlapping n S :=
  ⟨hS.1.isVarLenCode hn, hS.2⟩

/-- For fixed-length codes $S \subseteq A^n$, strong non-overlappingness coincides with
`List.IsNonOverlappingSet` (Section 1, line 91). -/
theorem isFixedLenNonOverlapping_iff_isNonOverlappingSet {n : ℕ} {S : Finset (List α)} :
    IsFixedLenNonOverlapping n S ↔
      IsFixedLenCode n S ∧ IsNonOverlappingSet (S : Set (List α)) := by
  constructor
  · exact fun ⟨hfix, hstrong⟩ ↦ ⟨hfix, hstrong.isNonOverlappingSet⟩
  · rintro ⟨hfix, hno⟩
    exact ⟨hfix,
      (isStrongNonOverlappingSet_of_forall_length_eq (s := n) fun u hu ↦ hfix u hu).mp hno⟩

/-- When all codewords in $S$ have the same length $n$, Condition 2) of Definition 1 is
automatically satisfied (Section 1, line 91). -/
theorem isStrongNonOverlappingSet_of_isFixedLenCode [DecidableEq α] {n : ℕ}
    {S : Finset (List α)} (hfix : IsFixedLenCode n S)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, Disjoint (properPrefixes u) (properSuffixes v)) :
    IsStrongNonOverlappingSet (S : Set (List α)) := by
  rw [isStrongNonOverlappingSet_iff_disjoint_and_not_isInfix]
  refine ⟨hdisj, fun u hu v hv hne _ ⟨l, r, hlr⟩ ↦ hne ?_⟩
  have hlen := congrArg length hlr
  simp only [length_append, hfix u hu, hfix v hv] at hlen
  have hl : l = [] := eq_nil_of_length_eq_zero (by omega)
  have hr : r = [] := eq_nil_of_length_eq_zero (by omega)
  subst hl; subst hr
  simpa using hlr

/-- For fixed-length codes $S \subseteq A^n$, non-overlapping reduces to prefix-suffix
disjointness $\mathrm{Pre}(\boldsymbol{u}) \cap \mathrm{Suf}(\boldsymbol{v}) = \emptyset$. -/
theorem isFixedLenNonOverlapping_iff_disjoint [DecidableEq α] {n : ℕ} {S : Finset (List α)} :
    IsFixedLenNonOverlapping n S ↔
      IsFixedLenCode n S ∧ ∀ u ∈ S, ∀ v ∈ S, Disjoint (properPrefixes u) (properSuffixes v) :=
  ⟨fun ⟨hfix, hno⟩ ↦ ⟨hfix, (isStrongNonOverlappingSet_iff_disjoint_and_not_isInfix.mp hno).1⟩,
    fun ⟨hfix, hdisj⟩ ↦ ⟨hfix, isStrongNonOverlappingSet_of_isFixedLenCode hfix hdisj⟩⟩

end NonOverlappingCodes

section ExamplesAndExtremalCodes

open InformationTheory List

/-- Concrete example from Section 2 (line 133): the binary word $1001$ is overlapping since
$\mathrm{Pre}(1001, 1) = \mathrm{Suf}(1001, 1) = 1$. -/
theorem not_isStrongNonOverlappingSet_singleton_1001 :
    ¬ IsStrongNonOverlappingSet
      (({[1, 0, 0, 1]} : Finset (List (Fin 2))) : Set (List (Fin 2))) := by
  decide

/-- Concrete example from Section 2 (line 133): the binary code $\{1100, 10\}$ is overlapping
since $10$ is a subword of $1100$. -/
theorem not_isStrongNonOverlappingSet_pair_1100_10 :
    ¬ IsStrongNonOverlappingSet
      (({[1, 1, 0, 0], [1, 0]} : Finset (List (Fin 2))) : Set (List (Fin 2))) := by
  decide

/-- Concrete example from Section 2 (line 133): the binary code $\{11000, 11010\}$ is
non-overlapping. -/
theorem isStrongNonOverlappingSet_pair_11000_11010 :
    IsStrongNonOverlappingSet
      (({[1, 1, 0, 0, 0], [1, 1, 0, 1, 0]} : Finset (List (Fin 2))) : Set (List (Fin 2))) := by
  decide

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A variable-length non-overlapping code $S \subseteq \bigcup_{i=2}^n A^i$ is *maximal* (or
*non-expandable*, Section 2, line 133) if for every $x \in \bigcup_{i=2}^n A^i \setminus S$,
$S \cup \{x\}$ is overlapping. -/
def IsMaximalVarLenNonOverlapping (n : ℕ) (S : Finset (List α)) : Prop :=
  IsVarLenNonOverlapping n S ∧
    ∀ x ∈ varLenWords α n \ S,
      ¬ IsStrongNonOverlappingSet ((insert x S : Finset (List α)) : Set (List α))

/-- A variable-length non-overlapping code $S \subseteq \bigcup_{i=2}^n A^i$ is *maximum*
(Section 2, line 133) if $|S'| \le |S|$ for every variable-length non-overlapping code
$S' \subseteq \bigcup_{i=2}^n A^i$. -/
def IsMaximumVarLenNonOverlapping (n : ℕ) (S : Finset (List α)) : Prop :=
  IsVarLenNonOverlapping n S ∧
    ∀ S' : Finset (List α), IsVarLenNonOverlapping n S' → S'.card ≤ S.card

/-- A fixed-length non-overlapping code $S \subseteq A^n$ is *maximal* (or *non-expandable*,
Section 2, line 133) if for every $x \in A^n \setminus S$, $S \cup \{x\}$ is overlapping. -/
def IsMaximalFixedLenNonOverlapping (n : ℕ) (S : Finset (List α)) : Prop :=
  IsFixedLenNonOverlapping n S ∧
    ∀ x ∈ wordsOfLength α n \ S,
      ¬ IsStrongNonOverlappingSet ((insert x S : Finset (List α)) : Set (List α))

/-- A fixed-length non-overlapping code $S \subseteq A^n$ is *maximum* (Section 2, line 133) if
$|S'| \le |S|$ for every fixed-length non-overlapping code $S' \subseteq A^n$. -/
def IsMaximumFixedLenNonOverlapping (n : ℕ) (S : Finset (List α)) : Prop :=
  IsFixedLenNonOverlapping n S ∧
    ∀ S' : Finset (List α), IsFixedLenNonOverlapping n S' → S'.card ≤ S.card

/-- Every maximum variable-length non-overlapping code is maximal (non-expandable). -/
theorem IsMaximumVarLenNonOverlapping.isMaximalVarLenNonOverlapping {n : ℕ} {S : Finset (List α)}
    (hS : IsMaximumVarLenNonOverlapping n S) : IsMaximalVarLenNonOverlapping n S := by
  refine ⟨hS.1, fun x hx hno ↦ ?_⟩
  rw [Finset.mem_sdiff] at hx
  have hvar : IsVarLenNonOverlapping n (insert x S) := by
    refine ⟨fun s hs ↦ ?_, hno⟩
    rw [Finset.mem_insert] at hs
    rcases hs with rfl | hsS
    · exact mem_varLenWords_iff.mp hx.1
    · exact hS.1.1 s hsS
  have hle := hS.2 (insert x S) hvar
  rw [Finset.card_insert_of_notMem hx.2] at hle
  omega

/-- Every maximum fixed-length non-overlapping code is maximal (non-expandable). -/
theorem IsMaximumFixedLenNonOverlapping.isMaximalFixedLenNonOverlapping {n : ℕ}
    {S : Finset (List α)} (hS : IsMaximumFixedLenNonOverlapping n S) :
    IsMaximalFixedLenNonOverlapping n S := by
  refine ⟨hS.1, fun x hx hno ↦ ?_⟩
  rw [Finset.mem_sdiff] at hx
  have hfix : IsFixedLenNonOverlapping n (insert x S) := by
    refine ⟨fun s hs ↦ ?_, hno⟩
    rw [Finset.mem_insert] at hs
    rcases hs with rfl | hsS
    · exact mem_wordsOfLength.mp hx.1
    · exact hS.1.1 s hsS
  have hle := hS.2 (insert x S) hfix
  rw [Finset.card_insert_of_notMem hx.2] at hle
  omega

/-- The finite family of all fixed-length $q$-ary non-overlapping codes of length $n$ over
$\mathbb{Z}_q = \mathrm{Fin}\ q$. -/
def fixedLenNonOverlappingCodes (n q : ℕ) : Finset (Finset (List (Fin q))) :=
  (wordsOfLength (Fin q) n).powerset.filter fun S ↦
    IsStrongNonOverlappingSet (S : Set (List (Fin q)))

@[simp, grind =]
lemma mem_fixedLenNonOverlappingCodes_iff {n q : ℕ} {S : Finset (List (Fin q))} :
    S ∈ fixedLenNonOverlappingCodes n q ↔ IsFixedLenNonOverlapping n S := by
  simp only [fixedLenNonOverlappingCodes, Finset.mem_filter, Finset.mem_powerset,
    IsFixedLenNonOverlapping, isFixedLenCode_iff_subset_wordsOfLength]

lemma empty_mem_fixedLenNonOverlappingCodes (n q : ℕ) :
    ∅ ∈ fixedLenNonOverlappingCodes n q := by
  rw [mem_fixedLenNonOverlappingCodes_iff]
  exact ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ hu ↦ False.elim (by simp at hu)⟩

lemma fixedLenNonOverlappingCodes_nonempty (n q : ℕ) :
    (fixedLenNonOverlappingCodes n q).Nonempty :=
  ⟨∅, empty_mem_fixedLenNonOverlappingCodes n q⟩

/-- $C(n, q)$, the maximum size of a $q$-ary fixed-length non-overlapping code of length $n$
(Section 1, line 96; Section 3, Theorem 2). -/
def maxFixedCodeSize (n q : ℕ) : ℕ :=
  (fixedLenNonOverlappingCodes n q).sup Finset.card

lemma maxFixedCodeSize_def (n q : ℕ) :
    maxFixedCodeSize n q = (fixedLenNonOverlappingCodes n q).sup Finset.card := rfl

/-- Every fixed-length $q$-ary non-overlapping code $S$ of length $n$ has cardinality at most
$C(n, q)$. -/
theorem IsFixedLenNonOverlapping.card_le_maxFixedCodeSize {n q : ℕ} {S : Finset (List (Fin q))}
    (hS : IsFixedLenNonOverlapping n S) : S.card ≤ maxFixedCodeSize n q :=
  Finset.le_sup (f := Finset.card) (mem_fixedLenNonOverlappingCodes_iff.mpr hS)

/-- For every $n, q \in \mathbb{N}$, there exists a maximum fixed-length $q$-ary non-overlapping
code of length $n$ achieving cardinality $C(n, q)$. -/
theorem exists_isFixedLenNonOverlapping_card_eq_maxFixedCodeSize (n q : ℕ) :
    ∃ S : Finset (List (Fin q)),
      IsFixedLenNonOverlapping n S ∧ S.card = maxFixedCodeSize n q := by
  obtain ⟨S, hS_mem, hS_sup⟩ :=
    Finset.exists_mem_eq_sup (fixedLenNonOverlappingCodes n q)
      (fixedLenNonOverlappingCodes_nonempty n q) Finset.card
  exact ⟨S, mem_fixedLenNonOverlappingCodes_iff.mp hS_mem, hS_sup.symm⟩

/-- A fixed-length $q$-ary code $S$ of length $n$ is maximum (`IsMaximumFixedLenNonOverlapping`)
if and only if it is fixed-length non-overlapping and $|S| = C(n, q)$. -/
theorem isMaximumFixedLenNonOverlapping_iff_card_eq {n q : ℕ} {S : Finset (List (Fin q))} :
    IsMaximumFixedLenNonOverlapping n S ↔
      IsFixedLenNonOverlapping n S ∧ S.card = maxFixedCodeSize n q := by
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, le_antisymm hS.card_le_maxFixedCodeSize ?_⟩
    obtain ⟨T, hT, hTcard⟩ := exists_isFixedLenNonOverlapping_card_eq_maxFixedCodeSize n q
    exact hTcard ▸ hmax T hT
  · rintro ⟨hS, hcard⟩
    exact ⟨hS, fun S' hS' ↦ hcard ▸ hS'.card_le_maxFixedCodeSize⟩

/-- Two-part prefix/suffix fixed-length $q$-ary code construction of length $m$ with parameter
$k \le q$:
$S_{m,q,k} = \{\boldsymbol{x} \in \mathbb{Z}_q^m \mid x_1 < k,\ x_i \ge k
\text{ for } 2 \le i \le m\}$. -/
def prefixSuffixFixedCode (m q k : ℕ) : Finset (List (Fin q)) :=
  (wordsOfLength (Fin q) m).filter fun x ↦
    (∃ a : Fin q, x.head? = some a ∧ a.1 < k) ∧ ∀ b ∈ x.tail, k ≤ b.1

@[simp, grind =]
lemma mem_prefixSuffixFixedCode_iff {m q k : ℕ} {x : List (Fin q)} :
    x ∈ prefixSuffixFixedCode m q k ↔
      x.length = m ∧ (∃ a : Fin q, x.head? = some a ∧ a.1 < k) ∧ ∀ b ∈ x.tail, k ≤ b.1 := by
  simp only [prefixSuffixFixedCode, Finset.mem_filter, mem_wordsOfLength]

/-- For all $m, q, k \in \mathbb{N}$, `prefixSuffixFixedCode m q k` is a fixed-length
non-overlapping code of length $m$. -/
theorem isFixedLenNonOverlapping_prefixSuffixFixedCode (m q k : ℕ) :
    IsFixedLenNonOverlapping m (prefixSuffixFixedCode m q k) := by
  rw [isFixedLenNonOverlapping_iff_disjoint]
  refine ⟨fun x hx ↦ (mem_prefixSuffixFixedCode_iff.mp hx).1, fun u hu v hv ↦ ?_⟩
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rcases mem_prefixSuffixFixedCode_iff.mp hu with ⟨_, ⟨a₀, hu_head, ha₀⟩, _⟩
  rcases mem_prefixSuffixFixedCode_iff.mp hv with ⟨_, _, hv_tail⟩
  rcases mem_properPrefixes_iff_isPrefix.mp hwu with ⟨hw_ne, _, hpref⟩
  rcases mem_properSuffixes_iff_isSuffix.mp hwv with ⟨_, hlt_v, hsuf⟩
  cases w with
  | nil => exact hw_ne rfl
  | cons a ws =>
    rcases hpref with ⟨r, hr⟩
    have ha_eq : a = a₀ := by
      rw [← hr, cons_append, head?_cons, Option.some.injEq] at hu_head
      exact hu_head
    rcases hsuf with ⟨l, hl⟩
    have hl_ne : l ≠ [] := by
      intro hl_nil
      subst hl_nil
      simp only [nil_append] at hl
      rw [hl] at hlt_v
      exact Nat.lt_irrefl _ hlt_v
    cases l with
    | nil => exact hl_ne rfl
    | cons b ls =>
      have ha_mem_tail : a ∈ v.tail := by
        rw [← hl, cons_append, tail_cons]
        exact mem_append_right _ mem_cons_self
      have ha_ge : k ≤ a.1 := hv_tail a ha_mem_tail
      rw [ha_eq] at ha_ge
      omega

/-- For $m \ge 1$ and $k \le q$, `prefixSuffixFixedCode m q k` has cardinality
$k (q - k)^{m - 1}$. -/
theorem card_prefixSuffixFixedCode {m q k : ℕ} (hm : 1 ≤ m) (hkq : k ≤ q) :
    (prefixSuffixFixedCode m q k).card = k * (q - k) ^ (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  let Pre : Type := {a : Fin q // a.1 < k}
  let Suf : Type := {b : Fin q // k ≤ b.1}
  have hcard_pre : Fintype.card Pre = k := by
    let e : Pre ≃ Fin k :=
      { toFun := fun a ↦ ⟨a.1.1, a.2⟩
        invFun := fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hkq⟩, i.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcard_suf : Fintype.card Suf = q - k := by
    let e : Suf ≃ Fin (q - k) :=
      { toFun := fun b ↦ ⟨b.1.1 - k, by have := b.1.2; have := b.2; omega⟩
        invFun := fun i ↦ ⟨⟨k + i.1, by have := i.2; omega⟩, Nat.le_add_right k i.1⟩
        left_inv := fun ⟨⟨x, hx⟩, hxk⟩ ↦ Subtype.ext (Fin.ext (Nat.add_sub_of_le hxk))
        right_inv := fun ⟨i, hi⟩ ↦ Fin.ext (by dsimp; omega) }
    rw [Fintype.card_congr e, Fintype.card_fin]
  let f : Pre × (Fin r → Suf) → List (Fin q) := fun p ↦ p.1.1 :: ofFn (fun i ↦ (p.2 i).1)
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ h
    simp only [f, cons.injEq] at h
    have hfn := ofFn_injective h.2
    exact Prod.ext (Subtype.ext h.1) (funext fun i ↦ Subtype.ext (congrFun hfn i))
  have himg : prefixSuffixFixedCode (1 + r) q k = Finset.univ.image f := by
    ext x
    rw [mem_prefixSuffixFixedCode_iff, Finset.mem_image]
    constructor
    · rintro ⟨hlen, ⟨a₀, hhead, ha₀⟩, htail⟩
      cases x with
      | nil => simp only [length_nil] at hlen; omega
      | cons a xs =>
        simp only [head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hxs_len : xs.length = r := by simp only [length_cons] at hlen; omega
        refine ⟨(⟨a, ha₀⟩, fun i ↦ ⟨xs[i.1]'(by omega), htail _ (getElem_mem _)⟩),
          Finset.mem_univ _, ?_⟩
        simp only [f, cons.injEq, true_and]
        exact (ext_getElem (by simp [hxs_len]) (by simp)).symm
    · rintro ⟨⟨a, g⟩, _, rfl⟩
      refine ⟨by simp [f]; omega, ⟨a.1, rfl, a.2⟩, ?_⟩
      intro b hb
      simp only [f, tail_cons, mem_ofFn] at hb
      rcases hb with ⟨i, rfl⟩
      exact (g i).2
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, hcard_pre, hcard_suf]

/-- Generalized lower bound on $C(m, q)$ from `prefixSuffixFixedCode`: for $m \ge 1$ and $k \le q$,
$k (q - k)^{m - 1} \le C(m, q)$. -/
theorem mul_pow_le_maxFixedCodeSize {m q k : ℕ} (hm : 1 ≤ m) (hkq : k ≤ q) :
    k * (q - k) ^ (m - 1) ≤ maxFixedCodeSize m q := by
  rw [← card_prefixSuffixFixedCode hm hkq]
  exact (isFixedLenNonOverlapping_prefixSuffixFixedCode m q k).card_le_maxFixedCodeSize

/-- The classic fixed-length $q$-ary non-overlapping code construction (Section 4, proof of
Theorem 4, lines 374–377):
$S = \{\boldsymbol{x} \in \mathbb{Z}_q^m \mid x_1 = 0,\ x_i \ne 0 \text{ for } 2 \le i \le m\}$. -/
def classicFixedCode (m q : ℕ) [NeZero q] : Finset (List (Fin q)) :=
  (wordsOfLength (Fin q) m).filter fun x ↦
    x.head? = some 0 ∧ ∀ a ∈ x.tail, a ≠ 0

@[simp, grind =]
lemma mem_classicFixedCode_iff {m q : ℕ} [NeZero q] {x : List (Fin q)} :
    x ∈ classicFixedCode m q ↔
      x.length = m ∧ x.head? = some 0 ∧ ∀ a ∈ x.tail, a ≠ 0 := by
  simp only [classicFixedCode, Finset.mem_filter, mem_wordsOfLength]

/-- `classicFixedCode m q` coincides with the $k = 1$ instance `prefixSuffixFixedCode m q 1`. -/
lemma classicFixedCode_eq_prefixSuffixFixedCode (m q : ℕ) [NeZero q] :
    classicFixedCode m q = prefixSuffixFixedCode m q 1 := by
  ext x
  rw [mem_classicFixedCode_iff, mem_prefixSuffixFixedCode_iff]
  have hhead : x.head? = some (0 : Fin q) ↔ ∃ a : Fin q, x.head? = some a ∧ a.1 < 1 := by
    constructor
    · intro h
      exact ⟨0, h, by simp⟩
    · rintro ⟨a, ha, ha1⟩
      have : a = 0 := Fin.ext (by have h0 : (0 : Fin q).1 = 0 := Fin.val_zero q; omega)
      rwa [this] at ha
  have htail : (∀ a ∈ x.tail, a ≠ (0 : Fin q)) ↔ ∀ b ∈ x.tail, 1 ≤ b.1 := by
    refine forall₂_congr fun a _ ↦ ?_
    constructor
    · intro hne
      have : a.1 ≠ 0 := fun h ↦ hne (Fin.ext (by simp [h]))
      omega
    · intro hge h0
      rw [h0] at hge
      simp at hge
  rw [hhead, htail]

/-- For all $m \in \mathbb{N}$ and $q \ge 1$ (`[NeZero q]`), the classic construction
`classicFixedCode m q` is a fixed-length non-overlapping code of length $m$. -/
theorem isFixedLenNonOverlapping_classicFixedCode (m q : ℕ) [NeZero q] :
    IsFixedLenNonOverlapping m (classicFixedCode m q) := by
  rw [classicFixedCode_eq_prefixSuffixFixedCode]
  exact isFixedLenNonOverlapping_prefixSuffixFixedCode m q 1

/-- For $m \ge 1$ and $q \ge 1$, `classicFixedCode m q` has cardinality $(q - 1)^{m - 1}$. -/
theorem card_classicFixedCode {m q : ℕ} [NeZero q] (hm : 1 ≤ m) :
    (classicFixedCode m q).card = (q - 1) ^ (m - 1) := by
  rw [classicFixedCode_eq_prefixSuffixFixedCode,
    card_prefixSuffixFixedCode hm (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)), one_mul]

/-- Classic lower bound on $C(m, q)$ (Section 4, line 380): for $m \ge 1$ and $q \ge 1$,
$(q - 1)^{m - 1} \le C(m, q)$. -/
theorem pow_sub_one_le_maxFixedCodeSize {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    (q - 1) ^ (m - 1) ≤ maxFixedCodeSize m q := by
  simpa using mul_pow_le_maxFixedCodeSize (k := 1) hm hq

end ExamplesAndExtremalCodes

section PrefixCodes

variable {α : Type*}

/-- **Definition 2 (Prefix codes)**: A code $S \subseteq \bigcup_{i=2}^n A^i$ is called a
*prefix code* if $\boldsymbol{u} \notin \mathrm{Pre}(\boldsymbol{v})$ for all distinct codewords
$\boldsymbol{u}, \boldsymbol{v} \in S$. -/
def IsPaperPrefixCode [DecidableEq α] (S : Finset (List α)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ∉ properPrefixes v

@[simp, grind =]
lemma isPaperPrefixCode_iff [DecidableEq α] {S : Finset (List α)} :
    IsPaperPrefixCode S ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u ∉ properPrefixes v := Iff.rfl

/-- For any code $S$ not containing the empty word `[]`, Definition 2 (`IsPaperPrefixCode S`) is
equivalent to Mathlib's `InformationTheory.IsPrefixFree (S : Set (List α))`. -/
theorem isPaperPrefixCode_iff_isPrefixFree [DecidableEq α] {S : Finset (List α)} (hε : [] ∉ S) :
    IsPaperPrefixCode S ↔ IsPrefixFree (S : Set (List α)) := by
  constructor
  · intro h u hu v hv hpref
    by_contra hne
    have hu_ne : u ≠ [] := fun hnil ↦ hε (hnil ▸ hu)
    have hlt : u.length < v.length :=
      Nat.lt_of_le_of_ne hpref.length_le fun hlen ↦ hne (hpref.eq_of_length hlen)
    exact h u hu v hv hne (mem_properPrefixes_iff_isPrefix.mpr ⟨hu_ne, hlt, hpref⟩)
  · intro h u hu v hv hne hmem
    exact hne (h u hu v hv (mem_properPrefixes_iff_isPrefix.mp hmem).2.2)

/-- Every non-overlapping code is a prefix code in the sense of Definition 2 (Section 2,
line 135). -/
theorem isPaperPrefixCode_of_isStrongNonOverlappingSet [DecidableEq α] {S : Finset (List α)}
    (hS : IsStrongNonOverlappingSet (S : Set (List α))) :
    IsPaperPrefixCode S := by
  intro u hu v hv hne hmem
  exact not_isInfix_of_isStrongNonOverlappingSet hS hu hv hne (isInfix_of_mem_properPrefixes hmem)

/-- Every non-overlapping code not containing the empty word `[]` is prefix-free in the sense of
`InformationTheory.IsPrefixFree`. -/
theorem isPrefixFree_of_isStrongNonOverlappingSet {S : Finset (List α)}
    (hS : IsStrongNonOverlappingSet (S : Set (List α))) (hε : [] ∉ S) :
    IsPrefixFree (S : Set (List α)) := by
  classical
  exact (isPaperPrefixCode_iff_isPrefixFree hε).mp
    (isPaperPrefixCode_of_isStrongNonOverlappingSet hS)

/-- Every variable-length non-overlapping code $S \subseteq \bigcup_{i=2}^n A^i$ is prefix-free
in the sense of `InformationTheory.IsPrefixFree`. -/
theorem IsVarLenNonOverlapping.isPrefixFree {n : ℕ} {S : Finset (List α)}
    (hS : IsVarLenNonOverlapping n S) : IsPrefixFree (S : Set (List α)) := by
  refine isPrefixFree_of_isStrongNonOverlappingSet hS.2 fun hnil ↦ ?_
  have h2 := (hS.1 [] hnil).1
  simp at h2

end PrefixCodes

end Papers.arxiv_2402_18896

end
