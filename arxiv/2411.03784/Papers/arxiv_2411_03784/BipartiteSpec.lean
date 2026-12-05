module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Optimal prefix-suffix
   queries with applications", arXiv:2411.03784, https://arxiv.org/abs/2411.03784. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03784.Combinatorics
public import CslibFrontier.Algorithms.Lean.KMP.Basic

/-!
# Bipartite Pattern Matching Specification and Reduction to `PrefSuf`

This module formalizes the *bipartite pattern matching* problem from Solon P. Pissis, *Optimal
prefix-suffix queries with applications* (`arXiv:2411.03784`, Section 3, `main.tex:192-212`) and
proves its exact 1-to-1 reduction to KMP prefix-suffix scanning plus one `PrefSuf` query per edge.

## Main definitions

* `Papers.arxiv_2411_03784.BipartiteLabeledGraph`: directed bipartite graph `G(U, V, E)` whose
  nodes in `U` and `V` are labeled by strings over an alphabet `α`.
* `Papers.arxiv_2411_03784.HasSpanningOccurrence`: `P` splits at `k` as `s · p` with `s` a
  suffix of `uLbl` and `p` a prefix of `vLbl`.
* `Papers.arxiv_2411_03784.IsBipartiteMatch`: existence of a spanning split `P = s · p` across
  `(uLbl, vLbl)`.
* `Papers.arxiv_2411_03784.longestSuffixMatch`,
  `Papers.arxiv_2411_03784.longestPrefixMatch`: longest prefix of `P` matching a suffix of
  `uLbl`, and longest suffix of `P` matching a prefix of `vLbl`.
* `Papers.arxiv_2411_03784.bpmEdgeCompactFromValues`,
  `Papers.arxiv_2411_03784.bpmEdgeCompact`: `O(1)`-size `CompactAP` encoding of all spanning
  occurrences of `P` across an edge `(u, v)`.
* `Papers.arxiv_2411_03784.kmpScanPrefix`: KMP automaton scan computing `longestSuffixMatch`.

## Main results

* `Papers.arxiv_2411_03784.hasSpanningOccurrence_iff_mem_bpmEdgeCompact`: exact 1-to-1
  correspondence between spanning occurrences of `P` across `(uLbl, vLbl)` and positions encoded
  by `bpmEdgeCompact`.
* `Papers.arxiv_2411_03784.isBipartiteMatch_iff_bpmEdgeCompact_count_pos`: an edge `(u, v)`
  matches `P` iff `0 < (bpmEdgeCompact P a b).count`.
* `Papers.arxiv_2411_03784.kmpScanPrefix_eq_longestSuffixMatch`: scanning with the KMP
  automaton of `P` computes `longestSuffixMatch P uLbl`.
* `Papers.arxiv_2411_03784.kmpScanPrefix_reverse_eq_longestPrefixMatch`: scanning `vLbl^R` with
  the KMP automaton of `P^R` computes `longestPrefixMatch P vLbl`.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.Algorithms.Lean.KMP

/-! ## Bipartite labeled graphs and spanning occurrences -/

/-- A directed bipartite graph `G(U, V, E)` whose vertices in `U` and `V` are labeled by strings
over `α` (`main.tex:192-195`). -/
@[ext]
structure BipartiteLabeledGraph (α : Type*) where
  /-- String labels of vertices in `U`. -/
  uLabels : List (List α)
  /-- String labels of vertices in `V`. -/
  vLabels : List (List α)
  /-- Directed edges `(u, v)` from `U` to `V`. -/
  edges : List (ℕ × ℕ)
  /-- Every edge references valid vertex indices in `U` and `V`. -/
  edges_valid : ∀ e ∈ edges, e.1 < uLabels.length ∧ e.2 < vLabels.length

/-- Total label length `N_U` across all vertices in `U` (`main.tex:195`). -/
@[expose] def BipartiteLabeledGraph.totalULen {α : Type*} (G : BipartiteLabeledGraph α) : ℕ :=
  (G.uLabels.map List.length).sum

/-- Total label length `N_V` across all vertices in `V` (`main.tex:195`). -/
@[expose] def BipartiteLabeledGraph.totalVLen {α : Type*} (G : BipartiteLabeledGraph α) : ℕ :=
  (G.vLabels.map List.length).sum

/-- Combined total label length `N = N_U + N_V` (`main.tex:199`). -/
@[expose] def BipartiteLabeledGraph.totalLen {α : Type*} (G : BipartiteLabeledGraph α) : ℕ :=
  G.totalULen + G.totalVLen

/-- Expansion of `G.totalULen` as the sum of label lengths in `U`. -/
theorem BipartiteLabeledGraph.totalULen_eq {α : Type*} (G : BipartiteLabeledGraph α) :
    G.totalULen = (G.uLabels.map List.length).sum := rfl

/-- Expansion of `G.totalVLen` as the sum of label lengths in `V`. -/
theorem BipartiteLabeledGraph.totalVLen_eq {α : Type*} (G : BipartiteLabeledGraph α) :
    G.totalVLen = (G.vLabels.map List.length).sum := rfl

/-- Pattern `P` has a spanning occurrence at split point `k` across `(uLbl, vLbl)` when
`P = s · p` with `|s| = k`, `s` a suffix of `uLbl`, and `p` a prefix of `vLbl`. -/
def HasSpanningOccurrence {α : Type*} (P uLbl vLbl : List α) (k : ℕ) : Prop :=
  k ≤ P.length ∧ P.take k <:+ uLbl ∧ P.drop k <+: vLbl

/-- Edge match predicate (`main.tex:196-198`): there exist suffix `s` of `uLbl` and prefix `p` of
`vLbl` with `P = s · p`. -/
def IsBipartiteMatch {α : Type*} (P uLbl vLbl : List α) : Prop :=
  ∃ s p : List α, s <:+ uLbl ∧ p <+: vLbl ∧ P = s ++ p

/-- `IsBipartiteMatch` is equivalent to the existence of a valid split point `k`. -/
theorem isBipartiteMatch_iff_exists_split {α : Type*} (P uLbl vLbl : List α) :
    IsBipartiteMatch P uLbl vLbl ↔ ∃ k, HasSpanningOccurrence P uLbl vLbl k := by
  constructor
  · rintro ⟨s, p, hs, hp, rfl⟩
    refine ⟨s.length, by simp only [List.length_append]; omega, ?_, ?_⟩
    · simpa only [List.take_left] using hs
    · simpa only [List.drop_left] using hp
  · rintro ⟨k, hk, hs, hp⟩
    exact ⟨P.take k, P.drop k, hs, hp, (List.take_append_drop k P).symm⟩

/-! ## Longest prefix/suffix matches and KMP automaton scanning -/

/-- Length of the longest suffix of `uLbl` that is a prefix of `P` (`main.tex:204`). -/
def longestSuffixMatch {α : Type*} [DecidableEq α] (P uLbl : List α) : ℕ :=
  maxPrefixSuffixUpTo P uLbl P.length

/-- Length of the longest prefix of `vLbl` that is a suffix of `P` (`main.tex:206`). -/
def longestPrefixMatch {α : Type*} [DecidableEq α] (P vLbl : List α) : ℕ :=
  maxPrefixSuffixUpTo P.reverse vLbl.reverse P.length

/-- `longestSuffixMatch P uLbl ≤ P.length`. -/
theorem longestSuffixMatch_le_length {α : Type*} [DecidableEq α] (P uLbl : List α) :
    longestSuffixMatch P uLbl ≤ P.length :=
  maxPrefixSuffixUpTo_le_length P uLbl P.length

/-- `longestPrefixMatch P vLbl ≤ P.length`. -/
theorem longestPrefixMatch_le_length {α : Type*} [DecidableEq α] (P vLbl : List α) :
    longestPrefixMatch P vLbl ≤ P.length := by
  simpa only [longestPrefixMatch, List.length_reverse] using
    maxPrefixSuffixUpTo_le_length P.reverse vLbl.reverse P.length

/-- Reversal duality between prefixes of `P^R` matching suffixes of `v^R` and suffixes of `P`
matching prefixes of `v`. -/
theorem reverse_take_isSuffix_reverse_iff {α : Type*} (P v : List α) {r : ℕ} (hr : r ≤ P.length) :
    P.reverse.take r <:+ v.reverse ↔ P.drop (P.length - r) <+: v := by
  have hrev : (P.drop (P.length - r)).reverse = P.reverse.take r := by
    rw [List.reverse_drop, Nat.sub_sub_self hr]
  rw [← hrev, List.reverse_suffix]

/-- `P.take k <:+ uLbl` iff `k ≤ a` and `P.take k <:+ P.take a`, where `a = longestSuffixMatch`. -/
theorem take_isSuffix_iff_suffix_longest {α : Type*} [DecidableEq α]
    (P uLbl : List α) {k : ℕ} (hk : k ≤ P.length) :
    P.take k <:+ uLbl ↔
      k ≤ longestSuffixMatch P uLbl ∧ P.take k <:+ P.take (longestSuffixMatch P uLbl) := by
  unfold longestSuffixMatch
  have ha_len := maxPrefixSuffixUpTo_le_length P uLbl P.length
  have ha_suf := take_maxPrefixSuffixUpTo_isSuffix P uLbl P.length
  constructor
  · intro hsuf
    have hka := le_maxPrefixSuffixUpTo hk hk hsuf
    exact ⟨hka, List.suffix_of_suffix_length_le hsuf ha_suf
      (by simp only [List.length_take]; omega)⟩
  · rintro ⟨_, hsuf⟩
    exact hsuf.trans ha_suf

/-- `P.drop k <+: vLbl` iff `P.length - k ≤ b` and `P.drop k <+: P.drop (P.length - b)`, where
`b = longestPrefixMatch P vLbl`. -/
theorem drop_isPrefix_iff_prefix_longest {α : Type*} [DecidableEq α]
    (P vLbl : List α) {k : ℕ} (hk : k ≤ P.length) :
    P.drop k <+: vLbl ↔
      P.length - k ≤ longestPrefixMatch P vLbl ∧
        P.drop k <+: P.drop (P.length - longestPrefixMatch P vLbl) := by
  set r := P.length - k
  have hr : r ≤ P.length := Nat.sub_le P.length k
  have hsub : P.length - r = k := Nat.sub_sub_self hk
  have hb_le : longestPrefixMatch P vLbl ≤ P.length := by
    unfold longestPrefixMatch
    simpa only [List.length_reverse] using maxPrefixSuffixUpTo_le_length P.reverse vLbl.reverse
      P.length
  have h1 : P.drop k <+: vLbl ↔ P.reverse.take r <:+ vLbl.reverse := by
    rw [reverse_take_isSuffix_reverse_iff P vLbl hr, hsub]
  rw [h1]
  have h2 : P.reverse.take r <:+ vLbl.reverse ↔
      r ≤ longestPrefixMatch P vLbl ∧
        P.reverse.take r <:+ P.reverse.take (longestPrefixMatch P vLbl) := by
    have := take_isSuffix_iff_suffix_longest P.reverse vLbl.reverse
      (by simp only [List.length_reverse]; exact hr)
    simpa only [longestSuffixMatch, longestPrefixMatch, List.length_reverse] using this
  rw [h2]
  refine and_congr_right fun hrb ↦ ?_
  have hrev_b : (P.drop (P.length - longestPrefixMatch P vLbl)).reverse =
      P.reverse.take (longestPrefixMatch P vLbl) := by
    rw [List.reverse_drop, Nat.sub_sub_self hb_le]
  have hrev_r : (P.drop k).reverse = P.reverse.take r := by
    rw [← hsub, List.reverse_drop, Nat.sub_sub_self hr]
  rw [← hrev_b, ← hrev_r, List.reverse_suffix]

/-- Pure KMP automaton transition step when the current matched length `k` may equal `P.length`. -/
def kmpStep {α : Type*} [DecidableEq α] (P : List α) (k : ℕ) (c : α) : ℕ :=
  nextLen P (if k = P.length then borderLen P P.length else k) c

/-- Pure KMP automaton scan computing the length of the longest prefix of `P` that is a suffix
of `t`. -/
def kmpScanPrefix {α : Type*} [DecidableEq α] (P t : List α) : ℕ :=
  t.foldl (kmpStep P) 0

/-- Scanning the empty text produces matched prefix length `0`. -/
@[simp]
theorem kmpScanPrefix_nil {α : Type*} [DecidableEq α] (P : List α) :
    kmpScanPrefix P [] = 0 := by rfl

/-- Appending one character updates `kmpScanPrefix` by a single `kmpStep`. -/
theorem kmpScanPrefix_append_singleton {α : Type*} [DecidableEq α] (P t : List α) (c : α) :
    kmpScanPrefix P (t ++ [c]) =
      nextLen P (if kmpScanPrefix P t = P.length then borderLen P P.length else kmpScanPrefix P t)
        c := by
  unfold kmpScanPrefix kmpStep
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Scanning a string `t` with the KMP automaton of a nonempty pattern `P` yields
`longestSuffixMatch P t` (`main.tex:204-205`). -/
theorem kmpScanPrefix_eq_longestSuffixMatch {α : Type*} [DecidableEq α]
    (P t : List α) (hP : 0 < P.length) :
    kmpScanPrefix P t = longestSuffixMatch P t := by
  unfold kmpScanPrefix longestSuffixMatch
  induction t using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil]
    apply (eq_maxPrefixSuffixUpTo_iff).mpr
    refine ⟨Nat.zero_le _, Nat.zero_le _, List.nil_suffix, fun k hlt _ hkp hsuf ↦ ?_⟩
    have hlen := hsuf.length_le
    simp only [List.length_take, List.length_nil] at hlen
    omega
  | append_singleton t c ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    unfold kmpStep
    have hle := maxPrefixSuffixUpTo_le_length P t P.length
    have hstep := maxPrefixSuffixUpTo_append_singleton P t c (B := P.length - 1) (by omega)
    have hlen_eq : P.length - 1 + 1 = P.length := by omega
    rw [hlen_eq] at hstep
    rw [hstep]
    congr 1
    by_cases hfull : maxPrefixSuffixUpTo P t P.length = P.length
    · simp only [hfull, ↓reduceIte]
      exact (maxPrefixSuffixUpTo_pred_of_eq_length hP hfull).symm
    · simp only [hfull, ↓reduceIte]
      exact (maxPrefixSuffixUpTo_pred_of_lt_length (by omega)).symm

/-- Scanning `vLbl.reverse` with the KMP automaton of `P.reverse` yields
`longestPrefixMatch P vLbl` (`main.tex:206-207`). -/
theorem kmpScanPrefix_reverse_eq_longestPrefixMatch {α : Type*} [DecidableEq α]
    (P vLbl : List α) (hP : 0 < P.length) :
    kmpScanPrefix P.reverse vLbl.reverse = longestPrefixMatch P vLbl := by
  have := kmpScanPrefix_eq_longestSuffixMatch P.reverse vLbl.reverse
    (by simp only [List.length_reverse]; exact hP)
  simpa only [longestSuffixMatch, longestPrefixMatch, List.length_reverse] using this

/-! ## Reduction of each bipartite edge `(u, v)` to one `PrefSuf` query -/

/-- `O(1)`-size compact progression encoding all offsets `pos = a - k` of spanning occurrences of
`P` across `(u, v)`, computed from `(m, per(P), Z(P), Z(P^R))` and `(a, b)`. -/
@[expose] def bpmEdgeCompactFromValues (m p zFwd zRev a b : ℕ) : CompactAP :=
  if m = 0 then
    ⟨0, 1, 1⟩
  else if a = 0 then
    if b = m then ⟨0, 1, 1⟩ else ⟨0, 1, 0⟩
  else if b = 0 then
    if a = m then ⟨0, 1, 1⟩ else ⟨0, 1, 0⟩
  else
    prefSufCompactFromValues m p zFwd zRev (a - 1) (m - b)

/-- Compact representation of all spanning occurrences across `(uLbl, vLbl)` using `PrefSuf`. -/
@[expose] def bpmEdgeCompact {α : Type*} [DecidableEq α] (P : List α) (a b : ℕ) : CompactAP :=
  if P.length = 0 then
    ⟨0, 1, 1⟩
  else if a = 0 then
    if b = P.length then ⟨0, 1, 1⟩ else ⟨0, 1, 0⟩
  else if b = 0 then
    if a = P.length then ⟨0, 1, 1⟩ else ⟨0, 1, 0⟩
  else
    prefSufCompact P (a - 1) (P.length - b)

/-- Empty-pattern case (`|P| = 0`) of `bpmEdgeCompact`. -/
theorem bpmEdgeCompact_of_len_zero {α : Type*} [DecidableEq α] {P : List α} (h0 : P.length = 0)
    (a b : ℕ) : bpmEdgeCompact P a b = ⟨0, 1, 1⟩ := by
  simp only [bpmEdgeCompact, h0, ↓reduceIte]

/-- Zero-prefix-match case (`|P| ≠ 0`, `a = 0`) of `bpmEdgeCompact`. -/
theorem bpmEdgeCompact_of_a_zero {α : Type*} [DecidableEq α] {P : List α} (h0 : P.length ≠ 0)
    (b : ℕ) : bpmEdgeCompact P 0 b = if b = P.length then ⟨0, 1, 1⟩ else ⟨0, 1, 0⟩ := by
  simp only [bpmEdgeCompact, h0, ↓reduceIte]

/-- Zero-suffix-match case (`|P| ≠ 0`, `a ≠ 0`, `b = 0`) of `bpmEdgeCompact`. -/
theorem bpmEdgeCompact_of_b_zero {α : Type*} [DecidableEq α] {P : List α} (h0 : P.length ≠ 0)
    {a : ℕ} (ha : a ≠ 0) :
    bpmEdgeCompact P a 0 = if a = P.length then ⟨0, 1, 1⟩ else ⟨0, 1, 0⟩ := by
  simp only [bpmEdgeCompact, h0, ha, ↓reduceIte]

/-- Positive-match case (`|P| ≠ 0`, `a ≠ 0`, `b ≠ 0`) of `bpmEdgeCompact`. -/
theorem bpmEdgeCompact_of_pos {α : Type*} [DecidableEq α] {P : List α} (h0 : P.length ≠ 0)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bpmEdgeCompact P a b = prefSufCompact P (a - 1) (P.length - b) := by
  simp only [bpmEdgeCompact, h0, ha, hb, ↓reduceIte]

/-- `bpmEdgeCompact` always produces a strictly positive step size. -/
theorem bpmEdgeCompact_step_pos {α : Type*} [DecidableEq α] (P : List α) (a b : ℕ) :
    0 < (bpmEdgeCompact P a b).step := by
  unfold bpmEdgeCompact
  split_ifs
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one
  · exact prefSufCompact_step_pos P (a - 1) (P.length - b)

/-- Exact 1-to-1 correspondence between spanning occurrences `P = s · p` across `(uLbl, vLbl)`
and occurrences encoded by `bpmEdgeCompact` (`main.tex:208-209`):
`HasSpanningOccurrence P uLbl vLbl k ↔ k ≤ a ∧ (bpmEdgeCompact P a b).Mem (a - k)`. -/
theorem hasSpanningOccurrence_iff_mem_bpmEdgeCompact {α : Type*} [DecidableEq α]
    (P uLbl vLbl : List α) (k : ℕ) :
    let a := longestSuffixMatch P uLbl
    let b := longestPrefixMatch P vLbl
    HasSpanningOccurrence P uLbl vLbl k ↔ k ≤ a ∧ (bpmEdgeCompact P a b).Mem (a - k) := by
  intro a b
  have ha_le : a ≤ P.length := maxPrefixSuffixUpTo_le_length P uLbl P.length
  have hb_le : b ≤ P.length := by
    simpa only [b, longestPrefixMatch, List.length_reverse] using
      maxPrefixSuffixUpTo_le_length P.reverse vLbl.reverse P.length
  unfold bpmEdgeCompact
  by_cases hm0 : P.length = 0
  · simp only [hm0, ↓reduceIte, HasSpanningOccurrence, CompactAP.mem_iff]
    have hPnil : P = [] := List.eq_nil_of_length_eq_zero hm0
    subst hPnil
    have ha0 : a = 0 := by omega
    simp only [ha0, Nat.le_zero, List.take_nil, List.nil_suffix, List.drop_nil, List.nil_prefix,
      and_true]
    constructor
    · rintro rfl; exact ⟨rfl, 0, by omega, by omega⟩
    · rintro ⟨rfl, _⟩; rfl
  · by_cases ha0 : a = 0
    · simp only [hm0, ha0, ↓reduceIte]
      by_cases hbm : b = P.length
      · simp only [hbm, ↓reduceIte, CompactAP.mem_iff]
        constructor
        · rintro ⟨hk, hs, _⟩
          have hka := (take_isSuffix_iff_suffix_longest P uLbl hk).mp hs |>.1
          have hk0 : k = 0 := by omega
          subst hk0
          exact ⟨by omega, 0, by omega, by omega⟩
        · rintro ⟨hk, _⟩
          have hk0 : k = 0 := by omega
          subst hk0
          refine ⟨Nat.zero_le _, List.nil_suffix, ?_⟩
          rw [drop_isPrefix_iff_prefix_longest P vLbl (Nat.zero_le _)]
          have hb_eq : longestPrefixMatch P vLbl = P.length := hbm
          exact ⟨by omega, by simp [hb_eq]⟩
      · simp only [hbm, ↓reduceIte, CompactAP.mem_iff, Nat.not_lt_zero, false_and, exists_false,
          and_false, iff_false]
        rintro ⟨hk, hs, hp⟩
        have hka := (take_isSuffix_iff_suffix_longest P uLbl hk).mp hs |>.1
        have hk0 : k = 0 := by omega
        subst hk0
        have hrb := (drop_isPrefix_iff_prefix_longest P vLbl (Nat.zero_le _)).mp hp |>.1
        omega
    · by_cases hb0 : b = 0
      · simp only [hm0, ha0, hb0, ↓reduceIte]
        by_cases ham : a = P.length
        · simp only [ham, ↓reduceIte, CompactAP.mem_iff]
          constructor
          · rintro ⟨hk, _, hp⟩
            have hrb := (drop_isPrefix_iff_prefix_longest P vLbl hk).mp hp |>.1
            have hkm : k = P.length := by omega
            subst hkm
            exact ⟨by omega, 0, by omega, by omega⟩
          · rintro ⟨hk, t, ht, heq⟩
            have ht0 : t = 0 := by omega
            subst ht0
            have hkm : k = P.length := by omega
            subst hkm
            refine ⟨le_rfl, ?_, by simp⟩
            rw [take_isSuffix_iff_suffix_longest P uLbl le_rfl]
            have ha_eq : longestSuffixMatch P uLbl = P.length := ham
            exact ⟨by omega, by simp [ha_eq]⟩
        · simp only [ham, ↓reduceIte, CompactAP.mem_iff, Nat.not_lt_zero, false_and, exists_false,
            and_false, iff_false]
          rintro ⟨hk, hs, hp⟩
          have hrb := (drop_isPrefix_iff_prefix_longest P vLbl hk).mp hp |>.1
          have hkm : k = P.length := by omega
          subst hkm
          have hka := (take_isSuffix_iff_suffix_longest P uLbl le_rfl).mp hs |>.1
          omega
      · simp only [hm0, ha0, hb0, ↓reduceIte]
        have hi : a - 1 < P.length := by omega
        have hj : P.length - b < P.length := by omega
        have hmem := mem_prefSufCompact_iff P hi hj (a - k)
        rw [← hmem]
        have hps_eq : prefSufString P (a - 1) (P.length - b) =
            P.take a ++ P.drop (P.length - b) := by
          rw [prefSufString_eq, Nat.sub_add_cancel (by omega : 1 ≤ a)]
        rw [hps_eq]
        constructor
        · rintro ⟨hk, hs, hp⟩
          have hs' := (take_isSuffix_iff_suffix_longest P uLbl hk).mp hs
          have hp' := (drop_isPrefix_iff_prefix_longest P vLbl hk).mp hp
          refine ⟨hs'.1, ?_⟩
          rw [isOccurrence_iff_getElem]
          have hlen_l : (P.take a).length = a := by simp only [List.length_take]; omega
          have hlen_r : (P.drop (P.length - b)).length = b := by
            simp only [List.length_drop]; omega
          refine ⟨by simp only [List.length_append, hlen_l, hlen_r]; omega, fun t ht ↦ ?_⟩
          by_cases htk : t < k
          · rw [List.getElem_append_left (by omega)]
            simp only [List.getElem_take]
            have hdrop_eq := List.suffix_iff_eq_drop.mp hs'.2
            have hlen_take : (P.take k).length = k := by simp only [List.length_take]; omega
            rw [hlen_l, hlen_take] at hdrop_eq
            have hget := congrArg (fun l : List α ↦ l[t]?) hdrop_eq
            have ht1 : t < (P.take k).length := by omega
            rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem (hdrop_eq ▸ ht1)] at hget
            have hval := Option.some.inj hget
            simp only [List.getElem_take, List.getElem_drop] at hval
            exact hval.symm
          · rw [List.getElem_append_right (by omega)]
            simp only [List.getElem_drop, hlen_l]
            have hpref_eq := List.prefix_iff_eq_take.mp hp'.2
            have hlen_drop : (P.drop k).length = P.length - k := by
              simp only [List.length_drop]
            rw [hlen_drop] at hpref_eq
            have ht2 : t - k < (P.drop k).length := by omega
            have hget := congrArg (fun l : List α ↦ l[t - k]?) hpref_eq
            rw [List.getElem?_eq_getElem ht2, List.getElem?_eq_getElem (hpref_eq ▸ ht2)] at hget
            have hval := Option.some.inj hget
            simp only [List.getElem_take, List.getElem_drop] at hval
            have hidx1 : P.length - b + (a - k + t - a) = P.length - b + (t - k) := by omega
            have hidx2 : k + (t - k) = t := by omega
            have hg1 : P[P.length - b + (a - k + t - a)]'(by omega) =
                P[P.length - b + (t - k)]'(by omega) := by congr 1
            have hg2 : P[k + (t - k)]'(by omega) = P[t]'ht := by congr 1
            exact hg1.trans (hval.symm.trans hg2)
        · rintro ⟨hka, hocc⟩
          rw [isOccurrence_iff_getElem] at hocc
          obtain ⟨hlen, hget⟩ := hocc
          have hlen_l : (P.take a).length = a := by simp only [List.length_take]; omega
          have hlen_r : (P.drop (P.length - b)).length = b := by
            simp only [List.length_drop]; omega
          simp only [List.length_append, hlen_l, hlen_r] at hlen
          have hk : k ≤ P.length := by omega
          refine ⟨hk, ?_, ?_⟩
          · rw [take_isSuffix_iff_suffix_longest P uLbl hk]
            refine ⟨hka, ?_⟩
            rw [List.suffix_iff_eq_drop]
            apply List.ext_getElem
            · simp only [List.length_take, List.length_drop]; omega
            · intro t ht1 ht2
              simp only [List.length_take] at ht1
              simp only [List.getElem_take, List.getElem_drop,
                show (P.take k).length = k by simp only [List.length_take]; omega]
              have h1 := hget t (by omega)
              rw [List.getElem_append_left (by omega)] at h1
              simp only [List.getElem_take] at h1
              have hlen_eq : (P.take (longestSuffixMatch P uLbl)).length = a := hlen_l
              have hg : P[a - k + t]'(by omega) =
                  P[(P.take (longestSuffixMatch P uLbl)).length - k + t]'(by omega) := by
                congr 1; omega
              exact h1.symm.trans hg
          · rw [drop_isPrefix_iff_prefix_longest P vLbl hk]
            refine ⟨by omega, ?_⟩
            rw [List.prefix_iff_eq_take]
            apply List.ext_getElem
            · simp only [List.length_take, List.length_drop]; omega
            · intro t ht1 ht2
              simp only [List.length_drop] at ht1
              simp only [List.getElem_take, List.getElem_drop]
              have h1 := hget (k + t) (by omega)
              rw [List.getElem_append_right (by omega)] at h1
              simp only [List.getElem_drop, hlen_l] at h1
              have hidx : P.length - b + (a - k + (k + t) - a) = P.length - b + t := by omega
              simpa only [hidx] using h1.symm

/-- An edge `(u, v)` has a spanning match of `P` iff `bpmEdgeCompact` has positive count. -/
theorem isBipartiteMatch_iff_bpmEdgeCompact_count_pos {α : Type*} [DecidableEq α]
    (P uLbl vLbl : List α) :
    IsBipartiteMatch P uLbl vLbl ↔
      0 < (bpmEdgeCompact P (longestSuffixMatch P uLbl) (longestPrefixMatch P vLbl)).count := by
  rw [isBipartiteMatch_iff_exists_split]
  set a := longestSuffixMatch P uLbl
  set b := longestPrefixMatch P vLbl
  have ha_le : a ≤ P.length := maxPrefixSuffixUpTo_le_length P uLbl P.length
  have hb_le : b ≤ P.length := by
    simpa only [b, longestPrefixMatch, List.length_reverse] using
      maxPrefixSuffixUpTo_le_length P.reverse vLbl.reverse P.length
  constructor
  · rintro ⟨k, hk⟩
    have hmem := (hasSpanningOccurrence_iff_mem_bpmEdgeCompact P uLbl vLbl k).mp hk
    obtain ⟨t, ht, _⟩ := (CompactAP.mem_iff _ _).mp hmem.2
    exact Nat.lt_of_le_of_lt (Nat.zero_le t) ht
  · intro hpos
    set ap := bpmEdgeCompact P a b
    have hmem0 : ap.Mem ap.start := (CompactAP.mem_iff ap ap.start).mpr ⟨0, hpos, by omega⟩
    have hstart_le : ap.start ≤ a := by
      unfold ap bpmEdgeCompact
      split_ifs with h1 h2 h3 h4 h5
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · have hle := prefSufCompact_start_le P (a - 1) (P.length - b)
        omega
    refine ⟨a - ap.start, ?_⟩
    exact (hasSpanningOccurrence_iff_mem_bpmEdgeCompact P uLbl vLbl (a - ap.start)).mpr
      ⟨Nat.sub_le a ap.start, by
        change ap.Mem (a - (a - ap.start))
        rwa [Nat.sub_sub_self hstart_le]⟩

end Papers.arxiv_2411_03784
