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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2402_18896.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Upper Bound on the Size of Variable-Length Non-Overlapping Codes

This module formalizes Section 3 of Geyang Wang and Qi Wang, *On the maximum size of
variable-length non-overlapping codes* (`arXiv:2402.18896v1`):

- **Construction 1** (`\label{cons:variable-to-fix}`, Eq. (1) `\label{eqn-s}`): transforms a
  variable-length code $S \subseteq \bigcup_{i=2}^n \mathbb{Z}_q^i$ into a fixed-length code
  $\tilde{S} = \bigcup_{\boldsymbol{s} \in S} \tilde{\boldsymbol{s}}$ of length $n$ by appending
  suffixes $\mathrm{Suf}(\boldsymbol{x}, n - |\boldsymbol{s}|)$ of codewords
  $\boldsymbol{x} \in S$ with $|\boldsymbol{x}| > n - |\boldsymbol{s}|$.
- **Lemma 1**: for any two distinct codewords
  $\boldsymbol{u}, \boldsymbol{v} \in S$ in a non-overlapping code $S$,
  $\tilde{\boldsymbol{u}} \cap \tilde{\boldsymbol{v}} = \emptyset$.
- **Theorem 1** (`\label{thm:variable-to-fix}`, including the four-case overlap analysis of
  Figure 1 `\label{fig:suf_u_pre_v}` and Figure 2 `\label{fig:suf_v_pre_u}`): if $S$ is
  non-overlapping, then $\tilde{S}$ is a fixed-length non-overlapping code of length $n$.
- **Theorem 2** (`\label{thm:variableltfix}`, Eq. (2) `\label{eqn-bound1}`, Eq. (3)
  `\label{eqn-sizets}`, Eq. (4) `\label{eqn-boundts}`): exact levelwise cardinality decomposition
  of $|\tilde{S}|$, sharp repaired intermediate bound via $|\mathrm{Suf}(S_n, 1)|$, lower bound
  $|\tilde{S}| \ge |S|$, monotonicity $C(m, q) \le C(n, q)$ for $2 \le m \le n$, the main upper
  bound $|S| \le C(n, q)$ for every variable-length $q$-ary non-overlapping code
  $S \subseteq \bigcup_{i=2}^n \mathbb{Z}_q^i$, and equality of maximum variable-length and
  fixed-length non-overlapping code sizes.

## Main declarations

- `Papers.arxiv_2402_18896.tildeWord`, `Papers.arxiv_2402_18896.tildeCode`: Construction 1
  word extension $\tilde{\boldsymbol{s}}$ (Eq. (1)) and extended code $\tilde{S}$.
- `Papers.arxiv_2402_18896.disjoint_tildeWord_of_ne`: Lemma 1
  ($\tilde{\boldsymbol{u}} \cap \tilde{\boldsymbol{v}} = \emptyset$ for distinct
  $\boldsymbol{u}, \boldsymbol{v} \in S$).
- `Papers.arxiv_2402_18896.tildeCode_no_overlap_case1`,
  `Papers.arxiv_2402_18896.tildeCode_no_overlap_case2`,
  `Papers.arxiv_2402_18896.tildeCode_no_overlap_case3`,
  `Papers.arxiv_2402_18896.tildeCode_no_overlap_case4`,
  `Papers.arxiv_2402_18896.isStrongNonOverlappingSet_tildeCode`,
  `Papers.arxiv_2402_18896.isFixedLenNonOverlapping_tildeCode`: four-case overlap analysis
  (Figures 1 and 2) and Theorem 1.
- `Papers.arxiv_2402_18896.codeLevel`, `Papers.arxiv_2402_18896.codeSuffixes`,
  `Papers.arxiv_2402_18896.card_tildeCode_eq_sum_codeLevel`,
  `Papers.arxiv_2402_18896.card_codeSuffixes_pos`,
  `Papers.arxiv_2402_18896.card_codeSuffixes_codeLevel_mono`,
  `Papers.arxiv_2402_18896.card_codeSuffixes_codeLevel_one_le`,
  `Papers.arxiv_2402_18896.card_le_card_codeLevel_add_sum_le_card_tildeCode`,
  `Papers.arxiv_2402_18896.card_le_card_tildeCode`,
  `Papers.arxiv_2402_18896.isFixedLenNonOverlapping_codeLevel`,
  `Papers.arxiv_2402_18896.card_le_sum_maxFixedCodeSize`,
  `Papers.arxiv_2402_18896.maxFixedCodeSize_mono`,
  `Papers.arxiv_2402_18896.card_le_maxFixedCodeSize`,
  `Papers.arxiv_2402_18896.isMaximumVarLenNonOverlapping_iff_card_eq`:
  Eqs. (3)–(4), levelwise trivial bound, length monotonicity of $C(n, q)$, and Theorem 2 (Eq. (2),
  $|S| \le C(n, q)$).

## Source correspondence

Corresponds to `maxsize_arxiv.tex`:
- Line 102 (levelwise decomposition $S_i = S \cap \mathbb{Z}_q^i$ and trivial bound
  $|S| \le \sum_{i=m}^n C(i, q)$) — `codeLevel`, `sum_card_codeLevel`,
  `isFixedLenNonOverlapping_codeLevel`, `card_le_sum_maxFixedCodeSize`.
- `\label{cons:variable-to-fix}` & `\label{eqn-s}` (Construction 1, Eq. (1), lines 158–168) —
  `tildeWord`, `tildeCode`, `isFixedLenCode_tildeCode`.
- `\label{lem-uv}` (Lemma 1, lines 174–181) — `disjoint_tildeWord_of_ne`.
- `\label{thm:variable-to-fix}`, `\label{fig:suf_v_pre_u}`
  (Theorem 1 and Figures 1–2, lines 184–271) — `tildeCode_no_overlap_case1`,
  `tildeCode_no_overlap_case2`, `tildeCode_no_overlap_case3`, `tildeCode_no_overlap_case4`,
  `isStrongNonOverlappingSet_tildeCode`, `isFixedLenNonOverlapping_tildeCode`.
- `\label{thm:variableltfix}`, `\label{eqn-boundts}`
  (Theorem 2 and Eqs. (2)–(4), lines 277–310) — `codeSuffixes`,
  `card_tildeCode_eq_sum_codeLevel`, `card_codeSuffixes_pos`,
  `card_codeSuffixes_codeLevel_mono`, `card_codeSuffixes_codeLevel_one_le`,
  `card_le_card_codeLevel_add_sum_le_card_tildeCode`, `card_le_card_tildeCode`,
  `maxFixedCodeSize_mono`, `card_le_maxFixedCodeSize`,
  `isMaximumVarLenNonOverlapping_iff_card_eq`.

## Formalization Notes

In the proof of Theorem 2 (`\label{thm:variableltfix}`, `maxsize_arxiv.tex` line 299 and Eq. (4)
`\label{eqn-boundts}` line 307), the monotonicity $|\mathrm{Suf}(S, k)| \le |\mathrm{Suf}(S, k+1)|$
and intermediate bound $|\tilde{S}| \ge |S_n| + \sum_{i=m}^{n-1} |\mathrm{Suf}(S, 1)| |S_i|$ can
fail on a variable-length code $S$ because shorter codewords contribute to $\mathrm{Suf}(S, 1)$
without contributing to $\mathrm{Suf}(S, k)$ for larger $k$. Monotonicity holds on the
maximum-length level $S_n$, yielding the repaired chain
$|S| \le |S_n| + \sum_{i=2}^{n-1} |\mathrm{Suf}(S_n, 1)| |S_i| \le |\tilde{S}|$
(`card_le_card_codeLevel_add_sum_le_card_tildeCode`) and leaving Theorem 2 ($|S| \le C(n, q)$)
intact; see `README.md#formalization-notes` and `Papers.arxiv_2402_18896.Counterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2402_18896

open List

section ConstructionOne

variable {α : Type*} [DecidableEq α]

/-- **Construction 1, Eq. (1)**: For a target length $n$, a code `S : Finset (List α)`, and a
codeword `s : List α`, the set of length-$n$ extensions
$\tilde{\boldsymbol{s}} = \{\boldsymbol{s} \mathbin{\Vert}
\mathrm{Suf}(\boldsymbol{x}, n - |\boldsymbol{s}|) :
\boldsymbol{x} \in S \text{ and } |\boldsymbol{x}| > n - |\boldsymbol{s}|\}$. -/
def tildeWord (n : ℕ) (S : Finset (List α)) (s : List α) : Finset (List α) :=
  (S.filter fun x ↦ n - s.length < x.length).image fun x ↦ s ++ wordSuffix x (n - s.length)

lemma tildeWord_def (n : ℕ) (S : Finset (List α)) (s : List α) :
    tildeWord n S s =
      (S.filter fun x ↦ n - s.length < x.length).image fun x ↦
        s ++ wordSuffix x (n - s.length) := rfl

@[simp, grind =]
lemma mem_tildeWord_iff {n : ℕ} {S : Finset (List α)} {s w : List α} :
    w ∈ tildeWord n S s ↔
      ∃ x ∈ S, n - s.length < x.length ∧ s ++ wordSuffix x (n - s.length) = w := by
  simp only [tildeWord_def, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- **Construction 1**: The extended fixed-length code
$\tilde{S} = \bigcup_{\boldsymbol{s} \in S} \tilde{\boldsymbol{s}}$. -/
def tildeCode (n : ℕ) (S : Finset (List α)) : Finset (List α) :=
  S.biUnion (tildeWord n S)

lemma tildeCode_def (n : ℕ) (S : Finset (List α)) :
    tildeCode n S = S.biUnion (tildeWord n S) := rfl

@[simp, grind =]
lemma mem_tildeCode_iff {n : ℕ} {S : Finset (List α)} {w : List α} :
    w ∈ tildeCode n S ↔ ∃ s ∈ S, w ∈ tildeWord n S s := by
  simp only [tildeCode_def, Finset.mem_biUnion]

/-- Every word in $\tilde{\boldsymbol{s}}$ has length $n$ whenever $|\boldsymbol{s}| \le n$. -/
lemma length_of_mem_tildeWord {n : ℕ} {S : Finset (List α)} {s w : List α}
    (hs : s.length ≤ n) (hw : w ∈ tildeWord n S s) : w.length = n := by
  rcases mem_tildeWord_iff.mp hw with ⟨x, _, hx_lt, rfl⟩
  rw [length_append, length_wordSuffix_of_le (by omega)]
  omega

/-- Every word in $\tilde{S}$ has length $n$ when $S$ has codeword lengths at most $n$. -/
lemma isFixedLenCode_tildeCode {n : ℕ} {S : Finset (List α)} (hS : IsVarLenCode n S) :
    IsFixedLenCode n (tildeCode n S) := by
  intro w hw
  rcases mem_tildeCode_iff.mp hw with ⟨s, hs, hws⟩
  exact length_of_mem_tildeWord (hS s hs).2 hws

/-- Every word `w ∈ tildeWord n S s` has `s` as its prefix of length `s.length`. -/
lemma isPrefix_of_mem_tildeWord {n : ℕ} {S : Finset (List α)} {s w : List α}
    (hw : w ∈ tildeWord n S s) : s <+: w := by
  rcases mem_tildeWord_iff.mp hw with ⟨x, _, _, rfl⟩
  exact prefix_append s _

/-- When $\boldsymbol{s} \in S$ already has length $n > 0$,
$\tilde{\boldsymbol{s}} = \{\boldsymbol{s}\}$. -/
lemma tildeWord_of_length_eq {n : ℕ} {S : Finset (List α)} {s : List α}
    (hn : 0 < n) (hs : s ∈ S) (hlen : s.length = n) :
    tildeWord n S s = {s} := by
  ext w
  rw [mem_tildeWord_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨x, _, _, rfl⟩
    simp [hlen]
  · intro hw
    subst hw
    exact ⟨w, hs, by omega, by simp [hlen]⟩

/-- **Lemma 1**: Suppose $S \subseteq \bigcup_{i=2}^n A^i$ is a variable-length
non-overlapping code. For any two distinct codewords $\boldsymbol{u}, \boldsymbol{v} \in S$,
$\tilde{\boldsymbol{u}} \cap \tilde{\boldsymbol{v}} = \emptyset$. -/
theorem disjoint_tildeWord_of_ne {n : ℕ} {S : Finset (List α)}
    (hS : IsVarLenNonOverlapping n S) {u v : List α} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    Disjoint (tildeWord n S u) (tildeWord n S v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  have hpu : u <+: w := isPrefix_of_mem_tildeWord hwu
  have hpv : v <+: w := isPrefix_of_mem_tildeWord hwv
  rcases prefix_or_prefix_of_prefix hpu hpv with huv | hvu
  · exact hne (hS.isPrefixFree u hu v hv huv)
  · exact hne (hS.isPrefixFree v hv u hu hvu).symm

end ConstructionOne

section TheoremOne

variable {α : Type*}

/-- **Case (i) of Theorem 1** (Figures 1 and 2, lines 216–219 & 250–255):
If $\boldsymbol{w} \in \mathrm{Pre}(\boldsymbol{v}') \cap \mathrm{Suf}(\boldsymbol{u}')$ with
$|\boldsymbol{w}| \le n - |\boldsymbol{u}|$ and $|\boldsymbol{w}| \le |\boldsymbol{v}|$, then
either $\boldsymbol{w} \in \mathrm{Pre}(\boldsymbol{v}) \cap \mathrm{Suf}(\boldsymbol{x})$
(when $|\boldsymbol{w}| < |\boldsymbol{v}|$) or $\boldsymbol{v}$ is a subword of $\boldsymbol{x}$
(when $|\boldsymbol{w}| = |\boldsymbol{v}|$), contradicting that $S$ is non-overlapping. -/
theorem tildeCode_no_overlap_case1 {n : ℕ} {S : Finset (List α)}
    (hS : IsVarLenNonOverlapping n S) {u x v y w : List α}
    (hx : x ∈ S) (hux : n - u.length < x.length)
    (hv : v ∈ S)
    (hw_pos : 1 ≤ w.length)
    (hw_pre : wordPrefix (v ++ wordSuffix y (n - v.length)) w.length = w)
    (hw_suf : wordSuffix (u ++ wordSuffix x (n - u.length)) w.length = w)
    (h1 : w.length ≤ n - u.length) (h2 : w.length ≤ v.length) : False := by
  classical
  have hx_len : (wordSuffix x (n - u.length)).length = n - u.length :=
    length_wordSuffix_of_le hux.le
  have hw_eq_suf_x : wordSuffix x w.length = w := by
    have hs1 : wordSuffix (u ++ wordSuffix x (n - u.length)) w.length =
        wordSuffix (wordSuffix x (n - u.length)) w.length :=
      wordSuffix_append_of_le (by rw [hx_len]; exact h1)
    have hs2 : wordSuffix (wordSuffix x (n - u.length)) w.length = wordSuffix x w.length :=
      wordSuffix_wordSuffix_of_le h1 hux.le
    exact (hs1.trans hs2).symm.trans hw_suf
  have hw_mem_suf_x : w ∈ properSuffixes x :=
    mem_properSuffixes_iff.mpr ⟨hw_pos, Nat.lt_of_le_of_lt h1 hux, hw_eq_suf_x⟩
  have hw_eq_pre_v : wordPrefix v w.length = w :=
    (wordPrefix_append_of_le h2).symm.trans hw_pre
  rcases Nat.lt_or_eq_of_le h2 with hlt | heq
  · have hw_mem_pre_v : w ∈ properPrefixes v :=
      mem_properPrefixes_iff.mpr ⟨hw_pos, hlt, hw_eq_pre_v⟩
    exact not_mem_properPrefixes_and_properSuffixes_of_isStrongNonOverlappingSet hS.2 hv hx
      hw_mem_pre_v hw_mem_suf_x
  · have hvw : v = w := by rw [← wordPrefix_length v, ← heq, hw_eq_pre_v]
    subst hvw
    have hv_lt_x : v.length < x.length := Nat.lt_of_le_of_lt h1 hux
    have hv_ne_x : v ≠ x := fun h ↦ hv_lt_x.ne (congrArg length h)
    exact not_isInfix_of_isStrongNonOverlappingSet hS.2 hv hx hv_ne_x
      (isInfix_of_mem_properSuffixes hw_mem_suf_x)

/-- **Case (ii) of Theorem 1** (Figures 1 and 2, lines 220–224 & 256–259):
If $\boldsymbol{w} \in \mathrm{Pre}(\boldsymbol{v}') \cap \mathrm{Suf}(\boldsymbol{u}')$ with
$|\boldsymbol{w}| > n - |\boldsymbol{u}|$ and $|\boldsymbol{w}| > |\boldsymbol{v}|$, then for
$k = |\boldsymbol{w}| - (n - |\boldsymbol{u}|)$, either $\boldsymbol{v}$ is a subword of
$\boldsymbol{u}$ (when $|\boldsymbol{v}| \le k$) or
$\mathrm{Suf}(\boldsymbol{u}, k) = \mathrm{Pre}(\boldsymbol{v}, k)$ (when $k < |\boldsymbol{v}|$),
contradicting that $S$ is non-overlapping. -/
theorem tildeCode_no_overlap_case2 {n : ℕ} {S : Finset (List α)}
    (hS : IsVarLenNonOverlapping n S) {u x v y w : List α}
    (hu : u ∈ S) (hux : n - u.length < x.length)
    (hv : v ∈ S)
    (hw_lt : w.length < n)
    (hw_pre : wordPrefix (v ++ wordSuffix y (n - v.length)) w.length = w)
    (hw_suf : wordSuffix (u ++ wordSuffix x (n - u.length)) w.length = w)
    (h1 : n - u.length < w.length) (h2 : v.length < w.length) : False := by
  classical
  have hu_le : u.length ≤ n := (hS.1 u hu).2
  set k := w.length - (n - u.length)
  have hk_pos : 1 ≤ k := by omega
  have hk_lt_u : k < u.length := by omega
  have hpre_w_k : wordPrefix w k = wordSuffix u k := by
    rw [← hw_suf]
    exact wordPrefix_wordSuffix_append hux.le h1 (by omega)
  have hsuf_u_mem : wordSuffix u k ∈ properSuffixes u := by
    rw [mem_properSuffixes_iff]
    have hlen : (wordSuffix u k).length = k := length_wordSuffix_of_le hk_lt_u.le
    rw [hlen]
    exact ⟨hk_pos, hk_lt_u, rfl⟩
  have hpre_w_v : wordPrefix w v.length = v := by
    rw [← hw_pre, wordPrefix_def, wordPrefix_def, take_take, Nat.min_eq_left h2.le,
      take_append_of_le_length le_rfl, take_length]
  rcases lt_or_ge k v.length with hkv | hvk
  · have hpre_v_k : wordPrefix v k = wordSuffix u k := by
      rw [← hpre_w_v, wordPrefix_def, wordPrefix_def, take_take, Nat.min_eq_left hkv.le,
        ← wordPrefix_def, hpre_w_k]
    have hpre_v_mem : wordSuffix u k ∈ properPrefixes v := by
      rw [mem_properPrefixes_iff]
      have hlen : (wordSuffix u k).length = k := length_wordSuffix_of_le hk_lt_u.le
      rw [hlen]
      exact ⟨hk_pos, hkv, hpre_v_k⟩
    exact not_mem_properPrefixes_and_properSuffixes_of_isStrongNonOverlappingSet hS.2 hv hu
      hpre_v_mem hsuf_u_mem
  · have hv_pref_suf : v <+: wordSuffix u k := by
      have htake : wordPrefix (wordSuffix u k) v.length = v := by
        rw [← hpre_w_k, wordPrefix_def, wordPrefix_def, take_take, Nat.min_eq_left hvk,
          ← wordPrefix_def, hpre_w_v]
      exact htake ▸ wordPrefix_isPrefix (wordSuffix u k) v.length
    have hv_inf_u : v <:+: u :=
      hv_pref_suf.isInfix.trans (wordSuffix_isSuffix u k).isInfix
    have hv_lt_u : v.length < u.length := Nat.lt_of_le_of_lt hvk hk_lt_u
    have hv_ne_u : v ≠ u := fun h ↦ hv_lt_u.ne (congrArg length h)
    exact not_isInfix_of_isStrongNonOverlappingSet hS.2 hv hu hv_ne_u hv_inf_u

/-- **Case (iii) of Theorem 1** (Figures 1 and 2, lines 225–228 & 260–263):
If $\boldsymbol{w} \in \mathrm{Pre}(\boldsymbol{v}') \cap \mathrm{Suf}(\boldsymbol{u}')$ with
$|\boldsymbol{w}| > n - |\boldsymbol{u}|$ and $|\boldsymbol{w}| \le |\boldsymbol{v}|$, then for
$k = |\boldsymbol{w}| - (n - |\boldsymbol{u}|)$,
$\mathrm{Suf}(\boldsymbol{u}, k) = \mathrm{Pre}(\boldsymbol{v}, k)$, contradicting that $S$ is
non-overlapping. -/
theorem tildeCode_no_overlap_case3 {n : ℕ} {S : Finset (List α)}
    (hS : IsVarLenNonOverlapping n S) {u x v y w : List α}
    (hu : u ∈ S) (hux : n - u.length < x.length)
    (hv : v ∈ S)
    (hw_lt : w.length < n)
    (hw_pre : wordPrefix (v ++ wordSuffix y (n - v.length)) w.length = w)
    (hw_suf : wordSuffix (u ++ wordSuffix x (n - u.length)) w.length = w)
    (h1 : n - u.length < w.length) (h2 : w.length ≤ v.length) : False := by
  classical
  have hu_le : u.length ≤ n := (hS.1 u hu).2
  set k := w.length - (n - u.length)
  have hk_pos : 1 ≤ k := by omega
  have hk_lt_u : k < u.length := by omega
  have hk_le_w : k ≤ w.length := Nat.sub_le _ _
  have hpre_w_k : wordPrefix w k = wordSuffix u k := by
    rw [← hw_suf]
    exact wordPrefix_wordSuffix_append hux.le h1 (by omega)
  have hsuf_u_mem : wordSuffix u k ∈ properSuffixes u := by
    rw [mem_properSuffixes_iff]
    have hlen : (wordSuffix u k).length = k := length_wordSuffix_of_le hk_lt_u.le
    rw [hlen]
    exact ⟨hk_pos, hk_lt_u, rfl⟩
  have hw_eq_pre_v : wordPrefix v w.length = w :=
    (wordPrefix_append_of_le h2).symm.trans hw_pre
  have hpre_v_k : wordPrefix v k = wordSuffix u k := by
    rw [← hpre_w_k, ← hw_eq_pre_v, wordPrefix_def v k,
      wordPrefix_def (wordPrefix v w.length) k, wordPrefix_def v w.length, take_take,
      Nat.min_eq_left hk_le_w]
  rcases Nat.lt_or_eq_of_le (hk_le_w.trans h2) with hkv | hkv_eq
  · have hpre_v_mem : wordSuffix u k ∈ properPrefixes v := by
      rw [mem_properPrefixes_iff]
      have hlen : (wordSuffix u k).length = k := length_wordSuffix_of_le hk_lt_u.le
      rw [hlen]
      exact ⟨hk_pos, hkv, hpre_v_k⟩
    exact not_mem_properPrefixes_and_properSuffixes_of_isStrongNonOverlappingSet hS.2 hv hu
      hpre_v_mem hsuf_u_mem
  · have hv_eq : v = wordSuffix u k := by
      rw [← wordPrefix_length v, ← hkv_eq, hpre_v_k]
    have hv_lt_u : v.length < u.length := hkv_eq ▸ hk_lt_u
    have hv_ne_u : v ≠ u := fun h ↦ hv_lt_u.ne (congrArg length h)
    exact not_isInfix_of_isStrongNonOverlappingSet hS.2 hv hu hv_ne_u
      (hv_eq ▸ isInfix_of_mem_properSuffixes hsuf_u_mem)

/-- **Case (iv) of Theorem 1** (Figures 1 and 2, lines 229–232 & 264–266):
If $\boldsymbol{w} \in \mathrm{Pre}(\boldsymbol{v}') \cap \mathrm{Suf}(\boldsymbol{u}')$ with
$|\boldsymbol{w}| \le n - |\boldsymbol{u}|$ and $|\boldsymbol{w}| > |\boldsymbol{v}|$, then
$\boldsymbol{v}$ is a subword of $\boldsymbol{x}$, contradicting that $S$ is non-overlapping. -/
theorem tildeCode_no_overlap_case4 {n : ℕ} {S : Finset (List α)}
    (hS : IsVarLenNonOverlapping n S) {u x v y w : List α}
    (hx : x ∈ S) (hux : n - u.length < x.length)
    (hv : v ∈ S)
    (hw_pre : wordPrefix (v ++ wordSuffix y (n - v.length)) w.length = w)
    (hw_suf : wordSuffix (u ++ wordSuffix x (n - u.length)) w.length = w)
    (h1 : w.length ≤ n - u.length) (h2 : v.length < w.length) : False := by
  have hx_len : (wordSuffix x (n - u.length)).length = n - u.length :=
    length_wordSuffix_of_le hux.le
  have hw_eq_suf_x : wordSuffix x w.length = w := by
    have hs1 : wordSuffix (u ++ wordSuffix x (n - u.length)) w.length =
        wordSuffix (wordSuffix x (n - u.length)) w.length :=
      wordSuffix_append_of_le (by rw [hx_len]; exact h1)
    have hs2 : wordSuffix (wordSuffix x (n - u.length)) w.length = wordSuffix x w.length :=
      wordSuffix_wordSuffix_of_le h1 hux.le
    exact (hs1.trans hs2).symm.trans hw_suf
  have hpre_w_v : wordPrefix w v.length = v := by
    rw [← hw_pre, wordPrefix_def, wordPrefix_def, take_take, Nat.min_eq_left h2.le,
      take_append_of_le_length le_rfl, take_length]
  have hv_pref_w : v <+: w := hpre_w_v ▸ wordPrefix_isPrefix w v.length
  have hw_suf_x : w <:+ x := hw_eq_suf_x ▸ wordSuffix_isSuffix x w.length
  have hv_inf_x : v <:+: x := hv_pref_w.isInfix.trans hw_suf_x.isInfix
  have hv_lt_x : v.length < x.length := h2.trans (Nat.lt_of_le_of_lt h1 hux)
  have hv_ne_x : v ≠ x := fun h ↦ hv_lt_x.ne (congrArg length h)
  exact not_isInfix_of_isStrongNonOverlappingSet hS.2 hv hx hv_ne_x hv_inf_x

/-- **Theorem 1**: The fixed-length code $\tilde{S}$ produced by
Construction 1 is non-overlapping if $S \subseteq \bigcup_{i=2}^n A^i$ is non-overlapping. -/
theorem isFixedLenNonOverlapping_tildeCode [DecidableEq α] {n : ℕ} {S : Finset (List α)}
    (hS : IsVarLenNonOverlapping n S) :
    IsFixedLenNonOverlapping n (tildeCode n S) := by
  have hfix : IsFixedLenCode n (tildeCode n S) := isFixedLenCode_tildeCode hS.1
  rw [isFixedLenNonOverlapping_iff_disjoint]
  refine ⟨hfix, fun v' hv' u' hu' ↦ ?_⟩
  rw [Finset.disjoint_left]
  intro w hw_pre hw_suf
  rcases mem_tildeCode_iff.mp hv' with ⟨v, hv, hvv'⟩
  rcases mem_tildeWord_iff.mp hvv' with ⟨y, _, _, rfl⟩
  rcases mem_tildeCode_iff.mp hu' with ⟨u, hu, huu'⟩
  rcases mem_tildeWord_iff.mp huu' with ⟨x, hx, hux, rfl⟩
  rcases mem_properPrefixes_iff.mp hw_pre with ⟨hw_pos, hw_lt_v', hw_pre_eq⟩
  rcases mem_properSuffixes_iff.mp hw_suf with ⟨_, _, hw_suf_eq⟩
  have hw_lt : w.length < n := by rwa [hfix _ hv'] at hw_lt_v'
  rcases le_or_gt w.length (n - u.length) with h1 | h1
  · rcases le_or_gt w.length v.length with h2 | h2
    · exact tildeCode_no_overlap_case1 hS hx hux hv hw_pos hw_pre_eq hw_suf_eq h1 h2
    · exact tildeCode_no_overlap_case4 hS hx hux hv hw_pre_eq hw_suf_eq h1 h2
  · rcases le_or_gt w.length v.length with h2 | h2
    · exact tildeCode_no_overlap_case3 hS hu hux hv hw_lt hw_pre_eq hw_suf_eq h1 h2
    · exact tildeCode_no_overlap_case2 hS hu hux hv hw_lt hw_pre_eq hw_suf_eq h1 h2

/-- Corollary of Theorem 1: $\tilde{S}$ satisfies `List.IsStrongNonOverlappingSet` whenever
$S \subseteq \bigcup_{i=2}^n A^i$ is non-overlapping. -/
theorem isStrongNonOverlappingSet_tildeCode [DecidableEq α] {n : ℕ} {S : Finset (List α)}
    (hS : IsVarLenNonOverlapping n S) :
    IsStrongNonOverlappingSet ((tildeCode n S : Finset (List α)) : Set (List α)) :=
  (isFixedLenNonOverlapping_tildeCode hS).2

end TheoremOne

section TheoremTwo

variable {α : Type*}

/-- The level subset $S_i = \{\boldsymbol{s} \in S : |\boldsymbol{s}| = i\}$ of codewords of
length $i$ in $S$ (Section 3, line 291). -/
def codeLevel (S : Finset (List α)) (i : ℕ) : Finset (List α) :=
  S.filter fun s ↦ s.length = i

@[simp, grind =]
lemma mem_codeLevel_iff {S : Finset (List α)} {i : ℕ} {s : List α} :
    s ∈ codeLevel S i ↔ s ∈ S ∧ s.length = i :=
  Finset.mem_filter

/-- Partition of $|S|$ into level cardinalities $\sum_{i=2}^n |S_i| = |S|$. -/
theorem sum_card_codeLevel {n : ℕ} {S : Finset (List α)} (hS : IsVarLenCode n S) :
    ∑ i ∈ Finset.Icc 2 n, (codeLevel S i).card = S.card := by
  classical
  have hbi : (Finset.Icc 2 n).biUnion (codeLevel S) = S := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_codeLevel_iff]
    exact ⟨fun ⟨_, _, hs, _⟩ ↦ hs, fun hs ↦ ⟨s.length, hS s hs, hs, rfl⟩⟩
  conv_rhs => rw [← hbi]
  refine (Finset.card_biUnion ?_).symm
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro s hsi hsj
  exact hij ((mem_codeLevel_iff.mp hsi).2.symm.trans (mem_codeLevel_iff.mp hsj).2)

variable [DecidableEq α]

/-- The set $\mathrm{Suf}(S, k) = \{\mathrm{Suf}(\boldsymbol{x}, k) :
\boldsymbol{x} \in S \text{ and } |\boldsymbol{x}| > k\}$ of suffixes of length $k$ used in
Construction 1 (Section 3, line 291 and Eq. (1)). -/
def codeSuffixes (S : Finset (List α)) (k : ℕ) : Finset (List α) :=
  (S.filter fun x ↦ k < x.length).image fun x ↦ wordSuffix x k

@[simp, grind =]
lemma mem_codeSuffixes_iff {S : Finset (List α)} {k : ℕ} {w : List α} :
    w ∈ codeSuffixes S k ↔ ∃ x ∈ S, k < x.length ∧ wordSuffix x k = w := by
  simp only [codeSuffixes, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- For every codeword $\boldsymbol{s}$ of length $i$, appending $\boldsymbol{s}$ on the left
bijects `codeSuffixes S (n - i)` onto `tildeWord n S s`. -/
lemma card_tildeWord_eq_card_codeSuffixes {n : ℕ} (S : Finset (List α)) (s : List α) :
    (tildeWord n S s).card = (codeSuffixes S (n - s.length)).card := by
  have heq : tildeWord n S s = (codeSuffixes S (n - s.length)).image (fun w ↦ s ++ w) := by
    ext u
    simp only [tildeWord_def, codeSuffixes, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      exact ⟨wordSuffix x (n - s.length), ⟨x, ⟨hx, hlt⟩, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨x, ⟨hx, hlt⟩, rfl⟩, rfl⟩
      exact ⟨x, ⟨hx, hlt⟩, rfl⟩
  rw [heq]
  exact Finset.card_image_of_injective _ (append_right_injective s)

/-- Exact disjoint-union cardinality formula $|\tilde{S}| = \sum_{\boldsymbol{s} \in S}
|\tilde{\boldsymbol{s}}|$ from Lemma 1 (first equality of Eq. (3)). -/
theorem card_tildeCode_eq_sum {n : ℕ} {S : Finset (List α)}
    (hS : IsVarLenNonOverlapping n S) :
    (tildeCode n S).card = ∑ s ∈ S, (tildeWord n S s).card := by
  rw [tildeCode_def, Finset.card_biUnion]
  intro u hu v hv hne
  exact disjoint_tildeWord_of_ne hS hu hv hne

/-- **Eq. (3)**: Levelwise cardinality decomposition of $\tilde{S}$:
$|\tilde{S}| = \sum_{i=2}^{n-1} |\mathrm{Suf}(S, n - i)|\, |S_i| + |S_n|$. -/
theorem card_tildeCode_eq_sum_codeLevel {n : ℕ} {S : Finset (List α)}
    (hn : 2 ≤ n) (hS : IsVarLenNonOverlapping n S) :
    (tildeCode n S).card =
      (∑ i ∈ Finset.Ico 2 n, (codeSuffixes S (n - i)).card * (codeLevel S i).card) +
        (codeLevel S n).card := by
  rw [card_tildeCode_eq_sum hS]
  have hbi : (Finset.Icc 2 n).biUnion (codeLevel S) = S := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_codeLevel_iff]
    exact ⟨fun ⟨_, _, hs, _⟩ ↦ hs, fun hs ↦ ⟨s.length, hS.1 s hs, hs, rfl⟩⟩
  have hdisj : (↑(Finset.Icc 2 n) : Set ℕ).PairwiseDisjoint (codeLevel S) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro s hsi hsj
    exact hij ((mem_codeLevel_iff.mp hsi).2.symm.trans (mem_codeLevel_iff.mp hsj).2)
  have hsum_bi : ∑ s ∈ S, (tildeWord n S s).card =
      ∑ i ∈ Finset.Icc 2 n, ∑ s ∈ codeLevel S i, (tildeWord n S s).card := by
    rw [← Finset.sum_biUnion hdisj, hbi]
  rw [hsum_bi, ← Finset.insert_right_Ico hn,
    Finset.sum_insert Finset.right_notMem_Ico, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconst : ∀ s ∈ codeLevel S i,
        (tildeWord n S s).card = (codeSuffixes S (n - i)).card := by
      intro s hs
      rw [card_tildeWord_eq_card_codeSuffixes, (mem_codeLevel_iff.mp hs).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const]
    exact Nat.mul_comm _ _
  · have hconst : ∀ s ∈ codeLevel S n, (tildeWord n S s).card = 1 := by
      intro s hs
      rcases mem_codeLevel_iff.mp hs with ⟨hsS, hslen⟩
      rw [tildeWord_of_length_eq (by omega) hsS hslen, Finset.card_singleton]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const]
    exact Nat.mul_one _

/-- When $S_n \ne \emptyset$ and $k < n$, the set of length-$k$ suffixes $\mathrm{Suf}(S, k)$ is
nonempty ($|\mathrm{Suf}(S, k)| \ge 1$, Section 3, line 299). -/
theorem card_codeSuffixes_pos {n k : ℕ} {S : Finset (List α)}
    (hSn : (codeLevel S n).Nonempty) (hkn : k < n) :
    1 ≤ (codeSuffixes S k).card := by
  rcases hSn with ⟨x₀, hx₀⟩
  rcases mem_codeLevel_iff.mp hx₀ with ⟨hx₀S, hx₀_len⟩
  exact Finset.card_pos.mpr ⟨wordSuffix x₀ k,
    mem_codeSuffixes_iff.mpr ⟨x₀, hx₀S, by omega, rfl⟩⟩

/-- On the fixed-length level $S_n$, every suffix of length $k$ is the length-$k$ suffix of a
suffix of length $k + 1$, so $|\mathrm{Suf}(S_n, k)| \le |\mathrm{Suf}(S_n, k + 1)|$ for
$k + 1 < n$ (Section 3, line 299, repaired to $S_n$). -/
theorem card_codeSuffixes_codeLevel_mono {n k : ℕ} (S : Finset (List α)) (hkn : k + 1 < n) :
    (codeSuffixes (codeLevel S n) k).card ≤
      (codeSuffixes (codeLevel S n) (k + 1)).card := by
  have hsub : codeSuffixes (codeLevel S n) k ⊆
      (codeSuffixes (codeLevel S n) (k + 1)).image (fun w ↦ wordSuffix w k) := by
    intro u hu
    rw [Finset.mem_image]
    rcases mem_codeSuffixes_iff.mp hu with ⟨x, hx, _, rfl⟩
    have hx_len : x.length = n := (mem_codeLevel_iff.mp hx).2
    refine ⟨wordSuffix x (k + 1),
      mem_codeSuffixes_iff.mpr ⟨x, hx, by omega, rfl⟩, ?_⟩
    exact wordSuffix_wordSuffix_of_le (Nat.le_succ k) (by omega)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Monotonicity of `codeSuffixes` under inclusion:
$|\mathrm{Suf}(S_n, k)| \le |\mathrm{Suf}(S, k)|$. -/
theorem card_codeSuffixes_codeLevel_le_card_codeSuffixes (n k : ℕ) (S : Finset (List α)) :
    (codeSuffixes (codeLevel S n) k).card ≤ (codeSuffixes S k).card := by
  refine Finset.card_le_card fun w hw ↦ ?_
  rcases mem_codeSuffixes_iff.mp hw with ⟨x, hx, hkx, rfl⟩
  exact mem_codeSuffixes_iff.mpr ⟨x, (mem_codeLevel_iff.mp hx).1, hkx, rfl⟩

/-- Repaired suffix-count lower bound for Theorem 2 (line 299): for $1 \le k < n$,
$|\mathrm{Suf}(S_n, 1)| \le |\mathrm{Suf}(S_n, k)| \le |\mathrm{Suf}(S, k)|$. -/
theorem card_codeSuffixes_codeLevel_one_le {n k : ℕ} (S : Finset (List α))
    (hk1 : 1 ≤ k) (hkn : k < n) :
    (codeSuffixes (codeLevel S n) 1).card ≤ (codeSuffixes S k).card := by
  have hmono : ∀ d : ℕ, 1 + d < n →
      (codeSuffixes (codeLevel S n) 1).card ≤ (codeSuffixes (codeLevel S n) (1 + d)).card := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (card_codeSuffixes_codeLevel_mono S (by omega))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
  exact (hmono d hkn).trans (card_codeSuffixes_codeLevel_le_card_codeSuffixes n (1 + d) S)

/-- **Repaired Eq. (4) (`\label{eqn-boundts}`, line 307)**: When $2 \le n$ and $S_n \ne \emptyset$,
$|S| \le |S_n| + \sum_{i=2}^{n-1} |\mathrm{Suf}(S_n, 1)|\, |S_i| \le |\tilde{S}|$. -/
theorem card_le_card_codeLevel_add_sum_le_card_tildeCode {n : ℕ} {S : Finset (List α)}
    (hn : 2 ≤ n) (hS : IsVarLenNonOverlapping n S) (hSn : (codeLevel S n).Nonempty) :
    S.card ≤
      (codeLevel S n).card +
        ∑ i ∈ Finset.Ico 2 n, (codeSuffixes (codeLevel S n) 1).card * (codeLevel S i).card ∧
      (codeLevel S n).card +
        ∑ i ∈ Finset.Ico 2 n, (codeSuffixes (codeLevel S n) 1).card * (codeLevel S i).card ≤
          (tildeCode n S).card := by
  have hpos : 1 ≤ (codeSuffixes (codeLevel S n) 1).card := by
    rcases hSn with ⟨x₀, hx₀⟩
    have hx₀_len : x₀.length = n := (mem_codeLevel_iff.mp hx₀).2
    exact Finset.card_pos.mpr ⟨wordSuffix x₀ 1,
      mem_codeSuffixes_iff.mpr ⟨x₀, hx₀, by omega, rfl⟩⟩
  constructor
  · rw [← sum_card_codeLevel hS.1, ← Finset.insert_right_Ico hn,
      Finset.sum_insert Finset.right_notMem_Ico]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ ?_) _
    simpa using Nat.mul_le_mul_right (codeLevel S i).card hpos
  · rw [card_tildeCode_eq_sum_codeLevel hn hS, add_comm]
    refine Nat.add_le_add_right (Finset.sum_le_sum fun i hi ↦ ?_) _
    rw [Finset.mem_Ico] at hi
    exact Nat.mul_le_mul_right (codeLevel S i).card
      (card_codeSuffixes_codeLevel_one_le S (by omega) (by omega))

/-- When every codeword $\boldsymbol{s} \in S$ admits at least one extension in Construction 1
(i.e. $\forall \boldsymbol{s} \in S, \exists \boldsymbol{x} \in S,
|\boldsymbol{x}| > n - |\boldsymbol{s}|$), every $\tilde{\boldsymbol{s}}$ is nonempty and
$|\tilde{S}| \ge |S|$. -/
theorem card_le_card_tildeCode_of_forall_exists {n : ℕ} {S : Finset (List α)}
    (hS : IsVarLenNonOverlapping n S)
    (hext : ∀ s ∈ S, ∃ x ∈ S, n - s.length < x.length) :
    S.card ≤ (tildeCode n S).card := by
  rw [card_tildeCode_eq_sum hS]
  calc
    S.card = ∑ _s ∈ S, 1 := by simp
    _ ≤ ∑ s ∈ S, (tildeWord n S s).card := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      rcases hext s hs with ⟨x, hx, hlt⟩
      exact Finset.card_pos.mpr ⟨s ++ wordSuffix x (n - s.length),
        mem_tildeWord_iff.mpr ⟨x, hx, hlt, rfl⟩⟩

/-- **Eq. (4) outer inequality**: If $S$ contains at least one codeword of
maximum length $n$ ($S_n \ne \emptyset$), then $|\tilde{S}| \ge |S|$. -/
theorem card_le_card_tildeCode {n : ℕ} {S : Finset (List α)}
    (hS : IsVarLenNonOverlapping n S) (hSn : (codeLevel S n).Nonempty) :
    S.card ≤ (tildeCode n S).card := by
  rcases hSn with ⟨x₀, hx₀⟩
  rcases mem_codeLevel_iff.mp hx₀ with ⟨hx₀S, hx₀_len⟩
  have hx₀_ge : 2 ≤ x₀.length := (hS.1 x₀ hx₀S).1
  refine card_le_card_tildeCode_of_forall_exists hS fun s hs ↦ ⟨x₀, hx₀S, ?_⟩
  have hs_ge : 2 ≤ s.length := (hS.1 s hs).1
  omega

omit [DecidableEq α] in
/-- Each level $S_i = S \cap A^i$ of a non-overlapping code $S$ is a fixed-length non-overlapping
code of length $i$ (Section 1, lines 101–102). -/
theorem isFixedLenNonOverlapping_codeLevel {S : Finset (List α)}
    (hS : IsStrongNonOverlappingSet (S : Set (List α))) (i : ℕ) :
    IsFixedLenNonOverlapping i (codeLevel S i) :=
  ⟨fun _ hs ↦ (mem_codeLevel_iff.mp hs).2,
    hS.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))⟩

/-- Direct levelwise sum bound $|S| \le \sum_{i=2}^n C(i, q)$ from Section 1 (line 102). -/
theorem card_le_sum_maxFixedCodeSize {n q : ℕ} {S : Finset (List (Fin q))}
    (hS : IsVarLenNonOverlapping n S) :
    S.card ≤ ∑ i ∈ Finset.Icc 2 n, maxFixedCodeSize i q := by
  rw [← sum_card_codeLevel hS.1]
  exact Finset.sum_le_sum fun i _ ↦
    (isFixedLenNonOverlapping_codeLevel hS.2 i).card_le_maxFixedCodeSize

/-- Applying Construction 1 with target length $m + 1$ to a fixed-length non-overlapping code
$T \subseteq A^m$ ($m \ge 2$) produces a fixed-length non-overlapping code of length $m + 1$ with
$|\tilde{T}| \ge |T|$. -/
theorem card_le_card_tildeCode_succ_of_isFixedLenNonOverlapping {m : ℕ} {T : Finset (List α)}
    (hm : 2 ≤ m) (hT : IsFixedLenNonOverlapping m T) :
    T.card ≤ (tildeCode (m + 1) T).card ∧
      IsFixedLenNonOverlapping (m + 1) (tildeCode (m + 1) T) := by
  have hvar : IsVarLenNonOverlapping (m + 1) T :=
    ⟨fun s hs ↦ ⟨(hT.1 s hs) ▸ hm, by rw [hT.1 s hs]; omega⟩, hT.2⟩
  refine ⟨?_, isFixedLenNonOverlapping_tildeCode hvar⟩
  refine card_le_card_tildeCode_of_forall_exists hvar fun s hs ↦ ⟨s, hs, ?_⟩
  rw [hT.1 s hs]
  omega

/-- One-step length monotonicity of $C(m, q)$: for $m \ge 2$, $C(m, q) \le C(m + 1, q)$. -/
theorem maxFixedCodeSize_le_succ {m q : ℕ} (hm : 2 ≤ m) :
    maxFixedCodeSize m q ≤ maxFixedCodeSize (m + 1) q := by
  obtain ⟨T, hT, hcard⟩ := exists_isFixedLenNonOverlapping_card_eq_maxFixedCodeSize m q
  obtain ⟨hle, htilde⟩ := card_le_card_tildeCode_succ_of_isFixedLenNonOverlapping hm hT
  rw [← hcard]
  exact hle.trans htilde.card_le_maxFixedCodeSize

/-- Length monotonicity of $C(n, q)$: for $2 \le m \le n$, $C(m, q) \le C(n, q)$. -/
theorem maxFixedCodeSize_mono {m n q : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    maxFixedCodeSize m q ≤ maxFixedCodeSize n q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (maxFixedCodeSize_le_succ (by omega))

/-- **Theorem 2 (`\label{thm:variableltfix}`, Eq. (2) `\label{eqn-bound1}`)**:
Let $S \subseteq \bigcup_{i=2}^n \mathbb{Z}_q^i$ be a $q$-ary variable-length non-overlapping
code with codeword length at most $n$. Then $|S| \le C(n, q)$. -/
theorem card_le_maxFixedCodeSize {n q : ℕ} {S : Finset (List (Fin q))}
    (hS : IsVarLenNonOverlapping n S) :
    S.card ≤ maxFixedCodeSize n q := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Nat.zero_le _
  · let m := S.sup length
    obtain ⟨x₀, hx₀S, hx₀_sup⟩ := Finset.exists_mem_eq_sup S hne length
    have hm_ge : 2 ≤ m := by
      have h2 := (hS.1 x₀ hx₀S).1
      omega
    have hm_le : m ≤ n := Finset.sup_le fun s hs ↦ (hS.1 s hs).2
    have hSm : IsVarLenNonOverlapping m S :=
      ⟨fun s hs ↦ ⟨(hS.1 s hs).1, Finset.le_sup (f := length) hs⟩, hS.2⟩
    have hSn : (codeLevel S m).Nonempty :=
      ⟨x₀, mem_codeLevel_iff.mpr ⟨hx₀S, hx₀_sup.symm⟩⟩
    have hle_tilde : S.card ≤ (tildeCode m S).card := card_le_card_tildeCode hSm hSn
    have htilde_fix : IsFixedLenNonOverlapping m (tildeCode m S) :=
      isFixedLenNonOverlapping_tildeCode hSm
    exact (hle_tilde.trans htilde_fix.card_le_maxFixedCodeSize).trans
      (maxFixedCodeSize_mono hm_ge hm_le)

/-- Corollary of Theorem 2: for $n \ge 2$, a variable-length $q$-ary code
$S \subseteq \bigcup_{i=2}^n \mathbb{Z}_q^i$ is maximum (`IsMaximumVarLenNonOverlapping`) if and
only if it is variable-length non-overlapping and $|S| = C(n, q)$. -/
theorem isMaximumVarLenNonOverlapping_iff_card_eq {n q : ℕ} (hn : 2 ≤ n)
    {S : Finset (List (Fin q))} :
    IsMaximumVarLenNonOverlapping n S ↔
      IsVarLenNonOverlapping n S ∧ S.card = maxFixedCodeSize n q := by
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, le_antisymm (card_le_maxFixedCodeSize hS) ?_⟩
    obtain ⟨T, hT, hTcard⟩ := exists_isFixedLenNonOverlapping_card_eq_maxFixedCodeSize n q
    exact hTcard ▸ hmax T (hT.isVarLenNonOverlapping hn)
  · rintro ⟨hS, hcard⟩
    exact ⟨hS, fun S' hS' ↦ hcard ▸ card_le_maxFixedCodeSize hS'⟩

/-- For $n \ge 2$, there exists a maximum variable-length $q$-ary non-overlapping code of length at
most $n$, and its cardinality equals $C(n, q)$. -/
theorem exists_isMaximumVarLenNonOverlapping {n q : ℕ} (hn : 2 ≤ n) :
    ∃ S : Finset (List (Fin q)),
      IsMaximumVarLenNonOverlapping n S ∧ S.card = maxFixedCodeSize n q := by
  obtain ⟨S, hS, hcard⟩ := exists_isFixedLenNonOverlapping_card_eq_maxFixedCodeSize n q
  exact ⟨S, (isMaximumVarLenNonOverlapping_iff_card_eq hn).mpr
    ⟨hS.isVarLenNonOverlapping hn, hcard⟩, hcard⟩

end TheoremTwo

end Papers.arxiv_2402_18896

end
