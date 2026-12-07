module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Itzhaki, "Asymptotically Optimal
   Representation of Palindromic Structure", arXiv:2410.09984v3,
   https://arxiv.org/abs/2410.09984v3.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09984.Defs
public import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Lexicographically Minimal Preimages, Palindromic Zimin Words, and Minimal Alphabet Size

Formalization of Section 4 (`Properties of Palindromic Arrays`, `main.tex:357-446`) together with
Lemma 3.2 (`l:logalpha`, `main.tex:272-274`) and Corollary 3.3 (`main.tex:278-280`) of
Michael Itzhaki, *Asymptotically Optimal Representation of Palindromic Structure*
(`arXiv:2410.09984v3`).

## Main definitions

* `Papers.«arxiv-2410.09984».lexMinPreimage`: greedy left-to-right construction of the unique
  lexicographically minimal `List ℕ` pal-matching a given string `w`.
* `Papers.«arxiv-2410.09984».IsMinPalBefore`: shortest palindrome `p` such that `[a] ++ p` is a
  suffix of `T`.
* `Papers.«arxiv-2410.09984».ipf`: the exact minimal string-length function
  `IPF(k) = if k = 1 then 1 else 2 ^ (k - 2) + 1` (Corollary 4.2, `main.tex:378-389`).
* `Papers.«arxiv-2410.09984».ipfWord`: explicit Zimin-based witness string of length `ipf k`
  requiring at least `k` distinct characters in every pal-matching preimage.
* `Papers.«arxiv-2410.09984».encodeViaLogAlphabet`, `decodeViaLogAlphabet`: fixed-width
  `O(n log log n)`-bit encoding of the Manacher array via the minimal-alphabet preimage
  (Corollary 3.3, `main.tex:278-280`).

## Main results

* `Papers.«arxiv-2410.09984».palMatch_lexMinPreimage`,
  `Papers.«arxiv-2410.09984».lexMinPreimage_le_lex`: `lexMinPreimage w` pal-matches `w` and is
  the unique lexicographically minimal `List ℕ` preimage.
* `Papers.«arxiv-2410.09984».lexMinPreimage_exists_pal_suffix`: Observation 4.3 (`o:pal-set`,
  `main.tex:393-395`, repaired to "suffix" instead of the literal typo "palindromic suffix").
* `Papers.«arxiv-2410.09984».obs_pal_set_literal_disproof`: disproof of the literal "palindromic
  suffix" wording at `main.tex:394` (`j < c` implies `[j] ++ p ++ [c]` is never a palindrome).
* `Papers.«arxiv-2410.09984».minimal_pal_suffix_doubling`: Lemma 4.5 (`l:expo`,
  `main.tex:406-408`): distinct shortest palindromes `p_j, p_{j'}` satisfy
  `|p_j| < |p_{j'}| → 2 * |p_j| < |p_{j'}|`.
* `Papers.«arxiv-2410.09984».pal_struc`: Theorem 4.1 (`t:pal-struc`, `main.tex:365-373`) — all
  three parts.
* `Papers.«arxiv-2410.09984».ipf_le_length_of_minAlphabet_ge`,
  `Papers.«arxiv-2410.09984».exists_word_length_ipf_minAlphabet`: Corollary 4.2 (`IPF(k)`),
  both lower bound and matching tightness witness.
* `Papers.«arxiv-2410.09984».exists_palMatch_alphabet_le_log`: Lemma 3.2 (`l:logalpha`,
  `main.tex:272-274`) with explicit bound `≤ Nat.log 2 n + 2`.
* `Papers.«arxiv-2410.09984».decodeViaLogAlphabet_encodeViaLogAlphabet`,
  `Papers.«arxiv-2410.09984».length_encodeViaLogAlphabet`: Corollary 3.3 (`O(n log log n)` bits)
  plus `corollary_loglog_small_n_witness` for small `n`.
-/

public section

namespace Papers.arxiv_2410_09984

open Cslib.Algorithms.Lean.Palindrome
open Cslib.BitString

/-! ## Helper lemmas for suffix extraction and pal-clique cardinality -/

private theorem extract_append_singleton_pal_iff {γ : Type*} (l : List γ) (c : γ) {i k : ℕ}
    (hl : l.length = k) (hi : i < k) :
    ((l ++ [c]).extract i (k + 1)).Palindrome ↔
      (l.extract (i + 1) k).Palindrome ∧ l[i]? = some c := by
  have hstep := List.palindrome_extract_sub_one_add_one_iff (l := l ++ [c])
    (a := i + 1) (b := k) (by omega) (by omega)
    (by simp only [List.length_append, List.length_singleton, hl]; omega)
  rw [Nat.add_sub_cancel] at hstep
  have hext : (l ++ [c]).extract (i + 1) k = l.extract (i + 1) k := by
    simp only [List.extract_eq_take_drop,
      List.drop_append_of_le_length (by omega : i + 1 ≤ l.length)]
    rw [List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  rw [hext, List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
    hl, Nat.sub_self] at hstep
  exact hstep

private theorem extract_append_singleton_lt {γ : Type*} (l : List γ) (c : γ) {a b k : ℕ}
    (hl : l.length = k) (hb : b ≤ k) : (l ++ [c]).extract a b = l.extract a b := by
  simp only [List.extract_eq_take_drop]
  by_cases hab : a ≤ b
  · rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp only [List.length_drop, hl]; omega)]
  · have h0 : b - a = 0 := by omega
    simp only [h0, List.take_zero]

private theorem extract_append_singleton_last {γ : Type*} (l : List γ) (c : γ) {k : ℕ}
    (hl : l.length = k) : (l ++ [c]).extract k (k + 1) = [c] := by
  simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
    List.nil_append, List.take_one, List.head?_cons, Option.toList_some]

/-- Shared clique lower bound: if position `m` in `S : List ℕ` is palindromically independent and
each letter `j < k - 1` appears at some `idx j < m` followed by a palindromic suffix
`S.extract (idx j + 1) m`, then every `u : List β` pal-matching `S` has at least `k` distinct
characters. -/
private theorem card_ge_of_pal_clique {β : Type*} [DecidableEq β] {S : List ℕ} {u : List β}
    {k m : ℕ} (hk_pos : 0 < k) (hm_lt : m < S.length) (hpm : PalMatch S u)
    (hnd : ¬ IsPalDependent S m)
    (hidx_ex : ∀ j < k - 1, ∃ i < m, S[i]? = some j ∧ (S.extract (i + 1) m).Palindrome) :
    k ≤ u.toFinset.card := by
  have hu_len : u.length = S.length := hpm.length_eq.symm
  choose idx hidx using hidx_ex
  let pos : Fin k → ℕ := fun j ↦ if h : j.val < k - 1 then idx j.val h else m
  have hpos_lt : ∀ j : Fin k, pos j < u.length := by
    intro j; simp only [pos]; split_ifs with hj
    · have := (hidx j.val hj).1; omega
    · omega
  let f : Fin k → β := fun j ↦ u[pos j]'(hpos_lt j)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hfeq
    by_contra hne
    have hval_ne : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
    have hu_eq : u[pos j₁]? = u[pos j₂]? := by
      rw [List.getElem?_eq_getElem (hpos_lt j₁), List.getElem?_eq_getElem (hpos_lt j₂)]
      exact congrArg some hfeq
    have htake_pm : PalMatch (u.take m) (S.take m) := (hpm.take m).symm
    have hne_end : ∀ (a : Fin k) (ha : a.val < k - 1), u[idx a.val ha]? ≠ u[m]? := by
      intro a ha hbad
      have hia : idx a.val ha < m := (hidx a.val ha).1
      have hmid_u : (u.extract (idx a.val ha + 1) m).Palindrome :=
        (hpm.extract_iff (by omega) (by omega)).mp (hidx a.val ha).2.2
      have hpal_u : (u.extract (idx a.val ha) (m + 1)).Palindrome := by
        have hstep := (List.palindrome_extract_sub_one_add_one_iff (l := u)
          (a := idx a.val ha + 1) (b := m) (by omega) (by omega) (by omega)).mpr
          ⟨hmid_u, by simpa only [Nat.add_sub_cancel] using hbad⟩
        simpa only [Nat.add_sub_cancel] using hstep
      have hpal_S : (S.extract (idx a.val ha) (m + 1)).Palindrome :=
        (hpm.extract_iff (by omega) (by omega)).mpr hpal_u
      exact hnd ((isPalDependent_iff_exists_pal_suffix hm_lt).mpr ⟨idx a.val ha, hia, hpal_S⟩)
    by_cases h1 : j₁.val < k - 1
    · by_cases h2 : j₂.val < k - 1
      · simp only [pos, h1, h2, ↓reduceDIte] at hu_eq
        set i₁ := idx j₁.val h1
        set i₂ := idx j₂.val h2
        have hi₁_lt : i₁ < m := (hidx j₁.val h1).1
        have hi₂_lt : i₂ < m := (hidx j₂.val h2).1
        have hdrop_u : ∀ i < m, (u.extract (i + 1) m).Palindrome →
            ((u.take m).drop (i + 1)).Palindrome := by
          intro i hi hpal
          have hlen_ut : (u.take m).length = m := List.length_take_of_le (by omega)
          rw [← extract_length_eq_drop, hlen_ut, take_extract_eq u le_rfl]
          exact hpal
        have hp₁_u := hdrop_u i₁ hi₁_lt
          ((hpm.extract_iff (by omega) (by omega)).mp (hidx j₁.val h1).2.2)
        have hp₂_u := hdrop_u i₂ hi₂_lt
          ((hpm.extract_iff (by omega) (by omega)).mp (hidx j₂.val h2).2.2)
        have hu_take_eq : (u.take m)[i₁]? = (u.take m)[i₂]? := by
          rw [List.getElem?_take_of_lt hi₁_lt, List.getElem?_take_of_lt hi₂_lt]; exact hu_eq
        have hS_eq : S[i₁]? = S[i₂]? := by
          rcases lt_trichotomy i₁ i₂ with hlt | heq_i | hgt
          · have hres := palMatch_eq_of_pal_suffix htake_pm hlt
              (by rw [List.length_take_of_le (by omega)]; exact hi₂_lt) hp₁_u hp₂_u hu_take_eq
            simpa only [List.getElem?_take_of_lt hi₁_lt, List.getElem?_take_of_lt hi₂_lt] using
              hres.2.2
          · rw [heq_i]
          · have hres := palMatch_eq_of_pal_suffix htake_pm hgt
              (by rw [List.length_take_of_le (by omega)]; exact hi₁_lt) hp₂_u hp₁_u
              hu_take_eq.symm
            simpa only [List.getElem?_take_of_lt hi₁_lt, List.getElem?_take_of_lt hi₂_lt] using
              hres.2.2.symm
        rw [(hidx j₁.val h1).2.1, (hidx j₂.val h2).2.1] at hS_eq
        exact hval_ne (Option.some.inj hS_eq)
      · simp only [pos, h1, h2, ↓reduceDIte] at hu_eq
        exact hne_end j₁ h1 hu_eq
    · by_cases h2 : j₂.val < k - 1
      · simp only [pos, h1, h2, ↓reduceDIte] at hu_eq
        exact hne_end j₂ h2 hu_eq.symm
      · exact hval_ne (by omega)
  calc k = (Finset.univ : Finset (Fin k)).card := by
          simp only [Finset.card_univ, Fintype.card_fin]
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ u.toFinset.card := Finset.card_le_card fun b hb ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
          exact List.mem_toFinset.mpr (List.getElem_mem (hpos_lt j))

/-! ## Greedy lexicographically minimal preimage over `ℕ` -/

/-- Smallest natural number `c ≤ bound` not in `S` (returns `bound + 1` if all `0..bound ∈ S`). -/
def firstMissing (S : Finset ℕ) (bound : ℕ) : ℕ :=
  ((List.range (bound + 1)).find? (fun c ↦ decide (c ∉ S))).getD (bound + 1)

private theorem firstMissing_spec {S : Finset ℕ} {bound : ℕ} (hcard : S.card ≤ bound) :
    firstMissing S bound ∉ S ∧ ∀ j < firstMissing S bound, j ∈ S := by
  have hex : ∃ c ∈ List.range (bound + 1), decide (c ∉ S) = true := by
    by_contra hall
    push Not at hall
    have hsub : Finset.range (bound + 1) ⊆ S := by
      intro c hc
      have hmem : c ∈ List.range (bound + 1) := List.mem_range.mpr (Finset.mem_range.mp hc)
      have hne := hall c hmem
      by_contra hnot
      exact hne (decide_eq_true hnot)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  have hne_none : (List.range (bound + 1)).find? (fun c ↦ decide (c ∉ S)) ≠ none := by
    intro hnone
    obtain ⟨c, hc, hdec⟩ := hex
    have hfalse := List.find?_eq_none.mp hnone c hc
    simp only [Bool.not_eq_true] at hfalse
    exact absurd (hdec.symm.trans hfalse) (by decide)
  obtain ⟨c₀, hc₀⟩ := Option.ne_none_iff_exists'.mp hne_none
  have hfm : firstMissing S bound = c₀ := by
    simp only [firstMissing, hc₀, Option.getD_some]
  rw [hfm]
  have hc₀_dec : decide (c₀ ∉ S) = true := List.find?_some (p := fun c ↦ decide (c ∉ S)) hc₀
  refine ⟨of_decide_eq_true hc₀_dec, fun j hj ↦ ?_⟩
  obtain ⟨_, before, _, hrange_eq, hbefore⟩ := List.find?_eq_some_iff_append.mp hc₀
  have hj_mem : j ∈ before := by
    have hmem_range : j ∈ List.range (bound + 1) := by
      have hc₀_lt := List.mem_range.mp (List.mem_of_find?_eq_some hc₀)
      exact List.mem_range.mpr (by omega)
    have hpair : (List.range (bound + 1)).Pairwise (· < ·) := List.pairwise_lt_range
    rw [hrange_eq, List.pairwise_append] at hpair
    rw [hrange_eq] at hmem_range
    simp only [List.mem_append, List.mem_cons] at hmem_range
    rcases hmem_range with h1 | rfl | h2
    · exact h1
    · omega
    · have := (List.pairwise_cons.mp hpair.2.1).1 j h2
      omega
  have hnt := hbefore j hj_mem
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hnt
  exact hnt

/-- One step of the greedy left-to-right construction of `lexMinPreimage w`. -/
def lexMinPreimageStep {α : Type*} [DecidableEq α] (w : List α) (pref : List ℕ) : ℕ :=
  let m := pref.length
  match (List.range m).find? (fun i ↦ decide ((w.extract i (m + 1)).Palindrome)) with
  | some i => pref.getD i 0
  | none =>
    let forbList :=
      ((List.range m).filter (fun i ↦ decide ((w.extract (i + 1) m).Palindrome))).map
        (fun i ↦ pref.getD i 0)
    firstMissing forbList.toFinset m

/-- Build the first `k` characters of `lexMinPreimage w`. -/
def lexMinPreimageAux {α : Type*} [DecidableEq α] (w : List α) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let pref := lexMinPreimageAux w k
    pref ++ [lexMinPreimageStep w pref]

/-- The canonical lexicographically minimal string over `ℕ` pal-matching `w` (Section 4,
`main.tex:365-397`). -/
def lexMinPreimage {α : Type*} [DecidableEq α] (w : List α) : List ℕ :=
  lexMinPreimageAux w w.length

private theorem length_lexMinPreimageAux {α : Type*} [DecidableEq α] (w : List α) (k : ℕ) :
    (lexMinPreimageAux w k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [lexMinPreimageAux, List.length_append, List.length_singleton, ih]

theorem length_lexMinPreimage {α : Type*} [DecidableEq α] (w : List α) :
    (lexMinPreimage w).length = w.length :=
  length_lexMinPreimageAux w w.length

private theorem lexMinPreimageAux_take {α : Type*} [DecidableEq α] (w : List α) {k n : ℕ}
    (hkn : k ≤ n) : (lexMinPreimageAux w n).take k = lexMinPreimageAux w k := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact List.take_of_length_le (by rw [length_lexMinPreimageAux])
    · rw [lexMinPreimageAux, List.take_append_of_le_length
        (by rw [length_lexMinPreimageAux]; omega)]
      exact ih (by omega)

private theorem lexMinPreimage_getElem_eq_step {α : Type*} [DecidableEq α] (w : List α)
    {m : ℕ} (hm : m < w.length) :
    (lexMinPreimage w)[m]'(by rw [length_lexMinPreimage]; exact hm) =
      lexMinPreimageStep w ((lexMinPreimage w).take m) := by
  have htake : (lexMinPreimage w).take (m + 1) =
      (lexMinPreimage w).take m ++ [lexMinPreimageStep w ((lexMinPreimage w).take m)] := by
    simp only [lexMinPreimage]
    rw [lexMinPreimageAux_take w (by omega : m + 1 ≤ w.length),
      lexMinPreimageAux_take w (by omega : m ≤ w.length), lexMinPreimageAux]
  have hget : ((lexMinPreimage w).take (m + 1))[m]? = (lexMinPreimage w)[m]? :=
    List.getElem?_take_of_lt (by omega)
  rw [htake, List.getElem?_append_right
    (by simp only [List.length_take, length_lexMinPreimage]; omega)] at hget
  have hlen : ((lexMinPreimage w).take m).length = m := by
    simp only [List.length_take, length_lexMinPreimage]; omega
  rw [hlen, Nat.sub_self, List.getElem?_cons_zero,
    List.getElem?_eq_getElem (by rw [length_lexMinPreimage]; exact hm)] at hget
  exact (Option.some.inj hget).symm

private theorem forbList_card_le {α : Type*} [DecidableEq α] (w : List α) (pref : List ℕ) :
    ((((List.range pref.length).filter
        (fun i ↦ decide ((w.extract (i + 1) pref.length).Palindrome))).map
        (fun i ↦ pref.getD i 0)).toFinset).card ≤ pref.length := by
  calc
    ((((List.range pref.length).filter
        (fun i ↦ decide ((w.extract (i + 1) pref.length).Palindrome))).map
        (fun i ↦ pref.getD i 0)).toFinset).card
      ≤ (((List.range pref.length).filter
          (fun i ↦ decide ((w.extract (i + 1) pref.length).Palindrome))).map
          (fun i ↦ pref.getD i 0)).length := List.toFinset_card_le _
    _ = ((List.range pref.length).filter
          (fun i ↦ decide ((w.extract (i + 1) pref.length).Palindrome))).length := List.length_map _
    _ ≤ (List.range pref.length).length := List.length_filter_le _ _
    _ = pref.length := List.length_range

/-- `lexMinPreimage w` has the exact same palindromic structure (`PalMatch`) as `w`. -/
theorem palMatch_lexMinPreimage {α : Type*} [DecidableEq α] (w : List α) :
    PalMatch w (lexMinPreimage w) := by
  suffices ∀ m ≤ w.length, PalMatch (w.take m) (lexMinPreimageAux w m) by
    simpa only [List.take_length, lexMinPreimage] using this w.length le_rfl
  intro m hm
  induction m with
  | zero =>
    rw [palMatch_iff]
    refine ⟨rfl, fun a b hab hb ↦ ?_⟩
    simp only [List.take_zero, List.length_nil] at hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    simp only [List.take_zero, lexMinPreimageAux, List.extract_eq_take_drop, List.drop_zero,
      Nat.sub_self, List.Palindrome.nil]
  | succ k ih =>
    have hk_lt : k < w.length := by omega
    have hih : PalMatch (w.take k) (lexMinPreimageAux w k) := ih (by omega)
    set pref := lexMinPreimageAux w k
    set z := lexMinPreimageStep w pref
    have hpref_len : pref.length = k := length_lexMinPreimageAux w k
    have hwk_len : (w.take k).length = k := List.length_take_of_le (by omega)
    have htake_succ : w.take (k + 1) = w.take k ++ [w[k]'hk_lt] :=
      List.take_succ_eq_append_getElem hk_lt
    rw [htake_succ, lexMinPreimageAux]
    have hcheck : ∀ i < k,
        ((w.take k ++ [w[k]'hk_lt]).extract i (k + 1)).Palindrome ↔
          ((pref ++ [z]).extract i (k + 1)).Palindrome := by
      intro i hi
      rw [extract_append_singleton_pal_iff (w.take k) (w[k]'hk_lt) hwk_len hi,
        extract_append_singleton_pal_iff pref z hpref_len hi]
      have hmid_iff : ((w.take k).extract (i + 1) k).Palindrome ↔
          (pref.extract (i + 1) k).Palindrome :=
        hih.extract_iff (by omega) (by omega)
      have hext_w : ∀ a, a ≤ k + 1 → (w.take k ++ [w[k]'hk_lt]).extract a (k + 1) =
          w.extract a (k + 1) := by
        intro a _
        rw [← htake_succ, take_extract_eq w le_rfl]
      have hdrop_w : ∀ a, (w.take k).extract (a + 1) k = (w.take k).drop (a + 1) := by
        intro a
        rw [show (w.take k).extract (a + 1) k = (w.take k).extract (a + 1) (w.take k).length by
            rw [hwk_len], extract_length_eq_drop]
      have hdrop_p : ∀ a, pref.extract (a + 1) k = pref.drop (a + 1) := by
        intro a; rw [← hpref_len, extract_length_eq_drop]
      cases hfind : (List.range k).find? (fun j ↦ decide ((w.extract j (k + 1)).Palindrome)) with
      | some i₀ =>
        have hi₀_lt : i₀ < k := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hi₀_dec : decide ((w.extract i₀ (k + 1)).Palindrome) = true :=
          List.find?_some (p := fun j ↦ decide ((w.extract j (k + 1)).Palindrome)) hfind
        have hi₀_pal : (w.extract i₀ (k + 1)).Palindrome := of_decide_eq_true hi₀_dec
        rw [← hext_w i₀ (by omega),
          extract_append_singleton_pal_iff (w.take k) (w[k]'hk_lt) hwk_len hi₀_lt] at hi₀_pal
        have hz_eq : z = pref[i₀]'(by omega) := by
          simp only [z, lexMinPreimageStep, hpref_len, hfind]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hi₀_mid_p : (pref.drop (i₀ + 1)).Palindrome := by
          rw [← hdrop_p]; exact (hih.extract_iff (by omega) (by omega)).mp hi₀_pal.1
        have hi₀_mid_w : ((w.take k).drop (i₀ + 1)).Palindrome := by
          rw [← hdrop_w]; exact hi₀_pal.1
        constructor
        · rintro ⟨hmid_w, hwi⟩
          refine ⟨hmid_iff.mp hmid_w, ?_⟩
          rw [hz_eq, ← List.getElem?_eq_getElem (by omega)]
          have hwi_eq : (w.take k)[i]? = (w.take k)[i₀]? := hwi.trans hi₀_pal.2.symm
          rw [hdrop_w] at hmid_w
          rcases lt_trichotomy i i₀ with hlt | rfl | hgt
          · exact (palMatch_eq_of_pal_suffix hih hlt (by omega) hmid_w hi₀_mid_w hwi_eq).2.2
          · rfl
          · exact (palMatch_eq_of_pal_suffix hih hgt (by omega)
              hi₀_mid_w hmid_w hwi_eq.symm).2.2.symm
        · rintro ⟨hmid_p, hpi⟩
          refine ⟨hmid_iff.mpr hmid_p, ?_⟩
          rw [hz_eq, ← List.getElem?_eq_getElem (by omega)] at hpi
          rw [hdrop_p] at hmid_p
          rcases lt_trichotomy i i₀ with hlt | rfl | hgt
          · exact (palMatch_eq_of_pal_suffix hih.symm hlt (by omega)
              hmid_p hi₀_mid_p hpi).2.2.trans hi₀_pal.2
          · exact hi₀_pal.2
          · exact (palMatch_eq_of_pal_suffix hih.symm hgt (by omega)
              hi₀_mid_p hmid_p hpi.symm).2.2.symm.trans hi₀_pal.2
      | none =>
        have hno_w :
            ¬ ((w.take k).extract (i + 1) k).Palindrome ∨ (w.take k)[i]? ≠ some (w[k]'hk_lt) := by
          by_contra hboth
          push Not at hboth
          have hpal : (w.extract i (k + 1)).Palindrome := by
            rw [← hext_w i (by omega),
              extract_append_singleton_pal_iff (w.take k) (w[k]'hk_lt) hwk_len hi]
            exact hboth
          have hdec := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi)
          exact hdec (decide_eq_true hpal)
        have hz_fm := firstMissing_spec (forbList_card_le w pref)
        have hz_eq : z = firstMissing
            (((List.range k).filter (fun j ↦ decide ((w.extract (j + 1) k).Palindrome))).map
              (fun j ↦ pref.getD j 0)).toFinset k := by
          simp only [z, lexMinPreimageStep, hpref_len, hfind]
        constructor
        · rintro ⟨hmid_w, hwi⟩
          rcases hno_w with h1 | h2
          · exact (h1 hmid_w).elim
          · exact (h2 hwi).elim
        · rintro ⟨hmid_p, hpi⟩
          exfalso
          have hmid_w : (w.extract (i + 1) k).Palindrome := by
            rw [← take_extract_eq w le_rfl]
            exact hmid_iff.mpr hmid_p
          have hmem : z ∈ (((List.range k).filter
              (fun j ↦ decide ((w.extract (j + 1) k).Palindrome))).map
              (fun j ↦ pref.getD j 0)).toFinset := by
            rw [List.mem_toFinset, List.mem_map]
            refine ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true hmid_w⟩, ?_⟩
            rw [List.getD_eq_getElem?_getD, hpi, Option.getD_some]
          rw [hz_eq] at hmem
          exact (hpref_len ▸ hz_fm.1) hmem
    rw [palMatch_iff]
    refine ⟨by simp only [List.length_append, List.length_singleton, hwk_len,
        length_lexMinPreimageAux], fun a b hab hb ↦ ?_⟩
    simp only [List.length_append, List.length_singleton, hwk_len] at hb
    rcases eq_or_lt_of_le hb with rfl | hblt
    · rcases eq_or_lt_of_le hab with rfl | hlt_ab
      · simp only [List.extract_eq_take_drop, Nat.sub_self, List.take_zero, List.Palindrome.nil]
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt_ab) with ha_eq | ha_lt
        · rw [ha_eq, extract_append_singleton_last (w.take k) (w[k]'hk_lt) hwk_len,
            extract_append_singleton_last pref z hpref_len]
          exact ⟨fun _ ↦ List.Palindrome.singleton _, fun _ ↦ List.Palindrome.singleton _⟩
        · exact hcheck a ha_lt
    · rw [extract_append_singleton_lt (w.take k) (w[k]'hk_lt) hwk_len (by omega),
        extract_append_singleton_lt pref z hpref_len (by omega)]
      exact hih.extract_iff hab (by omega)

/-! ## Observation 4.3 (`o:pal-set`) and lexicographic minimality -/

/-- **Observation 4.3 (Repaired intended form)** (`o:pal-set`, `main.tex:393-395`):
at any palindromically independent index `m` of `S = lexMinPreimage w`, for every character `j`
strictly smaller than `S[m]`, there exists a palindrome `p` such that `[j] ++ p ++ [S[m]]` is a
suffix of `S.take (m + 1)`. -/
theorem lexMinPreimage_exists_pal_suffix {α : Type*} [DecidableEq α] (w : List α)
    {m : ℕ} (hm : m < w.length) (hnd : ¬ IsPalDependent (lexMinPreimage w) m)
    {j : ℕ} (hj : j < (lexMinPreimage w)[m]'(by rw [length_lexMinPreimage]; exact hm)) :
    ∃ p : List ℕ, p.Palindrome ∧
      [j] ++ p ++ [(lexMinPreimage w)[m]'(by rw [length_lexMinPreimage]; exact hm)] <:+
        (lexMinPreimage w).take (m + 1) := by
  have hpm : PalMatch w (lexMinPreimage w) := palMatch_lexMinPreimage w
  have hS_len : (lexMinPreimage w).length = w.length := length_lexMinPreimage w
  have hnd_w : ¬ IsPalDependent w m := fun h ↦ hnd ((hpm.isPalDependent_iff m).mp h)
  have hfind_none :
      (List.range m).find? (fun i ↦ decide ((w.extract i (m + 1)).Palindrome)) = none := by
    rw [List.find?_eq_none]
    intro i hi
    simp only [decide_eq_true_eq]
    intro hpal
    exact hnd_w ((isPalDependent_iff_exists_pal_suffix hm).mpr ⟨i, List.mem_range.mp hi, hpal⟩)
  set pref := (lexMinPreimage w).take m
  have hpref_len : pref.length = m := by simp only [pref, List.length_take, hS_len]; omega
  have hstep_eq : (lexMinPreimage w)[m]'(by omega) = lexMinPreimageStep w pref :=
    lexMinPreimage_getElem_eq_step w hm
  have hfm_eq : (lexMinPreimage w)[m]'(by omega) = firstMissing
      (((List.range m).filter (fun i ↦ decide ((w.extract (i + 1) m).Palindrome))).map
        (fun i ↦ pref.getD i 0)).toFinset m := by
    rw [hstep_eq]
    simp only [lexMinPreimageStep, hpref_len, hfind_none]
  have hfm_spec := firstMissing_spec (forbList_card_le w pref)
  rw [hpref_len] at hfm_spec
  rw [hfm_eq] at hj
  have hj_mem := hfm_spec.2 j hj
  rw [List.mem_toFinset, List.mem_map] at hj_mem
  obtain ⟨i, hi_filt, hi_val⟩ := hj_mem
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi_filt
  obtain ⟨hi_lt, hpal_w⟩ := hi_filt
  have hpal_S : ((lexMinPreimage w).extract (i + 1) m).Palindrome :=
    (hpm.extract_iff (by omega) (by omega)).mp hpal_w
  refine ⟨(lexMinPreimage w).extract (i + 1) m, hpal_S, ?_⟩
  have hSi : (lexMinPreimage w)[i]'(by omega) = j := by
    have hget : pref.getD i 0 = (lexMinPreimage w)[i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD,
        show pref[i]? = (lexMinPreimage w)[i]? from List.getElem?_take_of_lt hi_lt,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hget.symm.trans hi_val
  refine ⟨(lexMinPreimage w).take i, ?_⟩
  apply List.ext_getElem?
  intro t
  have hlen_p : ((lexMinPreimage w).extract (i + 1) m).length = m - (i + 1) := by
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, hS_len]; omega
  have hti : ((lexMinPreimage w).take i).length = i := by
    simp only [List.length_take, hS_len]; omega
  have hlen_lhs :
      ((lexMinPreimage w).take i ++
        ([j] ++ (lexMinPreimage w).extract (i + 1) m ++
          [(lexMinPreimage w)[m]'(by omega)])).length = m + 1 := by
    simp only [List.length_append, hti, List.length_singleton, hlen_p]; omega
  by_cases ht : t < m + 1
  · rw [List.getElem?_take_of_lt ht]
    by_cases ht1 : t < i
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt ht1]
    · rw [List.getElem?_append_right (by omega), hti]
      by_cases ht2 : t = i
      · rw [ht2, Nat.sub_self, List.append_assoc, List.singleton_append, List.getElem?_cons_zero,
          ← hSi, List.getElem?_eq_getElem (by omega)]
      · by_cases ht3 : t < m
        · rw [List.append_assoc, List.singleton_append]
          have hsub_pos : t - i = (t - (i + 1)) + 1 := by omega
          rw [hsub_pos, List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
          simp only [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop]
          have hlt' : t - (i + 1) < m - (i + 1) := by omega
          simp only [hlt', ↓reduceIte, show i + 1 + (t - (i + 1)) = t by omega]
        · have htm : t = m := by omega
          rw [htm, List.append_assoc, List.singleton_append]
          have hsub_pos : m - i = (m - (i + 1)) + 1 := by omega
          rw [hsub_pos, List.getElem?_cons_succ, List.getElem?_append_right (by omega),
            hlen_p, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega)]
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by simp only [List.length_take, hS_len]; omega)]

/-- **Disproof of literal Observation 4.3 wording** (`o:pal-set`, `main.tex:394`):
the literal phrase "$a_j p_j a_i$ is a *palindromic* suffix of $S'$" is false whenever `j < i`
(so `a_j ≠ a_i`), because the first and last letters of `[a_j] ++ p ++ [a_i]` differ. -/
theorem obs_pal_set_literal_disproof {α : Type*} {a b : α} (hab : a ≠ b) (p : List α) :
    ¬ ([a] ++ p ++ [b]).Palindrome := by
  intro hpal
  rw [List.Palindrome.iff_getElem?] at hpal
  have hlen : ([a] ++ p ++ [b]).length = p.length + 2 := by
    simp only [List.length_append, List.length_singleton]; omega
  have h0 := hpal 0 (by omega)
  rw [hlen, show p.length + 2 - 1 - 0 = p.length + 1 by omega,
    List.append_assoc, List.singleton_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.getElem?_append_right le_rfl, Nat.sub_self] at h0
  exact hab (Option.some.inj h0)

/-- **Lexicographic minimality**: for every `u : List ℕ` pal-matching `w`, either
`lexMinPreimage w = u` or `lexMinPreimage w` is strictly lexicographically smaller than `u`
(`List.Lex (· < ·) (lexMinPreimage w) u`). -/
theorem lexMinPreimage_le_lex {α : Type*} [DecidableEq α] (w : List α) {u : List ℕ}
    (hpm : PalMatch w u) : lexMinPreimage w = u ∨ List.Lex (· < ·) (lexMinPreimage w) u := by
  by_cases heq : lexMinPreimage w = u
  · exact Or.inl heq
  · right
    have hS_len : (lexMinPreimage w).length = w.length := length_lexMinPreimage w
    have hu_len : u.length = w.length := hpm.length_eq.symm
    have hpm_Su : PalMatch (lexMinPreimage w) u := (palMatch_lexMinPreimage w).symm.trans hpm
    have hex_diff : ∃ i < w.length, (lexMinPreimage w)[i]? ≠ u[i]? := by
      by_contra hall
      push Not at hall
      apply heq
      apply List.ext_getElem?
      intro i
      by_cases hi : i < w.length
      · exact hall i hi
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    set m := Nat.find hex_diff
    have hm_spec : m < w.length ∧ (lexMinPreimage w)[m]? ≠ u[m]? := Nat.find_spec hex_diff
    have hm_lt : m < w.length := hm_spec.1
    have hpref_eq : ∀ i < m, (lexMinPreimage w)[i]? = u[i]? := by
      intro i hi
      by_contra hne
      exact Nat.find_min hex_diff hi ⟨by omega, hne⟩
    have hnd : ¬ IsPalDependent (lexMinPreimage w) m := by
      intro hdep
      obtain ⟨i, him, hpal_S, hSi⟩ := hdep.exists_earlier_eq (by omega)
      have hpal_u : (u.extract i (m + 1)).Palindrome :=
        (hpm_Su.extract_iff (by omega) (by omega)).mp hpal_S
      rw [List.palindrome_extract_iff (by omega)] at hpal_u
      have hui : u[i]? = u[m]? := by
        simpa only [show i + (m + 1) - 1 - i = m by omega] using hpal_u i le_rfl (by omega)
      exact hm_spec.2 (hSi.symm.trans ((hpref_eq i him).trans hui))
    have hSm_lt : (lexMinPreimage w)[m]'(by omega) < u[m]'(by omega) := by
      by_contra hge
      have hle : u[m]'(by omega) ≤ (lexMinPreimage w)[m]'(by omega) := Nat.le_of_not_lt hge
      have hne_val : (lexMinPreimage w)[m]'(by omega) ≠ u[m]'(by omega) := by
        intro hv
        exact hm_spec.2 (by rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by omega), hv])
      have hlt_val : u[m]'(by omega) < (lexMinPreimage w)[m]'(by omega) := by omega
      obtain ⟨p, hp_pal, ⟨pref, hp_eq⟩⟩ := lexMinPreimage_exists_pal_suffix w hm_lt hnd hlt_val
      have hlen_eq : pref.length + 1 + p.length + 1 = m + 1 := by
        have := congrArg List.length hp_eq
        simp only [List.length_append, List.length_singleton, List.length_take, hS_len] at this
        omega
      set i := pref.length
      have hi_lt : i < m := by omega
      have hSi : (lexMinPreimage w)[i]? = some (u[m]'(by omega)) := by
        have h1 := congrArg (fun l ↦ l[i]?) hp_eq
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_append_right le_rfl,
          Nat.sub_self, List.append_assoc, List.singleton_append, List.getElem?_cons_zero] at h1
        exact h1.symm
      have hmid_S : (lexMinPreimage w).extract (i + 1) m = p := by
        apply List.ext_getElem?
        intro t
        by_cases ht : t < p.length
        · simp only [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop]
          have hlt' : t < m - (i + 1) := by omega
          simp only [hlt', ↓reduceIte]
          have h1 := congrArg (fun l ↦ l[i + 1 + t]?) hp_eq
          rw [List.getElem?_take_of_lt (by omega),
            List.getElem?_append_right (by omega : i ≤ i + 1 + t),
            show i + 1 + t - i = t + 1 by omega, List.append_assoc, List.singleton_append,
            List.getElem?_cons_succ, List.getElem?_append_left ht] at h1
          exact h1.symm
        · rw [List.getElem?_eq_none (by
              simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, hS_len]
              omega),
            List.getElem?_eq_none (by omega)]
      have hmid_u : (u.extract (i + 1) m).Palindrome :=
        (hpm_Su.extract_iff (by omega) (by omega)).mp (hmid_S ▸ hp_pal)
      have hui : u[i]? = u[m]? := by
        rw [← hpref_eq i hi_lt, hSi, List.getElem?_eq_getElem (by omega)]
      have hpal_u : (u.extract i (m + 1)).Palindrome := by
        have hstep := (List.palindrome_extract_sub_one_add_one_iff (l := u) (a := i + 1) (b := m)
          (by omega) (by omega) (by omega)).mpr
          ⟨hmid_u, by simpa only [Nat.add_sub_cancel] using hui⟩
        simpa only [Nat.add_sub_cancel] using hstep
      have hpal_S : ((lexMinPreimage w).extract i (m + 1)).Palindrome :=
        (hpm_Su.extract_iff (by omega) (by omega)).mpr hpal_u
      exact hnd ((isPalDependent_iff_exists_pal_suffix (by omega)).mpr ⟨i, hi_lt, hpal_S⟩)
    have hlex : ∀ (l₁ l₂ : List ℕ) (k : ℕ) (h1 : k < l₁.length) (h2 : k < l₂.length),
        (∀ i < k, l₁[i]? = l₂[i]?) → l₁[k]'h1 < l₂[k]'h2 → List.Lex (· < ·) l₁ l₂ := by
      intro l₁ l₂ k
      induction k generalizing l₁ l₂ with
      | zero =>
        intro h1 h2 _ hlt
        cases l₁ with
        | nil => simp only [List.length_nil] at h1; omega
        | cons a as =>
          cases l₂ with
          | nil => simp only [List.length_nil] at h2; omega
          | cons b bs => exact List.Lex.rel hlt
      | succ k ih =>
        intro h1 h2 hpre hlt
        cases l₁ with
        | nil => simp only [List.length_nil] at h1; omega
        | cons a as =>
          cases l₂ with
          | nil => simp only [List.length_nil] at h2; omega
          | cons b bs =>
            have hab : a = b := Option.some.inj (hpre 0 (by omega))
            subst hab
            exact List.Lex.cons (ih as bs (by simp only [List.length_cons] at h1; omega)
              (by simp only [List.length_cons] at h2; omega)
              (fun i hi ↦ hpre (i + 1) (by omega)) hlt)
    exact hlex (lexMinPreimage w) u m (by omega) (by omega) hpref_eq hSm_lt

/-! ## Lemma 4.5 (`l:expo`): Exponential separation of minimal palindromic suffixes -/

/-- `p` is the shortest palindrome such that `[a] ++ p` is a suffix of `T`. -/
def IsMinPalBefore {α : Type*} (T : List α) (a : α) (p : List α) : Prop :=
  p.Palindrome ∧ ([a] ++ p <:+ T) ∧
    ∀ q : List α, q.Palindrome → ([a] ++ q <:+ T) → p.length ≤ q.length

theorem isMinPalBefore_iff {α : Type*} (T : List α) (a : α) (p : List α) :
    IsMinPalBefore T a p ↔
      p.Palindrome ∧ ([a] ++ p <:+ T) ∧
        ∀ q : List α, q.Palindrome → ([a] ++ q <:+ T) → p.length ≤ q.length :=
  Iff.rfl

/-- **Lemma 4.5** (`l:expo`, `main.tex:406-408`): if `p₁` is a shortest palindrome preceded by `a₁`
as a suffix of `T`, and `p₂` is any strictly longer palindromic suffix of `T`, then
`2 * p₁.length < p₂.length`. -/
theorem minimal_pal_suffix_doubling {α : Type*} {T p₁ p₂ : List α} {a₁ : α}
    (hmin₁ : IsMinPalBefore T a₁ p₁) (hp₂ : p₂.Palindrome) (hp₂_suf : p₂ <:+ T)
    (hlt : p₁.length < p₂.length) : 2 * p₁.length < p₂.length := by
  by_contra hle
  have hle' : p₂.length ≤ 2 * p₁.length := Nat.le_of_not_lt hle
  set d := p₂.length - p₁.length
  have hd_pos : 0 < d := by omega
  have h2d_le : 2 * d ≤ p₂.length := by omega
  obtain ⟨u₁, hu₁⟩ := hmin₁.2.1
  obtain ⟨u₂, hu₂⟩ := hp₂_suf
  have hp₁_suf_p₂ : p₁ <:+ p₂ := by
    refine ⟨p₂.take d, ?_⟩
    apply List.ext_getElem?
    intro t
    have hlen_T : T.length = u₂.length + p₂.length := by rw [← hu₂, List.length_append]
    have hlen_T1 : T.length = u₁.length + 1 + p₁.length := by
      rw [← hu₁]; simp only [List.length_append, List.length_singleton]; omega
    by_cases ht : t < p₂.length
    · by_cases ht_d : t < d
      · rw [List.getElem?_append_left (by rw [List.length_take_of_le (by omega)]; exact ht_d),
          List.getElem?_take_of_lt ht_d]
      · rw [List.getElem?_append_right (by rw [List.length_take_of_le (by omega)]; omega),
          List.length_take_of_le (by omega)]
        have h1 := congrArg (fun l ↦ l[u₂.length + t]?) hu₂
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
        have h2 := congrArg (fun l ↦ l[u₂.length + t]?) hu₁
        rw [List.singleton_append,
          List.getElem?_append_right (by omega : u₁.length ≤ u₂.length + t),
          show u₂.length + t - u₁.length = (t - d) + 1 by omega, List.getElem?_cons_succ] at h2
        exact h2.trans h1.symm
    · rw [List.getElem?_eq_none (by
        rw [List.length_append, List.length_take_of_le (by omega)]; omega),
        List.getElem?_eq_none (by omega)]
  have hper_d : IsPeriod p₂ d := (palindrome_suffix_iff_isPeriod hp₂ hp₁_suf_p₂).mp hmin₁.1
  have hper_2d : IsPeriod p₂ (2 * d) := hper_d.mul 2
  set p' := p₂.drop (2 * d)
  have hp'_len : p'.length = p₂.length - 2 * d := List.length_drop
  have hp'_pal : p'.Palindrome := (palindrome_drop_iff_isPeriod hp₂ h2d_le).mpr hper_2d
  have ha₁_at_d : p₂[d - 1]? = some a₁ := by
    have hlen_T : T.length = u₂.length + p₂.length := by rw [← hu₂, List.length_append]
    have hlen_T1 : T.length = u₁.length + 1 + p₁.length := by
      rw [← hu₁]; simp only [List.length_append, List.length_singleton]; omega
    have h1 := congrArg (fun l ↦ l[u₂.length + (d - 1)]?) hu₂
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h1
    have h2 := congrArg (fun l ↦ l[u₂.length + (d - 1)]?) hu₁
    rw [List.singleton_append, show u₂.length + (d - 1) = u₁.length by omega,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at h2
    rw [show u₂.length + (d - 1) = u₁.length by omega] at h1
    exact h1.trans h2.symm
  have ha₁_at_2d : p₂[2 * d - 1]? = some a₁ := by
    have hstep := (isPeriod_iff p₂ d).mp hper_d (d - 1) (by omega)
    rw [show d - 1 + d = 2 * d - 1 by omega] at hstep
    exact hstep.symm.trans ha₁_at_d
  have hp'_suf : [a₁] ++ p' <:+ T := by
    refine ⟨u₂ ++ p₂.take (2 * d - 1), ?_⟩
    rw [← hu₂, List.append_assoc]
    congr 1
    apply List.ext_getElem?
    intro t
    by_cases ht : t < p₂.length
    · by_cases ht1 : t < 2 * d - 1
      · rw [List.getElem?_append_left (by rw [List.length_take_of_le (by omega)]; exact ht1),
          List.getElem?_take_of_lt ht1]
      · rw [List.getElem?_append_right (by rw [List.length_take_of_le (by omega)]; omega),
          List.length_take_of_le (by omega)]
        by_cases ht2 : t = 2 * d - 1
        · subst ht2
          rw [Nat.sub_self, List.singleton_append, List.getElem?_cons_zero, ha₁_at_2d]
        · rw [List.singleton_append, show t - (2 * d - 1) = (t - 2 * d) + 1 by omega,
            List.getElem?_cons_succ, List.getElem?_drop, show 2 * d + (t - 2 * d) = t by omega]
    · rw [List.getElem?_eq_none (by
        simp only [List.length_append, List.length_take_of_le (by omega : 2 * d - 1 ≤ p₂.length),
          List.length_singleton, hp'_len]; omega),
        List.getElem?_eq_none (by omega)]
  have hle_min := hmin₁.2.2 p' hp'_pal hp'_suf
  omega

/-! ## Theorem 4.1 (`t:pal-struc`): Zimin word prefix and global minimal alphabet -/

private theorem zimin_step_of_pal_suffix_doubling {α : Type*} {k : ℕ} {z w : List α}
    (hk : 1 ≤ k) (hz : IsPalZiminWord k z) (hw : w.Palindrome) (hsuf : z <:+ w)
    (h2z : 2 * z.length < w.length) : IsPalZiminWord (k + 1) w := by
  set mid := w.extract z.length (w.length - z.length)
  have hmid_pal : mid.Palindrome := by
    have hw_ext : (w.extract 0 w.length).Palindrome := by
      have : w.extract 0 w.length = w := by
        simp only [List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, List.take_length]
      rwa [this]
    exact hw_ext.extract_of_le le_rfl (Nat.zero_le _) (by omega) (by omega)
  have hmid_pos : 0 < mid.length := by
    simp only [mid, List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hw_eq : w = z ++ mid ++ z := by
    obtain ⟨u, hu⟩ := hsuf
    have hu_len : u.length = w.length - z.length := by
      have := congrArg List.length hu; rw [List.length_append] at this; omega
    have hdrop : w.drop (w.length - z.length) = z := by
      rw [← hu_len, ← hu, List.drop_left]
    have htake : w.take z.length = z := by
      have hrev_w : w.reverse = w := List.Palindrome.iff_reverse_eq.mp hw
      have hrev_z : z.reverse = z := List.Palindrome.iff_reverse_eq.mp hz.palindrome
      have h1 : (w.take z.length).reverse = w.drop (w.length - z.length) := by
        conv_rhs => rw [← hrev_w]
        rw [List.drop_reverse, List.length_reverse, Nat.sub_sub_self (by omega)]
      rw [hdrop] at h1
      have h2 := congrArg List.reverse h1
      simpa only [List.reverse_reverse, hrev_z] using h2
    have hsplit1 : w = w.take (w.length - z.length) ++ w.drop (w.length - z.length) :=
      (List.take_append_drop _ w).symm
    have hsplit2 : w.take (w.length - z.length) = w.take z.length ++ mid := by
      apply List.ext_getElem?
      intro t
      by_cases ht : t < w.length - z.length
      · rw [List.getElem?_take_of_lt ht]
        by_cases ht1 : t < z.length
        · rw [List.getElem?_append_left (by rw [List.length_take_of_le (by omega)]; exact ht1),
            List.getElem?_take_of_lt ht1]
        · rw [List.getElem?_append_right (by rw [List.length_take_of_le (by omega)]; omega),
            List.length_take_of_le (by omega)]
          simp only [mid, List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop]
          have hlt' : t - z.length < w.length - z.length - z.length := by omega
          simp only [hlt', ↓reduceIte, show z.length + (t - z.length) = t by omega]
      · rw [List.getElem?_eq_none (by rw [List.length_take_of_le (by omega)]; omega),
          List.getElem?_eq_none (by
            simp only [List.length_append, List.length_take_of_le (by omega : z.length ≤ w.length),
              mid, List.extract_eq_take_drop, List.length_take, List.length_drop]; omega)]
    rw [hsplit1, hsplit2, htake, hdrop]
  rw [hw_eq]
  exact IsPalZiminWord.step hk hz hmid_pal hmid_pos

/-- Core Zimin-prefix lemma: at any palindromically independent index `m` of `S = lexMinPreimage w`
with `S[m] = c ≥ 2` (1-indexed character `i = c + 1 ≥ 3`), the prefix `S.take m` ends with
`[a] ++ z` for some letter `a < c` and a palindromic Zimin word `z` of order `c - 1`. -/
theorem lexMinPreimage_indep_preceded_by_zimin {α : Type*} [DecidableEq α] (w : List α)
    {m : ℕ} (hm : m < w.length) (hnd : ¬ IsPalDependent (lexMinPreimage w) m)
    {c : ℕ} (hc : 2 ≤ c)
    (hSm : (lexMinPreimage w)[m]'(by rw [length_lexMinPreimage]; exact hm) = c) :
    ∃ (a : ℕ) (z : List ℕ), a < c ∧ IsPalZiminWord (c - 1) z ∧
      [a] ++ z <:+ (lexMinPreimage w).take m := by
  classical
  set S := lexMinPreimage w
  set T := S.take m
  have hS_len : S.length = w.length := length_lexMinPreimage w
  have hT_len : T.length = m := by simp only [T, List.length_take, hS_len]; omega
  have hex_min : ∀ j < c, ∃ p : List ℕ, IsMinPalBefore T j p := by
    intro j hj
    have hex_any : ∃ l : ℕ, ∃ p : List ℕ, p.length = l ∧ p.Palindrome ∧ [j] ++ p <:+ T := by
      obtain ⟨p, hp_pal, hp_suf⟩ := lexMinPreimage_exists_pal_suffix w hm hnd (hSm.symm ▸ hj)
      refine ⟨p.length, p, rfl, hp_pal, ?_⟩
      obtain ⟨u, hu⟩ := hp_suf
      have htake_succ : S.take (m + 1) = T ++ [S[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [htake_succ, ← List.append_assoc, ← List.append_assoc] at hu
      exact ⟨u, by simpa only [List.append_assoc] using List.append_cancel_right hu⟩
    obtain ⟨p, hp_len, hp_pal, hp_suf⟩ := Nat.find_spec hex_any
    refine ⟨p, hp_pal, hp_suf, fun q hq_pal hq_suf ↦ ?_⟩
    rw [hp_len]
    exact Nat.find_min' hex_any ⟨q, rfl, hq_pal, hq_suf⟩
  choose pOf hpOf using hex_min
  let lenSet : Finset ℕ :=
    (Finset.range c).image (fun j ↦ if h : j < c then (pOf j h).length else 0)
  have hinj :
      Set.InjOn (fun j ↦ if h : j < c then (pOf j h).length else 0) (Finset.range c : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁ < c := Finset.mem_range.mp (Finset.mem_coe.mp hj₁)
    have h2 : j₂ < c := Finset.mem_range.mp (Finset.mem_coe.mp hj₂)
    simp only [h1, h2, ↓reduceDIte] at heq
    obtain ⟨u₁, hu₁⟩ := (hpOf j₁ h1).2.1
    obtain ⟨u₂, hu₂⟩ := (hpOf j₂ h2).2.1
    have hlen_u : u₁.length = u₂.length := by
      have hL1 := congrArg List.length hu₁
      have hL2 := congrArg List.length hu₂
      simp only [List.length_append, List.length_singleton] at hL1 hL2
      omega
    have hidx := congrArg (fun l ↦ l[u₁.length]?) (hu₁.trans hu₂.symm)
    rw [List.singleton_append, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero, hlen_u, List.singleton_append, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero] at hidx
    exact Option.some.inj hidx
  have hcard_len : lenSet.card = c := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  set sorted := lenSet.sort (· ≤ ·)
  have hsorted_len : sorted.length = c := by rw [Finset.length_sort, hcard_len]
  have hsorted_pair : sorted.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort lenSet (· ≤ ·)
    have hnd_s : sorted.Nodup := Finset.sort_nodup lenSet (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        fun h ↦ by
          have hfin : (⟨i, hi⟩ : Fin sorted.length) = ⟨j, hj⟩ :=
            (List.nodup_iff_injective_getElem.mp hnd_s) h
          have : i = j := congrArg Fin.val hfin
          omega)
  have hmem_sorted : ∀ t (ht : t < c),
      ∃ (j : ℕ) (hj : j < c), (pOf j hj).length = sorted[t]'(by omega) := by
    intro t ht
    have hmem : sorted[t]'(by omega) ∈ lenSet :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (l := sorted) (by omega))
    obtain ⟨j, hj_r, hj_eq⟩ := Finset.mem_image.mp hmem
    have hj : j < c := Finset.mem_range.mp hj_r
    simp only [hj, ↓reduceDIte] at hj_eq
    exact ⟨j, hj, hj_eq⟩
  have hind : ∀ t (ht₁ : 1 ≤ t) (ht₂ : t < c),
      ∃ (a : ℕ) (z : List ℕ), a < c ∧ z.length = sorted[t]'(by omega) ∧
        IsPalZiminWord t z ∧ [a] ++ z <:+ T := by
    intro t ht₁ ht₂
    induction t with
    | zero => omega
    | succ t ih =>
      obtain ⟨j, hj, hj_len⟩ := hmem_sorted (t + 1) ht₂
      have hpj := hpOf j hj
      cases t with
      | zero =>
        have hlt01 : sorted[0]'(by omega) < sorted[1]'(by omega) :=
          List.pairwise_iff_getElem.mp hsorted_pair 0 1 (by omega) (by omega) (by omega)
        simp only [Nat.zero_add] at hj_len
        refine ⟨j, pOf j hj, hj, hj_len,
          IsPalZiminWord.base hpj.1 (by rw [hj_len]; omega), hpj.2.1⟩
      | succ s =>
        have hih := ih (by omega) (by omega)
        obtain ⟨a_prev, z_prev, _, hz_len, hz_zimin, hz_suf⟩ := hih
        obtain ⟨j_prev, hj_prev, hj_prev_len⟩ := hmem_sorted (s + 1) (by omega)
        have hlt_prev : (pOf j_prev hj_prev).length < (pOf j hj).length := by
          rw [hj_prev_len, hj_len]
          exact List.pairwise_iff_getElem.mp hsorted_pair (s + 1) (s + 2)
            (by omega) (by omega) (by omega)
        have hpj_suf_T : pOf j hj <:+ T := by
          obtain ⟨u, hu⟩ := hpj.2.1
          exact ⟨u ++ [j], by simpa only [List.append_assoc] using hu⟩
        have hdouble : 2 * (pOf j_prev hj_prev).length < (pOf j hj).length :=
          minimal_pal_suffix_doubling (hpOf j_prev hj_prev) hpj.1 hpj_suf_T hlt_prev
        have hz_suf_T : z_prev <:+ T := by
          obtain ⟨u, hu⟩ := hz_suf
          exact ⟨u ++ [a_prev], by simpa only [List.append_assoc] using hu⟩
        have hz_suf_pj : z_prev <:+ pOf j hj := by
          obtain ⟨u₁, hu₁⟩ := hz_suf_T
          obtain ⟨u₂, hu₂⟩ := hpj_suf_T
          refine ⟨(pOf j hj).take ((pOf j hj).length - z_prev.length), ?_⟩
          apply List.ext_getElem?
          intro idx
          by_cases hidx : idx < (pOf j hj).length
          · by_cases h1 : idx < (pOf j hj).length - z_prev.length
            · rw [List.getElem?_append_left (by rw [List.length_take_of_le (by omega)]; exact h1),
                List.getElem?_take_of_lt h1]
            · rw [List.getElem?_append_right (by rw [List.length_take_of_le (by omega)]; omega),
                List.length_take_of_le (by omega)]
              have hlen1 := congrArg List.length hu₁
              have hlen2 := congrArg List.length hu₂
              rw [List.length_append] at hlen1 hlen2
              have hg1 := congrArg (fun l ↦ l[u₂.length + idx]?) hu₂
              rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hg1
              have hg2 := congrArg (fun l ↦ l[u₂.length + idx]?) hu₁
              rw [List.getElem?_append_right (by omega : u₁.length ≤ u₂.length + idx),
                show u₂.length + idx - u₁.length =
                  idx - ((pOf j hj).length - z_prev.length) by omega] at hg2
              exact hg2.trans hg1.symm
          · rw [List.getElem?_eq_none (by
              rw [List.length_append, List.length_take_of_le (by omega)]; omega),
              List.getElem?_eq_none (by omega)]
        refine ⟨j, pOf j hj, hj, hj_len,
          zimin_step_of_pal_suffix_doubling (by omega) hz_zimin hpj.1 hz_suf_pj (by omega),
          hpj.2.1⟩
  obtain ⟨a, z, ha, _, hz, hsuf⟩ := hind (c - 1) (by omega) (by omega)
  exact ⟨a, z, ha, hz, hsuf⟩

private theorem lexMinPreimage_toFinset_downward {α : Type*} [DecidableEq α] (w : List α)
    {c j : ℕ} (hc : c ∈ lexMinPreimage w) (hjc : j < c) : j ∈ lexMinPreimage w := by
  have hS_len : (lexMinPreimage w).length = w.length := length_lexMinPreimage w
  have hex : ∃ m < w.length, (lexMinPreimage w)[m]? = some c := by
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hc
    exact ⟨m, by omega, List.getElem?_eq_getElem hm⟩
  set m₀ := Nat.find hex
  have hm₀_spec := Nat.find_spec hex
  have hm₀_lt : m₀ < w.length := hm₀_spec.1
  have hSm₀ : (lexMinPreimage w)[m₀]'(by omega) = c := Option.some.inj
    ((List.getElem?_eq_getElem (by omega)).symm.trans hm₀_spec.2)
  have hnd : ¬ IsPalDependent (lexMinPreimage w) m₀ := by
    intro hdep
    obtain ⟨i, him, _, hSi⟩ := hdep.exists_earlier_eq (by omega)
    exact Nat.find_min hex him ⟨by omega, hSi.trans hm₀_spec.2⟩
  obtain ⟨p, _, ⟨u, hu⟩⟩ := lexMinPreimage_exists_pal_suffix w hm₀_lt hnd (hSm₀.symm ▸ hjc)
  have hj_mem_take : j ∈ (lexMinPreimage w).take (m₀ + 1) := by
    rw [← hu]
    simp only [List.mem_append, List.mem_singleton, true_or, or_true]
  exact List.mem_of_mem_take hj_mem_take

/-- **Theorem 4.1 part 3** (`t:pal-struc`, `main.tex:371`):
`lexMinPreimage w` attains the globally minimal alphabet size among all strings (over any
alphabet `β`) pal-matching `w`. -/
theorem lexMinPreimage_minimal_alphabet {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : List α) {u : List β} (hpm : PalMatch w u) :
    (lexMinPreimage w).toFinset.card ≤ u.toFinset.card := by
  have hS_len : (lexMinPreimage w).length = w.length := length_lexMinPreimage w
  have hpm_Su : PalMatch (lexMinPreimage w) u := (palMatch_lexMinPreimage w).symm.trans hpm
  set k := (lexMinPreimage w).toFinset.card
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · exact hk0 ▸ Nat.zero_le _
  have hk_mem : k - 1 ∈ lexMinPreimage w := by
    by_contra hnot
    have hsub : (lexMinPreimage w).toFinset ⊆ Finset.range (k - 1) := by
      intro c hc
      rw [Finset.mem_range]
      by_contra hge
      have hle : k - 1 ≤ c := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hnot (List.mem_toFinset.mp hc)
      · exact hnot (lexMinPreimage_toFinset_downward w (List.mem_toFinset.mp hc) hlt)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  have hex : ∃ m < w.length, (lexMinPreimage w)[m]? = some (k - 1) := by
    obtain ⟨m, hm, hval⟩ := List.getElem_of_mem hk_mem
    exact ⟨m, by omega, by rw [List.getElem?_eq_getElem hm, hval]⟩
  set m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_lt : m < w.length := hm_spec.1
  have hSm : (lexMinPreimage w)[m]'(by omega) = k - 1 := Option.some.inj
    ((List.getElem?_eq_getElem (by omega)).symm.trans hm_spec.2)
  have hnd : ¬ IsPalDependent (lexMinPreimage w) m := by
    intro hdep
    obtain ⟨i, him, _, hSi⟩ := hdep.exists_earlier_eq (by omega)
    exact Nat.find_min hex him ⟨by omega, hSi.trans hm_spec.2⟩
  refine card_ge_of_pal_clique hk_pos (by omega) hpm_Su hnd fun j hj ↦ ?_
  obtain ⟨p, hp_pal, ⟨pref, hp_eq⟩⟩ := lexMinPreimage_exists_pal_suffix w hm_lt hnd (hSm.symm ▸ hj)
  have hlen_eq : pref.length + 1 + p.length + 1 = m + 1 := by
    have := congrArg List.length hp_eq
    simp only [List.length_append, List.length_singleton, List.length_take, hS_len] at this
    omega
  refine ⟨pref.length, by omega, ?_, ?_⟩
  · have h1 := congrArg (fun l ↦ l[pref.length]?) hp_eq
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_append_right le_rfl,
      Nat.sub_self, List.append_assoc, List.singleton_append, List.getElem?_cons_zero] at h1
    exact h1.symm
  · have hmid : (lexMinPreimage w).extract (pref.length + 1) m = p := by
      apply List.ext_getElem?
      intro t
      by_cases ht : t < p.length
      · simp only [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop]
        have hlt' : t < m - (pref.length + 1) := by omega
        simp only [hlt', ↓reduceIte]
        have h1 := congrArg (fun l ↦ l[pref.length + 1 + t]?) hp_eq
        rw [List.getElem?_take_of_lt (by omega),
          List.getElem?_append_right (by omega : pref.length ≤ pref.length + 1 + t),
          show pref.length + 1 + t - pref.length = t + 1 by omega, List.append_assoc,
          List.singleton_append, List.getElem?_cons_succ, List.getElem?_append_left ht] at h1
        exact h1.symm
      · rw [List.getElem?_eq_none (by
          simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, hS_len]; omega),
          List.getElem?_eq_none (by omega)]
    rwa [hmid]

/-- **Theorem 4.1** (`t:pal-struc`, `main.tex:365-373`):
for `S = lexMinPreimage w` (using 0-indexed letters `0, 1, 2, …`, so 1-indexed character `i ≥ 3`
is `c = i - 1 ≥ 2` and `Z^P_{i-2} = Z^P_{c-1}`):
1. The first occurrence `m` of character `i ≥ 3` is preceded by an occurrence of `Z^P_{i-2}`.
2. Any occurrence `m` of character `i ≥ 3` is either palindromically dependent or preceded by
   `Z^P_{i-2}`.
3. `S` has globally minimal alphabet size among all pal-matching strings. -/
theorem pal_struc {α : Type*} [DecidableEq α] (w : List α) :
    let S := lexMinPreimage w
    (∀ i ≥ 3, ∀ m (hm : m < S.length),
      S[m] = i - 1 → (∀ m' < m, S[m']? ≠ some (i - 1)) →
        ∃ z : List ℕ, IsPalZiminWord (i - 2) z ∧ z <:+ S.take m) ∧
    (∀ i ≥ 3, ∀ m (hm : m < S.length),
      S[m] = i - 1 →
        (∃ m' < m, (S.extract m' (m + 1)).Palindrome ∧ S[m']? = S[m]?) ∨
        (∃ z : List ℕ, IsPalZiminWord (i - 2) z ∧ z <:+ S.take m)) ∧
    (∀ (β : Type*) [DecidableEq β] (u : List β),
      PalMatch w u → S.toFinset.card ≤ u.toFinset.card) := by
  dsimp only
  have hS_len : (lexMinPreimage w).length = w.length := length_lexMinPreimage w
  refine ⟨?_, ?_, fun β _ u hpm ↦ lexMinPreimage_minimal_alphabet w hpm⟩
  · intro i hi m hm hSm hfirst
    have hnd : ¬ IsPalDependent (lexMinPreimage w) m := by
      intro hdep
      obtain ⟨m', hm'm, _, heq⟩ := hdep.exists_earlier_eq hm
      exact hfirst m' hm'm (heq.trans (by rw [List.getElem?_eq_getElem hm, hSm]))
    obtain ⟨a, z, _, hz, ⟨u, hu⟩⟩ := lexMinPreimage_indep_preceded_by_zimin w
      (by omega : m < w.length) hnd (by omega : 2 ≤ i - 1) hSm
    have hord : i - 1 - 1 = i - 2 := by omega
    rw [hord] at hz
    exact ⟨z, hz, ⟨u ++ [a], by simpa only [List.append_assoc] using hu⟩⟩
  · intro i hi m hm hSm
    by_cases hdep : IsPalDependent (lexMinPreimage w) m
    · exact Or.inl (hdep.exists_earlier_eq hm)
    · right
      obtain ⟨a, z, _, hz, ⟨u, hu⟩⟩ := lexMinPreimage_indep_preceded_by_zimin w
        (by omega : m < w.length) hdep (by omega : 2 ≤ i - 1) hSm
      have hord : i - 1 - 1 = i - 2 := by omega
      rw [hord] at hz
      exact ⟨z, hz, ⟨u ++ [a], by simpa only [List.append_assoc] using hu⟩⟩

/-! ## Corollary 4.2 (Alphabet Size): Exact `IPF(k)` formula -/

/-- The minimal string length `IPF(k)` whose Manacher array requires at least `k` distinct
characters to reconstruct (Corollary 4.2, `main.tex:378-389`). -/
def ipf (k : ℕ) : ℕ :=
  if k = 1 then 1 else 2 ^ (k - 2) + 1

theorem ipf_eq (k : ℕ) : ipf k = if k = 1 then 1 else 2 ^ (k - 2) + 1 := by
  rw [ipf]

/-- **Corollary 4.2 (Lower bound)**: every string whose Manacher array requires at least `k ≥ 1`
distinct characters has length at least `ipf k`. -/
theorem ipf_le_length_of_minAlphabet_ge {α : Type*} {w : List α} {k : ℕ}
    (hk : 1 ≤ k) (hmin : ∀ u : List ℕ, PalMatch w u → k ≤ u.toFinset.card) :
    ipf k ≤ w.length := by
  classical
  have hk_S : k ≤ (lexMinPreimage w).toFinset.card :=
    hmin (lexMinPreimage w) (palMatch_lexMinPreimage w)
  have hS_len : (lexMinPreimage w).length = w.length := length_lexMinPreimage w
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [ipf, ↓reduceIte]
    have := (List.toFinset_card_le (lexMinPreimage w)).trans_eq hS_len
    omega
  · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
    · simp only [ipf, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      have := (List.toFinset_card_le (lexMinPreimage w)).trans_eq hS_len
      omega
    · simp only [ipf, show k ≠ 1 by omega, ↓reduceIte]
      have hmem : k - 1 ∈ lexMinPreimage w := by
        by_contra hnot
        have hsub : (lexMinPreimage w).toFinset ⊆ Finset.range (k - 1) := by
          intro c hc
          rw [Finset.mem_range]
          by_contra hge
          have hle : k - 1 ≤ c := Nat.le_of_not_lt hge
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact hnot (List.mem_toFinset.mp hc)
          · exact hnot (lexMinPreimage_toFinset_downward w (List.mem_toFinset.mp hc) hlt)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range] at hle
        omega
      have hex : ∃ m < w.length, (lexMinPreimage w)[m]? = some (k - 1) := by
        obtain ⟨m, hm, hval⟩ := List.getElem_of_mem hmem
        exact ⟨m, by omega, by rw [List.getElem?_eq_getElem hm, hval]⟩
      set m := Nat.find hex
      have hm_spec := Nat.find_spec hex
      have hm_lt : m < w.length := hm_spec.1
      have hSm : (lexMinPreimage w)[m]'(by omega) = k - 1 := Option.some.inj
        ((List.getElem?_eq_getElem (by omega)).symm.trans hm_spec.2)
      have hnd : ¬ IsPalDependent (lexMinPreimage w) m := by
        intro hdep
        obtain ⟨i, him, _, hSi⟩ := hdep.exists_earlier_eq (by omega)
        exact Nat.find_min hex him ⟨by omega, hSi.trans hm_spec.2⟩
      obtain ⟨a, z, _, hz, ⟨u, hu⟩⟩ := lexMinPreimage_indep_preceded_by_zimin w hm_lt hnd
        (by omega : 2 ≤ k - 1) hSm
      have hz_len := hz.length_ge
      have hu_len := congrArg List.length hu
      simp only [List.length_append, List.length_singleton, List.length_take, hS_len] at hu_len
      have hpow : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
      have hord : k - 1 - 1 = k - 2 := by omega
      rw [hord] at hz_len
      omega

/-- Canonical Zimin word `z_t` over `{1, …, t}` of length `2 ^ t - 1`: `z_1 = [1]`,
`z_{t+1} = z_t ++ [t + 1] ++ z_t`. -/
def ziminCanonical : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | t + 2 => ziminCanonical (t + 1) ++ [t + 2] ++ ziminCanonical (t + 1)

private theorem length_ziminCanonical (t : ℕ) : (ziminCanonical t).length = 2 ^ t - 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    cases t with
    | zero => decide
    | succ s =>
      simp only [ziminCanonical, List.length_append, List.length_singleton, ih]
      have hpow : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega

private theorem palindrome_ziminCanonical (t : ℕ) : (ziminCanonical t).Palindrome := by
  induction t with
  | zero => exact List.Palindrome.nil
  | succ t ih =>
    cases t with
    | zero => exact List.Palindrome.singleton 1
    | succ s =>
      rw [ziminCanonical, List.Palindrome.iff_reverse_eq]
      rw [List.Palindrome.iff_reverse_eq] at ih
      simp only [List.reverse_append, List.reverse_singleton, List.append_assoc, ih]

private theorem mem_ziminCanonical_le {t c : ℕ} (hc : c ∈ ziminCanonical t) : 1 ≤ c ∧ c ≤ t := by
  induction t with
  | zero => simp only [ziminCanonical, List.not_mem_nil] at hc
  | succ t ih =>
    cases t with
    | zero =>
      simp only [ziminCanonical, List.mem_singleton] at hc
      omega
    | succ s =>
      simp only [ziminCanonical, List.mem_append, List.mem_singleton] at hc
      rcases hc with (h | rfl) | h
      · have := ih h; omega
      · omega
      · have := ih h; omega

private theorem ziminCanonical_suffix_preceded (t : ℕ) (ht : 1 ≤ t) :
    ∀ j, 1 ≤ j → j ≤ t → ∃ p : List ℕ, p.Palindrome ∧ [j] ++ p <:+ ziminCanonical t := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      intro j hj1 hj2
      have hj : j = 1 := by omega
      subst hj
      exact ⟨[], List.Palindrome.nil, ⟨[], rfl⟩⟩
    | succ s =>
      intro j hj1 hj2
      rcases eq_or_lt_of_le hj2 with rfl | hlt
      · refine ⟨ziminCanonical (s + 1), palindrome_ziminCanonical (s + 1),
          ⟨ziminCanonical (s + 1), ?_⟩⟩
        simp only [ziminCanonical, List.append_assoc]
      · obtain ⟨p, hp_pal, ⟨u, hu⟩⟩ := ih (by omega) j hj1 (by omega)
        refine ⟨p, hp_pal, ⟨ziminCanonical (s + 1) ++ [s + 2] ++ u, ?_⟩⟩
        simp only [ziminCanonical, List.append_assoc]
        rw [← hu, List.append_assoc]

/-- Explicit extremal string of length `ipf k` whose Manacher array requires at least `k` distinct
characters (Corollary 4.2 tightness, `main.tex:378-389`). -/
def ipfWord (k : ℕ) : List ℕ :=
  if k = 0 then []
  else if k = 1 then [0]
  else if k = 2 then [0, 1]
  else [0] ++ ziminCanonical (k - 2) ++ [k - 1]

theorem length_ipfWord {k : ℕ} (hk : 1 ≤ k) : (ipfWord k).length = ipf k := by
  simp only [ipfWord, ipf]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · decide
  · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
    · decide
    · simp only [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, ↓reduceIte,
        List.length_append, List.length_singleton, length_ziminCanonical]
      have hpow : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
      omega

/-- **Corollary 4.2 (Tightness / Upper bound)**: for every `k ≥ 1`, there exists a string of
length exactly `ipf k` (namely `ipfWord k`) such that every pal-matching string over any alphabet
`β` contains at least `k` distinct characters. -/
theorem exists_word_length_ipf_minAlphabet {k : ℕ} (hk : 1 ≤ k) :
    ∃ w : List ℕ, w.length = ipf k ∧
      ∀ (β : Type*) [DecidableEq β] (u : List β), PalMatch w u → k ≤ u.toFinset.card := by
  refine ⟨ipfWord k, length_ipfWord hk, fun β _ u hpm ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hu_len : u.length = 1 := hpm.length_eq.symm
    have hne : u.toFinset.Nonempty := by
      cases u with
      | nil => simp only [List.length_nil] at hu_len; omega
      | cons a _ => exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩
    exact Finset.one_le_card.mpr hne
  · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
    · have hu_len : u.length = 2 := hpm.length_eq.symm
      cases u with
      | nil => simp only [List.length_nil] at hu_len; omega
      | cons a rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at hu_len; omega
        | cons b rest' =>
          cases rest' with
          | cons _ _ => simp only [List.length_cons] at hu_len; omega
          | nil =>
            have hne : a ≠ b := by
              intro rfl
              have hpal : ([a, a].extract 0 2).Palindrome := by
                have : [a, a].extract 0 2 = [a, a] := rfl
                rw [this, List.Palindrome.iff_reverse_eq]; rfl
              have hpal0 : ((ipfWord 2).extract 0 2).Palindrome :=
                (hpm.extract_iff (by omega) (by decide)).mpr hpal
              rw [List.Palindrome.iff_reverse_eq] at hpal0
              exact absurd hpal0 (by decide)
            have hcard : ({a, b} : Finset β).card = 2 := Finset.card_pair hne
            have hsub : ({a, b} : Finset β) ⊆ [a, b].toFinset := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [List.mem_toFinset]
              rcases hx with rfl | rfl <;> simp
            exact hcard ▸ Finset.card_le_card hsub
    · set w := ipfWord k
      have hw_eq : w = [0] ++ ziminCanonical (k - 2) ++ [k - 1] := by
        simp only [w, ipfWord, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
          ↓reduceIte]
      have hpow : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
      have hw_len : w.length = 2 ^ (k - 2) + 1 := by
        have := length_ipfWord hk
        simp only [ipf, show k ≠ 1 by omega, ↓reduceIte] at this
        exact this
      set m := w.length - 1
      have hm_eq : m = 2 ^ (k - 2) := by omega
      have hm_lt : m < w.length := by omega
      have hpref_len : ([0] ++ ziminCanonical (k - 2)).length = m := by
        simp only [List.length_append, List.length_singleton, length_ziminCanonical]; omega
      have hT_eq : w.take m = [0] ++ ziminCanonical (k - 2) := by
        rw [hw_eq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hwm : w[m]? = some (k - 1) := by
        rw [hw_eq, List.getElem?_append_right (by omega), hpref_len, Nat.sub_self]; rfl
      have hnd_w : ¬ IsPalDependent w m := by
        intro hdep
        obtain ⟨i, him, _, hwi⟩ := hdep.exists_earlier_eq hm_lt
        have hmem_T : k - 1 ∈ w.take m := by
          have : (w.take m)[i]? = some (k - 1) := by
            rw [List.getElem?_take_of_lt him, hwi, hwm]
          exact List.mem_of_getElem? this
        rw [hT_eq] at hmem_T
        simp only [List.mem_append, List.mem_singleton] at hmem_T
        rcases hmem_T with h0 | hz
        · omega
        · have := (mem_ziminCanonical_le hz).2; omega
      refine card_ge_of_pal_clique (by omega) hm_lt hpm hnd_w fun j hj ↦ ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · refine ⟨0, by omega, ?_, ?_⟩
        · rw [hw_eq, List.append_assoc, List.singleton_append, List.getElem?_cons_zero]
        · have hext : w.extract 1 m = ziminCanonical (k - 2) := by
            rw [← take_extract_eq w (k := m) le_rfl, hT_eq]
            simp only [List.extract_eq_take_drop, List.singleton_append, List.drop_succ_cons,
              List.drop_zero]
            exact List.take_of_length_le (by rw [length_ziminCanonical]; omega)
          rw [hext]
          exact palindrome_ziminCanonical (k - 2)
      · obtain ⟨p, hp_pal, ⟨u₀, hu₀⟩⟩ := ziminCanonical_suffix_preceded (k - 2) (by omega)
          j hj_pos (by omega)
        have hT_split : w.take m = ([0] ++ u₀) ++ ([j] ++ p) := by
          rw [hT_eq, ← hu₀, List.append_assoc]
        have hlen_split : ([0] ++ u₀).length + 1 + p.length = m := by
          have hlen_eq := congrArg List.length hT_split
          simp only [List.length_take, List.length_append, List.length_singleton] at hlen_eq ⊢
          omega
        set i := ([0] ++ u₀).length
        refine ⟨i, by omega, ?_, ?_⟩
        · have h1 := congrArg (fun l ↦ l[i]?) hT_split
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_append_right le_rfl,
            Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at h1
          exact h1
        · have hmid : w.extract (i + 1) m = p := by
            rw [← take_extract_eq w (k := m) le_rfl, hT_split]
            apply List.ext_getElem?
            intro t
            by_cases ht : t < p.length
            · simp only [List.extract_eq_take_drop, List.getElem?_take, List.getElem?_drop]
              have hlt' : t < m - (i + 1) := by omega
              simp only [hlt', ↓reduceIte]
              rw [List.getElem?_append_right (by omega : i ≤ i + 1 + t),
                show i + 1 + t - i = t + 1 by omega, List.singleton_append,
                List.getElem?_cons_succ]
            · rw [List.getElem?_eq_none (by
                simp only [List.extract_eq_take_drop, List.length_take, List.length_drop,
                  List.length_append, List.length_singleton]; omega),
                List.getElem?_eq_none (by omega)]
          rwa [hmid]

/-! ## Lemma 3.2 (`l:logalpha`) and Corollary 3.3 (`O(n log log n)` encoding) -/

/-- Every letter appearing in `lexMinPreimage w` is strictly bounded by `Nat.log 2 w.length + 2`. -/
theorem lexMinPreimage_mem_lt_log_add_two {α : Type*} [DecidableEq α] (w : List α)
    {c : ℕ} (hc : c ∈ lexMinPreimage w) : c < Nat.log 2 w.length + 2 := by
  have hk_card : c + 1 ≤ (lexMinPreimage w).toFinset.card := by
    have hsub : Finset.range (c + 1) ⊆ (lexMinPreimage w).toFinset := by
      intro j hj
      rw [List.mem_toFinset]
      have hle : j ≤ c := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hc
      · exact lexMinPreimage_toFinset_downward w hc hlt
    have := Finset.card_le_card hsub
    rwa [Finset.card_range] at this
  have hipf : ipf (c + 1) ≤ w.length :=
    ipf_le_length_of_minAlphabet_ge (by omega) fun u hpm ↦
      hk_card.trans (lexMinPreimage_minimal_alphabet w hpm)
  by_cases hc0 : c = 0
  · omega
  · by_cases hc1 : c = 1
    · omega
    · simp only [ipf, show c + 1 ≠ 1 by omega, ↓reduceIte] at hipf
      rw [show c + 1 - 2 = c - 1 by omega] at hipf
      have hpow_le : 2 ^ (c - 1) ≤ w.length := by omega
      have hlog : c - 1 ≤ Nat.log 2 w.length :=
        Nat.le_log_of_pow_le Nat.one_lt_two hpow_le
      omega

/-- **Lemma 3.2** (`l:logalpha`, `main.tex:272-274`, Tomohiro I et al. 2010 Proposition 2):
for any string `w` of length `n`, there exists a pal-matching string `u` over an alphabet of size
at most `Nat.log 2 n + 2` (`O(log n)`). -/
theorem exists_palMatch_alphabet_le_log {α : Type*} (w : List α) :
    ∃ u : List ℕ, PalMatch w u ∧ u.toFinset.card ≤ Nat.log 2 w.length + 2 := by
  classical
  refine ⟨lexMinPreimage w, palMatch_lexMinPreimage w, ?_⟩
  have hsub : (lexMinPreimage w).toFinset ⊆ Finset.range (Nat.log 2 w.length + 2) := by
    intro c hc
    exact Finset.mem_range.mpr (lexMinPreimage_mem_lt_log_add_two w (List.mem_toFinset.mp hc))
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

/-- Fixed-width character bitstring encoding of a string `w` via its logarithmic-alphabet preimage
`lexMinPreimage w`, using `Nat.clog 2 (Nat.log 2 w.length + 2)` bits per character (Corollary 3.3,
`main.tex:278-280`). -/
def encodeViaLogAlphabet {α : Type*} [DecidableEq α] (w : List α) : List Bool :=
  let K := Nat.log 2 w.length + 2
  (lexMinPreimage w).flatMap fun c ↦
    if h : c < K then finIdxBits K ⟨c, h⟩ else List.replicate (Nat.clog 2 K) false

/-- Decode the fixed-width bitstring back to the preimage string. -/
def decodeViaLogAlphabetWords (n : ℕ) (bits : List Bool) : List ℕ :=
  let K := Nat.log 2 n + 2
  let width := Nat.clog 2 K
  (List.range n).map fun i ↦
    ((bits.drop (i * width)).take width).foldr Nat.bit 0

/-- Decode the Manacher array from the `O(n log log n)`-bit encoding. -/
def decodeViaLogAlphabet (n : ℕ) (bits : List Bool) : Array ℕ :=
  manacher (decodeViaLogAlphabetWords n bits).toArray

private theorem flatMap_finIdxBits_slice {K : ℕ} (l : List ℕ) (hl : ∀ c ∈ l, c < K)
    {i : ℕ} (hi : i < l.length) :
    ((l.flatMap fun c ↦ if h : c < K then finIdxBits K ⟨c, h⟩
        else List.replicate (Nat.clog 2 K) false).drop (i * Nat.clog 2 K)).take (Nat.clog 2 K) =
      finIdxBits K ⟨l[i]'hi, hl _ (List.getElem_mem hi)⟩ := by
  induction l generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons a as ih =>
    have ha : a < K := hl a List.mem_cons_self
    have has : ∀ c ∈ as, c < K := fun c hc ↦ hl c (List.mem_cons_of_mem a hc)
    simp only [List.flatMap_cons, ha, ↓reduceDIte]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
      rw [← length_finIdxBits K ⟨a, ha⟩, List.take_left]
    | succ i =>
      have hlen_a : (finIdxBits K ⟨a, ha⟩).length = Nat.clog 2 K := length_finIdxBits K ⟨a, ha⟩
      have hdrop :
          (finIdxBits K ⟨a, ha⟩ ++
            as.flatMap (fun c ↦ if h : c < K then finIdxBits K ⟨c, h⟩
              else List.replicate (Nat.clog 2 K) false)).drop (Nat.clog 2 K) =
          as.flatMap (fun c ↦ if h : c < K then finIdxBits K ⟨c, h⟩
            else List.replicate (Nat.clog 2 K) false) := by
        rw [← hlen_a, List.drop_left]
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, hdrop]
      have hi' : i < as.length := by simp only [List.length_cons] at hi; omega
      exact ih has hi'

/-- **Corollary 3.3 (Correctness)**: `decodeViaLogAlphabet` recovers the exact Manacher array
`manacher w.toArray`. -/
theorem decodeViaLogAlphabet_encodeViaLogAlphabet {α : Type*} [DecidableEq α] (w : List α) :
    decodeViaLogAlphabet w.length (encodeViaLogAlphabet w) = manacher w.toArray := by
  have hwords : decodeViaLogAlphabetWords w.length (encodeViaLogAlphabet w) = lexMinPreimage w := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < w.length
    · simp only [decodeViaLogAlphabetWords, encodeViaLogAlphabet, List.getElem?_map,
        List.getElem?_range hi, Option.map_some]
      have hlen_S : (lexMinPreimage w).length = w.length := length_lexMinPreimage w
      have hbound : ∀ c ∈ lexMinPreimage w, c < Nat.log 2 w.length + 2 :=
        fun _ hc ↦ lexMinPreimage_mem_lt_log_add_two w hc
      rw [flatMap_finIdxBits_slice (lexMinPreimage w) hbound (by omega)]
      have hfold : (finIdxBits (Nat.log 2 w.length + 2)
          ⟨(lexMinPreimage w)[i]'(by omega), hbound _ (List.getElem_mem (by omega))⟩).foldr
          Nat.bit 0 = (lexMinPreimage w)[i]'(by omega) := by
        have hlt : (lexMinPreimage w)[i]'(by omega) <
            2 ^ Nat.clog 2 (Nat.log 2 w.length + 2) :=
          lt_of_lt_of_le (hbound _ (List.getElem_mem (by omega)))
            (Nat.le_pow_clog Nat.one_lt_two _)
        simpa only [finIdxBits, lowBits] using Nat.foldr_bit_testBit (Nat.size_le.mpr hlt)
      rw [hfold, List.getElem?_eq_getElem (by omega)]
    · have hlen_S : (lexMinPreimage w).length = w.length := length_lexMinPreimage w
      rw [List.getElem?_eq_none (by
            simp only [decodeViaLogAlphabetWords, List.length_map, List.length_range]
            omega),
        List.getElem?_eq_none (by omega)]
  rw [decodeViaLogAlphabet, hwords]
  exact ((palMatch_iff_manacher_eq w.toArray (lexMinPreimage w).toArray).mp
    (by simpa only [List.toList_toArray] using palMatch_lexMinPreimage w)).symm

/-- **Corollary 3.3 (Bit length)**: `encodeViaLogAlphabet w` uses exactly
`w.length * Nat.clog 2 (Nat.log 2 w.length + 2)` bits (`O(n log log n)` bits, matching
`main.tex:278-282`). -/
theorem length_encodeViaLogAlphabet {α : Type*} [DecidableEq α] (w : List α) :
    (encodeViaLogAlphabet w).length = w.length * Nat.clog 2 (Nat.log 2 w.length + 2) := by
  simp only [encodeViaLogAlphabet]
  have hlen_each : ∀ c ∈ lexMinPreimage w,
      (if h : c < Nat.log 2 w.length + 2 then finIdxBits (Nat.log 2 w.length + 2) ⟨c, h⟩
        else List.replicate (Nat.clog 2 (Nat.log 2 w.length + 2)) false).length =
        Nat.clog 2 (Nat.log 2 w.length + 2) := by
    intro c _
    split_ifs with h
    · exact length_finIdxBits _ _
    · exact List.length_replicate
  have haux : ∀ (l : List ℕ) (f : ℕ → List Bool) (W : ℕ),
      (∀ x ∈ l, (f x).length = W) → (l.flatMap f).length = l.length * W := by
    intro l f W hW
    induction l with
    | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      rw [hW a List.mem_cons_self, ih (fun x hx ↦ hW x (List.mem_cons_of_mem a hx)), Nat.add_comm]
  rw [haux _ _ _ hlen_each, length_lexMinPreimage]

/-- Small-`n` witness for Corollary 3.3 (`main.tex:279`): at `n = 2`, there are 2 distinct Manacher
arrays (`#[0, 0]` vs `#[0, 1]`), so no 0-bit lossless encoding exists, whereas the un-asymptotic
expression `2 * Nat.log 2 (Nat.log 2 2) = 0` (confirming the `O(log log n)` phrasing at
`main.tex:282`). -/
theorem corollary_loglog_small_n_witness :
    manacher (#[0, 0] : Array (Fin 2)) ≠ manacher (#[0, 1] : Array (Fin 2)) ∧
      2 * Nat.log 2 (Nat.log 2 2) = 0 := by
  refine ⟨fun h ↦ ?_, by decide⟩
  have hpm := (palMatch_iff_manacher_eq (#[0, 0] : Array (Fin 2)) (#[0, 1] : Array (Fin 2))).mpr h
  have hpal : (([0, 0] : List (Fin 2)).extract 0 2).Palindrome := by
    rw [List.Palindrome.iff_reverse_eq]; decide
  have hpal' : (([0, 1] : List (Fin 2)).extract 0 2).Palindrome :=
    (hpm.extract_iff (by omega) (by decide)).mp hpal
  rw [List.Palindrome.iff_reverse_eq] at hpal'
  exact absurd hpal' (by decide)

end Papers.arxiv_2410_09984
