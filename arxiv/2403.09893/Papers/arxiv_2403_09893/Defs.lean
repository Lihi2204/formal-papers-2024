module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.LempelZiv.LZ77
public import Mathlib.Data.List.Basic

import Mathlib.Data.List.Infix

/-!
# Core Definitions for BAT-LZ Parsing (`arXiv:2403.09893`)

This module formalizes the foundational definitions and properties of leftward parses, Lempel–Ziv
(LZ) parses, referencing chain lengths, Bounded Access Time Lempel–Ziv (BAT-LZ) parses, and greedy
BAT-LZ parses from Sections 2–4 of Zsuzsanna Lipták, Francesco Masillo, and Gonzalo Navarro,
*"BAT-LZ Out of Hell"* (`arXiv:2403.09893`).

Strings `T : List α` are 0-indexed in Lean (`0 ≤ i < T.length`), corresponding to 1-indexed
`T[1..n]` in the source paper via `T_paper[k] = T[k - 1]`.

## Main definitions

* `HasUniqueSentinel`: the final symbol of `T` does not occur at any earlier index (§2).
* `Phrase`: a leftward parse phrase `(source, copyLen, char)` encoding `T[i..i+ℓ]` (§3).
* `IsLeftwardParse`: leftward parse of `T` (Definition 1, `main.tex:259–266`).
* `chainLengths`: referencing chain lengths `C[0..n-1]` (Definition 2,
  `main.tex:348–351`), handling both non-overlapping and overlapping sources.
* `extractChar`: random-access extraction along referencing chains (§1, §3).
* `IsBATLZParse`, `IsValidPrefix`, `IsGreedyBATLZParse`, `IsLZParse`: BAT-LZ, valid prefix, greedy
  BAT-LZ, and LZ parses (Definition 1 & Definition 3, `main.tex:259–266`, `main.tex:375–380`).

## Main results

* `overlap_periodicity`: overlapping source-target copy implies periodicity `T[i+l] = T[s+l%(i-s)]`
  (`main.tex:343–347`).
* `getElem_chainLengths_explicit`, `getElem_chainLengths_nonoverlap`,
  `getElem_chainLengths_overlap_head`, `getElem_chainLengths_overlap_tail`,
  `getElem_chainLengths_copy`: exact pointwise laws matching Definition 2.
* `extractChar_eq_some`: random access to any position `pos < T.length` returns `T[pos]` in
  exactly `C[pos]` pointer dereferences (`≤ c` in any BAT-LZ parse).
* `isHistory_parseSubstrings_of_nonOverlapping`, `lz77_complexity_le_of_nonOverlapping`: bridge to
  `Cslib.Algorithms.Lean.LempelZiv.LZ77` (`IsHistory` and `complexity`).
* `length_lzParse_le`: optimality of LZ parsing among all leftward parses (including overlapping
  sources, `main.tex:281–284`).
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.Algorithms.Lean.LempelZiv

variable {α : Type*}

/-! ## Sentinel strings and phrases -/

/-- A text `T` has a unique end-of-string marker (`$`) if it is nonempty and its last character
does not occur at any earlier position (§2, `main.tex:213–214`). -/
structure HasUniqueSentinel (T : List α) : Prop where
  /-- The text is nonempty. -/
  ne_nil : T ≠ []
  /-- Every earlier position differs from the final sentinel character. -/
  unique_last : ∀ i (hi : i + 1 < T.length),
    T[i]'(by omega) ≠ T[T.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil ne_nil) Nat.one_pos)

/-- A phrase `(s, ℓ, a)` in a leftward parse (§3, `main.tex:278–279`). Starting at position `i`,
it represents the substring `T[i..i+ℓ]` of length `ℓ + 1`: `ℓ` symbols copied from source
`T[s..s+ℓ-1]` (with `s < i` when `ℓ > 0`) followed by the explicit character `a = T[i+ℓ]`. -/
@[ext]
structure Phrase (α : Type*) where
  /-- Starting index `s < i` of the source substring (unused when `copyLen = 0`). -/
  source : ℕ
  /-- Number `ℓ` of symbols copied from `source`. -/
  copyLen : ℕ
  /-- Explicit trailing character `T[i + ℓ]`. -/
  char : α
  deriving DecidableEq, Repr

/-- Total length `ℓ + 1` of a phrase `T[i..i+ℓ]`. -/
@[expose] def Phrase.len (p : Phrase α) : ℕ := p.copyLen + 1

/-- Semantic expansion of `Phrase.len`. -/
theorem Phrase.len_eq_copyLen_add_one (p : Phrase α) : p.len = p.copyLen + 1 := rfl

@[simp] theorem Phrase.len_pos (p : Phrase α) : 0 < p.len := Nat.succ_pos _

/-- Total length spanned by a list of phrases. -/
@[expose] def totalLen (ps : List (Phrase α)) : ℕ := (ps.map Phrase.len).sum

@[simp] theorem totalLen_nil : totalLen ([] : List (Phrase α)) = 0 := rfl

@[simp] theorem totalLen_cons (p : Phrase α) (ps : List (Phrase α)) :
    totalLen (p :: ps) = p.len + totalLen ps := rfl

theorem totalLen_append (ps₁ ps₂ : List (Phrase α)) :
    totalLen (ps₁ ++ ps₂) = totalLen ps₁ + totalLen ps₂ := by
  simp only [totalLen, List.map_append, List.sum_append]

/-- Starting text position `i` of the `k`-th phrase in `ps` (0-indexed). -/
@[expose] def phraseStart (ps : List (Phrase α)) (k : ℕ) : ℕ := totalLen (ps.take k)

/-- Semantic expansion of `phraseStart` as the total length of the first `k` phrases. -/
theorem phraseStart_eq_totalLen_take (ps : List (Phrase α)) (k : ℕ) :
    phraseStart ps k = totalLen (ps.take k) := rfl

@[simp] theorem phraseStart_zero (ps : List (Phrase α)) : phraseStart ps 0 = 0 := rfl

/-- Starting position of phrase `k + 1` in `p :: ps` shifts by `p.len`. -/
theorem phraseStart_cons_succ (p : Phrase α) (ps : List (Phrase α)) (k : ℕ) :
    phraseStart (p :: ps) (k + 1) = p.len + phraseStart ps k := rfl

theorem phraseStart_succ (ps : List (Phrase α)) {k : ℕ} (hk : k < ps.length) :
    phraseStart ps (k + 1) = phraseStart ps k + ps[k].len := by
  simp only [phraseStart, List.take_succ_eq_append_getElem hk, totalLen_append, totalLen_cons,
    totalLen_nil, Nat.add_zero]

theorem phraseStart_le_totalLen (ps : List (Phrase α)) (k : ℕ) :
    phraseStart ps k ≤ totalLen ps := by
  have h := congrArg totalLen (List.take_append_drop k ps)
  rw [totalLen_append] at h
  simp only [phraseStart]; omega

theorem phraseStart_add_len_le_totalLen (ps : List (Phrase α)) {k : ℕ} (hk : k < ps.length) :
    phraseStart ps k + ps[k].len ≤ totalLen ps := by
  rw [← phraseStart_succ ps hk]
  exact phraseStart_le_totalLen ps (k + 1)

theorem phraseStart_mono (ps : List (Phrase α)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    phraseStart ps k₁ ≤ phraseStart ps k₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hm : m < ps.length
    · rw [phraseStart_succ ps hm]; omega
    · simp only [phraseStart, List.take_of_length_le (by omega : ps.length ≤ m + 1),
        List.take_of_length_le (by omega : ps.length ≤ m)] at ih ⊢
      exact ih

/-- A single phrase `p` is valid as a leftward phrase of `T` starting at position `i`. -/
structure IsLeftwardPhraseAt (T : List α) (i : ℕ) (p : Phrase α) : Prop where
  /-- The phrase lies within `T`. -/
  end_le : i + p.len ≤ T.length
  /-- The explicit trailing character equals `T[i + p.copyLen]`. -/
  char_eq : T[i + p.copyLen]? = some p.char
  /-- Whenever `p.copyLen > 0`, the source starts strictly before `i` and matches `T[i..i+ℓ-1]`. -/
  source_lt : 0 < p.copyLen → p.source < i
  /-- Copied symbols match the source starting at `p.source`. -/
  match_copy : ∀ l < p.copyLen, T[i + l]? = T[p.source + l]?

/-- **Definition 1 (Leftward parse, `main.tex:259–266`).** A sequence of phrases `ps` is a
leftward parse of `T` if the phrases partition `T` and each phrase's copied prefix `T[i..i+ℓ-1]`
occurs starting at `p.source < i` in `T`. -/
structure IsLeftwardParse (T : List α) (ps : List (Phrase α)) : Prop where
  /-- The phrase lengths sum to `T.length`. -/
  totalLen_eq : totalLen ps = T.length
  /-- Every phrase is a valid leftward phrase at its starting position. -/
  phrase_valid : ∀ (k : ℕ) (hk : k < ps.length), IsLeftwardPhraseAt T (phraseStart ps k) ps[k]

/-- A leftward parse is *non-overlapping* if every phrase's source ends at or before its start. -/
@[expose] def IsNonOverlapping (ps : List (Phrase α)) : Prop :=
  ∀ (k : ℕ) (hk : k < ps.length),
    0 < ps[k].copyLen → ps[k].source + ps[k].copyLen ≤ phraseStart ps k

/-- The sequence of substrings `T[i..i+ℓ]` corresponding to the phrases of `ps`. -/
@[expose] def parseSubstrings (T : List α) (ps : List (Phrase α)) : List (List α) :=
  go 0 ps
where
  /-- Helper tracking the current starting offset `i`. -/
  go (i : ℕ) : List (Phrase α) → List (List α)
    | [] => []
    | p :: rest => (T.drop i).take p.len :: go (i + p.len) rest

private theorem length_parseSubstrings_go (T : List α) (i : ℕ) (ps : List (Phrase α)) :
    (parseSubstrings.go T i ps).length = ps.length := by
  induction ps generalizing i with
  | nil => rfl
  | cons p rest ih => simp only [parseSubstrings.go, List.length_cons, ih]

@[simp] theorem length_parseSubstrings (T : List α) (ps : List (Phrase α)) :
    (parseSubstrings T ps).length = ps.length :=
  length_parseSubstrings_go T 0 ps

private theorem flatten_parseSubstrings_go (T : List α) (i : ℕ) (ps : List (Phrase α))
    (h : i + totalLen ps = T.length) :
    (parseSubstrings.go T i ps).flatten = T.drop i := by
  induction ps generalizing i with
  | nil =>
    simp only [totalLen_nil, Nat.add_zero] at h
    simp only [parseSubstrings.go, List.flatten_nil, List.drop_eq_nil_of_le h.symm.le]
  | cons p rest ih =>
    simp only [totalLen_cons] at h
    rw [parseSubstrings.go, List.flatten_cons, ih (i + p.len) (by omega),
      ← List.drop_drop, List.take_append_drop]

/-- The phrase substrings of a leftward parse concatenate to `T`. -/
theorem flatten_parseSubstrings {T : List α} {ps : List (Phrase α)}
    (hps : IsLeftwardParse T ps) : (parseSubstrings T ps).flatten = T := by
  have h := flatten_parseSubstrings_go T 0 ps (by simpa only [Nat.zero_add] using hps.totalLen_eq)
  simpa only [parseSubstrings, List.drop_zero] using h

/-! ## Overlap periodicity (§3, `main.tex:343–347`) -/

/-- **Overlap periodicity (`main.tex:343–347`).** If `T[i..i+ℓ-1] = T[s..s+ℓ-1]` with `s < i`,
then `T[i + l]` is periodic with period `i - s`: for every `0 ≤ l < ℓ`,
`T[i + l]? = T[s + l % (i - s)]?`. -/
theorem overlap_periodicity {T : List α} {s i ℓ : ℕ} (hsi : s < i)
    (hmatch : ∀ l < ℓ, T[i + l]? = T[s + l]?) :
    ∀ l < ℓ, T[i + l]? = T[s + l % (i - s)]? := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl
    by_cases hlt : l < i - s
    · rw [Nat.mod_eq_of_lt hlt]
      exact hmatch l hl
    · have hl' : l - (i - s) < l := by omega
      have heq1 : T[i + l]? = T[s + l]? := hmatch l hl
      have hidx : s + l = i + (l - (i - s)) := by omega
      have hmod : (l - (i - s)) % (i - s) = l % (i - s) := by
        have h1 : l = (l - (i - s)) + (i - s) := by omega
        conv_rhs => rw [h1, Nat.add_mod_right]
      rw [heq1, hidx, ih (l - (i - s)) hl' (by omega), hmod]

/-! ## Definition 2: Referencing chain lengths (`\label{def:chainlength}`, `main.tex:348–351`) -/

/-- Extend a prefix chain-length array `C` (of length `i`) by one phrase `p = (s, ℓ, a)`,
implementing Definition 2 (`\label{def:chainlength}`, `main.tex:348–351`):
* for `0 ≤ l < ℓ`, if `l < i - s` then `C[i + l] = C[s + l] + 1`, else `C[i + l]` repeats
  `C[i + l % (i - s)]` (equivalently `C[s + l % (i - s)] + 1`);
* for the explicit trailing symbol, `C[i + ℓ] = 0`. -/
@[expose] def extendChain (C : List ℕ) (p : Phrase α) : List ℕ :=
  let i := C.length
  let period := i - p.source
  C ++ (List.range p.copyLen).map (fun l =>
    let idx := if period = 0 then p.source + l else p.source + l % period
    C.getD idx 0 + 1) ++ [0]

/-- Semantic expansion of `extendChain` as `C` followed by copied chain lengths and `0`. -/
theorem extendChain_eq_append (C : List ℕ) (p : Phrase α) :
    extendChain C p =
      C ++ (List.range p.copyLen).map (fun l =>
        let idx := if C.length - p.source = 0 then p.source + l
          else p.source + l % (C.length - p.source)
        C.getD idx 0 + 1) ++ [0] := rfl

/-- Extending `C` by an explicit single-character phrase (`copyLen = 0`) appends `[0]`. -/
theorem extendChain_of_copyLen_zero (C : List ℕ) {p : Phrase α} (h : p.copyLen = 0) :
    extendChain C p = C ++ [0] := by
  simp [extendChain, h]

/-- Chain-length array `C[0..n-1]` of a sequence of phrases `ps` (Definition 2,
`main.tex:348–351`). -/
@[expose] def chainLengths (ps : List (Phrase α)) : List ℕ :=
  ps.foldl extendChain []

@[simp] theorem length_extendChain (C : List ℕ) (p : Phrase α) :
    (extendChain C p).length = C.length + p.len := by
  simp only [extendChain, Phrase.len, List.length_append, List.length_map, List.length_range,
    List.length_singleton]
  omega

private theorem length_foldl_extendChain (C : List ℕ) (ps : List (Phrase α)) :
    (ps.foldl extendChain C).length = C.length + totalLen ps := by
  induction ps generalizing C with
  | nil => simp [totalLen]
  | cons p rest ih =>
    simp only [List.foldl_cons, ih, length_extendChain, totalLen_cons]
    omega

@[simp] theorem length_chainLengths (ps : List (Phrase α)) :
    (chainLengths ps).length = totalLen ps := by
  simpa only [chainLengths, List.length_nil, Nat.zero_add] using length_foldl_extendChain [] ps

theorem prefix_extendChain (C : List ℕ) (p : Phrase α) : C <+: extendChain C p := by
  simp only [extendChain, List.append_assoc]
  exact List.prefix_append _ _

private theorem prefix_foldl_extendChain (C : List ℕ) (ps : List (Phrase α)) :
    C <+: ps.foldl extendChain C := by
  induction ps generalizing C with
  | nil => exact List.prefix_refl _
  | cons p rest ih =>
    exact (prefix_extendChain C p).trans (ih _)

theorem chainLengths_append (ps₁ ps₂ : List (Phrase α)) :
    chainLengths (ps₁ ++ ps₂) = ps₂.foldl extendChain (chainLengths ps₁) :=
  List.foldl_append

theorem chainLengths_take_prefix (ps : List (Phrase α)) (k : ℕ) :
    chainLengths (ps.take k) <+: chainLengths ps := by
  conv_rhs => rw [← List.take_append_drop k ps, chainLengths_append]
  exact prefix_foldl_extendChain _ _

theorem getElem_chainLengths_take {ps : List (Phrase α)} {k j : ℕ}
    (hj : j < (chainLengths (ps.take k)).length) :
    (chainLengths (ps.take k))[j] =
      (chainLengths ps)[j]'(lt_of_lt_of_le hj (chainLengths_take_prefix ps k).length_le) :=
  List.IsPrefix.getElem (chainLengths_take_prefix ps k) hj

/-- Unified pointwise chain-length formula for any copied symbol `0 ≤ l < p.copyLen` of phrase `k`
in a leftward parse (`C[i + l] = C[s + l % (i - s)] + 1`). -/
theorem getElem_chainLengths_copy {T : List α} {ps : List (Phrase α)}
    (hps : IsLeftwardParse T ps) {k : ℕ} (hk : k < ps.length) {l : ℕ} (hl : l < ps[k].copyLen)
    (hi : phraseStart ps k + l < (chainLengths ps).length)
    (hs : ps[k].source + l % (phraseStart ps k - ps[k].source) < (chainLengths ps).length) :
    (chainLengths ps)[phraseStart ps k + l]'hi =
      (chainLengths ps)[ps[k].source + l % (phraseStart ps k - ps[k].source)]'hs + 1 := by
  set i := phraseStart ps k
  set s := ps[k].source
  have hsi : s < i := (hps.phrase_valid k hk).source_lt (by omega)
  have htake : ps.take (k + 1) = ps.take k ++ [ps[k]] := List.take_succ_eq_append_getElem hk
  set C := chainLengths (ps.take k) with hC_def
  have hClen : C.length = i := by simp only [hC_def, length_chainLengths, phraseStart, i]
  have hstep : chainLengths (ps.take (k + 1)) = extendChain C ps[k] := by
    rw [htake, chainLengths_append, List.foldl_cons, List.foldl_nil]
  have hlt1 : i + l < (chainLengths (ps.take (k + 1))).length := by
    rw [hstep, length_extendChain, hClen, Phrase.len]; omega
  rw [← getElem_chainLengths_take (k := k + 1) hlt1]
  have hmod : l % (i - s) < i - s := Nat.mod_lt l (by omega)
  have hsC : s + l % (i - s) < C.length := by omega
  rw [← getElem_chainLengths_take (k := k) hsC]
  simp only [hstep, extendChain]
  set mid := (List.range ps[k].copyLen).map (fun l =>
    let idx := if C.length - ps[k].source = 0 then ps[k].source + l
      else ps[k].source + l % (C.length - ps[k].source)
    C.getD idx 0 + 1)
  have hlt_app : i + l < (C ++ mid).length := by
    simp only [mid, List.length_append, List.length_map, List.length_range, hClen]; omega
  rw [List.getElem_append_left hlt_app,
    List.getElem_append_right (by omega : C.length ≤ i + l)]
  have hper : i - s ≠ 0 := by omega
  simp only [mid, hClen, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range, s, hper,
    ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : ps[k].source + l % (i - ps[k].source) < C.length),
    Option.getD_some, C]

/-- **Definition 2 (explicit symbol, `main.tex:350`)**: the chain
length of the explicit trailing character `T[i + ℓ]` is `0`. -/
theorem getElem_chainLengths_explicit {ps : List (Phrase α)} {k : ℕ} (hk : k < ps.length)
    (hi : phraseStart ps k + ps[k].copyLen < (chainLengths ps).length) :
    (chainLengths ps)[phraseStart ps k + ps[k].copyLen]'hi = 0 := by
  set i := phraseStart ps k
  have htake : ps.take (k + 1) = ps.take k ++ [ps[k]] := List.take_succ_eq_append_getElem hk
  set C := chainLengths (ps.take k) with hC_def
  have hClen : C.length = i := by simp only [hC_def, length_chainLengths, phraseStart, i]
  have hstep : chainLengths (ps.take (k + 1)) = extendChain C ps[k] := by
    rw [htake, chainLengths_append, List.foldl_cons, List.foldl_nil]
  have hlt1 : i + ps[k].copyLen < (chainLengths (ps.take (k + 1))).length := by
    rw [hstep, length_extendChain, hClen, Phrase.len]; omega
  rw [← getElem_chainLengths_take (k := k + 1) hlt1]
  simp only [hstep, extendChain]
  rw [List.getElem_append_right (by
    simp only [List.length_append, List.length_map, List.length_range, hClen]; omega)]
  simp only [List.length_append, List.length_map, List.length_range, hClen, Nat.sub_self,
    List.getElem_singleton]

/-- **Definition 2 (non-overlapping case, `main.tex:350`)**: when
`ℓ ≤ i - s`, `C[i + l] = C[s + l] + 1` for all `0 ≤ l < ℓ`. -/
theorem getElem_chainLengths_nonoverlap {T : List α} {ps : List (Phrase α)}
    (hps : IsLeftwardParse T ps) {k : ℕ} (hk : k < ps.length)
    (hno : ps[k].copyLen ≤ phraseStart ps k - ps[k].source)
    {l : ℕ} (hl : l < ps[k].copyLen)
    (hi : phraseStart ps k + l < (chainLengths ps).length)
    (hs : ps[k].source + l < (chainLengths ps).length) :
    (chainLengths ps)[phraseStart ps k + l]'hi = (chainLengths ps)[ps[k].source + l]'hs + 1 := by
  have hmod : l % (phraseStart ps k - ps[k].source) = l := Nat.mod_eq_of_lt (by omega)
  have hcopy := getElem_chainLengths_copy hps hk hl hi (by rwa [hmod])
  rw [hcopy]
  congr 2
  rw [hmod]

/-- **Definition 2 (overlapping head, `main.tex:350`)**: when
`i - s < ℓ` and `0 ≤ l < i - s`, `C[i + l] = C[s + l] + 1`. -/
theorem getElem_chainLengths_overlap_head {T : List α} {ps : List (Phrase α)}
    (hps : IsLeftwardParse T ps) {k : ℕ} (hk : k < ps.length)
    {l : ℕ} (hl : l < ps[k].copyLen) (hlt : l < phraseStart ps k - ps[k].source)
    (hi : phraseStart ps k + l < (chainLengths ps).length)
    (hs : ps[k].source + l < (chainLengths ps).length) :
    (chainLengths ps)[phraseStart ps k + l]'hi = (chainLengths ps)[ps[k].source + l]'hs + 1 := by
  have hmod : l % (phraseStart ps k - ps[k].source) = l := Nat.mod_eq_of_lt hlt
  have hcopy := getElem_chainLengths_copy hps hk hl hi (by rwa [hmod])
  rw [hcopy]
  congr 2
  rw [hmod]

/-- **Definition 2 (overlapping tail, `main.tex:350–351`)**: when
`i - s ≤ l < ℓ`, `C[i + l] = C[i + l % (i - s)]`. -/
theorem getElem_chainLengths_overlap_tail {T : List α} {ps : List (Phrase α)}
    (hps : IsLeftwardParse T ps) {k : ℕ} (hk : k < ps.length)
    {l : ℕ} (hge : phraseStart ps k - ps[k].source ≤ l) (hl : l < ps[k].copyLen)
    (hi : phraseStart ps k + l < (chainLengths ps).length)
    (hm : phraseStart ps k + l % (phraseStart ps k - ps[k].source) < (chainLengths ps).length) :
    (chainLengths ps)[phraseStart ps k + l]'hi =
      (chainLengths ps)[phraseStart ps k + l % (phraseStart ps k - ps[k].source)]'hm := by
  have hsi : ps[k].source < phraseStart ps k := (hps.phrase_valid k hk).source_lt (by omega)
  have hmod_lt : l % (phraseStart ps k - ps[k].source) < phraseStart ps k - ps[k].source :=
    Nat.mod_lt l (by omega)
  have hs : ps[k].source + l % (phraseStart ps k - ps[k].source) < (chainLengths ps).length := by
    have := phraseStart_le_totalLen ps k
    simp only [length_chainLengths] at this ⊢; omega
  have hmod2 :
      (l % (phraseStart ps k - ps[k].source)) % (phraseStart ps k - ps[k].source) =
        l % (phraseStart ps k - ps[k].source) :=
    Nat.mod_eq_of_lt hmod_lt
  have h1 := getElem_chainLengths_copy hps hk hl hi hs
  have h2 := getElem_chainLengths_copy hps hk (by omega : l % (phraseStart ps k - ps[k].source) <
    ps[k].copyLen) hm (by rwa [hmod2])
  rw [h1, h2]
  congr 2
  rw [hmod2]

/-- In any leftward parse, every position `pos` has chain length at most `pos`. -/
theorem getElem_chainLengths_le_idx {T : List α} {ps : List (Phrase α)}
    (hps : IsLeftwardParse T ps) :
    ∀ pos (hpos : pos < (chainLengths ps).length), (chainLengths ps)[pos]'hpos ≤ pos := by
  intro pos
  induction pos using Nat.strong_induction_on with
  | ind pos ih =>
    intro hpos
    have hpos_tot : pos < totalLen ps := by simpa only [length_chainLengths] using hpos
    have hex : ∃ (k : ℕ) (hk : k < ps.length),
        phraseStart ps k ≤ pos ∧ pos < phraseStart ps k + ps[k].len := by
      clear ih hpos hps
      induction ps generalizing pos with
      | nil => simp [totalLen] at hpos_tot
      | cons p rest ihp =>
        by_cases hlt : pos < p.len
        · exact ⟨0, Nat.succ_pos _, Nat.zero_le _, by simpa [phraseStart] using hlt⟩
        · obtain ⟨k, hk, h1, h2⟩ := ihp (pos := pos - p.len)
            (by simp only [totalLen_cons] at hpos_tot; omega)
          refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, ?_⟩
          · simp only [phraseStart, List.take_succ_cons, totalLen_cons] at h1 ⊢; omega
          · simp only [phraseStart, List.take_succ_cons, totalLen_cons,
              List.getElem_cons_succ] at h2 ⊢; omega
    obtain ⟨k, hk, hlo, hhi⟩ := hex
    set i := phraseStart ps k
    set l := pos - i
    by_cases hlast : l = ps[k].copyLen
    · have := getElem_chainLengths_explicit (ps := ps) hk (by omega)
      have heq : (chainLengths ps)[pos]'hpos = 0 := by convert this using 2; omega
      omega
    · have hl : l < ps[k].copyLen := by simp only [Phrase.len] at hhi; omega
      have hsi : ps[k].source < i := (hps.phrase_valid k hk).source_lt (by omega)
      have hmod := Nat.mod_lt l (by omega : 0 < i - ps[k].source)
      have hprev_lt : ps[k].source + l % (i - ps[k].source) < pos := by omega
      have hcopy := getElem_chainLengths_copy hps hk hl (by omega)
        (by change ps[k].source + l % (i - ps[k].source) < (chainLengths ps).length; omega)
      have heq : (chainLengths ps)[pos]'hpos =
          (chainLengths ps)[ps[k].source + l % (i - ps[k].source)]'(by omega) + 1 := by
        convert hcopy using 2; omega
      have hih := ih _ hprev_lt (by omega)
      omega

/-! ## Random-access extraction along referencing chains (§1, §3) -/

/-- Find the phrase and starting offset `(i, p)` covering text position `pos`. -/
@[expose] def locatePhrase (ps : List (Phrase α)) (pos : ℕ) : Option (ℕ × Phrase α) :=
  go 0 ps
where
  /-- Helper tracking phrase start offset `i`. -/
  go (i : ℕ) : List (Phrase α) → Option (ℕ × Phrase α)
    | [] => none
    | p :: rest =>
      if pos < i + p.len then some (i, p)
      else go (i + p.len) rest

private theorem locatePhrase_go_spec (ps : List (Phrase α)) (i pos : ℕ)
    (hi : i ≤ pos) (hlt : pos < i + totalLen ps) :
    ∃ (k : ℕ) (hk : k < ps.length),
      locatePhrase.go pos i ps = some (i + phraseStart ps k, ps[k]) ∧
      i + phraseStart ps k ≤ pos ∧ pos < i + phraseStart ps k + ps[k].len := by
  induction ps generalizing i with
  | nil => simp only [totalLen_nil, Nat.add_zero] at hlt; omega
  | cons p rest ih =>
    simp only [locatePhrase.go]
    by_cases h : pos < i + p.len
    · rw [ite_eq_left h]
      exact ⟨0, Nat.succ_pos _, by simp [phraseStart], by simpa using hi, by simpa using h⟩
    · rw [ite_eq_right h]
      simp only [totalLen_cons] at hlt
      obtain ⟨k, hk, hgo, h1, h2⟩ := ih (i + p.len) (by omega) (by omega)
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, ?_, ?_⟩
      · simp only [phraseStart, List.take_succ_cons, totalLen_cons, List.getElem_cons_succ,
          ← Nat.add_assoc] at hgo ⊢
        exact hgo
      · simp only [phraseStart, List.take_succ_cons, totalLen_cons] at h1 ⊢; omega
      · simp only [phraseStart, List.take_succ_cons, totalLen_cons,
          List.getElem_cons_succ] at h2 ⊢; omega

/-- Random-access extraction of `T[pos]` from a leftward parse `ps`, returning `(symbol, steps)`
where `steps` is the exact number of pointer dereferences along the referencing chain (§1, §3). -/
def extractChar (ps : List (Phrase α)) (pos : ℕ) : Option (α × ℕ) :=
  match locatePhrase ps pos with
  | none => none
  | some (i, p) =>
    let l := pos - i
    if l = p.copyLen then
      some (p.char, 0)
    else if _hlt : p.source < i ∧ i ≤ pos then
      let prev := p.source + l % (i - p.source)
      match extractChar ps prev with
      | none => none
      | some (a, d) => some (a, d + 1)
    else
      none
termination_by pos
decreasing_by
  have hmod : (pos - i) % (i - p.source) < i - p.source :=
    Nat.mod_lt _ (Nat.sub_pos_of_lt _hlt.1)
  omega

/-- **Random-access soundness (§1, §3, `main.tex:168–182, 343–351`):** extracting position `pos`
from any leftward parse `ps` of `T` recovers the exact symbol `T[pos]` in exactly
`(chainLengths ps)[pos]` dereference steps. -/
theorem extractChar_eq_some {T : List α} {ps : List (Phrase α)}
    (hps : IsLeftwardParse T ps) :
    ∀ pos (hpos : pos < T.length),
      extractChar ps pos = some (T[pos]'hpos,
        (chainLengths ps)[pos]'(by rw [length_chainLengths, hps.totalLen_eq]; exact hpos)) := by
  intro pos
  induction pos using Nat.strong_induction_on with
  | ind pos ih =>
    intro hpos
    obtain ⟨k, hk, hloc, hlo, hhi⟩ := locatePhrase_go_spec ps 0 pos (Nat.zero_le _)
      (by rw [Nat.zero_add, hps.totalLen_eq]; exact hpos)
    simp only [Nat.zero_add] at hloc hlo hhi
    rw [extractChar]
    change (match locatePhrase.go pos 0 ps with
      | none => none
      | some (i, p) => _) = _
    rw [hloc]
    dsimp only
    set i := phraseStart ps k
    set l := pos - i
    by_cases hlast : l = ps[k].copyLen
    · rw [ite_eq_left hlast]
      have hchar : T[pos]'hpos = ps[k].char := by
        have h1 := (hps.phrase_valid k hk).char_eq
        rw [List.getElem?_eq_getElem (by omega)] at h1
        have h2 := Option.some.inj h1
        convert h2 using 2; omega
      have hcl : (chainLengths ps)[pos]'(by rw [length_chainLengths, hps.totalLen_eq]; exact hpos) =
          0 := by
        convert getElem_chainLengths_explicit (ps := ps) hk (by
          rw [length_chainLengths, hps.totalLen_eq]; omega) using 2; omega
      rw [hchar, hcl]
    · rw [ite_eq_right hlast]
      have hl : l < ps[k].copyLen := by simp only [Phrase.len] at hhi; omega
      have hsi : ps[k].source < i := (hps.phrase_valid k hk).source_lt (by omega)
      rw [dite_eq_left ⟨hsi, hlo⟩]
      have hmod := Nat.mod_lt l (by omega : 0 < i - ps[k].source)
      set prev := ps[k].source + l % (i - ps[k].source)
      have hprev_lt : prev < pos := by omega
      have hprev_T : prev < T.length := lt_trans hprev_lt hpos
      rw [ih prev hprev_lt hprev_T]
      dsimp only
      have hper := overlap_periodicity hsi (hps.phrase_valid k hk).match_copy l hl
      have hchar : T[prev]'hprev_T = T[pos]'hpos := by
        rw [List.getElem?_eq_getElem (by omega : i + l < T.length),
          List.getElem?_eq_getElem hprev_T] at hper
        have := Option.some.inj hper
        convert this.symm using 2; omega
      have hcopy := getElem_chainLengths_copy hps hk hl
        (by rw [length_chainLengths, hps.totalLen_eq]; omega)
        (by rw [length_chainLengths, hps.totalLen_eq]; exact hprev_T)
      have hcl : (chainLengths ps)[pos]'(by rw [length_chainLengths, hps.totalLen_eq]; exact hpos) =
          (chainLengths ps)[prev]'(by rw [length_chainLengths, hps.totalLen_eq]; exact hprev_T) +
            1 := by
        convert hcopy using 2; omega
      rw [hchar, hcl]

/-! ## Definition 3: BAT-LZ, Valid Prefixes, Greedy BAT-LZ, and LZ Parses -/

/-- **Definition 3 (BAT-LZ parse, `main.tex:375–377`).** A BAT-LZ parse of `T` with maximum chain
length `c` is a leftward parse of `T` where every position has chain length at most `c`. -/
structure IsBATLZParse (c : ℕ) (T : List α) (ps : List (Phrase α)) : Prop where
  /-- The parse is a leftward parse of `T`. -/
  leftward : IsLeftwardParse T ps
  /-- Every position has chain length at most `c`. -/
  chain_le : ∀ x ∈ chainLengths ps, x ≤ c

/-- Corollary: in any BAT-LZ parse with maximum chain length `c`, random access to any position
`pos < T.length` retrieves `T[pos]` in at most `c` dereferences (§1, `main.tex:180–182`). -/
theorem extractChar_steps_le_of_isBATLZParse {c : ℕ} {T : List α} {ps : List (Phrase α)}
    (hbat : IsBATLZParse c T ps) {pos : ℕ} (hpos : pos < T.length) :
    ∃ steps ≤ c, extractChar ps pos = some (T[pos]'hpos, steps) := by
  have hcl : pos < (chainLengths ps).length := by
    rw [length_chainLengths, hbat.leftward.totalLen_eq]; exact hpos
  exact ⟨(chainLengths ps)[pos]'hcl, hbat.chain_le _ (List.getElem_mem hcl),
    extractChar_eq_some hbat.leftward pos hpos⟩

/-- A prefix `T[i..i+ℓ-1]` of `T[i..]` (where `i = C.length` is already processed with chain
lengths `C`) is **valid** for threshold `c` (`main.tex:382`) if `i + ℓ ≤ T.length` and either
`ℓ = 0` or there exists a source `s < i` matching `T[i..i+ℓ-1]` whose resulting copied chain
lengths satisfy `C[j] ≤ c` for all `j ∈ [i, i + ℓ)`. -/
@[expose] def IsValidPrefix (c : ℕ) (T : List α) (C : List ℕ) (ℓ : ℕ) : Prop :=
  C.length + ℓ ≤ T.length ∧
  (ℓ = 0 ∨ ∃ s < C.length,
    (∀ l < ℓ, T[C.length + l]? = T[s + l]?) ∧
    ∀ l < ℓ, C.getD (s + l % (C.length - s)) 0 + 1 ≤ c)

/-- Equivalent characterization of `IsValidPrefix` directly in terms of `extendChain`:
for `i + ℓ < T.length`, `T[i..i+ℓ-1]` is valid iff there exists a source `s` forming a valid
leftward phrase whose newly written chain lengths all lie in `[0, c]`. -/
theorem isValidPrefix_iff_exists_phrase {c : ℕ} {T : List α} {C : List ℕ} {ℓ : ℕ}
    (hlt : C.length + ℓ < T.length) :
    IsValidPrefix c T C ℓ ↔
      ∃ s, IsLeftwardPhraseAt T C.length ⟨s, ℓ, T[C.length + ℓ]'hlt⟩ ∧
        ∀ x ∈ (extendChain C ⟨s, ℓ, T[C.length + ℓ]'hlt⟩).drop C.length, x ≤ c := by
  constructor
  · rintro ⟨_, rfl | ⟨s, hsi, hmatch, hchain⟩⟩
    · refine ⟨0, ⟨by simp [Phrase.len]; omega, List.getElem?_eq_getElem hlt,
        fun h => by simp at h, fun l hl => by simp at hl⟩, ?_⟩
      simp [extendChain]
    · refine ⟨s, ⟨by simp [Phrase.len]; omega, List.getElem?_eq_getElem hlt,
        fun _ => hsi, hmatch⟩, ?_⟩
      intro x hx
      simp only [extendChain, List.append_assoc, List.drop_left, List.mem_append, List.mem_map,
        List.mem_range, List.mem_singleton] at hx
      rcases hx with ⟨l, hl, rfl⟩ | rfl
      · have hper : C.length - s ≠ 0 := by omega
        simpa only [hper, ↓reduceIte] using hchain l hl
      · exact Nat.zero_le c
  · rintro ⟨s, hp, hdrop⟩
    refine ⟨by omega, ?_⟩
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · exact Or.inl rfl
    · have hsi : s < C.length := hp.source_lt hℓ
      refine Or.inr ⟨s, hsi, hp.match_copy, fun l hl => ?_⟩
      have hper : C.length - s ≠ 0 := by omega
      have hmem : (let idx := if C.length - s = 0 then s + l else s + l % (C.length - s)
          C.getD idx 0 + 1) ∈
          (extendChain C ⟨s, ℓ, T[C.length + ℓ]'hlt⟩).drop C.length := by
        simp only [extendChain, List.append_assoc, List.drop_left, List.mem_append, List.mem_map,
          List.mem_range]
        exact Or.inl ⟨l, hl, rfl⟩
      simpa only [hper, ↓reduceIte] using hdrop _ hmem

/-- **Definition 3 (Greedy BAT-LZ parse, `main.tex:377–380`).** A greedy BAT-LZ parse is a BAT-LZ
parse where, at each step `k` (with prefix `T[0..i-1]` already parsed), the chosen phrase length
is maximal among all valid phrases starting at `i` (with explicit trailing character `T[i + ℓ']`,
so `i + ℓ' < T.length`). -/
structure IsGreedyBATLZParse (c : ℕ) (T : List α) (ps : List (Phrase α)) : Prop where
  /-- The parse is a valid BAT-LZ parse with maximum chain length `c`. -/
  batlz : IsBATLZParse c T ps
  /-- Each phrase maximizes `copyLen` among all valid phrases starting at `phraseStart ps k`. -/
  maximal : ∀ (k : ℕ) (hk : k < ps.length) (ℓ' : ℕ),
    phraseStart ps k + ℓ' < T.length →
    IsValidPrefix c T (chainLengths (ps.take k)) ℓ' →
    ℓ' ≤ ps[k].copyLen

/-- **Definition 1 (LZ parse, `main.tex:264–266`).** The LZ parse of `T` is a leftward parse that,
processed left to right, chooses the longest possible phrase at each step (without chain-length
restriction). -/
structure IsLZParse (T : List α) (ps : List (Phrase α)) : Prop where
  /-- The parse is a leftward parse of `T`. -/
  leftward : IsLeftwardParse T ps
  /-- Each phrase maximizes `copyLen` among all leftward phrases starting at `phraseStart ps k`. -/
  maximal : ∀ (k : ℕ) (hk : k < ps.length) (ℓ' : ℕ),
    phraseStart ps k + ℓ' < T.length →
    (ℓ' = 0 ∨ ∃ s < phraseStart ps k, ∀ l < ℓ', T[phraseStart ps k + l]? = T[s + l]?) →
    ℓ' ≤ ps[k].copyLen

/-- On sentinel-terminated texts, no nonempty substring reaching the final sentinel `$` can match
an earlier position in `T`. -/
theorem lt_length_of_match_sentinel {T : List α} (hsent : HasUniqueSentinel T)
    {s i ℓ : ℕ} (hsi : s < i) (hℓ : 0 < ℓ) (hle : i + ℓ ≤ T.length)
    (hmatch : ∀ l < ℓ, T[i + l]? = T[s + l]?) : i + ℓ < T.length := by
  by_contra hge
  have heq : i + ℓ = T.length := by omega
  have h1 := hmatch (ℓ - 1) (by omega)
  have hidx1 : i + (ℓ - 1) = T.length - 1 := by omega
  have hidx2 : s + (ℓ - 1) + 1 < T.length := by omega
  rw [hidx1, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
  exact hsent.unique_last (s + (ℓ - 1)) hidx2 (Option.some.inj h1).symm

/-- An unrestricted LZ parse is equivalent to a greedy BAT-LZ parse with `c = T.length` (since
chain lengths never exceed `T.length - 1`). -/
theorem isLZParse_iff_isGreedyBATLZParse_length {T : List α} {ps : List (Phrase α)} :
    IsLZParse T ps ↔ IsGreedyBATLZParse T.length T ps := by
  constructor
  · intro hlz
    have hcl_le : ∀ x ∈ chainLengths ps, x ≤ T.length := by
      intro x hx
      obtain ⟨pos, hpos, rfl⟩ := List.getElem_of_mem hx
      have h1 := getElem_chainLengths_le_idx hlz.leftward pos hpos
      rw [length_chainLengths, hlz.leftward.totalLen_eq] at hpos
      omega
    refine ⟨⟨hlz.leftward, hcl_le⟩, fun k hk ℓ' hlt hval => ?_⟩
    apply hlz.maximal k hk ℓ' hlt
    rcases hval.2 with rfl | ⟨s, hsi, hmatch, _⟩
    · exact Or.inl rfl
    · have hClen : (chainLengths (ps.take k)).length = phraseStart ps k := by
        simp [phraseStart]
      rw [hClen] at hsi hmatch
      exact Or.inr ⟨s, hsi, hmatch⟩
  · intro hgr
    refine ⟨hgr.batlz.leftward, fun k hk ℓ' hlt hmatch => ?_⟩
    apply hgr.maximal k hk ℓ' hlt
    set C := chainLengths (ps.take k)
    have hClen : C.length = phraseStart ps k := by simp [C, phraseStart]
    refine ⟨by rw [hClen]; exact le_of_lt hlt, ?_⟩
    rcases hmatch with rfl | ⟨s, hsi, hm⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨s, by rw [hClen]; exact hsi, by simpa only [hClen] using hm, fun l hl => ?_⟩
      have hmod := Nat.mod_lt l (by omega : 0 < C.length - s)
      have hidx_lt : s + l % (C.length - s) < C.length := by omega
      have hget : C.getD (s + l % (C.length - s)) 0 = C[s + l % (C.length - s)]'hidx_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
      rw [hget, getElem_chainLengths_take hidx_lt]
      have hle := getElem_chainLengths_le_idx hgr.batlz.leftward (s + l % (C.length - s))
        (lt_of_lt_of_le hidx_lt (chainLengths_take_prefix ps k).length_le)
      have hstart_le : phraseStart ps k ≤ T.length := by
        rw [← hgr.batlz.leftward.totalLen_eq]; exact phraseStart_le_totalLen ps k
      omega

/-! ## Bridge to `Cslib.Algorithms.Lean.LempelZiv.LZ77` and LZ76 Optimality -/

private theorem infix_of_nonoverlap {T : List α} {s i ℓ : ℕ} (hno : s + ℓ ≤ i)
    (hi : i + ℓ ≤ T.length) (hmatch : ∀ l < ℓ, T[i + l]? = T[s + l]?) :
    (T.drop i).take ℓ <:+: T.take i := by
  have heq : (T.drop i).take ℓ = (T.drop s).take ℓ := by
    refine List.ext_getElem (by simp; omega) fun l hl1 hl2 => ?_
    have hl : l < ℓ := by simp at hl1; omega
    have h1 := hmatch l hl
    rw [List.getElem?_eq_getElem (by omega : i + l < T.length),
      List.getElem?_eq_getElem (by omega : s + l < T.length)] at h1
    simpa [List.getElem_take, List.getElem_drop] using Option.some.inj h1
  rw [heq]
  have hsub : (T.drop s).take ℓ = ((T.take i).drop s).take ℓ := by
    refine List.ext_getElem (by simp; omega) fun l hl1 hl2 => ?_
    simp [List.getElem_take, List.getElem_drop]
  rw [hsub]
  exact (List.take_prefix ℓ ((T.take i).drop s)).isInfix.trans (List.drop_suffix s _).isInfix

private theorem isHistory_parseSubstrings_go {T : List α} {ps : List (Phrase α)}
    (hps : IsLeftwardParse T ps) (hno : IsNonOverlapping ps) :
    ∀ (k : ℕ), k ≤ ps.length →
      LZ77.IsHistory T.length (T.take (phraseStart ps k))
        (parseSubstrings.go T (phraseStart ps k) (ps.drop k)) := by
  intro k
  induction hrem : ps.length - k generalizing k with
  | zero =>
    intro _
    rw [List.drop_eq_nil_of_le (by omega), parseSubstrings.go]
    exact LZ77.isHistory_nil _ _
  | succ m ih =>
    intro _
    have hklt : k < ps.length := by omega
    rw [List.drop_eq_getElem_cons hklt, parseSubstrings.go, LZ77.isHistory_cons]
    set i := phraseStart ps k
    set p := ps[k]
    have hp := hps.phrase_valid k hklt
    have hilen : i + p.len ≤ T.length := hp.end_le
    have hu_len : ((T.drop i).take p.len).length = p.len := by simp; omega
    have hu_ne : (T.drop i).take p.len ≠ [] := by
      intro hnil; have := congrArg List.length hnil; simp [Phrase.len] at hu_len this; omega
    have hu_dropLast : ((T.drop i).take p.len).dropLast = (T.drop i).take p.copyLen := by
      rw [List.dropLast_eq_take, hu_len, Phrase.len, Nat.add_sub_cancel, List.take_take,
        Nat.min_eq_left (Nat.le_succ _)]
    have hrep : LZ77.Reproducible T.length (T.take i) ((T.drop i).take p.len).dropLast := by
      rw [hu_dropLast]
      rcases Nat.eq_zero_or_pos p.copyLen with h0 | hpos
      · rw [h0, List.take_zero]; exact LZ77.reproducible_nil _ _
      · exact LZ77.reproducible_of_infix (by simp)
          (infix_of_nonoverlap (hno k hklt hpos) (by simp [Phrase.len] at hilen; omega)
            hp.match_copy)
    have happ : T.take i ++ (T.drop i).take p.len = T.take (i + p.len) := by
      rw [← List.take_append_drop i (T.take (i + p.len)), List.take_take,
        Nat.min_eq_left (Nat.le_add_right i p.len), List.drop_take, Nat.add_sub_cancel_left]
    have hsucc : i + p.len = phraseStart ps (k + 1) := (phraseStart_succ ps hklt).symm
    refine ⟨hu_ne, hrep, ?_⟩
    rw [happ, hsucc]
    exact ih (k + 1) (by omega) (by omega)

/-- Every non-overlapping leftward parse of `T` yields a `Cslib.Algorithms.Lean.LempelZiv.LZ77`
history (`LZ77.IsHistory T.length [] (parseSubstrings T ps)`). -/
theorem isHistory_parseSubstrings_of_nonOverlapping {T : List α} {ps : List (Phrase α)}
    (hps : IsLeftwardParse T ps) (hno : IsNonOverlapping ps) :
    LZ77.IsHistory T.length [] (parseSubstrings T ps) := by
  simpa only [phraseStart_zero, List.take_zero, List.drop_zero, parseSubstrings] using
    isHistory_parseSubstrings_go hps hno 0 (Nat.zero_le _)

/-- Via `Cslib.Algorithms.Lean.LempelZiv.LZ77.complexity_le_of_isHistory`, the Lempel–Ziv
complexity lower-bounds the phrase count of every non-overlapping leftward parse. -/
theorem lz77_complexity_le_of_nonOverlapping [DecidableEq α] {T : List α} {ps : List (Phrase α)}
    (hps : IsLeftwardParse T ps) (hno : IsNonOverlapping ps) :
    LZ77.complexity T ≤ ps.length := by
  have h := LZ77.complexity_le_of_isHistory (flatten_parseSubstrings hps)
    (isHistory_parseSubstrings_of_nonOverlapping hps hno)
  rwa [length_parseSubstrings] at h

/-- **Optimality of LZ parsing (`main.tex:281–284`):** any LZ parse (even allowing overlapping
sources) has no more phrases than any leftward parse of `T`. -/
theorem length_lzParse_le {T : List α} {ps_lz ps : List (Phrase α)}
    (hlz : IsLZParse T ps_lz) (hps : IsLeftwardParse T ps) :
    ps_lz.length ≤ ps.length := by
  -- Prove by induction on `m` that `phraseStart ps m ≤ phraseStart ps_lz m`.
  have hstep : ∀ m ≤ ps.length, m ≤ ps_lz.length → phraseStart ps m ≤ phraseStart ps_lz m := by
    intro m
    induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro hm_ps hm_lz
      have hprev := ih (by omega) (by omega)
      rw [phraseStart_succ ps (by omega), phraseStart_succ ps_lz (by omega)]
      set i := phraseStart ps m
      set i_lz := phraseStart ps_lz m
      set p := ps[m]'(by omega)
      set q := ps_lz[m]'(by omega)
      by_cases hle : i + p.len ≤ i_lz + 1
      · have := Phrase.len_pos q; omega
      · -- `i ≤ i_lz < i + p.copyLen`; shift `p`'s source by `k = i_lz - i`.
        have hp : IsLeftwardPhraseAt T i p := hps.phrase_valid m (by omega)
        have hpos_p : 0 < p.copyLen := by simp only [Phrase.len] at hle; omega
        have hsi : p.source < i := hp.source_lt hpos_p
        set k := i_lz - i
        set ℓ' := p.copyLen - k
        have hlen_lt : i_lz + ℓ' < T.length := by
          have := hp.end_le; simp only [Phrase.len] at this hle; omega
        have hmatch : ∀ l < ℓ', T[i_lz + l]? = T[(p.source + k) + l]? := by
          intro l hl
          have h1 := hp.match_copy (k + l) (by omega)
          convert h1 using 2 <;> omega
        have hmax : ℓ' ≤ q.copyLen :=
          hlz.maximal m (by omega) ℓ' hlen_lt (Or.inr ⟨p.source + k, by omega, hmatch⟩)
        simp only [Phrase.len] at hle ⊢
        omega
  by_contra hgt
  have hle_len : ps.length < ps_lz.length := by omega
  have hbound := hstep ps.length le_rfl (le_of_lt hle_len)
  have hps_end : phraseStart ps ps.length = T.length := by
    simp only [phraseStart, List.take_length, hps.totalLen_eq]
  have hlz_lt : phraseStart ps_lz ps.length < T.length := by
    have h1 := phraseStart_add_len_le_totalLen ps_lz hle_len
    rw [hlz.leftward.totalLen_eq] at h1
    have hpos := Phrase.len_pos ps_lz[ps.length]
    omega
  omega

end Papers.arxiv_2403_09893
