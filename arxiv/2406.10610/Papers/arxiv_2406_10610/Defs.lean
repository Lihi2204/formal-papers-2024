module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enno Adler, Stefan Böttcher, Rita Hartel,
   "String Partition for Building Long Burrows-Wheeler Transforms", arXiv:2406.10610,
   https://arxiv.org/abs/2406.10610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Lex
public import Mathlib.Order.WithBot
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort

/-!
# Core Definitions for String Partitioning of Burrows–Wheeler Transforms

This module defines the alphabets, sentinel-terminated strings, single-string and multi-string
suffix/document arrays, Burrows–Wheeler transforms, suffix-array prefixes `PSA(S)`, predecessor
indices `Ω(j)`, partitioned words `W_i` and `W'_i`, and the coordinate maps `word` and `position`
from Sections 3–4 and Appendix A of Enno Adler, Stefan Böttcher, and Rita Hartel,
*String Partition for Building Long Burrows-Wheeler Transforms* (`arXiv:2406.10610`).

We reuse `Cslib.Algorithms.Lean.SuffixArray.IsSuffixArray`,
`Cslib.Algorithms.Lean.SuffixArray.suffixArray`, and
`Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast` directly on the sentinel-terminated string
`termString S : List (WithBot α)` (where `⊥` represents the unique minimal end-marker `$`).

## Main definitions

* `termString`: appends the unique smallest sentinel `⊥` (`$`) to a string `S : List α`.
* `saOfString`: suffix array `SA(S)` of `termString S` via `Cslib`'s `suffixArray`.
* `bwtOfString`: suffix-array Burrows–Wheeler transform `BWT(S)[i] = S[SA(S)[i] - 1]`.
* `MultiChar`: extended alphabet with distinct word end-markers `#_0 < ⋯ < #_k < $ < a`.
* `BwtChar`: collapsed BWT alphabet with unified end-marker `# < $ < a`.
* `psaList`, `psaVal`: prefix `PSA(S) = SA(S)[0..k]` of length `k + 1`.
* `omegaPred`: predecessor index `Ω(j) = max ({-1} ∪ {t ∈ PSA(S) | t ≤ PSA(S)[j] - 1})`.
* `partWord`, `termPartWord`: partitioned words `W_j` and `#_j`-terminated words `W'_j`.
* `wordInt`, `posInt`, `wordNat`, `posNat`: partition coordinate maps `word(q)` and `position(q)`.
* `IsMultiSuffixArray`, `multiSuffixArray`, `docArray`, `sufArray`, `multiBwtRaw`, `multiBwt`:
  multi-string suffix array `SA(W)`, document array `DA(W)`, and multi-string BWT `BWT(W)`.
-/

public section

namespace Papers.arxiv_2406_10610

open Cslib.Algorithms.Lean.SuffixArray Cslib.Algorithms.Lean.BurrowsWheeler

section Alphabets

/-- Extended alphabet for the terminated word collection `W'_0, …, W'_{l-1}`:
distinct end-markers `#_0 < ⋯ < #_{l-1}` strictly below `$`, which is strictly below every
symbol of `α` (`main.tex:673`). -/
inductive MultiChar (α : Type*) (l : ℕ) where
  /-- Distinct word terminator `#_i` for word `W'_i`. -/
  | hash (i : Fin l)
  /-- Original string sentinel `$`. -/
  | dollar
  /-- Ordinary alphabet symbol `a ∈ Σ`. -/
  | char (a : α)
  deriving DecidableEq

/-- Collapsed BWT output alphabet where all word end-markers `#_i` are identified as `#`
(`main.tex:325`, `main.tex:445-449`). -/
inductive BwtChar (α : Type*) where
  /-- Unified word end-marker `#`. -/
  | hash
  /-- Original string sentinel `$`. -/
  | dollar
  /-- Ordinary alphabet symbol `a ∈ Σ`. -/
  | char (a : α)
  deriving DecidableEq

namespace MultiChar

variable {α : Type*} {l : ℕ}

/-- Strict order on `MultiChar α l`: `#_0 < ⋯ < #_{l-1} < $ < a` for all `a : α`. -/
@[expose] def lt [LT α] : MultiChar α l → MultiChar α l → Prop
  | .hash i, .hash j => i < j
  | .hash _, .dollar => True
  | .hash _, .char _ => True
  | .dollar, .char _ => True
  | .char a, .char b => a < b
  | _, _ => False

/-- Non-strict order on `MultiChar α l`. -/
@[expose] def le [LE α] : MultiChar α l → MultiChar α l → Prop
  | .hash i, .hash j => i ≤ j
  | .hash _, .dollar => True
  | .hash _, .char _ => True
  | .dollar, .dollar => True
  | .dollar, .char _ => True
  | .char a, .char b => a ≤ b
  | _, _ => False

instance instLT [LT α] : LT (MultiChar α l) := ⟨MultiChar.lt⟩
instance instLE [LE α] : LE (MultiChar α l) := ⟨MultiChar.le⟩

instance instDecidableLE [LinearOrder α] :
    DecidableRel ((· ≤ ·) : MultiChar α l → MultiChar α l → Prop)
  | .hash i, .hash j => inferInstanceAs (Decidable (i ≤ j))
  | .hash _, .dollar => isTrue trivial
  | .hash _, .char _ => isTrue trivial
  | .dollar, .hash _ => isFalse id
  | .dollar, .dollar => isTrue trivial
  | .dollar, .char _ => isTrue trivial
  | .char _, .hash _ => isFalse id
  | .char _, .dollar => isFalse id
  | .char a, .char b => inferInstanceAs (Decidable (a ≤ b))

instance instDecidableLT [LinearOrder α] :
    DecidableRel ((· < ·) : MultiChar α l → MultiChar α l → Prop)
  | .hash i, .hash j => inferInstanceAs (Decidable (i < j))
  | .hash _, .dollar => isTrue trivial
  | .hash _, .char _ => isTrue trivial
  | .dollar, .hash _ => isFalse id
  | .dollar, .dollar => isFalse id
  | .dollar, .char _ => isTrue trivial
  | .char _, .hash _ => isFalse id
  | .char _, .dollar => isFalse id
  | .char a, .char b => inferInstanceAs (Decidable (a < b))

instance instLinearOrder [LinearOrder α] : LinearOrder (MultiChar α l) where
  le_refl x := by
    cases x with
    | hash i => exact le_refl i
    | dollar => exact trivial
    | char a => exact le_refl a
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z
    all_goals
      try exact trivial
      try exact False.elim hxy
      try exact False.elim hyz
    · exact le_trans (α := Fin l) hxy hyz
    · exact le_trans (α := α) hxy hyz
  lt_iff_le_not_ge x y := by
    cases x <;> cases y
    · exact lt_iff_le_not_ge (α := Fin l)
    · exact ⟨fun _ ↦ ⟨trivial, id⟩, fun _ ↦ trivial⟩
    · exact ⟨fun _ ↦ ⟨trivial, id⟩, fun _ ↦ trivial⟩
    · exact ⟨False.elim, fun ⟨h, _⟩ ↦ h⟩
    · exact ⟨False.elim, fun ⟨_, h⟩ ↦ h trivial⟩
    · exact ⟨fun _ ↦ ⟨trivial, id⟩, fun _ ↦ trivial⟩
    · exact ⟨False.elim, fun ⟨h, _⟩ ↦ h⟩
    · exact ⟨False.elim, fun ⟨h, _⟩ ↦ h⟩
    · exact lt_iff_le_not_ge (α := α)
  le_antisymm x y hxy hyx := by
    cases x <;> cases y
    all_goals
      try rfl
      try exact False.elim hxy
      try exact False.elim hyx
    · exact congrArg hash (le_antisymm (α := Fin l) hxy hyx)
    · exact congrArg char (le_antisymm (α := α) hxy hyx)
  le_total x y := by
    cases x <;> cases y
    all_goals
      try exact Or.inl trivial
      try exact Or.inr trivial
    · exact le_total (α := Fin l) _ _
    · exact le_total (α := α) _ _
  toDecidableLE := instDecidableLE
  toDecidableEq := inferInstance
  toDecidableLT := instDecidableLT

@[simp] theorem hash_lt_hash_iff [LinearOrder α] {i j : Fin l} :
    (MultiChar.hash i : MultiChar α l) < .hash j ↔ i < j := Iff.rfl

@[simp] theorem hash_lt_dollar [LinearOrder α] (i : Fin l) :
    (MultiChar.hash i : MultiChar α l) < .dollar := trivial

@[simp] theorem hash_lt_char [LinearOrder α] (i : Fin l) (a : α) :
    (MultiChar.hash i : MultiChar α l) < .char a := trivial

@[simp] theorem dollar_lt_char [LinearOrder α] (a : α) :
    (MultiChar.dollar : MultiChar α l) < .char a := trivial

@[simp] theorem char_lt_char_iff [LinearOrder α] {a b : α} :
    (MultiChar.char a : MultiChar α l) < .char b ↔ a < b := Iff.rfl

end MultiChar

/-- Order-preserving embedding of sentinel-terminated symbols `WithBot α` into `MultiChar α l`. -/
@[expose] def embedTerm {α : Type*} {l : ℕ} : WithBot α → MultiChar α l
  | ⊥ => .dollar
  | (a : α) => .char a

/-- Collapse distinct word terminators `#_i` to the single `#` symbol in `BwtChar α`. -/
@[expose] def collapseHash {α : Type*} {l : ℕ} : MultiChar α l → BwtChar α
  | .hash _ => .hash
  | .dollar => .dollar
  | .char a => .char a

/-- Embed sentinel-terminated symbols `WithBot α` into the collapsed BWT alphabet `BwtChar α`. -/
@[expose] def embedTermBwt {α : Type*} : WithBot α → BwtChar α
  | ⊥ => .dollar
  | (a : α) => .char a

@[simp] theorem embedTerm_bot {α : Type*} {l : ℕ} :
    embedTerm (⊥ : WithBot α) = (MultiChar.dollar : MultiChar α l) := rfl

@[simp] theorem embedTerm_coe {α : Type*} {l : ℕ} (a : α) :
    embedTerm (a : WithBot α) = (MultiChar.char a : MultiChar α l) := rfl

@[simp] theorem collapseHash_hash {α : Type*} {l : ℕ} (i : Fin l) :
    collapseHash (MultiChar.hash i : MultiChar α l) = BwtChar.hash := rfl

@[simp] theorem collapseHash_dollar {α : Type*} {l : ℕ} :
    collapseHash (MultiChar.dollar : MultiChar α l) = BwtChar.dollar := rfl

@[simp] theorem collapseHash_char {α : Type*} {l : ℕ} (a : α) :
    collapseHash (MultiChar.char a : MultiChar α l) = BwtChar.char a := rfl

@[simp] theorem collapseHash_embedTerm {α : Type*} {l : ℕ} (x : WithBot α) :
    collapseHash (embedTerm (l := l) x) = embedTermBwt x := by
  cases x <;> rfl

@[simp] theorem embedTermBwt_bot {α : Type*} :
    embedTermBwt (⊥ : WithBot α) = BwtChar.dollar := rfl

@[simp] theorem embedTermBwt_coe {α : Type*} (a : α) :
    embedTermBwt (a : WithBot α) = BwtChar.char a := rfl

/-- Every `#_i` is strictly smaller than any embedded symbol from `WithBot α`. -/
theorem hash_lt_embedTerm {α : Type*} [LinearOrder α] {l : ℕ} (i : Fin l) (x : WithBot α) :
    MultiChar.hash i < embedTerm (l := l) x := by
  cases x <;> simp

/-- Embedding `WithBot α` into `MultiChar α l` is strictly monotone. -/
theorem strictMono_embedTerm {α : Type*} [LinearOrder α] {l : ℕ} :
    StrictMono (embedTerm (α := α) (l := l)) := by
  intro x y hxy
  cases x with
  | bot =>
    cases y with
    | bot => exact absurd hxy (lt_irrefl _)
    | coe b => exact MultiChar.dollar_lt_char b
  | coe a =>
    cases y with
    | bot => exact absurd hxy not_lt_bot
    | coe b => exact MultiChar.char_lt_char_iff.mpr (WithBot.coe_lt_coe.mp hxy)

/-- `embedTerm` is injective. -/
theorem injective_embedTerm {α : Type*} {l : ℕ} :
    Function.Injective (embedTerm (α := α) (l := l)) := by
  intro x y h
  cases x <;> cases y <;> cases h
  · rfl
  · rfl

/-- `embedTermBwt` is injective. -/
theorem injective_embedTermBwt {α : Type*} :
    Function.Injective (embedTermBwt (α := α)) := by
  intro x y h
  cases x <;> cases y <;> cases h
  · rfl
  · rfl

end Alphabets

section SingleString

variable {α : Type*}

/-- Append the unique smallest sentinel `⊥` (`$`) to `S : List α` (`main.tex:394`). -/
def termString (S : List α) : List (WithBot α) :=
  S.map WithBot.some ++ [⊥]

@[simp] theorem length_termString (S : List α) : (termString S).length = S.length + 1 := by
  simp [termString]

theorem termString_ne_nil (S : List α) : termString S ≠ [] := by
  simp [termString]

theorem getElem_termString_lt (S : List α) {i : ℕ} (hi : i < S.length) :
    (termString S)[i]'(by simp; omega) = WithBot.some S[i] := by
  simp [termString, List.getElem_append_left, hi]

@[simp] theorem getElem_termString_length (S : List α) :
    (termString S)[S.length]'(by simp) = ⊥ := by
  simp [termString]

theorem getElem_termString_ne_bot (S : List α) {i : ℕ} (hi : i < S.length) :
    (termString S)[i]'(by simp; omega) ≠ ⊥ := by
  rw [getElem_termString_lt S hi]
  exact WithBot.coe_ne_bot

/-- Extended integer indexing `S[q]` with `S[-1] = S[n] = $` (`main.tex:394`). -/
def charAtInt (S : List α) (q : ℤ) : WithBot α :=
  if h : 0 ≤ q ∧ q < S.length then WithBot.some (S[q.toNat]'(by omega)) else ⊥

theorem charAtInt_neg_one (S : List α) : charAtInt S (-1) = ⊥ := by
  simp [charAtInt]

theorem charAtInt_of_nat_lt (S : List α) {q : ℕ} (hq : q < S.length) :
    charAtInt S q = WithBot.some S[q] := by
  have h : (0 : ℤ) ≤ q ∧ (q : ℤ) < S.length := ⟨Int.natCast_nonneg q, Int.ofNat_lt.mpr hq⟩
  simp [charAtInt, h]

theorem charAtInt_length (S : List α) : charAtInt S S.length = ⊥ := by
  simp [charAtInt]

theorem charAtInt_eq_getElem_termString (S : List α) {q : ℕ} (hq : q ≤ S.length) :
    charAtInt S q = (termString S)[q]'(by simp; omega) := by
  rcases hq.lt_or_eq with hlt | rfl
  · rw [charAtInt_of_nat_lt S hlt, getElem_termString_lt S hlt]
  · rw [charAtInt_length, getElem_termString_length]

theorem charAtInt_eq_getElem_termString_mod (S : List α) {q : ℤ}
    (hq1 : -1 ≤ q) (hq2 : q < S.length) :
    charAtInt S q =
      (termString S)[if q = -1 then S.length else q.toNat]'(by
        split_ifs
        · simp
        · simp; omega) := by
  by_cases hneg : q = -1
  · subst hneg
    simp [charAtInt_neg_one]
  · have hq0 : 0 ≤ q := by omega
    have hlt : q.toNat < S.length := by omega
    have hqcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
    simp only [hneg, ↓reduceIte]
    rw [getElem_termString_lt S hlt, ← charAtInt_of_nat_lt S hlt, hqcast]

/-- Two distinct suffixes of `termString S` never have one as a prefix of the other, because the
sentinel `⊥` occurs only at the final index `S.length`. -/
theorem termString_drop_ne_append_of_ne (S : List α) {i j : ℕ}
    (hi : i ≤ S.length) (hj : j ≤ S.length) (hij : i ≠ j) :
    ¬ ((termString S).drop i <+: (termString S).drop j) := by
  rintro ⟨t, ht⟩
  have hlen := congrArg List.length ht
  simp only [List.length_append, List.length_drop, length_termString] at hlen
  have hji : j < i := by omega
  have hidx : S.length - i < ((termString S).drop i).length := by simp; omega
  have h1 : ((termString S).drop i)[S.length - i]'hidx = ⊥ := by
    rw [List.getElem_drop]
    have heq : i + (S.length - i) = S.length := by omega
    simp [heq]
  have h2 : ((termString S).drop j)[S.length - i]'(by simp; omega) =
      ((termString S).drop i ++ t)[S.length - i]'(by rw [ht]; simp; omega) := by
    simp [ht]
  rw [List.getElem_append_left hidx, h1, List.getElem_drop] at h2
  exact getElem_termString_ne_bot S (i := j + (S.length - i)) (by omega) h2

variable [LinearOrder α]

/-- The suffix array `SA(S)` of the sentinel-terminated string `termString S`, using `Cslib`'s
`suffixArray` (`main.tex:396`). -/
def saOfString (S : List α) : List ℕ :=
  suffixArray (termString S)

/-- `saOfString S` satisfies `Cslib`'s `IsSuffixArray` specification for `termString S`. -/
theorem isSuffixArray_saOfString (S : List α) : IsSuffixArray (termString S) (saOfString S) :=
  isSuffixArray_suffixArray (termString S)

@[simp] theorem length_saOfString (S : List α) : (saOfString S).length = S.length + 1 := by
  rw [(isSuffixArray_saOfString S).length_eq, length_termString]

/-- The sentinel suffix `S[n..] = [$]` is strictly smaller than every suffix starting at `i < n`. -/
theorem termString_drop_length_lt (S : List α) {i : ℕ} (hi : i < S.length) :
    (termString S).drop S.length < (termString S).drop i := by
  have h1 : (termString S).drop S.length = [⊥] := by
    simp [termString]
  have h2 : (termString S).drop i =
      (termString S)[i]'(by simp; omega) :: (termString S).drop (i + 1) :=
    List.drop_eq_getElem_cons (by simp; omega)
  rw [h1, h2, getElem_termString_lt S hi]
  exact List.Lex.rel (WithBot.bot_lt_coe S[i])

/-- No suffix of `termString S` is strictly smaller than the sentinel suffix `S[n..]`. -/
theorem not_termString_drop_lt_length (S : List α) {i : ℕ} (hi : i ≤ S.length) :
    ¬ (termString S).drop i < (termString S).drop S.length := by
  rcases hi.lt_or_eq with hlt | rfl
  · exact lt_asymm (termString_drop_length_lt S hlt)
  · exact lt_irrefl _

/-- Entry `0` of `SA(S)` is `n = S.length`, the position of `$` (`main.tex:662`). -/
theorem getElem_saOfString_zero (S : List α) :
    (saOfString S)[0]'(by simp) = S.length := by
  have hsa := isSuffixArray_saOfString S
  have h0lt : (saOfString S)[0]'(by simp) < S.length + 1 := by
    simpa [length_termString] using hsa.getElem_lt (r := 0) (by simp)
  by_contra hne
  have hlt : (saOfString S)[0]'(by simp) < S.length := by omega
  obtain ⟨r, hr, hreq⟩ := hsa.exists_getElem_eq (i := S.length) (by simp)
  have hrpos : 0 < r := by
    by_contra hr0
    have : r = 0 := by omega
    subst this
    exact hne hreq
  have hdrop := hsa.drop_lt_drop hrpos hr
  rw [hreq] at hdrop
  exact not_termString_drop_lt_length S (by omega) hdrop

/-- The Burrows–Wheeler transform `BWT(S)` defined from `SA(S)` by
`BWT(S)[i] = S[SA(S)[i] - 1]` (wrapping `0 - 1` to `n`) (`main.tex:402`). -/
def bwtOfString (S : List α) : List (WithBot α) :=
  (saOfString S).map fun p : ℕ ↦ charAtInt S ((p : ℤ) - 1)

@[simp] theorem length_bwtOfString (S : List α) : (bwtOfString S).length = S.length + 1 := by
  simp [bwtOfString]

theorem getElem_bwtOfString (S : List α) {i : ℕ} (hi : i < S.length + 1) :
    (bwtOfString S)[i]'(by simp; omega) =
      charAtInt S (((saOfString S)[i]'(by simp; omega) : ℤ) - 1) := by
  simp [bwtOfString]

end SingleString

section PartitionDefs

variable {α : Type*} [LinearOrder α]

/-- Prefix `PSA(S) = SA(S)[0..k]` of length `k + 1` of the suffix array of `S` (`main.tex:412`). -/
def psaList (S : List α) (k : ℕ) : List ℕ :=
  (saOfString S).take (k + 1)

@[simp] theorem length_psaList (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    (psaList S k).length = k + 1 := by
  simp [psaList]
  omega

/-- Entry `j` of `PSA(S)` for `j : Fin (k + 1)` (`main.tex:412`). -/
def psaVal (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) : ℕ :=
  (saOfString S)[j.val]'(by simp; omega)

theorem psaVal_eq_getElem_saOfString (S : List α) {k : ℕ} (hk : k ≤ S.length)
    (j : Fin (k + 1)) :
    psaVal S hk j = (saOfString S)[j.val]'(by simp; omega) := by rfl

theorem psaVal_eq_getElem_psaList (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) :
    psaVal S hk j = (psaList S k)[j.val]'(by rw [length_psaList S hk]; exact j.isLt) := by
  simp [psaVal, psaList]

theorem psaVal_le_length (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) :
    psaVal S hk j ≤ S.length := by
  have h := (isSuffixArray_saOfString S).getElem_lt (r := j.val) (by simp; omega)
  simp only [length_termString] at h
  exact Nat.lt_succ_iff.mp h

theorem psaVal_zero (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    psaVal S hk ⟨0, Nat.succ_pos k⟩ = S.length :=
  getElem_saOfString_zero S

theorem psaVal_injective (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    Function.Injective (psaVal S hk) := by
  intro i j hij
  apply Fin.ext
  exact ((isSuffixArray_saOfString S).getElem_eq_getElem_iff
    (r := i.val) (r' := j.val) (by simp; omega) (by simp; omega)).mp hij

theorem mem_psaList_iff (S : List α) {k : ℕ} (hk : k ≤ S.length) {t : ℕ} :
    t ∈ psaList S k ↔ ∃ j : Fin (k + 1), psaVal S hk j = t := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [length_psaList S hk] at hi
    exact ⟨⟨i, hi⟩, psaVal_eq_getElem_psaList S hk ⟨i, hi⟩⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.val, by rw [length_psaList S hk]; exact j.isLt,
      (psaVal_eq_getElem_psaList S hk j).symm⟩

theorem length_mem_psaList (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    S.length ∈ psaList S k :=
  (mem_psaList_iff S hk).mpr ⟨⟨0, Nat.succ_pos k⟩, psaVal_zero S hk⟩

/-- `PSA(S)` is downward-closed in suffix order: any suffix strictly smaller than a suffix in
`PSA(S)` also lies in `PSA(S)`. -/
theorem mem_psaList_of_drop_lt (S : List α) {k : ℕ} (hk : k ≤ S.length) {p q : ℕ}
    (hp : p ≤ S.length) (hq : q ∈ psaList S k)
    (hlt : (termString S).drop p < (termString S).drop q) :
    p ∈ psaList S k := by
  have hsa := isSuffixArray_saOfString S
  obtain ⟨j, rfl⟩ := (mem_psaList_iff S hk).mp hq
  obtain ⟨r, hr, hrp⟩ := hsa.exists_getElem_eq (i := p) (by simp; omega)
  have hrlt : r < j.val :=
    (hsa.lt_iff_drop_lt hr (by simp; omega)).mpr (by simpa [psaVal, hrp] using hlt)
  exact (mem_psaList_iff S hk).mpr ⟨⟨r, by omega⟩, by simpa [psaVal] using hrp⟩

/-- Candidate predecessor set `{-1} ∪ {t ∈ PSA(S) | t ≤ PSA(S)[j] - 1}` (`main.tex:420`). -/
def omegaSet (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) : Finset ℤ :=
  insert (-1 : ℤ)
    ((Finset.univ.image fun i : Fin (k + 1) ↦ (psaVal S hk i : ℤ)).filter
      (· < (psaVal S hk j : ℤ)))

/-- Predecessor index `Ω(j) = max ({-1} ∪ {t ∈ PSA(S) | t ≤ PSA(S)[j] - 1})` (`main.tex:420`). -/
def omegaPred (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) : ℤ :=
  (omegaSet S hk j).max' (Finset.insert_nonempty _ _)

theorem neg_one_le_omegaPred (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) :
    -1 ≤ omegaPred S hk j :=
  Finset.le_max' (omegaSet S hk j) (-1) (Finset.mem_insert_self _ _)

theorem omegaPred_lt_psaVal (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) :
    omegaPred S hk j < (psaVal S hk j : ℤ) := by
  have hmem := Finset.max'_mem (omegaSet S hk j) (Finset.insert_nonempty _ _)
  simp only [omegaSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and] at hmem
  rcases hmem with h | ⟨_, hlt⟩
  · rw [show omegaPred S hk j = -1 from h]
    exact Int.lt_of_lt_of_le (by decide : (-1 : ℤ) < 0) (Int.natCast_nonneg _)
  · exact hlt

theorem omegaPred_eq_neg_one_or_mem (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) :
    omegaPred S hk j = -1 ∨ ∃ i : Fin (k + 1), (psaVal S hk i : ℤ) = omegaPred S hk j := by
  have hmem := Finset.max'_mem (omegaSet S hk j) (Finset.insert_nonempty _ _)
  simp only [omegaSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and] at hmem
  rcases hmem with h | ⟨⟨i, hi⟩, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, hi⟩

theorem psaVal_le_omegaPred_of_lt (S : List α) {k : ℕ} (hk : k ≤ S.length)
    {i j : Fin (k + 1)} (hij : psaVal S hk i < psaVal S hk j) :
    (psaVal S hk i : ℤ) ≤ omegaPred S hk j := by
  apply Finset.le_max' (omegaSet S hk j)
  simp only [omegaSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact Or.inr ⟨⟨i, rfl⟩, Int.ofNat_lt.mpr hij⟩

theorem le_omegaPred_of_mem_or_neg_one (S : List α) {k : ℕ} (hk : k ≤ S.length)
    {j : Fin (k + 1)} {q : ℤ} (hqlt : q < (psaVal S hk j : ℤ))
    (hq : (∃ i : Fin (k + 1), (psaVal S hk i : ℤ) = q) ∨ q = -1) :
    q ≤ omegaPred S hk j := by
  rcases hq with ⟨i, rfl⟩ | rfl
  · exact psaVal_le_omegaPred_of_lt S hk (Int.ofNat_lt.mp hqlt)
  · exact neg_one_le_omegaPred S hk j

/-- No entry of `PSA(S)` lies strictly between `Ω(j)` and `PSA(S)[j]`. -/
theorem not_omegaPred_lt_psaVal_lt (S : List α) {k : ℕ} (hk : k ≤ S.length)
    {i j : Fin (k + 1)} (h1 : omegaPred S hk j < (psaVal S hk i : ℤ))
    (h2 : (psaVal S hk i : ℤ) < (psaVal S hk j : ℤ)) : False := by
  have hle := psaVal_le_omegaPred_of_lt S hk (Int.ofNat_lt.mp h2)
  omega

/-- Length `|W_j| = PSA(S)[j] - Ω(j)` of the `j`-th partitioned word (`main.tex:421`). -/
def wordLen (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) : ℕ :=
  ((psaVal S hk j : ℤ) - omegaPred S hk j).toNat

theorem wordLen_pos (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) :
    0 < wordLen S hk j := by
  have h := omegaPred_lt_psaVal S hk j
  simp only [wordLen]
  omega

theorem wordLen_cast (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) :
    (wordLen S hk j : ℤ) = (psaVal S hk j : ℤ) - omegaPred S hk j := by
  have h := omegaPred_lt_psaVal S hk j
  simp only [wordLen]
  omega

/-- The `j`-th partitioned word `W_j = S[Ω(j), PSA(S)[j] - 1]` (`main.tex:421`). -/
def partWord (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) : List (WithBot α) :=
  List.ofFn fun r : Fin (wordLen S hk j) ↦ charAtInt S (omegaPred S hk j + r.val)

@[simp] theorem length_partWord (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) :
    (partWord S hk j).length = wordLen S hk j := by
  simp [partWord]

theorem getElem_partWord (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1))
    {r : ℕ} (hr : r < wordLen S hk j) :
    (partWord S hk j)[r]'(by simp [hr]) = charAtInt S (omegaPred S hk j + r) := by
  simp [partWord]

/-- The `#_j`-terminated partitioned word `W'_j = W_j + #_j` (`main.tex:673`). -/
def termPartWord (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) :
    List (MultiChar α (k + 1)) :=
  (partWord S hk j).map embedTerm ++ [.hash j]

@[simp] theorem length_termPartWord (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1)) :
    (termPartWord S hk j).length = wordLen S hk j + 1 := by
  simp [termPartWord]

theorem getElem_termPartWord_lt (S : List α) {k : ℕ} (hk : k ≤ S.length) (j : Fin (k + 1))
    {r : ℕ} (hr : r < wordLen S hk j) :
    (termPartWord S hk j)[r]'(by simp; omega) =
      embedTerm (charAtInt S (omegaPred S hk j + r)) := by
  simp [termPartWord, List.getElem_append_left, hr, getElem_partWord]

@[simp] theorem getElem_termPartWord_last (S : List α) {k : ℕ} (hk : k ≤ S.length)
    (j : Fin (k + 1)) :
    (termPartWord S hk j)[wordLen S hk j]'(by simp) = .hash j := by
  simp [termPartWord]

/-- Every integer position `q` with `-1 ≤ q < n` belongs to a unique partition interval
`[Ω(j), PSA(S)[j] - 1]` (`main.tex:423`). -/
theorem existsUnique_interval_of_int (S : List α) {k : ℕ} (hk : k ≤ S.length) {q : ℤ}
    (hq1 : -1 ≤ q) (hq2 : q < S.length) :
    ∃! j : Fin (k + 1), omegaPred S hk j ≤ q ∧ q < (psaVal S hk j : ℤ) := by
  let U : Finset (Fin (k + 1)) := Finset.univ.filter fun j ↦ q < (psaVal S hk j : ℤ)
  have hU : U.Nonempty := by
    refine ⟨⟨0, Nat.succ_pos k⟩, ?_⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, psaVal_zero]
    exact hq2
  obtain ⟨j₀, hj₀U, hj₀min⟩ := U.exists_min_image (psaVal S hk) hU
  have hj₀_gt : q < (psaVal S hk j₀ : ℤ) := (Finset.mem_filter.mp hj₀U).2
  have hj₀_le : omegaPred S hk j₀ ≤ q := by
    by_contra hlt
    push Not at hlt
    rcases omegaPred_eq_neg_one_or_mem S hk j₀ with hneg | ⟨i, hi⟩
    · omega
    · have hiU : i ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hmin := hj₀min i hiU
      have hlt' := omegaPred_lt_psaVal S hk j₀
      omega
  refine ⟨j₀, ⟨hj₀_le, hj₀_gt⟩, fun j ⟨hj1, hj2⟩ ↦ ?_⟩
  have hjU : j ∈ U := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj2
  have hle : psaVal S hk j₀ ≤ psaVal S hk j := hj₀min j hjU
  rcases hle.lt_or_eq with hlt | heq
  · have h1 := psaVal_le_omegaPred_of_lt S hk hlt
    omega
  · exact psaVal_injective S hk heq.symm

/-- Word index `word(q)` for integer positions `-1 ≤ q < n` (`main.tex:423`). -/
def wordInt (S : List α) {k : ℕ} (hk : k ≤ S.length) (q : ℤ) : Fin (k + 1) :=
  ((List.finRange (k + 1)).find? fun j ↦
    decide (omegaPred S hk j ≤ q ∧ q < (psaVal S hk j : ℤ))).getD ⟨0, Nat.succ_pos k⟩

/-- In-word offset `position(q) = q - Ω(word(q))` for integer positions `-1 ≤ q < n`
(`main.tex:423`). -/
def posInt (S : List α) {k : ℕ} (hk : k ≤ S.length) (q : ℤ) : ℕ :=
  (q - omegaPred S hk (wordInt S hk q)).toNat

/-- Word index `word(q)` extended to `0 ≤ q ≤ n` by `word(n) = word(-1)` (`main.tex:423`). -/
def wordNat (S : List α) {k : ℕ} (hk : k ≤ S.length) (q : ℕ) : Fin (k + 1) :=
  if q = S.length then wordInt S hk (-1) else wordInt S hk (q : ℤ)

/-- In-word offset `position(q)` extended to `0 ≤ q ≤ n` by `position(n) = position(-1)`
(`main.tex:423`). -/
def posNat (S : List α) {k : ℕ} (hk : k ≤ S.length) (q : ℕ) : ℕ :=
  if q = S.length then posInt S hk (-1) else posInt S hk (q : ℤ)

theorem wordInt_spec (S : List α) {k : ℕ} (hk : k ≤ S.length) {q : ℤ}
    (hq1 : -1 ≤ q) (hq2 : q < S.length) :
    omegaPred S hk (wordInt S hk q) ≤ q ∧ q < (psaVal S hk (wordInt S hk q) : ℤ) := by
  obtain ⟨j, hj, _⟩ := existsUnique_interval_of_int S hk hq1 hq2
  let pred : Fin (k + 1) → Bool :=
    fun i ↦ decide (omegaPred S hk i ≤ q ∧ q < (psaVal S hk i : ℤ))
  have hsome : ∃ j', (List.finRange (k + 1)).find? pred = some j' := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨j, List.mem_finRange j, decide_eq_true hj⟩
  obtain ⟨j', hj'⟩ := hsome
  have hp : omegaPred S hk j' ≤ q ∧ q < (psaVal S hk j' : ℤ) :=
    of_decide_eq_true (List.find?_some (p := pred) hj')
  have hEq : wordInt S hk q = j' := by
    simp only [wordInt]
    change ((List.finRange (k + 1)).find? pred).getD _ = j'
    rw [hj']
    rfl
  rw [hEq]
  exact hp

theorem wordInt_eq_iff (S : List α) {k : ℕ} (hk : k ≤ S.length) {q : ℤ}
    (hq1 : -1 ≤ q) (hq2 : q < S.length) (j : Fin (k + 1)) :
    wordInt S hk q = j ↔ omegaPred S hk j ≤ q ∧ q < (psaVal S hk j : ℤ) := by
  constructor
  · rintro rfl
    exact wordInt_spec S hk hq1 hq2
  · intro hj
    obtain ⟨j₀, _, huniq⟩ := existsUnique_interval_of_int S hk hq1 hq2
    exact (huniq _ (wordInt_spec S hk hq1 hq2)).trans (huniq _ hj).symm

theorem posInt_cast (S : List α) {k : ℕ} (hk : k ≤ S.length) {q : ℤ}
    (hq1 : -1 ≤ q) (hq2 : q < S.length) :
    (posInt S hk q : ℤ) = q - omegaPred S hk (wordInt S hk q) := by
  have h := (wordInt_spec S hk hq1 hq2).1
  simp only [posInt]
  omega

theorem posInt_lt_wordLen (S : List α) {k : ℕ} (hk : k ≤ S.length) {q : ℤ}
    (hq1 : -1 ≤ q) (hq2 : q < S.length) :
    posInt S hk q < wordLen S hk (wordInt S hk q) := by
  have hspec := wordInt_spec S hk hq1 hq2
  have hpos := posInt_cast S hk hq1 hq2
  have hlen := wordLen_cast S hk (wordInt S hk q)
  omega

theorem wordNat_length (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    wordNat S hk S.length = wordInt S hk (-1) := by
  simp [wordNat]

theorem posNat_length (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    posNat S hk S.length = posInt S hk (-1) := by
  simp [posNat]

theorem wordNat_of_lt (S : List α) {k : ℕ} (hk : k ≤ S.length) {q : ℕ} (hq : q < S.length) :
    wordNat S hk q = wordInt S hk q := by
  simp [wordNat, Nat.ne_of_lt hq]

theorem posNat_of_lt (S : List α) {k : ℕ} (hk : k ≤ S.length) {q : ℕ} (hq : q < S.length) :
    posNat S hk q = posInt S hk q := by
  simp [posNat, Nat.ne_of_lt hq]

theorem posNat_lt_wordLen (S : List α) {k : ℕ} (hk : k ≤ S.length) {q : ℕ} (hq : q ≤ S.length) :
    posNat S hk q < wordLen S hk (wordNat S hk q) := by
  rcases hq.lt_or_eq with hlt | rfl
  · rw [posNat_of_lt S hk hlt, wordNat_of_lt S hk hlt]
    exact posInt_lt_wordLen S hk (by omega) (by omega)
  · rw [posNat_length, wordNat_length]
    exact posInt_lt_wordLen S hk le_rfl (by omega)

/-- The sum of all partitioned word lengths `∑ |W_j|` equals `n + 1 = |termString S|`. -/
theorem sum_wordLen (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    ∑ j : Fin (k + 1), wordLen S hk j = S.length + 1 := by
  have hbij : ∀ q : Fin (S.length + 1),
      (⟨wordNat S hk q.val, posNat S hk q.val⟩ : (_ : Fin (k + 1)) × ℕ) ∈
        (Finset.univ : Finset (Fin (k + 1))).sigma fun j ↦ Finset.range (wordLen S hk j) := by
    intro q
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and]
    exact posNat_lt_wordLen S hk (Nat.lt_succ_iff.mp q.isLt)
  have hcard := Finset.card_bij
    (s := (Finset.univ : Finset (Fin (S.length + 1))))
    (t := (Finset.univ : Finset (Fin (k + 1))).sigma fun j ↦ Finset.range (wordLen S hk j))
    (i := fun q _ ↦ ⟨wordNat S hk q.val, posNat S hk q.val⟩)
    (fun q _ ↦ hbij q)
    (by
      intro q1 _ q2 _ heq
      have hpair : wordNat S hk q1.val = wordNat S hk q2.val ∧
          posNat S hk q1.val = posNat S hk q2.val := by
        simpa only [Sigma.mk.injEq, heq_eq_eq] using heq
      obtain ⟨hw, hp⟩ := hpair
      let f : Fin (S.length + 1) → ℤ := fun q ↦ if q.val = S.length then -1 else (q.val : ℤ)
      have hf : ∀ q : Fin (S.length + 1),
          f q = omegaPred S hk (wordNat S hk q.val) + (posNat S hk q.val : ℤ) := by
        intro q
        by_cases hq : q.val = S.length
        · simp only [f, hq, ↓reduceIte, wordNat_length, posNat_length]
          have := posInt_cast S hk (q := -1) le_rfl (by omega)
          omega
        · have hlt : q.val < S.length := by omega
          simp only [f, hq, ↓reduceIte, wordNat_of_lt S hk hlt, posNat_of_lt S hk hlt]
          have := posInt_cast S hk (q := q.val) (by omega) (by omega)
          omega
      have hfEq : f q1 = f q2 := by rw [hf q1, hf q2, hw, hp]
      apply Fin.ext
      by_cases h1 : q1.val = S.length <;> by_cases h2 : q2.val = S.length <;>
        simp [f, h1, h2] at hfEq <;> omega)
    (by
      rintro ⟨j, p⟩ hjp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hjp
      let qInt : ℤ := omegaPred S hk j + p
      have hq1 : -1 ≤ qInt := by
        have := neg_one_le_omegaPred S hk j
        omega
      have hq2 : qInt < S.length := by
        have hlen := wordLen_cast S hk j
        have hpsa := psaVal_le_length S hk j
        omega
      have hjEq : wordInt S hk qInt = j :=
        (wordInt_eq_iff S hk hq1 hq2 j).mpr
          ⟨by omega, by have := wordLen_cast S hk j; omega⟩
      have hpEq : posInt S hk qInt = p := by
        have hpc := posInt_cast S hk hq1 hq2
        rw [hjEq] at hpc
        omega
      by_cases hneg : qInt = -1
      · refine ⟨⟨S.length, Nat.lt_succ_self _⟩, Finset.mem_univ _, ?_⟩
        ext
        · simp [wordNat_length, ← hneg, hjEq]
        · simp [posNat_length, ← hneg, hpEq]
      · have hq0 : 0 ≤ qInt := by omega
        have hqlt : qInt.toNat < S.length := by omega
        have hqcast : (qInt.toNat : ℤ) = qInt := Int.toNat_of_nonneg hq0
        refine ⟨⟨qInt.toNat, by omega⟩, Finset.mem_univ _, ?_⟩
        ext
        · simp [wordNat_of_lt S hk hqlt, hqcast, hjEq]
        · simp [posNat_of_lt S hk hqlt, hqcast, hpEq])
  simpa [Finset.card_sigma] using hcard.symm

end PartitionDefs

section MultiString

variable {β : Type*}

/-- All `(document, position)` pairs `(d, p)` with `p < (W d).length` in a collection `W`. -/
def allDocPositions {l : ℕ} (W : Fin l → List β) : List (Fin l × ℕ) :=
  (List.finRange l).flatMap fun d ↦ (List.range (W d).length).map (d, ·)

theorem length_allDocPositions {l : ℕ} (W : Fin l → List β) :
    (allDocPositions W).length = ∑ d : Fin l, (W d).length := by
  simp [allDocPositions, List.length_flatMap, Fin.sum_univ_def]

theorem mem_allDocPositions_iff {l : ℕ} (W : Fin l → List β) (x : Fin l × ℕ) :
    x ∈ allDocPositions W ↔ x.2 < (W x.1).length := by
  rcases x with ⟨d, p⟩
  simp [allDocPositions]

theorem nodup_allDocPositions {l : ℕ} (W : Fin l → List β) : (allDocPositions W).Nodup := by
  rw [allDocPositions, List.nodup_flatMap]
  refine ⟨fun d _ ↦ List.nodup_range.map (fun _ _ h ↦ (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange l).imp_of_mem fun {d₁ d₂} _ _ hne x hx₁ hx₂ ↦ ?_
  simp only [List.mem_map, List.mem_range] at hx₁ hx₂
  rcases hx₁ with ⟨_, _, rfl⟩
  rcases hx₂ with ⟨_, _, h⟩
  exact hne (Prod.mk.inj h).1.symm

/-- Specification of the multi-string document array `DA(W)` and suffix array `SA(W)`:
`da.zip sa` is a permutation of `allDocPositions W` sorted in strictly increasing lexicographic
order of the suffixes `(W d).drop p` (`main.tex:396`). -/
structure IsMultiSuffixArray [LinearOrder β] {l : ℕ} (W : Fin l → List β)
    (da : List (Fin l)) (sa : List ℕ) : Prop where
  /-- Document and suffix arrays have equal length. -/
  length_eq : da.length = sa.length
  /-- Every `(document, position)` pair appears exactly once. -/
  perm : (da.zip sa).Perm (allDocPositions W)
  /-- Suffixes strictly increase in lexicographic order. -/
  sorted : (da.zip sa).Pairwise fun x y ↦ (W x.1).drop x.2 < (W y.1).drop y.2

theorem IsMultiSuffixArray.unique [LinearOrder β] {l : ℕ} {W : Fin l → List β}
    {da₁ da₂ : List (Fin l)} {sa₁ sa₂ : List ℕ}
    (h₁ : IsMultiSuffixArray W da₁ sa₁) (h₂ : IsMultiSuffixArray W da₂ sa₂) :
    da₁ = da₂ ∧ sa₁ = sa₂ := by
  have hzip : da₁.zip sa₁ = da₂.zip sa₂ :=
    List.Perm.eq_of_pairwise (le := fun x y ↦ (W x.1).drop x.2 < (W y.1).drop y.2)
      (fun _ _ _ _ hab hba ↦ absurd (lt_trans hab hba) (lt_irrefl _))
      h₁.sorted h₂.sorted (h₁.perm.trans h₂.perm.symm)
  have h1 := congrArg (List.map Prod.fst) hzip
  have h2 := congrArg (List.map Prod.snd) hzip
  rw [List.map_fst_zip (le_of_eq h₁.length_eq), List.map_fst_zip (le_of_eq h₂.length_eq)] at h1
  rw [List.map_snd_zip (le_of_eq h₁.length_eq.symm),
    List.map_snd_zip (le_of_eq h₂.length_eq.symm)] at h2
  exact ⟨h1, h2⟩

/-- Computable reference construction of the combined multi-string suffix/document array by
sorting `allDocPositions W` by suffix order. -/
def multiSuffixArray [LinearOrder β] {l : ℕ} (W : Fin l → List β) : List (Fin l × ℕ) :=
  (allDocPositions W).mergeSort fun x y ↦ decide ((W x.1).drop x.2 ≤ (W y.1).drop y.2)

/-- Document array `DA(W)` extracted from `multiSuffixArray W` (`main.tex:396`). -/
def docArray [LinearOrder β] {l : ℕ} (W : Fin l → List β) : List (Fin l) :=
  (multiSuffixArray W).map Prod.fst

/-- Suffix array `SA(W)` extracted from `multiSuffixArray W` (`main.tex:396`). -/
def sufArray [LinearOrder β] {l : ℕ} (W : Fin l → List β) : List ℕ :=
  (multiSuffixArray W).map Prod.snd

theorem docArray_eq_map_fst [LinearOrder β] {l : ℕ} (W : Fin l → List β) :
    docArray W = (multiSuffixArray W).map Prod.fst := by rfl

theorem sufArray_eq_map_snd [LinearOrder β] {l : ℕ} (W : Fin l → List β) :
    sufArray W = (multiSuffixArray W).map Prod.snd := by rfl

theorem getElem_docArray [LinearOrder β] {l : ℕ} (W : Fin l → List β) {i : ℕ}
    (hi : i < (docArray W).length) :
    (docArray W)[i]'hi = ((multiSuffixArray W)[i]'(by simpa [docArray] using hi)).1 := by
  simp [docArray]

theorem getElem_sufArray [LinearOrder β] {l : ℕ} (W : Fin l → List β) {i : ℕ}
    (hi : i < (sufArray W).length) :
    (sufArray W)[i]'hi = ((multiSuffixArray W)[i]'(by simpa [sufArray] using hi)).2 := by
  simp [sufArray]

theorem zip_docArray_sufArray [LinearOrder β] {l : ℕ} (W : Fin l → List β) :
    (docArray W).zip (sufArray W) = multiSuffixArray W := by
  unfold docArray sufArray
  induction multiSuffixArray W with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- When all suffixes of `W` are pairwise distinct, `docArray W` and `sufArray W` satisfy
`IsMultiSuffixArray W`. -/
theorem isMultiSuffixArray_multiSuffixArray [LinearOrder β] {l : ℕ} (W : Fin l → List β)
    (hdist : ∀ x y : Fin l × ℕ, x ∈ allDocPositions W → y ∈ allDocPositions W →
      x ≠ y → (W x.1).drop x.2 ≠ (W y.1).drop y.2) :
    IsMultiSuffixArray W (docArray W) (sufArray W) := by
  have hperm : (multiSuffixArray W).Perm (allDocPositions W) := List.mergeSort_perm _ _
  refine ⟨by simp [docArray, sufArray], ?_, ?_⟩
  · simpa [zip_docArray_sufArray] using hperm
  · rw [zip_docArray_sufArray]
    have hle := List.pairwise_mergeSort (l := allDocPositions W)
      (le := fun x y ↦ decide ((W x.1).drop x.2 ≤ (W y.1).drop y.2))
      (fun _ _ _ hab hbc ↦
        decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b ↦ by simp [le_total ((W a.1).drop a.2) ((W b.1).drop b.2)])
    refine (hle.and (hperm.nodup_iff.mpr (nodup_allDocPositions W))).imp_of_mem
      fun {x y} hx hy ⟨hxy, hne⟩ ↦ lt_of_le_of_ne (of_decide_eq_true hxy) ?_
    exact hdist x y (hperm.subset hx) (hperm.subset hy) hne

/-- Preceding cyclic character `W_d[(p - 1) mod |W_d|]` in a nonempty word `W_d`. -/
def prevCharInWord (w : List β) (p : ℕ) (hw : 0 < w.length) : β :=
  if h : 0 < p ∧ p ≤ w.length then
    w[p - 1]'(by omega)
  else
    w[w.length - 1]'(by omega)

theorem prevCharInWord_zero (w : List β) (hw : 0 < w.length) :
    prevCharInWord w 0 hw = w[w.length - 1]'(by omega) := by
  simp [prevCharInWord]

theorem prevCharInWord_of_pos (w : List β) {p : ℕ} (hp0 : 0 < p) (hple : p ≤ w.length)
    (hw : 0 < w.length) :
    prevCharInWord w p hw = w[p - 1]'(by omega) := by
  have h : 0 < p ∧ p ≤ w.length := ⟨hp0, hple⟩
  simp [prevCharInWord, h]

/-- Multi-string Burrows–Wheeler transform before collapsing `#_i` to `#`:
entry `i` is `W_{DA[i]}[(SA[i] - 1) mod |W_{DA[i]}|]` (`main.tex:752`). -/
def multiBwtRaw [LinearOrder β] {l : ℕ} (W : Fin l → List β)
    (hne : ∀ d : Fin l, 0 < (W d).length) : List β :=
  (multiSuffixArray W).map fun x ↦ prevCharInWord (W x.1) x.2 (hne x.1)

@[simp] theorem length_multiSuffixArray [LinearOrder β] {l : ℕ} (W : Fin l → List β) :
    (multiSuffixArray W).length = ∑ d : Fin l, (W d).length := by
  rw [multiSuffixArray, (List.mergeSort_perm _ _).length_eq, length_allDocPositions]

@[simp] theorem length_docArray [LinearOrder β] {l : ℕ} (W : Fin l → List β) :
    (docArray W).length = ∑ d : Fin l, (W d).length := by
  simp [docArray]

@[simp] theorem length_sufArray [LinearOrder β] {l : ℕ} (W : Fin l → List β) :
    (sufArray W).length = ∑ d : Fin l, (W d).length := by
  simp [sufArray]

@[simp] theorem length_multiBwtRaw [LinearOrder β] {l : ℕ} (W : Fin l → List β)
    (hne : ∀ d : Fin l, 0 < (W d).length) :
    (multiBwtRaw W hne).length = ∑ d : Fin l, (W d).length := by
  simp [multiBwtRaw]

theorem getElem_multiBwtRaw [LinearOrder β] {l : ℕ} (W : Fin l → List β)
    (hne : ∀ d : Fin l, 0 < (W d).length) {i : ℕ}
    (hi : i < (multiBwtRaw W hne).length) :
    (multiBwtRaw W hne)[i]'hi =
      prevCharInWord (W ((docArray W)[i]'(by simpa using hi)))
        ((sufArray W)[i]'(by simpa using hi)) (hne _) := by
  simp [multiBwtRaw, docArray, sufArray]

/-- Concatenation `W_0 ++ W_1 ++ ⋯ ++ W_{l-1}` of a collection of strings (`main.tex:325`). -/
def concatMulti {l : ℕ} (W : Fin l → List β) : List β :=
  (List.finRange l).flatMap W

theorem concatMulti_eq_flatMap {l : ℕ} (W : Fin l → List β) :
    concatMulti W = (List.finRange l).flatMap W := by rfl

theorem length_concatMulti {l : ℕ} (W : Fin l → List β) :
    (concatMulti W).length = ∑ d : Fin l, (W d).length := by
  simp [concatMulti, List.length_flatMap, Fin.sum_univ_def]

/-- Multi-string BWT `BWT(W)` of the partitioned word collection over `BwtChar α`
(collapsing `#_i` to `#`) (`main.tex:440-452`). -/
def multiBwt {α : Type*} [LinearOrder α] (S : List α) {k : ℕ} (hk : k ≤ S.length) :
    List (BwtChar α) :=
  (multiBwtRaw (termPartWord S hk) fun d ↦ by simp).map collapseHash

@[simp] theorem length_multiBwt {α : Type*} [LinearOrder α] (S : List α) {k : ℕ}
    (hk : k ≤ S.length) :
    (multiBwt S hk).length = S.length + 1 + (k + 1) := by
  simp only [multiBwt, List.length_map, length_multiBwtRaw, length_termPartWord,
    Finset.sum_add_distrib, sum_wordLen, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

theorem getElem_multiBwt {α : Type*} [LinearOrder α] (S : List α) {k : ℕ}
    (hk : k ≤ S.length) {i : ℕ} (hi : i < S.length + 1 + (k + 1)) :
    (multiBwt S hk)[i]'(by simp [hi]) =
      collapseHash ((multiBwtRaw (termPartWord S hk) fun d ↦ by simp)[i]'(by
        simp [Finset.sum_add_distrib, sum_wordLen, hi])) := by
  simp [multiBwt]

end MultiString

end Papers.arxiv_2406_10610
