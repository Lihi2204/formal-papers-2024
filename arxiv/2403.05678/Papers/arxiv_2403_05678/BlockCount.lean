module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Allouche, Yining Hu, Claude
   Morin, "Ellipsephic harmonic series revisited", arXiv:2403.05678,
   https://arxiv.org/abs/2403.05678. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Base-$B$ Digit Words and Block Counting

This file develops the base-$B$ digit word representation $v(w)$ and the block-counting function
$a_{w,B}(n)$ counting (possibly overlapping) occurrences of a nonempty digit word $w$ over
$\{0, \dots, B - 1\}$ in the base-$B$ expansion of $n$, following Allouche, Hu, and Morin
(`arXiv:2403.05678`). Following the convention of the paper (Allouche–Shallit 1989 and Hu 2016),
leading zeros are padded when $w$ contains a nonzero digit and are not padded when $w = 0^j$,
with $a_{w,B}(0) = 0$.

## Main declarations

- `Papers.arxiv_2403_05678.IsBaseWord`: nonempty word over $\{0, \dots, B - 1\}$.
- `Papers.arxiv_2403_05678.isAllZero`: decidable predicate characterizing words $w = 0^j$.
- `Papers.arxiv_2403_05678.wordVal`: MSB-first base-$B$ integer value $v(w)$ with API
  (`wordVal_nil`, `wordVal_singleton`, `wordVal_cons`, `wordVal_concat`, `wordVal_append`,
  `wordVal_lt_pow`, `wordVal_eq_zero_iff`, `wordVal_div_base`, `wordVal_mod_base`,
  `wordVal_injective_of_length_eq`).
- `Papers.arxiv_2403_05678.msbDigits`: MSB-first base-$B$ digits `(Nat.digits B n).reverse`.
- `Papers.arxiv_2403_05678.subwordCount`: contiguous overlapping occurrences of a word in a list.
- `Papers.arxiv_2403_05678.blockCount`: block-counting function $a_{w,B}(n)$ with shift
  recurrences (`blockCount_mul_add_of_not_isAllZero`, `blockCount_mul_add_of_isAllZero`,
  `blockCount_mul_add_of_ne_last`, `blockCount_pow_mul_add_of_not_suffix`),
  `blockCount_eq_subwordCount_of_head_ne_zero`, `blockCount_le_self`, `digitCount_le_blockCount`,
  and fiber inhabitation (`exists_blockCount_allZero_eq`).

## Source correspondence

- Section 1 & Section 2 definitions (`main.tex`, lines 117–120,
  151–152, 168–170, 193–200): `IsBaseWord`, `isAllZero`, `wordVal`, `msbDigits`, `subwordCount`,
  `blockCount`, `blockCount_mul_add_of_not_isAllZero`, `blockCount_mul_add_of_isAllZero`.
-/

public section

namespace Papers.arxiv_2403_05678

section WordBasics

/-- A nonempty word over the base-$B$ digit alphabet $\{0, \dots, B - 1\}$. -/
def IsBaseWord (B : ℕ) (w : List ℕ) : Prop :=
  w ≠ [] ∧ ∀ d ∈ w, d < B

lemma isBaseWord_iff {B : ℕ} {w : List ℕ} :
    IsBaseWord B w ↔ w ≠ [] ∧ ∀ d ∈ w, d < B := by rfl

lemma IsBaseWord.ne_nil {B : ℕ} {w : List ℕ} (hw : IsBaseWord B w) : w ≠ [] :=
  (isBaseWord_iff.mp hw).1

lemma IsBaseWord.lt_base {B : ℕ} {w : List ℕ} (hw : IsBaseWord B w) {d : ℕ} (hd : d ∈ w) :
    d < B := (isBaseWord_iff.mp hw).2 d hd

lemma IsBaseWord.forall_lt_base {B : ℕ} {w : List ℕ} (hw : IsBaseWord B w) :
    ∀ d ∈ w, d < B := (isBaseWord_iff.mp hw).2

lemma IsBaseWord.length_pos {B : ℕ} {w : List ℕ} (hw : IsBaseWord B w) : 0 < w.length :=
  List.length_pos_of_ne_nil hw.ne_nil

lemma IsBaseWord.getLast_lt {B : ℕ} {w : List ℕ} (hw : IsBaseWord B w) :
    w.getLast hw.ne_nil < B := hw.lt_base (List.getLast_mem hw.ne_nil)

/-- Predicate asserting that every letter of a word $w$ is $0$ (i.e. $w = 0^j$). -/
def isAllZero (w : List ℕ) : Prop :=
  ∀ d ∈ w, d = 0

instance instDecidablePredIsAllZero : DecidablePred isAllZero := fun w ↦
  inferInstanceAs (Decidable (∀ d ∈ w, d = 0))

lemma isAllZero_iff {w : List ℕ} : isAllZero w ↔ ∀ d ∈ w, d = 0 := by rfl

@[simp] lemma isAllZero_nil : isAllZero [] := by simp [isAllZero_iff]

@[simp] lemma isAllZero_cons {d : ℕ} {u : List ℕ} :
    isAllZero (d :: u) ↔ d = 0 ∧ isAllZero u := by
  simp [isAllZero_iff]

@[simp] lemma isAllZero_replicate (n : ℕ) : isAllZero (List.replicate n 0) := by
  simp [isAllZero_iff]

lemma isAllZero_iff_eq_replicate {w : List ℕ} :
    isAllZero w ↔ w = List.replicate w.length 0 := by
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [isAllZero_cons, List.length_cons, List.replicate_succ, List.cons.injEq]
    exact and_congr_right fun _ ↦ ih

/-- MSB-first base-$B$ integer value $v(w)$ of a digit word $w$. -/
def wordVal (B : ℕ) (w : List ℕ) : ℕ :=
  w.foldl (fun acc d ↦ B * acc + d) 0

lemma wordVal_def (B : ℕ) (w : List ℕ) :
    wordVal B w = w.foldl (fun acc d ↦ B * acc + d) 0 := by rfl

@[simp] lemma wordVal_nil (B : ℕ) : wordVal B [] = 0 := by rfl

lemma wordVal_singleton (B d : ℕ) : wordVal B [d] = d := by
  simp [wordVal_def]

private lemma foldl_wordVal_eq (B : ℕ) (acc : ℕ) (w : List ℕ) :
    w.foldl (fun a d ↦ B * a + d) acc = acc * B ^ w.length + wordVal B w := by
  induction w generalizing acc with
  | nil => simp [wordVal_def]
  | cons d t ih =>
    simp only [List.foldl_cons, List.length_cons, wordVal_def]
    rw [ih (B * acc + d), ih (B * 0 + d)]
    simp only [mul_zero, zero_add]
    rw [pow_succ']
    ring

@[simp] lemma wordVal_cons (B d : ℕ) (u : List ℕ) :
    wordVal B (d :: u) = d * B ^ u.length + wordVal B u := by
  rw [wordVal_def, List.foldl_cons, mul_zero, zero_add, foldl_wordVal_eq]

@[simp] lemma wordVal_concat (B : ℕ) (u : List ℕ) (d : ℕ) :
    wordVal B (u ++ [d]) = B * wordVal B u + d := by
  simp [wordVal_def, List.foldl_append]

lemma wordVal_append (B : ℕ) (u v : List ℕ) :
    wordVal B (u ++ v) = B ^ v.length * wordVal B u + wordVal B v := by
  rw [wordVal_def, List.foldl_append, ← wordVal_def, foldl_wordVal_eq, mul_comm]

@[simp] lemma wordVal_replicate_zero (B k : ℕ) :
    wordVal B (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

lemma wordVal_eq_ofDigits_reverse (B : ℕ) (w : List ℕ) :
    wordVal B w = Nat.ofDigits B w.reverse := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u d ih =>
    rw [wordVal_concat, List.reverse_append, List.reverse_singleton, List.singleton_append,
      Nat.ofDigits_cons, ← ih, mul_comm, add_comm]

lemma wordVal_lt_pow {B : ℕ} {w : List ℕ} (hw : ∀ d ∈ w, d < B) :
    wordVal B w < B ^ w.length := by
  induction w with
  | nil => simp
  | cons d t ih =>
    have hd : d < B := hw d List.mem_cons_self
    have ht : wordVal B t < B ^ t.length := ih fun x hx ↦ hw x (List.mem_cons_of_mem d hx)
    rw [wordVal_cons, List.length_cons, pow_succ']
    have h1 : (d + 1) * B ^ t.length ≤ B * B ^ t.length :=
      Nat.mul_le_mul_right _ hd
    linarith

lemma wordVal_eq_zero_iff {B : ℕ} (hB : 1 ≤ B) {w : List ℕ} :
    wordVal B w = 0 ↔ isAllZero w := by
  induction w with
  | nil => simp
  | cons d t ih =>
    rw [wordVal_cons, isAllZero_cons]
    have hpow : 0 < B ^ t.length := Nat.pow_pos hB
    constructor
    · intro h
      have h1 : d * B ^ t.length = 0 := by omega
      have h2 : wordVal B t = 0 := by omega
      exact ⟨(Nat.mul_eq_zero.mp h1).resolve_right hpow.ne', ih.mp h2⟩
    · rintro ⟨rfl, ht⟩
      simp [ih.mpr ht]

lemma wordVal_pos_iff {B : ℕ} (hB : 1 ≤ B) {w : List ℕ} :
    0 < wordVal B w ↔ ¬ isAllZero w := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, wordVal_eq_zero_iff hB]

lemma wordVal_dropLast_mul_add_getLast (B : ℕ) {w : List ℕ} (hw : w ≠ []) :
    B * wordVal B w.dropLast + w.getLast hw = wordVal B w := by
  rw [← wordVal_concat, List.dropLast_append_getLast hw]

lemma wordVal_div_base {B : ℕ} {w : List ℕ} (hw : IsBaseWord B w) :
    wordVal B w / B = wordVal B w.dropLast := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hw.getLast_lt
  rw [← wordVal_dropLast_mul_add_getLast B hw.ne_nil, Nat.mul_add_div hB,
    Nat.div_eq_of_lt hw.getLast_lt, add_zero]

lemma wordVal_mod_base {B : ℕ} {w : List ℕ} (hw : IsBaseWord B w) :
    wordVal B w % B = w.getLast hw.ne_nil := by
  rw [← wordVal_dropLast_mul_add_getLast B hw.ne_nil, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hw.getLast_lt]

lemma wordVal_mod_pow_drop {B : ℕ} {w : List ℕ} (hw : ∀ d ∈ w, d < B) {r : ℕ}
    (hr : r ≤ w.length) :
    wordVal B w % B ^ r = wordVal B (w.drop (w.length - r)) := by
  have hsplit : w.take (w.length - r) ++ w.drop (w.length - r) = w := List.take_append_drop _ w
  have hlen : (w.drop (w.length - r)).length = r := by rw [List.length_drop]; omega
  have hlt : wordVal B (w.drop (w.length - r)) < B ^ r := by
    have h := wordVal_lt_pow (B := B) (w := w.drop (w.length - r))
      (fun d hd ↦ hw d (List.mem_of_mem_drop hd))
    rwa [hlen] at h
  calc wordVal B w % B ^ r
    _ = wordVal B (w.take (w.length - r) ++ w.drop (w.length - r)) % B ^ r := by rw [hsplit]
    _ = (B ^ r * wordVal B (w.take (w.length - r)) +
          wordVal B (w.drop (w.length - r))) % B ^ r := by rw [wordVal_append, hlen]
    _ = wordVal B (w.drop (w.length - r)) := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma wordVal_injective_of_length_eq {B : ℕ} {u v : List ℕ}
    (hu : ∀ d ∈ u, d < B) (hv : ∀ d ∈ v, d < B)
    (hlen : u.length = v.length) (hval : wordVal B u = wordVal B v) :
    u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [wordVal_cons, wordVal_cons, hlen] at hval
      have hu' : ∀ d ∈ u, d < B := fun d hd ↦ hu d (List.mem_cons_of_mem a hd)
      have hv' : ∀ d ∈ v, d < B := fun d hd ↦ hv d (List.mem_cons_of_mem b hd)
      have hlu : wordVal B u < B ^ v.length := hlen ▸ wordVal_lt_pow hu'
      have hlv : wordVal B v < B ^ v.length := wordVal_lt_pow hv'
      have hBpow : 0 < B ^ v.length := by
        have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hu a List.mem_cons_self)
        exact Nat.pow_pos hB
      have hab : a = b := by
        have hdiv := congrArg (· / B ^ v.length) hval
        rw [mul_comm a, Nat.mul_add_div hBpow, Nat.div_eq_of_lt hlu, add_zero,
          mul_comm b, Nat.mul_add_div hBpow, Nat.div_eq_of_lt hlv, add_zero] at hdiv
        exact hdiv
      subst hab
      have hval' : wordVal B u = wordVal B v := by omega
      exact congrArg (a :: ·) (ih hu' hv' hlen hval')

lemma suffix_iff_wordVal_mod_eq {B : ℕ} {u w : List ℕ}
    (hu : ∀ d ∈ u, d < B) (hw : ∀ d ∈ w, d < B) (hlen : u.length ≤ w.length) :
    u <:+ w ↔ wordVal B u = wordVal B w % B ^ u.length := by
  rw [wordVal_mod_pow_drop hw hlen]
  constructor
  · rintro ⟨p, hp⟩
    have hdrop : w.drop (w.length - u.length) = u := by
      rw [← hp, List.length_append, Nat.add_sub_cancel, List.drop_left]
    rw [hdrop]
  · intro hval
    have heq : u = w.drop (w.length - u.length) :=
      wordVal_injective_of_length_eq hu (fun d hd ↦ hw d (List.mem_of_mem_drop hd))
        (by rw [List.length_drop]; omega) hval
    rw [heq]
    exact List.drop_suffix _ w

end WordBasics

section MsbDigitsAndSubwords

/-- The MSB-first base-$B$ expansion of $n \in \mathbb{N}$ (empty list for $n = 0$). -/
def msbDigits (B n : ℕ) : List ℕ :=
  (Nat.digits B n).reverse

lemma msbDigits_def (B n : ℕ) : msbDigits B n = (Nat.digits B n).reverse := by rfl

@[simp] lemma msbDigits_zero (B : ℕ) : msbDigits B 0 = [] := by
  simp [msbDigits_def]

@[simp] lemma msbDigits_length (B n : ℕ) : (msbDigits B n).length = (Nat.digits B n).length := by
  simp [msbDigits_def]

lemma msbDigits_mem_lt {B n d : ℕ} (hB : 2 ≤ B) (hd : d ∈ msbDigits B n) : d < B := by
  rw [msbDigits_def, List.mem_reverse] at hd
  exact Nat.digits_lt_base (by omega) hd

lemma msbDigits_of_lt {B n : ℕ} (hn0 : n ≠ 0) (hn : n < B) : msbDigits B n = [n] := by
  simp [msbDigits_def, Nat.digits_of_lt B n hn0 hn]

lemma msbDigits_mul_add {B n d : ℕ} (hB : 2 ≤ B) (hn : 1 ≤ n) (hd : d < B) :
    msbDigits B (B * n + d) = msbDigits B n ++ [d] := by
  rw [msbDigits_def, msbDigits_def, add_comm,
    Nat.digits_add B hB d n hd (Or.inr (by omega : n ≠ 0)), List.reverse_cons]

lemma wordVal_msbDigits (B n : ℕ) :
    wordVal B (msbDigits B n) = n := by
  rw [wordVal_eq_ofDigits_reverse, msbDigits_def, List.reverse_reverse, Nat.ofDigits_digits]

lemma msbDigits_ne_nil_iff {B n : ℕ} : msbDigits B n ≠ [] ↔ n ≠ 0 := by
  simp [msbDigits_def, Nat.digits_ne_nil_iff_ne_zero]

lemma msbDigits_head_ne_zero {B n : ℕ} (hn : n ≠ 0) :
    (msbDigits B n).head (msbDigits_ne_nil_iff.mpr hn) ≠ 0 := by
  simpa [msbDigits_def, List.head_reverse] using Nat.getLast_digit_ne_zero B hn

lemma pow_pred_length_msbDigits_le {B n : ℕ} (hn : 1 ≤ n) :
    B ^ ((msbDigits B n).length - 1) ≤ n := by
  have hne : msbDigits B n ≠ [] := msbDigits_ne_nil_iff.mpr (by omega)
  have hhead : 1 ≤ (msbDigits B n).head hne :=
    Nat.pos_of_ne_zero (msbDigits_head_ne_zero (by omega))
  have hcons : (msbDigits B n).head hne :: (msbDigits B n).tail = msbDigits B n :=
    List.cons_head_tail hne
  have hval := wordVal_msbDigits B n
  rw [← hcons, wordVal_cons] at hval
  have htl : (msbDigits B n).tail.length = (msbDigits B n).length - 1 := by simp
  rw [htl] at hval
  have hmul : B ^ ((msbDigits B n).length - 1) ≤
      (msbDigits B n).head hne * B ^ ((msbDigits B n).length - 1) :=
    Nat.le_mul_of_pos_left _ hhead
  omega

private lemma le_two_pow_pred {L : ℕ} (hL : 1 ≤ L) : L ≤ 2 ^ (L - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' : m + 1 ≤ 2 ^ m := by simpa using ih
    rw [Nat.add_sub_cancel, pow_succ']
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega

lemma length_msbDigits_le_self {B : ℕ} (hB : 2 ≤ B) (n : ℕ) :
    (msbDigits B n).length ≤ n := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · have hL : 1 ≤ (msbDigits B n).length :=
      List.length_pos_of_ne_nil (msbDigits_ne_nil_iff.mpr (by omega))
    exact (le_two_pow_pred hL).trans
      ((Nat.pow_le_pow_left hB _).trans (pow_pred_length_msbDigits_le hn))

lemma length_msbDigits_ge_iff {B n k : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k) :
    k ≤ (msbDigits B n).length ↔ B ^ (k - 1) ≤ n := by
  constructor
  · intro hlen
    have hn : 1 ≤ n := by
      by_contra h0
      have : n = 0 := by omega
      subst this; simp at hlen; omega
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (pow_pred_length_msbDigits_le hn)
  · intro hpow
    have hlt : n < B ^ (msbDigits B n).length := by
      have h := wordVal_lt_pow (B := B) (w := msbDigits B n) (fun d hd ↦ msbDigits_mem_lt hB hd)
      rwa [wordVal_msbDigits B n] at h
    have hlt' : B ^ (k - 1) < B ^ (msbDigits B n).length := lt_of_le_of_lt hpow hlt
    have hexp : k - 1 < (msbDigits B n).length :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < B)).mp hlt'
    omega

/-- Number of (possibly overlapping) contiguous occurrences of `w` in `s`. -/
def subwordCount (w : List ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: t => (if w <+: a :: t then 1 else 0) + subwordCount w t

@[simp] lemma subwordCount_nil (w : List ℕ) : subwordCount w [] = 0 := by rfl

lemma subwordCount_cons (w : List ℕ) (a : ℕ) (t : List ℕ) :
    subwordCount w (a :: t) = (if w <+: a :: t then 1 else 0) + subwordCount w t := by rfl

lemma subwordCount_eq_zero_of_lt_length {w s : List ℕ} (h : s.length < w.length) :
    subwordCount w s = 0 := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    rw [subwordCount_cons]
    have hnot : ¬ (w <+: a :: t) := fun hp ↦ by
      have := hp.length_le; omega
    simp only [hnot, ↓reduceIte, zero_add]
    exact ih (by simp at h; omega)

lemma subwordCount_le_length (w s : List ℕ) : subwordCount w s ≤ s.length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [subwordCount_cons, List.length_cons]
    split_ifs <;> omega

lemma subwordCount_le_sub_add_one {w s : List ℕ} (hw : w ≠ []) :
    subwordCount w s ≤ s.length + 1 - w.length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rcases lt_or_ge (a :: t).length w.length with hlt | hge
    · rw [subwordCount_eq_zero_of_lt_length hlt]; exact Nat.zero_le _
    · rw [subwordCount_cons]
      have hw1 : 1 ≤ w.length := List.length_pos_of_ne_nil hw
      simp only [List.length_cons] at hge ⊢
      split_ifs <;> omega

private lemma prefix_of_prefix_concat_of_le {w s : List ℕ} {c : ℕ}
    (hle : w.length ≤ s.length) (hp : w <+: s ++ [c]) : w <+: s := by
  rcases hp with ⟨r, hr⟩
  have h1 := congrArg (List.take w.length) hr
  rw [List.take_left, List.take_append_of_le_length hle] at h1
  exact ⟨s.drop w.length, by nth_rw 1 [h1]; exact List.take_append_drop _ s⟩

private lemma prefix_iff_eq_of_length_eq {w s : List ℕ} (hlen : w.length = s.length) :
    w <+: s ↔ w = s := by
  constructor
  · rintro ⟨r, hr⟩
    have hlenr : r.length = 0 := by
      have := congrArg List.length hr
      rw [List.length_append] at this; omega
    have hr0 : r = [] := List.eq_nil_of_length_eq_zero hlenr
    subst hr0; simpa using hr
  · rintro rfl; exact List.prefix_refl _

private lemma suffix_iff_eq_of_length_eq {w s : List ℕ} (hlen : w.length = s.length) :
    w <:+ s ↔ w = s := by
  constructor
  · rintro ⟨l, hl⟩
    have hlenl : l.length = 0 := by
      have := congrArg List.length hl
      rw [List.length_append] at this; omega
    have hl0 : l = [] := List.eq_nil_of_length_eq_zero hlenl
    subst hl0; simpa using hl
  · rintro rfl; exact List.suffix_refl _

/-- Appending a single letter `c` to `s` adds `1` to `subwordCount w s` iff `w` is a suffix of
`s ++ [c]`. -/
lemma subwordCount_concat {w : List ℕ} (hw : w ≠ []) (s : List ℕ) (c : ℕ) :
    subwordCount w (s ++ [c]) = subwordCount w s + if w <:+ s ++ [c] then 1 else 0 := by
  induction s with
  | nil =>
    simp only [List.nil_append, subwordCount_cons, subwordCount_nil, add_zero, zero_add]
    have hiff : w <+: [c] ↔ w <:+ [c] := by
      have hw1 : 1 ≤ w.length := List.length_pos_of_ne_nil hw
      rcases eq_or_lt_of_le hw1 with h1 | hgt
      · rw [prefix_iff_eq_of_length_eq (by simpa using h1.symm),
          suffix_iff_eq_of_length_eq (by simpa using h1.symm)]
      · have hp : ¬ (w <+: [c]) := fun h ↦ by have := h.length_le; simp at this; omega
        have hs : ¬ (w <:+ [c]) := fun h ↦ by have := h.length_le; simp at this; omega
        simp [hp, hs]
    simp [hiff]
  | cons a t ih =>
    rw [List.cons_append, subwordCount_cons, ih, subwordCount_cons]
    have hstep : (if w <+: a :: (t ++ [c]) then 1 else 0) + (if w <:+ t ++ [c] then 1 else 0) =
        (if w <+: a :: t then 1 else 0) + (if w <:+ a :: (t ++ [c]) then 1 else 0) := by
      rcases le_or_gt w.length (a :: t).length with hle | hgt
      · have hp : w <+: a :: (t ++ [c]) ↔ w <+: a :: t :=
          ⟨fun h ↦ prefix_of_prefix_concat_of_le hle (by rwa [List.cons_append]),
            fun h ↦ by rw [← List.cons_append]; exact h.trans (List.prefix_append _ _)⟩
        have hs : w <:+ a :: (t ++ [c]) ↔ w <:+ t ++ [c] := by
          constructor
          · rintro ⟨l, hl⟩
            cases l with
            | nil =>
              have := congrArg List.length hl
              simp only [List.nil_append, List.length_cons, List.length_append] at this
              simp only [List.length_cons] at hle; omega
            | cons x l' =>
              simp only [List.cons_append, List.cons.injEq] at hl
              exact ⟨l', hl.2⟩
          · exact fun h ↦ h.trans (List.suffix_cons a _)
        simp [hp, hs]
      · have hp_old : ¬ (w <+: a :: t) := fun h ↦ by have := h.length_le; omega
        have hs_old : ¬ (w <:+ t ++ [c]) := fun h ↦ by
          have := h.length_le; simp at this hgt; omega
        have hiff : w <+: a :: (t ++ [c]) ↔ w <:+ a :: (t ++ [c]) := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt
          · have hlen : w.length = (a :: (t ++ [c])).length := by
              simp only [List.length_cons, List.length_append, List.length_nil] at heq ⊢
              omega
            rw [prefix_iff_eq_of_length_eq hlen, suffix_iff_eq_of_length_eq hlen]
          · have hp' : ¬ (w <+: a :: (t ++ [c])) := fun h ↦ by
              have := h.length_le; simp at this hlt; omega
            have hs' : ¬ (w <:+ a :: (t ++ [c])) := fun h ↦ by
              have := h.length_le; simp at this hlt; omega
            simp [hp', hs']
        simp [hp_old, hs_old, hiff]
    omega

lemma subwordCount_replicate_zero_append_of_head_ne_zero {w s : List ℕ} (hw : w ≠ [])
    (hhead : w.head hw ≠ 0) (k : ℕ) :
    subwordCount w (List.replicate k 0 ++ s) = subwordCount w s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, subwordCount_cons, ih]
    have hnot : ¬ (w <+: 0 :: (List.replicate k 0 ++ s)) := by
      rintro ⟨r, hr⟩
      cases w with
      | nil => exact hw rfl
      | cons a t =>
        simp only [List.cons_append, List.cons.injEq] at hr
        exact hhead (by simpa using hr.1)
    simp [hnot]

end MsbDigitsAndSubwords

section BlockCountAPI

/-- The number $a_{w,B}(n)$ of (possibly overlapping) occurrences of the word $w$ in the base-$B$
expansion of $n$, with leading zeros padded when $w \neq 0^j$ and unpadded when $w = 0^j$
(and $a_{w,B}(0) = 0$). -/
def blockCount (B : ℕ) (w : List ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if isAllZero w then subwordCount w (msbDigits B n)
  else subwordCount w (List.replicate (w.length - 1) 0 ++ msbDigits B n)

lemma blockCount_def (B : ℕ) (w : List ℕ) (n : ℕ) :
    blockCount B w n =
      if n = 0 then 0
      else if isAllZero w then subwordCount w (msbDigits B n)
      else subwordCount w (List.replicate (w.length - 1) 0 ++ msbDigits B n) := by rfl

@[simp] lemma blockCount_zero (B : ℕ) (w : List ℕ) : blockCount B w 0 = 0 := by
  simp [blockCount_def]

lemma blockCount_of_isAllZero {B : ℕ} {w : List ℕ} (hz : isAllZero w) (n : ℕ) :
    blockCount B w n = subwordCount w (msbDigits B n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [blockCount_def]; simp [hn, hz]

/-- When `w` starts with a nonzero digit, leading-zero padding has no effect:
$a_{w,B}(n)$ equals the unpadded subword count in `msbDigits B n`. -/
lemma blockCount_eq_subwordCount_of_head_ne_zero {B : ℕ} {w : List ℕ} (hw : w ≠ [])
    (hhead : w.head hw ≠ 0) (n : ℕ) :
    blockCount B w n = subwordCount w (msbDigits B n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hnz : ¬ isAllZero w := fun h ↦ hhead (h _ (List.head_mem hw))
    rw [blockCount_def]
    simp only [hn, hnz, ↓reduceIte]
    exact subwordCount_replicate_zero_append_of_head_ne_zero hw hhead (w.length - 1)

lemma blockCount_le_length_msbDigits {B : ℕ} {w : List ℕ} (hw : w ≠ []) (n : ℕ) :
    blockCount B w n ≤ (msbDigits B n).length := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [blockCount_def]
    simp only [hn, ↓reduceIte]
    split_ifs
    · exact subwordCount_le_length w (msbDigits B n)
    · have h := subwordCount_le_sub_add_one (s := List.replicate (w.length - 1) 0 ++ msbDigits B n)
        hw
      simp only [List.length_append, List.length_replicate] at h
      have hw1 : 1 ≤ w.length := List.length_pos_of_ne_nil hw
      omega

/-- For $B \ge 2$ and nonempty $w$, $a_{w,B}(n) \le n$ (in particular $a_{w,B}(n) \to \infty$
forces $n \to \infty$). -/
lemma blockCount_le_self {B : ℕ} (hB : 2 ≤ B) {w : List ℕ} (hw : w ≠ []) (n : ℕ) :
    blockCount B w n ≤ n :=
  (blockCount_le_length_msbDigits hw n).trans (length_msbDigits_le_self hB n)

private lemma mul_add_mod_pow_eq {B k n d : ℕ} (hB : 1 ≤ B) (hk : 1 ≤ k) (hd : d < B) :
    (B * n + d) % B ^ k = B * (n % B ^ (k - 1)) + d := by
  have hpow : B ^ k = B ^ (k - 1) * B := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have hdm : n = B ^ (k - 1) * (n / B ^ (k - 1)) + n % B ^ (k - 1) :=
    (Nat.div_add_mod n (B ^ (k - 1))).symm
  have hrem_lt : B * (n % B ^ (k - 1)) + d < B ^ k := by
    have h1 : n % B ^ (k - 1) + 1 ≤ B ^ (k - 1) := Nat.mod_lt n (Nat.pow_pos hB)
    rw [hpow]; nlinarith
  calc (B * n + d) % B ^ k
    _ = (B ^ k * (n / B ^ (k - 1)) + (B * (n % B ^ (k - 1)) + d)) % B ^ k := by
      congr 1; rw [hpow]; nth_rw 1 [hdm]; ring
    _ = B * (n % B ^ (k - 1)) + d := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]

/-- Shift recurrence for $w \neq 0^j$: for all $n \in \mathbb{N}$ and $d < B$,
$a_{w,B}(B n + d) = a_{w,B}(n) + \mathbf{1}_{d = c \,\land\, n \bmod B^{|w|-1} = h}$. -/
theorem blockCount_mul_add_of_not_isAllZero {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (hnz : ¬ isAllZero w) (n : ℕ) {d : ℕ} (hd : d < B) :
    blockCount B w (B * n + d) =
      blockCount B w n +
        if d = w.getLast hw.ne_nil ∧ n % B ^ (w.length - 1) = wordVal B w.dropLast
        then 1 else 0 := by
  have hw1 : 1 ≤ w.length := hw.length_pos
  have hB1 : 1 ≤ B := by omega
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [mul_zero, zero_add, blockCount_zero, Nat.zero_mod]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp only [blockCount_zero]
      have hnot : ¬ (0 = w.getLast hw.ne_nil ∧ 0 = wordVal B w.dropLast) := by
        rintro ⟨hc, hh⟩
        apply hnz
        have hv0 : wordVal B w = 0 := by
          rw [← wordVal_dropLast_mul_add_getLast B hw.ne_nil, ← hh, ← hc]; simp
        exact (wordVal_eq_zero_iff hB1).mp hv0
      simp [hnot]
    · rw [blockCount_def]
      simp only [hd0, hnz, ↓reduceIte, msbDigits_of_lt hd0 hd]
      let s := List.replicate (w.length - 1) 0 ++ [d]
      have hslen : s.length = w.length := by simp [s]; omega
      have hs_val : wordVal B s = d := by simp [s, wordVal_append]
      have hcnt : subwordCount w s = if w = s then 1 else 0 := by
        cases hs_eq : s with
        | nil =>
          have h0 := congrArg List.length hs_eq
          rw [hslen, List.length_nil] at h0; omega
        | cons a t =>
          rw [subwordCount_cons, subwordCount_eq_zero_of_lt_length (by
            have h0 := congrArg List.length hs_eq
            rw [hslen, List.length_cons] at h0; omega), add_zero]
          have hlen' : w.length = (a :: t).length := by rw [← hs_eq, hslen]
          simp only [prefix_iff_eq_of_length_eq hlen']
      rw [hcnt]
      have hiff : w = s ↔ d = w.getLast hw.ne_nil ∧ 0 = wordVal B w.dropLast := by
        constructor
        · intro hws
          have hlast : w.getLast hw.ne_nil = d := by
            have hne_s : s ≠ [] := by rw [← hws]; exact hw.ne_nil
            calc w.getLast hw.ne_nil = s.getLast hne_s := by simp [hws]
              _ = d := by simp [s]
          have hdrop : w.dropLast = List.replicate (w.length - 1) 0 := by
            rw [hws]; simp [s]
          exact ⟨hlast.symm, by rw [hdrop, wordVal_replicate_zero]⟩
        · rintro ⟨hc, hh⟩
          refine wordVal_injective_of_length_eq hw.forall_lt_base ?_ hslen.symm ?_
          · intro x hx
            simp only [s, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
            rcases hx with ⟨_, rfl⟩ | rfl
            · omega
            · exact hd
          · rw [hs_val, ← wordVal_dropLast_mul_add_getLast B hw.ne_nil, ← hh, ← hc]; simp
      exact if_congr hiff rfl rfl
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hbn0 : B * n + d ≠ 0 := by
      have : 1 ≤ B * n := Nat.mul_pos (by omega) hn1
      omega
    rw [blockCount_def, blockCount_def]
    simp only [hn0, hbn0, hnz, ↓reduceIte, msbDigits_mul_add hB hn1 hd]
    rw [← List.append_assoc, subwordCount_concat hw.ne_nil]
    congr 1
    let p := List.replicate (w.length - 1) 0 ++ msbDigits B n
    have hp_digits : ∀ x ∈ p ++ [d], x < B := by
      intro x hx
      simp only [p, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
      rcases hx with (⟨_, rfl⟩ | hmem) | rfl
      · omega
      · exact msbDigits_mem_lt hB hmem
      · exact hd
    have hp_val : wordVal B (p ++ [d]) = B * n + d := by
      simp [p, wordVal_append, wordVal_msbDigits B n]
    have hlen : w.length ≤ (p ++ [d]).length := by
      simp only [p, List.length_append, List.length_replicate, List.length_singleton]; omega
    have hmod_iff : w <:+ p ++ [d] ↔
        d = w.getLast hw.ne_nil ∧ n % B ^ (w.length - 1) = wordVal B w.dropLast := by
      rw [suffix_iff_wordVal_mod_eq hw.forall_lt_base hp_digits hlen, hp_val,
        mul_add_mod_pow_eq hB1 hw1 hd, ← wordVal_dropLast_mul_add_getLast B hw.ne_nil]
      constructor
      · intro h
        have hmod := congrArg (· % B) h
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hw.getLast_lt,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hd] at hmod
        have hdiv : wordVal B w.dropLast = n % B ^ (w.length - 1) := by
          have hB0 : 0 < B := by omega
          have := congrArg (· / B) h
          rw [Nat.mul_add_div hB0, Nat.div_eq_of_lt hw.getLast_lt, add_zero,
            Nat.mul_add_div hB0, Nat.div_eq_of_lt hd, add_zero] at this
          exact this
        exact ⟨hmod.symm, hdiv.symm⟩
      · rintro ⟨rfl, h2⟩; rw [h2]
    exact if_congr hmod_iff rfl rfl

/-- Shift recurrence for $w = 0^j$: for all $n \in \mathbb{N}$ and $d < B$,
$a_{w,B}(B n + d) = a_{w,B}(n) +
\mathbf{1}_{B^{|w|-1} \le n \,\land\, d = 0 \,\land\, n \bmod B^{|w|-1} = 0}$. -/
theorem blockCount_mul_add_of_isAllZero {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (hz : isAllZero w) (n : ℕ) {d : ℕ} (hd : d < B) :
    blockCount B w (B * n + d) =
      blockCount B w n +
        if B ^ (w.length - 1) ≤ n ∧ d = 0 ∧ n % B ^ (w.length - 1) = 0 then 1 else 0 := by
  have hw1 : 1 ≤ w.length := hw.length_pos
  have hB1 : 1 ≤ B := by omega
  rw [blockCount_of_isAllZero hz, blockCount_of_isAllZero hz]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [mul_zero, zero_add, msbDigits_zero, subwordCount_nil]
    have hnot : ¬ (B ^ (w.length - 1) ≤ 0 ∧ d = 0 ∧ 0 % B ^ (w.length - 1) = 0) := by
      have : 0 < B ^ (w.length - 1) := Nat.pow_pos hB1
      omega
    simp only [hnot, ↓reduceIte]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rw [msbDigits_of_lt hd0 hd, subwordCount_cons, subwordCount_nil, add_zero]
      have hnp : ¬ (w <+: [d]) := by
        rintro ⟨r, hr⟩
        cases w with
        | nil => exact hw.ne_nil rfl
        | cons a t =>
          simp only [List.cons_append, List.cons.injEq] at hr
          have ha0 : a = 0 := hz a List.mem_cons_self
          omega
      simp [hnp]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rw [msbDigits_mul_add hB hn1 hd, subwordCount_concat hw.ne_nil]
    congr 1
    have hdigits : ∀ x ∈ msbDigits B n ++ [d], x < B := by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hmem | rfl
      · exact msbDigits_mem_lt hB hmem
      · exact hd
    have hval : wordVal B (msbDigits B n ++ [d]) = B * n + d := by
      rw [wordVal_concat, wordVal_msbDigits B n]
    have hiff : w <:+ msbDigits B n ++ [d] ↔
        B ^ (w.length - 1) ≤ n ∧ d = 0 ∧ n % B ^ (w.length - 1) = 0 := by
      by_cases hlen : w.length ≤ (msbDigits B n ++ [d]).length
      · rw [suffix_iff_wordVal_mod_eq hw.forall_lt_base hdigits hlen, hval,
          mul_add_mod_pow_eq hB1 hw1 hd, (wordVal_eq_zero_iff hB1).mpr hz]
        constructor
        · intro h0
          have hd0 : d = 0 := by omega
          have hmod0 : n % B ^ (w.length - 1) = 0 := by
            have : B * (n % B ^ (w.length - 1)) = 0 := by omega
            exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
          have hge : B ^ (w.length - 1) ≤ n :=
            Nat.le_of_dvd hn1 (Nat.dvd_of_mod_eq_zero hmod0)
          exact ⟨hge, hd0, hmod0⟩
        · rintro ⟨_, rfl, hmod0⟩; simp [hmod0]
      · have hnot_ge : ¬ (B ^ (w.length - 1) ≤ n ∧ d = 0 ∧ n % B ^ (w.length - 1) = 0) := by
          rintro ⟨hge, _, _⟩
          have hlen_n : w.length ≤ (msbDigits B n).length :=
            (length_msbDigits_ge_iff hB hw1).mpr hge
          simp only [List.length_append, List.length_singleton] at hlen
          omega
        have hnot_suf : ¬ (w <:+ msbDigits B n ++ [d]) := fun h ↦ hlen h.length_le
        simp [hnot_ge, hnot_suf]
    simp [hiff]

/-- Monotonicity of $a_{w,B}$ under appending a base-$B$ digit. -/
lemma blockCount_le_blockCount_mul_add {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (n : ℕ) {d : ℕ} (hd : d < B) :
    blockCount B w n ≤ blockCount B w (B * n + d) := by
  by_cases hz : isAllZero w
  · rw [blockCount_mul_add_of_isAllZero hB hw hz n hd]; omega
  · rw [blockCount_mul_add_of_not_isAllZero hB hw hz n hd]; omega

/-- Appending any digit $d \neq c$ (where $c$ is the last letter of $w$) leaves $a_{w,B}$
unchanged for every $n \in \mathbb{N}$. -/
lemma blockCount_mul_add_of_ne_last {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (n : ℕ) {d : ℕ} (hd : d < B) (hne : d ≠ w.getLast hw.ne_nil) :
    blockCount B w (B * n + d) = blockCount B w n := by
  by_cases hz : isAllZero w
  · have hlast0 : w.getLast hw.ne_nil = 0 := hz _ (List.getLast_mem hw.ne_nil)
    rw [blockCount_mul_add_of_isAllZero hB hw hz n hd]
    have hd0 : d ≠ 0 := by omega
    simp [hd0]
  · rw [blockCount_mul_add_of_not_isAllZero hB hw hz n hd]
    simp [hne]

/-- Congruence form of the shift recurrence (`main.tex` lines 194–200) for $w \neq 0^j$:
for $g = B^{|w|-1}$, $h = \lfloor v(w)/B \rfloor$, $c = v(w) \bmod B$, and any $r \ge 0$, $m < g$,
$a_{w,B}(B (g r + m) + c) = a_{w,B}(g r + m) + \mathbf{1}_{m = h}$. -/
lemma blockCount_shift_last_of_not_isAllZero {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (hnz : ¬ isAllZero w) (r : ℕ) {m : ℕ} (hm : m < B ^ (w.length - 1)) :
    blockCount B w (B * (B ^ (w.length - 1) * r + m) + w.getLast hw.ne_nil) =
      blockCount B w (B ^ (w.length - 1) * r + m) +
        if m = wordVal B w.dropLast then 1 else 0 := by
  rw [blockCount_mul_add_of_not_isAllZero hB hw hnz _ hw.getLast_lt,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  simp

/-- Congruence form of the shift recurrence (`main.tex` lines 194–200) for $w = 0^j$:
for $g = B^{|w|-1}$ and any $r \ge 0$, $m < g$,
$a_{w,B}(B (g r + m)) = a_{w,B}(g r + m) + \mathbf{1}_{1 \le r \,\land\, m = 0}$. -/
lemma blockCount_shift_last_of_isAllZero {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (hz : isAllZero w) (r : ℕ) {m : ℕ} (hm : m < B ^ (w.length - 1)) :
    blockCount B w (B * (B ^ (w.length - 1) * r + m) + w.getLast hw.ne_nil) =
      blockCount B w (B ^ (w.length - 1) * r + m) +
        if 1 ≤ r ∧ m = 0 then 1 else 0 := by
  have hlast0 : w.getLast hw.ne_nil = 0 := hz _ (List.getLast_mem hw.ne_nil)
  rw [blockCount_mul_add_of_isAllZero hB hw hz _ hw.getLast_lt, hlast0,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have hr_iff : B ^ (w.length - 1) ≤ B ^ (w.length - 1) * r + m ↔ 1 ≤ r := by
    constructor
    · intro h
      by_contra hr0
      have : r = 0 := by omega
      subst this; simp at h; omega
    · intro hr1
      exact (Nat.le_mul_of_pos_right _ hr1).trans (Nat.le_add_right _ _)
  simp [hr_iff]

/-- Key invariance for Lemma 2 Case 1: if $u$ is a nonempty base-$B$ word of length
$r \le |w|$ that is not a suffix of $w$, then for every $n \in \mathbb{N}$,
$a_{w,B}(B^r n + v(u)) = a_{w,B}(B^{r-1} n + v(u.\mathrm{dropLast}))$. -/
theorem blockCount_pow_mul_add_of_not_suffix {B : ℕ} (hB : 2 ≤ B) {w u : List ℕ}
    (hw : IsBaseWord B w) (hu : IsBaseWord B u) (hlen : u.length ≤ w.length)
    (hnsuf : ¬ (u <:+ w)) (n : ℕ) :
    blockCount B w (B ^ u.length * n + wordVal B u) =
      blockCount B w (B ^ (u.length - 1) * n + wordVal B u.dropLast) := by
  have hu1 : 1 ≤ u.length := hu.length_pos
  have hB1 : 1 ≤ B := by omega
  set m := B ^ (u.length - 1) * n + wordVal B u.dropLast
  set d := u.getLast hu.ne_nil
  have hdecomp : B ^ u.length * n + wordVal B u = B * m + d := by
    have hpow : B ^ u.length = B * B ^ (u.length - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hu1]
    rw [hpow, ← wordVal_dropLast_mul_add_getLast B hu.ne_nil]
    dsimp [m, d]; ring
  rw [hdecomp]
  have hne_mod : (B * m + d) % B ^ w.length ≠ wordVal B w := by
    intro heq
    have hmod_r : (B * m + d) % B ^ u.length = wordVal B w % B ^ u.length := by
      have hdvd : B ^ u.length ∣ B ^ w.length := Nat.pow_dvd_pow B hlen
      rw [← heq, Nat.mod_mod_of_dvd _ hdvd]
    rw [← hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (wordVal_lt_pow hu.forall_lt_base)] at hmod_r
    exact hnsuf ((suffix_iff_wordVal_mod_eq hu.forall_lt_base hw.forall_lt_base hlen).mpr hmod_r)
  have hsplit := mul_add_mod_pow_eq (n := m) hB1 hw.length_pos hu.getLast_lt
  by_cases hz : isAllZero w
  · rw [blockCount_mul_add_of_isAllZero hB hw hz m hu.getLast_lt]
    have hcond : ¬ (B ^ (w.length - 1) ≤ m ∧ u.getLast hu.ne_nil = 0 ∧
        m % B ^ (w.length - 1) = 0) := by
      rintro ⟨_, hd0, hmod0⟩
      apply hne_mod
      rw [show d = u.getLast hu.ne_nil from rfl, hsplit, hd0, hmod0,
        (wordVal_eq_zero_iff hB1).mpr hz]; simp
    simp [hcond]
  · rw [blockCount_mul_add_of_not_isAllZero hB hw hz m hu.getLast_lt]
    have hcond : ¬ (u.getLast hu.ne_nil = w.getLast hw.ne_nil ∧
        m % B ^ (w.length - 1) = wordVal B w.dropLast) := by
      rintro ⟨hd_eq, hmod_eq⟩
      apply hne_mod
      rw [show d = u.getLast hu.ne_nil from rfl, hsplit, hd_eq, hmod_eq,
        wordVal_dropLast_mul_add_getLast B hw.ne_nil]
    simp [hcond]

end BlockCountAPI

section BlockCountBridges

/-- Number of occurrences of the single base-$M$ digit $v$ in `Nat.digits M n`. -/
def digitCount (M v n : ℕ) : ℕ :=
  (Nat.digits M n).count v

lemma digitCount_def (M v n : ℕ) : digitCount M v n = (Nat.digits M n).count v := by rfl

@[simp] lemma digitCount_zero (M v : ℕ) : digitCount M v 0 = 0 := by
  simp [digitCount_def]

private lemma blockCount_le_blockCount_pow_mul_add {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) : ∀ (k q r : ℕ), r < B ^ k →
      blockCount B w q ≤ blockCount B w (B ^ k * q + r)
  | 0, q, r, hr => by
    have : r = 0 := by simp at hr; omega
    subst this; simp
  | k + 1, q, r, hr => by
    have hB1 : 0 < B := by omega
    have hq_lt : r / B < B ^ k := by
      rw [Nat.div_lt_iff_lt_mul hB1, mul_comm, ← pow_succ']
      exact hr
    have h1 := blockCount_le_blockCount_pow_mul_add hB hw k q (r / B) hq_lt
    have h2 := blockCount_le_blockCount_mul_add hB hw (B ^ k * q + r / B) (Nat.mod_lt r hB1)
    have heq : B * (B ^ k * q + r / B) + r % B = B ^ (k + 1) * q + r := by
      have hdm := Nat.div_add_mod r B
      rw [pow_succ']; linarith
    rw [heq] at h2
    exact h1.trans h2

/-- Grouping base-$B$ digits into non-overlapping blocks of length $|w|$ shows that
the base-$B^{|w|}$ single-digit count of $v(w)$ is at most $a_{w,B}(n)$ (`main.tex` line 155). -/
theorem digitCount_le_blockCount {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (n : ℕ) :
    digitCount (B ^ w.length) (wordVal B w) n ≤ blockCount B w n := by
  set M := B ^ w.length
  set v := wordVal B w
  have hw1 : 1 ≤ w.length := hw.length_pos
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ B ^ 1 := Nat.pow_le_pow_left hB 1
      _ ≤ B ^ w.length := Nat.pow_le_pow_right (by omega) hw1
  have hM0 : 0 < M := by omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · set q := n / M
      set r := n % M
      have hq_lt : q < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by omega)
      have hr_lt : r < M := Nat.mod_lt n hM0
      have hdm : M * q + r = n := Nat.div_add_mod n M
      have hdig : Nat.digits M n = r :: Nat.digits M q := by
        have hor : r ≠ 0 ∨ q ≠ 0 := by
          by_cases hq0 : q = 0
          · left; rw [hq0, mul_zero, zero_add] at hdm; omega
          · exact Or.inr hq0
        rw [← hdm, add_comm, Nat.digits_add M hM2 r q hr_lt hor]
      have hcnt : digitCount M v n = digitCount M v q + if r = v then 1 else 0 := by
        rw [digitCount_def, digitCount_def, hdig, List.count_cons]
        by_cases h : r = v <;> simp [h]
      have hih : digitCount M v q ≤ blockCount B w q := ih q hq_lt
      have hstep_base : blockCount B w q ≤
          blockCount B w (B ^ (w.length - 1) * q + r / B) := by
        refine blockCount_le_blockCount_pow_mul_add hB hw (w.length - 1) q (r / B) ?_
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < B), mul_comm, ← pow_succ',
          Nat.sub_add_cancel hw1]
        exact hr_lt
      have hn_eq : B * (B ^ (w.length - 1) * q + r / B) + r % B = n := by
        have hpow : B * B ^ (w.length - 1) = M := by
          rw [← pow_succ', Nat.sub_add_cancel hw1]
        have hrdm := Nat.div_add_mod r B
        nlinarith
      rw [hcnt]
      by_cases hrv : r = v
      · have hv_div : r / B = wordVal B w.dropLast := by rw [hrv]; exact wordVal_div_base hw
        have hv_mod : r % B = w.getLast hw.ne_nil := by rw [hrv]; exact wordVal_mod_base hw
        have hdrop_lt : wordVal B w.dropLast < B ^ (w.length - 1) := by
          have h := wordVal_lt_pow (B := B) (w := w.dropLast)
            (fun d hd ↦ hw.lt_base (List.mem_of_mem_dropLast hd))
          simpa using h
        have hinc : blockCount B w n =
            blockCount B w (B ^ (w.length - 1) * q + wordVal B w.dropLast) + 1 := by
          rw [← hn_eq, hv_div, hv_mod]
          by_cases hz : isAllZero w
          · have hv0 : v = 0 := (wordVal_eq_zero_iff (by omega)).mpr hz
            have hr0 : r = 0 := by omega
            have hq1 : 1 ≤ q := by
              rcases Nat.eq_zero_or_pos q with hq0 | hqpos
              · exfalso; rw [hq0, hr0, mul_zero, add_zero] at hdm; exact hn0 hdm.symm
              · exact hqpos
            have hdrop0 : wordVal B w.dropLast = 0 := by rw [← hv_div, hr0]; simp
            rw [blockCount_shift_last_of_isAllZero hB hw hz q hdrop_lt]
            simp [hq1, hdrop0]
          · rw [blockCount_shift_last_of_not_isAllZero hB hw hz q hdrop_lt]
            simp
        rw [hv_div] at hstep_base
        simp only [hrv, ↓reduceIte]
        omega
      · simp only [hrv, ↓reduceIte, add_zero]
        have h2 := blockCount_le_blockCount_mul_add hB hw (B ^ (w.length - 1) * q + r / B)
          (Nat.mod_lt r (by omega : 0 < B))
        rw [hn_eq] at h2
        exact hih.trans (hstep_base.trans h2)

/-- For $B \ge 2$, $w = 0^p$ ($p \ge 1$), and $k \in \mathbb{N}$, the number $B^{p + k - 1}$ has
exactly $k$ overlapping occurrences of $0^p$. -/
lemma blockCount_allZero_pow {B p k : ℕ} (hB : 2 ≤ B) (hp : 1 ≤ p) :
    blockCount B (List.replicate p 0) (B ^ (p + k - 1)) = k := by
  have hmsb : ∀ m : ℕ, msbDigits B (B ^ m) = 1 :: List.replicate m 0 := by
    intro m
    induction m with
    | zero => simpa using msbDigits_of_lt (B := B) (n := 1) (by omega) (by omega)
    | succ m ih =>
      have hpow_pos : 1 ≤ B ^ m := Nat.pow_pos (by omega)
      have h0B : 0 < B := by omega
      have hstep := msbDigits_mul_add hB hpow_pos h0B
      rw [add_zero, ← pow_succ'] at hstep
      rw [hstep, ih, List.cons_append, List.replicate_succ']
  have hsub : ∀ m : ℕ, subwordCount (List.replicate p 0) (List.replicate m 0) =
      m + 1 - p := by
    intro m
    induction m with
    | zero => simp; omega
    | succ m ih =>
      rw [List.replicate_succ, subwordCount_cons, ih]
      have hpref : List.replicate p 0 <+: 0 :: List.replicate m 0 ↔ p ≤ m + 1 := by
        rw [← List.replicate_succ]
        constructor
        · intro h; simpa using h.length_le
        · intro hle
          refine ⟨List.replicate (m + 1 - p) 0, ?_⟩
          rw [← List.replicate_add, Nat.add_sub_cancel' hle]
      split_ifs with h
      · have := hpref.mp h; omega
      · have : ¬ (p ≤ m + 1) := mt hpref.mpr h; omega
  rw [blockCount_of_isAllZero (isAllZero_replicate p), hmsb, subwordCount_cons]
  have hnp : ¬ (List.replicate p 0 <+: 1 :: List.replicate (p + k - 1) 0) := by
    rintro ⟨r, hr⟩
    obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [List.replicate_succ, List.cons_append] at hr
    simp at hr
  simp only [hnp, ↓reduceIte, zero_add, hsub]
  omega

/-- Fiber nonemptiness for $w = 0^p$: for every $k \in \mathbb{N}$, there exists $n \ge 1$ with
$a_{0^p, B}(n) = k$. -/
lemma exists_blockCount_allZero_eq {B : ℕ} (hB : 2 ≤ B) {w : List ℕ}
    (hw : IsBaseWord B w) (hz : isAllZero w) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ blockCount B w n = k := by
  rw [isAllZero_iff_eq_replicate.mp hz]
  refine ⟨B ^ (w.length + k - 1), Nat.pow_pos (by omega), ?_⟩
  exact blockCount_allZero_pow hB hw.length_pos

end BlockCountBridges

end Papers.arxiv_2403_05678
