
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanaël Hassler, Vincent Vajnovszki,
   Dennis Wong, "Greedy Gray Codes for some Restricted Classes of Binary Words",
   arXiv:2406.16405, https://arxiv.org/abs/2406.16405, DOI:
   https://doi.org/10.4204/EPTCS.403.23. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.RunLength
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 1.1: Constrained Binary Words (`F_n(p)`, `F_n(p,k)`, and `C_n(p,k)`)

This module formalizes Section 1.1 of Hassler, Vajnovszki, and Wong (*Greedy Gray Codes for some
Restricted Classes of Binary Words*, `arXiv:2406.16405`, EPTCS 403, 2024, pp. 108–112):

1. **Binary words and Hamming weight**:
   - `binaryWords n`: the finite set `List.wordsOfLength Bool n` of binary words `w : List Bool` of
     length `n` (`false` representing `0` and `true` representing `1`).
   - `weight w`: the Hamming weight `w.bitSum = w.count true` (number of `1`'s in `w`).
   - `weightWords n k`: the finite set of binary words of length `n` and weight `k`, of cardinality
     `n.choose k`.
2. **`1`'s run-constrained binary words (`F_n(p)` and `F_n(p,k)`)**:
   - `fibWords n p`: the set $F_n(p)$ of length-$n$ binary words with no $p$ consecutive $1$'s
     (`w.longestRun true < p`, equivalently `¬ List.replicate p true <:+: w`).
   - `fibWords_two_eq_solusWords` and `card_fibWords_two`: $F_n(2)$ coincides with
     `List.solusWords n` and has cardinality `Nat.fib (n + 2)`.
   - `fibWeightWords n p k`: the subset $F_n(p,k) \subseteq F_n(p)$ of words of weight $k$.
3. **Prefix-constrained binary words (`C_n(p,k)`)**:
   - `IsPrefixConstrained p w` and `prefixConstrainedWords n p k`: the set $C_n(p,k)$ of length-$n$
     binary words of weight $k$ whose every prefix contains at least $p$ times as many $0$'s as
     $1$'s (`p * u.count true ≤ u.count false` for all `u <+: w`).
   - Special cases:
     - $p = 0$: `prefixConstrainedWords_zero_eq_weightWords` and
       `card_prefixConstrainedWords_zero` ($|C_n(0,k)| = \binom{n}{k}$).
     - Suffix-letter disjoint decompositions `prefixConstrainedWords_eq_map_true_of_eq` (when
       $n = (p + 1)k$) and `prefixConstrainedWords_eq_disjUnion_of_lt` (when $n > (p + 1)k$).
     - **Equation (1)** (`card_prefixConstrainedWords`): for $(p + 1)k \le n$ and $k \ge 1$,
       $|C_n(p,k)| = \binom{n}{k} - p \binom{n}{k - 1}$.
     - Dyck words $C_{2n}(1,n)$ (`card_prefixConstrainedWords_dyck_eq_catalan`):
       $|C_{2n}(1,n)| = \binom{2n}{n} - \binom{2n}{n-1} = C_n$ (`catalan n`).
   - Real-parameter extension $C_n(p,k)$ for $p \in \mathbb{R}_+$ (`IsRealPrefixConstrained`,
     `realPrefixConstrainedWords`), used in Section 3.2.2.
-/

@[expose] public section

namespace Papers.arxiv_2406_16405

open Finset

/-! ## Binary Words of Fixed Length and Weight -/

/-- The finite set of binary words `List Bool` of length `n` (`false` = `0`, `true` = `1`). -/
def binaryWords (n : ℕ) : Finset (List Bool) :=
  List.wordsOfLength Bool n

@[simp]
lemma mem_binaryWords {n : ℕ} {w : List Bool} :
    w ∈ binaryWords n ↔ w.length = n :=
  List.mem_wordsOfLength

@[simp]
lemma card_binaryWords (n : ℕ) : (binaryWords n).card = 2 ^ n := by
  simp [binaryWords]

/-- The Hamming weight (number of `1`'s, i.e. `true` entries) of a binary word `w : List Bool`. -/
def weight (w : List Bool) : ℕ :=
  w.bitSum

lemma weight_eq_count_true (w : List Bool) : weight w = w.count true :=
  rfl

@[simp]
lemma weight_nil : weight [] = 0 :=
  rfl

@[simp]
lemma weight_cons_false (w : List Bool) : weight (false :: w) = weight w :=
  List.bitSum_cons_false w

@[simp]
lemma weight_cons_true (w : List Bool) : weight (true :: w) = weight w + 1 :=
  List.bitSum_cons_true w

@[simp]
lemma weight_append (u v : List Bool) : weight (u ++ v) = weight u + weight v :=
  List.bitSum_append u v

@[simp]
lemma weight_replicate_false (n : ℕ) : weight (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

@[simp]
lemma weight_replicate_true (n : ℕ) : weight (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

lemma weight_le_length (w : List Bool) : weight w ≤ w.length :=
  List.bitSum_le_length w

lemma count_false_add_weight (w : List Bool) : w.count false + weight w = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false =>
      simp only [List.count_cons_self, weight_cons_false, List.length_cons]
      omega
    | true =>
      have hne : (true != false) = true := rfl
      simp only [List.count_cons, beq_iff_eq, Bool.true_eq_false, ↓reduceIte,
        weight_cons_true, List.length_cons]
      omega

/-- Embedding that appends a fixed suffix `s` to a binary word. -/
def appendSuffixEmb (s : List Bool) : List Bool ↪ List Bool where
  toFun w := w ++ s
  inj' _ _ h := List.append_inj_left' h rfl

@[simp]
lemma appendSuffixEmb_apply (s w : List Bool) : appendSuffixEmb s w = w ++ s :=
  rfl

/-- The finite set of binary words of length `n` and weight `k`. -/
def weightWords (n k : ℕ) : Finset (List Bool) :=
  (binaryWords n).filter (fun w => weight w = k)

@[simp]
lemma mem_weightWords {n k : ℕ} {w : List Bool} :
    w ∈ weightWords n k ↔ w.length = n ∧ weight w = k := by
  simp [weightWords]

@[simp]
lemma weightWords_zero_left (k : ℕ) :
    weightWords 0 k = if k = 0 then {[]} else ∅ := by
  ext w
  split_ifs with hk
  · subst hk
    simp only [mem_weightWords, List.length_eq_zero_iff, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩
  · simp only [mem_weightWords, List.length_eq_zero_iff, notMem_empty, iff_false, not_and]
    rintro rfl
    exact Ne.symm hk

@[simp]
lemma weightWords_zero_right (n : ℕ) :
    weightWords n 0 = {List.replicate n false} := by
  ext w
  simp only [mem_weightWords, weight_eq_count_true, List.count_eq_zero, mem_singleton]
  constructor
  · rintro ⟨hlen, hnt⟩
    refine List.ext_getElem (by simp [hlen]) (fun i hi _ => ?_)
    rw [List.getElem_replicate]
    cases hbi : w[i]
    · rfl
    · exact False.elim (hnt (hbi ▸ List.getElem_mem hi))
  · rintro rfl
    exact ⟨List.length_replicate, by simp⟩

lemma weightWords_succ_succ_eq_disjUnion (n k : ℕ) :
    weightWords (n + 1) (k + 1) =
      ((weightWords n (k + 1)).map (appendSuffixEmb [false])).disjUnion
        ((weightWords n k).map (appendSuffixEmb [true]))
        (Finset.disjoint_left.mpr fun _ h₁ h₂ => by
          rcases mem_map.mp h₁ with ⟨u, _, rfl⟩
          rcases mem_map.mp h₂ with ⟨v, _, h⟩
          have hlast := congrArg List.getLast? h
          simp at hlast) := by
  ext w
  simp only [mem_weightWords, mem_disjUnion, mem_map, appendSuffixEmb_apply]
  constructor
  · rintro ⟨hlen, hwt⟩
    have hne : w.reverse ≠ [] := by
      intro hnil
      have : w.reverse.length = 0 := by simp [hnil]
      rw [List.length_reverse] at this
      omega
    rcases List.exists_cons_of_ne_nil hne with ⟨b, u, hrev⟩
    have hw : w = u.reverse ++ [b] := by
      simpa using congrArg List.reverse hrev
    subst hw
    cases b with
    | false =>
      exact Or.inl ⟨u.reverse, ⟨by simpa using hlen, by simpa using hwt⟩, rfl⟩
    | true =>
      exact Or.inr ⟨u.reverse, ⟨by simpa using hlen, by simpa using hwt⟩, rfl⟩
  · rintro (⟨u, ⟨hlen, hwt⟩, rfl⟩ | ⟨u, ⟨hlen, hwt⟩, rfl⟩)
    · exact ⟨by simp [hlen], by simp [hwt]⟩
    · exact ⟨by simp [hlen], by simp [hwt]⟩

@[simp]
lemma card_weightWords (n k : ℕ) : (weightWords n k).card = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [weightWords_succ_succ_eq_disjUnion, card_disjUnion, card_map, card_map,
        ih (k + 1), ih k, Nat.choose_succ_succ, Nat.add_comm]

/-! ## `1`'s Run-Constrained Binary Words (`F_n(p)` and `F_n(p,k)`) -/

/-- The finite set $F_n(p)$ of length-$n$ binary words with no $p$ consecutive $1$'s. -/
def fibWords (n p : ℕ) : Finset (List Bool) :=
  (binaryWords n).filter (fun w => w.longestRun true < p)

@[simp]
lemma mem_fibWords {n p : ℕ} {w : List Bool} :
    w ∈ fibWords n p ↔ w.length = n ∧ w.longestRun true < p := by
  simp [fibWords]

private lemma replicate_isPrefix_of_le_leadingRun {a : Bool} {w : List Bool} {p : ℕ}
    (hp : p ≤ w.leadingRun a) : List.replicate p a <+: w := by
  induction p generalizing w with
  | zero => exact List.nil_prefix
  | succ p ih =>
    cases w with
    | nil => simp at hp
    | cons b w =>
      rw [List.leadingRun_cons] at hp
      split_ifs at hp with hba
      · subst hba
        rcases ih (w := w) (by omega) with ⟨t, rfl⟩
        exact ⟨t, by simp [List.replicate_succ]⟩
      · omega

private lemma le_leadingRun_of_replicate_isPrefix {a : Bool} {w : List Bool} {p : ℕ}
    (h : List.replicate p a <+: w) : p ≤ w.leadingRun a := by
  induction p generalizing w with
  | zero => exact Nat.zero_le _
  | succ p ih =>
    rcases h with ⟨t, ht⟩
    rw [List.replicate_succ, List.cons_append] at ht
    subst ht
    rw [List.leadingRun_cons_self]
    exact Nat.succ_le_succ (ih ⟨t, rfl⟩)

lemma replicate_isInfix_iff_le_longestRun (a : Bool) (p : ℕ) (w : List Bool) :
    List.replicate p a <:+: w ↔ p ≤ w.longestRun a := by
  induction w with
  | nil =>
    cases p with
    | zero => simp
    | succ p => simp [List.replicate_succ]
  | cons b w ih =>
    rw [List.infix_cons_iff, List.longestRun_cons, le_max_iff, ← ih]
    exact or_congr ⟨le_leadingRun_of_replicate_isPrefix, replicate_isPrefix_of_le_leadingRun⟩
      Iff.rfl

/-- A binary word `w` belongs to $F_n(p)$ iff `w` has length `n` and does not contain $1^p$ as a
contiguous factor (`infix`). -/
lemma mem_fibWords_iff_not_infix {n p : ℕ} {w : List Bool} :
    w ∈ fibWords n p ↔ w.length = n ∧ ¬ List.replicate p true <:+: w := by
  rw [mem_fibWords, replicate_isInfix_iff_le_longestRun, not_le]

/-- For $p = 2$, $F_n(2)$ coincides with `List.solusWords n` (words with no two adjacent $1$'s). -/
lemma fibWords_two_eq_solusWords (n : ℕ) : fibWords n 2 = List.solusWords n := by
  ext w
  rw [mem_fibWords, List.mem_solusWords, List.isSolus_iff_longestRun_le_one]
  omega

/-- $F_n(2)$ is enumerated by the Fibonacci numbers `Nat.fib (n + 2)`. -/
theorem card_fibWords_two (n : ℕ) : (fibWords n 2).card = Nat.fib (n + 2) := by
  rw [fibWords_two_eq_solusWords, List.card_solusWords]

/-- The finite set $F_n(p,k)$ of length-$n$ binary words of weight $k$ with no $p$ consecutive
$1$'s. -/
def fibWeightWords (n p k : ℕ) : Finset (List Bool) :=
  (fibWords n p).filter (fun w => weight w = k)

@[simp]
lemma mem_fibWeightWords {n p k : ℕ} {w : List Bool} :
    w ∈ fibWeightWords n p k ↔ w.length = n ∧ w.longestRun true < p ∧ weight w = k := by
  simp only [fibWeightWords, mem_filter, mem_fibWords, and_assoc]

lemma mem_fibWeightWords_two_iff_isSolus {n k : ℕ} {w : List Bool} :
    w ∈ fibWeightWords n 2 k ↔ w.length = n ∧ w.IsSolus ∧ weight w = k := by
  rw [mem_fibWeightWords, List.isSolus_iff_longestRun_le_one]
  omega

/-! ## Prefix-Constrained Binary Words (`C_n(p,k)`) -/

/-- A binary word `w` is $p$-prefix-constrained if every prefix `u <+: w` contains at least $p$
times as many $0$'s as $1$'s. -/
def IsPrefixConstrained (p : ℕ) (w : List Bool) : Prop :=
  ∀ u : List Bool, u <+: w → p * u.count true ≤ u.count false

lemma isPrefixConstrained_iff_forall_take (p : ℕ) (w : List Bool) :
    IsPrefixConstrained p w ↔
      ∀ m ≤ w.length, p * (w.take m).count true ≤ (w.take m).count false := by
  constructor
  · intro h m _
    exact h (w.take m) (List.take_prefix m w)
  · intro h u hu
    rcases hu with ⟨t, rfl⟩
    have hlen : u.length ≤ (u ++ t).length := by simp
    have htake : (u ++ t).take u.length = u := List.take_left
    simpa [htake] using h u.length hlen

lemma isPrefixConstrained_iff_forall_prefix_length (p : ℕ) (w : List Bool) :
    IsPrefixConstrained p w ↔ ∀ u : List Bool, u <+: w → (p + 1) * weight u ≤ u.length := by
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  have hlen := count_false_add_weight u
  rw [ ← weight_eq_count_true, Nat.add_mul, Nat.one_mul]
  omega

instance instDecidableIsPrefixConstrained (p : ℕ) (w : List Bool) :
    Decidable (IsPrefixConstrained p w) :=
  decidable_of_iff
    (((List.range (w.length + 1)).all (fun m =>
      decide (p * (w.take m).count true ≤ (w.take m).count false))) = true)
    (by
      rw [List.all_eq_true, isPrefixConstrained_iff_forall_take]
      refine forall_congr' fun m => ?_
      rw [List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq])

@[simp]
lemma isPrefixConstrained_zero (w : List Bool) : IsPrefixConstrained 0 w := by
  intro u _
  simp

@[simp]
lemma isPrefixConstrained_nil (p : ℕ) : IsPrefixConstrained p [] := by
  intro u hu
  rcases List.prefix_nil.mp hu with rfl
  simp

@[simp]
lemma isPrefixConstrained_replicate_false (p n : ℕ) :
    IsPrefixConstrained p (List.replicate n false) := by
  rw [isPrefixConstrained_iff_forall_prefix_length]
  intro u hu
  rcases hu with ⟨t, ht⟩
  have hwt : weight (List.replicate n false) = 0 := weight_replicate_false n
  rw [← ht, weight_append] at hwt
  have hu0 : weight u = 0 := by omega
  simp [hu0]

private lemma prefix_append_singleton_iff {u w : List Bool} {b : Bool} :
    u <+: w ++ [b] ↔ u <+: w ∨ u = w ++ [b] := by
  constructor
  · rintro ⟨t, ht⟩
    rcases List.eq_nil_or_concat t with rfl | ⟨t', c, rfl⟩
    · exact Or.inr (by simpa using ht)
    · rw [List.concat_eq_append, ← List.append_assoc] at ht
      exact Or.inl ⟨t', List.append_inj_left' ht rfl⟩
  · rintro (h | rfl)
    · exact h.trans (List.prefix_append w [b])
    · exact List.prefix_rfl

lemma isPrefixConstrained_append_false_iff (p : ℕ) (w : List Bool) :
    IsPrefixConstrained p (w ++ [false]) ↔ IsPrefixConstrained p w := by
  rw [isPrefixConstrained_iff_forall_prefix_length, isPrefixConstrained_iff_forall_prefix_length]
  constructor
  · intro h u hu
    exact h u (hu.trans (List.prefix_append w [false]))
  · intro h u hu
    rcases prefix_append_singleton_iff.mp hu with hpref | rfl
    · exact h u hpref
    · have hw := h w List.prefix_rfl
      simp only [weight_append, weight_cons_false, weight_nil, Nat.add_zero, List.length_append,
        List.length_singleton]
      omega

lemma isPrefixConstrained_append_true_iff {p : ℕ} {w : List Bool}
    (hfull : (p + 1) * (weight w + 1) ≤ w.length + 1) :
    IsPrefixConstrained p (w ++ [true]) ↔ IsPrefixConstrained p w := by
  rw [isPrefixConstrained_iff_forall_prefix_length, isPrefixConstrained_iff_forall_prefix_length]
  constructor
  · intro h u hu
    exact h u (hu.trans (List.prefix_append w [true]))
  · intro h u hu
    rcases prefix_append_singleton_iff.mp hu with hpref | rfl
    · exact h u hpref
    · simpa [weight_append] using hfull

/-- The finite set $C_n(p,k)$ of length-$n$ binary words of weight $k$ whose every prefix contains
at least $p$ times as many $0$'s as $1$'s. -/
def prefixConstrainedWords (n p k : ℕ) : Finset (List Bool) :=
  (weightWords n k).filter (IsPrefixConstrained p)

@[simp]
lemma mem_prefixConstrainedWords {n p k : ℕ} {w : List Bool} :
    w ∈ prefixConstrainedWords n p k ↔
      w.length = n ∧ weight w = k ∧ IsPrefixConstrained p w := by
  simp [prefixConstrainedWords, and_assoc]

lemma le_length_of_mem_prefixConstrainedWords {n p k : ℕ} {w : List Bool}
    (hw : w ∈ prefixConstrainedWords n p k) : (p + 1) * k ≤ n := by
  rcases mem_prefixConstrainedWords.mp hw with ⟨hlen, hwt, hpc⟩
  have hfull := (isPrefixConstrained_iff_forall_prefix_length p w).mp hpc w List.prefix_rfl
  rwa [hlen, hwt] at hfull

lemma prefixConstrainedWords_eq_empty_of_lt {n p k : ℕ} (h : n < (p + 1) * k) :
    prefixConstrainedWords n p k = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  have hle := le_length_of_mem_prefixConstrainedWords hw
  omega

/-- For $p = 0$, $C_n(0,k)$ is the set of all length-$n$ binary words of weight $k$. -/
@[simp]
lemma prefixConstrainedWords_zero_eq_weightWords (n k : ℕ) :
    prefixConstrainedWords n 0 k = weightWords n k := by
  ext w
  simp

/-- For $p = 0$, $|C_n(0,k)| = \binom{n}{k}$. -/
lemma card_prefixConstrainedWords_zero (n k : ℕ) :
    (prefixConstrainedWords n 0 k).card = n.choose k := by
  simp

@[simp]
lemma prefixConstrainedWords_zero_weight (n p : ℕ) :
    prefixConstrainedWords n p 0 = {List.replicate n false} := by
  ext w
  simp only [mem_prefixConstrainedWords, mem_singleton]
  constructor
  · rintro ⟨hlen, hwt, _⟩
    have hmem : w ∈ weightWords n 0 := mem_weightWords.mpr ⟨hlen, hwt⟩
    rwa [weightWords_zero_right n, mem_singleton] at hmem
  · rintro rfl
    exact ⟨List.length_replicate, weight_replicate_false n, isPrefixConstrained_replicate_false p n⟩

lemma card_prefixConstrainedWords_zero_weight (n p : ℕ) :
    (prefixConstrainedWords n p 0).card = 1 := by
  simp

/-- When $n = (p + 1)k$ and $k \ge 1$, every word in $C_n(p,k)$ ends with `true` (`1`), yielding
$C_n(p,k) = C_{n-1}(p,k-1) \cdot 1$. -/
lemma prefixConstrainedWords_eq_map_true_of_eq {n p k : ℕ} (hk : 1 ≤ k) (hn : n = (p + 1) * k) :
    prefixConstrainedWords n p k =
      (prefixConstrainedWords (n - 1) p (k - 1)).map (appendSuffixEmb [true]) := by
  have hpk_pos : 1 ≤ (p + 1) * k := Nat.mul_pos (Nat.succ_pos p) hk
  have hn_pos : 1 ≤ n := by omega
  ext w
  simp only [mem_prefixConstrainedWords, mem_map, appendSuffixEmb_apply]
  constructor
  · rintro ⟨hlen, hwt, hpc⟩
    have hne : w.reverse ≠ [] := by
      intro hnil
      have : w.reverse.length = 0 := by simp [hnil]
      rw [List.length_reverse] at this
      omega
    rcases List.exists_cons_of_ne_nil hne with ⟨b, u, hrev⟩
    have hw : w = u.reverse ++ [b] := by simpa using congrArg List.reverse hrev
    subst hw
    have hu_len : u.reverse.length = n - 1 := by
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    cases b with
    | false =>
      have hu_wt : weight u.reverse = k := by simpa using hwt
      have hu_pc : IsPrefixConstrained p u.reverse :=
        (isPrefixConstrained_append_false_iff p u.reverse).mp hpc
      have hle := le_length_of_mem_prefixConstrainedWords
        (mem_prefixConstrainedWords.mpr ⟨hu_len, hu_wt, hu_pc⟩)
      omega
    | true =>
      have hu_wt : weight u.reverse = k - 1 := by
        simp only [weight_append, weight_cons_true, weight_nil] at hwt
        omega
      have hfull : (p + 1) * (weight u.reverse + 1) ≤ u.reverse.length + 1 := by
        have hk1 : weight u.reverse + 1 = k := by omega
        rw [hk1, hu_len]
        omega
      have hu_pc : IsPrefixConstrained p u.reverse :=
        (isPrefixConstrained_append_true_iff hfull).mp hpc
      exact ⟨u.reverse, ⟨hu_len, hu_wt, hu_pc⟩, rfl⟩
  · rintro ⟨u, ⟨hu_len, hu_wt, hu_pc⟩, rfl⟩
    have hk1 : weight u + 1 = k := by omega
    have hfull : (p + 1) * (weight u + 1) ≤ u.length + 1 := by
      rw [hk1, hu_len]
      omega
    refine ⟨?_, ?_, (isPrefixConstrained_append_true_iff hfull).mpr hu_pc⟩
    · simp only [List.length_append, List.length_singleton, hu_len]
      omega
    · simp only [weight_append, weight_cons_true, weight_nil, hk1]

/-- When $n > (p + 1)k$ and $k \ge 1$, $C_n(p,k)$ decomposes as the disjoint union
$C_{n-1}(p,k) \cdot 0 \;\sqcup\; C_{n-1}(p,k-1) \cdot 1$. -/
lemma prefixConstrainedWords_eq_disjUnion_of_lt {n p k : ℕ} (hk : 1 ≤ k)
    (hn : (p + 1) * k < n) :
    prefixConstrainedWords n p k =
      ((prefixConstrainedWords (n - 1) p k).map (appendSuffixEmb [false])).disjUnion
        ((prefixConstrainedWords (n - 1) p (k - 1)).map (appendSuffixEmb [true]))
        (Finset.disjoint_left.mpr fun _ h₁ h₂ => by
          rcases mem_map.mp h₁ with ⟨u, _, rfl⟩
          rcases mem_map.mp h₂ with ⟨v, _, h⟩
          have hlast := congrArg List.getLast? h
          simp at hlast) := by
  have hpk_pos : 1 ≤ (p + 1) * k := Nat.mul_pos (Nat.succ_pos p) hk
  have hn_pos : 1 ≤ n := by omega
  ext w
  simp only [mem_prefixConstrainedWords, mem_disjUnion, mem_map, appendSuffixEmb_apply]
  constructor
  · rintro ⟨hlen, hwt, hpc⟩
    have hne : w.reverse ≠ [] := by
      intro hnil
      have : w.reverse.length = 0 := by simp [hnil]
      rw [List.length_reverse] at this
      omega
    rcases List.exists_cons_of_ne_nil hne with ⟨b, u, hrev⟩
    have hw : w = u.reverse ++ [b] := by simpa using congrArg List.reverse hrev
    subst hw
    have hu_len : u.reverse.length = n - 1 := by
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    cases b with
    | false =>
      have hu_wt : weight u.reverse = k := by simpa using hwt
      have hu_pc : IsPrefixConstrained p u.reverse :=
        (isPrefixConstrained_append_false_iff p u.reverse).mp hpc
      exact Or.inl ⟨u.reverse, ⟨hu_len, hu_wt, hu_pc⟩, rfl⟩
    | true =>
      have hu_wt : weight u.reverse = k - 1 := by
        simp only [weight_append, weight_cons_true, weight_nil] at hwt
        omega
      have hk1 : weight u.reverse + 1 = k := by omega
      have hfull : (p + 1) * (weight u.reverse + 1) ≤ u.reverse.length + 1 := by
        rw [hk1, hu_len]
        omega
      have hu_pc : IsPrefixConstrained p u.reverse :=
        (isPrefixConstrained_append_true_iff hfull).mp hpc
      exact Or.inr ⟨u.reverse, ⟨hu_len, hu_wt, hu_pc⟩, rfl⟩
  · rintro (⟨u, ⟨hu_len, hu_wt, hu_pc⟩, rfl⟩ | ⟨u, ⟨hu_len, hu_wt, hu_pc⟩, rfl⟩)
    · refine ⟨?_, ?_, (isPrefixConstrained_append_false_iff p u).mpr hu_pc⟩
      · simp only [List.length_append, List.length_singleton, hu_len]
        omega
      · simp [hu_wt]
    · have hk1 : weight u + 1 = k := by omega
      have hfull : (p + 1) * (weight u + 1) ≤ u.length + 1 := by
        rw [hk1, hu_len]
        omega
      refine ⟨?_, ?_, (isPrefixConstrained_append_true_iff hfull).mpr hu_pc⟩
      · simp only [List.length_append, List.length_singleton, hu_len]
        omega
      · simp only [weight_append, weight_cons_true, weight_nil, hk1]

private lemma mul_choose_pred_le_choose {n p k : ℕ} (hk : 1 ≤ k) (hn : (p + 1) * k ≤ n) :
    p * n.choose (k - 1) ≤ n.choose k := by
  cases k with
  | zero => omega
  | succ m =>
    have h1 := Nat.choose_succ_right_eq n m
    have h2 : p * (m + 1) ≤ n - m := by
      have : p * (m + 1) + (m + 1) ≤ n := by simpa [Nat.add_mul] using hn
      omega
    have h3 : (p * n.choose m) * (m + 1) ≤ n.choose (m + 1) * (m + 1) := by
      calc (p * n.choose m) * (m + 1)
          = n.choose m * (p * (m + 1)) := by ring
        _ ≤ n.choose m * (n - m) := Nat.mul_le_mul_left _ h2
        _ = n.choose (m + 1) * (m + 1) := h1.symm
    exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos m)

private lemma choose_eq_mul_choose_pred_of_eq {n p k : ℕ} (hk : 1 ≤ k)
    (hn : n = (p + 1) * k - 1) :
    n.choose k = p * n.choose (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    have h1 := Nat.choose_succ_right_eq n m
    have h2 : n - m = p * (m + 1) := by
      have : (p + 1) * (m + 1) = p * (m + 1) + (m + 1) := by ring
      omega
    rw [h2] at h1
    have h3 : n.choose (m + 1) * (m + 1) = (p * n.choose m) * (m + 1) := by
      calc n.choose (m + 1) * (m + 1) = n.choose m * (p * (m + 1)) := h1
        _ = (p * n.choose m) * (m + 1) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h3

/-- **Equation (1)**: For $k \ge 1$ and $(p + 1)k \le n$,
$|C_n(p,k)| = \binom{n}{k} - p \binom{n}{k-1}$. -/
theorem card_prefixConstrainedWords (n p k : ℕ) (hk : 1 ≤ k) (hn : (p + 1) * k ≤ n) :
    (prefixConstrainedWords n p k).card = n.choose k - p * n.choose (k - 1) := by
  induction hsum : n + k using Nat.strongRecOn generalizing n k with
  | ind s ih =>
    subst hsum
    have hpk_pos : 1 ≤ (p + 1) * k := Nat.mul_pos (Nat.succ_pos p) hk
    have hn_pos : 1 ≤ n := by omega
    cases k with
    | zero => omega
    | succ m =>
      rcases eq_or_lt_of_le hn with h_eq | hlt
      · rw [prefixConstrainedWords_eq_map_true_of_eq (by omega) h_eq.symm, card_map]
        cases m with
        | zero =>
          have hn1 : n = p + 1 := by omega
          subst hn1
          change (prefixConstrainedWords p p 0).card = (p + 1).choose 1 - p * (p + 1).choose 0
          simp
        | succ m' =>
          have h_exp : (p + 1) * (m' + 1 + 1) = (p + 1) * (m' + 1) + (p + 1) := by ring
          have hih := ih (n - 1 + (m' + 1)) (by omega)
            (n - 1) (m' + 1) (by omega) (by omega) rfl
          have hsub1 : m' + 1 + 1 - 1 = m' + 1 := rfl
          have hsub0 : m' + 1 - 1 = m' := rfl
          rw [hsub1, hih, hsub0]
          have hzero := choose_eq_mul_choose_pred_of_eq (n := n - 1)
            (p := p) (k := m' + 1 + 1) (by omega) (by omega)
          rw [hsub1] at hzero
          have hle2 := mul_choose_pred_le_choose (n := n - 1)
            (p := p) (k := m' + 1) (by omega) (by omega)
          rw [hsub0] at hle2
          have h_n : n - 1 + 1 = n := by omega
          have hch1 : n.choose (m' + 1 + 1) =
              (n - 1).choose (m' + 1) + (n - 1).choose (m' + 1 + 1) := by
            conv_lhs => rw [← h_n, Nat.choose_succ_succ]
          have hch2 : n.choose (m' + 1) =
              (n - 1).choose m' + (n - 1).choose (m' + 1) := by
            conv_lhs => rw [← h_n, Nat.choose_succ_succ]
          rw [hch1, hch2, Nat.mul_add]
          omega
      · rw [prefixConstrainedWords_eq_disjUnion_of_lt (by omega) hlt, card_disjUnion,
          card_map, card_map]
        have hih1 := ih (n - 1 + (m + 1)) (by omega) (n - 1) (m + 1) (by omega) (by omega) rfl
        have hsub1 : m + 1 - 1 = m := rfl
        rw [hsub1] at hih1 ⊢
        have hle1 := mul_choose_pred_le_choose (n := n - 1) (p := p) (k := m + 1)
          (by omega) (by omega)
        rw [hsub1] at hle1
        have h_n : n - 1 + 1 = n := by omega
        cases m with
        | zero =>
          simp only [Nat.zero_add, card_prefixConstrainedWords_zero_weight, Nat.choose_zero_right,
            Nat.choose_one_right] at hih1 hle1 ⊢
          rw [hih1]
          omega
        | succ m' =>
          have h_le_pk : (p + 1) * (m' + 1) ≤ (p + 1) * (m' + 1 + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have hih2 := ih (n - 1 + (m' + 1)) (by omega) (n - 1) (m' + 1) (by omega) (by omega) rfl
          have hsub0 : m' + 1 - 1 = m' := rfl
          rw [hsub0] at hih2
          have hle2 := mul_choose_pred_le_choose (n := n - 1) (p := p) (k := m' + 1)
            (by omega) (by omega)
          rw [hsub0] at hle2
          rw [hih1, hih2]
          have hch1 : n.choose (m' + 1 + 1) =
              (n - 1).choose (m' + 1) + (n - 1).choose (m' + 1 + 1) := by
            conv_lhs => rw [← h_n, Nat.choose_succ_succ]
          have hch2 : n.choose (m' + 1) = (n - 1).choose m' + (n - 1).choose (m' + 1) := by
            conv_lhs => rw [← h_n, Nat.choose_succ_succ]
          rw [hch1, hch2, Nat.mul_add]
          omega

/-- Dyck words $C_{2n}(1,n)$ are counted by the Catalan numbers `catalan n`. -/
theorem card_prefixConstrainedWords_dyck_eq_catalan (n : ℕ) :
    (prefixConstrainedWords (2 * n) 1 n).card = catalan n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [card_prefixConstrainedWords (2 * (m + 1)) 1 (m + 1) (by omega) (by omega)]
    simp only [Nat.one_mul, Nat.add_sub_cancel]
    have hcat := succ_mul_catalan_eq_centralBinom (m + 1)
    rw [Nat.centralBinom_eq_two_mul_choose] at hcat
    have hch := Nat.choose_succ_right_eq (2 * (m + 1)) m
    have hsub : 2 * (m + 1) - m = m + 2 := by omega
    rw [hsub] at hch
    have hmul :
        (m + 2) * ((2 * (m + 1)).choose (m + 1) - (2 * (m + 1)).choose m) =
          (m + 2) * catalan (m + 1) := by
      calc (m + 2) * ((2 * (m + 1)).choose (m + 1) - (2 * (m + 1)).choose m)
          = (2 * (m + 1)).choose (m + 1) * (m + 1 + 1) -
              (2 * (m + 1)).choose m * (m + 2) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_comm (m + 2), Nat.mul_comm (m + 2)]
        _ = (2 * (m + 1)).choose (m + 1) * (m + 1 + 1) -
              (2 * (m + 1)).choose (m + 1) * (m + 1) := by rw [← hch]
        _ = (2 * (m + 1)).choose (m + 1) := by
            have : (2 * (m + 1)).choose (m + 1) * (m + 1 + 1) =
                (2 * (m + 1)).choose (m + 1) * (m + 1) + (2 * (m + 1)).choose (m + 1) := by ring
            omega
        _ = (m + 2) * catalan (m + 1) := hcat.symm
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 2) hmul

/-! ## Real-Parameter Prefix-Constrained Binary Words (`p ∈ ℝ_+`) -/

/-- A binary word `w` is $p$-prefix-constrained for a real parameter $p \in \mathbb{R}$ if every
prefix `u <+: w` satisfies $p \cdot \#_1(u) \le \#_0(u)$. -/
def IsRealPrefixConstrained (p : ℝ) (w : List Bool) : Prop :=
  ∀ u : List Bool, u <+: w → p * (u.count true : ℝ) ≤ (u.count false : ℝ)

lemma isRealPrefixConstrained_iff_forall_take (p : ℝ) (w : List Bool) :
    IsRealPrefixConstrained p w ↔
      ∀ m ≤ w.length, p * ((w.take m).count true : ℝ) ≤ ((w.take m).count false : ℝ) := by
  constructor
  · intro h m _
    exact h (w.take m) (List.take_prefix m w)
  · intro h u hu
    rcases hu with ⟨t, rfl⟩
    have hlen : u.length ≤ (u ++ t).length := by simp
    have htake : (u ++ t).take u.length = u := List.take_left
    simpa [htake] using h u.length hlen

lemma isRealPrefixConstrained_iff_forall_prefix_length (p : ℝ) (w : List Bool) :
    IsRealPrefixConstrained p w ↔
      ∀ u : List Bool, u <+: w → (p + 1) * (weight u : ℝ) ≤ (u.length : ℝ) := by
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  have hlen : (u.count false : ℝ) + (weight u : ℝ) = (u.length : ℝ) := by
    exact_mod_cast count_false_add_weight u
  rw [weight_eq_count_true] at hlen ⊢
  constructor <;> intro h <;> linarith

noncomputable instance instDecidableIsRealPrefixConstrained (p : ℝ) (w : List Bool) :
    Decidable (IsRealPrefixConstrained p w) :=
  Classical.propDecidable _

@[simp]
lemma isRealPrefixConstrained_natCast (p : ℕ) (w : List Bool) :
    IsRealPrefixConstrained (p : ℝ) w ↔ IsPrefixConstrained p w := by
  unfold IsRealPrefixConstrained IsPrefixConstrained
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  exact_mod_cast Iff.rfl

/-- The finite set $C_n(p,k)$ of length-$n$ binary words of weight $k$ for a real parameter
$p \in \mathbb{R}$. -/
noncomputable def realPrefixConstrainedWords (n : ℕ) (p : ℝ) (k : ℕ) : Finset (List Bool) :=
  (weightWords n k).filter (IsRealPrefixConstrained p)

@[simp]
lemma mem_realPrefixConstrainedWords {n : ℕ} {p : ℝ} {k : ℕ} {w : List Bool} :
    w ∈ realPrefixConstrainedWords n p k ↔
      w.length = n ∧ weight w = k ∧ IsRealPrefixConstrained p w := by
  simp [realPrefixConstrainedWords, and_assoc]

@[simp]
lemma realPrefixConstrainedWords_natCast (n p k : ℕ) :
    realPrefixConstrainedWords n (p : ℝ) k = prefixConstrainedWords n p k := by
  ext w
  simp

end Papers.arxiv_2406_16405
