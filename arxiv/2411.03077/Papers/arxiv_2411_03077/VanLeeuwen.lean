module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Carlson, Brian Hopkins, James A.
   Sellers, "Enumeration modulo 4 of overpartitions wherein only even parts can be overlined",
   arXiv:2411.03077, https://arxiv.org/abs/2411.03077, DOI:
   https://doi.org/10.47443/dml.2024.130. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Van Leeuwen's Partition Involution

This module formalizes Marc van Leeuwen's split-and-merge involution on integer partitions that do
not consist solely of distinct odd parts, proved under standard Lean axioms.

For a nonnegative integer `n`, let `R(n) = P(n) \ Q_o(n)` (`nonOddDistincts n`) be the finite set
of partitions of `n` that do not consist of distinct odd parts, partitioned by number-of-parts
parity into `R^e(n)` (`evenLenNonOddDistincts n`, counted by `reCount n`) and `R^o(n)`
(`oddLenNonOddDistincts n`, counted by `roCount n`). For every `p ∈ R(n)`:

1. Choose the least positive odd integer `m` (`vanLeeuwenOddParam p`) such that the multiset of
   parts of `p` of the form `2 ^ k * m` (`vanLeeuwenFiber p m`) is nonempty and not `{m}`.
2. Choose the largest `k` (`vanLeeuwenExpParam p`) such that `2 ^ k * m` is a part of `p`.
3. If `2 ^ k * m` occurs with multiplicity `1` in `p`, then `k ≠ 0` and `vanLeeuwenMap` splits
   that single part into two parts equal to `2 ^ (k - 1) * m`.
4. If `2 ^ k * m` occurs at least twice in `p`, `vanLeeuwenMap` merges two copies of `2 ^ k * m`
   into a single part `2 ^ (k + 1) * m`.

Outside `R(n)` (that is, on `Q_o(n)`), `vanLeeuwenMap` acts as the identity so that it is a total
involution on `Nat.Partition n`. On `R(n)`, `vanLeeuwenMap` preserves `R(n)`, is involutive, and
changes the number of parts by `±1`, inducing an explicit bijection `vanLeeuwenEquiv n` between
`R^e(n)` and `R^o(n)` and proving `reCount n = roCount n` for all `n : ℕ` (with `R(n)` nonempty
for every `n ≥ 2`).

## Main declarations

- `Papers.arxiv_2411_03077.nonOddDistincts`, `Papers.arxiv_2411_03077.evenLenNonOddDistincts`,
  `Papers.arxiv_2411_03077.oddLenNonOddDistincts`, `Papers.arxiv_2411_03077.reCount`,
  `Papers.arxiv_2411_03077.roCount`, `Papers.arxiv_2411_03077.reCount_add_roCount`
- `Papers.arxiv_2411_03077.vanLeeuwenFiber`, `Papers.arxiv_2411_03077.vanLeeuwenOddParam`,
  `Papers.arxiv_2411_03077.vanLeeuwenExpParam`, `Papers.arxiv_2411_03077.vanLeeuwenMap`
- `Papers.arxiv_2411_03077.vanLeeuwenMap_of_mem_oddDistincts`,
  `Papers.arxiv_2411_03077.vanLeeuwenMap_mem_nonOddDistincts`,
  `Papers.arxiv_2411_03077.vanLeeuwenMap_involutive`,
  `Papers.arxiv_2411_03077.vanLeeuwenMap_vanLeeuwenMap`,
  `Papers.arxiv_2411_03077.card_parts_vanLeeuwenMap`,
  `Papers.arxiv_2411_03077.even_card_parts_vanLeeuwenMap_iff`,
  `Papers.arxiv_2411_03077.odd_card_parts_vanLeeuwenMap_iff`,
  `Papers.arxiv_2411_03077.vanLeeuwenMap_ne_self`
- `Papers.arxiv_2411_03077.vanLeeuwenEquiv`, `Papers.arxiv_2411_03077.reCount_eq_roCount`
- `Papers.arxiv_2411_03077.vanLeeuwenMap_example_23`,
  `Papers.arxiv_2411_03077.reCount_eight_and_roCount_eight`,
  `Papers.arxiv_2411_03077.vanLeeuwenMap_six_two`,
  `Papers.arxiv_2411_03077.vanLeeuwenMap_four_four`

## Source correspondence

Corresponds to `main.tex`, §2.2 ("Van Leeuwen's involution",
lines 277–312):
- Definitions of `R(n)`, `r^e(n)`, `r^o(n)` and the identity `r^e(n) = r^o(n)` (line 280).
- Explicit algorithmic definition of van Leeuwen's map and length-change property (lines 282–294).
- Inline example `(6, 6, 5, 5, 1) ↦ (12, 5, 5, 1)` at `n = 23` (line 294).
- Enumeration `r^e(8) = r^o(8) = 10` and pairings for `R(8)` in Table 4 (`\label{ltab}`,
  lines 296–312).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03077

/-! ### Non-Odd-Distinct Partitions and Length-Parity Subsets -/

/-- The finite set `R(n) = P(n) \ Q_o(n)` of partitions of `n` that do not consist solely of
distinct odd parts. -/
def nonOddDistincts (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ \ Nat.Partition.oddDistincts n

theorem nonOddDistincts_def (n : ℕ) :
    nonOddDistincts n = Finset.univ \ Nat.Partition.oddDistincts n :=
  rfl

@[simp, grind =]
theorem mem_nonOddDistincts {n : ℕ} {p : Nat.Partition n} :
    p ∈ nonOddDistincts n ↔ p ∉ Nat.Partition.oddDistincts n := by
  simp [nonOddDistincts]

private theorem mem_oddDistincts_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.oddDistincts n ↔ (∀ i ∈ p.parts, ¬ Even i) ∧ p.parts.Nodup := by
  simp [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.restricted,
    Nat.Partition.distincts]

private theorem mem_nonOddDistincts_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ nonOddDistincts n ↔ ¬ ((∀ i ∈ p.parts, ¬ Even i) ∧ p.parts.Nodup) := by
  rw [mem_nonOddDistincts, mem_oddDistincts_iff]

@[simp]
theorem nonOddDistincts_zero : nonOddDistincts 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_nonOddDistincts_iff, Nat.Partition.partition_zero_parts p] at hp
  exact hp (by simp)

@[simp]
theorem nonOddDistincts_one : nonOddDistincts 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_nonOddDistincts_iff, Nat.Partition.partition_one_parts p] at hp
  refine hp ⟨fun i hi ↦ ?_, Multiset.nodup_singleton 1⟩
  rw [Multiset.mem_singleton] at hi
  subst hi
  exact Nat.not_even_iff_odd.mpr ⟨0, rfl⟩

/-- For every `n ≥ 2`, the set of partitions of `n` not consisting of distinct odd parts is
nonempty, witnessed by the all-ones partition `(1^n)`. -/
theorem nonOddDistincts_nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (nonOddDistincts n).Nonempty := by
  refine ⟨TauCeti.Nat.Partition.ones n, ?_⟩
  rw [mem_nonOddDistincts_iff]
  intro ⟨_, hnodup⟩
  rw [TauCeti.Nat.Partition.ones_parts, Multiset.nodup_iff_count_le_one] at hnodup
  have h1 := hnodup 1
  rw [Multiset.count_replicate_self] at h1
  omega

/-- The finite set `R^e(n)` of partitions in `nonOddDistincts n` with an even number of parts. -/
def evenLenNonOddDistincts (n : ℕ) : Finset (Nat.Partition n) :=
  (nonOddDistincts n).filter fun p ↦ Even p.parts.card

theorem evenLenNonOddDistincts_def (n : ℕ) :
    evenLenNonOddDistincts n = (nonOddDistincts n).filter fun p ↦ Even p.parts.card :=
  rfl

@[simp, grind =]
theorem mem_evenLenNonOddDistincts {n : ℕ} {p : Nat.Partition n} :
    p ∈ evenLenNonOddDistincts n ↔ p ∈ nonOddDistincts n ∧ Even p.parts.card :=
  Finset.mem_filter

/-- The finite set `R^o(n)` of partitions in `nonOddDistincts n` with an odd number of parts. -/
def oddLenNonOddDistincts (n : ℕ) : Finset (Nat.Partition n) :=
  (nonOddDistincts n).filter fun p ↦ Odd p.parts.card

theorem oddLenNonOddDistincts_def (n : ℕ) :
    oddLenNonOddDistincts n = (nonOddDistincts n).filter fun p ↦ Odd p.parts.card :=
  rfl

@[simp, grind =]
theorem mem_oddLenNonOddDistincts {n : ℕ} {p : Nat.Partition n} :
    p ∈ oddLenNonOddDistincts n ↔ p ∈ nonOddDistincts n ∧ Odd p.parts.card :=
  Finset.mem_filter

/-- The even-length and odd-length subsets of `nonOddDistincts n` are disjoint. -/
theorem disjoint_evenLen_oddLen_nonOddDistincts (n : ℕ) :
    Disjoint (evenLenNonOddDistincts n) (oddLenNonOddDistincts n) := by
  rw [Finset.disjoint_left]
  intro p he ho
  exact (Nat.not_odd_iff_even.mpr (mem_evenLenNonOddDistincts.mp he).2)
    (mem_oddLenNonOddDistincts.mp ho).2

/-- The even-length and odd-length subsets partition `nonOddDistincts n`. -/
theorem union_evenLen_oddLen_nonOddDistincts (n : ℕ) :
    evenLenNonOddDistincts n ∪ oddLenNonOddDistincts n = nonOddDistincts n := by
  ext p
  simp only [Finset.mem_union, mem_evenLenNonOddDistincts, mem_oddLenNonOddDistincts]
  constructor
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  · intro hp
    rcases Nat.even_or_odd p.parts.card with he | ho
    · exact Or.inl ⟨hp, he⟩
    · exact Or.inr ⟨hp, ho⟩

/-- The number `r^e(n)` of partitions of `n` not consisting of distinct odd parts that have an even
number of parts. -/
def reCount (n : ℕ) : ℕ :=
  (evenLenNonOddDistincts n).card

theorem reCount_def (n : ℕ) : reCount n = (evenLenNonOddDistincts n).card :=
  rfl

/-- The number `r^o(n)` of partitions of `n` not consisting of distinct odd parts that have an odd
number of parts. -/
def roCount (n : ℕ) : ℕ :=
  (oddLenNonOddDistincts n).card

theorem roCount_def (n : ℕ) : roCount n = (oddLenNonOddDistincts n).card :=
  rfl

@[simp]
theorem reCount_zero : reCount 0 = 0 := by
  simp [reCount, evenLenNonOddDistincts]

@[simp]
theorem roCount_zero : roCount 0 = 0 := by
  simp [roCount, oddLenNonOddDistincts]

@[simp]
theorem reCount_one : reCount 1 = 0 := by
  simp [reCount, evenLenNonOddDistincts]

@[simp]
theorem roCount_one : roCount 1 = 0 := by
  simp [roCount, oddLenNonOddDistincts]

/-- The even-length and odd-length counts sum to the cardinality of `nonOddDistincts n`. -/
theorem reCount_add_roCount (n : ℕ) :
    reCount n + roCount n = (nonOddDistincts n).card := by
  rw [reCount_def, roCount_def,
    ← Finset.card_union_of_disjoint (disjoint_evenLen_oddLen_nonOddDistincts n),
    union_evenLen_oddLen_nonOddDistincts]

/-! ### Private 2-Adic Decomposition Helpers -/

private theorem odd_pos {m : ℕ} (hm : Odd m) : 0 < m := by
  obtain ⟨k, rfl⟩ := hm
  omega

private def oddCore : ℕ → ℕ
  | 0 => 0
  | n + 1 => if Even (n + 1) then oddCore ((n + 1) / 2) else n + 1

private def twoExp : ℕ → ℕ
  | 0 => 0
  | n + 1 => if Even (n + 1) then twoExp ((n + 1) / 2) + 1 else 0

private theorem oddCore_two_mul {x : ℕ} (hx : 0 < x) : oddCore (2 * x) = oddCore x := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * x = n + 1 := ⟨2 * x - 1, by omega⟩
  have hev : Even (n + 1) := ⟨x, by omega⟩
  have hdiv : (n + 1) / 2 = x := by omega
  rw [hn, oddCore.eq_2]
  split_ifs
  rw [hdiv]

private theorem twoExp_two_mul {x : ℕ} (hx : 0 < x) : twoExp (2 * x) = twoExp x + 1 := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * x = n + 1 := ⟨2 * x - 1, by omega⟩
  have hev : Even (n + 1) := ⟨x, by omega⟩
  have hdiv : (n + 1) / 2 = x := by omega
  rw [hn, twoExp.eq_2]
  split_ifs
  rw [hdiv]

private theorem oddCore_of_odd {m : ℕ} (hm : Odd m) : oddCore m = m := by
  obtain ⟨k, rfl⟩ := hm
  have hne : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
  change oddCore (Nat.succ (2 * k)) = 2 * k + 1
  rw [oddCore.eq_2]
  split_ifs
  rfl

private theorem twoExp_of_odd {m : ℕ} (hm : Odd m) : twoExp m = 0 := by
  obtain ⟨k, rfl⟩ := hm
  have hne : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
  change twoExp (Nat.succ (2 * k)) = 0
  rw [twoExp.eq_2]
  split_ifs
  rfl

private theorem oddCore_two_pow_mul_of_odd {m : ℕ} (hm : Odd m) (k : ℕ) :
    oddCore (2 ^ k * m) = m := by
  induction k with
  | zero => simpa using oddCore_of_odd hm
  | succ k ih =>
    have hpos : 0 < 2 ^ k * m := Nat.mul_pos (Nat.two_pow_pos k) (odd_pos hm)
    rw [pow_succ', mul_assoc, oddCore_two_mul hpos, ih]

private theorem twoExp_two_pow_mul_of_odd {m : ℕ} (hm : Odd m) (k : ℕ) :
    twoExp (2 ^ k * m) = k := by
  induction k with
  | zero => simpa using twoExp_of_odd hm
  | succ k ih =>
    have hpos : 0 < 2 ^ k * m := Nat.mul_pos (Nat.two_pow_pos k) (odd_pos hm)
    rw [pow_succ', mul_assoc, twoExp_two_mul hpos, ih]

private theorem oddCore_odd_and_decomp {a : ℕ} (ha : 0 < a) :
    Odd (oddCore a) ∧ 2 ^ twoExp a * oddCore a = a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases Nat.even_or_odd a with ⟨b, hb⟩ | hodd
    · have hb_pos : 0 < b := by omega
      have hb_lt : b < a := by omega
      have ha2 : a = 2 * b := by omega
      obtain ⟨ho, hd⟩ := ih b hb_lt hb_pos
      rw [ha2, oddCore_two_mul hb_pos, twoExp_two_mul hb_pos, pow_succ', mul_assoc, hd]
      exact ⟨ho, rfl⟩
    · rw [oddCore_of_odd hodd, twoExp_of_odd hodd, pow_zero, one_mul]
      exact ⟨hodd, rfl⟩

private theorem oddCore_odd {a : ℕ} (ha : 0 < a) : Odd (oddCore a) :=
  (oddCore_odd_and_decomp ha).1

private theorem two_pow_twoExp_mul_oddCore {a : ℕ} (ha : 0 < a) :
    2 ^ twoExp a * oddCore a = a :=
  (oddCore_odd_and_decomp ha).2

/-! ### Dyadic Fibers and Van Leeuwen Parameters -/

/-- The multiset of parts of `p` of the form `2 ^ k * m` for `k ≥ 0`. -/
def vanLeeuwenFiber {n : ℕ} (p : Nat.Partition n) (m : ℕ) : Multiset ℕ :=
  p.parts.filter fun a ↦ ∃ k ≤ a, a = 2 ^ k * m

theorem vanLeeuwenFiber_def {n : ℕ} (p : Nat.Partition n) (m : ℕ) :
    vanLeeuwenFiber p m = p.parts.filter fun a ↦ ∃ k ≤ a, a = 2 ^ k * m :=
  rfl

@[simp, grind =]
theorem mem_vanLeeuwenFiber {n : ℕ} {p : Nat.Partition n} {m a : ℕ} :
    a ∈ vanLeeuwenFiber p m ↔ a ∈ p.parts ∧ ∃ k, a = 2 ^ k * m := by
  rw [vanLeeuwenFiber, Multiset.mem_filter]
  refine ⟨fun ⟨ha, k, _, h⟩ ↦ ⟨ha, k, h⟩, fun ⟨ha, k, hk⟩ ↦ ⟨ha, k, ?_, hk⟩⟩
  have hapos : 0 < a := p.parts_pos ha
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hk; omega
    · exact hm
  calc
    k ≤ 2 ^ k := Nat.le_of_lt k.lt_two_pow_self
    _ ≤ 2 ^ k * m := Nat.le_mul_of_pos_right _ hmpos
    _ = a := hk.symm

private theorem vanLeeuwenFiber_eq_filter_oddCore {n : ℕ} (p : Nat.Partition n) {m : ℕ}
    (hm : Odd m) :
    vanLeeuwenFiber p m = p.parts.filter fun a ↦ oddCore a = m := by
  rw [vanLeeuwenFiber]
  refine Multiset.filter_congr fun a ha ↦ ?_
  have hapos : 0 < a := p.parts_pos ha
  constructor
  · rintro ⟨k, _, rfl⟩
    exact oddCore_two_pow_mul_of_odd hm k
  · intro hcore
    refine ⟨twoExp a, ?_, ?_⟩
    · calc
        twoExp a ≤ 2 ^ twoExp a := Nat.le_of_lt (twoExp a).lt_two_pow_self
        _ ≤ 2 ^ twoExp a * oddCore a := Nat.le_mul_of_pos_right _ (hcore ▸ odd_pos hm)
        _ = a := two_pow_twoExp_mul_oddCore hapos
    · rw [← hcore, two_pow_twoExp_mul_oddCore hapos]

/-- A partition of `n` belongs to `nonOddDistincts n` if and only if there exists an odd integer
`m` whose dyadic fiber of parts of the form `2 ^ k * m` is nonempty and not the singleton `{m}`. -/
theorem mem_nonOddDistincts_iff_exists_vanLeeuwenFiber {n : ℕ} {p : Nat.Partition n} :
    p ∈ nonOddDistincts n ↔
      ∃ m, Odd m ∧ vanLeeuwenFiber p m ≠ 0 ∧ vanLeeuwenFiber p m ≠ {m} := by
  rw [mem_nonOddDistincts_iff]
  constructor
  · intro hnot
    by_contra! hall
    apply hnot
    refine ⟨?_, ?_⟩
    · intro a ha
      have hapos : 0 < a := p.parts_pos ha
      have hm : Odd (oddCore a) := oddCore_odd hapos
      have hmem : a ∈ vanLeeuwenFiber p (oddCore a) := by
        rw [vanLeeuwenFiber_eq_filter_oddCore p hm, Multiset.mem_filter]
        exact ⟨ha, rfl⟩
      have hne : vanLeeuwenFiber p (oddCore a) ≠ 0 :=
        Multiset.ne_zero_iff_exists_mem.mpr ⟨a, hmem⟩
      have hsing : vanLeeuwenFiber p (oddCore a) = {oddCore a} := hall (oddCore a) hm hne
      rw [hsing, Multiset.mem_singleton] at hmem
      exact Nat.not_even_iff_odd.mpr (hmem.symm ▸ hm)
    · rw [Multiset.nodup_iff_count_le_one]
      intro a
      by_cases ha : a ∈ p.parts
      · have hapos : 0 < a := p.parts_pos ha
        have hm : Odd (oddCore a) := oddCore_odd hapos
        have hmem : a ∈ vanLeeuwenFiber p (oddCore a) := by
          rw [vanLeeuwenFiber_eq_filter_oddCore p hm, Multiset.mem_filter]
          exact ⟨ha, rfl⟩
        have hsing : vanLeeuwenFiber p (oddCore a) = {oddCore a} :=
          hall (oddCore a) hm (Multiset.ne_zero_iff_exists_mem.mpr ⟨a, hmem⟩)
        have ha_eq : a = oddCore a := Multiset.mem_singleton.mp (hsing ▸ hmem)
        have hcnt : (vanLeeuwenFiber p (oddCore a)).count a = p.parts.count a := by
          rw [vanLeeuwenFiber_eq_filter_oddCore p hm, Multiset.count_filter]
          split_ifs with hc
          · rfl
          · exact absurd rfl hc
        rw [← hcnt, hsing, Multiset.count_singleton]
        split_ifs; omega
      · simp [Multiset.count_eq_zero_of_notMem ha]
  · rintro ⟨m, hm, hne, hnsing⟩ ⟨hodd, hnodup⟩
    obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
    apply hnsing
    have hsub : ∀ x ∈ vanLeeuwenFiber p m, x = m := by
      intro x hx
      rw [vanLeeuwenFiber_eq_filter_oddCore p hm, Multiset.mem_filter] at hx
      have hxodd : Odd x := Nat.not_even_iff_odd.mp (hodd x hx.1)
      rw [oddCore_of_odd hxodd] at hx
      exact hx.2
    have hfnodup : (vanLeeuwenFiber p m).Nodup := by
      rw [vanLeeuwenFiber]
      exact hnodup.filter _
    ext x
    by_cases hx : x = m
    · rw [hx]
      have hb_mem : m ∈ vanLeeuwenFiber p m := hsub b hb ▸ hb
      have hle : (vanLeeuwenFiber p m).count m ≤ 1 := Multiset.nodup_iff_count_le_one.mp hfnodup m
      have hpos : 1 ≤ (vanLeeuwenFiber p m).count m := Multiset.count_pos.mpr hb_mem
      rw [Multiset.count_singleton_self]
      omega
    · have hnot : x ∉ vanLeeuwenFiber p m := fun h ↦ hx (hsub x h)
      rw [Multiset.count_eq_zero_of_notMem hnot, Multiset.count_singleton]
      split_ifs
      rfl

/-- For a partition `p` of `n`, the least positive odd integer `m` such that `vanLeeuwenFiber p m`
is nonempty and not `{m}` (or `0` when `p` consists of distinct odd parts). -/
def vanLeeuwenOddParam {n : ℕ} (p : Nat.Partition n) : ℕ :=
  let s := (Finset.range (n + 1)).filter fun m ↦
    Odd m ∧ vanLeeuwenFiber p m ≠ 0 ∧ vanLeeuwenFiber p m ≠ {m}
  if h : s.Nonempty then s.min' h else 0

theorem vanLeeuwenOddParam_def {n : ℕ} (p : Nat.Partition n) :
    vanLeeuwenOddParam p =
      let s := (Finset.range (n + 1)).filter fun m ↦
        Odd m ∧ vanLeeuwenFiber p m ≠ 0 ∧ vanLeeuwenFiber p m ≠ {m}
      if h : s.Nonempty then s.min' h else 0 :=
  rfl

private theorem le_of_vanLeeuwenFiber_ne_zero {n : ℕ} {p : Nat.Partition n} {m : ℕ}
    (hne : vanLeeuwenFiber p m ≠ 0) : m ≤ n := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨hap, k, rfl⟩ := mem_vanLeeuwenFiber.mp ha
  calc
    m = 1 * m := (one_mul m).symm
    _ ≤ 2 ^ k * m := Nat.mul_le_mul_right m Nat.one_le_two_pow
    _ ≤ n := Nat.Partition.le_of_mem_parts hap

/-- Outside `nonOddDistincts n`, `vanLeeuwenOddParam` defaults to `0`. -/
theorem vanLeeuwenOddParam_eq_zero_of_mem_oddDistincts {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.oddDistincts n) : vanLeeuwenOddParam p = 0 := by
  have hnot : p ∉ nonOddDistincts n := by simp [hp]
  rw [mem_nonOddDistincts_iff_exists_vanLeeuwenFiber] at hnot
  push Not at hnot
  dsimp only [vanLeeuwenOddParam]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    simp only [Finset.mem_filter] at hm
    exact absurd (hnot m hm.2.1 hm.2.2.1) hm.2.2.2
  · rfl

/-- For `p ∈ nonOddDistincts n`, `vanLeeuwenOddParam p` is odd (and hence positive), has nonempty
dyadic fiber different from `{vanLeeuwenOddParam p}`, and is minimal among all such odd integers. -/
theorem vanLeeuwenOddParam_spec {n : ℕ} {p : Nat.Partition n} (hp : p ∈ nonOddDistincts n) :
    Odd (vanLeeuwenOddParam p) ∧
      vanLeeuwenFiber p (vanLeeuwenOddParam p) ≠ 0 ∧
      vanLeeuwenFiber p (vanLeeuwenOddParam p) ≠ {vanLeeuwenOddParam p} ∧
      ∀ m, Odd m → vanLeeuwenFiber p m ≠ 0 → vanLeeuwenFiber p m ≠ {m} →
        vanLeeuwenOddParam p ≤ m := by
  obtain ⟨m₀, hm₀, hne₀, hns₀⟩ := mem_nonOddDistincts_iff_exists_vanLeeuwenFiber.mp hp
  let s := (Finset.range (n + 1)).filter fun m ↦
    Odd m ∧ vanLeeuwenFiber p m ≠ 0 ∧ vanLeeuwenFiber p m ≠ {m}
  have hm₀_mem : m₀ ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (le_of_vanLeeuwenFiber_ne_zero hne₀), hm₀, hne₀, hns₀⟩
  have hs : s.Nonempty := ⟨m₀, hm₀_mem⟩
  have hval : vanLeeuwenOddParam p = s.min' hs := by
    dsimp only [vanLeeuwenOddParam]
    split_ifs with h
    · rfl
    · exact absurd hs h
  rw [hval]
  have hmin_mem : s.min' hs ∈ s := Finset.min'_mem s hs
  simp only [s, Finset.mem_filter] at hmin_mem
  refine ⟨hmin_mem.2.1, hmin_mem.2.2.1, hmin_mem.2.2.2, fun m hm hne hns ↦ ?_⟩
  apply Finset.min'_le s m
  simp only [s, Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (le_of_vanLeeuwenFiber_ne_zero hne), hm, hne, hns⟩

/-- For `p ∈ nonOddDistincts n`, the active parameter `vanLeeuwenOddParam p` is odd. -/
theorem vanLeeuwenOddParam_odd {n : ℕ} {p : Nat.Partition n} (hp : p ∈ nonOddDistincts n) :
    Odd (vanLeeuwenOddParam p) :=
  (vanLeeuwenOddParam_spec hp).1

/-- For `p ∈ nonOddDistincts n`, the dyadic fiber at `vanLeeuwenOddParam p` is nonempty. -/
theorem vanLeeuwenFiber_vanLeeuwenOddParam_ne_zero {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n) :
    vanLeeuwenFiber p (vanLeeuwenOddParam p) ≠ 0 :=
  (vanLeeuwenOddParam_spec hp).2.1

/-- For `p ∈ nonOddDistincts n`, the dyadic fiber at `vanLeeuwenOddParam p` is not the singleton
`{vanLeeuwenOddParam p}`. -/
theorem vanLeeuwenFiber_vanLeeuwenOddParam_ne_singleton {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n) :
    vanLeeuwenFiber p (vanLeeuwenOddParam p) ≠ {vanLeeuwenOddParam p} :=
  (vanLeeuwenOddParam_spec hp).2.2.1

/-- Minimality of `vanLeeuwenOddParam p` among all active odd dyadic fibers of `p`. -/
theorem vanLeeuwenOddParam_le {n : ℕ} {p : Nat.Partition n} (hp : p ∈ nonOddDistincts n) {m : ℕ}
    (hm : Odd m) (hne : vanLeeuwenFiber p m ≠ 0) (hns : vanLeeuwenFiber p m ≠ {m}) :
    vanLeeuwenOddParam p ≤ m :=
  (vanLeeuwenOddParam_spec hp).2.2.2 m hm hne hns

private theorem vanLeeuwenOddParam_eq_of_isLeast {n : ℕ} {p : Nat.Partition n} {m : ℕ}
    (hm : Odd m) (hne : vanLeeuwenFiber p m ≠ 0) (hns : vanLeeuwenFiber p m ≠ {m})
    (hmin : ∀ m' < m, Odd m' → vanLeeuwenFiber p m' = 0 ∨ vanLeeuwenFiber p m' = {m'}) :
    vanLeeuwenOddParam p = m := by
  have hp : p ∈ nonOddDistincts n :=
    mem_nonOddDistincts_iff_exists_vanLeeuwenFiber.mpr ⟨m, hm, hne, hns⟩
  obtain ⟨ho, hne', hns', hle⟩ := vanLeeuwenOddParam_spec hp
  have hle_m : vanLeeuwenOddParam p ≤ m := hle m hm hne hns
  by_contra hlt_ne
  have hlt : vanLeeuwenOddParam p < m := Nat.lt_of_le_of_ne hle_m hlt_ne
  rcases hmin (vanLeeuwenOddParam p) hlt ho with h0 | hs
  · exact hne' h0
  · exact hns' hs

/-- For a partition `p` of `n` with active odd parameter `m = vanLeeuwenOddParam p`, the largest
exponent `k` such that `2 ^ k * m` is a part of `p` (or `0` when none exists). -/
def vanLeeuwenExpParam {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ((Finset.range (n + 1)).filter fun k ↦ 2 ^ k * vanLeeuwenOddParam p ∈ p.parts).sup id

theorem vanLeeuwenExpParam_def {n : ℕ} (p : Nat.Partition n) :
    vanLeeuwenExpParam p =
      ((Finset.range (n + 1)).filter fun k ↦ 2 ^ k * vanLeeuwenOddParam p ∈ p.parts).sup id :=
  rfl

/-- For `p ∈ nonOddDistincts n`, `2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p` is a part of `p`
with maximal exponent `vanLeeuwenExpParam p`. -/
theorem vanLeeuwenExpParam_spec {n : ℕ} {p : Nat.Partition n} (hp : p ∈ nonOddDistincts n) :
    2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p ∈ p.parts ∧
      ∀ k, 2 ^ k * vanLeeuwenOddParam p ∈ p.parts → k ≤ vanLeeuwenExpParam p := by
  have hm : Odd (vanLeeuwenOddParam p) := vanLeeuwenOddParam_odd hp
  have hne : vanLeeuwenFiber p (vanLeeuwenOddParam p) ≠ 0 :=
    vanLeeuwenFiber_vanLeeuwenOddParam_ne_zero hp
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨hap, k₀, rfl⟩ := mem_vanLeeuwenFiber.mp ha
  let t := (Finset.range (n + 1)).filter fun k ↦ 2 ^ k * vanLeeuwenOddParam p ∈ p.parts
  have hk_bound : ∀ k, 2 ^ k * vanLeeuwenOddParam p ∈ p.parts → k < n + 1 := by
    intro k hk
    have hle : 2 ^ k * vanLeeuwenOddParam p ≤ n := Nat.Partition.le_of_mem_parts hk
    have hk2 : k < 2 ^ k := k.lt_two_pow_self
    have h2m : 2 ^ k ≤ 2 ^ k * vanLeeuwenOddParam p := Nat.le_mul_of_pos_right _ (odd_pos hm)
    omega
  have hk₀_mem : k₀ ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hk_bound k₀ hap), hap⟩
  obtain ⟨k_max, hk_max_mem, hk_sup⟩ := Finset.exists_mem_eq_sup t ⟨k₀, hk₀_mem⟩ id
  change vanLeeuwenExpParam p = k_max at hk_sup
  have hmem_max : 2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p ∈ p.parts := by
    rw [hk_sup]
    exact (Finset.mem_filter.mp hk_max_mem).2
  refine ⟨hmem_max, fun k hk ↦ ?_⟩
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hk_bound k hk), hk⟩)

/-- For `p ∈ nonOddDistincts n`, `2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p` is a part of
`p`. -/
theorem two_pow_vanLeeuwenExpParam_mul_mem {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n) :
    2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p ∈ p.parts :=
  (vanLeeuwenExpParam_spec hp).1

/-- Maximality of `vanLeeuwenExpParam p` among all dyadic multiples of `vanLeeuwenOddParam p` in
`p.parts`. -/
theorem le_vanLeeuwenExpParam_of_mem {n : ℕ} {p : Nat.Partition n} (hp : p ∈ nonOddDistincts n)
    {k : ℕ} (hk : 2 ^ k * vanLeeuwenOddParam p ∈ p.parts) :
    k ≤ vanLeeuwenExpParam p :=
  (vanLeeuwenExpParam_spec hp).2 k hk

/-- If the maximal part `2 ^ k * m` in the active fiber of `p ∈ nonOddDistincts n` occurs with
multiplicity `1`, then `k ≠ 0`. -/
theorem vanLeeuwenExpParam_ne_zero_of_count_eq_one {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n)
    (h1 : p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) = 1) :
    vanLeeuwenExpParam p ≠ 0 := by
  intro hk0
  have hm : Odd (vanLeeuwenOddParam p) := vanLeeuwenOddParam_odd hp
  have hns : vanLeeuwenFiber p (vanLeeuwenOddParam p) ≠ {vanLeeuwenOddParam p} :=
    vanLeeuwenFiber_vanLeeuwenOddParam_ne_singleton hp
  apply hns
  have hall_eq : ∀ a ∈ vanLeeuwenFiber p (vanLeeuwenOddParam p), a = vanLeeuwenOddParam p := by
    intro a ha
    obtain ⟨hap, j, rfl⟩ := mem_vanLeeuwenFiber.mp ha
    have hj : j ≤ vanLeeuwenExpParam p := le_vanLeeuwenExpParam_of_mem hp hap
    rw [hk0] at hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simp
  ext a
  by_cases ha : a = vanLeeuwenOddParam p
  · rw [ha]
    have hcnt_m : p.parts.count (vanLeeuwenOddParam p) = 1 := by
      simpa [hk0] using h1
    rw [vanLeeuwenFiber_eq_filter_oddCore p hm, Multiset.count_filter,
      Multiset.count_singleton_self]
    split_ifs with hc
    · exact hcnt_m
    · exact absurd (oddCore_of_odd hm) hc
  · have hnot : a ∉ vanLeeuwenFiber p (vanLeeuwenOddParam p) := fun h ↦ ha (hall_eq a h)
    rw [Multiset.count_eq_zero_of_notMem hnot, Multiset.count_singleton]
    split_ifs
    rfl

/-! ### Explicit Van Leeuwen Involution -/

private theorem sum_erase_add_self {s : Multiset ℕ} {x : ℕ} (hx : x ∈ s) :
    (s.erase x).sum + x = s.sum := by
  conv_rhs => rw [← Multiset.cons_erase hx, Multiset.sum_cons]
  omega

private theorem card_erase_add_one_of_mem {s : Multiset ℕ} {x : ℕ} (hx : x ∈ s) :
    (s.erase x).card + 1 = s.card := by
  conv_rhs => rw [← Multiset.cons_erase hx, Multiset.card_cons]

/-- Marc van Leeuwen's involution on integer partitions of `n`: fixes partitions in
`Nat.Partition.oddDistincts n`, and on `nonOddDistincts n` either splits a unique maximal dyadic
part `2 ^ k * m` into two parts `2 ^ (k - 1) * m` or merges two copies of `2 ^ k * m` into a single
part `2 ^ (k + 1) * m`. -/
def vanLeeuwenMap {n : ℕ} (p : Nat.Partition n) : Nat.Partition n :=
  if h : (∀ i ∈ p.parts, ¬ Even i) ∧ p.parts.Nodup then
    p
  else
    let m := vanLeeuwenOddParam p
    let k := vanLeeuwenExpParam p
    let x := 2 ^ k * m
    if h1 : p.parts.count x = 1 then
      { parts := p.parts.erase x + {2 ^ (k - 1) * m, 2 ^ (k - 1) * m}
        parts_pos := by
          have hp : p ∈ nonOddDistincts n := mem_nonOddDistincts_iff.mpr h
          have hm : 0 < m := odd_pos (vanLeeuwenOddParam_odd hp)
          intro i hi
          rcases Multiset.mem_add.mp hi with hi | hi
          · exact p.parts_pos (Multiset.mem_of_mem_erase hi)
          · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
            rcases hi with rfl | rfl <;> exact Nat.mul_pos (Nat.two_pow_pos _) hm
        parts_sum := by
          have hp : p ∈ nonOddDistincts n := mem_nonOddDistincts_iff.mpr h
          have hx : x ∈ p.parts := two_pow_vanLeeuwenExpParam_mul_mem hp
          have hk : k ≠ 0 := vanLeeuwenExpParam_ne_zero_of_count_eq_one hp h1
          have hsplit : 2 ^ (k - 1) * m + 2 ^ (k - 1) * m = x := by
            change 2 ^ (k - 1) * m + 2 ^ (k - 1) * m = 2 ^ k * m
            obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk
            rw [hj]
            simp [pow_succ', two_mul, add_mul]
          rw [Multiset.sum_add]
          simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
          rw [hsplit, sum_erase_add_self hx, p.parts_sum] }
    else
      { parts := (p.parts.erase x).erase x + {2 ^ (k + 1) * m}
        parts_pos := by
          have hp : p ∈ nonOddDistincts n := mem_nonOddDistincts_iff.mpr h
          have hm : 0 < m := odd_pos (vanLeeuwenOddParam_odd hp)
          intro i hi
          rcases Multiset.mem_add.mp hi with hi | hi
          · exact p.parts_pos (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hi))
          · rw [Multiset.mem_singleton] at hi
            subst hi
            exact Nat.mul_pos (Nat.two_pow_pos _) hm
        parts_sum := by
          have hp : p ∈ nonOddDistincts n := mem_nonOddDistincts_iff.mpr h
          have hx : x ∈ p.parts := two_pow_vanLeeuwenExpParam_mul_mem hp
          have hcnt : 2 ≤ p.parts.count x := by
            have hpos : 1 ≤ p.parts.count x := Multiset.count_pos.mpr hx
            omega
          have hx2 : x ∈ p.parts.erase x := by
            rw [← Multiset.count_pos, Multiset.count_erase_self]
            omega
          have hmerge : 2 ^ (k + 1) * m = x + x := by
            change 2 ^ (k + 1) * m = 2 ^ k * m + 2 ^ k * m
            rw [pow_succ', two_mul, add_mul]
          rw [Multiset.sum_add, Multiset.sum_singleton, hmerge, ← add_assoc,
            sum_erase_add_self hx2, sum_erase_add_self hx, p.parts_sum] }

/-- On `Nat.Partition.oddDistincts n`, `vanLeeuwenMap` is the identity. -/
theorem vanLeeuwenMap_of_mem_oddDistincts {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.oddDistincts n) :
    vanLeeuwenMap p = p := by
  have h := mem_oddDistincts_iff.mp hp
  dsimp only [vanLeeuwenMap]
  split_ifs
  rfl

/-- In the split case (`count = 1`), `vanLeeuwenMap` replaces the single part `2 ^ k * m` with two
copies of `2 ^ (k - 1) * m`. -/
theorem parts_vanLeeuwenMap_of_count_eq_one {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n)
    (h1 : p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) = 1) :
    (vanLeeuwenMap p).parts =
      p.parts.erase (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) +
        {2 ^ (vanLeeuwenExpParam p - 1) * vanLeeuwenOddParam p,
          2 ^ (vanLeeuwenExpParam p - 1) * vanLeeuwenOddParam p} := by
  have hnot := mem_nonOddDistincts_iff.mp hp
  rw [vanLeeuwenMap, dite_eq_right_of_eq_false (eq_false hnot)]
  dsimp only
  split_ifs
  rfl

/-- In the merge case (`2 ≤ count`), `vanLeeuwenMap` merges two copies of `2 ^ k * m` into one part
`2 ^ (k + 1) * m`. -/
theorem parts_vanLeeuwenMap_of_two_le_count {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n)
    (h2 : 2 ≤ p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p)) :
    (vanLeeuwenMap p).parts =
      (p.parts.erase (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p)).erase
          (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) +
        {2 ^ (vanLeeuwenExpParam p + 1) * vanLeeuwenOddParam p} := by
  have hnot := mem_nonOddDistincts_iff.mp hp
  have hne1 : p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) ≠ 1 := by omega
  rw [vanLeeuwenMap, dite_eq_right_of_eq_false (eq_false hnot)]
  dsimp only
  split_ifs with hcnt
  · exact absurd hcnt hne1
  · rfl

private theorem filter_oddCore_erase_of_ne {s : Multiset ℕ} {x m : ℕ} (hne : oddCore x ≠ m) :
    (s.erase x).filter (fun a ↦ oddCore a = m) = s.filter (fun a ↦ oddCore a = m) := by
  ext a
  simp only [Multiset.count_filter]
  split_ifs with hcore
  · refine Multiset.count_erase_of_ne (fun (h : a = x) ↦ hne ?_) s
    rw [← h]
    exact hcore
  · rfl

private theorem vanLeeuwenFiber_vanLeeuwenMap_of_ne {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n) {m' : ℕ} (hm' : Odd m') (hne : m' ≠ vanLeeuwenOddParam p) :
    vanLeeuwenFiber (vanLeeuwenMap p) m' = vanLeeuwenFiber p m' := by
  have hm : Odd (vanLeeuwenOddParam p) := vanLeeuwenOddParam_odd hp
  rw [vanLeeuwenFiber_eq_filter_oddCore (vanLeeuwenMap p) hm',
    vanLeeuwenFiber_eq_filter_oddCore p hm']
  have hx_core : oddCore (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) ≠ m' := by
    rw [oddCore_two_pow_mul_of_odd hm]
    exact hne.symm
  by_cases h1 : p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) = 1
  · have hy_core : oddCore (2 ^ (vanLeeuwenExpParam p - 1) * vanLeeuwenOddParam p) ≠ m' := by
      rw [oddCore_two_pow_mul_of_odd hm]
      exact hne.symm
    rw [parts_vanLeeuwenMap_of_count_eq_one hp h1, Multiset.filter_add,
      filter_oddCore_erase_of_ne hx_core]
    have hnil :
        ({2 ^ (vanLeeuwenExpParam p - 1) * vanLeeuwenOddParam p,
          2 ^ (vanLeeuwenExpParam p - 1) * vanLeeuwenOddParam p} : Multiset ℕ).filter
          (fun a ↦ oddCore a = m') = 0 := by
      rw [Multiset.filter_eq_nil]
      intro a ha
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact hy_core
    rw [hnil, add_zero]
  · have h2 : 2 ≤ p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) := by
      have hpos : 1 ≤ p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) :=
        Multiset.count_pos.mpr (two_pow_vanLeeuwenExpParam_mul_mem hp)
      omega
    have hz_core : oddCore (2 ^ (vanLeeuwenExpParam p + 1) * vanLeeuwenOddParam p) ≠ m' := by
      rw [oddCore_two_pow_mul_of_odd hm]
      exact hne.symm
    rw [parts_vanLeeuwenMap_of_two_le_count hp h2, Multiset.filter_add,
      filter_oddCore_erase_of_ne hx_core, filter_oddCore_erase_of_ne hx_core]
    have hnil :
        ({2 ^ (vanLeeuwenExpParam p + 1) * vanLeeuwenOddParam p} : Multiset ℕ).filter
          (fun a ↦ oddCore a = m') = 0 := by
      rw [Multiset.filter_eq_nil]
      intro a ha
      rw [Multiset.mem_singleton] at ha
      subst ha
      exact hz_core
    rw [hnil, add_zero]

private theorem pair_count_self (y : ℕ) : ({y, y} : Multiset ℕ).count y = 2 := by
  simp [Multiset.insert_eq_cons]

private theorem vanLeeuwenFiber_self_active_of_vanLeeuwenMap {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n) :
    vanLeeuwenFiber (vanLeeuwenMap p) (vanLeeuwenOddParam p) ≠ 0 ∧
      vanLeeuwenFiber (vanLeeuwenMap p) (vanLeeuwenOddParam p) ≠ {vanLeeuwenOddParam p} := by
  have hm : Odd (vanLeeuwenOddParam p) := vanLeeuwenOddParam_odd hp
  by_cases h1 : p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) = 1
  · have hy_cnt :
        2 ≤ (vanLeeuwenFiber (vanLeeuwenMap p) (vanLeeuwenOddParam p)).count
          (2 ^ (vanLeeuwenExpParam p - 1) * vanLeeuwenOddParam p) := by
      rw [vanLeeuwenFiber_eq_filter_oddCore (vanLeeuwenMap p) hm, Multiset.count_filter]
      split_ifs with hc
      · rw [parts_vanLeeuwenMap_of_count_eq_one hp h1, Multiset.count_add,
          pair_count_self (2 ^ (vanLeeuwenExpParam p - 1) * vanLeeuwenOddParam p)]
        omega
      · exact absurd (oddCore_two_pow_mul_of_odd hm (vanLeeuwenExpParam p - 1)) hc
    have hy_mem :
        2 ^ (vanLeeuwenExpParam p - 1) * vanLeeuwenOddParam p ∈
          vanLeeuwenFiber (vanLeeuwenMap p) (vanLeeuwenOddParam p) :=
      Multiset.count_pos.mp (by omega)
    refine ⟨Multiset.ne_zero_iff_exists_mem.mpr ⟨_, hy_mem⟩, fun hsing ↦ ?_⟩
    rw [hsing, Multiset.count_singleton] at hy_cnt
    split_ifs at hy_cnt <;> omega
  · have h2 : 2 ≤ p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) := by
      have hpos : 1 ≤ p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) :=
        Multiset.count_pos.mpr (two_pow_vanLeeuwenExpParam_mul_mem hp)
      omega
    have hz_mem_parts :
        2 ^ (vanLeeuwenExpParam p + 1) * vanLeeuwenOddParam p ∈ (vanLeeuwenMap p).parts := by
      rw [parts_vanLeeuwenMap_of_two_le_count hp h2, Multiset.mem_add]
      exact Or.inr (Multiset.mem_singleton_self _)
    have hz_mem :
        2 ^ (vanLeeuwenExpParam p + 1) * vanLeeuwenOddParam p ∈
          vanLeeuwenFiber (vanLeeuwenMap p) (vanLeeuwenOddParam p) :=
      mem_vanLeeuwenFiber.mpr ⟨hz_mem_parts, vanLeeuwenExpParam p + 1, rfl⟩
    refine ⟨Multiset.ne_zero_iff_exists_mem.mpr ⟨_, hz_mem⟩, fun hsing ↦ ?_⟩
    have hz_eq :
        2 ^ (vanLeeuwenExpParam p + 1) * vanLeeuwenOddParam p = vanLeeuwenOddParam p :=
      Multiset.mem_singleton.mp (hsing ▸ hz_mem)
    have hgt :
        vanLeeuwenOddParam p < 2 ^ (vanLeeuwenExpParam p + 1) * vanLeeuwenOddParam p := by
      calc
        vanLeeuwenOddParam p = 1 * vanLeeuwenOddParam p := (one_mul _).symm
        _ < 2 ^ (vanLeeuwenExpParam p + 1) * vanLeeuwenOddParam p :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.one_lt_two_pow (Nat.succ_ne_zero _)) (odd_pos hm)
    omega

/-- `vanLeeuwenMap` preserves `nonOddDistincts n`. -/
theorem vanLeeuwenMap_mem_nonOddDistincts {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n) :
    vanLeeuwenMap p ∈ nonOddDistincts n := by
  obtain ⟨hne, hns⟩ := vanLeeuwenFiber_self_active_of_vanLeeuwenMap hp
  exact mem_nonOddDistincts_iff_exists_vanLeeuwenFiber.mpr
    ⟨vanLeeuwenOddParam p, vanLeeuwenOddParam_odd hp, hne, hns⟩

/-- `vanLeeuwenMap` preserves the active odd parameter `vanLeeuwenOddParam` on `nonOddDistincts n`.
-/
theorem vanLeeuwenOddParam_vanLeeuwenMap {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n) :
    vanLeeuwenOddParam (vanLeeuwenMap p) = vanLeeuwenOddParam p := by
  obtain ⟨hne, hns⟩ := vanLeeuwenFiber_self_active_of_vanLeeuwenMap hp
  refine vanLeeuwenOddParam_eq_of_isLeast (vanLeeuwenOddParam_odd hp) hne hns ?_
  intro m' hm'_lt hm'_odd
  rw [vanLeeuwenFiber_vanLeeuwenMap_of_ne hp hm'_odd (ne_of_lt hm'_lt)]
  by_contra! hact
  exact absurd (vanLeeuwenOddParam_le hp hm'_odd hact.1 hact.2) (not_le_of_gt hm'_lt)

private theorem vanLeeuwenExpParam_vanLeeuwenMap_of_count_eq_one {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n)
    (h1 : p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) = 1) :
    vanLeeuwenExpParam (vanLeeuwenMap p) = vanLeeuwenExpParam p - 1 := by
  have hm : Odd (vanLeeuwenOddParam p) := vanLeeuwenOddParam_odd hp
  have hq : vanLeeuwenMap p ∈ nonOddDistincts n := vanLeeuwenMap_mem_nonOddDistincts hp
  have hm_eq : vanLeeuwenOddParam (vanLeeuwenMap p) = vanLeeuwenOddParam p :=
    vanLeeuwenOddParam_vanLeeuwenMap hp
  apply le_antisymm
  · have hmem := two_pow_vanLeeuwenExpParam_mul_mem hq
    rw [hm_eq, parts_vanLeeuwenMap_of_count_eq_one hp h1, Multiset.mem_add] at hmem
    rcases hmem with herase | hpair
    · have hp_mem : 2 ^ vanLeeuwenExpParam (vanLeeuwenMap p) * vanLeeuwenOddParam p ∈ p.parts :=
        Multiset.mem_of_mem_erase herase
      have hle : vanLeeuwenExpParam (vanLeeuwenMap p) ≤ vanLeeuwenExpParam p :=
        le_vanLeeuwenExpParam_of_mem hp hp_mem
      have hne_k : vanLeeuwenExpParam (vanLeeuwenMap p) ≠ vanLeeuwenExpParam p := by
        intro heq
        rw [heq] at herase
        have hcnt := Multiset.count_pos.mpr herase
        rw [Multiset.count_erase_self, h1] at hcnt
        omega
      omega
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hpair
      rcases hpair with heq | heq <;>
        exact le_of_eq (by
          have := congrArg twoExp heq
          rwa [twoExp_two_pow_mul_of_odd hm, twoExp_two_pow_mul_of_odd hm] at this)
  · apply le_vanLeeuwenExpParam_of_mem hq
    rw [hm_eq, parts_vanLeeuwenMap_of_count_eq_one hp h1, Multiset.mem_add]
    exact Or.inr (by simp)

private theorem vanLeeuwenExpParam_vanLeeuwenMap_of_two_le_count {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n)
    (h2 : 2 ≤ p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p)) :
    vanLeeuwenExpParam (vanLeeuwenMap p) = vanLeeuwenExpParam p + 1 := by
  have hm : Odd (vanLeeuwenOddParam p) := vanLeeuwenOddParam_odd hp
  have hq : vanLeeuwenMap p ∈ nonOddDistincts n := vanLeeuwenMap_mem_nonOddDistincts hp
  have hm_eq : vanLeeuwenOddParam (vanLeeuwenMap p) = vanLeeuwenOddParam p :=
    vanLeeuwenOddParam_vanLeeuwenMap hp
  apply le_antisymm
  · have hmem := two_pow_vanLeeuwenExpParam_mul_mem hq
    rw [hm_eq, parts_vanLeeuwenMap_of_two_le_count hp h2, Multiset.mem_add] at hmem
    rcases hmem with herase | hsing
    · have hp_mem : 2 ^ vanLeeuwenExpParam (vanLeeuwenMap p) * vanLeeuwenOddParam p ∈ p.parts :=
        Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase herase)
      have hle : vanLeeuwenExpParam (vanLeeuwenMap p) ≤ vanLeeuwenExpParam p :=
        le_vanLeeuwenExpParam_of_mem hp hp_mem
      omega
    · rw [Multiset.mem_singleton] at hsing
      have := congrArg twoExp hsing
      rw [twoExp_two_pow_mul_of_odd hm, twoExp_two_pow_mul_of_odd hm] at this
      omega
  · apply le_vanLeeuwenExpParam_of_mem hq
    rw [hm_eq, parts_vanLeeuwenMap_of_two_le_count hp h2, Multiset.mem_add]
    exact Or.inr (Multiset.mem_singleton_self _)

private theorem count_pair_of_ne {y z : ℕ} (h : z ≠ y) : ({y, y} : Multiset ℕ).count z = 0 := by
  rw [Multiset.insert_eq_cons, Multiset.count_cons_of_ne h, Multiset.count_singleton]
  split_ifs with hz
  · exact absurd hz h
  · rfl

private theorem count_singleton_of_ne {y z : ℕ} (h : z ≠ y) : ({y} : Multiset ℕ).count z = 0 := by
  rw [Multiset.count_singleton]
  split_ifs with hz
  · exact absurd hz h
  · rfl

private theorem erase_two_add_of_erase_one_add_two {s : Multiset ℕ} {x y : ℕ}
    (hx : s.count x = 1) (hxy : x ≠ y) :
    ((s.erase x + {y, y}).erase y).erase y + {x} = s := by
  ext z
  by_cases hzx : z = x
  · subst hzx
    rw [Multiset.count_add, Multiset.count_singleton_self, Multiset.count_erase_of_ne hxy,
      Multiset.count_erase_of_ne hxy, Multiset.count_add, Multiset.count_erase_self, hx,
      count_pair_of_ne hxy]
  · by_cases hzy : z = y
    · subst hzy
      rw [Multiset.count_add, count_singleton_of_ne hxy.symm, Multiset.count_erase_self,
        Multiset.count_erase_self, Multiset.count_add, Multiset.count_erase_of_ne hxy.symm,
        pair_count_self z]
      omega
    · rw [Multiset.count_add, count_singleton_of_ne hzx, Multiset.count_erase_of_ne hzy,
        Multiset.count_erase_of_ne hzy, Multiset.count_add, Multiset.count_erase_of_ne hzx,
        count_pair_of_ne hzy, add_zero, add_zero]

private theorem erase_one_add_two_of_erase_two_add_one {s : Multiset ℕ} {x w : ℕ}
    (hx : 2 ≤ s.count x) (hw : w ∉ s) (hxw : x ≠ w) :
    ((s.erase x).erase x + {w}).erase w + {x, x} = s := by
  ext z
  by_cases hzx : z = x
  · subst hzx
    rw [Multiset.count_add, pair_count_self z, Multiset.count_erase_of_ne hxw, Multiset.count_add,
      Multiset.count_erase_self, Multiset.count_erase_self, count_singleton_of_ne hxw]
    omega
  · by_cases hzw : z = w
    · subst hzw
      rw [Multiset.count_add, count_pair_of_ne hxw.symm, add_zero, Multiset.count_erase_self,
        Multiset.count_add, Multiset.count_erase_of_ne hxw.symm,
        Multiset.count_erase_of_ne hxw.symm, Multiset.count_eq_zero_of_notMem hw,
        Multiset.count_singleton_self]
    · rw [Multiset.count_add, count_pair_of_ne hzx, add_zero, Multiset.count_erase_of_ne hzw,
        Multiset.count_add, Multiset.count_erase_of_ne hzx, Multiset.count_erase_of_ne hzx,
        count_singleton_of_ne hzw, add_zero]

/-- `vanLeeuwenMap` is an involution on `Nat.Partition n`. -/
theorem vanLeeuwenMap_involutive (n : ℕ) :
    Function.Involutive (vanLeeuwenMap (n := n)) := by
  intro p
  by_cases hp : p ∈ nonOddDistincts n
  · have hm : Odd (vanLeeuwenOddParam p) := vanLeeuwenOddParam_odd hp
    have hq : vanLeeuwenMap p ∈ nonOddDistincts n := vanLeeuwenMap_mem_nonOddDistincts hp
    have hm_eq : vanLeeuwenOddParam (vanLeeuwenMap p) = vanLeeuwenOddParam p :=
      vanLeeuwenOddParam_vanLeeuwenMap hp
    apply Nat.Partition.ext
    by_cases h1 : p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) = 1
    · have hk : vanLeeuwenExpParam p ≠ 0 := vanLeeuwenExpParam_ne_zero_of_count_eq_one hp h1
      have hk_eq : vanLeeuwenExpParam (vanLeeuwenMap p) = vanLeeuwenExpParam p - 1 :=
        vanLeeuwenExpParam_vanLeeuwenMap_of_count_eq_one hp h1
      have hq_cnt :
          2 ≤ (vanLeeuwenMap p).parts.count
            (2 ^ vanLeeuwenExpParam (vanLeeuwenMap p) * vanLeeuwenOddParam (vanLeeuwenMap p)) := by
        rw [hm_eq, hk_eq, parts_vanLeeuwenMap_of_count_eq_one hp h1, Multiset.count_add,
          pair_count_self]
        omega
      rw [parts_vanLeeuwenMap_of_two_le_count hq hq_cnt, hm_eq, hk_eq,
        parts_vanLeeuwenMap_of_count_eq_one hp h1]
      have hk_add : vanLeeuwenExpParam p - 1 + 1 = vanLeeuwenExpParam p := by omega
      rw [hk_add]
      have hxy :
          2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p ≠
            2 ^ (vanLeeuwenExpParam p - 1) * vanLeeuwenOddParam p := by
        intro heq
        have := congrArg twoExp heq
        rw [twoExp_two_pow_mul_of_odd hm, twoExp_two_pow_mul_of_odd hm] at this
        omega
      exact erase_two_add_of_erase_one_add_two h1 hxy
    · have h2 : 2 ≤ p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) := by
        have hpos : 1 ≤ p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) :=
          Multiset.count_pos.mpr (two_pow_vanLeeuwenExpParam_mul_mem hp)
        omega
      have hk_eq : vanLeeuwenExpParam (vanLeeuwenMap p) = vanLeeuwenExpParam p + 1 :=
        vanLeeuwenExpParam_vanLeeuwenMap_of_two_le_count hp h2
      have hnot_w : 2 ^ (vanLeeuwenExpParam p + 1) * vanLeeuwenOddParam p ∉ p.parts :=
        fun hmem ↦ by
          have := le_vanLeeuwenExpParam_of_mem hp hmem
          omega
      have hxw :
          2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p ≠
            2 ^ (vanLeeuwenExpParam p + 1) * vanLeeuwenOddParam p := by
        intro heq
        have := congrArg twoExp heq
        rw [twoExp_two_pow_mul_of_odd hm, twoExp_two_pow_mul_of_odd hm] at this
        omega
      have hq_cnt :
          (vanLeeuwenMap p).parts.count
            (2 ^ vanLeeuwenExpParam (vanLeeuwenMap p) * vanLeeuwenOddParam (vanLeeuwenMap p)) =
            1 := by
        rw [hm_eq, hk_eq, parts_vanLeeuwenMap_of_two_le_count hp h2, Multiset.count_add,
          Multiset.count_erase_of_ne hxw.symm, Multiset.count_erase_of_ne hxw.symm,
          Multiset.count_eq_zero_of_notMem hnot_w, Multiset.count_singleton_self]
      rw [parts_vanLeeuwenMap_of_count_eq_one hq hq_cnt, hm_eq, hk_eq,
        parts_vanLeeuwenMap_of_two_le_count hp h2]
      simp only [Nat.add_sub_cancel]
      exact erase_one_add_two_of_erase_two_add_one h2 hnot_w hxw
  · rw [mem_nonOddDistincts, not_not] at hp
    rw [vanLeeuwenMap_of_mem_oddDistincts hp, vanLeeuwenMap_of_mem_oddDistincts hp]

@[simp]
theorem vanLeeuwenMap_vanLeeuwenMap {n : ℕ} (p : Nat.Partition n) :
    vanLeeuwenMap (vanLeeuwenMap p) = p :=
  vanLeeuwenMap_involutive n p

/-- For every `p ∈ nonOddDistincts n`, `vanLeeuwenMap` either increases or decreases the number of
parts by `1`. -/
theorem card_parts_vanLeeuwenMap {n : ℕ} {p : Nat.Partition n} (hp : p ∈ nonOddDistincts n) :
    (vanLeeuwenMap p).parts.card = p.parts.card + 1 ∨
      p.parts.card = (vanLeeuwenMap p).parts.card + 1 := by
  have hx : 2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p ∈ p.parts :=
    two_pow_vanLeeuwenExpParam_mul_mem hp
  by_cases h1 : p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) = 1
  · left
    rw [parts_vanLeeuwenMap_of_count_eq_one hp h1, Multiset.card_add]
    have hc := card_erase_add_one_of_mem hx
    simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
    omega
  · right
    have h2 : 2 ≤ p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) := by
      have hpos : 1 ≤ p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) :=
        Multiset.count_pos.mpr hx
      omega
    have hx2 :
        2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p ∈
          p.parts.erase (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) := by
      rw [← Multiset.count_pos, Multiset.count_erase_self]
      omega
    rw [parts_vanLeeuwenMap_of_two_le_count hp h2, Multiset.card_add, Multiset.card_singleton]
    have hc1 := card_erase_add_one_of_mem hx
    have hc2 := card_erase_add_one_of_mem hx2
    omega

/-- On `nonOddDistincts n`, `vanLeeuwenMap p` has even length if and only if `p` has odd length. -/
theorem even_card_parts_vanLeeuwenMap_iff {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n) :
    Even (vanLeeuwenMap p).parts.card ↔ Odd p.parts.card := by
  rcases card_parts_vanLeeuwenMap hp with hinc | hdec
  · rw [hinc, Nat.even_add_one, Nat.not_even_iff_odd]
  · rw [hdec, Nat.odd_add_one, Nat.not_odd_iff_even]

/-- On `nonOddDistincts n`, `vanLeeuwenMap p` has odd length if and only if `p` has even length. -/
theorem odd_card_parts_vanLeeuwenMap_iff {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ nonOddDistincts n) :
    Odd (vanLeeuwenMap p).parts.card ↔ Even p.parts.card := by
  rw [← Nat.not_even_iff_odd, even_card_parts_vanLeeuwenMap_iff hp, Nat.not_odd_iff_even]

/-- `vanLeeuwenMap` has no fixed points on `nonOddDistincts n`. -/
theorem vanLeeuwenMap_ne_self {n : ℕ} {p : Nat.Partition n} (hp : p ∈ nonOddDistincts n) :
    vanLeeuwenMap p ≠ p := by
  intro heq
  rcases card_parts_vanLeeuwenMap hp with h | h <;>
    · rw [heq] at h; omega

/-- Van Leeuwen's explicit bijection between the even-length and odd-length partitions of `n` not
consisting of distinct odd parts. -/
def vanLeeuwenEquiv (n : ℕ) :
    {p // p ∈ evenLenNonOddDistincts n} ≃ {p // p ∈ oddLenNonOddDistincts n} where
  toFun p :=
    ⟨vanLeeuwenMap p.1, by
      obtain ⟨hp, he⟩ := mem_evenLenNonOddDistincts.mp p.2
      exact mem_oddLenNonOddDistincts.mpr
        ⟨vanLeeuwenMap_mem_nonOddDistincts hp, (odd_card_parts_vanLeeuwenMap_iff hp).mpr he⟩⟩
  invFun p :=
    ⟨vanLeeuwenMap p.1, by
      obtain ⟨hp, ho⟩ := mem_oddLenNonOddDistincts.mp p.2
      exact mem_evenLenNonOddDistincts.mpr
        ⟨vanLeeuwenMap_mem_nonOddDistincts hp, (even_card_parts_vanLeeuwenMap_iff hp).mpr ho⟩⟩
  left_inv p := Subtype.ext (vanLeeuwenMap_vanLeeuwenMap p.1)
  right_inv p := Subtype.ext (vanLeeuwenMap_vanLeeuwenMap p.1)

@[simp]
theorem vanLeeuwenEquiv_apply (n : ℕ) (p : {p // p ∈ evenLenNonOddDistincts n}) :
    (vanLeeuwenEquiv n p : Nat.Partition n) = vanLeeuwenMap p.1 :=
  rfl

@[simp]
theorem vanLeeuwenEquiv_symm_apply (n : ℕ) (p : {p // p ∈ oddLenNonOddDistincts n}) :
    ((vanLeeuwenEquiv n).symm p : Nat.Partition n) = vanLeeuwenMap p.1 :=
  rfl

/-- For every `n : ℕ`, the number of even-length partitions in `nonOddDistincts n` equals the
number of odd-length partitions in `nonOddDistincts n`. -/
theorem reCount_eq_roCount (n : ℕ) : reCount n = roCount n := by
  rw [reCount_def, roCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (vanLeeuwenEquiv n)

/-- For every `n ≥ 2`, both `reCount n` and `roCount n` are strictly positive. -/
theorem reCount_pos_and_roCount_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    0 < reCount n ∧ 0 < roCount n := by
  have hpos : 0 < (nonOddDistincts n).card :=
    Finset.Nonempty.card_pos (nonOddDistincts_nonempty_of_two_le hn)
  have hsum := reCount_add_roCount n
  have heq := reCount_eq_roCount n
  omega

/-! ### Concrete Source Examples and Small-`n` Enumeration -/

private def sortedPartsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | _ + 1, _ + 1, 0 => []
  | fuel + 1, n + 1, b + 1 =>
    sortedPartsFuel fuel (n + 1) b ++
      if b + 1 ≤ n + 1 then (sortedPartsFuel fuel (n - b) (b + 1)).map ((b + 1) :: ·) else []

private theorem mem_sortedPartsFuel {fuel n b : ℕ} (hf : n + b ≤ fuel) {l : List ℕ} :
    l ∈ sortedPartsFuel fuel n b ↔
      l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x ∧ x ≤ b) ∧ l.sum = n := by
  induction fuel generalizing n b l with
  | zero =>
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ b = 0 := by omega
    simp only [sortedPartsFuel, List.mem_singleton]
    refine ⟨fun h ↦ h ▸ by simp, fun ⟨_, hpos, _⟩ ↦ ?_⟩
    cases l with
    | nil => rfl
    | cons a _ => obtain ⟨ha, hb⟩ := hpos a List.mem_cons_self; omega
  | succ fuel ih =>
    cases n with
    | zero =>
      simp only [sortedPartsFuel, List.mem_singleton]
      refine ⟨fun h ↦ h ▸ by simp, fun ⟨_, hpos, hsum⟩ ↦ ?_⟩
      cases l with
      | nil => rfl
      | cons a _ =>
        have ha := (hpos a List.mem_cons_self).1
        simp only [List.sum_cons] at hsum; omega
    | succ n =>
      cases b with
      | zero =>
        simp only [sortedPartsFuel, List.not_mem_nil, false_iff]
        rintro ⟨_, hpos, hsum⟩
        cases l with
        | nil => simp at hsum
        | cons a _ => obtain ⟨ha, hb⟩ := hpos a List.mem_cons_self; omega
      | succ b =>
        rw [sortedPartsFuel, List.mem_append]
        have hf1 : (n + 1) + b ≤ fuel := by omega
        constructor
        · rintro (h1 | h2)
          · obtain ⟨hpw, hpos, hsum⟩ := (ih hf1).mp h1
            exact ⟨hpw, fun x hx ↦ ⟨(hpos x hx).1, Nat.le_succ_of_le (hpos x hx).2⟩, hsum⟩
          · split_ifs at h2 with hle
            · have hf2 : (n - b) + (b + 1) ≤ fuel := by omega
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
              obtain ⟨hpw, hpos, hsum⟩ := (ih hf2).mp ht
              refine ⟨List.pairwise_cons.mpr ⟨fun x hx ↦ (hpos x hx).2, hpw⟩, fun x hx ↦ ?_, ?_⟩
              · rcases List.mem_cons.mp hx with rfl | hx
                · exact ⟨Nat.succ_pos b, le_rfl⟩
                · exact hpos x hx
              · simp only [List.sum_cons, hsum]; omega
            · simp at h2
        · rintro ⟨hpw, hpos, hsum⟩
          cases l with
          | nil => simp at hsum
          | cons a t =>
            obtain ⟨ha0, hab⟩ := hpos a List.mem_cons_self
            obtain ⟨ha_ge, htpw⟩ := List.pairwise_cons.mp hpw
            rcases Nat.lt_or_eq_of_le hab with hlt | rfl
            · left
              refine (ih hf1).mpr ⟨hpw, fun x hx ↦ ?_, hsum⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨ha0, Nat.le_of_lt_succ hlt⟩
              · exact ⟨(hpos x (List.mem_cons_of_mem a hx)).1,
                  le_trans (ha_ge x hx) (Nat.le_of_lt_succ hlt)⟩
            · right
              simp only [List.sum_cons] at hsum
              have hle : b + 1 ≤ n + 1 := by omega
              have hf2 : (n - b) + (b + 1) ≤ fuel := by omega
              split_ifs
              rw [List.mem_map]
              exact ⟨t, (ih hf2).mpr ⟨htpw, fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx),
                by omega⟩, rfl⟩

private theorem image_sort_parts_univ (n : ℕ) :
    (Finset.univ : Finset (Nat.Partition n)).image (fun μ ↦ μ.parts.sort (· ≥ ·)) =
      (sortedPartsFuel (n + n) n n).toFinset := by
  ext l
  simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
    mem_sortedPartsFuel le_rfl]
  refine ⟨?_, ?_⟩
  · rintro ⟨μ, rfl⟩
    refine ⟨Multiset.pairwise_sort μ.parts (· ≥ ·), fun x hx ↦ ?_, Nat.Partition.sum_sort_parts μ⟩
    have hxm : x ∈ μ.parts := (Multiset.mem_sort (· ≥ ·)).mp hx
    exact ⟨μ.parts_pos hxm, Nat.Partition.le_of_mem_parts hxm⟩
  · rintro ⟨hpw, hpos, hsum⟩
    let p : Nat.Partition n :=
      ⟨Multiset.ofList l, fun hx ↦ (hpos _ (Multiset.mem_coe.mp hx)).1, by simpa using hsum⟩
    exact ⟨p, List.Perm.eq_of_pairwise' (Multiset.pairwise_sort p.parts (· ≥ ·)) hpw
      (Multiset.coe_eq_coe.mp (Multiset.sort_eq p.parts (· ≥ ·)))⟩

private theorem card_partition_eight : Fintype.card (Nat.Partition 8) = 22 := by
  have hnodup : (sortedPartsFuel 16 8 8).Nodup := by decide
  have hlen : (sortedPartsFuel 16 8 8).length = 22 := rfl
  rw [← Finset.card_univ,
    ← Finset.card_image_of_injective Finset.univ (Nat.Partition.sort_parts_injective (n := 8)),
    image_sort_parts_univ 8, List.toFinset_card_of_nodup hnodup, hlen]

private theorem sort_parts_oddDistincts_eight (μ : Nat.Partition 8)
    (hμ : μ ∈ Nat.Partition.oddDistincts 8) :
    μ.parts.sort (· ≥ ·) = [7, 1] ∨ μ.parts.sort (· ≥ ·) = [5, 3] := by
  obtain ⟨hodd, hnodup⟩ := mem_oddDistincts_iff.mp hμ
  have hs := Multiset.pairwise_sort μ.parts (· ≥ ·)
  have hsum : (μ.parts.sort (· ≥ ·)).sum = 8 := Nat.Partition.sum_sort_parts μ
  have hl_nodup : (μ.parts.sort (· ≥ ·)).Nodup := by
    rwa [← Multiset.coe_nodup, Multiset.sort_eq]
  have hl_odd : ∀ x ∈ μ.parts.sort (· ≥ ·), Odd x := fun x hx ↦
    Nat.not_even_iff_odd.mp (hodd x ((Multiset.mem_sort (· ≥ ·)).mp hx))
  generalize μ.parts.sort (· ≥ ·) = w at hs hsum hl_nodup hl_odd ⊢
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp at hsum
  · obtain ⟨k, rfl⟩ := hl_odd a List.mem_cons_self
    simp only [List.sum_cons, List.sum_nil] at hsum; omega
  · obtain ⟨ka, rfl⟩ := hl_odd a List.mem_cons_self
    obtain ⟨kb, rfl⟩ := hl_odd b (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
      and_true] at hs
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true] at hl_nodup
    simp only [List.sum_cons, List.sum_nil] at hsum
    simp only [List.cons.injEq, and_true]
    omega
  · obtain ⟨ka, rfl⟩ := hl_odd a List.mem_cons_self
    obtain ⟨kb, rfl⟩ := hl_odd b (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨kc, rfl⟩ :=
      hl_odd c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [List.pairwise_cons, List.mem_cons] at hs
    simp only [List.nodup_cons, List.mem_cons] at hl_nodup
    simp only [List.sum_cons] at hsum
    have hab : 2 * ka + 1 ≠ 2 * kb + 1 := fun h ↦ hl_nodup.1 (Or.inl h)
    have hac : 2 * ka + 1 ≠ 2 * kc + 1 := fun h ↦ hl_nodup.1 (Or.inr (Or.inl h))
    have hbc : 2 * kb + 1 ≠ 2 * kc + 1 := fun h ↦ hl_nodup.2.1 (Or.inl h)
    have hge_ab : 2 * ka + 1 ≥ 2 * kb + 1 := hs.1 _ (Or.inl rfl)
    have hge_bc : 2 * kb + 1 ≥ 2 * kc + 1 := hs.2.1 _ (Or.inl rfl)
    omega

private theorem mem_oddDistincts_pair {n a b : ℕ} (ha : Odd a) (hb : Odd b) (hne : a ≠ b)
    (hs : a + b = n) (hab : a ≥ b) :
    ∃ μ ∈ Nat.Partition.oddDistincts n, μ.parts.sort (· ≥ ·) = [a, b] := by
  have hpos : ∀ x ∈ (Multiset.ofList [a, b]), x ≠ 0 := by
    intro x hx
    rcases List.mem_cons.mp (Multiset.mem_coe.mp hx) with rfl | hx
    · exact (odd_pos ha).ne'
    · rw [List.mem_singleton.mp hx]
      exact (odd_pos hb).ne'
  have hsum : (Multiset.ofList [a, b]).sum = n := by simpa using hs
  let μ := Nat.Partition.ofSums n (Multiset.ofList [a, b]) hsum
  have hparts : μ.parts = Multiset.ofList [a, b] := by
    simp [μ, Nat.Partition.ofSums, Multiset.filter_eq_self.mpr hpos]
  refine ⟨μ, ?_, ?_⟩
  · rw [mem_oddDistincts_iff, hparts, Multiset.coe_nodup]
    refine ⟨?_, by simp [hne]⟩
    intro i hi
    rcases List.mem_cons.mp (Multiset.mem_coe.mp hi) with rfl | hi
    · exact Nat.not_even_iff_odd.mpr ha
    · rw [List.mem_singleton.mp hi]
      exact Nat.not_even_iff_odd.mpr hb
  · rw [hparts]
    apply List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ (· ≥ ·)) (by simp [hab])
    exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≥ ·))

private theorem card_oddDistincts_eight : (Nat.Partition.oddDistincts 8).card = 2 := by
  rw [← Finset.card_image_of_injective _ (Nat.Partition.sort_parts_injective (n := 8))]
  have himg :
      (Nat.Partition.oddDistincts 8).image (fun μ ↦ μ.parts.sort (· ≥ ·)) = {[7, 1], [5, 3]} := by
    ext w
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨μ, hμ, hw⟩ ↦ hw ▸ sort_parts_oddDistincts_eight μ hμ, ?_⟩
    rintro (rfl | rfl)
    · exact mem_oddDistincts_pair ⟨3, rfl⟩ ⟨0, rfl⟩ (by omega) rfl (by omega)
    · exact mem_oddDistincts_pair ⟨2, rfl⟩ ⟨1, rfl⟩ (by omega) rfl (by omega)
  rw [himg, Finset.card_pair (by decide)]

/-- At `n = 8`, both `reCount 8` and `roCount 8` equal `10`. -/
theorem reCount_eight_and_roCount_eight : reCount 8 = 10 ∧ roCount 8 = 10 := by
  have hnon_card : (nonOddDistincts 8).card = 20 := by
    rw [nonOddDistincts_def, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      card_partition_eight, card_oddDistincts_eight]
  have hsum := reCount_add_roCount 8
  have heq := reCount_eq_roCount 8
  omega

private theorem parts_ofSums_eq {n : ℕ} {s : Multiset ℕ} (hl : s.sum = n)
    (hpos : ∀ a ∈ s, a ≠ 0) :
    (Nat.Partition.ofSums n s hl).parts = s := by
  simp [Nat.Partition.ofSums, Multiset.filter_eq_self.mpr hpos]

private theorem eval_vanLeeuwenMap_merge {n : ℕ} {p q : Nat.Partition n} {m k : ℕ}
    (hm : Odd m) (hcnt : 2 ≤ p.parts.count (2 ^ k * m))
    (hmax : ∀ j, 2 ^ j * m ∈ p.parts → j ≤ k)
    (hmin : ∀ m' < m, Odd m' → vanLeeuwenFiber p m' = 0 ∨ vanLeeuwenFiber p m' = {m'})
    (hq : q.parts = (p.parts.erase (2 ^ k * m)).erase (2 ^ k * m) + {2 ^ (k + 1) * m}) :
    vanLeeuwenMap p = q := by
  have hfib_cnt : 2 ≤ (vanLeeuwenFiber p m).count (2 ^ k * m) := by
    rw [vanLeeuwenFiber_eq_filter_oddCore p hm, Multiset.count_filter]
    split_ifs with hc
    · exact hcnt
    · exact absurd (oddCore_two_pow_mul_of_odd hm k) hc
  have hfib_ne : vanLeeuwenFiber p m ≠ 0 :=
    Multiset.ne_zero_iff_exists_mem.mpr ⟨2 ^ k * m, Multiset.count_pos.mp (by omega)⟩
  have hfib_ns : vanLeeuwenFiber p m ≠ {m} := fun hs ↦ by
    rw [hs, Multiset.count_singleton] at hfib_cnt
    split_ifs at hfib_cnt <;> omega
  have hp : p ∈ nonOddDistincts n :=
    mem_nonOddDistincts_iff_exists_vanLeeuwenFiber.mpr ⟨m, hm, hfib_ne, hfib_ns⟩
  have hm_eq : vanLeeuwenOddParam p = m :=
    vanLeeuwenOddParam_eq_of_isLeast hm hfib_ne hfib_ns hmin
  have hk_eq : vanLeeuwenExpParam p = k := le_antisymm
    (hmax _ (hm_eq ▸ two_pow_vanLeeuwenExpParam_mul_mem hp))
    (le_vanLeeuwenExpParam_of_mem hp (hm_eq.symm ▸ Multiset.count_pos.mp (by omega)))
  apply Nat.Partition.ext
  have h2 : 2 ≤ p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) := by
    rwa [hm_eq, hk_eq]
  rw [parts_vanLeeuwenMap_of_two_le_count hp h2, hm_eq, hk_eq, hq]

private theorem eval_vanLeeuwenMap_split {n : ℕ} {p q : Nat.Partition n} {m k : ℕ}
    (hm : Odd m) (hk : 1 ≤ k) (hcnt : p.parts.count (2 ^ k * m) = 1)
    (hmax : ∀ j, 2 ^ j * m ∈ p.parts → j ≤ k)
    (hmin : ∀ m' < m, Odd m' → vanLeeuwenFiber p m' = 0 ∨ vanLeeuwenFiber p m' = {m'})
    (hq : q.parts = p.parts.erase (2 ^ k * m) + {2 ^ (k - 1) * m, 2 ^ (k - 1) * m}) :
    vanLeeuwenMap p = q := by
  have hx_mem : 2 ^ k * m ∈ p.parts := Multiset.count_pos.mp (by omega)
  have hfib_mem : 2 ^ k * m ∈ vanLeeuwenFiber p m := mem_vanLeeuwenFiber.mpr ⟨hx_mem, k, rfl⟩
  have hfib_ne : vanLeeuwenFiber p m ≠ 0 :=
    Multiset.ne_zero_iff_exists_mem.mpr ⟨2 ^ k * m, hfib_mem⟩
  have hfib_ns : vanLeeuwenFiber p m ≠ {m} := fun hs ↦ by
    have heq : 2 ^ k * m = m := Multiset.mem_singleton.mp (hs ▸ hfib_mem)
    have hgt : m < 2 ^ k * m := calc
      m = 1 * m := (one_mul m).symm
      _ < 2 ^ k * m := Nat.mul_lt_mul_of_pos_right (Nat.one_lt_two_pow (by omega)) (odd_pos hm)
    omega
  have hp : p ∈ nonOddDistincts n :=
    mem_nonOddDistincts_iff_exists_vanLeeuwenFiber.mpr ⟨m, hm, hfib_ne, hfib_ns⟩
  have hm_eq : vanLeeuwenOddParam p = m :=
    vanLeeuwenOddParam_eq_of_isLeast hm hfib_ne hfib_ns hmin
  have hk_eq : vanLeeuwenExpParam p = k := le_antisymm
    (hmax _ (hm_eq ▸ two_pow_vanLeeuwenExpParam_mul_mem hp))
    (le_vanLeeuwenExpParam_of_mem hp (hm_eq.symm ▸ hx_mem))
  apply Nat.Partition.ext
  have h1 : p.parts.count (2 ^ vanLeeuwenExpParam p * vanLeeuwenOddParam p) = 1 := by
    rwa [hm_eq, hk_eq]
  rw [parts_vanLeeuwenMap_of_count_eq_one hp h1, hm_eq, hk_eq, hq]

/-- Van Leeuwen's map sends the partition `(6, 6, 5, 5, 1)` of `23` (which has least active odd
parameter `m = 3` and maximal exponent `k = 1`, merging two parts `6`) to `(12, 5, 5, 1)`. -/
theorem vanLeeuwenMap_example_23 :
    vanLeeuwenMap (Nat.Partition.ofSums 23 {6, 6, 5, 5, 1} (by decide)) =
      Nat.Partition.ofSums 23 {12, 5, 5, 1} (by decide) := by
  have hp : (Nat.Partition.ofSums 23 {6, 6, 5, 5, 1} (by decide)).parts = {6, 6, 5, 5, 1} :=
    parts_ofSums_eq _ (by simp)
  have hq : (Nat.Partition.ofSums 23 {12, 5, 5, 1} (by decide)).parts = {12, 5, 5, 1} :=
    parts_ofSums_eq _ (by simp)
  refine eval_vanLeeuwenMap_merge (m := 3) (k := 1) ⟨1, rfl⟩ ?_ ?_ ?_ ?_
  · rw [hp]; simp [Multiset.insert_eq_cons]
  · intro j hj
    rw [hp] at hj
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hj
    rcases hj with h6 | h6 | h5 | h5 | h1
    · have he := congrArg twoExp h6
      have h1e := twoExp_two_pow_mul_of_odd (m := 3) ⟨1, rfl⟩ 1
      have hje := twoExp_two_pow_mul_of_odd (m := 3) ⟨1, rfl⟩ j
      change twoExp 6 = 1 at h1e; omega
    · have he := congrArg twoExp h6
      have h1e := twoExp_two_pow_mul_of_odd (m := 3) ⟨1, rfl⟩ 1
      have hje := twoExp_two_pow_mul_of_odd (m := 3) ⟨1, rfl⟩ j
      change twoExp 6 = 1 at h1e; omega
    · have hc := congrArg oddCore h5
      have h5c := oddCore_of_odd (m := 5) ⟨2, rfl⟩
      have hjc := oddCore_two_pow_mul_of_odd (m := 3) ⟨1, rfl⟩ j; omega
    · have hc := congrArg oddCore h5
      have h5c := oddCore_of_odd (m := 5) ⟨2, rfl⟩
      have hjc := oddCore_two_pow_mul_of_odd (m := 3) ⟨1, rfl⟩ j; omega
    · have hc := congrArg oddCore h1
      have h1c := oddCore_of_odd (m := 1) ⟨0, rfl⟩
      have hjc := oddCore_two_pow_mul_of_odd (m := 3) ⟨1, rfl⟩ j; omega
  · rintro m' hm'_lt ⟨u, rfl⟩
    obtain rfl : u = 0 := by omega
    right
    change vanLeeuwenFiber _ 1 = {1}
    have hodd1 : Odd 1 := ⟨0, rfl⟩
    ext a
    rw [vanLeeuwenFiber_eq_filter_oddCore _ hodd1, hp, Multiset.count_filter]
    split_ifs with hc
    · by_cases ha1 : a = 1
      · subst ha1; simp [Multiset.insert_eq_cons]
      · have ha6 : a ≠ 6 := fun h ↦ by
          have h3 := oddCore_two_pow_mul_of_odd (m := 3) ⟨1, rfl⟩ 1
          change oddCore 6 = 3 at h3; rw [h] at hc; omega
        have ha5 : a ≠ 5 := fun h ↦ by
          have h5 := oddCore_of_odd (m := 5) ⟨2, rfl⟩; rw [h] at hc; omega
        have hnot : a ∉ ({6, 6, 5, 5, 1} : Multiset ℕ) := by
          simp [Multiset.insert_eq_cons, ha6, ha5, ha1]
        rw [Multiset.count_eq_zero_of_notMem hnot, count_singleton_of_ne ha1]
    · by_cases ha1 : a = 1
      · subst ha1; exact absurd (oddCore_of_odd hodd1) hc
      · exact (count_singleton_of_ne ha1).symm
  · rw [hp, hq]
    change 12 ::ₘ 5 ::ₘ 5 ::ₘ {1} =
      ((6 ::ₘ 6 ::ₘ 5 ::ₘ 5 ::ₘ {1}).erase 6).erase 6 + {12}
    rw [Multiset.erase_cons_head, Multiset.erase_cons_head, add_comm, Multiset.singleton_add]

/-- Representative split pairing at `n = 8`: `(6, 2)` is mapped to `(6, 1, 1)`. -/
theorem vanLeeuwenMap_six_two :
    vanLeeuwenMap (Nat.Partition.ofSums 8 {6, 2} (by decide)) =
      Nat.Partition.ofSums 8 {6, 1, 1} (by decide) := by
  have hp : (Nat.Partition.ofSums 8 {6, 2} (by decide)).parts = {6, 2} :=
    parts_ofSums_eq _ (by simp)
  have hq : (Nat.Partition.ofSums 8 {6, 1, 1} (by decide)).parts = {6, 1, 1} :=
    parts_ofSums_eq _ (by simp)
  refine eval_vanLeeuwenMap_split (m := 1) (k := 1) ⟨0, rfl⟩ le_rfl ?_ ?_ ?_ ?_
  · rw [hp]; simp [Multiset.insert_eq_cons]
  · intro j hj
    rw [hp] at hj
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hj
    rcases hj with h6 | h2
    · have hc := congrArg oddCore h6
      have h6c := oddCore_two_pow_mul_of_odd (m := 3) ⟨1, rfl⟩ 1
      have hjc := oddCore_two_pow_mul_of_odd (m := 1) ⟨0, rfl⟩ j
      change oddCore 6 = 3 at h6c; omega
    · have he := congrArg twoExp h2
      have h1e := twoExp_two_pow_mul_of_odd (m := 1) ⟨0, rfl⟩ 1
      have hje := twoExp_two_pow_mul_of_odd (m := 1) ⟨0, rfl⟩ j
      change twoExp 2 = 1 at h1e; omega
  · rintro m' hm'_lt ⟨u, rfl⟩; omega
  · rw [hp, hq]
    change 6 ::ₘ {1, 1} = (6 ::ₘ 2 ::ₘ 0).erase 2 + {1, 1}
    rw [Multiset.cons_swap 6 2, Multiset.erase_cons_head, Multiset.cons_add, zero_add]

/-- Representative merge pairing at `n = 8`: `(4, 4)` is mapped to `(8)`. -/
theorem vanLeeuwenMap_four_four :
    vanLeeuwenMap (Nat.Partition.ofSums 8 {4, 4} (by decide)) =
      Nat.Partition.ofSums 8 {8} (by decide) := by
  have hp : (Nat.Partition.ofSums 8 {4, 4} (by decide)).parts = {4, 4} :=
    parts_ofSums_eq _ (by simp)
  have hq : (Nat.Partition.ofSums 8 {8} (by decide)).parts = {8} :=
    parts_ofSums_eq _ (by simp)
  refine eval_vanLeeuwenMap_merge (m := 1) (k := 2) ⟨0, rfl⟩ ?_ ?_ ?_ ?_
  · rw [hp]; simp [Multiset.insert_eq_cons]
  · intro j hj
    rw [hp] at hj
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hj
    have h4 : 2 ^ j * 1 = 4 := by rcases hj with h | h <;> exact h
    have he := congrArg twoExp h4
    have h2e := twoExp_two_pow_mul_of_odd (m := 1) ⟨0, rfl⟩ 2
    have hje := twoExp_two_pow_mul_of_odd (m := 1) ⟨0, rfl⟩ j
    change twoExp 4 = 2 at h2e; omega
  · rintro m' hm'_lt ⟨u, rfl⟩; omega
  · rw [hp, hq]
    change {8} = ((4 ::ₘ 4 ::ₘ 0).erase 4).erase 4 + {8}
    rw [Multiset.erase_cons_head, Multiset.erase_cons_head, zero_add]

/-- Representative merge pairing with repeated ones at `n = 8`: `(5, 1, 1, 1)` is mapped to
`(5, 2, 1)`. -/
theorem vanLeeuwenMap_five_ones :
    vanLeeuwenMap (Nat.Partition.ofSums 8 {5, 1, 1, 1} (by decide)) =
      Nat.Partition.ofSums 8 {5, 2, 1} (by decide) := by
  have hp : (Nat.Partition.ofSums 8 {5, 1, 1, 1} (by decide)).parts = {5, 1, 1, 1} :=
    parts_ofSums_eq _ (by simp)
  have hq : (Nat.Partition.ofSums 8 {5, 2, 1} (by decide)).parts = {5, 2, 1} :=
    parts_ofSums_eq _ (by simp)
  refine eval_vanLeeuwenMap_merge (m := 1) (k := 0) ⟨0, rfl⟩ ?_ ?_ ?_ ?_
  · rw [hp]; simp [Multiset.insert_eq_cons]
  · intro j hj
    rw [hp] at hj
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hj
    rcases hj with h5 | h1 | h1 | h1
    · have hc := congrArg oddCore h5
      have h5c := oddCore_of_odd (m := 5) ⟨2, rfl⟩
      have hjc := oddCore_two_pow_mul_of_odd (m := 1) ⟨0, rfl⟩ j; omega
    all_goals
      have he := congrArg twoExp h1
      have h0e := twoExp_of_odd (m := 1) ⟨0, rfl⟩
      have hje := twoExp_two_pow_mul_of_odd (m := 1) ⟨0, rfl⟩ j; omega
  · rintro m' hm'_lt ⟨u, rfl⟩; omega
  · rw [hp, hq]
    change 5 ::ₘ 2 ::ₘ 1 ::ₘ 0 = ((5 ::ₘ 1 ::ₘ 1 ::ₘ {1}).erase 1).erase 1 + {2}
    rw [Multiset.cons_swap 5 1, Multiset.erase_cons_head, Multiset.cons_swap 5 1,
      Multiset.erase_cons_head, add_comm, Multiset.singleton_add, Multiset.cons_swap 2 5]
    rfl

end Papers.arxiv_2411_03077
