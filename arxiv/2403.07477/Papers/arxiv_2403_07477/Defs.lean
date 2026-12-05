module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "$M$-ary partition
   polynomials", arXiv:2403.07477, https://arxiv.org/abs/2403.07477. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Expand

/-!
# $M$-ary Partition Polynomials: Core Definitions

This module defines the basic objects for Błażej Żmija, "$M$-ary partition polynomials"
(`arXiv:2403.07477`, Sections 1–3): multiplier sequences $M = (m_i)_{i=0}^{\infty}$ with
$m_0 = 1$ and $m_i \ge 2$ for $i \ge 1$, combinatorial $M$-ary partitions on `Nat.Partition n`,
the partition polynomials $p_M(n, t) \in \mathbb{Z}[t]$, their generating power series
$F_M(q, t) \in \mathbb{Z}[t]\llbracket q \rrbracket$, Euler factors, and specializations to
constant $m$-ary sequences $M = (1, m, m, \dots)$.

## Main declarations

- `Papers.«arxiv-2403.07477».MarySeq`: multiplier sequence $M = (m_i)_{i=0}^{\infty}$ with
  $m_0 = 1$ and $m_i \ge 2$ ($i \ge 1$), together with `prod`, `tail`, `iterTail`, and `const`.
- `Papers.«arxiv-2403.07477».isMaryPartition`, `Papers.«arxiv-2403.07477».maryPartitions`,
  `Papers.«arxiv-2403.07477».maryPartCount`, `Papers.«arxiv-2403.07477».maryPartTotal`:
  $M$-ary partitions of $n$, refined counts $a_M(j, n)$, and total counts $b_M(n)$.
- `Papers.«arxiv-2403.07477».maryPoly`, `Papers.«arxiv-2403.07477».maryGenFun`,
  `Papers.«arxiv-2403.07477».maryEulerFactor`: $p_M(n, t)$, $F_M(q, t)$, and $(1 - t q^{M_j})^{-1}$.
- `Papers.«arxiv-2403.07477».mryPoly`, `Papers.«arxiv-2403.07477».mryPartCount`,
  `Papers.«arxiv-2403.07477».mryPartTotal`: specializations $p_m(n, t)$, $a_m(j, n)$, and
  $b_m(n)$ for constant $m \ge 2$.

## Source correspondence

Source file: `M-ary_partition_polynomials_arxiv.tex`
(`arXiv:2403.07477`):

- Section 1 (setup and definitions): `MarySeq`, `MarySeq.prod`, `MarySeq.tail`, `MarySeq.iterTail`,
  `MarySeq.const`, `isMaryPartition`, `maryPartitions`, `maryPartCount`, `maryPartTotal`,
  `maryPoly`, `maryGenFun`, `maryEulerFactor`, `coeff_maryPoly`, `maryPoly_eval_one`.
- Section 3 (constant $m$-ary specialization): `mryPoly`, `mryPartCount`, `mryPartTotal`,
  `coeff_mryPoly`, `mryPoly_eval_one`.
-/

public section

open scoped Finset PowerSeries

namespace Papers.arxiv_2403_07477

/-! ### Multiplier Sequences $M = (m_i)_{i=0}^{\infty}$ -/

/-- A sequence $M = (m_i)_{i=0}^{\infty}$ of natural numbers satisfying $m_0 = 1$ and $m_i \ge 2$
for all $i \ge 1$, defining an $M$-ary partition system. -/
@[ext]
structure MarySeq where
  /-- The underlying sequence of multipliers $m_i$. -/
  seq : ℕ → ℕ
  /-- Normalization $m_0 = 1$. -/
  zero_eq : seq 0 = 1
  /-- Growth condition $m_i \ge 2$ for every $i \ge 1$. -/
  two_le : ∀ {i : ℕ}, 1 ≤ i → 2 ≤ seq i

namespace MarySeq

/-- The $i$-th partial product $M_i = \prod_{j=0}^{i} m_j$ of an $M$-ary multiplier sequence. -/
def prod (M : MarySeq) (i : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (i + 1), M.seq j

/-- Definitional unfolding of `MarySeq.prod`. -/
theorem prod_def (M : MarySeq) (i : ℕ) :
    M.prod i = ∏ j ∈ Finset.range (i + 1), M.seq j :=
  (rfl)

/-- Base case $M_0 = 1$. -/
@[simp, grind =]
theorem prod_zero (M : MarySeq) : M.prod 0 = 1 := by
  simp [prod_def, M.zero_eq]

/-- Step relation $M_{i+1} = M_i \cdot m_{i+1}$. -/
@[simp, grind =]
theorem prod_succ (M : MarySeq) (i : ℕ) : M.prod (i + 1) = M.prod i * M.seq (i + 1) := by
  simp [prod_def, Finset.prod_range_succ]

/-- Evaluation $M_1 = m_1$. -/
theorem prod_one (M : MarySeq) : M.prod 1 = M.seq 1 := by
  rw [prod_succ, prod_zero, one_mul]

/-- Every entry $m_i$ of an $M$-ary multiplier sequence is strictly positive. -/
theorem seq_pos (M : MarySeq) (i : ℕ) : 0 < M.seq i := by
  cases i with
  | zero => rw [M.zero_eq]; exact Nat.one_pos
  | succ k => exact lt_of_lt_of_le (by decide) (M.two_le (Nat.succ_pos k))

/-- The first nontrivial multiplier satisfies $m_1 \ge 2$. -/
theorem two_le_seq_one (M : MarySeq) : 2 ≤ M.seq 1 :=
  M.two_le le_rfl

/-- The first nontrivial multiplier $m_1$ is nonzero. -/
theorem seq_one_ne_zero (M : MarySeq) : M.seq 1 ≠ 0 :=
  (M.seq_pos 1).ne'

/-- Every partial product $M_i$ is strictly positive. -/
theorem prod_pos (M : MarySeq) (i : ℕ) : 0 < M.prod i := by
  induction i with
  | zero => simp
  | succ i ih => rw [prod_succ]; exact Nat.mul_pos ih (M.seq_pos (i + 1))

/-- Every partial product $M_i$ is nonzero. -/
theorem prod_ne_zero (M : MarySeq) (i : ℕ) : M.prod i ≠ 0 :=
  (M.prod_pos i).ne'

/-- The partial product sequence $i \mapsto M_i$ is strictly increasing. -/
theorem prod_strictMono (M : MarySeq) : StrictMono M.prod :=
  strictMono_nat_of_lt_succ fun i ↦ by
    rw [prod_succ]
    have hpos := M.prod_pos i
    have htwo := M.two_le (i := i + 1) (Nat.succ_pos i)
    nlinarith

/-- The partial product map $i \mapsto M_i$ is injective. -/
theorem prod_injective (M : MarySeq) : Function.Injective M.prod :=
  M.prod_strictMono.injective

/-- Exponential lower bound $2^i \le M_i$ for every $i \in \mathbb{N}$. -/
theorem two_pow_le_prod (M : MarySeq) (i : ℕ) : 2 ^ i ≤ M.prod i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, prod_succ]
    exact Nat.mul_le_mul ih (M.two_le (Nat.succ_pos i))

/-- The shifted multiplier sequence $M' = (1, m_2, m_3, \dots)$. -/
def tail (M : MarySeq) : MarySeq where
  seq
    | 0 => 1
    | i + 1 => M.seq (i + 2)
  zero_eq := rfl
  two_le := by
    intro i hi
    cases i with
    | zero => omega
    | succ k => exact M.two_le (by omega)

/-- The zeroth entry of `M.tail` is $1$. -/
@[simp]
theorem tail_seq_zero (M : MarySeq) : M.tail.seq 0 = 1 :=
  (rfl)

/-- For every $i \in \mathbb{N}$, `(M.tail).seq (i + 1) = M.seq (i + 2)`. -/
@[simp]
theorem tail_seq_succ (M : MarySeq) (i : ℕ) : M.tail.seq (i + 1) = M.seq (i + 2) :=
  (rfl)

/-- Partial products of `M` shift via `M.prod (i + 1) = M.seq 1 * M.tail.prod i`. -/
theorem prod_succ_eq_seq_one_mul_tail_prod (M : MarySeq) (i : ℕ) :
    M.prod (i + 1) = M.seq 1 * M.tail.prod i := by
  induction i with
  | zero => simp
  | succ i ih => rw [prod_succ, ih, prod_succ, tail_seq_succ, mul_assoc]

/-- For every $i \ge 1$, the multiplier $m_1$ divides the partial product $M_i$. -/
theorem seq_one_dvd_prod (M : MarySeq) {i : ℕ} (hi : 1 ≤ i) : M.seq 1 ∣ M.prod i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [prod_succ_eq_seq_one_mul_tail_prod]
  exact dvd_mul_right _ _

/-- The constant $m$-ary multiplier sequence $(1, m, m, \dots)$ for any integer $m \ge 2$. -/
def const (m : ℕ) (hm : 2 ≤ m) : MarySeq where
  seq
    | 0 => 1
    | _ + 1 => m
  zero_eq := rfl
  two_le := by
    intro i hi
    cases i with
    | zero => omega
    | succ _ => exact hm

/-- The zeroth entry of `MarySeq.const m hm` is $1$. -/
@[simp]
theorem const_seq_zero (m : ℕ) (hm : 2 ≤ m) : (const m hm).seq 0 = 1 :=
  (rfl)

/-- Every positive-indexed entry of `MarySeq.const m hm` equals $m$. -/
@[simp]
theorem const_seq_succ (m : ℕ) (hm : 2 ≤ m) (i : ℕ) : (const m hm).seq (i + 1) = m :=
  (rfl)

/-- The constant sequence $(1, m, m, \dots)$ is invariant under `MarySeq.tail`. -/
@[simp]
theorem const_tail (m : ℕ) (hm : 2 ≤ m) : (const m hm).tail = const m hm := by
  ext i
  cases i <;> rfl

/-- The $i$-th partial product of `MarySeq.const m hm` is $m^i$. -/
@[simp]
theorem const_prod (m : ℕ) (hm : 2 ≤ m) (i : ℕ) : (const m hm).prod i = m ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [prod_succ, ih, const_seq_succ, pow_succ]

/-- The $k$-fold iterated tail $M^{(k)} = (1, m_{k+1}, m_{k+2}, \dots)$. -/
def iterTail (M : MarySeq) (k : ℕ) : MarySeq :=
  MarySeq.tail^[k] M

/-- Definitional unfolding of `MarySeq.iterTail`. -/
theorem iterTail_def (M : MarySeq) (k : ℕ) : M.iterTail k = MarySeq.tail^[k] M :=
  (rfl)

/-- Zero iterations of `tail` leave `M` unchanged. -/
@[simp]
theorem iterTail_zero (M : MarySeq) : M.iterTail 0 = M :=
  (rfl)

/-- Step relation `M.iterTail (k + 1) = (M.iterTail k).tail`. -/
@[simp]
theorem iterTail_succ (M : MarySeq) (k : ℕ) : M.iterTail (k + 1) = (M.iterTail k).tail :=
  Function.iterate_succ_apply' MarySeq.tail k M

/-- Commutation `M.iterTail (k + 1) = M.tail.iterTail k`. -/
theorem iterTail_succ_eq_tail_iterTail (M : MarySeq) (k : ℕ) :
    M.iterTail (k + 1) = M.tail.iterTail k :=
  Function.iterate_succ_apply MarySeq.tail k M

/-- For all $k, i \in \mathbb{N}$, `(M.iterTail k).seq (i + 1) = M.seq (k + i + 1)`. -/
@[simp]
theorem iterTail_seq_succ (M : MarySeq) (k i : ℕ) :
    (M.iterTail k).seq (i + 1) = M.seq (k + i + 1) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [iterTail_succ, tail_seq_succ, ih (i + 1)]
    congr 1
    omega

/-- Iterated tails of the constant sequence `MarySeq.const m hm` remain constant. -/
@[simp]
theorem iterTail_const (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    (const m hm).iterTail k = const m hm := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

end MarySeq

/-! ### Combinatorial $M$-ary Partitions and Partition Polynomials -/

/-- A partition `p` of `n` is an $M$-ary partition if every part of `p` is a partial product
$M_i$ of `M`. -/
def isMaryPartition (M : MarySeq) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ x ∈ p.parts, ∃ i, M.prod i = x

/-- Definitional unfolding of `isMaryPartition`. -/
theorem isMaryPartition_def (M : MarySeq) {n : ℕ} (p : Nat.Partition n) :
    isMaryPartition M p ↔ ∀ x ∈ p.parts, ∃ i, M.prod i = x :=
  Iff.rfl

/-- The finite set of all $M$-ary partitions of `n`. -/
noncomputable def maryPartitions (M : MarySeq) (n : ℕ) : Finset (Nat.Partition n) := by
  classical
  exact Finset.univ.filter (isMaryPartition M)

/-- Membership in `maryPartitions M n` is equivalent to `isMaryPartition M`. -/
@[simp, grind =]
theorem mem_maryPartitions_iff (M : MarySeq) {n : ℕ} {p : Nat.Partition n} :
    p ∈ maryPartitions M n ↔ isMaryPartition M p := by
  classical
  simp [maryPartitions]

/-- The number $a_M(j, n)$ of $M$-ary partitions of `n` with exactly `j` parts. -/
noncomputable def maryPartCount (M : MarySeq) (j n : ℕ) : ℕ :=
  #{p ∈ maryPartitions M n | p.parts.card = j}

/-- Definitional unfolding of `maryPartCount`. -/
theorem maryPartCount_def (M : MarySeq) (j n : ℕ) :
    maryPartCount M j n = #{p ∈ maryPartitions M n | p.parts.card = j} :=
  (rfl)

/-- The total number $b_M(n)$ of $M$-ary partitions of `n`. -/
noncomputable def maryPartTotal (M : MarySeq) (n : ℕ) : ℕ :=
  #(maryPartitions M n)

/-- Definitional unfolding of `maryPartTotal`. -/
theorem maryPartTotal_def (M : MarySeq) (n : ℕ) :
    maryPartTotal M n = #(maryPartitions M n) :=
  (rfl)

/-- The $n$-th $M$-ary partition polynomial
$p_M(n, t) = \sum_{j=0}^{n} a_M(j, n) t^j \in \mathbb{Z}[t]$. -/
noncomputable def maryPoly (M : MarySeq) (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (maryPartCount M j n : ℤ)

/-- Definitional unfolding of `maryPoly`. -/
theorem maryPoly_def (M : MarySeq) (n : ℕ) :
    maryPoly M n = ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (maryPartCount M j n : ℤ) :=
  (rfl)

/-- The bivariate generating power series
$F_M(q, t) = \sum_{n=0}^{\infty} p_M(n, t) q^n \in \mathbb{Z}[t]\llbracket q \rrbracket$. -/
noncomputable def maryGenFun (M : MarySeq) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk (maryPoly M)

/-- Definitional unfolding of `maryGenFun`. -/
theorem maryGenFun_def (M : MarySeq) : maryGenFun M = PowerSeries.mk (maryPoly M) :=
  (rfl)

/-- The $n$-th coefficient of `maryGenFun M` is `maryPoly M n`. -/
@[simp, grind =]
theorem coeff_maryGenFun (M : MarySeq) (n : ℕ) : (maryGenFun M).coeff n = maryPoly M n :=
  PowerSeries.coeff_mk n (maryPoly M)

/-- The $j$-th Euler factor $\sum_{k=0}^{\infty} t^k q^{k M_j} = (1 - t q^{M_j})^{-1}$ in
$\mathbb{Z}[t]\llbracket q \rrbracket$. -/
noncomputable def maryEulerFactor (M : MarySeq) (j : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.expand (M.prod j) (M.prod_pos j).ne'
    (PowerSeries.mk fun k ↦ (Polynomial.X : Polynomial ℤ) ^ k)

/-- Definitional unfolding of `maryEulerFactor`. -/
theorem maryEulerFactor_def (M : MarySeq) (j : ℕ) :
    maryEulerFactor M j =
      PowerSeries.expand (M.prod j) (M.prod_pos j).ne'
        (PowerSeries.mk fun k ↦ (Polynomial.X : Polynomial ℤ) ^ k) :=
  (rfl)

private theorem card_le_sum_of_pos {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, 0 < x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have hle := ih hs'
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private theorem parts_card_le_of_partition {n : ℕ} (p : Nat.Partition n) :
    p.parts.card ≤ n := by
  have hle := card_le_sum_of_pos fun x hx ↦ p.parts_pos hx
  rwa [p.parts_sum] at hle

private theorem eq_one_of_card_eq_sum {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x)
    (hcs : s.card = s.sum) : ∀ x ∈ s, x = 1 := by
  intro x hx
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hxpos : 0 < x := hs x (Multiset.mem_cons_self x t)
  have htpos : ∀ y ∈ t, 0 < y := fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy)
  have htle : t.card ≤ t.sum := card_le_sum_of_pos htpos
  simp only [Multiset.card_cons, Multiset.sum_cons] at hcs
  omega

/-- There are no $M$-ary partitions of $n$ with strictly more than $n$ parts. -/
theorem maryPartCount_eq_zero_of_lt {M : MarySeq} {j n : ℕ} (h : n < j) :
    maryPartCount M j n = 0 := by
  rw [maryPartCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have hle := parts_card_le_of_partition p
  omega

/-- For every $n, j \in \mathbb{N}$, the $j$-th coefficient of $p_M(n, t)$ is $a_M(j, n)$. -/
@[simp, grind =]
theorem coeff_maryPoly (M : MarySeq) (n j : ℕ) :
    (maryPoly M n).coeff j = (maryPartCount M j n : ℤ) := by
  rw [maryPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hj : j < n + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [hbj]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hj) hnot
  · rw [Finset.sum_eq_zero]
    · rw [maryPartCount_eq_zero_of_lt (by omega)]
      simp
    · intro b hb
      rw [Finset.mem_range] at hb
      have hbj : b ≠ j := by omega
      simp [hbj]

/-- The total number $b_M(n)$ of $M$-ary partitions of $n$ equals $\sum_{j=0}^{n} a_M(j, n)$. -/
theorem maryPartTotal_eq_sum_maryPartCount (M : MarySeq) (n : ℕ) :
    maryPartTotal M n = ∑ j ∈ Finset.range (n + 1), maryPartCount M j n := by
  rw [maryPartTotal_def]
  have hmaps : ∀ p ∈ maryPartitions M n, p.parts.card ∈ Finset.range (n + 1) := by
    intro p _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (parts_card_le_of_partition p)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  rfl

/-- Evaluating $p_M(n, t)$ at $t = 1$ yields the total count $b_M(n)$ of $M$-ary partitions of
$n$. -/
@[simp]
theorem maryPoly_eval_one (M : MarySeq) (n : ℕ) :
    (maryPoly M n).eval 1 = (maryPartTotal M n : ℤ) := by
  rw [maryPoly_def, ← Polynomial.coe_evalRingHom, map_sum, maryPartTotal_eq_sum_maryPartCount,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Polynomial.eval_monomial]

/-- There is a unique $M$-ary partition of $0$ with $0$ parts, namely the empty partition. -/
theorem maryPartCount_zero_zero (M : MarySeq) : maryPartCount M 0 0 = 1 := by
  let p₀ : Nat.Partition 0 :=
    { parts := 0
      parts_pos := by simp
      parts_sum := rfl }
  rw [maryPartCount_def]
  have hset : {p ∈ maryPartitions M 0 | p.parts.card = 0} = {p₀} := by
    ext p
    simp only [Finset.mem_filter, mem_maryPartitions_iff, Finset.mem_singleton]
    constructor
    · intro _
      exact Subsingleton.elim p p₀
    · rintro rfl
      refine ⟨fun x hx ↦ ?_, by simp [p₀]⟩
      simp [p₀] at hx
  rw [hset, Finset.card_singleton]

/-- No positive integer $n$ admits an $M$-ary partition with $0$ parts. -/
theorem maryPartCount_zero_of_pos (M : MarySeq) {n : ℕ} (hn : 0 < n) :
    maryPartCount M 0 n = 0 := by
  rw [maryPartCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hcard
  have hemp : p.parts = 0 := Multiset.card_eq_zero.mp hcard
  have hsum := p.parts_sum
  rw [hemp, Multiset.sum_zero] at hsum
  omega

/-- There is a unique $M$-ary partition of $n$ into $n$ parts, consisting of $n$ copies of $1$. -/
@[simp]
theorem maryPartCount_self (M : MarySeq) (n : ℕ) : maryPartCount M n n = 1 := by
  let p₀ : Nat.Partition n :=
    { parts := Multiset.replicate n 1
      parts_pos := fun hx ↦ by
        rw [Multiset.eq_of_mem_replicate hx]
        exact Nat.one_pos
      parts_sum := by simp }
  rw [maryPartCount_def]
  have hset : {p ∈ maryPartitions M n | p.parts.card = n} = {p₀} := by
    ext p
    simp only [Finset.mem_filter, mem_maryPartitions_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hcard⟩
      ext : 1
      have hall : ∀ x ∈ p.parts, x = 1 :=
        eq_one_of_card_eq_sum (fun x hx ↦ p.parts_pos hx) (hcard.trans p.parts_sum.symm)
      rw [Multiset.eq_replicate.mpr ⟨hcard, hall⟩]
    · rintro rfl
      refine ⟨fun x hx ↦ ⟨0, ?_⟩, Multiset.card_replicate n 1⟩
      rw [MarySeq.prod_zero, Multiset.eq_of_mem_replicate hx]
  rw [hset, Finset.card_singleton]

/-- Base polynomial $p_M(0, t) = 1$. -/
@[simp]
theorem maryPoly_zero (M : MarySeq) : maryPoly M 0 = 1 := by
  simp [maryPoly_def]

/-- First polynomial $p_M(1, t) = t$. -/
@[simp]
theorem maryPoly_one (M : MarySeq) : maryPoly M 1 = Polynomial.X := by
  rw [maryPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [maryPartCount_zero_of_pos M Nat.one_pos, Polynomial.monomial_one_one_eq_X]

/-! ### Specialization to $m$-ary Partition Polynomials -/

/-- The $n$-th $m$-ary partition polynomial $p_m(n, t) = p_{(1, m, m, \dots)}(n, t)$ for
$m \ge 2$. -/
noncomputable def mryPoly (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : Polynomial ℤ :=
  maryPoly (MarySeq.const m hm) n

/-- Definitional unfolding of `mryPoly`. -/
theorem mryPoly_def (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    mryPoly m hm n = maryPoly (MarySeq.const m hm) n :=
  (rfl)

/-- The number $a_m(j, n)$ of $m$-ary partitions of $n$ with exactly $j$ parts for $m \ge 2$. -/
noncomputable def mryPartCount (m : ℕ) (hm : 2 ≤ m) (j n : ℕ) : ℕ :=
  maryPartCount (MarySeq.const m hm) j n

/-- Definitional unfolding of `mryPartCount`. -/
theorem mryPartCount_def (m : ℕ) (hm : 2 ≤ m) (j n : ℕ) :
    mryPartCount m hm j n = maryPartCount (MarySeq.const m hm) j n :=
  (rfl)

/-- The total number $b_m(n)$ of $m$-ary partitions of $n$ for $m \ge 2$. -/
noncomputable def mryPartTotal (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : ℕ :=
  maryPartTotal (MarySeq.const m hm) n

/-- Definitional unfolding of `mryPartTotal`. -/
theorem mryPartTotal_def (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    mryPartTotal m hm n = maryPartTotal (MarySeq.const m hm) n :=
  (rfl)

/-- Base $m$-ary partition polynomial $p_m(0, t) = 1$. -/
@[simp]
theorem mryPoly_zero (m : ℕ) (hm : 2 ≤ m) : mryPoly m hm 0 = 1 :=
  maryPoly_zero (MarySeq.const m hm)

/-- First $m$-ary partition polynomial $p_m(1, t) = t$. -/
@[simp]
theorem mryPoly_one (m : ℕ) (hm : 2 ≤ m) : mryPoly m hm 1 = Polynomial.X :=
  maryPoly_one (MarySeq.const m hm)

/-- The $j$-th coefficient of $p_m(n, t)$ is $a_m(j, n)$. -/
@[simp, grind =]
theorem coeff_mryPoly (m : ℕ) (hm : 2 ≤ m) (n j : ℕ) :
    (mryPoly m hm n).coeff j = (mryPartCount m hm j n : ℤ) :=
  coeff_maryPoly (MarySeq.const m hm) n j

/-- Evaluating $p_m(n, t)$ at $t = 1$ gives the total number $b_m(n)$ of $m$-ary partitions. -/
@[simp]
theorem mryPoly_eval_one (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    (mryPoly m hm n).eval 1 = (mryPartTotal m hm n : ℤ) :=
  maryPoly_eval_one (MarySeq.const m hm) n

/-- There are no $m$-ary partitions of $n$ with more than $n$ parts. -/
theorem mryPartCount_eq_zero_of_lt {m : ℕ} {hm : 2 ≤ m} {j n : ℕ} (h : n < j) :
    mryPartCount m hm j n = 0 :=
  maryPartCount_eq_zero_of_lt h

/-- Base count $a_m(0, 0) = 1$. -/
theorem mryPartCount_zero_zero (m : ℕ) (hm : 2 ≤ m) : mryPartCount m hm 0 0 = 1 :=
  maryPartCount_zero_zero (MarySeq.const m hm)

/-- For every positive $n$, $a_m(0, n) = 0$. -/
theorem mryPartCount_zero_of_pos (m : ℕ) (hm : 2 ≤ m) {n : ℕ} (hn : 0 < n) :
    mryPartCount m hm 0 n = 0 :=
  maryPartCount_zero_of_pos (MarySeq.const m hm) hn

/-- Diagonal count $a_m(n, n) = 1$. -/
@[simp]
theorem mryPartCount_self (m : ℕ) (hm : 2 ≤ m) (n : ℕ) : mryPartCount m hm n n = 1 :=
  maryPartCount_self (MarySeq.const m hm) n

end Papers.arxiv_2403_07477
