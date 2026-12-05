module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Gligoroski, Sahana Sridhar, Katina
   Kralevska, "GRAND Massive Parallel Decoding Framework for Low Latency in Beyond 5G",
   arXiv:2405.01808 (v1), https://arxiv.org/abs/2405.01808. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Massive Parallel Matrix-Vector Multiplication and GRAND Decoding Latency

This module formalizes the parallel syndrome computation and decoding latency analysis from
Section III of Gligoroski, Sridhar, and Kralevska (`arXiv:2405.01808v1`), verified under
standard Lean axioms:

1. **Matrix row support and Hamming weights**: `rowSupport`, `rowWeight`, `totalWeight`, and the
   row-weight upper bound `rowWeight_le`.
2. **Algorithm 1 (`pMult`) and Theorem 3.1**: pairwise binary reduction trees
   (`pairwiseReduceStep`, `pairwiseReduceIter`), exact output equivalence
   `pMultOutput H c = H *ᵥ c`, parallel step count
   `1 + max_i ⌈log₂ W_H(i)⌉`, total logical `AND` gate count `W_H`, per-row stage sum
   `∑ i, ⌈log₂ W_H(i)⌉` versus exact two-input `XOR` gate count `∑ i, (W_H(i) - 1)`, and the
   explicit weight-4 discrepancy witness `xorGateCount_eq7_discrepancy`.
3. **Algorithm 2 (`MassParalGRAND`) and Proposition 3.1**: parallel cycle breakdown for block
   length `N = 2 ^ n`, `M`-QAM (`M = 2 ^ (2 * m)`), cut-off `S`, the `2 * n + 2 * S + 4` upper
   bound (`upper_parallel_decoding_time`), and the Table II / ASIC gate-count identities
   (`table1_pMult_cycles`, `asic_gate_counts_n7_S8`).
-/

@[expose] public section

namespace Papers.arxiv_2405_01808

open Finset Matrix

/-! ## Matrix Row Support and Hamming Weights -/

/-- Support index set `H_{ℐ(i)} = {j | H i j = 1}` of the `i`-th row of a binary matrix `H`. -/
def rowSupport {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (i : Fin K) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ H i j = 1

theorem rowSupport_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (i : Fin K) :
    rowSupport H i = Finset.univ.filter fun j ↦ H i j = 1 :=
  rfl

@[simp]
theorem mem_rowSupport {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (i : Fin K) (j : Fin N) :
    j ∈ rowSupport H i ↔ H i j = 1 := by
  simp [rowSupport]

/-- Hamming weight `W_H(i) = |H_{ℐ(i)}|` of the `i`-th row of a binary matrix `H`. -/
def rowWeight {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (i : Fin K) : ℕ :=
  (rowSupport H i).card

theorem rowWeight_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (i : Fin K) :
    rowWeight H i = (rowSupport H i).card :=
  rfl

@[simp]
theorem rowWeight_apply {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (i : Fin K) :
    rowWeight H i = (rowSupport H i).card :=
  rfl

/-- Total Hamming weight `W_H = ∑ i, W_H(i)` of a binary matrix `H`. -/
def totalWeight {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) : ℕ :=
  ∑ i : Fin K, rowWeight H i

theorem totalWeight_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    totalWeight H = ∑ i : Fin K, rowWeight H i :=
  rfl

@[simp]
theorem totalWeight_apply {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    totalWeight H = ∑ i : Fin K, rowWeight H i :=
  rfl

/-- Every row of a `K × N` binary matrix has Hamming weight at most `N`. -/
theorem rowWeight_le {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (i : Fin K) :
    rowWeight H i ≤ N := by
  simpa [rowWeight] using Finset.card_le_univ (rowSupport H i)

/-- The total Hamming weight of a `K × N` binary matrix is at most `K * N`. -/
theorem totalWeight_le {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    totalWeight H ≤ K * N := by
  calc
    totalWeight H = ∑ _i : Fin K, rowWeight H _i := rfl
    _ ≤ ∑ _i : Fin K, N := Finset.sum_le_sum fun i _ ↦ rowWeight_le H i
    _ = K * N := by simp

/-! ## Pairwise Parallel Reduction Tree (Algorithm 1, Step 2) -/

/-- One parallel pairwise reduction round of Step 2 in Algorithm 1 (`pMult`), summing disjoint
adjacent pairs `(x, y) ↦ x + y` and carrying forward an odd trailing element unchanged. -/
def pairwiseReduceStep {α : Type*} [Add α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: xs => (x + y) :: pairwiseReduceStep xs

@[simp]
theorem pairwiseReduceStep_nil {α : Type*} [Add α] :
    pairwiseReduceStep ([] : List α) = [] :=
  rfl

@[simp]
theorem pairwiseReduceStep_singleton {α : Type*} [Add α] (x : α) :
    pairwiseReduceStep [x] = [x] :=
  rfl

@[simp]
theorem pairwiseReduceStep_cons_cons {α : Type*} [Add α] (x y : α) (xs : List α) :
    pairwiseReduceStep (x :: y :: xs) = (x + y) :: pairwiseReduceStep xs :=
  rfl

/-- Number of two-input additions (`XOR` gates over `ZMod 2`) performed in a single
`pairwiseReduceStep` round. -/
def pairwiseXorCount {α : Type*} : List α → ℕ
  | [] => 0
  | [_] => 0
  | _ :: _ :: xs => 1 + pairwiseXorCount xs

@[simp]
theorem pairwiseXorCount_nil {α : Type*} :
    pairwiseXorCount ([] : List α) = 0 :=
  rfl

@[simp]
theorem pairwiseXorCount_singleton {α : Type*} (x : α) :
    pairwiseXorCount [x] = 0 :=
  rfl

@[simp]
theorem pairwiseXorCount_cons_cons {α : Type*} (x y : α) (xs : List α) :
    pairwiseXorCount (x :: y :: xs) = 1 + pairwiseXorCount xs :=
  rfl

/-- A single pairwise reduction round performs `⌊xs.length / 2⌋` two-input additions. -/
theorem pairwiseXorCount_eq {α : Type*} (xs : List α) :
    pairwiseXorCount xs = xs.length / 2 := by
  match xs with
  | [] => simp
  | [_] => simp
  | _ :: _ :: ys =>
    simp only [pairwiseXorCount_cons_cons, pairwiseXorCount_eq ys, List.length_cons]
    omega

/-- `t` iterated parallel rounds of pairwise reduction. -/
def pairwiseReduceIter {α : Type*} [Add α] (t : ℕ) (xs : List α) : List α :=
  (pairwiseReduceStep^[t]) xs

theorem pairwiseReduceIter_def {α : Type*} [Add α] (t : ℕ) (xs : List α) :
    pairwiseReduceIter t xs = (pairwiseReduceStep^[t]) xs :=
  rfl

@[simp]
theorem pairwiseReduceIter_zero {α : Type*} [Add α] (xs : List α) :
    pairwiseReduceIter 0 xs = xs :=
  rfl

@[simp]
theorem pairwiseReduceIter_succ {α : Type*} [Add α] (t : ℕ) (xs : List α) :
    pairwiseReduceIter (t + 1) xs = pairwiseReduceIter t (pairwiseReduceStep xs) :=
  Function.iterate_succ_apply pairwiseReduceStep t xs

theorem pairwiseReduceIter_succ' {α : Type*} [Add α] (t : ℕ) (xs : List α) :
    pairwiseReduceIter (t + 1) xs = pairwiseReduceStep (pairwiseReduceIter t xs) :=
  Function.iterate_succ_apply' pairwiseReduceStep t xs

/-- One pairwise reduction round preserves the list sum in any additive commutative monoid. -/
@[simp]
theorem pairwiseReduceStep_sum {α : Type*} [AddCommMonoid α] (xs : List α) :
    (pairwiseReduceStep xs).sum = xs.sum := by
  match xs with
  | [] => simp
  | [x] => simp
  | x :: y :: ys =>
    simp only [pairwiseReduceStep_cons_cons, List.sum_cons, pairwiseReduceStep_sum ys]
    ac_rfl

/-- Iterated pairwise reduction preserves the list sum across any number of rounds `t`. -/
@[simp]
theorem pairwiseReduceIter_sum {α : Type*} [AddCommMonoid α] (t : ℕ) (xs : List α) :
    (pairwiseReduceIter t xs).sum = xs.sum := by
  induction t generalizing xs with
  | zero => simp
  | succ t ih => simp [ih]

/-- Each pairwise reduction round halves the list length via `w ↦ (w + 1) / 2 = ⌈w / 2⌉`. -/
@[simp]
theorem pairwiseReduceStep_length {α : Type*} [Add α] (xs : List α) :
    (pairwiseReduceStep xs).length = (xs.length + 1) / 2 := by
  match xs with
  | [] => simp
  | [x] => simp
  | x :: y :: ys =>
    simp only [pairwiseReduceStep_cons_cons, List.length_cons, pairwiseReduceStep_length ys]
    omega

private def halveCeil (w : ℕ) : ℕ :=
  (w + 1) / 2

private theorem halveCeil_le_two_pow_iff (w k : ℕ) :
    halveCeil w ≤ 2 ^ k ↔ w ≤ 2 ^ (k + 1) := by
  dsimp [halveCeil]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
  omega

private theorem halveCeil_iter_le_one_iff (t w : ℕ) :
    (halveCeil^[t]) w ≤ 1 ↔ w ≤ 2 ^ t := by
  induction t generalizing w with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, halveCeil_le_two_pow_iff]

private theorem pairwiseReduceIter_length_eq_halveCeil_iter {α : Type*} [Add α]
    (t : ℕ) (xs : List α) :
    (pairwiseReduceIter t xs).length = (halveCeil^[t]) xs.length := by
  induction t generalizing xs with
  | zero => rfl
  | succ t ih =>
    rw [pairwiseReduceIter_succ, ih, pairwiseReduceStep_length, Function.iterate_succ_apply]
    rfl

/-- `t` rounds of pairwise reduction reduce a list `xs` to length at most `1` if and only if
`⌈log₂ xs.length⌉ ≤ t`. -/
theorem pairwiseReduceIter_length_le_one_iff {α : Type*} [Add α] (t : ℕ) (xs : List α) :
    (pairwiseReduceIter t xs).length ≤ 1 ↔ Nat.clog 2 xs.length ≤ t := by
  rw [pairwiseReduceIter_length_eq_halveCeil_iter, halveCeil_iter_le_one_iff,
    Nat.clog_le_iff_le_pow (by decide)]

/-- After `⌈log₂ xs.length⌉` rounds, the reduced list has length at most `1`. -/
theorem pairwiseReduceIter_length_le_one {α : Type*} [Add α] (xs : List α) :
    (pairwiseReduceIter (Nat.clog 2 xs.length) xs).length ≤ 1 :=
  (pairwiseReduceIter_length_le_one_iff (Nat.clog 2 xs.length) xs).2 le_rfl

/-- For any nonempty list (`1 ≤ xs.length`), `⌈log₂ xs.length⌉` rounds reduce it to length `1`. -/
theorem pairwiseReduceIter_length_eq_one {α : Type*} [Add α] {xs : List α} (hw : 1 ≤ xs.length) :
    (pairwiseReduceIter (Nat.clog 2 xs.length) xs).length = 1 := by
  have hle : (pairwiseReduceIter (Nat.clog 2 xs.length) xs).length ≤ 1 :=
    pairwiseReduceIter_length_le_one xs
  have hge : 1 ≤ (pairwiseReduceIter (Nat.clog 2 xs.length) xs).length := by
    induction (Nat.clog 2 xs.length) with
    | zero => simpa using hw
    | succ t ih =>
      rw [pairwiseReduceIter_succ', pairwiseReduceStep_length]
      omega
  omega

/-- Minimality of `⌈log₂ xs.length⌉`: strictly fewer than `⌈log₂ xs.length⌉` rounds always leave
at least `2` elements unreduced. -/
theorem pairwiseReduceIter_length_gt_one_of_lt {α : Type*} [Add α] {xs : List α} {t : ℕ}
    (ht : t < Nat.clog 2 xs.length) :
    1 < (pairwiseReduceIter t xs).length := by
  have hnot : ¬ Nat.clog 2 xs.length ≤ t := Nat.not_le_of_gt ht
  rw [← pairwiseReduceIter_length_le_one_iff] at hnot
  omega

/-- Once a list has length at most `1`, `pairwiseReduceStep` leaves it unchanged. -/
theorem pairwiseReduceStep_eq_self_of_length_le_one {α : Type*} [Add α] {xs : List α}
    (hlen : xs.length ≤ 1) :
    pairwiseReduceStep xs = xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => simp at hlen

/-- Total number of two-input `XOR` gates executed across the entire binary reduction tree of
a list `xs`. -/
def totalPairwiseXorCount {α : Type*} [Add α] (xs : List α) : ℕ :=
  if 1 < xs.length then
    pairwiseXorCount xs + totalPairwiseXorCount (pairwiseReduceStep xs)
  else
    0
termination_by xs.length
decreasing_by
  rw [pairwiseReduceStep_length]
  omega

@[simp]
theorem totalPairwiseXorCount_nil {α : Type*} [Add α] :
    totalPairwiseXorCount ([] : List α) = 0 := by
  simp [totalPairwiseXorCount]

@[simp]
theorem totalPairwiseXorCount_singleton {α : Type*} [Add α] (x : α) :
    totalPairwiseXorCount [x] = 0 := by
  simp [totalPairwiseXorCount]

/-- A binary reduction tree over a nonempty list of length `w ≥ 1` executes exactly `w - 1`
two-input `XOR` gates. -/
theorem totalPairwiseXorCount_eq {α : Type*} [Add α] (xs : List α) (hw : 1 ≤ xs.length) :
    totalPairwiseXorCount xs = xs.length - 1 := by
  unfold totalPairwiseXorCount
  split_ifs with h
  · have hstep_ge : 1 ≤ (pairwiseReduceStep xs).length := by
      rw [pairwiseReduceStep_length]
      omega
    have ih := totalPairwiseXorCount_eq (pairwiseReduceStep xs) hstep_ge
    rw [pairwiseXorCount_eq, ih, pairwiseReduceStep_length]
    omega
  · omega
termination_by xs.length
decreasing_by
  rw [pairwiseReduceStep_length]
  omega

/-! ## Algorithm 1 (`pMult`) and Theorem 3.1 -/

/-- Step 1 of Algorithm 1 (`pMult`): sorted list of active bit products `c j * H i j` for
indices `j ∈ rowSupport H i`. -/
def pMultInitRow {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (c : Fin N → ZMod 2)
    (i : Fin K) : List (ZMod 2) :=
  ((rowSupport H i).sort (· ≤ ·)).map fun j ↦ c j * H i j

theorem pMultInitRow_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (c : Fin N → ZMod 2)
    (i : Fin K) :
    pMultInitRow H c i = ((rowSupport H i).sort (· ≤ ·)).map fun j ↦ c j * H i j :=
  rfl

@[simp]
theorem pMultInitRow_apply {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (c : Fin N → ZMod 2)
    (i : Fin K) :
    pMultInitRow H c i = ((rowSupport H i).sort (· ≤ ·)).map fun j ↦ c j * H i j :=
  rfl

/-- The Step 1 list for row `i` has length equal to the row Hamming weight `W_H(i)`. -/
theorem pMultInitRow_length {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (c : Fin N → ZMod 2)
    (i : Fin K) :
    (pMultInitRow H c i).length = rowWeight H i := by
  simp [pMultInitRow, rowWeight]

private theorem zmod2_eq_zero_of_ne_one {x : ZMod 2} (hx : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact absurd rfl hx

/-- The Step 1 list for row `i` sums to the `i`-th entry `(H *ᵥ c) i` of the matrix-vector
product. -/
theorem pMultInitRow_sum {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (c : Fin N → ZMod 2)
    (i : Fin K) :
    (pMultInitRow H c i).sum = (H *ᵥ c) i := by
  have hsort : (pMultInitRow H c i).sum = ∑ j ∈ rowSupport H i, c j * H i j := by
    change (((rowSupport H i).sort (· ≤ ·) : Multiset (Fin N)).map fun j ↦ c j * H i j).sum = _
    rw [Finset.sort_eq]
    rfl
  rw [hsort, Matrix.mulVec, dotProduct]
  simp_rw [mul_comm (H i _)]
  refine Finset.sum_subset (Finset.subset_univ (rowSupport H i)) fun j _ hj ↦ ?_
  rw [mem_rowSupport] at hj
  rw [zmod2_eq_zero_of_ne_one hj, mul_zero]

/-- Number of parallel pairwise reduction rounds executed in the `While` loop of Algorithm 1
(Eq. (6) minus the initial Step 1 multiplication cycle). -/
def pMultReductionRounds {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) : ℕ :=
  Finset.sup Finset.univ fun i : Fin K ↦ Nat.clog 2 (rowWeight H i)

theorem pMultReductionRounds_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    pMultReductionRounds H = Finset.sup Finset.univ fun i : Fin K ↦ Nat.clog 2 (rowWeight H i) :=
  rfl

@[simp]
theorem pMultReductionRounds_apply {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    pMultReductionRounds H = Finset.sup Finset.univ fun i : Fin K ↦ Nat.clog 2 (rowWeight H i) :=
  rfl

/-- Output vector returned by Algorithm 1 (`pMult`) after Step 1 and `pMultReductionRounds H`
parallel pairwise reduction rounds. -/
def pMultOutput {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (c : Fin N → ZMod 2)
    (i : Fin K) : ZMod 2 :=
  (pairwiseReduceIter (pMultReductionRounds H) (pMultInitRow H c i)).headD 0

theorem pMultOutput_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (c : Fin N → ZMod 2) :
    pMultOutput H c = fun i ↦
      (pairwiseReduceIter (pMultReductionRounds H) (pMultInitRow H c i)).headD 0 :=
  rfl

@[simp]
theorem pMultOutput_apply {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) (c : Fin N → ZMod 2)
    (i : Fin K) :
    pMultOutput H c i =
      (pairwiseReduceIter (pMultReductionRounds H) (pMultInitRow H c i)).headD 0 :=
  rfl

/-- Total parallel step count `1 + max_i ⌈log₂ W_H(i)⌉` of Algorithm 1 (Equation (6)). -/
def pMultSteps {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) : ℕ :=
  1 + Finset.sup Finset.univ fun i : Fin K ↦ Nat.clog 2 (rowWeight H i)

theorem pMultSteps_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    pMultSteps H = 1 + Finset.sup Finset.univ fun i : Fin K ↦ Nat.clog 2 (rowWeight H i) :=
  rfl

@[simp]
theorem pMultSteps_apply {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    pMultSteps H = 1 + Finset.sup Finset.univ fun i : Fin K ↦ Nat.clog 2 (rowWeight H i) :=
  rfl

/-- Total number of logical `AND` gates `W_H` required in Step 1 of Algorithm 1. -/
def pMultAndGates {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) : ℕ :=
  totalWeight H

theorem pMultAndGates_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    pMultAndGates H = totalWeight H :=
  rfl

@[simp]
theorem pMultAndGates_apply {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    pMultAndGates H = totalWeight H :=
  rfl

/-- Sum of per-row reduction tree depths `∑ i, ⌈log₂ W_H(i)⌉` written in Equation (7) of
Theorem 3.1. -/
def pMultStageSum {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) : ℕ :=
  ∑ i : Fin K, Nat.clog 2 (rowWeight H i)

theorem pMultStageSum_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    pMultStageSum H = ∑ i : Fin K, Nat.clog 2 (rowWeight H i) :=
  rfl

@[simp]
theorem pMultStageSum_apply {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    pMultStageSum H = ∑ i : Fin K, Nat.clog 2 (rowWeight H i) :=
  rfl

/-- Exact total count `∑ i, (W_H(i) - 1)` of two-input `XOR` gates executed across all row
binary reduction trees in Algorithm 1. -/
def pMultExactXorGates {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) : ℕ :=
  ∑ i : Fin K, (rowWeight H i - 1)

theorem pMultExactXorGates_def {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    pMultExactXorGates H = ∑ i : Fin K, (rowWeight H i - 1) :=
  rfl

@[simp]
theorem pMultExactXorGates_apply {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    pMultExactXorGates H = ∑ i : Fin K, (rowWeight H i - 1) :=
  rfl

private theorem headD_zero_eq_sum_of_length_le_one {α : Type*} [AddCommMonoid α] {xs : List α}
    (hlen : xs.length ≤ 1) :
    xs.headD 0 = xs.sum := by
  match xs with
  | [] => simp
  | [x] => simp
  | _ :: _ :: _ => simp at hlen

/-- Correctness of Algorithm 1 (`pMult`): executing `1 + max_i ⌈log₂ W_H(i)⌉` parallel steps
computes the exact matrix-vector product `H *ᵥ c`. -/
@[simp]
theorem pMultOutput_eq_mulVec {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2))
    (c : Fin N → ZMod 2) :
    pMultOutput H c = H *ᵥ c := by
  ext i
  rw [pMultOutput_apply]
  have hclog : Nat.clog 2 (pMultInitRow H c i).length ≤ pMultReductionRounds H := by
    rw [pMultInitRow_length]
    exact Finset.le_sup (f := fun k : Fin K ↦ Nat.clog 2 (rowWeight H k)) (Finset.mem_univ i)
  have hlen : (pairwiseReduceIter (pMultReductionRounds H) (pMultInitRow H c i)).length ≤ 1 :=
    (pairwiseReduceIter_length_le_one_iff _ _).2 hclog
  rw [headD_zero_eq_sum_of_length_le_one hlen, pairwiseReduceIter_sum, pMultInitRow_sum]

/-- Across all rows `i : Fin K`, the total number of two-input `XOR` gates executed by the
binary reduction trees of Algorithm 1 equals `∑ i, (W_H(i) - 1)`. -/
theorem pMultExactXorGates_eq_sum_totalPairwiseXorCount {K N : ℕ}
    (H : Matrix (Fin K) (Fin N) (ZMod 2)) (c : Fin N → ZMod 2) :
    pMultExactXorGates H = ∑ i : Fin K, totalPairwiseXorCount (pMultInitRow H c i) := by
  rw [pMultExactXorGates_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hw : 1 ≤ rowWeight H i
  · have hlen : 1 ≤ (pMultInitRow H c i).length := by simpa using hw
    rw [totalPairwiseXorCount_eq _ hlen, pMultInitRow_length]
  · have hw0 : rowWeight H i = 0 := by omega
    have hnil : pMultInitRow H c i = [] := List.eq_nil_of_length_eq_zero (by simpa using hw0)
    rw [hnil, totalPairwiseXorCount_nil, hw0]

/-- The per-row reduction stage sum `∑ i, ⌈log₂ W_H(i)⌉` of Equation (7) never exceeds the
exact `XOR` gate count `∑ i, (W_H(i) - 1)`. -/
theorem pMultStageSum_le_pMultExactXorGates {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) :
    pMultStageSum H ≤ pMultExactXorGates H := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set w := rowWeight H i
  by_cases hw : w = 0
  · simp [hw]
  · rw [Nat.clog_le_iff_le_pow (by decide)]
    have hlt : w - 1 < 2 ^ (w - 1) := Nat.lt_two_pow_self
    omega

/-- **Theorem 3.1** (`Thm:ParallelMatrixVectorMultiplicationTime`): Algorithm 1 (`pMult`)
computes `H *ᵥ c` in `1 + max_i ⌈log₂ W_H(i)⌉` parallel steps (Eq. (6)) using `W_H` logical
`AND` gates, with per-row stage depth sum `∑ i, ⌈log₂ W_H(i)⌉` (Eq. (7)) and exact total
two-input `XOR` gate count `∑ i, (W_H(i) - 1)`. -/
theorem parallel_matVec_correct_and_complexity {K N : ℕ}
    (H : Matrix (Fin K) (Fin N) (ZMod 2)) (c : Fin N → ZMod 2) :
    pMultOutput H c = H *ᵥ c ∧
      pMultSteps H = 1 + Finset.sup Finset.univ (fun i : Fin K ↦ Nat.clog 2 (rowWeight H i)) ∧
      pMultAndGates H = totalWeight H ∧
      pMultStageSum H = ∑ i : Fin K, Nat.clog 2 (rowWeight H i) ∧
      pMultExactXorGates H = ∑ i : Fin K, totalPairwiseXorCount (pMultInitRow H c i) :=
  ⟨pMultOutput_eq_mulVec H c, rfl, rfl, rfl,
    pMultExactXorGates_eq_sum_totalPairwiseXorCount H c⟩

/-- Explicit counterexample witness to Equation (7) of Theorem 3.1: for the `1 × 4` all-ones
parity-check matrix of row weight `4`, Equation (7) evaluates to `⌈log₂ 4⌉ = 2` reduction
stages whereas Algorithm 1 executes `4 - 1 = 3` two-input `XOR` gates. -/
theorem xorGateCount_eq7_discrepancy :
    let H : Matrix (Fin 1) (Fin 4) (ZMod 2) := fun _ _ ↦ 1
    pMultStageSum H = 2 ∧ pMultExactXorGates H = 3 ∧ pMultStageSum H < pMultExactXorGates H := by
  decide

/-! ## Algorithm 2 (`MassParalGRAND`) and Proposition 3.1 -/

/-- Number of `M`-QAM constellation symbols `L = ⌈2 ^ n / (2 * m)⌉` per codeword of block
length `N = 2 ^ n` with `M = 2 ^ (2 * m)` (`2 * m` bits per symbol). -/
def symbolCount (n m : ℕ) : ℕ :=
  (2 ^ n + 2 * m - 1) / (2 * m)

theorem symbolCount_def (n m : ℕ) :
    symbolCount n m = (2 ^ n + 2 * m - 1) / (2 * m) :=
  rfl

@[simp]
theorem symbolCount_apply (n m : ℕ) :
    symbolCount n m = (2 ^ n + 2 * m - 1) / (2 * m) :=
  rfl

/-- For every modulation parameter `m ≥ 1` (`2 * m ≥ 2` bits per symbol), the symbol count
`L = ⌈2 ^ n / (2 * m)⌉` satisfies `L ≤ 2 ^ n`. -/
theorem symbolCount_le_two_pow (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    symbolCount n m ≤ 2 ^ n := by
  rw [symbolCount_apply, Nat.div_le_iff_le_mul_add_pred (by omega)]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hmul : 1 * 2 ^ n ≤ (2 * m) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Consequently, `⌈log₂ L⌉ ≤ n` for all `n` and `m ≥ 1`. -/
theorem clog_symbolCount_le (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Nat.clog 2 (symbolCount n m) ≤ n := by
  calc
    Nat.clog 2 (symbolCount n m) ≤ Nat.clog 2 (2 ^ n) :=
      Nat.clog_mono_right 2 (symbolCount_le_two_pow n hm)
    _ = n := Nat.clog_pow 2 n (by decide)

/-- Step 1 cycle count (`4` elementary operations: two multiplications, one addition, and one
square root) for parallel likelihood and NNE evaluation in Algorithm 2. -/
def grandStep1Cycles : ℕ :=
  4

/-- Step 2 cycle count `⌈log₂ L⌉` for parallel sorting (`pSort`) of `L` symbols in Algorithm 2. -/
def grandStep2Cycles (n m : ℕ) : ℕ :=
  Nat.clog 2 (symbolCount n m)

/-- Step 4 cycle count `2 * S` for generating and distributing `4 ^ S = 2 ^ (2 * S)` test error
patterns across `4 ^ S` parallel syndrome-checking circuits in Algorithm 2. -/
def grandStep4Cycles (S : ℕ) : ℕ :=
  2 * S

/-- Step 5 cycle count `pMultSteps H` for parallel syndrome computation in Algorithm 2. -/
def grandStep5Cycles {K N : ℕ} (H : Matrix (Fin K) (Fin N) (ZMod 2)) : ℕ :=
  pMultSteps H

/-- Total parallel clock cycles of Algorithm 2 (`MassParalGRAND`) for block length `N = 2 ^ n`,
`M = 2 ^ (2 * m)`-QAM, cut-off `S`, and parity-check matrix `H`. -/
def grandParallelCycles {K : ℕ} (n m S : ℕ) (H : Matrix (Fin K) (Fin (2 ^ n)) (ZMod 2)) : ℕ :=
  4 + Nat.clog 2 ((2 ^ n + 2 * m - 1) / (2 * m)) + 2 * S + pMultSteps H

theorem grandParallelCycles_def {K : ℕ} (n m S : ℕ)
    (H : Matrix (Fin K) (Fin (2 ^ n)) (ZMod 2)) :
    grandParallelCycles n m S H =
      4 + Nat.clog 2 ((2 ^ n + 2 * m - 1) / (2 * m)) + 2 * S + pMultSteps H :=
  rfl

@[simp]
theorem grandParallelCycles_apply {K : ℕ} (n m S : ℕ)
    (H : Matrix (Fin K) (Fin (2 ^ n)) (ZMod 2)) :
    grandParallelCycles n m S H =
      4 + Nat.clog 2 ((2 ^ n + 2 * m - 1) / (2 * m)) + 2 * S + pMultSteps H :=
  rfl

/-- Decomposition of `grandParallelCycles` into Steps 1, 2, 4, and 5 of Algorithm 2. -/
theorem grandParallelCycles_eq_steps {K : ℕ} (n m S : ℕ)
    (H : Matrix (Fin K) (Fin (2 ^ n)) (ZMod 2)) :
    grandParallelCycles n m S H =
      grandStep1Cycles + grandStep2Cycles n m + grandStep4Cycles S + grandStep5Cycles H :=
  rfl

/-- When every row of `H` has Hamming weight at most `2 ^ (n - 1)` (`n ≥ 1`), Algorithm 1
(`pMult`) finishes in at most `n` parallel steps. -/
theorem pMultSteps_le_of_rowWeight_le {K n : ℕ} (hn : 1 ≤ n)
    (H : Matrix (Fin K) (Fin (2 ^ n)) (ZMod 2))
    (hw : ∀ i : Fin K, rowWeight H i ≤ 2 ^ (n - 1)) :
    pMultSteps H ≤ n := by
  rw [pMultSteps_apply]
  have hsup : (Finset.sup Finset.univ fun i : Fin K ↦ Nat.clog 2 (rowWeight H i)) ≤ n - 1 := by
    refine Finset.sup_le fun i _ ↦ ?_
    calc
      Nat.clog 2 (rowWeight H i) ≤ Nat.clog 2 (2 ^ (n - 1)) :=
        Nat.clog_mono_right 2 (hw i)
      _ = n - 1 := Nat.clog_pow 2 (n - 1) (by decide)
  omega

/-- Unconditionally, for any binary matrix `H` of width `2 ^ n`, Algorithm 1 (`pMult`)
finishes in at most `n + 1` parallel steps. -/
theorem pMultSteps_le_succ {K n : ℕ} (H : Matrix (Fin K) (Fin (2 ^ n)) (ZMod 2)) :
    pMultSteps H ≤ n + 1 := by
  rw [pMultSteps_apply]
  have hsup : (Finset.sup Finset.univ fun i : Fin K ↦ Nat.clog 2 (rowWeight H i)) ≤ n := by
    refine Finset.sup_le fun i _ ↦ ?_
    calc
      Nat.clog 2 (rowWeight H i) ≤ Nat.clog 2 (2 ^ n) :=
        Nat.clog_mono_right 2 (rowWeight_le H i)
      _ = n := Nat.clog_pow 2 n (by decide)
  omega

/-- **Proposition 3.1** (`Prop:UpperParallelDecodingTime`): for block length `N = 2 ^ n`
(`n ≥ 1`), `M = 2 ^ (2 * m)`-QAM (`m ≥ 1`), cut-off `S`, and any parity-check matrix `H`
whose row weights are bounded by `2 ^ (n - 1)`, Algorithm 2 completes in at most
`2 * n + 2 * S + 4` parallel clock cycles. -/
theorem upper_parallel_decoding_time {K n m S : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (H : Matrix (Fin K) (Fin (2 ^ n)) (ZMod 2))
    (hw : ∀ i : Fin K, rowWeight H i ≤ 2 ^ (n - 1)) :
    grandParallelCycles n m S H ≤ 2 * n + 2 * S + 4 := by
  have hL : Nat.clog 2 ((2 ^ n + 2 * m - 1) / (2 * m)) ≤ n := clog_symbolCount_le n hm
  have hH : pMultSteps H ≤ n := pMultSteps_le_of_rowWeight_le hn H hw
  rw [grandParallelCycles_apply]
  omega

/-- Unconditional latency bound for Algorithm 2 over an arbitrary binary parity-check matrix
`H` of width `2 ^ n` (`m ≥ 1`): at most `2 * n + 2 * S + 5` clock cycles. -/
theorem upper_parallel_decoding_time_unconditional {K n m S : ℕ} (hm : 1 ≤ m)
    (H : Matrix (Fin K) (Fin (2 ^ n)) (ZMod 2)) :
    grandParallelCycles n m S H ≤ 2 * n + 2 * S + 5 := by
  have hL : Nat.clog 2 ((2 ^ n + 2 * m - 1) / (2 * m)) ≤ n := clog_symbolCount_le n hm
  have hH : pMultSteps H ≤ n + 1 := pMultSteps_le_succ H
  rw [grandParallelCycles_apply]
  omega

/-! ## Table II Cycle Counts and ASIC Gate-Count Identities -/

/-- Number of parallel `pMult` hardware instances `4 ^ S` for cut-off `S`. -/
def parallelInstances (S : ℕ) : ℕ :=
  4 ^ S

theorem parallelInstances_def (S : ℕ) :
    parallelInstances S = 4 ^ S :=
  rfl

@[simp]
theorem parallelInstances_apply (S : ℕ) :
    parallelInstances S = 4 ^ S :=
  rfl

/-- Total logical `AND` gates across `4 ^ S` parallel instances of a circuit using `W_H` `AND`
gates per instance. -/
def totalAsicAndGates (S W_H : ℕ) : ℕ :=
  parallelInstances S * W_H

theorem totalAsicAndGates_def (S W_H : ℕ) :
    totalAsicAndGates S W_H = parallelInstances S * W_H :=
  rfl

@[simp]
theorem totalAsicAndGates_apply (S W_H : ℕ) :
    totalAsicAndGates S W_H = parallelInstances S * W_H :=
  rfl

/-- Total logical `XOR` gates across `4 ^ S` parallel instances of a circuit using `X_H` `XOR`
gates per instance. -/
def totalAsicXorGates (S X_H : ℕ) : ℕ :=
  parallelInstances S * X_H

theorem totalAsicXorGates_def (S X_H : ℕ) :
    totalAsicXorGates S X_H = parallelInstances S * X_H :=
  rfl

@[simp]
theorem totalAsicXorGates_apply (S X_H : ℕ) :
    totalAsicXorGates S X_H = parallelInstances S * X_H :=
  rfl

/-- Verification of Table II's `pMult` execution cycle formula `1 + ⌈log₂ (max_i W_H(i))⌉ = n`
for all six 5G NR Polar code block lengths `N = 2 ^ n` (`n ∈ {5, 6, 7, 8, 9, 10}`). -/
theorem table1_pMult_cycles :
    1 + Nat.clog 2 16 = 5 ∧
      1 + Nat.clog 2 22 = 6 ∧
      1 + Nat.clog 2 44 = 7 ∧
      1 + Nat.clog 2 78 = 8 ∧
      1 + Nat.clog 2 158 = 9 ∧
      1 + Nat.clog 2 304 = 10 := by
  decide

/-- Verification of the Section III ASIC resource counts (`camera.tex:500`) at `n = 7`
(`N = 128`, `W_H = 984`, `247` `XOR`s per instance) and cut-off `S = 8`:
`4 ^ 8 = 2 ^ 16 = 65536` parallel instances, `64,487,424` `AND` gates, and `16,187,392` `XOR`
gates. -/
theorem asic_gate_counts_n7_S8 :
    parallelInstances 8 = 65536 ∧
      4 ^ 8 = 2 ^ 16 ∧
      totalAsicAndGates 8 984 = 64487424 ∧
      totalAsicXorGates 8 247 = 16187392 := by
  decide

end Papers.arxiv_2405_01808
