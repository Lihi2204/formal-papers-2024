module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyu Luo, Yi Zhou, Zhengren Wang, Mingyu
   Xiao, "A Faster Branching Algorithm for the Maximum $k$-Defective Clique Problem",
   arXiv:2407.16588, https://arxiv.org/abs/2407.16588. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2407_16588.UpperBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Dynamic Programming Bound (`DPBound`) for Relaxed `OPT`

This module formalizes Section 4.2.1 ("Dynamic Programming without Conflict Constraint") of
Chunyu Luo, Yi Zhou, Zhengren Wang, and Mingyu Xiao, *A Faster Branching Algorithm for the
Maximum $k$-Defective Clique Problem* (`arXiv:2407.16588`).

## Main definitions

- `dpRecurrence` and `dpRecurrenceLiteral`: the repaired dynamic programming recurrence using
  $t(i, r - r')$ and the literal recurrence printed in `main.tex:648` using $t(i - 1, r - r')$.
- `dpBottomUpTimed`: step-counted bottom-up DP implementation in `Cslib.Algorithms.Lean.TimeM ℕ`.
- `dpTableT`, `dpTableExt`, `dpBound`, `dpBoundLiteral`: the `DPBound` algorithm
  (`subsec:packcolor`, `main.tex:642-652`).

## Main results

- `sum_table_le_dpRecurrence`, `exists_split_eq_dpRecurrence`, `dpRecurrence_mono_table`,
  `dpRecurrence_le_sum_top`: exact characterization of `dpRecurrence`.
- `dpBottomUpTimed_correct` and `dpBottomUpTimed_time_le`: exactness and
  $O(\chi \cdot (r(P) + 1)^2)$ step bound of bottom-up DP (`main.tex:655-656`).
- `dpBound_eq_relaxedOpt` and `omegaK_le_dpBound`: `DPBound` solves the conflict-free
  relaxation of `OPT` exactly and upper-bounds $\omega_k(I)$.
- `literal_dpBound_counterexample`: 4-vertex connected counterexample showing the literal
  printed recurrence (`main.tex:648`) can return a value strictly below $\omega_k(I)$.
-/

public section

open scoped Finset
open Cslib.Algorithms.Lean

namespace Papers.arxiv_2407_16588

section DPRecurrence

/-- Repaired DP recurrence of `DPBound` (`main.tex:646-650`): for `m` color classes
(0-indexed `0, ..., m - 1`) and residual budget `r`, computes
$f(1, r) = t(0, r)$ and $f(i, r) = \max_{r' \le r} (f(i - 1, r') + t(i - 1, r - r'))$
(with `f(0, r) = 0`). -/
def dpRecurrence (t : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, r => t 0 r
  | m + 2, r =>
    (Finset.range (r + 1)).sup fun r' ↦ dpRecurrence t (m + 1) r' + t (m + 1) (r - r')

/-- Literal DP recurrence as printed in `main.tex:648`, where the second term indexes `t` at
`i - 1` instead of `i` (i.e. `t m (r - r')` instead of `t (m + 1) (r - r')`). -/
def dpRecurrenceLiteral (t : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, r => t 0 r
  | m + 2, r =>
    (Finset.range (r + 1)).sup fun r' ↦ dpRecurrenceLiteral t (m + 1) r' + t m (r - r')

/-- `dpRecurrence` is monotone in the budget `r` whenever every row `t i` is monotone. -/
theorem dpRecurrence_mono_budget {t : ℕ → ℕ → ℕ} (ht : ∀ i, Monotone (t i))
    (m : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    dpRecurrence t m r₁ ≤ dpRecurrence t m r₂ := by
  induction m generalizing r₁ r₂ with
  | zero => simp [dpRecurrence]
  | succ m ih =>
    cases m with
    | zero => exact ht 0 hr
    | succ m =>
      simp only [dpRecurrence]
      refine Finset.sup_le fun r' hr' ↦ ?_
      have hr'_le : r' ≤ r₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
      have hmem : r' ∈ Finset.range (r₂ + 1) := Finset.mem_range.mpr (by omega)
      have hstep : dpRecurrence t (m + 1) r' + t (m + 1) (r₁ - r') ≤
          dpRecurrence t (m + 1) r' + t (m + 1) (r₂ - r') :=
        Nat.add_le_add_left (ht (m + 1) (by omega)) _
      exact le_trans hstep
        (Finset.le_sup (f := fun x ↦ dpRecurrence t (m + 1) x + t (m + 1) (r₂ - x)) hmem)

/-- Pointwise monotonicity of `dpRecurrence` in the table `t`. -/
theorem dpRecurrence_mono_table {t₁ t₂ : ℕ → ℕ → ℕ} (m r : ℕ)
    (h : ∀ i < m, ∀ r' ≤ r, t₁ i r' ≤ t₂ i r') :
    dpRecurrence t₁ m r ≤ dpRecurrence t₂ m r := by
  induction m generalizing r with
  | zero => simp [dpRecurrence]
  | succ m ih =>
    cases m with
    | zero => exact h 0 (by omega) r le_rfl
    | succ m =>
      simp only [dpRecurrence]
      refine Finset.sup_le fun r' hr' ↦ ?_
      have hr'_le : r' ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')
      have h1 : dpRecurrence t₁ (m + 1) r' ≤ dpRecurrence t₂ (m + 1) r' :=
        ih r' (fun i hi r'' hr'' ↦ h i (by omega) r'' (le_trans hr'' hr'_le))
      have h2 : t₁ (m + 1) (r - r') ≤ t₂ (m + 1) (r - r') :=
        h (m + 1) (by omega) (r - r') (Nat.sub_le r r')
      exact le_trans (Nat.add_le_add h1 h2)
        (Finset.le_sup (f := fun x ↦ dpRecurrence t₂ (m + 1) x + t₂ (m + 1) (r - x)) hr')

/-- Optimality of `dpRecurrence`: for any budget allocation `b : Fin m → ℕ` with total budget
`∑ i, b i ≤ r`, the sum `∑ i, t i (b i)` is at most `dpRecurrence t m r`. -/
theorem sum_table_le_dpRecurrence {t : ℕ → ℕ → ℕ} (ht : ∀ i, Monotone (t i))
    (m r : ℕ) (b : Fin m → ℕ) (hb : ∑ i : Fin m, b i ≤ r) :
    ∑ i : Fin m, t i.val (b i) ≤ dpRecurrence t m r := by
  induction m generalizing r with
  | zero => simp [dpRecurrence]
  | succ m ih =>
    cases m with
    | zero =>
      rw [Fin.sum_univ_one] at hb ⊢
      exact ht 0 hb
    | succ m =>
      rw [Fin.sum_univ_castSucc] at hb ⊢
      let r' := ∑ i : Fin (m + 1), b i.castSucc
      have hr'_le : r' ≤ r := by omega
      have hlast : b (Fin.last (m + 1)) ≤ r - r' := by omega
      have hpre : ∑ i : Fin (m + 1), t i.val (b i.castSucc) ≤ dpRecurrence t (m + 1) r' :=
        ih r' (fun i ↦ b i.castSucc) le_rfl
      have hcur : t (m + 1) (b (Fin.last (m + 1))) ≤ t (m + 1) (r - r') :=
        ht (m + 1) hlast
      simp only [dpRecurrence]
      have hmem : r' ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
      exact le_trans (Nat.add_le_add hpre hcur)
        (Finset.le_sup (f := fun x ↦ dpRecurrence t (m + 1) x + t (m + 1) (r - x)) hmem)

/-- Attainment of `dpRecurrence`: there exists a budget split `b : Fin m → ℕ` with
`∑ i, b i ≤ r` achieving `∑ i, t i (b i) = dpRecurrence t m r`. -/
theorem exists_split_eq_dpRecurrence (t : ℕ → ℕ → ℕ) (m r : ℕ) :
    ∃ b : Fin m → ℕ, ∑ i : Fin m, b i ≤ r ∧ ∑ i : Fin m, t i.val (b i) = dpRecurrence t m r := by
  induction m generalizing r with
  | zero => exact ⟨Fin.elim0, by simp, by simp [dpRecurrence]⟩
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨fun _ ↦ r, by simp, ?_⟩
      simp [dpRecurrence]
    | succ m =>
      have hne : (Finset.range (r + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
      obtain ⟨r', hr'mem, hr'max⟩ := Finset.exists_mem_eq_sup (Finset.range (r + 1)) hne
        (fun x ↦ dpRecurrence t (m + 1) x + t (m + 1) (r - x))
      have hr'_le : r' ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr'mem)
      obtain ⟨b', hb'sum, hb'eq⟩ := ih r'
      refine ⟨Fin.snoc b' (r - r'), ?_, ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        omega
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
        rw [hb'eq]
        exact hr'max.symm

/-- `dpRecurrence t m r ≤ ∑ i : Fin m, t i r` whenever every row `t i` is monotone. -/
theorem dpRecurrence_le_sum_top {t : ℕ → ℕ → ℕ} (ht : ∀ i, Monotone (t i)) (m r : ℕ) :
    dpRecurrence t m r ≤ ∑ i : Fin m, t i.val r := by
  obtain ⟨b, hsum, heq⟩ := exists_split_eq_dpRecurrence t m r
  rw [← heq]
  refine Finset.sum_le_sum fun i _ ↦ ht i.val ?_
  exact le_trans (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (b j)) (Finset.mem_univ i)) hsum

/-- Inner loop of bottom-up DP computing `max_{r' ≤ j} (prev r' + row (r - r'))` in `TimeM ℕ`,
charging 1 step per candidate `r'`. -/
def dpMaxSplitTimed (prev row : ℕ → ℕ) (r : ℕ) : ℕ → TimeM ℕ ℕ
  | 0 => ⟨prev 0 + row r, 1⟩
  | j + 1 =>
    let acc := dpMaxSplitTimed prev row r j
    ⟨max acc.ret (prev (j + 1) + row (r - (j + 1))), acc.time + 1⟩

private lemma dpMaxSplitTimed_ret (prev row : ℕ → ℕ) (r j : ℕ) :
    (dpMaxSplitTimed prev row r j).ret =
      (Finset.range (j + 1)).sup fun r' ↦ prev r' + row (r - r') := by
  induction j with
  | zero => simp [dpMaxSplitTimed]
  | succ j ih =>
    simp only [dpMaxSplitTimed, Finset.range_add_one, Finset.sup_insert, ih, max_comm]

private lemma dpMaxSplitTimed_time (prev row : ℕ → ℕ) (r j : ℕ) :
    (dpMaxSplitTimed prev row r j).time = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [dpMaxSplitTimed, ih]

/-- Fill DP row `r ∈ {0, ..., maxR}` from previous row `prev` and class table `row`. -/
def dpFillRowTimed (prev row : ℕ → ℕ) : ℕ → TimeM ℕ (ℕ → ℕ)
  | 0 =>
    let c := dpMaxSplitTimed prev row 0 0
    ⟨fun r ↦ if r = 0 then c.ret else 0, c.time⟩
  | maxR + 1 =>
    let tbl := dpFillRowTimed prev row maxR
    let c := dpMaxSplitTimed prev row (maxR + 1) (maxR + 1)
    ⟨fun r ↦ if r = maxR + 1 then c.ret else tbl.ret r, tbl.time + c.time⟩

private lemma dpFillRowTimed_ret (prev row : ℕ → ℕ) (maxR : ℕ) {r : ℕ} (hr : r ≤ maxR) :
    (dpFillRowTimed prev row maxR).ret r =
      (Finset.range (r + 1)).sup fun r' ↦ prev r' + row (r - r') := by
  induction maxR with
  | zero =>
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simpa [dpFillRowTimed] using dpMaxSplitTimed_ret prev row 0 0
  | succ maxR ih =>
    simp only [dpFillRowTimed]
    split_ifs with h
    · subst h
      exact dpMaxSplitTimed_ret prev row (maxR + 1) (maxR + 1)
    · exact ih (by omega)

private lemma dpFillRowTimed_time_le (prev row : ℕ → ℕ) (maxR : ℕ) :
    (dpFillRowTimed prev row maxR).time ≤ (maxR + 1) ^ 2 := by
  induction maxR with
  | zero => simp [dpFillRowTimed, dpMaxSplitTimed_time]
  | succ maxR ih =>
    simp only [dpFillRowTimed, dpMaxSplitTimed_time]
    nlinarith

/-- Copy the base row `t 0 r` for `r ∈ {0, ..., maxR}` in `maxR + 1` steps. -/
def dpInitRowTimed (row : ℕ → ℕ) : ℕ → TimeM ℕ (ℕ → ℕ)
  | 0 => ⟨fun r ↦ if r = 0 then row 0 else 0, 1⟩
  | maxR + 1 =>
    let tbl := dpInitRowTimed row maxR
    ⟨fun r ↦ if r = maxR + 1 then row (maxR + 1) else tbl.ret r, tbl.time + 1⟩

private lemma dpInitRowTimed_ret (row : ℕ → ℕ) (maxR : ℕ) {r : ℕ} (hr : r ≤ maxR) :
    (dpInitRowTimed row maxR).ret r = row r := by
  induction maxR with
  | zero =>
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp [dpInitRowTimed]
  | succ maxR ih =>
    simp only [dpInitRowTimed]
    split_ifs with h
    · subst h; rfl
    · exact ih (by omega)

private lemma dpInitRowTimed_time (row : ℕ → ℕ) (maxR : ℕ) :
    (dpInitRowTimed row maxR).time = maxR + 1 := by
  induction maxR with
  | zero => rfl
  | succ maxR ih => simp only [dpInitRowTimed, ih]

/-- Bottom-up dynamic programming algorithm computing `f(m, r)` for all `r ∈ {0, ..., maxR}` in
`TimeM ℕ` (`main.tex:655-656`). -/
def dpBottomUpTimed (t : ℕ → ℕ → ℕ) (maxR : ℕ) : ℕ → TimeM ℕ (ℕ → ℕ)
  | 0 => ⟨fun _ ↦ 0, 0⟩
  | 1 => dpInitRowTimed (t 0) maxR
  | m + 2 =>
    let prev := dpBottomUpTimed t maxR (m + 1)
    let cur := dpFillRowTimed prev.ret (t (m + 1)) maxR
    ⟨cur.ret, prev.time + cur.time⟩

/-- Exactness of bottom-up DP: for every `r ≤ maxR`, `(dpBottomUpTimed t maxR m).ret r` equals
`dpRecurrence t m r`. -/
theorem dpBottomUpTimed_correct (t : ℕ → ℕ → ℕ) (maxR m : ℕ) {r : ℕ} (hr : r ≤ maxR) :
    (dpBottomUpTimed t maxR m).ret r = dpRecurrence t m r := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => exact dpInitRowTimed_ret (t 0) maxR hr
    | succ m =>
      simp only [dpBottomUpTimed, dpRecurrence]
      rw [dpFillRowTimed_ret _ _ maxR hr]
      refine Finset.sup_congr rfl fun r' hr' ↦ ?_
      have hr'_le : r' ≤ maxR := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr')) hr
      rw [ih hr'_le]

/-- Running-time upper bound for bottom-up DP (`main.tex:655-656`):
`(dpBottomUpTimed t maxR m).time ≤ m * (maxR + 1)^2` (i.e. $O(\chi \cdot r(P)^2)$). -/
theorem dpBottomUpTimed_time_le (t : ℕ → ℕ → ℕ) (maxR m : ℕ) :
    (dpBottomUpTimed t maxR m).time ≤ m * (maxR + 1) ^ 2 := by
  induction m with
  | zero => simp [dpBottomUpTimed]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [dpBottomUpTimed, dpInitRowTimed_time]
      nlinarith
    | succ m =>
      simp only [dpBottomUpTimed]
      have hfill := dpFillRowTimed_time_le (dpBottomUpTimed t maxR (m + 1)).ret (t (m + 1)) maxR
      nlinarith

end DPRecurrence

section DPBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Table entry $t(i, r)$ of Step 1 of `DPBound` (`main.tex:644`): largest
$j \in \{0, \dots, |\Pi_i|\}$ with $\binom{j}{2} + \sum_{l=1}^j w(v_i^l) \le r$. -/
def dpTableT (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ}
    (P : Finset V) (part : IndepPartition G P χ) (i : Fin χ) (r : ℕ) : ℕ :=
  ((Finset.range ((part.parts i).card + 1)).filter fun j ↦
    j.choose 2 + sortedPrefixSum (part.parts i) (vertexWeight G P) j ≤ r).sup id

/-- Lower bound characterization of `dpTableT`. -/
theorem le_dpTableT {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ}
    {P : Finset V} {part : IndepPartition G P χ} {i : Fin χ} {r j : ℕ}
    (hj : j ≤ (part.parts i).card)
    (hcost : j.choose 2 + sortedPrefixSum (part.parts i) (vertexWeight G P) j ≤ r) :
    j ≤ dpTableT G P part i r := by
  unfold dpTableT
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hcost⟩)

/-- `dpTableT G P part i r ≤ (part.parts i).card`. -/
theorem dpTableT_le_card (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ}
    (P : Finset V) (part : IndepPartition G P χ) (i : Fin χ) (r : ℕ) :
    dpTableT G P part i r ≤ (part.parts i).card := by
  refine Finset.sup_le (s := (Finset.range ((part.parts i).card + 1)).filter _) fun _ hj ↦ ?_
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)

/-- The index `dpTableT G P part i r` itself satisfies the packing-and-coloring budget `r`. -/
theorem dpTableT_cost_le (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ}
    (P : Finset V) (part : IndepPartition G P χ) (i : Fin χ) (r : ℕ) :
    (dpTableT G P part i r).choose 2 +
      sortedPrefixSum (part.parts i) (vertexWeight G P) (dpTableT G P part i r) ≤ r := by
  unfold dpTableT
  let F := (Finset.range ((part.parts i).card + 1)).filter fun j ↦
    j.choose 2 + sortedPrefixSum (part.parts i) (vertexWeight G P) j ≤ r
  have h0 : 0 ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩
  obtain ⟨j, hjF, hjeq⟩ := Finset.exists_mem_eq_sup F ⟨0, h0⟩ id
  have hjeq' : F.sup id = j := hjeq
  change (F.sup id).choose 2 +
    sortedPrefixSum (part.parts i) (vertexWeight G P) (F.sup id) ≤ r
  rw [hjeq']
  exact (Finset.mem_filter.mp hjF).2

/-- `dpTableT` is monotone in the budget `r`. -/
theorem dpTableT_mono (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ}
    (P : Finset V) (part : IndepPartition G P χ) (i : Fin χ) :
    Monotone (dpTableT G P part i) := by
  intro r₁ r₂ hr
  exact le_dpTableT (dpTableT_le_card G P part i r₁)
    (le_trans (dpTableT_cost_le G P part i r₁) hr)

/-- Any subset `S ⊆ part.parts i` whose packing-and-coloring cost is at most `r` has size at
most `dpTableT G P part i r`. -/
theorem card_le_dpTableT {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ}
    {P : Finset V} {part : IndepPartition G P χ} {i : Fin χ} {r : ℕ} {S : Finset V}
    (hsub : S ⊆ part.parts i)
    (hcost : S.card.choose 2 + ∑ u ∈ S, vertexWeight G P u ≤ r) :
    S.card ≤ dpTableT G P part i r :=
  le_dpTableT (Finset.card_le_card hsub)
    (le_trans (Nat.add_le_add_left (sortedPrefixSum_le_sum hsub (vertexWeight G P)) _) hcost)

/-- Existence of a subset `S ⊆ part.parts i` attaining `dpTableT G P part i r` within budget `r`.
-/
theorem exists_subset_card_eq_dpTableT (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ}
    (P : Finset V) (part : IndepPartition G P χ) (i : Fin χ) (r : ℕ) :
    ∃ S ⊆ part.parts i, S.card = dpTableT G P part i r ∧
      S.card.choose 2 + ∑ u ∈ S, vertexWeight G P u ≤ r := by
  obtain ⟨S, hSsub, hScard, hSsum⟩ := exists_subset_sum_eq_sortedPrefixSum (part.parts i)
    (vertexWeight G P) (dpTableT_le_card G P part i r)
  refine ⟨S, hSsub, hScard, ?_⟩
  rw [hScard, hSsum]
  exact dpTableT_cost_le G P part i r

/-- Extended table function `ℕ → ℕ → ℕ` for `dpTableT`, returning `0` out of range. -/
def dpTableExt (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ}
    (P : Finset V) (part : IndepPartition G P χ) (i r : ℕ) : ℕ :=
  if h : i < χ then dpTableT G P part ⟨i, h⟩ r else 0

/-- Evaluation of `dpTableExt` for in-bounds color indices. -/
theorem dpTableExt_of_lt (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ}
    (P : Finset V) (part : IndepPartition G P χ) {i : ℕ} (hi : i < χ) (r : ℕ) :
    dpTableExt G P part i r = dpTableT G P part ⟨i, hi⟩ r := by
  change (if h : i < χ then dpTableT G P part ⟨i, h⟩ r else 0) = dpTableT G P part ⟨i, hi⟩ r
  simp only [hi, ↓reduceDIte]

/-- Each row of `dpTableExt` is monotone in `r`. -/
theorem dpTableExt_mono (G : SimpleGraph V) [DecidableRel G.Adj] {χ : ℕ}
    (P : Finset V) (part : IndepPartition G P χ) (i : ℕ) :
    Monotone (dpTableExt G P part i) := by
  intro r₁ r₂ hr
  unfold dpTableExt
  split_ifs with h
  · exact dpTableT_mono G P part ⟨i, h⟩ hr
  · exact le_rfl

/-- Repaired `DPBound` (`subsec:packcolor`, `main.tex:642-652`): returns `0` when $r(P) < 0$ and
$|P| + f(\chi, r(P))$ otherwise. -/
def dpBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V) {χ : ℕ}
    (part : IndepPartition G P χ) : ℕ :=
  if 0 ≤ residualGap G k P then
    P.card + dpRecurrence (dpTableExt G P part) χ (residualGap G k P).toNat
  else 0

/-- Value formula for `dpBound` when $0 \le r(P)$. -/
theorem dpBound_eq_of_nonneg {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : Finset V}
    {χ : ℕ} {part : IndepPartition G P χ} (hgap : 0 ≤ residualGap G k P) :
    dpBound G k P part =
      P.card + dpRecurrence (dpTableExt G P part) χ (residualGap G k P).toNat := by
  unfold dpBound
  simp only [hgap, ↓reduceIte]

/-- `dpBound` equals `0` when $r(P) < 0$. -/
theorem dpBound_eq_zero_of_neg {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {P : Finset V}
    {χ : ℕ} {part : IndepPartition G P χ} (hneg : residualGap G k P < 0) :
    dpBound G k P part = 0 := by
  unfold dpBound
  have hnot : ¬ (0 ≤ residualGap G k P) := not_le.mpr hneg
  simp only [hnot, ↓reduceIte]

/-- Literal `DPBound` using the printed recurrence `dpRecurrenceLiteral` (`main.tex:648`). -/
def dpBoundLiteral (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V) {χ : ℕ}
    (part : IndepPartition G P χ) : ℕ :=
  if 0 ≤ residualGap G k P then
    P.card + dpRecurrenceLiteral (dpTableExt G P part) χ (residualGap G k P).toNat
  else 0

/-- `DPBound` solves the conflict-free relaxation of `OPT` exactly (`main.tex:639-652`):
`dpBound G k P part = optBound G k P part (fun _ _ ↦ False)`. -/
theorem dpBound_eq_relaxedOpt (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V)
    {χ : ℕ} (part : IndepPartition G P χ) :
    dpBound G k P part = optBound G k P part (fun _ _ ↦ False) := by
  by_cases hgap : 0 ≤ residualGap G k P
  · apply le_antisymm
    · rw [dpBound_eq_of_nonneg hgap]
      obtain ⟨b, hbsum, hbeq⟩ :=
        exists_split_eq_dpRecurrence (dpTableExt G P part) χ (residualGap G k P).toNat
      have hex : ∀ i : Fin χ, ∃ S ⊆ part.parts i, S.card = dpTableT G P part i (b i) ∧
          S.card.choose 2 + ∑ u ∈ S, vertexWeight G P u ≤ b i :=
        fun i ↦ exists_subset_card_eq_dpTableT G P part i (b i)
      let S : Fin χ → Finset V := fun i ↦ Classical.choose (hex i)
      have hSspec : ∀ i : Fin χ, S i ⊆ part.parts i ∧ (S i).card = dpTableT G P part i (b i) ∧
          (S i).card.choose 2 + ∑ u ∈ S i, vertexWeight G P u ≤ b i :=
        fun i ↦ Classical.choose_spec (hex i)
      have hSfeas : IsOptFeasible G k P part (fun _ _ ↦ False) S := by
        rw [isOptFeasible_iff]
        refine ⟨fun i ↦ (hSspec i).1, ?_, fun _ _ _ _ _ h ↦ False.elim h⟩
        have hsum_le : ∑ i : Fin χ, ((S i).card.choose 2 + ∑ u ∈ S i, vertexWeight G P u) ≤
            (residualGap G k P).toNat :=
          le_trans (Finset.sum_le_sum fun i _ ↦ (hSspec i).2.2) hbsum
        omega
      have hcard_eq : ∑ i : Fin χ, (S i).card =
          dpRecurrence (dpTableExt G P part) χ (residualGap G k P).toNat := by
        rw [← hbeq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(hSspec i).2.1, dpTableExt_of_lt G P part i.isLt]
      rw [← hcard_eq]
      exact hSfeas.obj_le_optBound
    · refine optBound_le_of_forall fun S hS ↦ ?_
      rw [dpBound_eq_of_nonneg hgap]
      rcases isOptFeasible_iff.mp hS with ⟨hsub, hcost, _⟩
      let b : Fin χ → ℕ := fun i ↦ (S i).card.choose 2 + ∑ u ∈ S i, vertexWeight G P u
      have hcost' : ((∑ i : Fin χ, b i : ℕ) : ℤ) ≤ residualGap G k P := hcost
      have hbsum : ∑ i : Fin χ, b i ≤ (residualGap G k P).toNat := by omega
      have hcard : ∑ i : Fin χ, (S i).card ≤ ∑ i : Fin χ, dpTableExt G P part i.val (b i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [dpTableExt_of_lt G P part i.isLt]
        exact card_le_dpTableT (hsub i) le_rfl
      exact Nat.add_le_add_left
        (le_trans hcard (sum_table_le_dpRecurrence (dpTableExt_mono G P part) χ _ b hbsum)) _
  · have hneg : residualGap G k P < 0 := lt_of_not_ge hgap
    rw [dpBound_eq_zero_of_neg hneg, optBound_eq_zero_of_neg hneg]

/-- Soundness of `DPBound`: $\omega_k(I) \le \mathrm{DPBound}$ unconditionally for every instance
$I = (G, P, R)$ and independent partition `part` (`main.tex:630, 639`). -/
theorem omegaK_le_dpBound (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P R : Finset V)
    {χ : ℕ} (part : IndepPartition G P χ) :
    omegaK G k P R ≤ dpBound G k P part := by
  rw [dpBound_eq_relaxedOpt]
  by_cases hpos : 0 < omegaK G k P R
  · exact optBound_valid_of_lt (R := R) (lb := 0) part (fun _ _ h ↦ False.elim h) hpos
  · omega

/-- Counterexample to the literal `DPBound` recurrence (`main.tex:648`): on the connected
4-vertex star graph centered at `2` with `k = 1`, `P = {0, 3}` (non-edge, so $r(P) = 0$),
`R = {1, 2}`, and independent partition $\Pi_0 = \{1\}, \Pi_1 = \{2\}$, we have
$\omega_1(I) = 3 = k + 2$ (non-trivial) and `dpBound = 3`, whereas the literal recurrence
returns `dpBoundLiteral = 2 < 3`. -/
theorem literal_dpBound_counterexample :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj)
      (P R : Finset (Fin 4)) (part : IndepPartition G P 2),
      G.Connected ∧ P.Nonempty ∧ Disjoint P R ∧
        omegaK G 1 P R = 3 ∧
        dpBoundLiteral G 1 P part = 2 ∧
        dpBound G 1 P part = 3 := by
  let adjB : Fin 4 → Fin 4 → Bool := fun i j ↦
    i != j && (i == 2 || j == 2)
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ adjB i j = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  let instDec : DecidableRel G.Adj := fun i j ↦
    inferInstanceAs (Decidable (adjB i j = true))
  let P : Finset (Fin 4) := {0, 3}
  let R : Finset (Fin 4) := {1, 2}
  let part : IndepPartition G P 2 :=
    { parts := ![({1} : Finset (Fin 4)), ({2} : Finset (Fin 4))]
      isIndep := by
        intro i
        fin_cases i <;>
        · intro u hu v hv huv hadj
          revert u v hu hv huv hadj
          decide
      pairwiseDisjoint := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      cover := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        revert v
        decide }
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv
      exact ⟨SimpleGraph.Walk.nil⟩
    · by_cases hadj : G.Adj u v
      · exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
      · have hu2 : G.Adj u 2 := by revert u v huv hadj; decide
        have h2v : G.Adj 2 v := by revert u v huv hadj; decide
        exact ⟨SimpleGraph.Walk.cons hu2 (SimpleGraph.Walk.cons h2v SimpleGraph.Walk.nil)⟩
  have hme_P : missingEdges G P = 1 := by
    have h2 := twice_missingEdges_eq_sum_nonNeighbors G P
    have hs : ∑ u ∈ P, #(P.filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 2 := by decide
    omega
  have hgap_P : residualGap G 1 P = 0 := by
    rw [residualGap_eq, hme_P]
    norm_num
  have hme_023 : missingEdges G ({0, 2, 3} : Finset (Fin 4)) = 1 := by
    have h2 := twice_missingEdges_eq_sum_nonNeighbors G ({0, 2, 3} : Finset (Fin 4))
    have hs : ∑ u ∈ ({0, 2, 3} : Finset (Fin 4)),
        #(({0, 2, 3} : Finset (Fin 4)).filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 2 := by decide
    omega
  have hme_all : missingEdges G Finset.univ = 3 := by
    have h2 := twice_missingEdges_eq_sum_nonNeighbors G Finset.univ
    have hs : ∑ u ∈ (Finset.univ : Finset (Fin 4)),
        #((Finset.univ : Finset (Fin 4)).filter fun v ↦ v ≠ u ∧ ¬ G.Adj u v) = 6 := by decide
    omega
  have homega : omegaK G 1 P R = 3 := by
    apply le_antisymm
    · refine omegaK_le_of_forall fun Q hQ ↦ ?_
      have hQcl : missingEdges G Q ≤ 1 := isKDefectiveClique_iff.mp (isFeasibleSolution_iff.mp hQ).1
      by_contra hgt
      push Not at hgt
      have hQuniv : Q = Finset.univ := Finset.eq_univ_of_card Q
        (le_antisymm (le_trans (Finset.card_le_univ Q) (by decide)) hgt)
      rw [hQuniv] at hQcl
      omega
    · have hfeas : IsFeasibleSolution G 1 P R ({0, 2, 3} : Finset (Fin 4)) := by
        rw [isFeasibleSolution_iff]
        refine ⟨?_, ?_, ?_⟩
        · rw [isKDefectiveClique_iff]
          omega
        · intro u hu
          rw [mem_maximalKDefectiveSet]
          revert u hu
          decide
        · intro u hu
          clear hu
          revert u
          decide
      exact le_trans (by decide) hfeas.card_le_omegaK
  have ht0 : dpTableT G P part 0 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    by_contra hpos
    push Not at hpos
    have hcost := dpTableT_cost_le G P part 0 0
    have hcard := dpTableT_le_card G P part 0 0
    have h1 : dpTableT G P part 0 0 = 1 := by
      have : (part.parts 0).card = 1 := by decide
      omega
    rw [h1] at hcost
    obtain ⟨S, hSsub, hScard, hSsum⟩ := exists_subset_sum_eq_sortedPrefixSum (part.parts 0)
      (vertexWeight G P) (by decide : 1 ≤ (part.parts 0).card)
    have hSeq : S = {1} := Finset.eq_of_subset_of_card_le hSsub (by
      have : ({1} : Finset (Fin 4)).card = 1 := by decide
      omega)
    have hw1 : vertexWeight G P 1 = 2 := by rw [vertexWeight_eq]; decide
    rw [hSeq, Finset.sum_singleton, hw1] at hSsum
    have hch1 : (1 : ℕ).choose 2 = 0 := by decide
    omega
  have ht1 : dpTableT G P part 1 0 = 1 := by
    apply le_antisymm
    · exact le_trans (dpTableT_le_card G P part 1 0) (by decide)
    · have hw2 : vertexWeight G P 2 = 0 := by rw [vertexWeight_eq]; decide
      have hle : ({2} : Finset (Fin 4)).card ≤ dpTableT G P part 1 0 :=
        card_le_dpTableT (by decide : ({2} : Finset (Fin 4)) ⊆ part.parts 1) (by
          simp [hw2])
      simpa using hle
  have hlit : dpBoundLiteral G 1 P part = 2 := by
    unfold dpBoundLiteral
    simp only [hgap_P, le_refl, ↓reduceIte, Int.toNat_zero]
    have hrec : dpRecurrenceLiteral (dpTableExt G P part) 2 0 = 0 := by
      simp only [dpRecurrenceLiteral, zero_add, Finset.range_one, Finset.sup_singleton,
        Nat.sub_self, dpTableExt_of_lt G P part (show 0 < 2 by omega)]
      exact by
        change dpTableT G P part 0 0 + dpTableT G P part 0 0 = 0
        omega
    rw [hrec]
    decide
  have hrep : dpBound G 1 P part = 3 := by
    rw [dpBound_eq_of_nonneg (by omega)]
    simp only [hgap_P, Int.toNat_zero]
    have hrec : dpRecurrence (dpTableExt G P part) 2 0 = 1 := by
      simp only [dpRecurrence, zero_add, Finset.range_one, Finset.sup_singleton,
        Nat.sub_self, dpTableExt_of_lt G P part (show 0 < 2 by omega),
        dpTableExt_of_lt G P part (show 1 < 2 by omega)]
      exact by
        change dpTableT G P part 0 0 + dpTableT G P part 1 0 = 1
        omega
    rw [hrec]
    decide
  exact ⟨G, instDec, P, R, part, hconn, by decide, by decide, homega, hlit, hrep⟩

section DPBoundFullTimed

/-- Step 1 counting pass: tally weights `w u ≤ maxR` across `L` in `L.length` steps. -/
def dpStep1CountBuckets {V : Type*} (w : V → ℕ) (maxR : ℕ) : List V → TimeM ℕ (ℕ → ℕ)
  | [] => ⟨fun _ ↦ 0, 0⟩
  | u :: us =>
    let res := dpStep1CountBuckets w maxR us
    ⟨fun b ↦ if w u ≤ maxR ∧ b = w u then res.ret b + 1 else res.ret b, res.time + 1⟩

private lemma dpStep1CountBuckets_time {V : Type*} (w : V → ℕ) (maxR : ℕ) (L : List V) :
    (dpStep1CountBuckets w maxR L).time = L.length := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [dpStep1CountBuckets, ih]

private lemma dpStep1CountBuckets_ret {V : Type*} (w : V → ℕ) (maxR : ℕ) (L : List V) (b : ℕ) :
    (dpStep1CountBuckets w maxR L).ret b =
      if b ≤ maxR then (L.map w).count b else 0 := by
  induction L with
  | nil => simp [dpStep1CountBuckets]
  | cons u us ih =>
    simp only [dpStep1CountBuckets, ih, List.map_cons, List.count_cons]
    split_ifs with h1 h2 h3 <;> simp_all [beq_iff_eq]

private lemma dpStep1CountBuckets_sum_le {V : Type*} (w : V → ℕ) (maxR : ℕ) (L : List V) :
    ∑ b ∈ Finset.range (maxR + 1), (dpStep1CountBuckets w maxR L).ret b ≤ L.length := by
  induction L with
  | nil => simp [dpStep1CountBuckets]
  | cons u us ih =>
    simp only [dpStep1CountBuckets, List.length_cons]
    by_cases hu : w u ≤ maxR
    · have hmem : w u ∈ Finset.range (maxR + 1) := Finset.mem_range.mpr (by omega)
      have hsum :
          ∑ b ∈ Finset.range (maxR + 1),
            (if w u ≤ maxR ∧ b = w u then (dpStep1CountBuckets w maxR us).ret b + 1
             else (dpStep1CountBuckets w maxR us).ret b) =
          (∑ b ∈ Finset.range (maxR + 1), (dpStep1CountBuckets w maxR us).ret b) + 1 := by
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
        simp only [hu, true_and, ↓reduceIte]
        have hrest :
            ∑ b ∈ (Finset.range (maxR + 1)).erase (w u),
              (if b = w u then (dpStep1CountBuckets w maxR us).ret b + 1
               else (dpStep1CountBuckets w maxR us).ret b) =
            ∑ b ∈ (Finset.range (maxR + 1)).erase (w u),
              (dpStep1CountBuckets w maxR us).ret b := by
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hne : b ≠ w u := (Finset.mem_erase.mp hb).1
          simp [hne]
        rw [hrest]
        omega
      rw [hsum]
      omega
    · have hsum :
          ∑ b ∈ Finset.range (maxR + 1),
            (if w u ≤ maxR ∧ b = w u then (dpStep1CountBuckets w maxR us).ret b + 1
             else (dpStep1CountBuckets w maxR us).ret b) =
          ∑ b ∈ Finset.range (maxR + 1), (dpStep1CountBuckets w maxR us).ret b := by
        refine Finset.sum_congr rfl fun b _ ↦ by simp [hu]
      rw [hsum]
      omega

/-- Step 1 bucket emission: emit weights `0..m` in non-decreasing order. -/
def dpStep1EmitBuckets (counts : ℕ → ℕ) : ℕ → TimeM ℕ (List ℕ)
  | 0 => ⟨List.replicate (counts 0) 0, 1 + counts 0⟩
  | m + 1 =>
    let prev := dpStep1EmitBuckets counts m
    ⟨prev.ret ++ List.replicate (counts (m + 1)) (m + 1), prev.time + 1 + counts (m + 1)⟩

private lemma dpStep1EmitBuckets_time (counts : ℕ → ℕ) (m : ℕ) :
    (dpStep1EmitBuckets counts m).time =
      (m + 1) + ∑ b ∈ Finset.range (m + 1), counts b := by
  induction m with
  | zero => simp [dpStep1EmitBuckets]
  | succ m ih =>
    simp only [dpStep1EmitBuckets, ih, Finset.sum_range_succ]
    omega

private lemma dpStep1EmitBuckets_mem_le (counts : ℕ → ℕ) (m : ℕ) :
    ∀ x ∈ (dpStep1EmitBuckets counts m).ret, x ≤ m := by
  induction m with
  | zero =>
    intro x hx
    simp only [dpStep1EmitBuckets, List.mem_replicate] at hx
    omega
  | succ m ih =>
    intro x hx
    simp only [dpStep1EmitBuckets, List.mem_append, List.mem_replicate] at hx
    rcases hx with h | ⟨_, rfl⟩
    · exact Nat.le_succ_of_le (ih x h)
    · exact le_rfl

private lemma dpStep1EmitBuckets_sorted (counts : ℕ → ℕ) (m : ℕ) :
    (dpStep1EmitBuckets counts m).ret.Pairwise (· ≤ ·) := by
  induction m with
  | zero =>
    simp [dpStep1EmitBuckets, List.pairwise_replicate]
  | succ m ih =>
    simp only [dpStep1EmitBuckets, List.pairwise_append]
    refine ⟨ih, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    intro x hx y hy
    have hxle := dpStep1EmitBuckets_mem_le counts m x hx
    have hyeq : y = m + 1 := (List.mem_replicate.mp hy).2
    omega

private lemma dpStep1EmitBuckets_count (counts : ℕ → ℕ) (m b : ℕ) :
    (dpStep1EmitBuckets counts m).ret.count b = if b ≤ m then counts b else 0 := by
  induction m with
  | zero =>
    simp only [dpStep1EmitBuckets, List.count_replicate]
    by_cases hb : b = 0
    · subst hb; simp
    · simp [hb, Ne.symm hb]
  | succ m ih =>
    simp only [dpStep1EmitBuckets, List.count_append, ih, List.count_replicate]
    by_cases hbm : b ≤ m
    · have hne : m + 1 ≠ b := by omega
      simp [hbm, Nat.le_succ_of_le hbm, hne]
    · by_cases hbeq : b = m + 1
      · subst hbeq
        simp [hbm]
      · have hnot : ¬ (b ≤ m + 1) := by omega
        simp [hbm, hnot, Ne.symm hbeq]

/-- Step 1 two-pointer monotonic scan computing `t(r) = max {j ≤ ws.length | j.choose 2 +
(ws.take j).sum ≤ r}` for all `r ∈ {0, ..., maxR}` in at most `maxR + 1 + ws.length` steps. -/
def dpStep1Scan (ws : List ℕ) (maxR : ℕ) (r j psum : ℕ) (tbl : ℕ → ℕ) :
    ℕ → TimeM ℕ (ℕ → ℕ)
  | 0 => ⟨tbl, 0⟩
  | fuel + 1 =>
    if _ : maxR < r then ⟨tbl, 0⟩
    else if hj : j < ws.length then
      if (j + 1).choose 2 + (psum + ws[j]) ≤ r then
        let res := dpStep1Scan ws maxR r (j + 1) (psum + ws[j]) tbl fuel
        ⟨res.ret, res.time + 1⟩
      else
        let tbl' : ℕ → ℕ := fun x ↦ if x = r then j else tbl x
        let res := dpStep1Scan ws maxR (r + 1) j psum tbl' fuel
        ⟨res.ret, res.time + 1⟩
    else
      let tbl' : ℕ → ℕ := fun x ↦ if x = r then j else tbl x
      let res := dpStep1Scan ws maxR (r + 1) j psum tbl' fuel
      ⟨res.ret, res.time + 1⟩

private lemma dpStep1Scan_time_le (ws : List ℕ) (maxR r j psum : ℕ) (tbl : ℕ → ℕ)
    (fuel : ℕ) :
    (dpStep1Scan ws maxR r j psum tbl fuel).time ≤ fuel := by
  induction fuel generalizing r j psum tbl with
  | zero => simp [dpStep1Scan]
  | succ fuel ih =>
    unfold dpStep1Scan
    split_ifs with h1 h2 h3
    · simp
    · exact Nat.succ_le_succ (ih _ _ _ _)
    · exact Nat.succ_le_succ (ih _ _ _ _)
    · exact Nat.succ_le_succ (ih _ _ _ _)

private lemma list_take_sum_mono (ws : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    (ws.take a).sum ≤ (ws.take b).sum := by
  induction ws generalizing a b with
  | nil => simp
  | cons x tl ih =>
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        simp only [List.take_succ_cons, List.sum_cons]
        exact Nat.add_le_add_left (ih (by omega)) x

private lemma list_take_sum_succ {ws : List ℕ} {j : ℕ} (hj : j < ws.length) :
    (ws.take (j + 1)).sum = (ws.take j).sum + ws[j] := by
  induction ws generalizing j with
  | nil => simp at hj
  | cons x tl ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
      rw [ih (by simpa using hj)]
      omega

private lemma choose_two_mono {a b : ℕ} (hab : a ≤ b) : a.choose 2 ≤ b.choose 2 := by
  rw [Nat.choose_two_right, Nat.choose_two_right]
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.sub_le_sub_right hab 1))

private lemma dpStep1Scan_spec (ws : List ℕ) (maxR : ℕ) :
    ∀ (fuel r j psum : ℕ) (tbl : ℕ → ℕ),
      (maxR + 1 - r) + (ws.length - j) ≤ fuel →
      j ≤ ws.length →
      psum = (ws.take j).sum →
      j.choose 2 + psum ≤ r →
      (∀ x < r, tbl x =
        ((Finset.range (ws.length + 1)).filter fun j' ↦
          j'.choose 2 + (ws.take j').sum ≤ x).sup id) →
      ∀ x ≤ maxR, (dpStep1Scan ws maxR r j psum tbl fuel).ret x =
        ((Finset.range (ws.length + 1)).filter fun j' ↦
          j'.choose 2 + (ws.take j').sum ≤ x).sup id := by
  intro fuel
  induction fuel with
  | zero =>
    intro r j psum tbl hfuel hj _ _ htbl x hx
    have hr : maxR < r := by omega
    unfold dpStep1Scan
    exact htbl x (lt_of_le_of_lt hx hr)
  | succ fuel ih =>
    intro r j psum tbl hfuel hj hpsum hcost htbl x hx
    unfold dpStep1Scan
    split_ifs with hrm hjl hstep
    · exact htbl x (lt_of_le_of_lt hx hrm)
    · have hpsum' : psum + ws[j] = (ws.take (j + 1)).sum := by
        rw [hpsum, list_take_sum_succ hjl]
      refine ih r (j + 1) (psum + ws[j]) tbl ?_ hjl hpsum' hstep htbl x hx
      omega
    · let tbl' : ℕ → ℕ := fun y ↦ if y = r then j else tbl y
      have htbl' : ∀ y < r + 1, tbl' y =
          ((Finset.range (ws.length + 1)).filter fun j' ↦
            j'.choose 2 + (ws.take j').sum ≤ y).sup id := by
        intro y hy
        by_cases hyr : y = r
        · subst hyr
          dsimp [tbl']
          simp only [ite_true]
          symm
          apply le_antisymm
          · refine Finset.sup_le fun j' hj' ↦ ?_
            rcases Finset.mem_filter.mp hj' with ⟨hj'_mem, hj'_cost⟩
            have hj'_le : j' ≤ ws.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'_mem)
            by_contra hgt
            push Not at hgt
            have h1 : (j + 1).choose 2 + (ws.take (j + 1)).sum ≤
                j'.choose 2 + (ws.take j').sum :=
              Nat.add_le_add (choose_two_mono hgt) (list_take_sum_mono ws hgt)
            rw [list_take_sum_succ hjl, ← hpsum] at h1
            omega
          · refine Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨?_, ?_⟩)
            · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
            · simpa [hpsum] using hcost
        · dsimp [tbl']
          simp only [hyr, ite_false]
          exact htbl y (by omega)
      refine ih (r + 1) j psum tbl' ?_ hj hpsum (Nat.le_succ_of_le hcost) htbl' x hx
      omega
    · let tbl' : ℕ → ℕ := fun y ↦ if y = r then j else tbl y
      have hjeq : j = ws.length := by omega
      have htbl' : ∀ y < r + 1, tbl' y =
          ((Finset.range (ws.length + 1)).filter fun j' ↦
            j'.choose 2 + (ws.take j').sum ≤ y).sup id := by
        intro y hy
        by_cases hyr : y = r
        · subst hyr
          dsimp [tbl']
          simp only [ite_true]
          symm
          apply le_antisymm
          · refine Finset.sup_le fun j' hj' ↦ ?_
            have hj'_le : j' ≤ ws.length :=
              Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj').1)
            change j' ≤ j
            omega
          · refine Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨?_, ?_⟩)
            · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
            · simpa [hpsum] using hcost
        · dsimp [tbl']
          simp only [hyr, ite_false]
          exact htbl y (by omega)
      refine ih (r + 1) j psum tbl' ?_ hj hpsum (Nat.le_succ_of_le hcost) htbl' x hx
      omega

/-- Step 1 row builder (`main.tex:644, 654`): builds `t(i, r)` for all `r ≤ maxR` via
counting-sort and two-pointer scan in at most `3 * S.card + 2 * (maxR + 1)` steps. -/
noncomputable def dpStep1RowTimed (S : Finset V) (w : V → ℕ) (maxR : ℕ) :
    TimeM ℕ (ℕ → ℕ) :=
  let L := S.toList
  let counts := dpStep1CountBuckets w maxR L
  let sorted := dpStep1EmitBuckets counts.ret maxR
  let scan := dpStep1Scan sorted.ret maxR 0 0 0 (fun _ ↦ 0) (maxR + 1 + sorted.ret.length)
  ⟨scan.ret, counts.time + sorted.time + scan.time⟩

omit [Fintype V] [DecidableEq V] in
private lemma dpStep1RowTimed_time_le (S : Finset V) (w : V → ℕ) (maxR : ℕ) :
    (dpStep1RowTimed S w maxR).time ≤ 3 * S.card + 2 * (maxR + 1) := by
  unfold dpStep1RowTimed
  dsimp only
  have hLlen : S.toList.length = S.card := Finset.length_toList S
  have h1 : (dpStep1CountBuckets w maxR S.toList).time = S.card := by
    rw [dpStep1CountBuckets_time, hLlen]
  have hsum : ∑ b ∈ Finset.range (maxR + 1), (dpStep1CountBuckets w maxR S.toList).ret b ≤
      S.card := by
    rw [← hLlen]
    exact dpStep1CountBuckets_sum_le w maxR S.toList
  have h2 : (dpStep1EmitBuckets (dpStep1CountBuckets w maxR S.toList).ret maxR).time ≤
      (maxR + 1) + S.card := by
    rw [dpStep1EmitBuckets_time]
    omega
  have hslen : (dpStep1EmitBuckets (dpStep1CountBuckets w maxR S.toList).ret maxR).ret.length ≤
      S.card := by
    have hsum_cnt :
        ∑ b ∈ Finset.range (maxR + 1),
          (dpStep1EmitBuckets (dpStep1CountBuckets w maxR S.toList).ret maxR).ret.count b =
        (dpStep1EmitBuckets (dpStep1CountBuckets w maxR S.toList).ret maxR).ret.length := by
      have hinj : ∀ x ∈ (dpStep1EmitBuckets (dpStep1CountBuckets w maxR S.toList).ret maxR).ret,
          x ∈ Finset.range (maxR + 1) := by
        intro x hx
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (dpStep1EmitBuckets_mem_le _ _ x hx))
      clear h1 h2
      set ws := (dpStep1EmitBuckets (dpStep1CountBuckets w maxR S.toList).ret maxR).ret
      have hcount_sum : ∀ (l : List ℕ) (s : Finset ℕ), (∀ x ∈ l, x ∈ s) →
          ∑ b ∈ s, l.count b = l.length := by
        intro l s hs
        induction l with
        | nil => simp
        | cons a tl ih =>
          have ha : a ∈ s := hs a List.mem_cons_self
          have htl : ∑ b ∈ s, tl.count b = tl.length :=
            ih fun x hx ↦ hs x (List.mem_cons_of_mem a hx)
          have hsplit : ∑ b ∈ s, (a :: tl).count b = (∑ b ∈ s, tl.count b) + 1 := by
            rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
            simp only [List.count_cons_self]
            have hrest : ∑ b ∈ s.erase a, (a :: tl).count b = ∑ b ∈ s.erase a, tl.count b := by
              refine Finset.sum_congr rfl fun b hb ↦ ?_
              have hne : b ≠ a := (Finset.mem_erase.mp hb).1
              simp [hne.symm]
            rw [hrest]
            omega
          rw [hsplit, htl, List.length_cons]
      exact hcount_sum ws (Finset.range (maxR + 1)) hinj
    have hle_sum :
        (dpStep1EmitBuckets (dpStep1CountBuckets w maxR S.toList).ret maxR).ret.length ≤
          ∑ b ∈ Finset.range (maxR + 1), (dpStep1CountBuckets w maxR S.toList).ret b := by
      rw [← hsum_cnt]
      refine Finset.sum_le_sum fun b hb ↦ ?_
      rw [dpStep1EmitBuckets_count]
      have hbm : b ≤ maxR := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      simp [hbm]
    exact le_trans hle_sum hsum
  have h3 :
      (dpStep1Scan (dpStep1EmitBuckets (dpStep1CountBuckets w maxR S.toList).ret maxR).ret
        maxR 0 0 0 (fun _ ↦ 0)
        (maxR + 1 +
          (dpStep1EmitBuckets (dpStep1CountBuckets w maxR S.toList).ret maxR).ret.length)).time ≤
        (maxR + 1) + S.card := by
    exact le_trans (dpStep1Scan_time_le _ _ _ _ _ _ _) (by omega)
  omega

omit [Fintype V] [DecidableEq V] in
private lemma dpStep1RowTimed_ret (S : Finset V) (w : V → ℕ) (maxR : ℕ) {r : ℕ}
    (hr : r ≤ maxR) :
    (dpStep1RowTimed S w maxR).ret r =
      ((Finset.range (S.card + 1)).filter fun j ↦
        j.choose 2 + sortedPrefixSum S w j ≤ r).sup id := by
  classical
  unfold dpStep1RowTimed
  dsimp only
  set ws := (dpStep1EmitBuckets (dpStep1CountBuckets w maxR S.toList).ret maxR).ret
  have hscan := dpStep1Scan_spec ws maxR (maxR + 1 + ws.length) 0 0 0 (fun _ ↦ 0)
    (by omega) (Nat.zero_le _) rfl (by simp) (fun _ hx ↦ by omega) r hr
  rw [hscan]
  let cmp : V → V → Bool := fun u v ↦ decide (w u ≤ w v)
  let L_S : List V := S.toList.mergeSort cmp
  have hL_perm : L_S.Perm S.toList := List.mergeSort_perm S.toList cmp
  have hL_nd : L_S.Nodup := hL_perm.nodup_iff.mpr (Finset.nodup_toList S)
  have hL_finset : L_S.toFinset = S := by
    ext x
    simp [L_S, hL_perm.mem_iff]
  have hL_pw : L_S.Pairwise (fun u v ↦ w u ≤ w v) := by
    have hpw : L_S.Pairwise (fun u v ↦ cmp u v = true) :=
      List.pairwise_mergeSort
        (fun a b c hab hbc ↦ by simp only [cmp, decide_eq_true_eq] at hab hbc ⊢; omega)
        (fun u v ↦ by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; omega) S.toList
    exact hpw.imp fun {u v} h ↦ by simpa [cmp] using h
  have hsps : ∀ j, sortedPrefixSum S w j = ((L_S.map w).take j).sum := fun j ↦ by
    simpa [hL_finset] using sortedPrefixSum_toFinset_eq_take_sum hL_nd hL_pw j
  let S_sorted : List ℕ := L_S.map w
  let rest : List ℕ := S_sorted.filter (fun x ↦ decide (maxR < x))
  have hmap_perm : List.Perm (S.toList.map w) S_sorted :=
    (hL_perm.symm).map w
  have hperm_full : (ws ++ rest).Perm S_sorted := by
    rw [List.perm_iff_count]
    intro b
    rw [List.count_append]
    have hws_cnt : ws.count b = if b ≤ maxR then (S.toList.map w).count b else 0 := by
      dsimp [ws]
      rw [dpStep1EmitBuckets_count, dpStep1CountBuckets_ret]
      split_ifs <;> simp
    have hrest_cnt : rest.count b = if maxR < b then S_sorted.count b else 0 := by
      have aux : ∀ l : List ℕ,
          (l.filter fun x ↦ decide (maxR < x)).count b =
            if maxR < b then l.count b else 0 := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons, List.count_cons]
          by_cases hx : maxR < x <;> by_cases hxb : x = b <;> by_cases hb : maxR < b <;>
            simp [hx, hxb, hb, ih]
      exact aux S_sorted
    rw [hws_cnt, hrest_cnt, hmap_perm.count_eq]
    by_cases hb : b ≤ maxR
    · have hnot : ¬ (maxR < b) := by omega
      simp [hb, hnot]
    · have hgt : maxR < b := by omega
      simp [hb, hgt]
  have hS_sorted : S_sorted.Pairwise (· ≤ ·) := by
    dsimp [S_sorted]
    rw [List.pairwise_map]
    exact hL_pw
  have hfull_sorted : (ws ++ rest).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨dpStep1EmitBuckets_sorted _ _, hS_sorted.filter _, ?_⟩
    intro x hx y hy
    have hxle := dpStep1EmitBuckets_mem_le _ _ x hx
    have hylt : maxR < y := by
      have := (List.mem_filter.mp hy).2
      simpa using this
    omega
  have heq_list : ws ++ rest = S_sorted :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2) hfull_sorted hS_sorted
      hperm_full
  have hlenS : S_sorted.length = S.card := by
    dsimp [S_sorted]
    rw [List.length_map, hL_perm.length_eq, Finset.length_toList]
  have hwslen : ws.length ≤ S.card := by
    rw [← hlenS, ← heq_list, List.length_append]
    exact Nat.le_add_right _ _
  have htake_eq : ∀ j ≤ ws.length, (ws.take j).sum = sortedPrefixSum S w j := by
    intro j hj
    rw [hsps j]
    change (ws.take j).sum = (S_sorted.take j).sum
    rw [← heq_list, List.take_append_of_le_length hj]
  have hlarge_gt : ∀ j, ws.length < j → j ≤ S.card → r < j.choose 2 + sortedPrefixSum S w j := by
    intro j hjgt hjle
    have hrest_ne : 0 < rest.length := by
      rw [← hlenS, ← heq_list, List.length_append] at hjle
      omega
    have hmem0 : rest[0]'hrest_ne ∈ rest := List.getElem_mem hrest_ne
    have h0gt : maxR < rest[0]'hrest_ne := by
      have := (List.mem_filter.mp hmem0).2
      simpa using this
    have htake1 : (S_sorted.take (ws.length + 1)).sum =
        (ws.take ws.length).sum + rest[0]'hrest_ne := by
      rw [← heq_list, List.take_append]
      have hsub : ws.length + 1 - ws.length = 1 := by omega
      rw [hsub]
      have htake_rest : (rest.take 1).sum = rest[0]'hrest_ne := by
        obtain ⟨r0, rtl, hrc⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hrest_ne)
        simp [hrc]
      rw [List.sum_append, List.take_of_length_le (by omega), List.take_of_length_le le_rfl,
        htake_rest]
    have hmono : (S_sorted.take (ws.length + 1)).sum ≤ (S_sorted.take j).sum :=
      list_take_sum_mono S_sorted hjgt
    have hsum_gt : r < sortedPrefixSum S w j := by
      rw [hsps j]
      change r < (S_sorted.take j).sum
      omega
    omega
  apply le_antisymm
  · refine Finset.sup_le fun j hj ↦ ?_
    rcases Finset.mem_filter.mp hj with ⟨hj_mem, hj_cost⟩
    have hj_le : j ≤ ws.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    refine Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hj_le hwslen))
    · rwa [← htake_eq j hj_le]
  · refine Finset.sup_le fun j hj ↦ ?_
    rcases Finset.mem_filter.mp hj with ⟨hj_mem, hj_cost⟩
    have hj_le : j ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    have hj_ws : j ≤ ws.length := by
      by_contra hgt
      push Not at hgt
      have hbad := hlarge_gt j hgt hj_le
      omega
    refine Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨?_, ?_⟩)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj_ws)
    · rwa [htake_eq j hj_ws]

/-- Step 1 across all `χ` color classes (`main.tex:644, 654-656`): builds the complete `t(i, r)`
table in time `≤ 3 * |V \ P| + 2 * χ * (maxR + 1)`. -/
noncomputable def dpStep1Timed
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) {χ : ℕ}
    (part : IndepPartition G P χ) (maxR : ℕ) : TimeM ℕ (ℕ → ℕ → ℕ) :=
  (List.finRange χ).foldl
    (fun acc i ↦
      let row := dpStep1RowTimed (part.parts i) (vertexWeight G P) maxR
      ⟨fun j r ↦ if j = i.val then row.ret r else acc.ret j r, acc.time + row.time⟩)
    ⟨fun _ _ ↦ 0, 0⟩

private lemma foldl_dpStep1Timed_spec
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) {χ : ℕ}
    (part : IndepPartition G P χ) (maxR : ℕ) (L : List (Fin χ)) (hnd : L.Nodup)
    (init : TimeM ℕ (ℕ → ℕ → ℕ)) :
    let res := L.foldl
      (fun acc i ↦
        let row := dpStep1RowTimed (part.parts i) (vertexWeight G P) maxR
        ⟨fun j r ↦ if j = i.val then row.ret r else acc.ret j r, acc.time + row.time⟩)
      init
    res.time = init.time + (L.map fun i ↦ (dpStep1RowTimed (part.parts i)
        (vertexWeight G P) maxR).time).sum ∧
      (∀ i ∈ L, ∀ r ≤ maxR, res.ret i.val r = dpTableT G P part i r) ∧
      (∀ j : ℕ, (∀ i ∈ L, i.val ≠ j) → ∀ r : ℕ, res.ret j r = init.ret j r) := by
  induction L generalizing init with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    dsimp only [List.foldl_cons]
    let row := dpStep1RowTimed (part.parts a) (vertexWeight G P) maxR
    let init' : TimeM ℕ (ℕ → ℕ → ℕ) :=
      ⟨fun j r ↦ if j = a.val then row.ret r else init.ret j r, init.time + row.time⟩
    obtain ⟨htime, hmem, hother⟩ := ih hnd.2 init'
    refine ⟨?_, ?_, ?_⟩
    · rw [htime]
      simp only [List.map_cons, List.sum_cons, init', row]
      omega
    · intro i hi r hr
      rcases List.mem_cons.mp hi with rfl | hitl
      · have hnot : ∀ b ∈ tl, b.val ≠ i.val := fun b hb hveq ↦
          hnd.1 (Fin.ext hveq ▸ hb)
        rw [hother i.val hnot r]
        simp only [init', ↓reduceIte, row]
        exact dpStep1RowTimed_ret (part.parts i) (vertexWeight G P) maxR hr
      · exact hmem i hitl r hr
    · intro j hj r
      have hj_tl : ∀ i ∈ tl, i.val ≠ j := fun i hi ↦ hj i (List.mem_cons_of_mem a hi)
      have hja : a.val ≠ j := hj a List.mem_cons_self
      rw [hother j hj_tl r]
      simp [init', hja.symm]

private lemma dpStep1Timed_time_le
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) {χ : ℕ}
    (part : IndepPartition G P χ) (maxR : ℕ) :
    (dpStep1Timed G P part maxR).time ≤
      3 * (Finset.univ \ P).card + 2 * χ * (maxR + 1) := by
  unfold dpStep1Timed
  have hspec := foldl_dpStep1Timed_spec G P part maxR (List.finRange χ) (List.nodup_finRange χ)
    ⟨fun _ _ ↦ 0, 0⟩
  dsimp only at hspec
  rw [hspec.1, zero_add]
  have hsum_le :
      ((List.finRange χ).map fun i ↦
        (dpStep1RowTimed (part.parts i) (vertexWeight G P) maxR).time).sum ≤
      ((List.finRange χ).map fun i ↦ 3 * (part.parts i).card + 2 * (maxR + 1)).sum := by
    refine List.Forall₂.sum_le_sum ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_iff_get.mpr ⟨rfl, fun idx _ _ ↦
      dpStep1RowTimed_time_le (part.parts ((List.finRange χ).get ⟨idx, _⟩))
        (vertexWeight G P) maxR⟩
  have hsum_eq :
      ((List.finRange χ).map fun i ↦ 3 * (part.parts i).card + 2 * (maxR + 1)).sum =
      ∑ i : Fin χ, (3 * (part.parts i).card + 2 * (maxR + 1)) := by
    rw [← Fin.sum_univ_def]
  have hbi : ∑ i : Fin χ, (part.parts i).card = (Finset.univ \ P).card := by
    rw [← part.cover]
    symm
    exact Finset.card_biUnion fun i _ j _ hij ↦ part.pairwiseDisjoint hij
  have hsum_fin :
      ∑ i : Fin χ, (3 * (part.parts i).card + 2 * (maxR + 1)) =
      3 * (Finset.univ \ P).card + 2 * χ * (maxR + 1) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbi, Finset.sum_const, Finset.card_fin]
    ring
  omega

private lemma dpStep1Timed_ret
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) {χ : ℕ}
    (part : IndepPartition G P χ) (maxR : ℕ) {i r : ℕ} (hi : i < χ) (hr : r ≤ maxR) :
    (dpStep1Timed G P part maxR).ret i r = dpTableExt G P part i r := by
  unfold dpStep1Timed
  have hspec := foldl_dpStep1Timed_spec G P part maxR (List.finRange χ) (List.nodup_finRange χ)
    ⟨fun _ _ ↦ 0, 0⟩
  dsimp only at hspec
  have hmem : (⟨i, hi⟩ : Fin χ) ∈ List.finRange χ := List.mem_finRange _
  rw [hspec.2.1 ⟨i, hi⟩ hmem r hr, dpTableExt_of_lt G P part hi r]

/-- Full `DPBound` algorithm (`subsec:packcolor`, `main.tex:642-656`) in `TimeM ℕ`, explicitly
timing Step 1's $O(|V \setminus P|)$ counting-sort and two-pointer table construction together with
Step 2's $O(\chi \cdot r(P)^2)$ bottom-up DP and Step 3's addition. -/
noncomputable def dpBoundTimed
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V) {χ : ℕ}
    (part : IndepPartition G P χ) : TimeM ℕ ℕ :=
  if 0 ≤ residualGap G k P then
    let maxR := (residualGap G k P).toNat
    let step1 := dpStep1Timed G P part maxR
    let step2 := dpBottomUpTimed step1.ret maxR χ
    ⟨P.card + step2.ret maxR, step1.time + step2.time + 1⟩
  else
    ⟨0, 1⟩

private lemma dpRecurrence_congr_table {t₁ t₂ : ℕ → ℕ → ℕ} (m r : ℕ)
    (h : ∀ i < m, ∀ r' ≤ r, t₁ i r' = t₂ i r') :
    dpRecurrence t₁ m r = dpRecurrence t₂ m r := by
  exact le_antisymm
    (dpRecurrence_mono_table m r fun i hi r' hr' ↦ le_of_eq (h i hi r' hr'))
    (dpRecurrence_mono_table m r fun i hi r' hr' ↦ le_of_eq (h i hi r' hr').symm)

/-- Exactness of `dpBoundTimed`: returns the exact value of `dpBound G k P part`. -/
theorem dpBoundTimed_correct
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V) {χ : ℕ}
    (part : IndepPartition G P χ) :
    (dpBoundTimed G k P part).ret = dpBound G k P part := by
  unfold dpBoundTimed dpBound
  split_ifs with hgap
  · dsimp only
    congr 1
    rw [dpBottomUpTimed_correct _ _ χ le_rfl]
    exact dpRecurrence_congr_table χ (residualGap G k P).toNat fun i hi r' hr' ↦
      dpStep1Timed_ret G P part (residualGap G k P).toNat hi hr'
  · rfl

/-- Running-time upper bound for `dpBoundTimed` (`main.tex:654-656`):
`3 * |V \ P| + 3 * χ * (r(P) + 1)^2 + 1`, i.e., $O(|V \setminus P| + \chi \cdot r(P)^2)$
covering both Step 1 preprocessing and Step 2 bottom-up DP. -/
theorem dpBoundTimed_time_le
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (P : Finset V) {χ : ℕ}
    (part : IndepPartition G P χ) :
    (dpBoundTimed G k P part).time ≤
      3 * (Finset.univ \ P).card + 3 * χ * ((residualGap G k P).toNat + 1) ^ 2 + 1 := by
  unfold dpBoundTimed
  split_ifs with hgap
  · dsimp only
    set maxR := (residualGap G k P).toNat
    have h1 := dpStep1Timed_time_le G P part maxR
    have h2 := dpBottomUpTimed_time_le (dpStep1Timed G P part maxR).ret maxR χ
    have hlin : 2 * χ * (maxR + 1) ≤ 2 * χ * (maxR + 1) ^ 2 := by
      have hsq : maxR + 1 ≤ (maxR + 1) ^ 2 := Nat.le_self_pow (by omega) _
      exact Nat.mul_le_mul_left (2 * χ) hsq
    have hcombine : 2 * χ * (maxR + 1) + χ * (maxR + 1) ^ 2 ≤ 3 * χ * (maxR + 1) ^ 2 := by
      linarith
    omega
  · simp only [Nat.le_add_left]

end DPBoundFullTimed

end DPBound

end Papers.arxiv_2407_16588
