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
  unfold dpTableT
  refine Finset.sup_le fun j hj ↦ ?_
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
  unfold dpTableExt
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

end DPBound

end Papers.arxiv_2407_16588
