module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Calinescu, Gruia Calinescu, Sami
   Davies, Samir Khuller, Shirley Zhang, "Online Flexible Busy Time Scheduling on Heterogeneous
   Machines", arXiv:2402.11109, https://arxiv.org/abs/2402.11109. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2402_11109.Agreeable
public import Papers.arxiv_2402_11109.BraunHeap
public import Papers.arxiv_2402_11109.Defs
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# `O(n K + n log n)` Event-Driven Implementation of Algorithm 1 (Theorem `thm: agreeable`)

This module formalizes the `O(n K + n log n)` runtime analysis of Algorithm 1 (`algo:greedy`)
from Section 2.1 (`sec: agreeable-proof`) of *Online Flexible Busy Time Scheduling on
Heterogeneous Machines* (`arXiv:2402.11109`):

- `computeDPTable`: computes the dynamic-programming table `dp[0..n]` in `n * K + 1` ticks.
- `packFromTable`: extracts optimal batches from the precomputed table in `O(|W|)` ticks.
- `greedyTimed`: event-driven `TimeM ℕ` realization using `Cslib.Algorithms.Lean.TimeM.mergeSort`
  and `BraunHeap`.
- `greedyTimed_spec`, `theorem_agreeable`: proves `greedyTimed` outputs a valid schedule of exact
  cost equal to `greedyOnlineAlg` (hence `≤ 2 * optCost` on agreeable instances) in
  `O(n K + n log n)` time.
-/

public section

namespace Papers.arxiv_2402_11109

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM
open scoped List

/-! ### Timed Dynamic Programming Table (`O(n K)`) -/

/-- Timed search over machine types `0, ..., idx` for DP cell `m`, ticking `1` per type. -/
private noncomputable def dpBestTypeTimed (M : MachineSpec) (tbl : Array (ℝ × Fin M.numTypes))
    (m : ℕ) : (idx : ℕ) → idx < M.numTypes → TimeM ℕ (ℝ × Fin M.numTypes)
  | 0, h0 => do
    ✓
    let k : Fin M.numTypes := ⟨0, h0⟩
    let prev := (tbl.getD (m - M.capacity k) (0, M.typeZero)).1
    return (prev + M.cost k, k)
  | idx + 1, hlt => do
    ✓
    let (bestC, bestK) ← dpBestTypeTimed M tbl m idx (Nat.lt_of_succ_lt hlt)
    let k : Fin M.numTypes := ⟨idx + 1, hlt⟩
    let prev := (tbl.getD (m - M.capacity k) (0, M.typeZero)).1
    let c := prev + M.cost k
    if c < bestC then return (c, k) else return (bestC, bestK)

private theorem dpBestTypeTimed_spec (M : MachineSpec) (tbl : Array (ℝ × Fin M.numTypes))
    (m : ℕ) (htbl : tbl.size = m)
    (hmatch : ∀ r (hr : r < m), (tbl[r]'(by omega)).1 = optCapCost M r) :
    ∀ (idx : ℕ) (hlt : idx < M.numTypes),
      (dpBestTypeTimed M tbl m idx hlt).ret.1 =
        (if m - M.capacity (dpBestTypeTimed M tbl m idx hlt).ret.2 < m then
          optCapCost M (m - M.capacity (dpBestTypeTimed M tbl m idx hlt).ret.2) else 0) +
          M.cost (dpBestTypeTimed M tbl m idx hlt).ret.2 ∧
      (∀ (k : Fin M.numTypes), k.val ≤ idx →
        (dpBestTypeTimed M tbl m idx hlt).ret.1 ≤
          (if m - M.capacity k < m then optCapCost M (m - M.capacity k) else 0) + M.cost k) ∧
      (dpBestTypeTimed M tbl m idx hlt).time = idx + 1
  | 0, h0 => by
    have hprev : (tbl.getD (m - M.capacity ⟨0, h0⟩) (0, M.typeZero)).1 =
        (if m - M.capacity ⟨0, h0⟩ < m then optCapCost M (m - M.capacity ⟨0, h0⟩) else 0) := by
      by_cases hlt : m - M.capacity ⟨0, h0⟩ < m
      · have hlt' : m - M.capacity ⟨0, h0⟩ < tbl.size := by omega
        simp only [Array.getD, hlt', ↓reduceDIte, hlt, ↓reduceIte]
        exact hmatch _ hlt
      · have hlt' : ¬ m - M.capacity ⟨0, h0⟩ < tbl.size := by omega
        simp [Array.getD, hlt', hlt]
    simp only [dpBestTypeTimed, ret_bind, ret_pure, time_bind, time_tick, time_pure, add_zero,
      hprev]
    refine ⟨trivial, ?_, trivial⟩
    intro k hk
    have hk0 : k = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_le_zero hk)
    subst hk0
    exact le_rfl
  | idx + 1, hlt => by
    obtain ⟨ih_eq, ih_le, ih_time⟩ :=
      dpBestTypeTimed_spec M tbl m htbl hmatch idx (Nat.lt_of_succ_lt hlt)
    have hprev : (tbl.getD (m - M.capacity ⟨idx + 1, hlt⟩) (0, M.typeZero)).1 =
        (if m - M.capacity ⟨idx + 1, hlt⟩ < m then
          optCapCost M (m - M.capacity ⟨idx + 1, hlt⟩) else 0) := by
      by_cases hltm : m - M.capacity ⟨idx + 1, hlt⟩ < m
      · have hlt' : m - M.capacity ⟨idx + 1, hlt⟩ < tbl.size := by omega
        simp only [Array.getD, hlt', ↓reduceDIte, hltm, ↓reduceIte]
        exact hmatch _ hltm
      · have hlt' : ¬ m - M.capacity ⟨idx + 1, hlt⟩ < tbl.size := by omega
        simp [Array.getD, hlt', hltm]
    let k_cur : Fin M.numTypes := ⟨idx + 1, hlt⟩
    let prev_val := (tbl.getD (m - M.capacity k_cur) (0, M.typeZero)).1
    let c_cur := prev_val + M.cost k_cur
    let best := (dpBestTypeTimed M tbl m idx (Nat.lt_of_succ_lt hlt)).ret
    have hret_eq : (dpBestTypeTimed M tbl m (idx + 1) hlt).ret =
        if c_cur < best.1 then (c_cur, k_cur) else best := by
      simp only [dpBestTypeTimed, ret_bind]
      split_ifs <;> rfl
    have htime_eq : (dpBestTypeTimed M tbl m (idx + 1) hlt).time = idx + 2 := by
      simp only [dpBestTypeTimed, time_bind, time_tick, ih_time]
      split_ifs <;> simp <;> omega
    rw [hret_eq, htime_eq]
    by_cases hltc : c_cur < best.1
    · simp only [hltc, ↓reduceIte]
      refine ⟨?_, ?_, trivial⟩
      · simpa only [c_cur, prev_val, k_cur] using congrArg (· + M.cost k_cur) hprev
      · intro k hk
        rcases Nat.eq_or_lt_of_le hk with hkeq | hklt
        · have hk' : k = k_cur := Fin.ext hkeq
          subst hk'
          have : c_cur = (if m - M.capacity k_cur < m then
              optCapCost M (m - M.capacity k_cur) else 0) + M.cost k_cur := by
            simpa only [c_cur, prev_val, k_cur] using congrArg (· + M.cost k_cur) hprev
          exact le_of_eq this
        · exact le_trans (le_of_lt hltc) (ih_le k (Nat.lt_succ_iff.mp hklt))
    · simp only [hltc, ↓reduceIte]
      refine ⟨ih_eq, ?_, trivial⟩
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with hkeq | hklt
      · have hk' : k = k_cur := Fin.ext hkeq
        subst hk'
        have hc : c_cur = (if m - M.capacity k_cur < m then
            optCapCost M (m - M.capacity k_cur) else 0) + M.cost k_cur := by
          simpa only [c_cur, prev_val, k_cur] using congrArg (· + M.cost k_cur) hprev
        rw [← hc]
        exact le_of_not_gt hltc
      · exact ih_le k (Nat.lt_succ_iff.mp hklt)

/-- Precompute the DP table `dp[0..n]` in `TimeM ℕ`, taking `n * K + 1` ticks. -/
noncomputable def computeDPTable (M : MachineSpec) : ℕ → TimeM ℕ (Array (ℝ × Fin M.numTypes))
  | 0 => do ✓ return #[(0, M.typeZero)]
  | n + 1 => do
    let tbl ← computeDPTable M n
    let cell ← dpBestTypeTimed M tbl (n + 1) (M.numTypes - 1)
      (Nat.sub_lt M.numTypes_pos Nat.one_pos)
    return tbl.push cell

/-- Size of the table produced by `computeDPTable`. -/
theorem computeDPTable_size (M : MachineSpec) :
    ∀ n, (computeDPTable M n).ret.size = n + 1
  | 0 => by simp [computeDPTable]
  | n + 1 => by simp [computeDPTable, Array.size_push, computeDPTable_size M n]

/-- Correctness and `O(n K)` runtime of `computeDPTable`: entry `r` stores `optCapCost M r`
and an optimal first machine type achieving the Bellman equation. -/
theorem computeDPTable_spec (M : MachineSpec) :
    ∀ n,
      (∀ r (hr : r ≤ n),
        ((computeDPTable M n).ret[r]'(by rw [computeDPTable_size]; omega)).1 = optCapCost M r ∧
        (0 < r →
          optCapCost M r =
            optCapCost M (r - M.capacity ((computeDPTable M n).ret[r]'(by
              rw [computeDPTable_size]; omega)).2) +
              M.cost ((computeDPTable M n).ret[r]'(by rw [computeDPTable_size]; omega)).2)) ∧
      (computeDPTable M n).time = n * M.numTypes + 1 := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, by simp [computeDPTable]⟩
    intro r hr
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    exact ⟨by simp [computeDPTable], fun h ↦ absurd h (by omega)⟩
  | succ n ih =>
    obtain ⟨hmatch, htime⟩ := ih
    set tbl := (computeDPTable M n).ret
    have hsz : tbl.size = n + 1 := computeDPTable_size M n
    have hcell := dpBestTypeTimed_spec M tbl (n + 1) hsz
      (fun r hr ↦ (hmatch r (Nat.lt_succ_iff.mp hr)).1)
      (M.numTypes - 1) (Nat.sub_lt M.numTypes_pos Nat.one_pos)
    set cell := (dpBestTypeTimed M tbl (n + 1) (M.numTypes - 1)
      (Nat.sub_lt M.numTypes_pos Nat.one_pos)).ret
    have hcell_lt : n + 1 - M.capacity cell.2 < n + 1 := by
      have := M.capacity_pos cell.2; omega
    have hcell_eq_bellman : cell.1 = optCapCost M (n + 1 - M.capacity cell.2) + M.cost cell.2 := by
      simpa [cell, hcell_lt] using hcell.1
    have hcell_eq_opt : cell.1 = optCapCost M (n + 1) := by
      apply le_antisymm
      · have hle := hcell.2.1 (optCapType M (n + 1))
          (Nat.le_sub_one_of_lt (optCapType M (n + 1)).isLt)
        have hlt_opt : n + 1 - M.capacity (optCapType M (n + 1)) < n + 1 := by
          have := M.capacity_pos (optCapType M (n + 1)); omega
        simp only [hlt_opt, ↓reduceIte] at hle
        rw [optCapCost_succ_eq]
        exact hle
      · rw [hcell_eq_bellman]
        exact optCapCost_succ_le M n cell.2
    refine ⟨?_, ?_⟩
    · intro r hr
      have hpush : (computeDPTable M (n + 1)).ret = tbl.push cell := by
        simp [computeDPTable, tbl, cell]
      rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · have hget : (computeDPTable M (n + 1)).ret[n + 1]'(by rw [computeDPTable_size]; omega) =
            cell := by
          simp only [hpush]
          have hget' : (tbl.push cell)[tbl.size]'(by rw [Array.size_push]; omega) = cell :=
            Array.getElem_push_eq
          simpa only [hsz] using hget'
        rw [hget]
        exact ⟨hcell_eq_opt, fun _ ↦ hcell_eq_opt.symm.trans hcell_eq_bellman⟩
      · have hget : (computeDPTable M (n + 1)).ret[r]'(by rw [computeDPTable_size]; omega) =
            tbl[r]'(by omega) := by
          simp only [hpush]
          exact Array.getElem_push_lt (by omega)
        rw [hget]
        exact hmatch r (Nat.lt_succ_iff.mp hlt)
    · simp only [computeDPTable, time_bind, time_pure, add_zero, htime]
      have hct : (dpBestTypeTimed M (computeDPTable M n).ret (n + 1) (M.numTypes - 1)
          (Nat.sub_lt M.numTypes_pos Nat.one_pos)).time = M.numTypes - 1 + 1 := hcell.2.2
      rw [hct, Nat.sub_add_cancel M.numTypes_pos, Nat.succ_mul]
      omega

/-- Linear-time batch packing from a precomputed DP table `tbl`, taking `≤ l.length + 1` ticks. -/
noncomputable def packFromTable (M : MachineSpec) (tbl : Array (ℝ × Fin M.numTypes)) (τ : ℕ) :
    List ℕ → TimeM ℕ (List (Batch ℕ (Fin M.numTypes)))
  | [] => do ✓ return []
  | a :: rest => do
    ✓
    let restBatches ← packFromTable M tbl τ
      ((a :: rest).drop (M.capacity (tbl.getD (a :: rest).length (0, M.typeZero)).2))
    return ⟨((a :: rest).take (M.capacity (tbl.getD (a :: rest).length
      (0, M.typeZero)).2)).toFinset,
      (tbl.getD (a :: rest).length (0, M.typeZero)).2, τ⟩ :: restBatches
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hpos := M.capacity_pos (tbl.getD (rest.length + 1) (0, M.typeZero)).2
  omega

/-- `packFromTable` produces a valid schedule for `l.toFinset` with exact cost
`optCapCost M l.length` in at most `l.length + 1` ticks. -/
theorem packFromTable_spec (M : MachineSpec) (tbl : Array (ℝ × Fin M.numTypes))
    {job : ℕ → Job} (τ : ℕ) {N : ℕ}
    (hsz : tbl.size = N + 1)
    (hbell : ∀ r (hr : r ≤ N), 0 < r →
      optCapCost M r =
        optCapCost M (r - M.capacity (tbl[r]'(by omega)).2) + M.cost (tbl[r]'(by omega)).2) :
    ∀ {l : List ℕ}, l.length ≤ N → l.Nodup →
      (∀ j ∈ l, (job j).release ≤ τ ∧ τ ≤ (job j).deadline) →
      IsValidSchedule M.capacity job l.toFinset (packFromTable M tbl τ l).ret ∧
      scheduleCost M.cost (packFromTable M tbl τ l).ret = optCapCost M l.length ∧
      (packFromTable M tbl τ l).time ≤ l.length + 1
  | [], _, _, _ => by
    refine ⟨?_, ?_, ?_⟩
    · simpa [packFromTable] using isValidSchedule_empty M.capacity job
    · simp [packFromTable]
    · simp [packFromTable]
  | a :: rest, hlen, hnd, hwin => by
    set k := (tbl.getD (a :: rest).length (0, M.typeZero)).2
    set cap := M.capacity k
    have hpos : 1 ≤ cap := M.capacity_pos k
    have hlen' : rest.length + 1 ≤ N := by simpa only [List.length_cons] using hlen
    have hlt_tbl : (a :: rest).length < tbl.size := by simp only [List.length_cons]; omega
    have hk_eq : k = (tbl[(a :: rest).length]'hlt_tbl).2 := by
      change (tbl.getD (a :: rest).length (0, M.typeZero)).2 = _
      rw [Array.getD]
      simp only [hlt_tbl, ↓reduceDIte]
      rfl
    have hdrop_len : ((a :: rest).drop cap).length ≤ N := by
      simp only [List.length_drop, List.length_cons]; omega
    have hnd_drop : ((a :: rest).drop cap).Nodup := hnd.sublist (List.drop_sublist cap (a :: rest))
    have hwin_drop : ∀ j ∈ (a :: rest).drop cap, (job j).release ≤ τ ∧ τ ≤ (job j).deadline :=
      fun j hj ↦ hwin j (List.mem_of_mem_drop hj)
    obtain ⟨ih_val, ih_cost, ih_time⟩ :=
      packFromTable_spec M tbl τ hsz hbell hdrop_len hnd_drop hwin_drop
    have hdisj_td : Disjoint ((a :: rest).take cap).toFinset ((a :: rest).drop cap).toFinset := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [List.mem_toFinset] at hj1 hj2
      have hnd' : ((a :: rest).take cap ++ (a :: rest).drop cap).Nodup := by
        simpa [List.take_append_drop] using hnd
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 j hj1 j hj2 rfl
    have hhead : IsValidSchedule M.capacity job ((a :: rest).take cap).toFinset
        [⟨((a :: rest).take cap).toFinset, k, τ⟩] := by
      refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
      · intro X hX; rcases List.mem_singleton.mp hX with rfl; exact Finset.Subset.refl _
      · intro X hX; rcases List.mem_singleton.mp hX with rfl
        exact le_trans (List.toFinset_card_le _) (List.length_take_le cap (a :: rest))
      · intro X hX j hj; rcases List.mem_singleton.mp hX with rfl
        exact hwin j (List.mem_of_mem_take (List.mem_toFinset.mp hj))
      · intro j hj; exact ⟨_, List.mem_singleton_self _, hj⟩
    have hunion : ((a :: rest).take cap).toFinset ∪ ((a :: rest).drop cap).toFinset =
        (a :: rest).toFinset := by
      rw [← List.toFinset_append, List.take_append_drop]
    rw [packFromTable]
    refine ⟨?_, ?_, ?_⟩
    · simp only [ret_bind, ret_pure]
      rw [← hunion]
      exact hhead.append ih_val hdisj_td
    · simp only [ret_bind, ret_pure, scheduleCost_cons]
      have hcost' : scheduleCost M.cost (packFromTable M tbl τ ((a :: rest).drop cap)).ret =
          optCapCost M ((a :: rest).length - cap) := by
        simpa only [List.length_drop] using ih_cost
      have hb := hbell (a :: rest).length hlen (by simp)
      rw [← hk_eq] at hb
      linarith [hcost']
    · simp only [time_bind, time_tick, time_pure, add_zero]
      have hlen_d : ((a :: rest).drop cap).length = rest.length + 1 - cap := by
        simp only [List.length_drop, List.length_cons]
      have hih_t : (packFromTable M tbl τ ((a :: rest).drop cap)).time ≤
          rest.length + 1 - cap + 1 := hlen_d ▸ ih_time
      change 1 + (packFromTable M tbl τ ((a :: rest).drop cap)).time ≤ (a :: rest).length + 1
      simp only [List.length_cons]
      omega
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hpos := M.capacity_pos (tbl.getD (rest.length + 1) (0, M.typeZero)).2
  omega

/-! ### Sort / Heap Keys & Event-Driven Loop (`O(n log n)`) -/

/-- Sort key for release-time sorting: `(release, deadline, id)`. -/
@[ext]
structure ReleaseKey where
  /-- Release time `r_j`. -/
  release : ℕ
  /-- Deadline `d_j`. -/
  deadline : ℕ
  /-- Job identifier `j`. -/
  id : ℕ
  deriving DecidableEq

/-- Heap key for min-heap on waiting jobs: `(deadline, id)`. -/
@[ext]
structure DeadlineKey where
  /-- Deadline `d_j`. -/
  deadline : ℕ
  /-- Job identifier `j`. -/
  id : ℕ
  deriving DecidableEq

private local instance instLinearOrderReleaseKey : LinearOrder ReleaseKey :=
  LinearOrder.lift'
    (fun k : ReleaseKey ↦ toLex (k.release, toLex (k.deadline, k.id)))
    fun _ _ h ↦ by
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      exact ReleaseKey.ext h.1 h.2.1 h.2.2

private local instance instLinearOrderDeadlineKey : LinearOrder DeadlineKey :=
  LinearOrder.lift' (fun k : DeadlineKey ↦ toLex (k.deadline, k.id))
    fun _ _ h ↦ by
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      exact DeadlineKey.ext h.1 h.2

private theorem releaseKey_le_fst {a b : ReleaseKey} (h : a ≤ b) : a.release ≤ b.release := by
  change toLex (a.release, toLex (a.deadline, a.id)) ≤
    toLex (b.release, toLex (b.deadline, b.id)) at h
  rcases Prod.Lex.le_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

private theorem deadlineKey_le_fst {a b : DeadlineKey} (h : a ≤ b) : a.deadline ≤ b.deadline := by
  change toLex (a.deadline, a.id) ≤ toLex (b.deadline, b.id) at h
  rcases Prod.Lex.le_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Consume all leading arrivals with release time `= τ` and insert them into the `BraunHeap`. -/
private def insertArrivalsAt (τ : ℕ) :
    List ReleaseKey → BraunHeap DeadlineKey → TimeM ℕ (BraunHeap DeadlineKey × List ReleaseKey)
  | [], h => do ✓ return (h, [])
  | k :: rest, h => do
    ✓
    if k.release = τ then
      let h' ← BraunHeap.insert ⟨k.deadline, k.id⟩ h
      insertArrivalsAt τ rest h'
    else
      return (h, k :: rest)

private theorem insertArrivalsAt_rem_ms (τ : ℕ) :
    ∀ (xs : List ReleaseKey) (h : BraunHeap DeadlineKey),
      (insertArrivalsAt τ xs h).ret.2 = xs.dropWhile (fun k ↦ k.release == τ) ∧
      (insertArrivalsAt τ xs h).ret.1.toMultiset =
        h.toMultiset +
          ((xs.takeWhile (fun k ↦ k.release == τ)).map fun k ↦ (⟨k.deadline, k.id⟩ : DeadlineKey))
  | [], h => ⟨by simp [insertArrivalsAt], by simp [insertArrivalsAt]⟩
  | k :: rest, h => by
    simp only [insertArrivalsAt]
    by_cases hkr : k.release = τ
    · simp only [hkr, ↓reduceIte, beq_self_eq_true, List.takeWhile_cons_of_pos,
        List.dropWhile_cons_of_pos]
      obtain ⟨ih_rem, ih_ms⟩ :=
        insertArrivalsAt_rem_ms τ rest (BraunHeap.insert ⟨k.deadline, k.id⟩ h).ret
      refine ⟨ih_rem, ?_⟩
      simp only [ret_bind]
      rw [ih_ms, BraunHeap.toMultiset_insert, List.map_cons]
      have hcons :
          (((⟨k.deadline, k.id⟩ : DeadlineKey) ::
              (rest.takeWhile fun x ↦ x.release == τ).map
                fun x ↦ (⟨x.deadline, x.id⟩ : DeadlineKey) : List DeadlineKey) :
              Multiset DeadlineKey) =
            (⟨k.deadline, k.id⟩ : DeadlineKey) ::ₘ
              (((rest.takeWhile fun x ↦ x.release == τ).map
                fun x ↦ (⟨x.deadline, x.id⟩ : DeadlineKey) : List DeadlineKey) :
                Multiset DeadlineKey) := rfl
      rw [hcons, Multiset.cons_add, Multiset.add_cons]
    · have hbeq : (k.release == τ) = false := beq_false_of_ne hkr
      simp only [hkr, ↓reduceIte, ret_bind, ret_pure]
      rw [List.dropWhile_cons_of_neg (by simp [hbeq]), List.takeWhile_cons_of_neg (by simp [hbeq])]
      simp

private theorem insertArrivalsAt_spec (τ : ℕ) (n : ℕ) :
    ∀ (xs : List ReleaseKey) (h : BraunHeap DeadlineKey),
      h.IsBraun → h.IsHeap → h.size + xs.length ≤ n →
      (insertArrivalsAt τ xs h).ret.1.IsBraun ∧
      (insertArrivalsAt τ xs h).ret.1.IsHeap ∧
      (insertArrivalsAt τ xs h).time ≤
        (xs.takeWhile (fun k ↦ k.release == τ)).length * (Nat.clog 2 (n + 1) + 2) + 1
  | [], h, hB, hH, _ => ⟨by simpa [insertArrivalsAt] using hB,
      by simpa [insertArrivalsAt] using hH, by simp [insertArrivalsAt]⟩
  | k :: rest, h, hB, hH, hsz => by
    simp only [insertArrivalsAt]
    by_cases hkr : k.release = τ
    · simp only [hkr, ↓reduceIte, beq_self_eq_true, List.takeWhile_cons_of_pos]
      set h₁ := (BraunHeap.insert ⟨k.deadline, k.id⟩ h).ret
      have h₁B : h₁.IsBraun := BraunHeap.isBraun_insert _ hB
      have h₁H : h₁.IsHeap := BraunHeap.isHeap_insert _ hH
      have h₁sz : h₁.size + rest.length ≤ n := by
        simp only [h₁, BraunHeap.size_insert, List.length_cons] at hsz ⊢; omega
      have h₁t : (BraunHeap.insert ⟨k.deadline, k.id⟩ h).time ≤ Nat.clog 2 (n + 1) + 1 := by
        have hle := BraunHeap.insert_time_le ⟨k.deadline, k.id⟩ hB
        have hc : Nat.clog 2 (h.size + 1) ≤ Nat.clog 2 (n + 1) :=
          Nat.clog_mono_right 2 (by simp only [List.length_cons] at hsz; omega)
        omega
      obtain ⟨ih_B, ih_H, ih_t⟩ := insertArrivalsAt_spec τ n rest h₁ h₁B h₁H h₁sz
      refine ⟨ih_B, ih_H, ?_⟩
      simp only [time_bind, time_tick, List.length_cons]
      have ih_t' : (insertArrivalsAt τ rest (BraunHeap.insert ⟨k.deadline, k.id⟩ h).ret).time ≤
          (rest.takeWhile fun x ↦ x.release == τ).length * (Nat.clog 2 (n + 1) + 2) + 1 := ih_t
      have hmul : ((rest.takeWhile fun x ↦ x.release == τ).length + 1) *
          (Nat.clog 2 (n + 1) + 2) =
          (rest.takeWhile fun x ↦ x.release == τ).length * (Nat.clog 2 (n + 1) + 2) +
            (Nat.clog 2 (n + 1) + 2) := by ring
      omega
    · have hbeq : (k.release == τ) = false := beq_false_of_ne hkr
      simp only [hkr, ↓reduceIte, ret_bind, ret_pure, time_bind, time_tick, time_pure, add_zero]
      rw [List.takeWhile_cons_of_neg (by simp [hbeq])]
      exact ⟨hB, hH, by simp⟩

private theorem insertArrivalsAt_measure_lt (k : ReleaseKey) (rest : List ReleaseKey)
    (h : BraunHeap DeadlineKey) :
    2 * (insertArrivalsAt k.release (k :: rest) h).ret.2.length +
        (insertArrivalsAt k.release (k :: rest) h).ret.1.size <
      2 * (k :: rest).length + h.size ∧
    2 * (insertArrivalsAt k.release (k :: rest) h).ret.2.length <
      2 * (k :: rest).length + h.size := by
  obtain ⟨hrem, hms⟩ := insertArrivalsAt_rem_ms k.release (k :: rest) h
  have hsz : (insertArrivalsAt k.release (k :: rest) h).ret.1.size =
      h.size + ((k :: rest).takeWhile fun x ↦ x.release == k.release).length := by
    rw [← BraunHeap.card_toMultiset, hms, Multiset.card_add, BraunHeap.card_toMultiset]
    simp
  have htk_pos : 1 ≤ ((k :: rest).takeWhile fun x ↦ x.release == k.release).length := by simp
  have hlen_split : ((k :: rest).takeWhile fun x ↦ x.release == k.release).length +
      ((k :: rest).dropWhile fun x ↦ x.release == k.release).length = (k :: rest).length := by
    rw [← List.length_append, List.takeWhile_append_dropWhile]
  rw [hrem]
  omega

/-- Add `t` ticks to a `TimeM ℕ` computation without changing its return value. -/
private def addTime {α : Type*} (t : ℕ) (m : TimeM ℕ α) : TimeM ℕ α :=
  ⟨m.ret, t + m.time⟩

@[simp] private theorem addTime_ret {α : Type*} (t : ℕ) (m : TimeM ℕ α) :
    (addTime t m).ret = m.ret := by rfl

@[simp] private theorem addTime_time {α : Type*} (t : ℕ) (m : TimeM ℕ α) :
    (addTime t m).time = t + m.time := by rfl

/-- Unified test: should the next event process arrivals `k :: rest` rather than flushing `h`? -/
private def shouldInsert (k : ReleaseKey) : BraunHeap DeadlineKey → Bool
  | .leaf => true
  | .node d _ _ => decide (k.release ≤ d.deadline)

/-- Event-driven Greedy simulation loop in `TimeM ℕ`. -/
private noncomputable def greedyEventLoop (M : MachineSpec) (tbl : Array (ℝ × Fin M.numTypes)) :
    List ReleaseKey → BraunHeap DeadlineKey → TimeM ℕ (List (Batch ℕ (Fin M.numTypes)))
  | [], .leaf => do ✓ return []
  | [], .node d l r => do
    ✓
    let ws ← BraunHeap.toList (.node d l r)
    packFromTable M tbl d.deadline (ws.map DeadlineKey.id)
  | k :: rest, h =>
    addTime 1 <|
      if hsi : shouldInsert k h = true then
        let τ := k.release
        let ins := insertArrivalsAt τ (k :: rest) h
        let pk := BraunHeap.peekMin ins.ret.1
        addTime (ins.time + pk.time) <|
          match pk.ret with
          | some d' =>
            if d'.deadline = τ then do
              let ws ← BraunHeap.toList ins.ret.1
              let bs ← packFromTable M tbl τ (ws.map DeadlineKey.id)
              let tail ← greedyEventLoop M tbl ins.ret.2 .leaf
              return bs ++ tail
            else
              greedyEventLoop M tbl ins.ret.2 ins.ret.1
          | none => greedyEventLoop M tbl ins.ret.2 ins.ret.1
      else
        match hh : h with
        | .leaf => by simp [shouldInsert] at hsi
        | .node d l r => do
          let τ := d.deadline
          let ws ← BraunHeap.toList (.node d l r)
          let bs ← packFromTable M tbl τ (ws.map DeadlineKey.id)
          let tail ← greedyEventLoop M tbl (k :: rest) .leaf
          return bs ++ tail
termination_by xs h => 2 * xs.length + h.size
decreasing_by
  · have hm := (insertArrivalsAt_measure_lt k rest h).2
    simp only [BraunHeap.size_leaf, add_zero]
    exact hm
  · exact (insertArrivalsAt_measure_lt k rest h).1
  · exact (insertArrivalsAt_measure_lt k rest h).1
  · simp only [BraunHeap.size_leaf, BraunHeap.size_node]; omega

private theorem packFromTable_time_le (M : MachineSpec) (tbl : Array (ℝ × Fin M.numTypes))
    (τ : ℕ) : ∀ l : List ℕ, (packFromTable M tbl τ l).time ≤ l.length + 1
  | [] => by simp [packFromTable]
  | a :: rest => by
    set cap := M.capacity (tbl.getD (a :: rest).length (0, M.typeZero)).2
    have hpos : 1 ≤ cap := M.capacity_pos _
    have ih := packFromTable_time_le M tbl τ ((a :: rest).drop cap)
    rw [packFromTable]
    simp only [time_bind, time_tick, time_pure, add_zero]
    have hlen_d : ((a :: rest).drop cap).length = rest.length + 1 - cap := by
      simp only [List.length_drop, List.length_cons]
    have hih : (packFromTable M tbl τ ((a :: rest).drop cap)).time ≤ rest.length + 1 - cap + 1 :=
      hlen_d ▸ ih
    change 1 + (packFromTable M tbl τ ((a :: rest).drop cap)).time ≤ (a :: rest).length + 1
    simp only [List.length_cons]
    omega
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hpos := M.capacity_pos (tbl.getD (rest.length + 1) (0, M.typeZero)).2
  omega

/-- Exact `O((xs.length + h.size) log n)` runtime bound for `greedyEventLoop`. -/
private theorem greedyEventLoop_time_le (M : MachineSpec) (tbl : Array (ℝ × Fin M.numTypes))
    (n : ℕ) :
    ∀ (xs : List ReleaseKey) (h : BraunHeap DeadlineKey),
      h.IsBraun → h.IsHeap → xs.length + h.size ≤ n →
      (greedyEventLoop M tbl xs h).time ≤
        (2 * xs.length + h.size) * (Nat.clog 2 (n + 1) + 7) + 1
  | [], .leaf, _, _, _ => by simp [greedyEventLoop]
  | [], .node d l r, _, _, _ => by
    let h := BraunHeap.node d l r
    have hws_len : ((BraunHeap.toList h).ret.map DeadlineKey.id).length = h.size := by
      rw [List.length_map, ← Multiset.coe_card, BraunHeap.toList_multiset,
        BraunHeap.card_toMultiset]
    have hpack := packFromTable_time_le M tbl d.deadline
      ((BraunHeap.toList h).ret.map DeadlineKey.id)
    rw [greedyEventLoop]
    simp only [time_bind, time_tick, BraunHeap.toList_time]
    have hpos : 1 ≤ h.size := by simp only [h, BraunHeap.size_node]; omega
    nlinarith [hws_len, hpack]
  | k :: rest, h, hB, hH, hle => by
    cases hsi : shouldInsert k h with
    | true =>
      obtain ⟨hrem_eq, hms_eq⟩ := insertArrivalsAt_rem_ms k.release (k :: rest) h
      obtain ⟨h'B, h'H, ht_ins⟩ :=
        insertArrivalsAt_spec k.release n (k :: rest) h hB hH (by omega)
      set h' := (insertArrivalsAt k.release (k :: rest) h).ret.1
      set rem := (insertArrivalsAt k.release (k :: rest) h).ret.2
      set taken := (k :: rest).takeWhile fun x ↦ x.release == k.release
      have h'sz : h'.size = h.size + taken.length := by
        rw [← BraunHeap.card_toMultiset, hms_eq, Multiset.card_add, BraunHeap.card_toMultiset]
        simp [taken]
      have hlen_split : taken.length + rem.length = (k :: rest).length := by
        rw [hrem_eq, ← List.length_append, List.takeWhile_append_dropWhile]
      have htk_pos : 1 ≤ taken.length := by simp [taken]
      rw [greedyEventLoop]
      simp only [hsi, ↓reduceDIte, addTime_time, BraunHeap.peekMin_time]
      cases hpk : (BraunHeap.peekMin h').ret with
      | none =>
        have ih := greedyEventLoop_time_le M tbl n rem h' h'B h'H (by omega)
        dsimp only
        nlinarith
      | some d' =>
        dsimp only
        split_ifs with hdeq
        · have hws_len : ((BraunHeap.toList h').ret.map DeadlineKey.id).length = h'.size := by
            rw [List.length_map, ← Multiset.coe_card, BraunHeap.toList_multiset,
              BraunHeap.card_toMultiset]
          have hpack := packFromTable_time_le M tbl k.release
            ((BraunHeap.toList h').ret.map DeadlineKey.id)
          have ih := greedyEventLoop_time_le M tbl n rem .leaf
            BraunHeap.isBraun_leaf BraunHeap.isHeap_leaf (by simp; omega)
          simp only [BraunHeap.size_leaf, add_zero] at ih
          simp only [time_bind, time_pure, add_zero, BraunHeap.toList_time]
          nlinarith [hws_len, hpack]
        · have ih := greedyEventLoop_time_le M tbl n rem h' h'B h'H (by omega)
          nlinarith
    | false =>
      cases hh : h with
      | leaf => rw [hh] at hsi; simp [shouldInsert] at hsi
      | node d l r =>
        rw [hh] at hsi hle
        let h₀ := BraunHeap.node d l r
        have hws_len : ((BraunHeap.toList h₀).ret.map DeadlineKey.id).length = h₀.size := by
          rw [List.length_map, ← Multiset.coe_card, BraunHeap.toList_multiset,
            BraunHeap.card_toMultiset]
        have hpack := packFromTable_time_le M tbl d.deadline
          ((BraunHeap.toList h₀).ret.map DeadlineKey.id)
        have ih := greedyEventLoop_time_le M tbl n (k :: rest) .leaf
          BraunHeap.isBraun_leaf BraunHeap.isHeap_leaf
          (by simp only [BraunHeap.size_leaf, add_zero]; omega)
        have hpos : 1 ≤ h₀.size := by simp only [h₀, BraunHeap.size_node]; omega
        rw [greedyEventLoop]
        simp only [hsi, Bool.false_eq_true, ↓reduceDIte, addTime_time, time_bind, time_pure,
          add_zero, BraunHeap.toList_time]
        dsimp only [h₀] at hws_len hpack hpos
        simp only [BraunHeap.size_leaf, add_zero] at ih
        nlinarith [hws_len, hpack]
termination_by xs h => 2 * xs.length + h.size
decreasing_by
  · cases h <;> simp [shouldInsert] at hsi
    simp only [BraunHeap.size_leaf, BraunHeap.size_node]; omega
  · exact (insertArrivalsAt_measure_lt k rest h).1
  · have hm := (insertArrivalsAt_measure_lt k rest h).2
    simp only [BraunHeap.size_leaf, add_zero]; exact hm
  · exact (insertArrivalsAt_measure_lt k rest h).1

/-- Event-driven `TimeM ℕ` implementation of Algorithm 1 (`algo:greedy`): precomputes the DP table
in `O(n K)` time, sorts jobs by release time via `Cslib.Algorithms.Lean.TimeM.mergeSort` in
`O(n log n)` time, and simulates events using `BraunHeap` in `O(n log n)` time. -/
noncomputable def greedyTimed (M : MachineSpec) (job : ℕ → Job) (JList : List ℕ) :
    TimeM ℕ (List (Batch ℕ (Fin M.numTypes))) := do
  let tbl ← computeDPTable M JList.length
  let keys : List ReleaseKey := JList.map fun j ↦ ⟨(job j).release, (job j).deadline, j⟩
  let sorted ← Cslib.Algorithms.Lean.TimeM.mergeSort keys
  greedyEventLoop M tbl sorted .leaf

/-! ### Simulation Equivalence with `greedyOnlineAlg` -/

private noncomputable def greedyWait (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ) (t : ℕ) :
    Finset (ℕ × ℕ) :=
  ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) t).1

private theorem greedyOnline_idle_steps (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hno_arr : ∀ t, t₁ < t → t ≤ t₂ → arrivalsAt job J t = ∅)
    (hno_due : ∀ p ∈ greedyWait M job J t₁, t₂ < p.2) :
    (greedyOnlineAlg M).runUntilState (arrivalsAt job J) t₂ =
      (greedyOnlineAlg M).runUntilState (arrivalsAt job J) t₁ := by
  induction hle with
  | refl => rfl
  | @step m hm ih =>
    have hprev := ih
      (fun t ht1 ht2 ↦ hno_arr t ht1 (Nat.le_succ_of_le ht2))
      (fun p hp ↦ lt_of_le_of_lt (Nat.le_succ m) (hno_due p hp))
    simp only [OnlineAlgorithm.runUntilState_succ, hprev]
    have harr : arrivalsAt job J (m + 1) = ∅ := hno_arr (m + 1) (Nat.lt_succ_of_le hm) le_rfl
    rw [harr]
    set W₁ : Finset (ℕ × ℕ) := greedyWait M job J t₁
    have hnotrig : ¬ ∃ p ∈ W₁, p.2 = m + 1 := by
      simp only [not_exists, not_and]
      intro p hp hpeq
      have := hno_due p hp
      omega
    have hstep := greedyOnlineAlg_step M W₁ (m + 1) ∅
    change (((greedyOnlineAlg M).step W₁ (m + 1) ∅).1,
      ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) t₁).2 ++
        ((greedyOnlineAlg M).step W₁ (m + 1) ∅).2) =
      (greedyOnlineAlg M).runUntilState (arrivalsAt job J) t₁
    rw [hstep]
    simp only [Finset.union_empty, hnotrig, ↓reduceIte, List.append_nil]
    exact Prod.eta _

private def heapToWaitSet (h : BraunHeap DeadlineKey) : Finset (ℕ × ℕ) :=
  (h.toMultiset.map fun d ↦ (d.id, d.deadline)).toFinset

private theorem takeWhile_release_eq {τ : ℕ} :
    ∀ {xs : List ReleaseKey}, ∀ x ∈ xs.takeWhile (fun y ↦ y.release == τ), x.release = τ
  | [], _, hx => by simp at hx
  | y :: ys, x, hx => by
    by_cases hy : y.release = τ
    · rw [List.takeWhile_cons_of_pos (by simp [hy])] at hx
      rcases List.mem_cons.mp hx with rfl | hys
      · exact hy
      · exact takeWhile_release_eq x hys
    · rw [List.takeWhile_cons_of_neg (by simp [hy])] at hx
      simp at hx

private theorem dropWhile_release_gt {τ : ℕ} :
    ∀ {xs : List ReleaseKey},
      xs.Pairwise (fun a b ↦ a.release ≤ b.release) →
      (∀ x ∈ xs, τ ≤ x.release) →
      ∀ x ∈ xs.dropWhile (fun y ↦ y.release == τ), τ < x.release
  | [], _, _, _, hx => by simp at hx
  | y :: ys, hsorted, hle, x, hx => by
    rw [List.pairwise_cons] at hsorted
    by_cases hy : y.release = τ
    · rw [List.dropWhile_cons_of_pos (by simp [hy])] at hx
      exact dropWhile_release_gt hsorted.2 (fun z hz ↦ hle z (List.mem_cons_of_mem y hz)) x hx
    · rw [List.dropWhile_cons_of_neg (by simp [hy])] at hx
      have hy_ge : τ ≤ y.release := hle y List.mem_cons_self
      rcases List.mem_cons.mp hx with rfl | hys
      · omega
      · have := hsorted.1 x hys
        omega

private theorem greedyEventLoop_equiv_online (M : MachineSpec) (tbl : Array (ℝ × Fin M.numTypes))
    (job : ℕ → Job) (J : Finset ℕ) {n : ℕ}
    (hsz : tbl.size = n + 1)
    (hbell : ∀ r (hr : r ≤ n), 0 < r →
      optCapCost M r =
        optCapCost M (r - M.capacity (tbl[r]'(by omega)).2) + M.cost (tbl[r]'(by omega)).2) :
    ∀ (xs : List ReleaseKey) (h : BraunHeap DeadlineKey) (t_cur : ℕ) (started : Bool),
      h.IsBraun → h.IsHeap → xs.length + h.size ≤ n →
      xs.Pairwise (fun a b ↦ a.release ≤ b.release) →
      (xs.map ReleaseKey.id).Nodup →
      (h.toMultiset.map DeadlineKey.id).Nodup →
      (∀ k ∈ xs, k.id ∈ J ∧ k.release = (job k.id).release ∧ k.deadline = (job k.id).deadline) →
      (∀ d ∈ h.toMultiset, d.id ∈ J ∧ d.deadline = (job d.id).deadline) →
      (∀ k ∈ xs, ∀ d ∈ h.toMultiset, k.id ≠ d.id) →
      (match started with
       | false => h = .leaf ∧ (∀ j ∈ J, ∃ k ∈ xs, k.id = j)
       | true =>
         t_cur ≤ maxDeadline job J ∧
         (∀ k ∈ xs, t_cur < k.release) ∧
         (∀ d ∈ h.toMultiset, t_cur < d.deadline) ∧
         (∀ j ∈ J, t_cur < (job j).release → ∃ k ∈ xs, k.id = j) ∧
         heapToWaitSet h =
           ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) t_cur).1) →
      IsValidSchedule M.capacity job
          ((xs.map ReleaseKey.id).toFinset ∪ (h.toMultiset.map DeadlineKey.id).toFinset)
          (greedyEventLoop M tbl xs h).ret ∧
      scheduleCost M.cost (greedyEventLoop M tbl xs h).ret +
        (match started with
         | false => 0
         | true =>
           scheduleCost M.cost ((greedyOnlineAlg M).runUntil (arrivalsAt job J) t_cur)) =
        scheduleCost M.cost ((greedyOnlineAlg M).run job J) := by
  intro xs h t_cur started hB hH hle hsorted hnd_xs hnd_h hxs_J hh_J hdisj_xh hcorr
  -- Helper 1: flushing a heap `h'` at time `τ`.
  have hflush_valid : ∀ (h' : BraunHeap DeadlineKey) (τ : ℕ),
      h'.size ≤ n →
      (h'.toMultiset.map DeadlineKey.id).Nodup →
      (∀ d ∈ h'.toMultiset, (job d.id).release ≤ τ ∧ τ ≤ (job d.id).deadline) →
      IsValidSchedule M.capacity job (h'.toMultiset.map DeadlineKey.id).toFinset
          (packFromTable M tbl τ ((BraunHeap.toList h').ret.map DeadlineKey.id)).ret ∧
        scheduleCost M.cost
          (packFromTable M tbl τ ((BraunHeap.toList h').ret.map DeadlineKey.id)).ret =
          optCapCost M h'.size := by
    intro h' τ h'sz h'nd h'win
    set ids := (BraunHeap.toList h').ret.map DeadlineKey.id
    have hids_ms : (ids : Multiset ℕ) = h'.toMultiset.map DeadlineKey.id := by
      simp only [ids, ← Multiset.map_coe, BraunHeap.toList_multiset]
    have hids_len : ids.length = h'.size := by
      rw [← Multiset.coe_card, hids_ms, Multiset.card_map, BraunHeap.card_toMultiset]
    have hids_nd : ids.Nodup := by rw [← Multiset.coe_nodup, hids_ms]; exact h'nd
    have hids_fin : ids.toFinset = (h'.toMultiset.map DeadlineKey.id).toFinset := by
      ext j; simp [← Multiset.mem_coe, hids_ms]
    have hwin_ids : ∀ j ∈ ids, (job j).release ≤ τ ∧ τ ≤ (job j).deadline := by
      intro j hj
      have hj' : j ∈ h'.toMultiset.map DeadlineKey.id := by
        rw [← hids_ms]; exact Multiset.mem_coe.mpr hj
      rcases Multiset.mem_map.mp hj' with ⟨d, hd, rfl⟩
      exact h'win d hd
    obtain ⟨hv, hc, _⟩ := packFromTable_spec M tbl τ hsz hbell (by omega) hids_nd hwin_ids
    rw [hids_fin] at hv
    rw [hids_len] at hc
    exact ⟨hv, hc⟩
  -- Helper 2: advancing `greedyOnlineAlg` over an idle gap to event time `τ`.
  have hstep_online : ∀ (τ : ℕ) (W_prev : Finset (ℕ × ℕ))
      (S_prev : List (Batch ℕ (Fin M.numTypes))),
      (match started with
       | false => W_prev = ∅ ∧ S_prev = [] ∧ ∀ t < τ, arrivalsAt job J t = ∅
       | true =>
         t_cur < τ ∧
         W_prev = ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) t_cur).1 ∧
         S_prev = ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) t_cur).2 ∧
         (∀ t, t_cur < t → t < τ → arrivalsAt job J t = ∅) ∧
         (∀ p ∈ W_prev, τ ≤ p.2)) →
      (greedyOnlineAlg M).runUntilState (arrivalsAt job J) τ =
        let W' := W_prev ∪ arrivalsAt job J τ
        if ∃ p ∈ W', p.2 = τ then
          (∅, S_prev ++ getOptimalBatches M τ (W'.image Prod.fst))
        else
          (W', S_prev) := by
    intro τ W_prev S_prev hpre
    cases started with
    | false =>
      obtain ⟨rfl, rfl, hno⟩ := hpre
      cases τ with
      | zero =>
        simp only [OnlineAlgorithm.runUntilState_zero, greedyOnlineAlg_init, greedyOnlineAlg_step,
          Finset.empty_union, List.nil_append]
        rfl
      | succ τ' =>
        have h0 : (greedyOnlineAlg M).runUntilState (arrivalsAt job J) 0 =
            ((∅ : Finset (ℕ × ℕ)), ([] : List (Batch ℕ (Fin M.numTypes)))) := by
          simp [OnlineAlgorithm.runUntilState_zero, greedyOnlineAlg_init, greedyOnlineAlg_step,
            hno 0 (Nat.succ_pos _)]
          rfl
        have hidle : (greedyOnlineAlg M).runUntilState (arrivalsAt job J) τ' =
            ((∅ : Finset (ℕ × ℕ)), ([] : List (Batch ℕ (Fin M.numTypes)))) := by
          rw [greedyOnline_idle_steps M job J (Nat.zero_le τ')
            (fun t _ ht ↦ hno t (Nat.lt_succ_of_le ht))
            (by intro p hp; unfold greedyWait at hp; rw [h0] at hp; simp at hp), h0]
        rw [OnlineAlgorithm.runUntilState_succ, hidle]
        simp only [greedyOnlineAlg_step, Finset.empty_union, List.nil_append]
        exact Prod.eta _
    | true =>
      obtain ⟨hlt, hW, hS, hno, hdue⟩ := hpre
      obtain ⟨τ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : τ ≠ 0)
      have hidle : (greedyOnlineAlg M).runUntilState (arrivalsAt job J) τ' = (W_prev, S_prev) := by
        rw [greedyOnline_idle_steps M job J (Nat.lt_succ_iff.mp hlt)
          (fun t ht1 ht2 ↦ hno t ht1 (Nat.lt_succ_of_le ht2))
          (fun p hp ↦ Nat.lt_of_succ_le (hdue p (hW ▸ hp)))]
        exact Prod.ext hW.symm hS.symm
      rw [OnlineAlgorithm.runUntilState_succ, hidle]
      simp only [greedyOnlineAlg_step]
      split_ifs <;> simp <;> rfl
  -- Case split matching `greedyEventLoop`.
  match xs, h with
  | [], .leaf =>
    simp only [greedyEventLoop, ret_bind, ret_pure, List.map_nil, List.toFinset_nil,
      BraunHeap.toMultiset_leaf, Multiset.map_zero, Multiset.toFinset_zero, Finset.union_empty]
    refine ⟨isValidSchedule_empty M.capacity job, ?_⟩
    cases started with
    | false =>
      have hJ : J = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        obtain ⟨k, hk, _⟩ := hcorr.2 j hj
        simp at hk
      subst hJ
      have harr0 : arrivalsAt job ∅ 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        exact absurd (mem_arrivalsAt_iff.mp hp).1 (by simp)
      simp [OnlineAlgorithm.run_eq_runUntilState_snd, maxDeadline_empty,
        OnlineAlgorithm.runUntilState_zero, harr0, greedyOnlineAlg_init, greedyOnlineAlg_step]
    | true =>
      obtain ⟨htle, _, _, hno_after, hW⟩ := hcorr
      have hW0 : greedyWait M job J t_cur = ∅ := by
        unfold greedyWait
        rw [← hW]
        simp [heapToWaitSet]
      have hidle := greedyOnline_idle_steps M job J htle
        (fun t ht1 _ ↦ by
          rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
          obtain ⟨h1, h2, _⟩ := mem_arrivalsAt_iff.mp hp
          obtain ⟨k, hk, _⟩ := hno_after p.1 h1 (by omega)
          simp at hk)
        (by rw [hW0]; simp)
      simp only [scheduleCost_nil, zero_add, OnlineAlgorithm.run_eq_runUntilState_snd,
        OnlineAlgorithm.runUntil_eq_snd, hidle]
  | [], .node d l r =>
    let h := BraunHeap.node d l r
    cases started with
    | false => exact absurd hcorr.1 (by simp)
    | true =>
      obtain ⟨htle, _, hdue_h, hno_after, hW⟩ := hcorr
      have hd_min : d ∈ h.toMultiset ∧ ∀ y ∈ h.toMultiset, d ≤ y :=
        BraunHeap.peekMin_ret_isMin hH (BraunHeap.peekMin_ret_node d l r)
      have hdJ := hh_J d hd_min.1
      have hτ_le_max : d.deadline ≤ maxDeadline job J := by
        rw [hdJ.2]; exact deadline_le_maxDeadline hdJ.1
      have hτ_gt : t_cur < d.deadline := hdue_h d hd_min.1
      have hno_arr_gt : ∀ t, t_cur < t → arrivalsAt job J t = ∅ := by
        intro t ht
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        obtain ⟨h1, h2, _⟩ := mem_arrivalsAt_iff.mp hp
        obtain ⟨k, hk, _⟩ := hno_after p.1 h1 (by omega)
        simp at hk
      set Wcur : Finset (ℕ × ℕ) := ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) t_cur).1
      have hW_due : ∀ p ∈ Wcur, d.deadline ≤ p.2 := by
        intro p hp
        rw [← hW] at hp
        simp only [heapToWaitSet, Multiset.mem_toFinset, Multiset.mem_map] at hp
        obtain ⟨y, hy, rfl⟩ := hp
        exact deadlineKey_le_fst (hd_min.2 y hy)
      have hinv_tcur := greedy_step_inv M job J t_cur
      have hwin_h : ∀ y ∈ h.toMultiset, (job y.id).release ≤ d.deadline ∧
          d.deadline ≤ (job y.id).deadline := by
        intro y hy
        have hyp : (y.id, y.deadline) ∈ Wcur := by
          rw [← hW]
          exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨y, hy, rfl⟩)
        obtain ⟨_, h2, h3, _⟩ := hinv_tcur.waiting_mem _ hyp
        have hle_dy := hW_due _ hyp
        dsimp only at h2 h3 hle_dy
        exact ⟨by omega, by omega⟩
      obtain ⟨hval_f, hcost_f⟩ := hflush_valid h d.deadline
        (by dsimp only [h]; simp only [List.length_nil, zero_add] at hle; exact hle) hnd_h hwin_h
      have htrig : ∃ p ∈ Wcur, p.2 = d.deadline := by
        refine ⟨(d.id, d.deadline), ?_, rfl⟩
        rw [← hW]
        exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨d, hd_min.1, rfl⟩)
      have hstep_d := hstep_online d.deadline Wcur
        ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) t_cur).2
        ⟨hτ_gt, rfl, rfl, fun t ht1 _ ↦ hno_arr_gt t ht1, hW_due⟩
      simp only [hno_arr_gt d.deadline hτ_gt, Finset.union_empty, htrig, ↓reduceIte] at hstep_d
      have hidle_end : (greedyOnlineAlg M).runUntilState (arrivalsAt job J) (maxDeadline job J) =
          (greedyOnlineAlg M).runUntilState (arrivalsAt job J) d.deadline :=
        greedyOnline_idle_steps M job J hτ_le_max
          (fun t ht1 _ ↦ hno_arr_gt t (lt_trans hτ_gt ht1))
          (by intro p hp; unfold greedyWait at hp; rw [hstep_d] at hp; simp at hp)
      have hcard_eq : (Wcur.image Prod.fst).card = h.size := by
        rw [← hW, ← BraunHeap.card_toMultiset]
        have himg : (heapToWaitSet h).image Prod.fst =
            (h.toMultiset.map DeadlineKey.id).toFinset := by ext j; simp [heapToWaitSet]
        rw [himg, Multiset.toFinset_card_of_nodup hnd_h, Multiset.card_map]
      simp only [greedyEventLoop, ret_bind, List.map_nil, List.toFinset_nil, Finset.empty_union]
      refine ⟨hval_f, ?_⟩
      dsimp only [h] at hcost_f hcard_eq
      simp only [OnlineAlgorithm.run_eq_runUntilState_snd, OnlineAlgorithm.runUntil_eq_snd,
        hidle_end, hstep_d, scheduleCost_append, scheduleCost_getOptimalBatches, hcost_f, hcard_eq,
        add_comm]
  | k :: rest, h =>
    cases hsi : shouldInsert k h with
    | true =>
      -- Unified arrival branch (`h = leaf` or `k.release ≤ min deadline of h`).
      let τ := k.release
      obtain ⟨hrem_eq, hms_eq⟩ := insertArrivalsAt_rem_ms τ (k :: rest) h
      obtain ⟨h'B, h'H, _⟩ :=
        insertArrivalsAt_spec τ n (k :: rest) h hB hH (by omega)
      set h' := (insertArrivalsAt τ (k :: rest) h).ret.1
      set rem := (insertArrivalsAt τ (k :: rest) h).ret.2
      set taken := (k :: rest).takeWhile fun x ↦ x.release == τ
      have hsplit : k :: rest = taken ++ rem := by rw [hrem_eq, List.takeWhile_append_dropWhile]
      have h'sz : h'.size = h.size + taken.length := by
        rw [← BraunHeap.card_toMultiset, hms_eq, Multiset.card_add, BraunHeap.card_toMultiset]
        simp [taken]
      have htk_pos : 1 ≤ taken.length := by simp [taken, τ]
      have h'ne : h' ≠ .leaf := fun heq ↦ by simp [heq] at h'sz; omega
      have hxs_le : ∀ x ∈ k :: rest, τ ≤ x.release := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact le_rfl
        · exact (List.pairwise_cons.mp hsorted).1 x hxr
      have htk_eq : ∀ x ∈ taken, x.release = τ := takeWhile_release_eq
      have hrem_gt : ∀ x ∈ rem, τ < x.release := by
        rw [hrem_eq]; exact dropWhile_release_gt hsorted hxs_le
      have hrem_sorted : rem.Pairwise (fun a b ↦ a.release ≤ b.release) :=
        hsorted.sublist (by rw [hsplit]; exact List.sublist_append_right _ _)
      have hnd_split : (taken.map ReleaseKey.id).Nodup ∧ (rem.map ReleaseKey.id).Nodup ∧
          ∀ a ∈ taken.map ReleaseKey.id, ∀ b ∈ rem.map ReleaseKey.id, a ≠ b := by
        rw [hsplit, List.map_append, List.nodup_append] at hnd_xs
        exact hnd_xs
      have h'nd : (h'.toMultiset.map DeadlineKey.id).Nodup := by
        rw [hms_eq, Multiset.map_add, Multiset.nodup_add]
        refine ⟨hnd_h, ?_, ?_⟩
        · simpa [taken, List.map_map, Function.comp_def] using hnd_split.1
        · rw [Multiset.disjoint_left]
          intro j hj1 hj2
          rw [Multiset.mem_map] at hj1 hj2
          obtain ⟨y, hy, rfl⟩ := hj1
          obtain ⟨z', hz', hzy⟩ := hj2
          rw [Multiset.mem_coe, List.mem_map] at hz'
          obtain ⟨z, hz, rfl⟩ := hz'
          exact hdisj_xh z (by rw [hsplit]; exact List.mem_append_left _ hz) y hy hzy
      have h'disj : ∀ x ∈ rem, ∀ y ∈ h'.toMultiset, x.id ≠ y.id := by
        intro x hx y hy
        rw [hms_eq, Multiset.mem_add] at hy
        rcases hy with hyh | hytk
        · exact hdisj_xh x (by rw [hsplit]; exact List.mem_append_right _ hx) y hyh
        · rw [Multiset.mem_coe, List.mem_map] at hytk
          obtain ⟨z, hz, rfl⟩ := hytk
          exact fun heq ↦ hnd_split.2.2 z.id (List.mem_map.mpr ⟨z, hz, rfl⟩)
            x.id (List.mem_map.mpr ⟨x, hx, rfl⟩) heq.symm
      have hrem_J : ∀ x ∈ rem, x.id ∈ J ∧ x.release = (job x.id).release ∧
          x.deadline = (job x.id).deadline :=
        fun x hx ↦ hxs_J x (by rw [hsplit]; exact List.mem_append_right _ hx)
      have hh'_J : ∀ y ∈ h'.toMultiset, y.id ∈ J ∧ y.deadline = (job y.id).deadline := by
        intro y hy
        rw [hms_eq, Multiset.mem_add] at hy
        rcases hy with hyh | hytk
        · exact hh_J y hyh
        · rw [Multiset.mem_coe, List.mem_map] at hytk
          obtain ⟨z, hz, rfl⟩ := hytk
          have hzJ := hxs_J z (by rw [hsplit]; exact List.mem_append_left _ hz)
          exact ⟨hzJ.1, hzJ.2.2⟩
      have hτ_le_max : τ ≤ maxDeadline job J := by
        have hkJ := hxs_J k List.mem_cons_self
        have hτr : τ = (job k.id).release := hkJ.2.1
        rw [hτr]
        exact le_trans (job k.id).release_le_deadline (deadline_le_maxDeadline hkJ.1)
      have hW_due : ∀ y ∈ h.toMultiset, τ ≤ y.deadline := by
        cases h with
        | leaf => simp
        | node d l r =>
          have hkd : τ ≤ d.deadline := by simpa [shouldInsert, τ] using hsi
          have hd_min := BraunHeap.peekMin_ret_isMin hH (BraunHeap.peekMin_ret_node d l r)
          intro y hy
          exact le_trans hkd (deadlineKey_le_fst (hd_min.2 y hy))
      have hW'_eq : heapToWaitSet h ∪ arrivalsAt job J τ = heapToWaitSet h' := by
        ext ⟨j, dj⟩
        simp only [Finset.mem_union, mem_arrivalsAt_iff, heapToWaitSet, Multiset.mem_toFinset,
          Multiset.mem_map, hms_eq, Multiset.mem_add, Multiset.mem_coe, List.mem_map]
        constructor
        · rintro (⟨y, hy, hpair⟩ | ⟨hjJ, hjr, hjd⟩)
          · exact ⟨y, Or.inl hy, hpair⟩
          · have hex : ∃ z ∈ k :: rest, z.id = j := by
              cases started with
              | false => exact hcorr.2 j hjJ
              | true =>
                have hkgt := hcorr.2.1 k List.mem_cons_self
                exact hcorr.2.2.2.1 j hjJ (by omega)
            obtain ⟨z, hz, rfl⟩ := hex
            have hzJ := hxs_J z hz
            have hz_tk : z ∈ taken := by
              rw [hsplit, List.mem_append] at hz
              rcases hz with h1 | h2
              · exact h1
              · have := hrem_gt z h2; omega
            exact ⟨⟨z.deadline, z.id⟩, Or.inr ⟨z, hz_tk, rfl⟩,
              Prod.ext rfl (hzJ.2.2.trans hjd.symm)⟩
        · rintro ⟨y, hy | ⟨z, hz_tk, rfl⟩, hpair⟩
          · exact Or.inl ⟨y, hy, hpair⟩
          · simp only [Prod.mk.injEq] at hpair
            obtain ⟨rfl, rfl⟩ := hpair
            have hzJ := hxs_J z (by rw [hsplit]; exact List.mem_append_left _ hz_tk)
            exact Or.inr ⟨hzJ.1, hzJ.2.1.symm.trans (htk_eq z hz_tk), hzJ.2.2⟩
      have hstep_τ : (greedyOnlineAlg M).runUntilState (arrivalsAt job J) τ =
          if ∃ p ∈ heapToWaitSet h', p.2 = τ then
            (∅, (match started with
                 | false => []
                 | true => ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) t_cur).2) ++
              getOptimalBatches M τ ((heapToWaitSet h').image Prod.fst))
          else
            (heapToWaitSet h', match started with
                 | false => []
                 | true => ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) t_cur).2) := by
        cases started with
        | false =>
          have hh_leaf : h = .leaf := hcorr.1
          have hW0 : heapToWaitSet h = ∅ := by rw [hh_leaf]; simp [heapToWaitSet]
          have hno : ∀ t < τ, arrivalsAt job J t = ∅ := by
            intro t ht
            rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
            obtain ⟨h1, h2, _⟩ := mem_arrivalsAt_iff.mp hp
            obtain ⟨z, hz, hzid⟩ := hcorr.2 p.1 h1
            have := hxs_le z hz; have := (hxs_J z hz).2.1; rw [hzid] at this; omega
          have hs := hstep_online τ ∅ [] ⟨rfl, rfl, hno⟩
          have hW0' : ∅ ∪ arrivalsAt job J τ = heapToWaitSet h' := by rw [← hW0, hW'_eq]
          simpa only [hW0'] using hs
        | true =>
          have hno : ∀ t, t_cur < t → t < τ → arrivalsAt job J t = ∅ := by
            intro t ht1 ht2
            rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
            obtain ⟨h1, h2, _⟩ := mem_arrivalsAt_iff.mp hp
            obtain ⟨z, hz, hzid⟩ := hcorr.2.2.2.1 p.1 h1 (by omega)
            have := hxs_le z hz; have := (hxs_J z hz).2.1; rw [hzid] at this; omega
          have hdue_W : ∀ p ∈ heapToWaitSet h, τ ≤ p.2 := by
            intro p hp
            simp only [heapToWaitSet, Multiset.mem_toFinset, Multiset.mem_map] at hp
            obtain ⟨y, hy, rfl⟩ := hp
            exact hW_due y hy
          have hs := hstep_online τ (heapToWaitSet h)
            ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) t_cur).2
            ⟨hcorr.2.1 k List.mem_cons_self, hcorr.2.2.2.2, rfl, hno, hdue_W⟩
          rw [hW'_eq] at hs
          exact hs
      have hpk_some : ∃ d', (BraunHeap.peekMin h').ret = some d' := by
        cases hpk : (BraunHeap.peekMin h').ret with
        | none => exact absurd ((BraunHeap.peekMin_ret_eq_none_iff h').mp hpk) h'ne
        | some d' => exact ⟨d', rfl⟩
      obtain ⟨d', hpk⟩ := hpk_some
      have hd'_min := BraunHeap.peekMin_ret_isMin h'H hpk
      have hwin_h' : ∀ y ∈ h'.toMultiset, (job y.id).release ≤ τ ∧ τ ≤ (job y.id).deadline := by
        intro y hy
        rw [hms_eq, Multiset.mem_add] at hy
        rcases hy with hyh | hytk
        · cases started with
          | false => rw [hcorr.1] at hyh; simp at hyh
          | true =>
            have hinv_tcur := greedy_step_inv M job J t_cur
            set Wcur : Finset (ℕ × ℕ) :=
              ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) t_cur).1
            have hyp : (y.id, y.deadline) ∈ Wcur := by
              rw [← hcorr.2.2.2.2]
              exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨y, hyh, rfl⟩)
            obtain ⟨_, h2, h3, _⟩ := hinv_tcur.waiting_mem _ hyp
            have hge := hW_due y hyh
            have hkt := hcorr.2.1 k List.mem_cons_self
            dsimp only at h2 h3
            exact ⟨by omega, by omega⟩
        · rw [Multiset.mem_coe, List.mem_map] at hytk
          obtain ⟨z, hz, rfl⟩ := hytk
          have hzJ := hxs_J z (by rw [hsplit]; exact List.mem_append_left _ hz)
          have hzr : (job z.id).release = τ := hzJ.2.1.symm.trans (htk_eq z hz)
          exact ⟨le_of_eq hzr, hzr ▸ (job z.id).release_le_deadline⟩
      have htrig_iff : (∃ p ∈ heapToWaitSet h', p.2 = τ) ↔ d'.deadline = τ := by
        constructor
        · rintro ⟨p, hp, hpτ⟩
          simp only [heapToWaitSet, Multiset.mem_toFinset, Multiset.mem_map] at hp
          obtain ⟨y, hy, rfl⟩ := hp
          have hle2 : d'.deadline ≤ y.deadline := deadlineKey_le_fst (hd'_min.2 y hy)
          have hge : τ ≤ d'.deadline := by
            have := (hwin_h' d' hd'_min.1).2; have := (hh'_J d' hd'_min.1).2; omega
          omega
        · intro heq
          exact ⟨(d'.id, d'.deadline),
            Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨d', hd'_min.1, rfl⟩), heq⟩
      have hno_after_τ : ∀ j ∈ J, τ < (job j).release → ∃ x ∈ rem, x.id = j := by
        intro j hjJ hjr
        have hex : ∃ z ∈ k :: rest, z.id = j := by
          cases started with
          | false => exact hcorr.2 j hjJ
          | true =>
            have hkgt := hcorr.2.1 k List.mem_cons_self
            exact hcorr.2.2.2.1 j hjJ (by omega)
        obtain ⟨z, hz, rfl⟩ := hex
        rw [hsplit, List.mem_append] at hz
        rcases hz with h1 | h2
        · have := (hxs_J z (by rw [hsplit]; exact List.mem_append_left _ h1)).2.1
          have := htk_eq z h1; omega
        · exact ⟨z, h2, rfl⟩
      have hunion_rem : (rem.map ReleaseKey.id).toFinset ∪
          (h'.toMultiset.map DeadlineKey.id).toFinset =
          ((k :: rest).map ReleaseKey.id).toFinset ∪
            (h.toMultiset.map DeadlineKey.id).toFinset := by
        ext j
        simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_map,
          List.mem_toFinset, List.mem_map, hms_eq, Multiset.mem_add, Multiset.mem_coe,
          hsplit, List.mem_append]
        constructor
        · rintro (⟨z, hz, rfl⟩ | ⟨y, hyh | ⟨z, hz, rfl⟩, rfl⟩)
          · exact Or.inl ⟨z, Or.inr hz, rfl⟩
          · exact Or.inr ⟨y, hyh, rfl⟩
          · exact Or.inl ⟨z, Or.inl hz, rfl⟩
        · rintro (⟨z, hz | hz, rfl⟩ | ⟨y, hyh, rfl⟩)
          · exact Or.inr ⟨⟨z.deadline, z.id⟩, Or.inr ⟨z, hz, rfl⟩, rfl⟩
          · exact Or.inl ⟨z, hz, rfl⟩
          · exact Or.inr ⟨y, Or.inl hyh, rfl⟩
      have hloop_ret : (greedyEventLoop M tbl (k :: rest) h).ret =
          if d'.deadline = τ then
            (packFromTable M tbl τ ((BraunHeap.toList h').ret.map DeadlineKey.id)).ret ++
              (greedyEventLoop M tbl rem .leaf).ret
          else
            (greedyEventLoop M tbl rem h').ret := by
        rw [greedyEventLoop]
        simp only [hsi, ↓reduceDIte, addTime_ret]
        change (match (BraunHeap.peekMin h').ret with
          | some d'' =>
            if d''.deadline = τ then
              (do let ws ← BraunHeap.toList h'
                  let bs ← packFromTable M tbl τ (ws.map DeadlineKey.id)
                  let tail ← greedyEventLoop M tbl rem .leaf
                  return bs ++ tail)
            else greedyEventLoop M tbl rem h'
          | none => greedyEventLoop M tbl rem h').ret = _
        rw [hpk]
        by_cases hdeq : d'.deadline = τ <;> simp [hdeq]
      rw [hloop_ret]
      by_cases hdeq : d'.deadline = τ
      · simp only [hdeq, ↓reduceIte]
        have htrig_true : ∃ p ∈ heapToWaitSet h', p.2 = τ := htrig_iff.mpr hdeq
        simp only [htrig_true, ↓reduceIte] at hstep_τ
        have hlen_split : taken.length + rem.length = (k :: rest).length := by
          rw [hrem_eq, ← List.length_append, List.takeWhile_append_dropWhile]
        obtain ⟨hval_f, hcost_f⟩ := hflush_valid h' τ (by omega) h'nd hwin_h'
        have ih := greedyEventLoop_equiv_online M tbl job J hsz hbell rem .leaf τ true
          BraunHeap.isBraun_leaf BraunHeap.isHeap_leaf (by simp; omega) hrem_sorted
          hnd_split.2.1 (by simp) hrem_J (by simp) (by simp)
          ⟨hτ_le_max, hrem_gt, by simp, hno_after_τ, by rw [hstep_τ]; simp [heapToWaitSet]⟩
        have hdisj_sets : Disjoint (h'.toMultiset.map DeadlineKey.id).toFinset
            (rem.map ReleaseKey.id).toFinset := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          rw [Multiset.mem_toFinset, Multiset.mem_map] at hj1
          rw [List.mem_toFinset, List.mem_map] at hj2
          obtain ⟨y, hy, rfl⟩ := hj1
          obtain ⟨x, hx, hxy⟩ := hj2
          exact h'disj x hx y hy hxy
        have hcard_eq : ((heapToWaitSet h').image Prod.fst).card = h'.size := by
          have himg : (heapToWaitSet h').image Prod.fst =
              (h'.toMultiset.map DeadlineKey.id).toFinset := by ext j; simp [heapToWaitSet]
          rw [himg, Multiset.toFinset_card_of_nodup h'nd, Multiset.card_map,
            BraunHeap.card_toMultiset]
        refine ⟨?_, ?_⟩
        · rw [← hunion_rem, Finset.union_comm]
          exact hval_f.append (by simpa using ih.1) hdisj_sets
        · have hih_c := ih.2
          simp only [OnlineAlgorithm.runUntil_eq_snd, hstep_τ, scheduleCost_append,
            scheduleCost_getOptimalBatches, hcard_eq] at hih_c
          rw [scheduleCost_append, hcost_f]
          cases started <;>
            simp only [OnlineAlgorithm.runUntil_eq_snd, scheduleCost_nil] at hih_c ⊢ <;>
            linarith
      · simp only [hdeq, ↓reduceIte]
        have htrig_false : ¬ ∃ p ∈ heapToWaitSet h', p.2 = τ := fun h ↦ hdeq (htrig_iff.mp h)
        simp only [htrig_false, ↓reduceIte] at hstep_τ
        have hlen_split : taken.length + rem.length = (k :: rest).length := by
          rw [hrem_eq, ← List.length_append, List.takeWhile_append_dropWhile]
        have hdue_h' : ∀ y ∈ h'.toMultiset, τ < y.deadline := by
          intro y hy
          have hge : τ ≤ y.deadline := by
            have := (hwin_h' y hy).2; have := (hh'_J y hy).2; omega
          have hne : y.deadline ≠ τ := fun heq ↦
            htrig_false ⟨(y.id, y.deadline),
              Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨y, hy, rfl⟩), heq⟩
          exact lt_of_le_of_ne hge hne.symm
        have ih := greedyEventLoop_equiv_online M tbl job J hsz hbell rem h' τ true
          h'B h'H (by omega) hrem_sorted hnd_split.2.1 h'nd hrem_J hh'_J h'disj
          ⟨hτ_le_max, hrem_gt, hdue_h', hno_after_τ, by rw [hstep_τ]⟩
        refine ⟨?_, ?_⟩
        · simpa [hunion_rem] using ih.1
        · have hih_c := ih.2
          simp only [OnlineAlgorithm.runUntil_eq_snd, hstep_τ] at hih_c
          cases started <;> simpa [OnlineAlgorithm.runUntil_eq_snd] using hih_c
    | false =>
      -- Flush branch: `h = node d l r` with `d.deadline < k.release`.
      cases hh : h with
      | leaf => rw [hh] at hsi; simp [shouldInsert] at hsi
      | node d l r =>
        rw [hh] at hsi hH hle hnd_h hh_J hdisj_xh hcorr
        let h₀ := BraunHeap.node d l r
        have hdk : d.deadline < k.release := by
          have : ¬ k.release ≤ d.deadline := by simpa [shouldInsert] using hsi
          omega
        let τ := d.deadline
        cases started with
        | false => exact absurd hcorr.1 (by simp)
        | true =>
          obtain ⟨htle, hxs_gt, hdue_h, hno_after, hW⟩ := hcorr
          have hd_min : d ∈ h₀.toMultiset ∧ ∀ y ∈ h₀.toMultiset, d ≤ y :=
            BraunHeap.peekMin_ret_isMin hH (BraunHeap.peekMin_ret_node d l r)
          have hdJ := hh_J d hd_min.1
          have hτ_gt : t_cur < τ := hdue_h d hd_min.1
          have hτ_le_max : τ ≤ maxDeadline job J := by
            rw [show τ = (job d.id).deadline from hdJ.2]; exact deadline_le_maxDeadline hdJ.1
          have hxs_le : ∀ x ∈ k :: rest, k.release ≤ x.release := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · exact le_rfl
            · exact (List.pairwise_cons.mp hsorted).1 x hxr
          have hxs_gt_τ : ∀ x ∈ k :: rest, τ < x.release :=
            fun x hx ↦ lt_of_lt_of_le hdk (hxs_le x hx)
          have hno_arr : ∀ t, t_cur < t → t ≤ τ → arrivalsAt job J t = ∅ := by
            intro t ht1 ht2
            rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
            obtain ⟨h1, h2, _⟩ := mem_arrivalsAt_iff.mp hp
            obtain ⟨z, hz, hzid⟩ := hno_after p.1 h1 (by omega)
            have := hxs_gt_τ z hz; have := (hxs_J z hz).2.1; rw [hzid] at this; omega
          set Wcur : Finset (ℕ × ℕ) :=
            ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) t_cur).1
          have hW_due : ∀ p ∈ Wcur, τ ≤ p.2 := by
            intro p hp
            rw [← hW] at hp
            simp only [heapToWaitSet, Multiset.mem_toFinset, Multiset.mem_map] at hp
            obtain ⟨y, hy, rfl⟩ := hp
            exact deadlineKey_le_fst (hd_min.2 y hy)
          have hinv_tcur := greedy_step_inv M job J t_cur
          have hwin_h : ∀ y ∈ h₀.toMultiset,
              (job y.id).release ≤ τ ∧ τ ≤ (job y.id).deadline := by
            intro y hy
            have hyp : (y.id, y.deadline) ∈ Wcur := by
              rw [← hW]
              exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨y, hy, rfl⟩)
            obtain ⟨_, h2, h3, _⟩ := hinv_tcur.waiting_mem _ hyp
            have hge := hW_due _ hyp
            dsimp only at h2 h3 hge
            exact ⟨by omega, by omega⟩
          obtain ⟨hval_f, hcost_f⟩ := hflush_valid h₀ τ (by dsimp only [h₀]; omega) hnd_h hwin_h
          have htrig : ∃ p ∈ Wcur, p.2 = τ := by
            refine ⟨(d.id, d.deadline), ?_, rfl⟩
            rw [← hW]
            exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨d, hd_min.1, rfl⟩)
          have hstep_τ := hstep_online τ Wcur
            ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) t_cur).2
            ⟨hτ_gt, rfl, rfl, fun t ht1 ht2 ↦ hno_arr t ht1 (le_of_lt ht2), hW_due⟩
          simp only [hno_arr τ hτ_gt le_rfl, Finset.union_empty, htrig, ↓reduceIte] at hstep_τ
          have ih := greedyEventLoop_equiv_online M tbl job J hsz hbell (k :: rest) .leaf τ true
            BraunHeap.isBraun_leaf BraunHeap.isHeap_leaf
            (by simp only [BraunHeap.size_leaf, add_zero]; omega) hsorted hnd_xs
            (by simp) hxs_J (by simp) (by simp)
            ⟨hτ_le_max, hxs_gt_τ, by simp, fun j hjJ hjr ↦ hno_after j hjJ (by omega),
              by rw [hstep_τ]; simp [heapToWaitSet]⟩
          have hdisj_sets : Disjoint (h₀.toMultiset.map DeadlineKey.id).toFinset
              ((k :: rest).map ReleaseKey.id).toFinset := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            rw [Multiset.mem_toFinset, Multiset.mem_map] at hj1
            rw [List.mem_toFinset, List.mem_map] at hj2
            obtain ⟨y, hy, rfl⟩ := hj1
            obtain ⟨x, hx, hxy⟩ := hj2
            exact hdisj_xh x hx y hy hxy
          have hcard_eq : (Wcur.image Prod.fst).card = h₀.size := by
            rw [← hW, ← BraunHeap.card_toMultiset]
            have himg : (heapToWaitSet h₀).image Prod.fst =
                (h₀.toMultiset.map DeadlineKey.id).toFinset := by ext j; simp [heapToWaitSet]
            rw [himg, Multiset.toFinset_card_of_nodup hnd_h, Multiset.card_map]
          have hloop_ret : (greedyEventLoop M tbl (k :: rest) (.node d l r)).ret =
              (packFromTable M tbl τ ((BraunHeap.toList h₀).ret.map DeadlineKey.id)).ret ++
                (greedyEventLoop M tbl (k :: rest) .leaf).ret := by
            rw [greedyEventLoop]
            simp only [hsi, Bool.false_eq_true, ↓reduceDIte, addTime_ret, ret_bind, ret_pure, h₀, τ]
          rw [hloop_ret]
          refine ⟨?_, ?_⟩
          · rw [Finset.union_comm]
            exact hval_f.append (by simpa using ih.1) hdisj_sets
          · have hih_c := ih.2
            simp only [OnlineAlgorithm.runUntil_eq_snd, hstep_τ, scheduleCost_append,
              scheduleCost_getOptimalBatches, hcard_eq] at hih_c
            rw [scheduleCost_append, hcost_f]
            simp only [OnlineAlgorithm.runUntil_eq_snd]
            linarith
termination_by xs h => 2 * xs.length + h.size
decreasing_by
  · cases h <;> simp [shouldInsert] at hsi
    simp only [BraunHeap.size_leaf, BraunHeap.size_node]; omega
  · have hm := (insertArrivalsAt_measure_lt k rest h).2
    simp only [BraunHeap.size_leaf, add_zero]; exact hm
  · exact (insertArrivalsAt_measure_lt k rest h).1

/-- Runtime and functional specification of `greedyTimed`:
for any duplicate-free list `JList` of `n` jobs, `greedyTimed` runs in
`n * K + n * ⌈log₂ n⌉ + 2 * n * (⌈log₂ (n + 1)⌉ + 7) + 2` ticks (`O(n K + n log n)`) and produces
a valid schedule with the exact same cost as `greedyOnlineAlg`. -/
theorem greedyTimed_spec (M : MachineSpec) (job : ℕ → Job) (JList : List ℕ) (hnd : JList.Nodup) :
    let n := JList.length
    let S := (greedyTimed M job JList).ret
    IsValidSchedule M.capacity job JList.toFinset S ∧
    scheduleCost M.cost S = scheduleCost M.cost ((greedyOnlineAlg M).run job JList.toFinset) ∧
    (greedyTimed M job JList).time ≤
      n * M.numTypes + n * Nat.clog 2 n + 2 * n * (Nat.clog 2 (n + 1) + 7) + 2 := by
  set n := JList.length
  set keys : List ReleaseKey := JList.map fun j ↦ ⟨(job j).release, (job j).deadline, j⟩
  have hdp_sz := computeDPTable_size M n
  have hdp := computeDPTable_spec M n
  have hsort_corr := Cslib.Algorithms.Lean.TimeM.mergeSort_correct keys
  have hsort_time := Cslib.Algorithms.Lean.TimeM.mergeSort_time keys
  set sorted := (Cslib.Algorithms.Lean.TimeM.mergeSort keys).ret
  have hlen_sorted : sorted.length = n := by
    rw [hsort_corr.2.length_eq, List.length_map]
  have hsorted_rel : sorted.Pairwise (fun a b ↦ a.release ≤ b.release) :=
    hsort_corr.1.imp fun {_ _} hab ↦ releaseKey_le_fst hab
  have hids_perm : sorted.map ReleaseKey.id ~ JList := by
    simpa [keys, List.map_map, Function.comp_def] using hsort_corr.2.map ReleaseKey.id
  have hnd_sorted : (sorted.map ReleaseKey.id).Nodup := hids_perm.nodup_iff.mpr hnd
  have hsorted_J : ∀ k ∈ sorted,
      k.id ∈ JList.toFinset ∧ k.release = (job k.id).release ∧
        k.deadline = (job k.id).deadline := by
    intro k hk
    have hmem : k ∈ keys := hsort_corr.2.mem_iff.mp hk
    rcases List.mem_map.mp hmem with ⟨j, hj, rfl⟩
    exact ⟨List.mem_toFinset.mpr hj, rfl, rfl⟩
  have hcov_J : ∀ j ∈ JList.toFinset, ∃ k ∈ sorted, k.id = j := by
    intro j hj
    have hj' : j ∈ JList := List.mem_toFinset.mp hj
    have hmem : (⟨(job j).release, (job j).deadline, j⟩ : ReleaseKey) ∈ sorted :=
      hsort_corr.2.mem_iff.mpr (List.mem_map.mpr ⟨j, hj', rfl⟩)
    exact ⟨_, hmem, rfl⟩
  have hev := greedyEventLoop_equiv_online M (computeDPTable M n).ret job JList.toFinset
    hdp_sz (fun r hr ↦ (hdp.1 r hr).2) sorted .leaf 0 false BraunHeap.isBraun_leaf
    BraunHeap.isHeap_leaf (by simp [hlen_sorted]) hsorted_rel hnd_sorted (by simp)
    hsorted_J (by simp) (by simp) ⟨rfl, hcov_J⟩
  have hfin_eq : (sorted.map ReleaseKey.id).toFinset = JList.toFinset := by
    ext j; simp [hids_perm.mem_iff]
  have htime_ev := greedyEventLoop_time_le M (computeDPTable M n).ret n sorted .leaf
    BraunHeap.isBraun_leaf BraunHeap.isHeap_leaf (by simp [hlen_sorted])
  have hret_eq : (greedyTimed M job JList).ret =
      (greedyEventLoop M (computeDPTable M n).ret sorted .leaf).ret := by
    simp only [greedyTimed, ret_bind, n, keys, sorted]
  have htime_eq : (greedyTimed M job JList).time =
      (computeDPTable M n).time + (Cslib.Algorithms.Lean.TimeM.mergeSort keys).time +
        (greedyEventLoop M (computeDPTable M n).ret sorted .leaf).time := by
    simp only [greedyTimed, time_bind, n, keys, sorted, add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hret_eq]
    simpa [hfin_eq] using hev.1
  · rw [hret_eq]
    simpa using hev.2
  · rw [htime_eq, hdp.2]
    have hklen : keys.length = n := List.length_map _
    simp only [hklen, hlen_sorted, BraunHeap.size_leaf, add_zero] at hsort_time htime_ev
    omega

/-- Theorem `thm: agreeable`: when jobs have agreeable deadlines, Algorithm 1 (`algo:greedy`) is a
2-competitive deterministic online algorithm (`greedyOnlineAlg`), and its event-driven `TimeM ℕ`
realization (`greedyTimed`) produces an equal-cost valid schedule in `O(n K + n log n)` time. -/
theorem theorem_agreeable (M : MachineSpec) :
    (greedyOnlineAlg M).IsCompetitiveOn M.capacity M.cost Agreeable 2 ∧
    ∀ (job : ℕ → Job) (JList : List ℕ), JList.Nodup → Agreeable job JList.toFinset →
      IsValidSchedule M.capacity job JList.toFinset (greedyTimed M job JList).ret ∧
      scheduleCost M.cost (greedyTimed M job JList).ret ≤
        2 * optCost M.capacity M.cost job JList.toFinset ∧
      (greedyTimed M job JList).time ≤
        JList.length * M.numTypes + JList.length * Nat.clog 2 JList.length +
          2 * JList.length * (Nat.clog 2 (JList.length + 1) + 7) + 2 := by
  refine ⟨greedy_two_competitive M, ?_⟩
  intro job JList hnd hagree
  obtain ⟨hval, hcost_eq, htime⟩ := greedyTimed_spec M job JList hnd
  have hcomp := ((OnlineAlgorithm.isCompetitiveOn_iff _ _ _ _ _).mp
    (greedy_two_competitive M) job JList.toFinset hagree).2
  exact ⟨hval, hcost_eq.le.trans hcomp, htime⟩

end Papers.arxiv_2402_11109
