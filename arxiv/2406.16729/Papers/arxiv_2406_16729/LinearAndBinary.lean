module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazma Akter Zinnia, Eisuke Hanada,
   "Optimizing Search Strategies: A Study of Two-Pointer Linear Search Implementation",
   arXiv:2406.16729, https://arxiv.org/abs/2406.16729. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16729.Defs
public import Cslib.Algorithms.Lean.Query.Sort.LowerBound
public import CslibFrontier.Algorithms.WordRAM.BinarySearch
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Linear Search, Binary Search, and Sorting Overhead (`arXiv:2406.16729`, §3)

Proves correctness, best/worst/average-case operation counts, and query-complexity bounds for:

* Standard linear search (§3.1, `paper.md:65–76`), including exact equivalence between `TimeM ℕ`
  (`linearSearchM`) and `FreeM ProbeQuery` (`linearSearchQ`).
* 3-way early-exit binary search (§3.2, `paper.md:78–101`) and threshold-probe binary search
  (`binarySearchViaLowerBound`, `binarySearchLowerBoundQ`, `wordRAM_binarySearch_time`) reusing
  `CslibFrontier.Algorithms.Lean.Query.BinarySearch` and
  `CslibFrontier.Algorithms.WordRAM.BinarySearch`.
* Unsorted-input failure of binary search and comparison-based sorting overhead (§3.3,
  `paper.md:103–107`, `sort_query_lowerBound`) reusing `Cslib.Query.IsSort.lowerBound_infinite`.
-/

public section

namespace Papers.arxiv_2406_16729

open Cslib Cslib.Algorithms.Lean Cslib.Query

/-! ## Section 3.1: Linear Search Correctness and Cost -/

/-- Exact characterization of when `linearSearchLoop a x i` returns `some k`: `k` is the smallest
index `≥ i` where `a[k] = x`. -/
theorem linearSearchLoop_eq_some_iff {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (i k : ℕ) :
    (linearSearchLoop a x i).ret = some k ↔
      i ≤ k ∧ ∃ hk : k < a.size, a[k] = x ∧
        ∀ m, i ≤ m → (hm : m < k) → a[m]'(by omega) ≠ x := by
  induction hn : a.size - i generalizing i with
  | zero =>
    have hge : a.size ≤ i := by omega
    rw [linearSearchLoop_of_ge a x hge, TimeM.ret_pure]
    constructor
    · intro h; cases h
    · rintro ⟨hik, hk, _⟩; omega
  | succ d ih =>
    have hi : i < a.size := by omega
    by_cases hax : a[i] = x
    · rw [linearSearchLoop_of_eq a x hi hax]
      constructor
      · intro h
        injection h with hEq
        subst hEq
        exact ⟨le_refl i, hi, hax, fun m hm1 hm2 ↦ by omega⟩
      · rintro ⟨hik, hk, hak, hmin⟩
        rcases eq_or_lt_of_le hik with rfl | hlt
        · rfl
        · exact absurd hax (hmin i (le_refl i) hlt)
    · rw [linearSearchLoop_of_ne a x hi hax]
      dsimp only
      rw [ih (i + 1) (by omega)]
      constructor
      · rintro ⟨hik, hk, hak, hmin⟩
        refine ⟨by omega, hk, hak, fun m hm1 hm2 ↦ ?_⟩
        rcases eq_or_lt_of_le hm1 with rfl | hlt
        · exact hax
        · exact hmin m (by omega) hm2
      · rintro ⟨hik, hk, hak, hmin⟩
        have hne : i ≠ k := fun hEq ↦ hax (hEq ▸ hak)
        refine ⟨by omega, hk, hak, fun m hm1 hm2 ↦ hmin m (by omega) hm2⟩

/-- Exact characterization of when `linearSearchM a x` returns `some k`: `k` is the smallest
index in `a` holding `x` (§3.1, `paper.md:65–76`). -/
theorem linearSearchM_eq_some_iff {α : Type*} [DecidableEq α] (a : Array α) (x : α) (k : ℕ) :
    (linearSearchM a x).ret = some k ↔
      ∃ hk : k < a.size, a[k] = x ∧ ∀ m (hm : m < k), a[m]'(by omega) ≠ x := by
  rw [linearSearchM_eq_loop, linearSearchLoop_eq_some_iff]
  constructor
  · rintro ⟨_, hk, hak, hmin⟩
    exact ⟨hk, hak, fun m hm ↦ hmin m (Nat.zero_le m) hm⟩
  · rintro ⟨hk, hak, hmin⟩
    exact ⟨Nat.zero_le k, hk, hak, fun m _ hm ↦ hmin m hm⟩

/-- Linear search returns `none` iff `x` does not occur anywhere in `a` (arbitrary / unsorted
arrays, `paper.md:28, 167`). -/
theorem linearSearchM_eq_none_iff {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    (linearSearchM a x).ret = none ↔ ∀ k (hk : k < a.size), a[k] ≠ x := by
  classical
  constructor
  · intro hnone k hk hax
    have hex : ∃ m, ∃ hm : m < a.size, a[m] = x := ⟨k, hk, hax⟩
    let k₀ := Nat.find hex
    have hk₀ : ∃ hm : k₀ < a.size, a[k₀] = x := Nat.find_spec hex
    obtain ⟨hk₀_lt, hak₀⟩ := hk₀
    have hmin : ∀ m (hm : m < k₀), a[m]'(by omega) ≠ x := fun m hm hEq ↦
      Nat.find_min hex hm ⟨by omega, hEq⟩
    have hsome : (linearSearchM a x).ret = some k₀ :=
      (linearSearchM_eq_some_iff a x k₀).mpr ⟨hk₀_lt, hak₀, hmin⟩
    rw [hnone] at hsome
    cases hsome
  · intro hnot
    cases hret : (linearSearchM a x).ret with
    | none => rfl
    | some k =>
      obtain ⟨hk, hak, _⟩ := (linearSearchM_eq_some_iff a x k).mp hret
      exact absurd hak (hnot k hk)

/-- Linear search finds a match iff `x` occurs in `a` (works regardless of array ordering,
`paper.md:28, 167`). -/
theorem linearSearchM_isSome_iff {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    (linearSearchM a x).ret.isSome ↔ ∃ k, ∃ hk : k < a.size, a[k] = x := by
  constructor
  · intro h
    cases hret : (linearSearchM a x).ret with
    | none => simp [hret] at h
    | some k =>
      obtain ⟨hk, hak, _⟩ := (linearSearchM_eq_some_iff a x k).mp hret
      exact ⟨k, hk, hak⟩
  · rintro ⟨k, hk, hak⟩
    cases hret : (linearSearchM a x).ret with
    | some _ => rfl
    | none =>
      exact absurd hak ((linearSearchM_eq_none_iff a x).mp hret k hk)

/-- Exact comparison count of `linearSearchLoop a x i` when a match is found at `k`. -/
theorem linearSearchLoop_time_of_eq_some {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    {i k : ℕ} (h : (linearSearchLoop a x i).ret = some k) :
    (linearSearchLoop a x i).time = k + 1 - i := by
  induction hn : a.size - i generalizing i with
  | zero =>
    rw [linearSearchLoop_of_ge a x (by omega), TimeM.ret_pure] at h
    cases h
  | succ d ih =>
    have hi : i < a.size := by omega
    by_cases hax : a[i] = x
    · rw [linearSearchLoop_of_eq a x hi hax] at h ⊢
      injection h with hEq
      subst hEq
      dsimp only
      omega
    · rw [linearSearchLoop_of_ne a x hi hax] at h ⊢
      dsimp only at h ⊢
      have hge : i + 1 ≤ k := by
        obtain ⟨hik, _⟩ := (linearSearchLoop_eq_some_iff a x (i + 1) k).mp h
        exact hik
      have hsub := ih h (by omega)
      omega

/-- Exact comparison count of `linearSearchLoop a x i` when no match is found in `[i, a.size)`. -/
theorem linearSearchLoop_time_of_eq_none {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    {i : ℕ} (h : (linearSearchLoop a x i).ret = none) :
    (linearSearchLoop a x i).time = a.size - i := by
  induction hn : a.size - i generalizing i with
  | zero =>
    rw [linearSearchLoop_of_ge a x (by omega), TimeM.time_pure]
  | succ d ih =>
    have hi : i < a.size := by omega
    by_cases hax : a[i] = x
    · rw [linearSearchLoop_of_eq a x hi hax] at h
      cases h
    · rw [linearSearchLoop_of_ne a x hi hax] at h ⊢
      dsimp only at h ⊢
      have hsub := ih h (by omega)
      omega

/-- When `linearSearchM a x` finds `x` at index `k`, it performs exactly `k + 1` comparisons. -/
theorem linearSearchM_time_of_eq_some {α : Type*} [DecidableEq α] (a : Array α) (x : α) {k : ℕ}
    (h : (linearSearchM a x).ret = some k) :
    (linearSearchM a x).time = k + 1 := by
  rw [linearSearchM_eq_loop] at h ⊢
  simpa using linearSearchLoop_time_of_eq_some a x h

/-- When `x` is absent from `a`, `linearSearchM a x` performs exactly `a.size` comparisons
(worst-case tightness, `paper.md:28, 171`). -/
theorem linearSearchM_time_of_eq_none {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (h : (linearSearchM a x).ret = none) :
    (linearSearchM a x).time = a.size := by
  rw [linearSearchM_eq_loop] at h ⊢
  simpa using linearSearchLoop_time_of_eq_none a x h

/-- Worst-case comparison upper bound: `linearSearchM a x` makes at most `a.size` comparisons
(`O(n)`, `paper.md:28, 171, 174`). -/
theorem linearSearchM_time_le {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    (linearSearchM a x).time ≤ a.size := by
  cases hret : (linearSearchM a x).ret with
  | none =>
    rw [linearSearchM_time_of_eq_none a x hret]
  | some k =>
    obtain ⟨hk, _⟩ := (linearSearchM_eq_some_iff a x k).mp hret
    rw [linearSearchM_time_of_eq_some a x hret]
    omega

/-- Best-case complexity of linear search: if `a[0] = x`, linear search finds `some 0` in `1`
comparison (`O(1)`, `paper.md:20`). -/
theorem linearSearchM_best_case {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (h0 : 0 < a.size) (hax : a[0] = x) :
    (linearSearchM a x).ret = some 0 ∧ (linearSearchM a x).time = 1 := by
  rw [linearSearchM_eq_loop, linearSearchLoop_of_eq a x h0 hax]
  exact ⟨rfl, rfl⟩

/-- On an array with distinct elements (`a.toList.Nodup`), searching for `a[k]` returns `some k`
in exactly `k + 1` comparisons. -/
theorem linearSearchM_of_nodup {α : Type*} [DecidableEq α] (a : Array α) (hnodup : a.toList.Nodup)
    {k : ℕ} (hk : k < a.size) :
    (linearSearchM a a[k]).ret = some k ∧ (linearSearchM a a[k]).time = k + 1 := by
  have hret : (linearSearchM a a[k]).ret = some k := by
    rw [linearSearchM_eq_some_iff]
    refine ⟨hk, rfl, fun m hm hEq ↦ ?_⟩
    have hEq' :
        a.toList[m]'(by simpa using Nat.lt_trans hm hk) =
          a.toList[k]'(by simpa using hk) := by
      simpa [Array.getElem_toList] using hEq
    have hidx : m = k := (List.Nodup.getElem_inj_iff hnodup).mp hEq'
    omega
  exact ⟨hret, linearSearchM_time_of_eq_some a a[k] hret⟩

/-- Total comparisons of `linearSearchM` summed over all target positions `k : Fin a.size` in a
distinct-element array equals `a.size * (a.size + 1) / 2` (giving average `(n + 1) / 2 = O(n)`,
`paper.md:20`). -/
theorem linearSearchM_sum_time_of_nodup {α : Type*} [DecidableEq α] (a : Array α)
    (hnodup : a.toList.Nodup) :
    2 * ∑ k : Fin a.size, (linearSearchM a a[k.1]).time = a.size * (a.size + 1) := by
  have hterm : ∀ k : Fin a.size, (linearSearchM a a[k.1]).time = k.1 + 1 := fun k ↦
    (linearSearchM_of_nodup a hnodup k.2).2
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) a.size, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul, mul_one]
  rcases hsz : a.size with _ | n
  · simp
  · have hid := Finset.sum_range_id_mul_two (n + 1)
    have hmul : 2 * (∑ x ∈ Finset.range (n + 1), x + (n + 1)) =
        (∑ x ∈ Finset.range (n + 1), x) * 2 + 2 * (n + 1) := by omega
    rw [hmul, hid]
    have hrew : (n + 1) * n + 2 * (n + 1) = (n + 1) * (n + 1 + 1) := by
      rw [Nat.mul_comm 2 (n + 1), ← Nat.mul_add]
    simpa [Nat.add_sub_cancel] using hrew

/-- Equivalence between `linearSearchQLoop` and `linearSearchLoop` on `arrayEqOracle`. -/
theorem linearSearchQLoop_eq_loop {α : Type*} [DecidableEq α] (a : Array α) (x : α) (i : ℕ) :
    (linearSearchQLoop a.size i).eval (arrayEqOracle a x) = (linearSearchLoop a x i).ret ∧
      (linearSearchQLoop a.size i).countQueries (arrayEqOracle a x) =
        (linearSearchLoop a x i).time := by
  induction hn : a.size - i generalizing i with
  | zero =>
    have hge : a.size ≤ i := by omega
    rw [linearSearchQLoop_of_ge a.size hge, linearSearchLoop_of_ge a x hge]
    simp [FreeM.eval_pure, FreeM.countQueries_pure]
  | succ d ih =>
    have hi : i < a.size := by omega
    rw [linearSearchQLoop_of_lt a.size hi]
    simp only [FreeM.eval_bind, ProbeQuery.eval_ask, arrayEqOracle_probe, arrayEqTest_of_lt a x hi,
      FreeM.countQueries_bind, FreeM.countQueries_lift]
    by_cases hax : a[i] = x
    · rw [linearSearchLoop_of_eq a x hi hax]
      simp [hax, FreeM.eval_pure, FreeM.countQueries_pure]
    · rw [linearSearchLoop_of_ne a x hi hax]
      obtain ⟨heval, hcnt⟩ := ih (i + 1) (by omega)
      simp [hax, heval, hcnt]

/-- `linearSearchQ` matches `linearSearchM` on both return value and exact comparison count. -/
theorem linearSearchQ_eq_linearSearchM {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    (linearSearchQ a.size).eval (arrayEqOracle a x) = (linearSearchM a x).ret ∧
      (linearSearchQ a.size).countQueries (arrayEqOracle a x) = (linearSearchM a x).time := by
  rw [linearSearchQ_eq_loop, linearSearchM_eq_loop]
  exact linearSearchQLoop_eq_loop a x 0

/-- Helper relating `linearSearchQLoop` on any oracle `t` to its membership behavior on `[i, n)`. -/
private theorem linearSearchQLoop_spec (n : ℕ) (t : ℕ → Bool) (i : ℕ) :
    (∀ k, (linearSearchQLoop n i).eval (ProbeQuery.oracleOf t) = some k →
        i ≤ k ∧ k < n ∧ t k = true) ∧
      (∀ k, i ≤ k → k < n → t k = true →
        ((linearSearchQLoop n i).eval (ProbeQuery.oracleOf t)).isSome) ∧
      (linearSearchQLoop n i).countQueries (ProbeQuery.oracleOf t) ≤ n - i := by
  induction hn : n - i generalizing i with
  | zero =>
    have hge : n ≤ i := by omega
    rw [linearSearchQLoop_of_ge n hge]
    refine ⟨fun k hk ↦ ?_, fun k hk1 hk2 _ ↦ by omega, ?_⟩
    · simp [FreeM.eval_pure] at hk
    · simp [FreeM.countQueries_pure]
  | succ d ih =>
    have hi : i < n := by omega
    rw [linearSearchQLoop_of_lt n hi]
    simp only [FreeM.eval_bind, ProbeQuery.eval_ask, ProbeQuery.oracleOf_probe,
      FreeM.countQueries_bind, FreeM.countQueries_lift]
    by_cases hti : t i = true
    · refine ⟨fun k hk ↦ ?_, fun _ _ _ _ ↦ by simp [hti, FreeM.eval_pure], ?_⟩
      · simp only [hti, ↓reduceIte, FreeM.eval_pure, Option.some.injEq] at hk
        subst hk
        exact ⟨le_refl i, hi, hti⟩
      · simp only [hti, ↓reduceIte, FreeM.countQueries_pure, Nat.add_zero]
        omega
    · have htif : t i = false := Bool.eq_false_iff.mpr hti
      obtain ⟨hsound, hcomp, hcnt⟩ := ih (i + 1) (by omega)
      refine ⟨fun k hk ↦ ?_, fun k hk1 hk2 htk ↦ ?_, ?_⟩
      · simp only [htif, Bool.false_eq_true, ↓reduceIte] at hk
        obtain ⟨h1, h2, h3⟩ := hsound k hk
        exact ⟨by omega, h2, h3⟩
      · simp only [htif, Bool.false_eq_true, ↓reduceIte]
        have hne : i ≠ k := fun hEq ↦ hti (hEq ▸ htk)
        exact hcomp k (by omega) hk2 htk
      · simp only [htif, Bool.false_eq_true, ↓reduceIte]
        omega

/-- Standard linear search `linearSearchQ` is a valid unsorted-array search algorithm. -/
theorem linearSearchQ_isUnsortedSearchAlg : IsUnsortedSearchAlg linearSearchQ where
  sound n t k hk := by
    rw [linearSearchQ_eq_loop] at hk
    obtain ⟨_, hkn, htk⟩ := (linearSearchQLoop_spec n t 0).1 k hk
    exact ⟨hkn, htk⟩
  complete n t k hkn htk := by
    rw [linearSearchQ_eq_loop]
    exact (linearSearchQLoop_spec n t 0).2.1 k (Nat.zero_le k) hkn htk

/-- Query upper bound for linear search: at most `n` queries on arrays of length `≤ n`
(`Cslib.Query.UpperBound`). -/
theorem linearSearchQ_upperBound : UpperBound linearSearchQ id id := by
  refine UpperBound.of_pointwise monotone_id (fun oracle n ↦ ?_)
  have hEq : (fun {ι} (q : ProbeQuery ι) ↦ oracle q) =
      fun {ι} (q : ProbeQuery ι) ↦ ProbeQuery.oracleOf (fun i ↦ oracle (.probe i)) q := by
    funext ι q
    cases q
    rfl
  change (linearSearchQ n).countQueries (fun {ι} q ↦ oracle q) ≤ n
  rw [hEq, linearSearchQ_eq_loop]
  simpa using (linearSearchQLoop_spec n (fun i ↦ oracle (.probe i)) 0).2.2

/-- Query lower bound for linear search: for every `n`, the all-false oracle forces `n` queries
(`Cslib.Query.LowerBound`). -/
theorem linearSearchQ_lowerBound : LowerBound linearSearchQ id id := by
  intro n
  refine ⟨n, le_refl n, arrayEqOracle (Array.replicate n false) true, ?_⟩
  have hcnt := (linearSearchQ_eq_linearSearchM (Array.replicate n false) true).2
  have hsize : (Array.replicate n false).size = n := Array.size_replicate
  rw [hsize] at hcnt
  rw [hcnt]
  have hnone : (linearSearchM (Array.replicate n false) true).ret = none := by
    rw [linearSearchM_eq_none_iff]
    intro k hk
    simp
  rw [linearSearchM_time_of_eq_none _ _ hnone, hsize]
  exact le_refl n

/-! ## Section 3.2: Binary Search Correctness and Cost -/

/-- Equivalence between `a.toList.Pairwise (· ≤ ·)` and index monotonicity of `a`. -/
theorem pairwise_le_iff_monotone {α : Type*} [Preorder α] (a : Array α) :
    a.toList.Pairwise (· ≤ ·) ↔
      ∀ i j (hi : i < a.size) (hj : j < a.size), i ≤ j → a[i] ≤ a[j] := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · exact h i j (by simpa using hi) (by simpa using hj) hlt
  · intro h i j hi hj hlt
    exact h i j (by simpa using hi) (by simpa using hj) (Nat.le_of_lt hlt)

/-- Soundness of `binarySearchLoop`: any index returned holds `x` and lies inside `[lo, hi)`. -/
theorem binarySearchLoop_sound {α : Type*} [LinearOrder α] (a : Array α) (x : α)
    (lo hi k : ℕ) (hret : (binarySearchLoop a x lo hi).ret = some k) :
    lo ≤ k ∧ k < hi ∧ ∃ hk : k < a.size, a[k] = x := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    by_cases hval : lo < hi ∧ hi ≤ a.size
    · set mid := (lo + (hi - 1)) / 2
      have hmid : mid < a.size := by omega
      rcases lt_trichotomy a[mid] x with hgt | heq | hlt
      · rw [binarySearchLoop_of_gt a x hval hgt] at hret
        dsimp only at hret
        obtain ⟨h1, h2, hk, hak⟩ := ih (hi - (mid + 1)) (by omega) (mid + 1) hi hret rfl
        exact ⟨by omega, h2, hk, hak⟩
      · rw [binarySearchLoop_of_eq a x hval heq] at hret
        injection hret with hEq
        subst hEq
        exact ⟨by omega, by omega, hmid, heq⟩
      · rw [binarySearchLoop_of_lt a x hval hlt] at hret
        dsimp only at hret
        obtain ⟨h1, h2, hk, hak⟩ := ih (mid - lo) (by omega) lo mid hret rfl
        exact ⟨h1, by omega, hk, hak⟩
    · rw [binarySearchLoop_of_not_valid a x hval, TimeM.ret_pure] at hret
      cases hret

/-- Soundness of `binarySearchM`: any index returned is in bounds and holds `x` (§3.2). -/
theorem binarySearchM_sound {α : Type*} [LinearOrder α] (a : Array α) (x : α) {k : ℕ}
    (hret : (binarySearchM a x).ret = some k) :
    ∃ hk : k < a.size, a[k] = x := by
  rw [binarySearchM_eq_loop] at hret
  exact (binarySearchLoop_sound a x 0 a.size k hret).2.2

/-- Completeness of `binarySearchLoop` on sorted arrays: if `a[k] = x` with `lo ≤ k < hi`, then
`binarySearchLoop a x lo hi` finds a match. -/
theorem binarySearchLoop_complete {α : Type*} [LinearOrder α] (a : Array α) (x : α)
    (hsort : a.toList.Pairwise (· ≤ ·)) (lo hi : ℕ) (hhi : hi ≤ a.size)
    {k : ℕ} (hlo : lo ≤ k) (hkh : k < hi) (hak : a[k]'(by omega) = x) :
    (binarySearchLoop a x lo hi).ret.isSome := by
  have hmono := (pairwise_le_iff_monotone a).mp hsort
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    have hval : lo < hi ∧ hi ≤ a.size := ⟨by omega, hhi⟩
    set mid := (lo + (hi - 1)) / 2
    have hmid : mid < a.size := by omega
    rcases lt_trichotomy a[mid] x with hgt | heq | hlt
    · rw [binarySearchLoop_of_gt a x hval hgt]
      have hmid_lt_k : mid < k := by
        by_contra hnot
        have hkm : k ≤ mid := Nat.le_of_not_lt hnot
        have hle : a[k]'(by omega) ≤ a[mid] := hmono k mid (by omega) hmid hkm
        rw [hak] at hle
        exact not_lt_of_ge hle hgt
      exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi hhi (by omega) hkh hak rfl
    · rw [binarySearchLoop_of_eq a x hval heq]
      rfl
    · rw [binarySearchLoop_of_lt a x hval hlt]
      have hk_lt_mid : k < mid := by
        by_contra hnot
        have hmk : mid ≤ k := Nat.le_of_not_lt hnot
        have hle : a[mid] ≤ a[k]'(by omega) := hmono mid k hmid (by omega) hmk
        rw [hak] at hle
        exact not_lt_of_ge hle hlt
      exact ih (mid - lo) (by omega) lo mid (by omega) hlo hk_lt_mid hak rfl

/-- Correctness of §3.2 binary search on sorted arrays (`paper.md:78–101, 167`). -/
theorem binarySearchM_isSome_iff {α : Type*} [LinearOrder α] (a : Array α) (x : α)
    (hsort : a.toList.Pairwise (· ≤ ·)) :
    (binarySearchM a x).ret.isSome ↔ ∃ k, ∃ hk : k < a.size, a[k] = x := by
  constructor
  · intro h
    cases hret : (binarySearchM a x).ret with
    | none => simp [hret] at h
    | some k => exact ⟨k, binarySearchM_sound a x hret⟩
  · rintro ⟨k, hk, hak⟩
    rw [binarySearchM_eq_loop]
    exact binarySearchLoop_complete a x hsort 0 a.size (le_refl a.size) (Nat.zero_le k) hk hak

/-- Binary search fails on unsorted arrays (`paper.md:21, 105, 167`): on `#[2, 1]`, searching for
`1` returns `none` even though `#[2, 1][1] = 1`. -/
theorem binarySearchM_unsorted_counterexample :
    (#[2, 1] : Array ℕ)[1] = 1 ∧ (binarySearchM (#[2, 1] : Array ℕ) 1).ret = none := by
  refine ⟨rfl, ?_⟩
  rw [binarySearchM_eq_loop]
  have hsz : (#[2, 1] : Array ℕ).size = 2 := rfl
  rw [hsz]
  have hstep1 := binarySearchLoop_of_lt (#[2, 1] : Array ℕ) 1 (lo := 0) (hi := 2)
    (by decide) (by decide)
  have hstep2 := binarySearchLoop_of_not_valid (#[2, 1] : Array ℕ) 1 (lo := 0) (hi := 0) (by decide)
  rw [hstep1]
  change (binarySearchLoop (#[2, 1] : Array ℕ) 1 0 0).ret = none
  rw [hstep2, TimeM.ret_pure]

/-- Best-case complexity of binary search: if `x` is at the initial midpoint `(a.size - 1) / 2`,
binary search terminates in `1` iteration (`O(1)`, `paper.md:20`). -/
theorem binarySearchM_best_case {α : Type*} [LinearOrder α] (a : Array α) (x : α)
    (h0 : 0 < a.size) (hmid : a[(a.size - 1) / 2]'(by omega) = x) :
    (binarySearchM a x).ret = some ((a.size - 1) / 2) ∧ (binarySearchM a x).time = 1 := by
  rw [binarySearchM_eq_loop]
  have heq := binarySearchLoop_of_eq a x (lo := 0) (hi := a.size) ⟨h0, le_refl a.size⟩
    (by simpa using hmid)
  simpa using congrArg (fun m ↦ (m.ret, m.time)) heq

/-- Helper inequality: if `0 < k'` and `2 * k' ≤ k`, then `Nat.log 2 k' + 1 ≤ Nat.log 2 k`. -/
private theorem log2_add_one_le_of_two_mul_le {k' k : ℕ} (hpos : 0 < k') (h2 : 2 * k' ≤ k) :
    Nat.log 2 k' + 1 ≤ Nat.log 2 k := by
  have hmul : Nat.log 2 (k' * 2) = Nat.log 2 k' + 1 :=
    Nat.log_mul_base (b := 2) (by decide) (Nat.ne_of_gt hpos)
  rw [← hmul]
  exact Nat.log_mono_right (by omega)

/-- Worst-case iteration bound for `binarySearchLoop` on `[lo, hi)`: at most
`Nat.log 2 (hi - lo) + 1` iterations when `lo < hi ≤ a.size`, and `0` otherwise. -/
theorem binarySearchLoop_time_le {α : Type*} [LinearOrder α] (a : Array α) (x : α)
    (lo hi : ℕ) :
    (binarySearchLoop a x lo hi).time ≤
      if lo < hi ∧ hi ≤ a.size then Nat.log 2 (hi - lo) + 1 else 0 := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    subst hn
    by_cases hval : lo < hi ∧ hi ≤ a.size
    · rw [ite_eq_left hval]
      let mid := (lo + (hi - 1)) / 2
      have hmid : mid < a.size := by omega
      rcases lt_trichotomy a[mid] x with hgt | heq | hlt
      · rw [binarySearchLoop_of_gt a x hval hgt]
        change 1 + (binarySearchLoop a x (mid + 1) hi).time ≤ Nat.log 2 (hi - lo) + 1
        have hsub := ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl
        by_cases hsubv : mid + 1 < hi ∧ hi ≤ a.size
        · rw [ite_eq_left hsubv] at hsub
          have hlog := log2_add_one_le_of_two_mul_le (k' := hi - (mid + 1)) (k := hi - lo)
            (by omega) (by omega)
          omega
        · rw [ite_eq_right hsubv] at hsub
          omega
      · rw [binarySearchLoop_of_eq a x hval heq]
        dsimp only
        omega
      · rw [binarySearchLoop_of_lt a x hval hlt]
        change 1 + (binarySearchLoop a x lo mid).time ≤ Nat.log 2 (hi - lo) + 1
        have hsub := ih (mid - lo) (by omega) lo mid rfl
        by_cases hsubv : lo < mid ∧ mid ≤ a.size
        · rw [ite_eq_left hsubv] at hsub
          have hlog := log2_add_one_le_of_two_mul_le (k' := mid - lo) (k := hi - lo)
            (by omega) (by omega)
          omega
        · rw [ite_eq_right hsubv] at hsub
          omega
    · rw [ite_eq_right hval, binarySearchLoop_of_not_valid a x hval, TimeM.time_pure]

/-- Worst-case iteration bound for §3.2 binary search: at most `Nat.log 2 a.size + 1` iterations
(`O(log n)`, `paper.md:20, 171, 174`), and `0` on empty arrays. -/
theorem binarySearchM_time_le {α : Type*} [LinearOrder α] (a : Array α) (x : α) :
    (binarySearchM a x).time ≤ if a.size = 0 then 0 else Nat.log 2 a.size + 1 := by
  rw [binarySearchM_eq_loop]
  have h := binarySearchLoop_time_le a x 0 a.size
  by_cases h0 : a.size = 0
  · simp only [h0, lt_self_iff_false, false_and, ↓reduceIte] at h
    simp only [h0, ↓reduceIte]
    exact h
  · have hpos : 0 < a.size := Nat.pos_of_ne_zero h0
    simp only [hpos, le_refl, and_self, ↓reduceIte, Nat.sub_zero] at h
    simp only [h0, ↓reduceIte]
    exact h

/-- Tightness of the binary search worst-case bound: when `x` exceeds every element in `[lo, hi)`,
`binarySearchLoop` performs exactly `Nat.log 2 (hi - lo) + 1` iterations. -/
theorem binarySearchLoop_time_eq_of_gt_all {α : Type*} [LinearOrder α] (a : Array α) (x : α)
    (lo hi : ℕ) (hval : lo < hi ∧ hi ≤ a.size)
    (hgt : ∀ k (hk : k < a.size), lo ≤ k → k < hi → a[k] < x) :
    (binarySearchLoop a x lo hi).time = Nat.log 2 (hi - lo) + 1 := by
  induction hn : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    subst hn
    let mid := (lo + (hi - 1)) / 2
    have hmid : mid < a.size := by omega
    have hmid_gt : a[mid] < x := hgt mid hmid (by omega) (by omega)
    rw [binarySearchLoop_of_gt a x hval hmid_gt]
    change 1 + (binarySearchLoop a x (mid + 1) hi).time = Nat.log 2 (hi - lo) + 1
    by_cases hlen : hi - lo = 1
    · have hinv : ¬ (mid + 1 < hi ∧ hi ≤ a.size) := by omega
      rw [binarySearchLoop_of_not_valid a x hinv, TimeM.time_pure, hlen]
      simp
    · have hlen2 : 2 ≤ hi - lo := by omega
      have hsubv : mid + 1 < hi ∧ hi ≤ a.size := ⟨by omega, hval.2⟩
      have hsub := ih (hi - (mid + 1)) (by omega) (mid + 1) hi hsubv
        (fun k hk h1 h2 ↦ hgt k hk (by omega) h2) rfl
      rw [hsub]
      have hdiv : hi - (mid + 1) = (hi - lo) / 2 := by omega
      rw [hdiv]
      have hlog : Nat.log 2 (hi - lo) = Nat.log 2 ((hi - lo) / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by decide) hlen2
      omega

/-- Worst-case tightness for §3.2 binary search: for every `n ≥ 1`, searching for `n` in
`#[0, 1, ..., n - 1]` takes exactly `Nat.log 2 n + 1` iterations. -/
theorem binarySearchM_worst_case_tight {n : ℕ} (hn : 0 < n) :
    (binarySearchM (Array.ofFn (fun i : Fin n ↦ i.1)) n).time = Nat.log 2 n + 1 := by
  rw [binarySearchM_eq_loop]
  have hsize : (Array.ofFn (fun i : Fin n ↦ i.1)).size = n := Array.size_ofFn
  have h := binarySearchLoop_time_eq_of_gt_all (Array.ofFn (fun i : Fin n ↦ i.1)) n 0
    (Array.ofFn (fun i : Fin n ↦ i.1)).size ⟨by omega, le_refl _⟩ (fun k hk _ _ ↦ by
      simp only [Array.getElem_ofFn]
      omega)
  simpa [hsize] using h

/-- Average-case upper bound for §3.2 binary search: summed over all `k : Fin a.size`, the total
number of iterations is at most `a.size * (Nat.log 2 a.size + 1)` (giving average `O(log n)`,
`paper.md:20`). -/
theorem binarySearchM_sum_time_le {α : Type*} [LinearOrder α] (a : Array α) :
    ∑ k : Fin a.size, (binarySearchM a a[k.1]).time ≤ a.size * (Nat.log 2 a.size + 1) := by
  calc
    ∑ k : Fin a.size, (binarySearchM a a[k.1]).time
        ≤ ∑ _k : Fin a.size, (Nat.log 2 a.size + 1) := by
          refine Finset.sum_le_sum (fun k _ ↦ ?_)
          have h := binarySearchM_time_le a a[k.1]
          split_ifs at h
          · omega
          · exact h
    _ = a.size * (Nat.log 2 a.size + 1) := by
          simp

/-! ## Bridge to `CslibFrontier` Threshold-Probe & WordRAM Binary Search -/

/-- `arrayLtTest a x` is antitone on `[0, a.size)` whenever `a` is sorted. -/
theorem arrayLtTest_antitone {α : Type*} [LinearOrder α] (a : Array α) (x : α)
    (hsort : a.toList.Pairwise (· ≤ ·)) :
    ∀ m m', 0 ≤ m → m ≤ m' → m' < a.size →
      arrayLtTest a x m' = true → arrayLtTest a x m = true := by
  intro m m' _ hmm' hm' hm't
  have hm : m < a.size := Nat.lt_of_le_of_lt hmm' hm'
  rw [arrayLtTest_of_lt a x hm', decide_eq_true_iff] at hm't
  rw [arrayLtTest_of_lt a x hm, decide_eq_true_iff]
  exact lt_of_le_of_lt ((pairwise_le_iff_monotone a).mp hsort m m' hm hm' hmm') hm't

/-- Correctness of `binarySearchViaLowerBound` on sorted arrays, proved directly via
`Cslib.Algorithms.Lean.lowerBound_spec`. -/
theorem binarySearchViaLowerBound_isSome_iff {α : Type*} [LinearOrder α] (a : Array α) (x : α)
    (hsort : a.toList.Pairwise (· ≤ ·)) :
    (binarySearchViaLowerBound a x).isSome ↔ ∃ k, ∃ hk : k < a.size, a[k] = x := by
  have hspec := lowerBound_spec (arrayLtTest a x) (lo := 0) (hi := a.size)
    (arrayLtTest_antitone a x hsort)
  set k := lowerBound (arrayLtTest a x) 0 a.size
  rw [binarySearchViaLowerBound_eq]
  dsimp only
  change (if hk : k < a.size then if a[k] = x then some k else none else none).isSome ↔ _
  constructor
  · intro h
    by_cases hk : k < a.size
    · rw [dite_eq_left hk] at h
      by_cases hax : a[k] = x
      · exact ⟨k, hk, hax⟩
      · simp [hax] at h
    · rw [dite_eq_right hk] at h
      simp at h
  · rintro ⟨j, hj, haj⟩
    have hkj : k ≤ j := by
      by_contra hnot
      have hjk : j < k := Nat.lt_of_not_ge hnot
      have hlt := hspec.2.2.1 j (Nat.zero_le j) hjk
      rw [arrayLtTest_of_lt a x hj, decide_eq_true_iff, haj] at hlt
      exact lt_irrefl x hlt
    have hk : k < a.size := Nat.lt_of_le_of_lt hkj hj
    have hnotlt : ¬ (a[k] < x) := by
      have hfalse := hspec.2.2.2 k (le_refl k) hk
      rw [arrayLtTest_of_lt a x hk, decide_eq_false_iff_not] at hfalse
      exact hfalse
    have hle : a[k] ≤ x := by
      rw [← haj]
      exact (pairwise_le_iff_monotone a).mp hsort k j hk hj hkj
    have hax : a[k] = x := le_antisymm hle (le_of_not_gt hnotlt)
    rw [dite_eq_left hk, ite_eq_left hax]
    rfl

/-- Query upper bound for `binarySearchLowerBoundQ`: at most `Nat.log 2 n + 1` threshold probes,
directly reusing `Cslib.Query.countQueries_lowerBoundQ_le`. -/
theorem binarySearchLowerBoundQ_upperBound :
    UpperBound binarySearchLowerBoundQ id (fun n ↦ Nat.log 2 n + 1) := by
  refine UpperBound.of_pointwise (fun _ _ h ↦ Nat.add_le_add_right (Nat.log_mono_right h) 1)
    (fun oracle n ↦ ?_)
  rw [binarySearchLowerBoundQ_eq]
  simpa using countQueries_lowerBoundQ_le oracle 0 n

/-- WordRAM binary search execution guarantee on sorted `List ℕ`, directly recalling
`Cslib.Algorithms.WordRAM.BinarySearch.lowerBoundProgram_computesListInTime`. -/
theorem wordRAM_binarySearch_time :
    Cslib.Algorithms.WordRAM.BinarySearch.lowerBoundProgram.ComputesListInTime
      (fun _ (I : Cslib.Algorithms.WordRAM.BinarySearch.LowerBoundInput) ↦ I.encode)
      (fun I _ ↦ 13 * (Nat.log 2 I.arr.length + 1) + 14)
      (fun I w ↦ Cslib.WordRAM.Fits w (I.arr.length + 3))
      (fun I ↦ [I.result]) :=
  Cslib.Algorithms.WordRAM.BinarySearch.lowerBoundProgram_computesListInTime

/-! ## Section 3.3: Comparison Sorting Overhead for Unsorted Data -/

/-- Comparison-sorting query lower bound (§3.3, `paper.md:21, 105`), directly recalling
`Cslib.Query.IsSort.lowerBound_infinite`: sorting an unsorted array of length `n` before binary
search requires at least `Nat.clog 2 (Nat.factorial n)` comparisons in the worst case. -/
theorem sort_query_lowerBound {α : Type} [Infinite α]
    {sort : List α → FreeM (LEQuery α) (List α)} (hs : IsSort sort) :
    LowerBound sort List.length (fun n ↦ Nat.clog 2 (Nat.factorial n)) :=
  hs.lowerBound_infinite

/-- For every `n ≥ 4`, `2 ^ n < n!`, so the comparison-sorting lower bound
`Nat.clog 2 (n!)` already strictly exceeds linear search's worst-case cost `n` (§3.3,
`paper.md:105`). -/
theorem linear_lt_sort_lowerBound {n : ℕ} (hn : 4 ≤ n) :
    n < Nat.clog 2 (Nat.factorial n) := by
  have hpow : 2 ^ n < Nat.factorial n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [Nat.pow_succ, Nat.factorial_succ]
      have h2 : 2 ≤ m + 1 := by omega
      calc
        2 ^ m * 2 < Nat.factorial m * 2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
        _ ≤ Nat.factorial m * (m + 1) := Nat.mul_le_mul_left _ h2
        _ = (m + 1) * Nat.factorial m := Nat.mul_comm _ _
  by_contra hle
  have hle' : Nat.clog 2 (Nat.factorial n) ≤ n := Nat.le_of_not_lt hle
  have hfac : Nat.factorial n ≤ 2 ^ n := (Nat.clog_le_iff_le_pow (by decide)).mp hle'
  omega

end Papers.arxiv_2406_16729
