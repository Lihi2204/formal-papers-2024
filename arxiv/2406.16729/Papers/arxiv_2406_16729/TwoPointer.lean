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
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Two-Pointer Linear Search: Correctness and Exact Cost Analysis (`arXiv:2406.16729`, §4)

Proves soundness, completeness on arbitrary (possibly unsorted) arrays, model equivalences,
best/worst/average-case exact loop-iteration and element-comparison counts, and duplicate-search
correctness for the proposed two-pointer linear search algorithm of §4.1–§4.2 (`paper.md:109–156`).

## Main results

* `twoPointerSearchM_isSome_iff`, `twoPointerSearchM_eq_none_iff`: full correctness on arbitrary
  (unsorted) arrays.
* `twoPointerSearchM_best_case_left`, `twoPointerSearchM_best_case_right`: `O(1)` (`1` iteration)
  at either endpoint `0` or `n - 1` (`paper.md:21, 153, 264`).
* `twoPointerSearchM_time_le`, `twoPointerSearchM_time_of_eq_none`: exact worst-case loop
  iterations `⌈n / 2⌉ = (n + 1) / 2` (`O(n)`, `paper.md:154`).
* `twoPointerSearchM_of_nodup`, `twoPointerSearchM_sum_time_of_nodup`: exact iteration count
  `min k (n - 1 - k) + 1` and exact uniform sum `⌊(n + 1)² / 4⌋` (`paper.md:155`).
* `twoPointerSearchCmpM_time_le`, `twoPointerSearchCmpM_time_of_eq_none`,
  `twoPointerSearchCmpM_of_nodup`, `twoPointerSearchCmpM_sum_time_of_nodup`: exact element
  equality comparison counts, proving worst-case `n` and uniform sum `n * (n + 1) / 2`
  (identical to standard linear search).
* `twoPointerSearchQ_isUnsortedSearchAlg`, `twoPointerSearchQ_upperBound`,
  `twoPointerSearchQ_lowerBound`: `Cslib.Query` bounds (`n` queries tight).
* `twoPointerSearchAllM_mem_iff`, `twoPointerSearchAllM_nodup`,
  `twoPointerSearchAllM_length_eq_count`, `twoPointerSearchAllM_time`: correctness and exact
  `(n + 1) / 2` iteration count of the §4.1 duplicate-collecting scan.
-/

public section

namespace Papers.arxiv_2406_16729

open Cslib Cslib.Algorithms.Lean Cslib.Query

/-! ## Correctness of Two-Pointer Single-Target Search (§4.2) -/

/-- Soundness of `twoPointerLoop`: any returned index `k` lies in `[i, j]` and satisfies
`a[k] = x`. -/
theorem twoPointerLoop_sound {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (i j k : ℕ) (hret : (twoPointerLoop a x i j).ret = some k) :
    i ≤ k ∧ k ≤ j ∧ ∃ hk : k < a.size, a[k] = x := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    by_cases hval : i ≤ j ∧ j < a.size
    · by_cases hl : a[i]'(by omega) = x
      · rw [twoPointerLoop_of_left_eq a x hval hl] at hret
        injection hret with hEq
        subst hEq
        exact ⟨le_refl i, hval.1, by omega, hl⟩
      · rcases eq_or_lt_of_le hval.1 with rfl | hij
        · rw [twoPointerLoop_of_eq_ne a x hval.2 hl] at hret
          cases hret
        · by_cases hr : a[j]'(hval.2) = x
          · rw [twoPointerLoop_of_right_eq a x hij hval.2 hl hr] at hret
            injection hret with hEq
            subst hEq
            exact ⟨Nat.le_of_lt hij, le_refl j, hval.2, hr⟩
          · rw [twoPointerLoop_of_ne_ne a x hij hval.2 hl hr] at hret
            dsimp only at hret
            obtain ⟨h1, h2, hk, hak⟩ :=
              ih ((j - 1) + 1 - (i + 1)) (by omega) (i + 1) (j - 1) hret rfl
            exact ⟨by omega, by omega, hk, hak⟩
    · rw [twoPointerLoop_of_not_valid a x hval, TimeM.ret_pure] at hret
      cases hret

/-- Completeness of `twoPointerLoop` on `[i, j]`: if `i ≤ k ≤ j < a.size` and `a[k] = x`, then
`twoPointerLoop a x i j` finds a match (works without any ordering assumption). -/
theorem twoPointerLoop_complete {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (i j k : ℕ) (hik : i ≤ k) (hkj : k ≤ j) (hj : j < a.size) (hak : a[k]'(by omega) = x) :
    (twoPointerLoop a x i j).ret.isSome := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    have hval : i ≤ j ∧ j < a.size := ⟨le_trans hik hkj, hj⟩
    by_cases hl : a[i]'(by omega) = x
    · rw [twoPointerLoop_of_left_eq a x hval hl]
      rfl
    · rcases eq_or_lt_of_le hval.1 with rfl | hij
      · have hEq : k = i := by omega
        subst hEq
        exact absurd hak hl
      · by_cases hr : a[j]'hj = x
        · rw [twoPointerLoop_of_right_eq a x hij hj hl hr]
          rfl
        · rw [twoPointerLoop_of_ne_ne a x hij hj hl hr]
          have hne_l : i ≠ k := fun hEq ↦ hl (hEq ▸ hak)
          have hne_r : j ≠ k := fun hEq ↦ hr (hEq ▸ hak)
          exact ih ((j - 1) + 1 - (i + 1)) (by omega) (i + 1) (j - 1)
            (by omega) (by omega) (by omega) hak rfl

/-- Soundness of `twoPointerSearchM`: any returned index holds `x`. -/
theorem twoPointerSearchM_sound {α : Type*} [DecidableEq α] (a : Array α) (x : α) {k : ℕ}
    (hret : (twoPointerSearchM a x).ret = some k) :
    ∃ hk : k < a.size, a[k] = x := by
  by_cases h0 : a.size = 0
  · rw [twoPointerSearchM_empty a x h0, TimeM.ret_pure] at hret
    cases hret
  · rw [twoPointerSearchM_of_pos a x (Nat.pos_of_ne_zero h0)] at hret
    exact (twoPointerLoop_sound a x 0 (a.size - 1) k hret).2.2

/-- Full correctness of `twoPointerSearchM` on arbitrary (sorted or unsorted) arrays
(`paper.md:21, 142–149, 167, 264`). -/
theorem twoPointerSearchM_isSome_iff {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    (twoPointerSearchM a x).ret.isSome ↔ ∃ k, ∃ hk : k < a.size, a[k] = x := by
  constructor
  · intro h
    cases hret : (twoPointerSearchM a x).ret with
    | none => simp [hret] at h
    | some k => exact ⟨k, twoPointerSearchM_sound a x hret⟩
  · rintro ⟨k, hk, hak⟩
    have hpos : 0 < a.size := by omega
    rw [twoPointerSearchM_of_pos a x hpos]
    exact twoPointerLoop_complete a x 0 (a.size - 1) k (Nat.zero_le k) (by omega) (by omega) hak

/-- `twoPointerSearchM` returns `none` iff `x` does not occur anywhere in `a`. -/
theorem twoPointerSearchM_eq_none_iff {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    (twoPointerSearchM a x).ret = none ↔ ∀ k (hk : k < a.size), a[k] ≠ x := by
  constructor
  · intro hnone k hk hax
    have hsome : (twoPointerSearchM a x).ret.isSome :=
      (twoPointerSearchM_isSome_iff a x).mpr ⟨k, hk, hax⟩
    simp [hnone] at hsome
  · intro hnot
    cases hret : (twoPointerSearchM a x).ret with
    | none => rfl
    | some k =>
      obtain ⟨hk, hak⟩ := twoPointerSearchM_sound a x hret
      exact absurd hak (hnot k hk)

/-! ## Agreement Across Iteration, Comparison, and Query Models -/

/-- `twoPointerCmpLoop` returns the exact same index as `twoPointerLoop`. -/
theorem twoPointerCmpLoop_ret_eq {α : Type*} [DecidableEq α] (a : Array α) (x : α) (i j : ℕ) :
    (twoPointerCmpLoop a x i j).ret = (twoPointerLoop a x i j).ret := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    by_cases hval : i ≤ j ∧ j < a.size
    · by_cases hl : a[i]'(by omega) = x
      · rw [twoPointerCmpLoop_of_left_eq a x hval hl, twoPointerLoop_of_left_eq a x hval hl]
      · rcases eq_or_lt_of_le hval.1 with rfl | hij
        · rw [twoPointerCmpLoop_of_eq_ne a x hval.2 hl, twoPointerLoop_of_eq_ne a x hval.2 hl]
        · by_cases hr : a[j]'(hval.2) = x
          · rw [twoPointerCmpLoop_of_right_eq a x hij hval.2 hl hr,
              twoPointerLoop_of_right_eq a x hij hval.2 hl hr]
          · rw [twoPointerCmpLoop_of_ne_ne a x hij hval.2 hl hr,
              twoPointerLoop_of_ne_ne a x hij hval.2 hl hr]
            exact ih ((j - 1) + 1 - (i + 1)) (by omega) (i + 1) (j - 1) rfl
    · rw [twoPointerCmpLoop_of_not_valid a x hval, twoPointerLoop_of_not_valid a x hval]

/-- `twoPointerSearchCmpM` and `twoPointerSearchM` produce identical return values. -/
theorem twoPointerSearchCmpM_ret_eq {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    (twoPointerSearchCmpM a x).ret = (twoPointerSearchM a x).ret := by
  by_cases h0 : a.size = 0
  · rw [twoPointerSearchCmpM_empty a x h0, twoPointerSearchM_empty a x h0]
  · rw [twoPointerSearchCmpM_of_pos a x (Nat.pos_of_ne_zero h0),
      twoPointerSearchM_of_pos a x (Nat.pos_of_ne_zero h0)]
    exact twoPointerCmpLoop_ret_eq a x 0 (a.size - 1)

/-- `twoPointerQLoop` agrees with `twoPointerCmpLoop` on both return value and exact comparison
count under `arrayEqOracle`. -/
theorem twoPointerQLoop_eq_cmpLoop {α : Type*} [DecidableEq α] (a : Array α) (x : α) (i j : ℕ) :
    (twoPointerQLoop a.size i j).eval (arrayEqOracle a x) = (twoPointerCmpLoop a x i j).ret ∧
      (twoPointerQLoop a.size i j).countQueries (arrayEqOracle a x) =
        (twoPointerCmpLoop a x i j).time := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    by_cases hval : i ≤ j ∧ j < a.size
    · rcases eq_or_lt_of_le hval.1 with rfl | hij
      · rw [twoPointerQLoop_of_eq a.size hval.2]
        simp only [FreeM.eval_bind, ProbeQuery.eval_ask, arrayEqOracle_probe,
          arrayEqTest_of_lt a x hval.2, FreeM.countQueries_bind, FreeM.countQueries_lift]
        by_cases hl : a[i]'(hval.2) = x
        · rw [twoPointerCmpLoop_of_left_eq a x hval hl]
          simp [hl, FreeM.eval_pure, FreeM.countQueries_pure]
        · rw [twoPointerCmpLoop_of_eq_ne a x hval.2 hl]
          simp [hl, FreeM.eval_pure, FreeM.countQueries_pure]
      · rw [twoPointerQLoop_of_lt a.size hij hval.2]
        simp only [FreeM.eval_bind, ProbeQuery.eval_ask, arrayEqOracle_probe,
          arrayEqTest_of_lt a x (by omega : i < a.size), FreeM.countQueries_bind,
          FreeM.countQueries_lift]
        by_cases hl : a[i]'(by omega) = x
        · rw [twoPointerCmpLoop_of_left_eq a x hval hl]
          simp [hl, FreeM.eval_pure, FreeM.countQueries_pure]
        · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind,
            ProbeQuery.eval_ask, arrayEqOracle_probe, arrayEqTest_of_lt a x hval.2,
            FreeM.countQueries_bind, FreeM.countQueries_lift]
          by_cases hr : a[j]'(hval.2) = x
          · rw [twoPointerCmpLoop_of_right_eq a x hij hval.2 hl hr]
            simp [hr, FreeM.eval_pure, FreeM.countQueries_pure]
          · rw [twoPointerCmpLoop_of_ne_ne a x hij hval.2 hl hr]
            obtain ⟨heval, hcnt⟩ :=
              ih ((j - 1) + 1 - (i + 1)) (by omega) (i + 1) (j - 1) rfl
            simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, heval, hcnt, true_and]
            omega
    · rw [twoPointerQLoop_of_not_valid a.size hval, twoPointerCmpLoop_of_not_valid a x hval]
      simp [FreeM.eval_pure, FreeM.countQueries_pure]

/-- `twoPointerSearchQ` matches `twoPointerSearchCmpM` on return value and comparison count. -/
theorem twoPointerSearchQ_eq_cmpM {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    (twoPointerSearchQ a.size).eval (arrayEqOracle a x) = (twoPointerSearchCmpM a x).ret ∧
      (twoPointerSearchQ a.size).countQueries (arrayEqOracle a x) =
        (twoPointerSearchCmpM a x).time := by
  by_cases h0 : a.size = 0
  · rw [h0, twoPointerSearchQ_zero, twoPointerSearchCmpM_empty a x h0]
    simp [FreeM.eval_pure, FreeM.countQueries_pure]
  · have hpos : 0 < a.size := Nat.pos_of_ne_zero h0
    rw [twoPointerSearchQ_of_pos hpos, twoPointerSearchCmpM_of_pos a x hpos]
    exact twoPointerQLoop_eq_cmpLoop a x 0 (a.size - 1)

/-! ## Loop-Iteration Complexity of `twoPointerSearchM` (§4.2) -/

/-- Best case (left endpoint): if `a[0] = x`, two-pointer search finds `some 0` in `1` iteration
(`O(1)`, `paper.md:21, 153, 264`). -/
theorem twoPointerSearchM_best_case_left {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (h0 : 0 < a.size) (hax : a[0] = x) :
    (twoPointerSearchM a x).ret = some 0 ∧ (twoPointerSearchM a x).time = 1 := by
  rw [twoPointerSearchM_of_pos a x h0]
  rw [twoPointerLoop_of_left_eq a x ⟨Nat.zero_le _, by omega⟩ hax]
  exact ⟨rfl, rfl⟩

/-- Best case (right endpoint): if `a[a.size - 1] = x`, two-pointer search finishes in `1`
iteration (`O(1)`, `paper.md:21, 153, 264`). -/
theorem twoPointerSearchM_best_case_right {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (h0 : 0 < a.size) (hax : a[a.size - 1]'(by omega) = x) :
    (twoPointerSearchM a x).time = 1 := by
  rw [twoPointerSearchM_of_pos a x h0]
  by_cases hl : a[0] = x
  · rw [twoPointerLoop_of_left_eq a x ⟨Nat.zero_le _, by omega⟩ hl]
  · rcases eq_or_lt_of_le (Nat.zero_le (a.size - 1)) with hEq | hij
    · have h0' : a.size - 1 = 0 := hEq.symm
      exact absurd (by simpa [h0'] using hax) hl
    · rw [twoPointerLoop_of_right_eq a x hij (by omega) hl hax]

/-- Worst-case loop-iteration upper bound on `[i, j]`: at most `(j - i) / 2 + 1` iterations when
`i ≤ j < a.size`, and `0` otherwise. -/
theorem twoPointerLoop_time_le {α : Type*} [DecidableEq α] (a : Array α) (x : α) (i j : ℕ) :
    (twoPointerLoop a x i j).time ≤ if i ≤ j ∧ j < a.size then (j - i) / 2 + 1 else 0 := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    by_cases hval : i ≤ j ∧ j < a.size
    · rw [ite_eq_left hval]
      by_cases hl : a[i]'(by omega) = x
      · rw [twoPointerLoop_of_left_eq a x hval hl]
        dsimp only
        omega
      · rcases eq_or_lt_of_le hval.1 with rfl | hij
        · rw [twoPointerLoop_of_eq_ne a x hval.2 hl]
          dsimp only
          omega
        · by_cases hr : a[j]'(hval.2) = x
          · rw [twoPointerLoop_of_right_eq a x hij hval.2 hl hr]
            dsimp only
            omega
          · rw [twoPointerLoop_of_ne_ne a x hij hval.2 hl hr]
            dsimp only
            have hsub := ih ((j - 1) + 1 - (i + 1)) (by omega) (i + 1) (j - 1) rfl
            by_cases hsubv : i + 1 ≤ j - 1 ∧ j - 1 < a.size
            · rw [ite_eq_left hsubv] at hsub
              omega
            · rw [ite_eq_right hsubv] at hsub
              omega
    · rw [ite_eq_right hval, twoPointerLoop_of_not_valid a x hval, TimeM.time_pure]

/-- Worst-case loop-iteration upper bound for `twoPointerSearchM`: at most `(a.size + 1) / 2`
iterations (`⌈n / 2⌉`, `O(n)`, `paper.md:154`). -/
theorem twoPointerSearchM_time_le {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    (twoPointerSearchM a x).time ≤ (a.size + 1) / 2 := by
  by_cases h0 : a.size = 0
  · rw [twoPointerSearchM_empty a x h0, TimeM.time_pure, h0]
    decide
  · have hpos : 0 < a.size := Nat.pos_of_ne_zero h0
    rw [twoPointerSearchM_of_pos a x hpos]
    have h := twoPointerLoop_time_le a x 0 (a.size - 1)
    have hval : 0 ≤ a.size - 1 ∧ a.size - 1 < a.size := ⟨Nat.zero_le _, by omega⟩
    rw [ite_eq_left hval] at h
    omega

/-- Exact loop-iteration count of `twoPointerLoop` when no match occurs in `[i, j]`. -/
theorem twoPointerLoop_time_of_eq_none {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    {i j : ℕ} (hval : i ≤ j ∧ j < a.size) (hnone : (twoPointerLoop a x i j).ret = none) :
    (twoPointerLoop a x i j).time = (j - i) / 2 + 1 := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    by_cases hl : a[i]'(by omega) = x
    · rw [twoPointerLoop_of_left_eq a x hval hl] at hnone
      cases hnone
    · rcases eq_or_lt_of_le hval.1 with rfl | hij
      · rw [twoPointerLoop_of_eq_ne a x hval.2 hl]
        simp
      · by_cases hr : a[j]'(hval.2) = x
        · rw [twoPointerLoop_of_right_eq a x hij hval.2 hl hr] at hnone
          cases hnone
        · rw [twoPointerLoop_of_ne_ne a x hij hval.2 hl hr] at hnone ⊢
          dsimp only at hnone ⊢
          by_cases hsubv : i + 1 ≤ j - 1
          · have hsub := ih ((j - 1) + 1 - (i + 1)) (by omega) ⟨hsubv, by omega⟩ hnone rfl
            omega
          · rw [twoPointerLoop_of_not_valid a x (by omega), TimeM.time_pure]
            omega

/-- Worst-case tightness: when `x ∉ a`, `twoPointerSearchM` performs exactly `(a.size + 1) / 2`
loop iterations (`⌈n / 2⌉`, half the `n` iterations of linear search for `n ≥ 2`). -/
theorem twoPointerSearchM_time_of_eq_none {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (hnone : (twoPointerSearchM a x).ret = none) :
    (twoPointerSearchM a x).time = (a.size + 1) / 2 := by
  by_cases h0 : a.size = 0
  · rw [twoPointerSearchM_empty a x h0, TimeM.time_pure, h0]
    decide
  · have hpos : 0 < a.size := Nat.pos_of_ne_zero h0
    rw [twoPointerSearchM_of_pos a x hpos] at hnone ⊢
    have h := twoPointerLoop_time_of_eq_none a x ⟨Nat.zero_le _, by omega⟩ hnone
    omega

/-- Exact loop-iteration count of `twoPointerLoop` for a unique match `k` inside `[i, j]`:
`min (k - i) (j - k) + 1`. -/
theorem twoPointerLoop_of_unique {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (i j k : ℕ) (hik : i ≤ k) (hkj : k ≤ j) (hj : j < a.size) (hak : a[k]'(by omega) = x)
    (huniq : ∀ m (hm : m < a.size), i ≤ m → m ≤ j → a[m] = x → m = k) :
    (twoPointerLoop a x i j).ret = some k ∧
      (twoPointerLoop a x i j).time = min (k - i) (j - k) + 1 := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    have hval : i ≤ j ∧ j < a.size := ⟨le_trans hik hkj, hj⟩
    by_cases hki : k = i
    · subst hki
      rw [twoPointerLoop_of_left_eq a x hval hak]
      exact ⟨rfl, by simp⟩
    · have hl : a[i]'(by omega) ≠ x :=
        fun hEq ↦ hki (huniq i (by omega) (le_refl i) hval.1 hEq).symm
      have hij : i < j := by omega
      by_cases hkjEq : k = j
      · subst hkjEq
        rw [twoPointerLoop_of_right_eq a x hij hj hl hak]
        exact ⟨rfl, by simp⟩
      · have hr : a[j]'hj ≠ x := fun hEq ↦ hkjEq (huniq j hj hval.1 (le_refl j) hEq).symm
        rw [twoPointerLoop_of_ne_ne a x hij hj hl hr]
        obtain ⟨hret, htime⟩ := ih ((j - 1) + 1 - (i + 1)) (by omega) (i + 1) (j - 1)
          (by omega) (by omega) (by omega) hak
          (fun m hm h1 h2 hEq ↦ huniq m hm (by omega) (by omega) hEq) rfl
        refine ⟨hret, ?_⟩
        dsimp only
        omega

/-- On a distinct-element array (`a.toList.Nodup`), searching for `a[k]` returns `some k` in
exactly `min k (a.size - 1 - k) + 1` loop iterations. -/
theorem twoPointerSearchM_of_nodup {α : Type*} [DecidableEq α] (a : Array α)
    (hnodup : a.toList.Nodup) {k : ℕ} (hk : k < a.size) :
    (twoPointerSearchM a a[k]).ret = some k ∧
      (twoPointerSearchM a a[k]).time = min k (a.size - 1 - k) + 1 := by
  have hpos : 0 < a.size := by omega
  rw [twoPointerSearchM_of_pos a a[k] hpos]
  have huniq : ∀ m (hm : m < a.size), 0 ≤ m → m ≤ a.size - 1 → a[m] = a[k] → m = k := by
    intro m hm _ _ hEq
    have hEq' : a.toList[m]'(by simpa using hm) = a.toList[k]'(by simpa using hk) := by
      simpa [Array.getElem_toList] using hEq
    exact (List.Nodup.getElem_inj_iff hnodup).mp hEq'
  simpa using twoPointerLoop_of_unique a a[k] 0 (a.size - 1) k (Nat.zero_le k) (by omega)
    (by omega) rfl huniq

/-- Closed-form sum of endpoint distances plus one:
`∑ k ∈ range n, (min k (n - 1 - k) + 1) = (n + 1) ^ 2 / 4`. -/
private theorem sum_range_min_dist (n : ℕ) :
    ∑ k ∈ Finset.range n, (min k (n - 1 - k) + 1) = (n + 1) ^ 2 / 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hlast : min (m + 1) (m + 2 - 1 - (m + 1)) + 1 = 1 := by omega
      have hfirst : min 0 (m + 2 - 1 - 0) + 1 = 1 := by omega
      rw [hlast, hfirst]
      have hmid :
          ∑ k ∈ Finset.range m, (min (k + 1) (m + 2 - 1 - (k + 1)) + 1) =
            ∑ k ∈ Finset.range m, ((min k (m - 1 - k) + 1) + 1) := by
        refine Finset.sum_congr rfl (fun k hk ↦ ?_)
        have hkm : k < m := Finset.mem_range.mp hk
        omega
      rw [hmid, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        ih m (by omega)]
      have hsq : (m + 2 + 1) ^ 2 = (m + 1) ^ 2 + 4 * (m + 2) := by
        have h1 : m + 2 + 1 = (m + 1) + 2 := by omega
        rw [h1, add_sq]
        omega
      rw [hsq, Nat.add_mul_div_left _ _ (by decide : 0 < 4)]
      omega

/-- Exact uniform average-case loop-iteration sum for `twoPointerSearchM` on a distinct-element
array: `∑ k : Fin a.size, (twoPointerSearchM a a[k]).time = (a.size + 1) ^ 2 / 4` (`paper.md:155`).
For every `a.size ≥ 2`, this is strictly less than linear search's `a.size * (a.size + 1) / 2`. -/
theorem twoPointerSearchM_sum_time_of_nodup {α : Type*} [DecidableEq α] (a : Array α)
    (hnodup : a.toList.Nodup) :
    ∑ k : Fin a.size, (twoPointerSearchM a a[k.1]).time = (a.size + 1) ^ 2 / 4 := by
  have hterm : ∀ k : Fin a.size,
      (twoPointerSearchM a a[k.1]).time = min k.1 (a.size - 1 - k.1) + 1 :=
    fun k ↦ (twoPointerSearchM_of_nodup a hnodup k.2).2
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ min k (a.size - 1 - k) + 1) a.size]
  exact sum_range_min_dist a.size

/-! ## Element-Comparison Complexity of `twoPointerSearchCmpM` and `twoPointerSearchQ` -/

/-- Best-case element comparisons for two-pointer search: at most `2` comparisons (`1` for the left
endpoint, `2` for the right endpoint when `a[0] ≠ x`; `O(1)`). -/
theorem twoPointerSearchCmpM_best_case {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (h0 : 0 < a.size) (hax : a[0] = x ∨ a[a.size - 1]'(by omega) = x) :
    (twoPointerSearchCmpM a x).time ≤ 2 := by
  rw [twoPointerSearchCmpM_of_pos a x h0]
  by_cases hl : a[0] = x
  · rw [twoPointerCmpLoop_of_left_eq a x ⟨Nat.zero_le _, by omega⟩ hl]
    decide
  · have hr : a[a.size - 1]'(by omega) = x := hax.resolve_left hl
    rcases eq_or_lt_of_le (Nat.zero_le (a.size - 1)) with hEq | hij
    · have h0' : a.size - 1 = 0 := hEq.symm
      exact absurd (by simpa [h0'] using hr) hl
    · rw [twoPointerCmpLoop_of_right_eq a x hij (by omega) hl hr]

/-- Worst-case element-comparison upper bound on `[i, j]`: at most `j + 1 - i` comparisons when
`i ≤ j < a.size`, and `0` otherwise. -/
theorem twoPointerCmpLoop_time_le {α : Type*} [DecidableEq α] (a : Array α) (x : α) (i j : ℕ) :
    (twoPointerCmpLoop a x i j).time ≤ if i ≤ j ∧ j < a.size then j + 1 - i else 0 := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    by_cases hval : i ≤ j ∧ j < a.size
    · rw [ite_eq_left hval]
      by_cases hl : a[i]'(by omega) = x
      · rw [twoPointerCmpLoop_of_left_eq a x hval hl]
        dsimp only
        omega
      · rcases eq_or_lt_of_le hval.1 with rfl | hij
        · rw [twoPointerCmpLoop_of_eq_ne a x hval.2 hl]
          dsimp only
          omega
        · by_cases hr : a[j]'(hval.2) = x
          · rw [twoPointerCmpLoop_of_right_eq a x hij hval.2 hl hr]
            dsimp only
            omega
          · rw [twoPointerCmpLoop_of_ne_ne a x hij hval.2 hl hr]
            dsimp only
            have hsub := ih ((j - 1) + 1 - (i + 1)) (by omega) (i + 1) (j - 1) rfl
            by_cases hsubv : i + 1 ≤ j - 1 ∧ j - 1 < a.size
            · rw [ite_eq_left hsubv] at hsub
              omega
            · rw [ite_eq_right hsubv] at hsub
              omega
    · rw [ite_eq_right hval, twoPointerCmpLoop_of_not_valid a x hval, TimeM.time_pure]

/-- Worst-case element-comparison upper bound for `twoPointerSearchCmpM`: at most `a.size`
comparisons. -/
theorem twoPointerSearchCmpM_time_le {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    (twoPointerSearchCmpM a x).time ≤ a.size := by
  by_cases h0 : a.size = 0
  · rw [twoPointerSearchCmpM_empty a x h0, TimeM.time_pure, h0]
  · have hpos : 0 < a.size := Nat.pos_of_ne_zero h0
    rw [twoPointerSearchCmpM_of_pos a x hpos]
    have h := twoPointerCmpLoop_time_le a x 0 (a.size - 1)
    have hval : 0 ≤ a.size - 1 ∧ a.size - 1 < a.size := ⟨Nat.zero_le _, by omega⟩
    rw [ite_eq_left hval] at h
    omega

/-- Exact element-comparison count of `twoPointerCmpLoop` when no match occurs in `[i, j]`. -/
theorem twoPointerCmpLoop_time_of_eq_none {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    {i j : ℕ} (hval : i ≤ j ∧ j < a.size) (hnone : (twoPointerCmpLoop a x i j).ret = none) :
    (twoPointerCmpLoop a x i j).time = j + 1 - i := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    by_cases hl : a[i]'(by omega) = x
    · rw [twoPointerCmpLoop_of_left_eq a x hval hl] at hnone
      cases hnone
    · rcases eq_or_lt_of_le hval.1 with rfl | hij
      · rw [twoPointerCmpLoop_of_eq_ne a x hval.2 hl]
        dsimp only
        omega
      · by_cases hr : a[j]'(hval.2) = x
        · rw [twoPointerCmpLoop_of_right_eq a x hij hval.2 hl hr] at hnone
          cases hnone
        · rw [twoPointerCmpLoop_of_ne_ne a x hij hval.2 hl hr] at hnone ⊢
          dsimp only at hnone ⊢
          by_cases hsubv : i + 1 ≤ j - 1
          · have hsub := ih ((j - 1) + 1 - (i + 1)) (by omega) ⟨hsubv, by omega⟩ hnone rfl
            omega
          · rw [twoPointerCmpLoop_of_not_valid a x (by omega), TimeM.time_pure]
            omega

/-- Worst-case element-comparison tightness: when `x ∉ a`, `twoPointerSearchCmpM` performs
exactly `a.size` element comparisons (identical to standard linear search). -/
theorem twoPointerSearchCmpM_time_of_eq_none {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (hnone : (twoPointerSearchCmpM a x).ret = none) :
    (twoPointerSearchCmpM a x).time = a.size := by
  by_cases h0 : a.size = 0
  · rw [twoPointerSearchCmpM_empty a x h0, TimeM.time_pure, h0]
  · have hpos : 0 < a.size := Nat.pos_of_ne_zero h0
    rw [twoPointerSearchCmpM_of_pos a x hpos] at hnone ⊢
    have h := twoPointerCmpLoop_time_of_eq_none a x ⟨Nat.zero_le _, by omega⟩ hnone
    omega

/-- Exact element-comparison count of `twoPointerCmpLoop` for a unique match `k` inside `[i, j]`. -/
theorem twoPointerCmpLoop_of_unique {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (i j k : ℕ) (hik : i ≤ k) (hkj : k ≤ j) (hj : j < a.size) (hak : a[k]'(by omega) = x)
    (huniq : ∀ m (hm : m < a.size), i ≤ m → m ≤ j → a[m] = x → m = k) :
    (twoPointerCmpLoop a x i j).time =
      if k - i ≤ j - k then 2 * (k - i) + 1 else 2 * (j - k) + 2 := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    have hval : i ≤ j ∧ j < a.size := ⟨le_trans hik hkj, hj⟩
    by_cases hki : k = i
    · subst hki
      rw [twoPointerCmpLoop_of_left_eq a x hval hak]
      simp
    · have hl : a[i]'(by omega) ≠ x :=
        fun hEq ↦ hki (huniq i (by omega) (le_refl i) hval.1 hEq).symm
      have hij : i < j := by omega
      by_cases hkjEq : k = j
      · subst hkjEq
        rw [twoPointerCmpLoop_of_right_eq a x hij hj hl hak]
        dsimp only
        split_ifs <;> omega
      · have hr : a[j]'hj ≠ x := fun hEq ↦ hkjEq (huniq j hj hval.1 (le_refl j) hEq).symm
        rw [twoPointerCmpLoop_of_ne_ne a x hij hj hl hr]
        dsimp only
        have hsub := ih ((j - 1) + 1 - (i + 1)) (by omega) (i + 1) (j - 1)
          (by omega) (by omega) (by omega) hak
          (fun m hm h1 h2 hEq ↦ huniq m hm (by omega) (by omega) hEq) rfl
        rw [hsub]
        split_ifs <;> omega

/-- On a distinct-element array (`a.toList.Nodup`), `twoPointerSearchCmpM a a[k]` performs
`2 * k + 1` comparisons when `2 * k ≤ a.size - 1` (left half) and `2 * (a.size - 1 - k) + 2`
comparisons when `2 * k > a.size - 1` (right half). -/
theorem twoPointerSearchCmpM_of_nodup {α : Type*} [DecidableEq α] (a : Array α)
    (hnodup : a.toList.Nodup) {k : ℕ} (hk : k < a.size) :
    (twoPointerSearchCmpM a a[k]).time =
      if 2 * k ≤ a.size - 1 then 2 * k + 1 else 2 * (a.size - 1 - k) + 2 := by
  have hpos : 0 < a.size := by omega
  rw [twoPointerSearchCmpM_of_pos a a[k] hpos]
  have huniq : ∀ m (hm : m < a.size), 0 ≤ m → m ≤ a.size - 1 → a[m] = a[k] → m = k := by
    intro m hm _ _ hEq
    have hEq' : a.toList[m]'(by simpa using hm) = a.toList[k]'(by simpa using hk) := by
      simpa [Array.getElem_toList] using hEq
    exact (List.Nodup.getElem_inj_iff hnodup).mp hEq'
  have h := twoPointerCmpLoop_of_unique a a[k] 0 (a.size - 1) k (Nat.zero_le k) (by omega)
    (by omega) rfl huniq
  rw [h]
  split_ifs <;> omega

/-- Closed-form sum of two-pointer element-comparison ranks over `range n`:
`2 * ∑ k ∈ range n, cmpRank n k = n * (n + 1)` (the two-pointer probe order is a bijection on
`{1, ..., n}`). -/
private theorem sum_range_twoPointer_cmp (n : ℕ) :
    2 * ∑ k ∈ Finset.range n,
        (if 2 * k ≤ n - 1 then 2 * k + 1 else 2 * (n - 1 - k) + 2) =
      n * (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hlast :
          (if 2 * (m + 1) ≤ m + 2 - 1 then 2 * (m + 1) + 1
            else 2 * (m + 2 - 1 - (m + 1)) + 2) = 2 := by
        split_ifs <;> omega
      have hfirst :
          (if 2 * 0 ≤ m + 2 - 1 then 2 * 0 + 1 else 2 * (m + 2 - 1 - 0) + 2) = 1 := by
        split_ifs <;> omega
      rw [hlast, hfirst]
      have hmid :
          ∑ k ∈ Finset.range m,
              (if 2 * (k + 1) ≤ m + 2 - 1 then 2 * (k + 1) + 1
                else 2 * (m + 2 - 1 - (k + 1)) + 2) =
            ∑ k ∈ Finset.range m,
              ((if 2 * k ≤ m - 1 then 2 * k + 1 else 2 * (m - 1 - k) + 2) + 2) := by
        refine Finset.sum_congr rfl (fun k hk ↦ ?_)
        have hkm : k < m := Finset.mem_range.mp hk
        split_ifs <;> omega
      rw [hmid, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hih := ih m (by omega)
      have hstep : m * (m + 1) + 4 * m + 6 = (m + 2) * (m + 2 + 1) := by
        have h1 : (m + 2) * (m + 2 + 1) = m * (m + 1) + 4 * m + 6 := by
          calc
            (m + 2) * (m + 2 + 1) = (m + 2) * (m + 3) := rfl
            _ = m * m + 5 * m + 6 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
              omega
            _ = m * (m + 1) + 4 * m + 6 := by
              rw [Nat.mul_add]
              omega
        exact h1.symm
      omega

/-- Exact uniform average-case element-comparison sum for `twoPointerSearchCmpM` on a
distinct-element array: `2 * ∑ k : Fin a.size, (twoPointerSearchCmpM a a[k]).time =
a.size * (a.size + 1)`, matching standard linear search identically. -/
theorem twoPointerSearchCmpM_sum_time_of_nodup {α : Type*} [DecidableEq α] (a : Array α)
    (hnodup : a.toList.Nodup) :
    2 * ∑ k : Fin a.size, (twoPointerSearchCmpM a a[k.1]).time = a.size * (a.size + 1) := by
  have hterm : ∀ k : Fin a.size,
      (twoPointerSearchCmpM a a[k.1]).time =
        if 2 * k.1 ≤ a.size - 1 then 2 * k.1 + 1 else 2 * (a.size - 1 - k.1) + 2 :=
    fun k ↦ twoPointerSearchCmpM_of_nodup a hnodup k.2
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ if 2 * k ≤ a.size - 1 then 2 * k + 1 else 2 * (a.size - 1 - k) + 2) a.size]
  exact sum_range_twoPointer_cmp a.size

/-- Direct specification of `twoPointerQLoop` against any Boolean probe predicate `t`. -/
private theorem twoPointerQLoop_spec (n : ℕ) (t : ℕ → Bool) (i j : ℕ) :
    (∀ k, (twoPointerQLoop n i j).eval (ProbeQuery.oracleOf t) = some k →
        i ≤ k ∧ k ≤ j ∧ k < n ∧ t k = true) ∧
      (∀ k, i ≤ k → k ≤ j → j < n → t k = true →
        ((twoPointerQLoop n i j).eval (ProbeQuery.oracleOf t)).isSome) ∧
      (twoPointerQLoop n i j).countQueries (ProbeQuery.oracleOf t) ≤
        if i ≤ j ∧ j < n then j + 1 - i else 0 := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    by_cases hval : i ≤ j ∧ j < n
    · rcases eq_or_lt_of_le hval.1 with rfl | hij
      · rw [twoPointerQLoop_of_eq n hval.2]
        simp only [FreeM.eval_bind, ProbeQuery.eval_ask, ProbeQuery.oracleOf_probe,
          FreeM.countQueries_bind, FreeM.countQueries_lift, ite_eq_left hval]
        by_cases hti : t i = true
        · refine ⟨fun k hk ↦ ?_, fun _ _ _ _ _ ↦ by simp [hti, FreeM.eval_pure], ?_⟩
          · simp only [hti, ↓reduceIte, FreeM.eval_pure, Option.some.injEq] at hk
            subst hk
            exact ⟨le_refl i, le_refl i, hval.2, hti⟩
          · simp only [hti, ↓reduceIte, FreeM.countQueries_pure, Nat.add_zero]
            omega
        · have htif : t i = false := Bool.eq_false_iff.mpr hti
          refine ⟨fun k hk ↦ ?_, fun k hk1 hk2 _ htk ↦ ?_, ?_⟩
          · simp [htif, FreeM.eval_pure] at hk
          · have hEq : k = i := by omega
            subst hEq
            exact absurd htk hti
          · simp only [htif, Bool.false_eq_true, ↓reduceIte, FreeM.countQueries_pure, Nat.add_zero]
            omega
      · rw [twoPointerQLoop_of_lt n hij hval.2]
        simp only [FreeM.eval_bind, ProbeQuery.eval_ask, ProbeQuery.oracleOf_probe,
          FreeM.countQueries_bind, FreeM.countQueries_lift, ite_eq_left hval]
        by_cases hti : t i = true
        · refine ⟨fun k hk ↦ ?_, fun _ _ _ _ _ ↦ by simp [hti, FreeM.eval_pure], ?_⟩
          · simp only [hti, ↓reduceIte, FreeM.eval_pure, Option.some.injEq] at hk
            subst hk
            exact ⟨le_refl i, Nat.le_of_lt hij, by omega, hti⟩
          · simp only [hti, ↓reduceIte, FreeM.countQueries_pure, Nat.add_zero]
            omega
        · have htif : t i = false := Bool.eq_false_iff.mpr hti
          simp only [htif, Bool.false_eq_true, ↓reduceIte, FreeM.eval_bind, ProbeQuery.eval_ask,
            ProbeQuery.oracleOf_probe, FreeM.countQueries_bind, FreeM.countQueries_lift]
          by_cases htj : t j = true
          · refine ⟨fun k hk ↦ ?_, fun _ _ _ _ _ ↦ by simp [htj, FreeM.eval_pure], ?_⟩
            · simp only [htj, ↓reduceIte, FreeM.eval_pure, Option.some.injEq] at hk
              subst hk
              exact ⟨Nat.le_of_lt hij, le_refl j, hval.2, htj⟩
            · simp only [htj, ↓reduceIte, FreeM.countQueries_pure, Nat.add_zero]
              omega
          · have htjf : t j = false := Bool.eq_false_iff.mpr htj
            simp only [htjf, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hsound, hcomp, hcnt⟩ :=
              ih ((j - 1) + 1 - (i + 1)) (by omega) (i + 1) (j - 1) rfl
            refine ⟨fun k hk ↦ ?_, fun k hk1 hk2 _ htk ↦ ?_, ?_⟩
            · obtain ⟨h1, h2, h3, h4⟩ := hsound k hk
              exact ⟨by omega, by omega, h3, h4⟩
            · have hne_l : k ≠ i := fun hEq ↦ hti (hEq ▸ htk)
              have hne_r : k ≠ j := fun hEq ↦ htj (hEq ▸ htk)
              exact hcomp k (by omega) (by omega) (by omega) htk
            · split_ifs at hcnt <;> omega
    · rw [twoPointerQLoop_of_not_valid n hval, ite_eq_right hval]
      refine ⟨fun k hk ↦ ?_, fun k hk1 hk2 hj _ ↦ ?_, ?_⟩
      · simp [FreeM.eval_pure] at hk
      · exact absurd ⟨le_trans hk1 hk2, hj⟩ hval
      · simp [FreeM.countQueries_pure]

/-- Two-pointer search `twoPointerSearchQ` satisfies the unsorted-array search specification
`IsUnsortedSearchAlg`. -/
theorem twoPointerSearchQ_isUnsortedSearchAlg : IsUnsortedSearchAlg twoPointerSearchQ where
  sound n t k hk := by
    by_cases h0 : n = 0
    · rw [h0, twoPointerSearchQ_zero, FreeM.eval_pure] at hk
      cases hk
    · have hpos : 0 < n := Nat.pos_of_ne_zero h0
      rw [twoPointerSearchQ_of_pos hpos] at hk
      obtain ⟨_, _, hkn, htk⟩ := (twoPointerQLoop_spec n t 0 (n - 1)).1 k hk
      exact ⟨hkn, htk⟩
  complete n t k hkn htk := by
    have hpos : 0 < n := by omega
    rw [twoPointerSearchQ_of_pos hpos]
    exact (twoPointerQLoop_spec n t 0 (n - 1)).2.1 k (Nat.zero_le k) (by omega) (by omega) htk

/-- Query upper bound for two-pointer search: at most `n` element queries on arrays of length
`≤ n` (`Cslib.Query.UpperBound`). -/
theorem twoPointerSearchQ_upperBound : UpperBound twoPointerSearchQ id id := by
  refine UpperBound.of_pointwise monotone_id (fun oracle n ↦ ?_)
  have hEq : (fun {ι} (q : ProbeQuery ι) ↦ oracle q) =
      fun {ι} (q : ProbeQuery ι) ↦ ProbeQuery.oracleOf (fun i ↦ oracle (.probe i)) q := by
    funext ι q
    cases q
    rfl
  change (twoPointerSearchQ n).countQueries (fun {ι} q ↦ oracle q) ≤ n
  rw [hEq]
  by_cases h0 : n = 0
  · rw [h0, twoPointerSearchQ_zero, FreeM.countQueries_pure]
  · have hpos : 0 < n := Nat.pos_of_ne_zero h0
    rw [twoPointerSearchQ_of_pos hpos]
    have h := (twoPointerQLoop_spec n (fun i ↦ oracle (.probe i)) 0 (n - 1)).2.2
    have hval : 0 ≤ n - 1 ∧ n - 1 < n := ⟨Nat.zero_le _, by omega⟩
    rw [ite_eq_left hval] at h
    exact le_trans h (by omega)

/-- Query lower bound for two-pointer search: for every `n`, the all-false oracle forces `n`
element queries (`Cslib.Query.LowerBound`). -/
theorem twoPointerSearchQ_lowerBound : LowerBound twoPointerSearchQ id id := by
  intro n
  refine ⟨n, le_refl n, arrayEqOracle (Array.replicate n false) true, ?_⟩
  have hcnt := (twoPointerSearchQ_eq_cmpM (Array.replicate n false) true).2
  have hsize : (Array.replicate n false).size = n := Array.size_replicate
  rw [hsize] at hcnt
  rw [hcnt]
  have hnone : (twoPointerSearchCmpM (Array.replicate n false) true).ret = none := by
    rw [twoPointerSearchCmpM_ret_eq, twoPointerSearchM_eq_none_iff]
    intro k hk
    simp
  rw [twoPointerSearchCmpM_time_of_eq_none _ _ hnone, hsize]
  exact le_refl n

/-! ## Section 4.1: Duplicate-Collecting Two-Pointer Scan (`twoPointerSearchAllM`) -/

/-- Exact membership characterization of `twoPointerAllLoop a x i j`: index `k` is collected iff
`i ≤ k ≤ j < a.size` and `a[k] = x`. -/
theorem twoPointerAllLoop_mem_iff {α : Type*} [DecidableEq α] (a : Array α) (x : α)
    (i j k : ℕ) :
    k ∈ (twoPointerAllLoop a x i j).ret ↔
      i ≤ k ∧ k ≤ j ∧ j < a.size ∧ ∃ hk : k < a.size, a[k] = x := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    by_cases hval : i ≤ j ∧ j < a.size
    · rcases eq_or_lt_of_le hval.1 with rfl | hij
      · rw [twoPointerAllLoop_of_eq a x hval.2]
        dsimp only
        by_cases hl : a[i]'(hval.2) = x
        · simp only [hl, ↓reduceIte, List.mem_singleton]
          constructor
          · intro hEq
            subst hEq
            exact ⟨le_refl k, le_refl k, hval.2, hval.2, hl⟩
          · rintro ⟨h1, h2, _⟩
            omega
        · simp only [hl, ↓reduceIte, List.not_mem_nil, false_iff]
          rintro ⟨h1, h2, _, hk, hak⟩
          have hEq : k = i := by omega
          subst hEq
          exact hl hak
      · rw [twoPointerAllLoop_of_lt a x hij hval.2]
        dsimp only
        rw [List.mem_append, List.mem_append]
        have hsub := ih ((j - 1) + 1 - (i + 1)) (by omega) (i + 1) (j - 1) rfl
        rw [hsub]
        constructor
        · rintro ((hleft | hright) | ⟨h1, h2, _, hk, hak⟩)
          · by_cases hl : a[i]'(by omega) = x
            · simp only [hl, ↓reduceIte, List.mem_singleton] at hleft
              subst hleft
              exact ⟨le_refl k, Nat.le_of_lt hij, hval.2, by omega, hl⟩
            · simp [hl] at hleft
          · by_cases hr : a[j]'(hval.2) = x
            · simp only [hr, ↓reduceIte, List.mem_singleton] at hright
              subst hright
              exact ⟨Nat.le_of_lt hij, le_refl k, hval.2, hval.2, hr⟩
            · simp [hr] at hright
          · exact ⟨by omega, by omega, hval.2, hk, hak⟩
        · rintro ⟨h1, h2, _, hk, hak⟩
          by_cases hki : k = i
          · subst hki
            left; left
            simp [hak]
          · by_cases hkj : k = j
            · subst hkj
              left; right
              simp [hak]
            · right
              exact ⟨by omega, by omega, by omega, hk, hak⟩
    · rw [twoPointerAllLoop_of_not_valid a x hval, TimeM.ret_pure]
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨h1, h2, h3, _⟩
      exact hval ⟨le_trans h1 h2, h3⟩

/-- `twoPointerAllLoop` never records the same index twice (even when `i = j` at the center of an
odd-length array). -/
theorem twoPointerAllLoop_nodup {α : Type*} [DecidableEq α] (a : Array α) (x : α) (i j : ℕ) :
    (twoPointerAllLoop a x i j).ret.Nodup := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    by_cases hval : i ≤ j ∧ j < a.size
    · rcases eq_or_lt_of_le hval.1 with rfl | hij
      · rw [twoPointerAllLoop_of_eq a x hval.2]
        dsimp only
        split_ifs <;> simp
      · rw [twoPointerAllLoop_of_lt a x hij hval.2]
        dsimp only
        have hnodup_rest := ih ((j - 1) + 1 - (i + 1)) (by omega) (i + 1) (j - 1) rfl
        have hdisj_lr :
            ∀ k₁ ∈ (if a[i]'(by omega) = x then [i] else []),
              ∀ k₂ ∈ (if a[j]'(hval.2) = x then [j] else []), k₁ ≠ k₂ := by
          intro k₁ hkl k₂ hkr
          split_ifs at hkl hkr <;> simp_all
          omega
        have hnodup_lr :
            ((if a[i]'(by omega) = x then [i] else []) ++
              (if a[j]'(hval.2) = x then [j] else [])).Nodup := by
          refine List.nodup_append.mpr ⟨?_, ?_, hdisj_lr⟩
          · split_ifs <;> simp
          · split_ifs <;> simp
        refine List.nodup_append.mpr ⟨hnodup_lr, hnodup_rest, fun k₁ hklr k₂ hkrest hEq ↦ ?_⟩
        subst hEq
        obtain ⟨h1, h2, _⟩ := (twoPointerAllLoop_mem_iff a x (i + 1) (j - 1) k₁).mp hkrest
        rw [List.mem_append] at hklr
        rcases hklr with hkl | hkr
        · split_ifs at hkl <;> simp_all
        · split_ifs at hkr <;> simp_all
          omega
    · rw [twoPointerAllLoop_of_not_valid a x hval, TimeM.ret_pure]
      exact List.nodup_nil

/-- Exact loop-iteration count of `twoPointerAllLoop` on valid `[i, j]`: `(j - i) / 2 + 1`. -/
theorem twoPointerAllLoop_time {α : Type*} [DecidableEq α] (a : Array α) (x : α) {i j : ℕ}
    (hval : i ≤ j ∧ j < a.size) :
    (twoPointerAllLoop a x i j).time = (j - i) / 2 + 1 := by
  induction hd : j + 1 - i using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    subst hd
    rcases eq_or_lt_of_le hval.1 with rfl | hij
    · rw [twoPointerAllLoop_of_eq a x hval.2]
      simp
    · rw [twoPointerAllLoop_of_lt a x hij hval.2]
      dsimp only
      by_cases hsub : i + 1 ≤ j - 1
      · have hih := ih ((j - 1) + 1 - (i + 1)) (by omega) ⟨hsub, by omega⟩ rfl
        omega
      · rw [twoPointerAllLoop_of_not_valid a x (by omega), TimeM.time_pure]
        omega

/-- Membership characterization for `twoPointerSearchAllM`: collects every index `k < a.size`
with `a[k] = x` (§4.1, `paper.md:113–117, 264`). -/
theorem twoPointerSearchAllM_mem_iff {α : Type*} [DecidableEq α] (a : Array α) (x : α) (k : ℕ) :
    k ∈ (twoPointerSearchAllM a x).ret ↔ ∃ hk : k < a.size, a[k] = x := by
  by_cases h0 : a.size = 0
  · rw [twoPointerSearchAllM_empty a x h0, TimeM.ret_pure]
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨hk, _⟩
    omega
  · have hpos : 0 < a.size := Nat.pos_of_ne_zero h0
    rw [twoPointerSearchAllM_of_pos a x hpos, twoPointerAllLoop_mem_iff]
    constructor
    · rintro ⟨_, _, _, hk, hak⟩
      exact ⟨hk, hak⟩
    · rintro ⟨hk, hak⟩
      exact ⟨Nat.zero_le k, by omega, by omega, hk, hak⟩

/-- `twoPointerSearchAllM` returns a duplicate-free list of matching indices. -/
theorem twoPointerSearchAllM_nodup {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    (twoPointerSearchAllM a x).ret.Nodup := by
  by_cases h0 : a.size = 0
  · rw [twoPointerSearchAllM_empty a x h0, TimeM.ret_pure]
    exact List.nodup_nil
  · rw [twoPointerSearchAllM_of_pos a x (Nat.pos_of_ne_zero h0)]
    exact twoPointerAllLoop_nodup a x 0 (a.size - 1)

/-- Helper: for any list `l`, the number of indices `i : Fin l.length` with `l[i] = x` equals
`l.count x`. -/
private theorem card_filter_fin_eq_list_count {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    (Finset.univ.filter (fun i : Fin l.length ↦ l[i.1] = x)).card = l.count x := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [List.count_cons]
    have hsplit :
        (Finset.univ.filter (fun i : Fin (y :: ys).length ↦ (y :: ys)[i.1] = x)).card =
          (if y = x then 1 else 0) +
            (Finset.univ.filter (fun i : Fin ys.length ↦ ys[i.1] = x)).card := by
      rw [Finset.card_filter, Finset.card_filter]
      exact Fin.sum_univ_succ (fun i : Fin (ys.length + 1) ↦
        if (y :: ys)[i.1] = x then 1 else 0)
    rw [hsplit, ih]
    by_cases hyx : y = x
    · simp [hyx, Nat.add_comm]
    · simp [hyx]

/-- The number of indices collected by `twoPointerSearchAllM a x` equals the exact multiplicity
`a.toList.count x` of `x` in `a` (§4.1, `paper.md:113–117, 139`). -/
theorem twoPointerSearchAllM_length_eq_count {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    (twoPointerSearchAllM a x).ret.length = a.toList.count x := by
  have hcard :
      (twoPointerSearchAllM a x).ret.length = (twoPointerSearchAllM a x).ret.toFinset.card :=
    (List.toFinset_card_of_nodup (twoPointerSearchAllM_nodup a x)).symm
  rw [hcard, ← card_filter_fin_eq_list_count a.toList x]
  refine Finset.card_bij (fun k hk ↦ ⟨k, by
    have hk' := (twoPointerSearchAllM_mem_iff a x k).mp (List.mem_toFinset.mp hk)
    simpa using hk'.1⟩) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hklt, hak⟩ := (twoPointerSearchAllM_mem_iff a x k).mp (List.mem_toFinset.mp hk)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [Array.getElem_toList] using hak
  · intro k₁ _ k₂ _ hEq
    exact congrArg Fin.val hEq
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hilt : i.1 < a.size := by simp
    have hai : a[i.1] = x := by simpa [Array.getElem_toList] using hi
    refine ⟨i.1, List.mem_toFinset.mpr ((twoPointerSearchAllM_mem_iff a x i.1).mpr ⟨hilt, hai⟩),
      rfl⟩

/-- Exact loop-iteration count of `twoPointerSearchAllM`: always `(a.size + 1) / 2` iterations. -/
theorem twoPointerSearchAllM_time {α : Type*} [DecidableEq α] (a : Array α) (x : α) :
    (twoPointerSearchAllM a x).time = (a.size + 1) / 2 := by
  by_cases h0 : a.size = 0
  · rw [twoPointerSearchAllM_empty a x h0, TimeM.time_pure, h0]
    decide
  · have hpos : 0 < a.size := Nat.pos_of_ne_zero h0
    rw [twoPointerSearchAllM_of_pos a x hpos]
    have h := twoPointerAllLoop_time a x (i := 0) (j := a.size - 1) ⟨Nat.zero_le _, by omega⟩
    omega

end Papers.arxiv_2406_16729
