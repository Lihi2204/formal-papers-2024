module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Kaymakov, D. S. Malyshev, "Efficient
   search of a minimum tree on points in a space with the $l_1$-norm", arXiv:2412.08584,
   https://arxiv.org/abs/2412.08584. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Full-Cost Merge Sort in `Cslib.Algorithms.Lean.TimeM` (`arXiv:2412.08584`)

This module implements balanced list splitting (`splitHalfTime`), merging (`mergeTime`), and
top-down merge sort (`mergeSortTime`) inside `Cslib.Algorithms.Lean.TimeM ℕ`, explicitly charging
every list-splitting step, comparison, and merge cons operation (not only comparisons).

It is polymorphic in an arbitrary Boolean comparator `le : α → α → Bool` so it can sort points by
real-valued coordinates, $\alpha$-sweep scores, or edge weights without requiring any
`noncomputable DecidableLE` typeclass instance.

## Main definitions

* `splitHalfTime`: splits a list of length `m` into balanced halves of lengths `m / 2` and
  `m - m / 2`, charging `m + 1` ticks.
* `mergeTime`: merges two lists using comparator `le`, charging `1` tick per step.
* `mergeSortTime`: top-down merge sort charging all split, comparison, and merge steps.

## Main results

* `mergeSortTime_perm`: `(mergeSortTime le xs).ret.Perm xs`.
* `mergeSortTime_sorted`: `(mergeSortTime le xs).ret.Pairwise (fun a b => le a b = true)` for any
  transitive, total comparator `le`.
* `mergeSortTime_time_le`:
  `(mergeSortTime le xs).time ≤ 4 * xs.length * (Nat.clog 2 xs.length + 1) + 1`.
-/

public section

namespace Papers.arxiv_2412_08584

open Cslib.Algorithms.Lean (TimeM)

/-- Balanced list split into `(xs.take (xs.length / 2), xs.drop (xs.length / 2))`, explicitly
charging `xs.length + 1` ticks for computing the length and traversing the list. -/
def splitHalfTime {α : Type*} (xs : List α) : TimeM ℕ (List α × List α) :=
  ⟨(xs.take (xs.length / 2), xs.drop (xs.length / 2)), xs.length + 1⟩

@[simp]
theorem splitHalfTime_ret {α : Type*} (xs : List α) :
    (splitHalfTime xs).ret = (xs.take (xs.length / 2), xs.drop (xs.length / 2)) := by
  unfold splitHalfTime
  rfl

@[simp]
theorem splitHalfTime_time {α : Type*} (xs : List α) :
    (splitHalfTime xs).time = xs.length + 1 := by
  unfold splitHalfTime
  rfl

/-- Merging two lists under Boolean comparator `le`, charging `1` tick per recursive step. -/
def mergeTime {α : Type*} (le : α → α → Bool) : List α → List α → TimeM ℕ (List α)
  | [], ys => ⟨ys, 1⟩
  | xs, [] => ⟨xs, 1⟩
  | x :: xs, y :: ys =>
      if le x y then
        do
          TimeM.tick 1
          let rest ← mergeTime le xs (y :: ys)
          pure (x :: rest)
      else
        do
          TimeM.tick 1
          let rest ← mergeTime le (x :: xs) ys
          pure (y :: rest)

/-- `mergeTime` returns a permutation of `xs ++ ys`. -/
theorem mergeTime_perm {α : Type*} (le : α → α → Bool) (xs ys : List α) :
    (mergeTime le xs ys).ret.Perm (xs ++ ys) := by
  fun_induction mergeTime le xs ys with
  | case1 ys => simp
  | case2 xs => simp
  | case3 x xs y ys hxy ih =>
    simpa [TimeM.ret_bind, TimeM.ret_pure] using ih.cons x
  | case4 x xs y ys hxy ih =>
    have h1 : (y :: (mergeTime le (x :: xs) ys).ret).Perm (y :: (x :: xs ++ ys)) := ih.cons y
    have h2 : (y :: (x :: xs ++ ys)).Perm (x :: xs ++ y :: ys) := List.perm_middle.symm
    simpa [TimeM.ret_bind, TimeM.ret_pure] using h1.trans h2

/-- Length preservation for `mergeTime`. -/
theorem mergeTime_length {α : Type*} (le : α → α → Bool) (xs ys : List α) :
    (mergeTime le xs ys).ret.length = xs.length + ys.length := by
  simpa using (mergeTime_perm le xs ys).length_eq

/-- Exact linear upper bound `(mergeTime le xs ys).time ≤ xs.length + ys.length + 1`. -/
theorem mergeTime_time_le {α : Type*} (le : α → α → Bool) (xs ys : List α) :
    (mergeTime le xs ys).time ≤ xs.length + ys.length + 1 := by
  fun_induction mergeTime le xs ys with
  | case1 ys => simp
  | case2 xs => simp
  | case3 x xs y ys hxy ih =>
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons] at ih ⊢
    omega
  | case4 x xs y ys hxy ih =>
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons] at ih ⊢
    omega

/-- `mergeTime` preserves `Pairwise` sortedness under any transitive, total comparator `le`. -/
theorem mergeTime_sorted {α : Type*} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    {xs ys : List α}
    (hxs : xs.Pairwise (fun a b => le a b = true))
    (hys : ys.Pairwise (fun a b => le a b = true)) :
    (mergeTime le xs ys).ret.Pairwise (fun a b => le a b = true) := by
  fun_induction mergeTime le xs ys with
  | case1 ys => exact hys
  | case2 xs => exact hxs
  | case3 x xs y ys hxy ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    rw [List.pairwise_cons] at hxs ⊢
    refine ⟨fun z hz => ?_, ih hxs.2 hys⟩
    have hmem : z ∈ xs ++ (y :: ys) := (mergeTime_perm le xs (y :: ys)).subset hz
    rcases List.mem_append.mp hmem with hzx | hzy
    · exact hxs.1 z hzx
    · rcases List.mem_cons.mp hzy with rfl | hzys
      · exact hxy
      · exact htrans x y z hxy ((List.pairwise_cons.mp hys).1 z hzys)
  | case4 x xs y ys hxy ih =>
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hyx : le y x = true := by
      rcases htotal x y with h | h
      · exact absurd h (by simp [hxy])
      · exact h
    rw [List.pairwise_cons] at hys ⊢
    refine ⟨fun z hz => ?_, ih hxs hys.2⟩
    have hmem : z ∈ (x :: xs) ++ ys := (mergeTime_perm le (x :: xs) ys).subset hz
    rcases List.mem_append.mp hmem with hzx | hzy
    · rcases List.mem_cons.mp hzx with rfl | hzxs
      · exact hyx
      · exact htrans y x z hyx ((List.pairwise_cons.mp hxs).1 z hzxs)
    · exact hys.1 z hzy

/-- Top-down merge sort in `TimeM ℕ`, explicitly charging all split, comparison, and merge
operations. -/
def mergeSortTime {α : Type*} (le : α → α → Bool) (xs : List α) : TimeM ℕ (List α) :=
  match xs with
  | [] => ⟨[], 1⟩
  | [x] => ⟨[x], 1⟩
  | a :: b :: rest =>
      let ys := a :: b :: rest
      let half := ys.length / 2
      do
        TimeM.tick (ys.length + 1)
        let sLeft ← mergeSortTime le (ys.take half)
        let sRight ← mergeSortTime le (ys.drop half)
        mergeTime le sLeft sRight
termination_by xs.length
decreasing_by
  · simp
    omega
  · simp

/-- `mergeSortTime` returns a permutation of the input list. -/
theorem mergeSortTime_perm {α : Type*} (le : α → α → Bool) (xs : List α) :
    (mergeSortTime le xs).ret.Perm xs := by
  fun_induction mergeSortTime le xs with
  | case1 => exact List.Perm.refl []
  | case2 x => exact List.Perm.refl [x]
  | case3 a b rest ys half ihL ihR =>
    simp only [TimeM.ret_bind] at ihL ihR ⊢
    have h1 := mergeTime_perm le
      (mergeSortTime le (ys.take half)).ret
      (mergeSortTime le (ys.drop half)).ret
    have h2 := h1.trans (ihL.append ihR)
    rwa [List.take_append_drop] at h2

/-- Length preservation for `mergeSortTime`. -/
theorem mergeSortTime_length {α : Type*} (le : α → α → Bool) (xs : List α) :
    (mergeSortTime le xs).ret.length = xs.length :=
  (mergeSortTime_perm le xs).length_eq

/-- `mergeSortTime` produces a sorted list under any transitive, total Boolean comparator `le`. -/
theorem mergeSortTime_sorted {α : Type*} {le : α → α → Bool}
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (xs : List α) :
    (mergeSortTime le xs).ret.Pairwise (fun a b => le a b = true) := by
  fun_induction mergeSortTime le xs with
  | case1 => exact List.Pairwise.nil
  | case2 x => exact List.pairwise_singleton _ x
  | case3 a b rest ys half ihL ihR =>
    simp only [TimeM.ret_bind]
    exact mergeTime_sorted htrans htotal ihL ihR

/-- Exact halving identity `Nat.clog 2 ((m + 1) / 2) + 1 = Nat.clog 2 m` for `2 ≤ m`. -/
theorem clog2_ceil_half_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 ((m + 1) / 2) + 1 = Nat.clog 2 m := by
  have h := Nat.clog_of_two_le (b := 2) (n := m) (by decide) hm
  have heq : (m + 2 - 1) / 2 = (m + 1) / 2 := by omega
  rw [heq] at h
  omega

/-- Halving inequality `Nat.clog 2 (m / 2) + 1 ≤ Nat.clog 2 m` for `2 ≤ m`. -/
theorem clog2_floor_half_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 (m / 2) + 1 ≤ Nat.clog 2 m := by
  have h1 : Nat.clog 2 (m / 2) ≤ Nat.clog 2 ((m + 1) / 2) :=
    Nat.clog_mono_right 2 (by omega)
  have h2 := clog2_ceil_half_le hm
  omega

/-- Full-cost `O(m log m)` upper bound on `mergeSortTime`: for every list `xs`,
`(mergeSortTime le xs).time ≤ 4 * xs.length * (Nat.clog 2 xs.length + 1) + 1`. -/
theorem mergeSortTime_time_le {α : Type*} (le : α → α → Bool) (xs : List α) :
    (mergeSortTime le xs).time ≤ 4 * xs.length * (Nat.clog 2 xs.length + 1) + 1 := by
  have haux : ∀ ys : List α, 1 ≤ ys.length →
      (mergeSortTime le ys).time ≤ 4 * ys.length * (Nat.clog 2 ys.length + 1) := by
    intro ys
    fun_induction mergeSortTime le ys with
    | case1 => intro h; simp at h
    | case2 x => intro _; simp
    | case3 a b rest ys half ihL ihR =>
      intro _
      set m := ys.length
      have hm : 2 ≤ m := by simp [m, ys]
      set mL := m / 2
      set mR := m - m / 2
      have hlenL : (ys.take half).length = mL := by
        simp [m, mL, half]
        omega
      have hlenR : (ys.drop half).length = mR := by
        simp [m, mR, half]
      have hmL_pos : 1 ≤ mL := by omega
      have hmR_pos : 1 ≤ mR := by omega
      have hsum_m : mL + mR = m := by omega
      have hclogL : Nat.clog 2 mL + 1 ≤ Nat.clog 2 m := clog2_floor_half_le hm
      have hclogR : Nat.clog 2 mR + 1 ≤ Nat.clog 2 m := by
        have hmr : mR = (m + 1) / 2 := by omega
        rw [hmr]
        exact le_of_eq (clog2_ceil_half_le hm)
      simp only [TimeM.time_bind, TimeM.time_tick]
      have hL := ihL (by rw [hlenL]; exact hmL_pos)
      have hR := ihR (by rw [hlenR]; exact hmR_pos)
      rw [hlenL] at hL
      rw [hlenR] at hR
      have hM := mergeTime_time_le le
        (mergeSortTime le (ys.take half)).ret
        (mergeSortTime le (ys.drop half)).ret
      rw [mergeSortTime_length, mergeSortTime_length, hlenL, hlenR, hsum_m] at hM
      have hL' : (mergeSortTime le (ys.take half)).time ≤
          4 * mL * Nat.clog 2 m :=
        hL.trans (Nat.mul_le_mul_left (4 * mL) hclogL)
      have hR' : (mergeSortTime le (ys.drop half)).time ≤
          4 * mR * Nat.clog 2 m :=
        hR.trans (Nat.mul_le_mul_left (4 * mR) hclogR)
      have hcombine : 4 * mL * Nat.clog 2 m + 4 * mR * Nat.clog 2 m = 4 * m * Nat.clog 2 m := by
        calc
          4 * mL * Nat.clog 2 m + 4 * mR * Nat.clog 2 m
              = 4 * (mL + mR) * Nat.clog 2 m := by ring
          _ = 4 * m * Nat.clog 2 m := by rw [hsum_m]
      have hexpand : 4 * m * (Nat.clog 2 m + 1) = 4 * m * Nat.clog 2 m + 4 * m := by ring
      omega
  cases xs with
  | nil => simp [mergeSortTime]
  | cons x xs' =>
    have h := haux (x :: xs') (by simp)
    omega

end Papers.arxiv_2412_08584
