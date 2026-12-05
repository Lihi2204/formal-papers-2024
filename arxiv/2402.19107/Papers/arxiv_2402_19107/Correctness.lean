module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khalid Imam Rahmani, "Rahmani
   Sort: A Novel Variant of Insertion Sort Algorithm with O(nlogn) Complexity",
   arXiv:2402.19107, https://arxiv.org/abs/2402.19107. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2402_19107.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness, Stability Analysis, and Inversion Identity for `arXiv:2402.19107`

This module proves correctness of `ISEARCH`, `RAHMANI-SORT`, the stability-repaired variant,
and classical `INSERTION-SORT`, evaluates the worked example of Definition 2 (`paper.md:54`),
refutes the Table 1 stability claim (`paper.md:113`) via both failure modes, and proves that
on duplicate-free inputs the array-shift count of both `RAHMANI-SORT` and `INSERTION-SORT`
equals `inversionCount`.

## Main results

* `iSearchLoop_spec` and `iSearchLoop_iters_le`: correctness and tight `⌊log₂(L)⌋ + 1`
  iteration bound for `ISEARCH` (`paper.md:175-190`).
* `rahmaniSort_isValidSortResult` and `rahmaniSort_eq_insertionSort`: `RAHMANI-SORT`
  (`paper.md:156-170`) produces a valid sorted permutation matching `List.insertionSort`.
* `rahmaniSort_paper_example`: verification of the Definition 2 worked example
  `<13, 4, 1, 45, 30, 8, 10, 7, 5> ↦ <1, 4, 5, 7, 8, 10, 13, 30, 45>` (`paper.md:54`).
* `not_isStableSortOn_rahmaniSortBy`: disproof of Table 1's stability claim (`paper.md:113`),
  with explicit witnesses for both the `a[i] ≤ a[1]` and `ISEARCH` equal-key failure modes.
* `stableRahmaniSortBy_stable` and `insertionSortBy_stable`: stability of the repaired
  variant and of classical `INSERTION-SORT` (Table 1, `paper.md:110`).
* `rahmaniSortTime_shiftWrite_eq_inversionCount` and
  `insertionSortTime_shiftWrite_eq_inversionCount`: exact equality between shifts and
  `inversionCount` on `Nodup` inputs, plus `inversionCount_add_reverse`.
-/

public section

open Cslib.Algorithms.Lean

namespace Papers.arxiv_2402_19107

/-! ### Private Arithmetic and Prefix-Monotonicity Helpers -/

private theorem pairwise_take_mono {α κ : Type*} [LinearOrder κ] {key : α → κ} {a : List α}
    {i₀ : ℕ} (hi₀ : i₀ ≤ a.length) (hsort : (a.take i₀).Pairwise (fun u v ↦ key u ≤ key v))
    {p q : ℕ} (hp : p < i₀) (hq : q < i₀) (hpq : p ≤ q) :
    key (a[p]'(by omega)) ≤ key (a[q]'(by omega)) := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_refl _
  · have hpw := List.pairwise_iff_getElem.mp hsort
    have h := hpw p q (by simp; omega) (by simp; omega) hlt
    simpa only [List.getElem_take] using h

private theorem nat_tri_succ (n : ℕ) : n + n * (n - 1) / 2 = (n + 1) * n / 2 := by
  have h1 : 2 * n + n * (n - 1) = (n + 1) * n := by
    cases n with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have h2 : n + n * (n - 1) / 2 = (2 * n + n * (n - 1)) / 2 := by
    rw [Nat.add_comm (2 * n), Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.add_comm]
  rw [h2, h1]

/-! ### Exact Semantics of `shiftLoop` and Splice-Insertion -/

/-- Elementwise specification of `shiftLoop a j₀ k hk` for `j₀ ≤ k < a.length`. -/
theorem shiftLoop_ret_getElem {α : Type*} (a : List α) (j₀ : ℕ) :
    ∀ (k : ℕ) (hk : k < a.length) (_hjk : j₀ ≤ k) (m : ℕ) (hm : m < a.length),
      (shiftLoop a j₀ k hk).ret[m]'(by simpa using hm) =
        if h : j₀ < m ∧ m ≤ k then a[m - 1]'(by omega) else a[m]
  | 0, hk, hjk, m, hm => by
    have hnot : ¬ (j₀ < m ∧ m ≤ 0) := by omega
    simp only [shiftLoop_zero, TimeM.ret_bind, TimeM.ret_pure, hnot, ↓reduceDIte]
  | k + 1, hk, hjk, m, hm => by
    by_cases hlt : j₀ < k + 1
    · have hlen' : (a.set (k + 1) a[k]).length = a.length := List.length_set
      have ih := shiftLoop_ret_getElem (a.set (k + 1) a[k]) j₀ k
        (by simpa [hlen'] using Nat.lt_of_succ_lt hk) (by omega) m (by simpa [hlen'] using hm)
      simp only [shiftLoop_succ_of_lt a hk hlt, TimeM.ret_bind]
      rw [ih]
      split_ifs with hm1 hm2
      · rw [List.getElem_set_ne (by omega)]
      · omega
      · by_cases hmeq : m = k + 1
        · subst hmeq
          rw [List.getElem_set_self]
          simp
        · omega
      · rw [List.getElem_set_ne (by omega)]
    · have hnot : ¬ (j₀ < m ∧ m ≤ k + 1) := by omega
      simp only [shiftLoop_succ_of_ge a hk hlt, TimeM.ret_bind, TimeM.ret_pure, hnot, ↓reduceDIte]

/-- Exact step counts accumulated by `shiftLoop a j₀ k hk` when `j₀ ≤ k < a.length`. -/
theorem shiftLoop_time {α : Type*} (a : List α) (j₀ : ℕ) :
    ∀ (k : ℕ) (hk : k < a.length) (_hjk : j₀ ≤ k),
      (shiftLoop a j₀ k hk).time =
        { whileTest := k - j₀ + 1, shiftWrite := k - j₀, shiftDec := k - j₀ }
  | 0, hk, hjk => by
    have h0 : j₀ = 0 := by omega
    subst h0
    ext <;> simp [shiftLoop_zero]
  | k + 1, hk, hjk => by
    by_cases hlt : j₀ < k + 1
    · rw [shiftLoop_succ_of_lt a hk hlt]
      have ih := shiftLoop_time (a.set (k + 1) a[k]) j₀ k
        (by simpa [List.length_set] using Nat.lt_of_succ_lt hk) (by omega)
      ext <;> simp [ih] <;> omega
    · rw [shiftLoop_succ_of_ge a hk hlt]
      have heq : k + 1 - j₀ = 0 := by omega
      ext <;> simp [heq]

/-- Shifting `a[j₀..i₀-1]` right by one and placing `a[i₀]` at index `j₀` equals the
explicit list splice `a.take j₀ ++ [a[i₀]] ++ (a.drop j₀).take (i₀ - j₀) ++ a.drop (i₀ + 1)`. -/
theorem shiftInsert_eq_splice {α : Type*} (a : List α) {j₀ i₀ : ℕ}
    (hji : j₀ ≤ i₀) (hi : i₀ < a.length) :
    ((shiftLoop a j₀ i₀ hi).ret).set j₀ a[i₀] =
      a.take j₀ ++ [a[i₀]] ++ (a.drop j₀).take (i₀ - j₀) ++ a.drop (i₀ + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro m hm1 hm2
    have hm : m < a.length := by simpa using hm1
    have hlen1 : (a.take j₀).length = j₀ := by simp; omega
    have hlen2 : (a.take j₀ ++ [a[i₀]]).length = j₀ + 1 := by simp; omega
    have hlen3 : (a.take j₀ ++ [a[i₀]] ++ (a.drop j₀).take (i₀ - j₀)).length = i₀ + 1 := by
      simp; omega
    by_cases hmj : m = j₀
    · subst hmj
      rw [List.getElem_set_self]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_right (by omega)]
      simp [hlen1]
    · rw [List.getElem_set_ne (Ne.symm hmj)]
      rw [shiftLoop_ret_getElem a j₀ i₀ hi hji m hm]
      by_cases hlt : m < j₀
      · rw [dite_eq_right_of_eq_false (eq_false (by omega))]
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by omega), List.getElem_take]
      · by_cases hle : m ≤ i₀
        · rw [dite_eq_left_of_eq_true (eq_true (by omega))]
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            List.getElem_take, List.getElem_drop]
          congr 1; omega
        · rw [dite_eq_right_of_eq_false (eq_false (by omega))]
          rw [List.getElem_append_right (by omega), List.getElem_drop]
          congr 1; omega

/-- Helper decomposition of `a.take i₀` at `j₀ ≤ i₀`. -/
private theorem list_take_two_cuts {α : Type*} (a : List α) {j₀ i₀ : ℕ}
    (hji : j₀ ≤ i₀) (hi : i₀ ≤ a.length) :
    a.take j₀ ++ (a.drop j₀).take (i₀ - j₀) = a.take i₀ := by
  apply List.ext_getElem
  · simp; omega
  · intro m hm1 hm2
    by_cases hlt : m < j₀
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop,
        List.getElem_take]
      have hj : (a.take j₀).length = j₀ := by simp; omega
      congr 1; omega

/-- Helper decomposition of `a` around `j₀ ≤ i₀ < a.length`. -/
private theorem list_decomp_two_cuts {α : Type*} (a : List α) {j₀ i₀ : ℕ}
    (hji : j₀ ≤ i₀) (hi : i₀ < a.length) :
    a = a.take j₀ ++ (a.drop j₀).take (i₀ - j₀) ++ [a[i₀]] ++ a.drop (i₀ + 1) := by
  have h1 := list_take_two_cuts a hji (le_of_lt hi)
  have h2 : a.take i₀ ++ [a[i₀]] = a.take (i₀ + 1) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  rw [h1, h2, List.take_append_drop]

/-- `shiftInsert` produces a permutation of `a`. -/
theorem shiftInsert_perm {α : Type*} (a : List α) {j₀ i₀ : ℕ}
    (hji : j₀ ≤ i₀) (hi : i₀ < a.length) :
    (((shiftLoop a j₀ i₀ hi).ret).set j₀ a[i₀]).Perm a := by
  rw [shiftInsert_eq_splice a hji hi]
  conv_rhs => rw [list_decomp_two_cuts a hji hi]
  apply List.Perm.append_right
  rw [List.append_assoc, List.append_assoc]
  apply List.Perm.append_left
  exact (List.perm_append_singleton a[i₀] _).symm

/-- Taking the first `i₀ + 1` elements after `shiftInsert`. -/
theorem shiftInsert_take {α : Type*} (a : List α) {j₀ i₀ : ℕ}
    (hji : j₀ ≤ i₀) (hi : i₀ < a.length) :
    (((shiftLoop a j₀ i₀ hi).ret).set j₀ a[i₀]).take (i₀ + 1) =
      a.take j₀ ++ [a[i₀]] ++ (a.drop j₀).take (i₀ - j₀) := by
  rw [shiftInsert_eq_splice a hji hi]
  have hlen : (a.take j₀ ++ [a[i₀]] ++ (a.drop j₀).take (i₀ - j₀)).length = i₀ + 1 := by
    simp; omega
  rw [List.take_append_of_le_length (le_of_eq hlen.symm), List.take_of_length_le (le_of_eq hlen)]

/-- Dropping the first `i₀ + 1` elements after `shiftInsert` leaves the suffix untouched. -/
theorem shiftInsert_drop {α : Type*} (a : List α) {j₀ i₀ : ℕ}
    (hji : j₀ ≤ i₀) (hi : i₀ < a.length) :
    (((shiftLoop a j₀ i₀ hi).ret).set j₀ a[i₀]).drop (i₀ + 1) = a.drop (i₀ + 1) := by
  rw [shiftInsert_eq_splice a hji hi]
  have hlen : (a.take j₀ ++ [a[i₀]] ++ (a.drop j₀).take (i₀ - j₀)).length = i₀ + 1 := by
    simp; omega
  rw [List.drop_append_of_le_length (le_of_eq hlen.symm), List.drop_of_length_le (le_of_eq hlen),
    List.nil_append]

/-- `shiftInsert` preserves `Pairwise r` on the prefix of length `i₀ + 1` whenever `a[i₀]`
sits validly between `a[0..j₀-1]` and `a[j₀..i₀-1]`. -/
theorem shiftInsert_pairwise_take {α : Type*} {r : α → α → Prop} (a : List α) {j₀ i₀ : ℕ}
    (hji : j₀ ≤ i₀) (hi : i₀ < a.length)
    (hpref : (a.take i₀).Pairwise r)
    (hleft : ∀ (m : ℕ) (hm : m < j₀), r (a[m]'(by omega)) a[i₀])
    (hright : ∀ (m : ℕ), j₀ ≤ m → (hm : m < i₀) → r a[i₀] (a[m]'(by omega))) :
    ((((shiftLoop a j₀ i₀ hi).ret).set j₀ a[i₀]).take (i₀ + 1)).Pairwise r := by
  rw [shiftInsert_take a hji hi]
  have hsplit := list_take_two_cuts a hji (le_of_lt hi)
  rw [← hsplit, List.pairwise_append] at hpref
  rcases hpref with ⟨hp1, hp2, hcross⟩
  rw [List.append_assoc, List.pairwise_append]
  refine ⟨hp1, ?_, ?_⟩
  · rw [List.singleton_append, List.pairwise_cons]
    refine ⟨?_, hp2⟩
    intro y hy
    rw [List.mem_iff_getElem] at hy
    rcases hy with ⟨t, ht, rfl⟩
    simp only [List.length_take, List.length_drop] at ht
    rw [List.getElem_take, List.getElem_drop]
    exact hright (j₀ + t) (by omega) (by omega)
  · intro x hx y hy
    rw [List.singleton_append, List.mem_cons] at hy
    rcases hy with rfl | hy
    · rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨m, hm, rfl⟩
      simp only [List.length_take] at hm
      rw [List.getElem_take]
      exact hleft m (by omega)
    · exact hcross x hx y hy

/-- `shiftInsert` preserves the equal-key filter when every shifted element in `a[j₀..i₀-1]`
has key strictly distinct from `key a[i₀]`. -/
theorem shiftInsert_filter {α κ : Type*} [DecidableEq κ] (key : α → κ) (a : List α)
    {j₀ i₀ : ℕ} (hji : j₀ ≤ i₀) (hi : i₀ < a.length)
    (hneq : ∀ (m : ℕ), j₀ ≤ m → (hm : m < i₀) → key (a[m]'(by omega)) ≠ key a[i₀]) (k : κ) :
    ((((shiftLoop a j₀ i₀ hi).ret).set j₀ a[i₀]).filter (fun x ↦ decide (key x = k))) =
      a.filter (fun x ↦ decide (key x = k)) := by
  rw [shiftInsert_eq_splice a hji hi]
  conv_rhs => rw [list_decomp_two_cuts a hji hi]
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  by_cases hk : key a[i₀] = k
  · have hzero : ((a.drop j₀).take (i₀ - j₀)).filter (fun x ↦ decide (key x = k)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨t, ht, rfl⟩
      simp only [List.length_take, List.length_drop] at ht
      rw [List.getElem_take, List.getElem_drop]
      simp only [decide_eq_true_eq]
      rw [← hk]
      exact hneq (j₀ + t) (by omega) (by omega)
    simp [hk, hzero]
  · simp [hk]

/-! ### Correctness and Iteration Bound of `ISEARCH` (Section 3.3.2) -/

/-- Unconditional range bounds on the 1-based index returned by `iSearchLoop`. -/
theorem iSearchLoop_ret_bounds {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) (x : κ) :
    ∀ (lower upper : ℕ) (hlo : 1 ≤ lower) (hup : upper ≤ a.length),
      lower ≤ (iSearchLoop key a x lower upper hlo hup).ret ∧
        (iSearchLoop key a x lower upper hlo hup).ret ≤ max lower (upper + 1) := by
  intro lower upper hlo hup
  suffices h : ∀ d, upper + 1 - lower = d →
      lower ≤ (iSearchLoop key a x lower upper hlo hup).ret ∧
        (iSearchLoop key a x lower upper hlo hup).ret ≤ max lower (upper + 1) from h _ rfl
  intro d
  induction d using Nat.strong_induction_on generalizing lower upper with
  | ind d ih =>
    intro hd
    by_cases hle : lower ≤ upper
    · rw [iSearchLoop_of_le key a x hlo hup hle]
      dsimp only
      split_ifs with h1 h2
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        omega
      · simp only [TimeM.ret_bind]
        have hrec := ih (((lower + upper) / 2 - 1) + 1 - lower) (by omega)
          lower ((lower + upper) / 2 - 1) hlo (by omega) rfl
        omega
      · simp only [TimeM.ret_bind]
        have hrec := ih (upper + 1 - ((lower + upper) / 2 + 1)) (by omega)
          ((lower + upper) / 2 + 1) upper (by omega) hup rfl
        omega
    · rw [iSearchLoop_of_gt key a x hlo hup hle]
      simp only [TimeM.ret_pure]
      omega

/-- Exact step-count structure of `iSearchLoop`: only `isearchIters` and `keyComparisons`
can be nonzero, `keyComparisons ≤ 2 * isearchIters`, and
`isearchIters ≤ Nat.log 2 (upper + 1 - lower) + 1` (for `lower ≤ upper`). -/
theorem iSearchLoop_time_spec {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) (x : κ)
    (lower upper : ℕ) (hlo : 1 ≤ lower) (hup : upper ≤ a.length) :
    let t := (iSearchLoop key a x lower upper hlo hup).time
    t.forTest = 0 ∧ t.checkEnd = 0 ∧ t.contBranch = 0 ∧ t.loadKey = 0 ∧
      t.checkStart = 0 ∧ t.setFirst = 0 ∧ t.isearchCalls = 0 ∧ t.initShift = 0 ∧
      t.whileTest = 0 ∧ t.shiftWrite = 0 ∧ t.shiftDec = 0 ∧ t.placeKey = 0 ∧
      t.keyComparisons ≤ 2 * t.isearchIters ∧
      (lower ≤ upper → t.isearchIters ≤ Nat.log 2 (upper + 1 - lower) + 1) ∧
      (¬ lower ≤ upper → t.isearchIters = 0) := by
  suffices h : ∀ d, upper + 1 - lower = d →
      let t := (iSearchLoop key a x lower upper hlo hup).time
      t.forTest = 0 ∧ t.checkEnd = 0 ∧ t.contBranch = 0 ∧ t.loadKey = 0 ∧
        t.checkStart = 0 ∧ t.setFirst = 0 ∧ t.isearchCalls = 0 ∧ t.initShift = 0 ∧
        t.whileTest = 0 ∧ t.shiftWrite = 0 ∧ t.shiftDec = 0 ∧ t.placeKey = 0 ∧
        t.keyComparisons ≤ 2 * t.isearchIters ∧
        (lower ≤ upper → t.isearchIters ≤ Nat.log 2 (upper + 1 - lower) + 1) ∧
        (¬ lower ≤ upper → t.isearchIters = 0) from h _ rfl
  intro d
  induction d using Nat.strong_induction_on generalizing lower upper with
  | ind d ih =>
    intro hd
    by_cases hle : lower ≤ upper
    · rw [iSearchLoop_of_le key a x hlo hup hle]
      dsimp only
      split_ifs with h1 h2
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
          by simp, by simp, by simp, by simp, by simp,
          fun _ ↦ by simp, fun h ↦ absurd hle h⟩
      · have hrec := ih (((lower + upper) / 2 - 1) + 1 - lower) (by omega)
          lower ((lower + upper) / 2 - 1) hlo (by omega) rfl
        rcases hrec with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hcmp, hle', hgt'⟩
        simp only [TimeM.time_bind, TimeM.time_tick]
        refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
          by simp [h6], by simp [h7], by simp [h8], by simp [h9], by simp [h10],
          by simp [h11], by simp [h12], by simp; omega, ?_, fun h ↦ absurd hle h⟩
        intro _
        simp only [RahmaniStepCounts.add_isearchIters,
          RahmaniStepCounts.oneISearchIterNe_isearchIters]
        by_cases hsub : lower ≤ (lower + upper) / 2 - 1
        · have hstep := hle' hsub
          have hhalf : ((lower + upper) / 2 - 1) + 1 - lower ≤ (upper + 1 - lower) / 2 := by omega
          have hge2 : 2 ≤ upper + 1 - lower := by omega
          have hlog : Nat.log 2 (((lower + upper) / 2 - 1) + 1 - lower) + 1 ≤
              Nat.log 2 (upper + 1 - lower) := by
            calc Nat.log 2 (((lower + upper) / 2 - 1) + 1 - lower) + 1
                ≤ Nat.log 2 ((upper + 1 - lower) / 2) + 1 :=
                  Nat.add_le_add_right (Nat.log_mono_right hhalf) 1
              _ = Nat.log 2 (upper + 1 - lower) :=
                  (Nat.log_of_one_lt_of_le (by decide) hge2).symm
          omega
        · have hz := hgt' hsub
          omega
      · have hrec := ih (upper + 1 - ((lower + upper) / 2 + 1)) (by omega)
          ((lower + upper) / 2 + 1) upper (by omega) hup rfl
        rcases hrec with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hcmp, hle', hgt'⟩
        simp only [TimeM.time_bind, TimeM.time_tick]
        refine ⟨by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
          by simp [h6], by simp [h7], by simp [h8], by simp [h9], by simp [h10],
          by simp [h11], by simp [h12], by simp; omega, ?_, fun h ↦ absurd hle h⟩
        intro _
        simp only [RahmaniStepCounts.add_isearchIters,
          RahmaniStepCounts.oneISearchIterNe_isearchIters]
        by_cases hsub : (lower + upper) / 2 + 1 ≤ upper
        · have hstep := hle' hsub
          have hhalf : upper + 1 - ((lower + upper) / 2 + 1) ≤ (upper + 1 - lower) / 2 := by omega
          have hge2 : 2 ≤ upper + 1 - lower := by omega
          have hlog : Nat.log 2 (upper + 1 - ((lower + upper) / 2 + 1)) + 1 ≤
              Nat.log 2 (upper + 1 - lower) := by
            calc Nat.log 2 (upper + 1 - ((lower + upper) / 2 + 1)) + 1
                ≤ Nat.log 2 ((upper + 1 - lower) / 2) + 1 :=
                  Nat.add_le_add_right (Nat.log_mono_right hhalf) 1
              _ = Nat.log 2 (upper + 1 - lower) :=
                  (Nat.log_of_one_lt_of_le (by decide) hge2).symm
          omega
        · have hz := hgt' hsub
          omega
    · rw [iSearchLoop_of_gt key a x hlo hup hle]
      simp only [TimeM.time_pure]
      exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp, by simp, by simp, by simp,
        fun h ↦ absurd h hle, fun _ ↦ by simp⟩

/-- Tight `O(log L)` iteration bound for `ISEARCH` (`paper.md:175-190, 341`). -/
theorem iSearchLoop_iters_le {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) (x : κ)
    {lower upper : ℕ} (hlo : 1 ≤ lower) (hup : upper ≤ a.length) (hle : lower ≤ upper) :
    (iSearchLoop key a x lower upper hlo hup).time.isearchIters ≤
      Nat.log 2 (upper + 1 - lower) + 1 :=
  (iSearchLoop_time_spec key a x lower upper hlo hup).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hle

/-- Correctness of `ISEARCH`: on a sorted prefix `a.take i₀`, `iSearchLoop` returns a 1-based
index `j₁` such that all elements before `j₁ - 1` have key `≤ x` and all elements from
`j₁ - 1` up to `i₀ - 1` have key `≥ x` (strict `<` and `>` when `x` does not occur). -/
theorem iSearchLoop_spec {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) (x : κ)
    {i₀ : ℕ} (hi₀ : i₀ ≤ a.length)
    (hsort : (a.take i₀).Pairwise (fun u v ↦ key u ≤ key v)) :
    ∀ (lower upper : ℕ) (hlo : 1 ≤ lower) (hlo_le : lower ≤ i₀ + 1) (hup : upper ≤ i₀),
      (∀ (m : ℕ) (hm : m < lower - 1), key (a[m]'(by omega)) < x) →
      (∀ (m : ℕ), upper ≤ m → (hm : m < i₀) → x < key (a[m]'(by omega))) →
      let j₁ := (iSearchLoop key a x lower upper hlo (by omega)).ret
      1 ≤ j₁ ∧ j₁ ≤ i₀ + 1 ∧
        (∀ (m : ℕ), m < j₁ - 1 → (hmi : m < i₀) → key (a[m]'(by omega)) ≤ x) ∧
        (∀ (m : ℕ), j₁ - 1 ≤ m → (hm : m < i₀) → x ≤ key (a[m]'(by omega))) ∧
        ((∀ (m : ℕ) (hm : m < i₀), key (a[m]'(by omega)) ≠ x) →
          (∀ (m : ℕ), m < j₁ - 1 → (hmi : m < i₀) → key (a[m]'(by omega)) < x) ∧
          (∀ (m : ℕ), j₁ - 1 ≤ m → (hm : m < i₀) → x < key (a[m]'(by omega)))) := by
  intro lower upper hlo hlo_le hup hL hR
  suffices h : ∀ d, upper + 1 - lower = d →
      let j₁ := (iSearchLoop key a x lower upper hlo (by omega)).ret
      1 ≤ j₁ ∧ j₁ ≤ i₀ + 1 ∧
        (∀ (m : ℕ), m < j₁ - 1 → (hmi : m < i₀) → key (a[m]'(by omega)) ≤ x) ∧
        (∀ (m : ℕ), j₁ - 1 ≤ m → (hm : m < i₀) → x ≤ key (a[m]'(by omega))) ∧
        ((∀ (m : ℕ) (hm : m < i₀), key (a[m]'(by omega)) ≠ x) →
          (∀ (m : ℕ), m < j₁ - 1 → (hmi : m < i₀) → key (a[m]'(by omega)) < x) ∧
          (∀ (m : ℕ), j₁ - 1 ≤ m → (hm : m < i₀) → x < key (a[m]'(by omega)))) from h _ rfl
  intro d
  induction d using Nat.strong_induction_on generalizing lower upper with
  | ind d ih =>
    intro hd
    by_cases hle : lower ≤ upper
    · rw [iSearchLoop_of_le key a x hlo (by omega) hle]
      dsimp only
      set mid := (lower + upper) / 2
      split_ifs with heq hlt
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · intro m _ hmi
          exact (pairwise_take_mono hi₀ hsort hmi (by omega) (by omega)).trans (le_of_eq heq.symm)
        · intro m _ hmi
          exact (le_of_eq heq).trans (pairwise_take_mono hi₀ hsort (by omega) hmi (by omega))
        · intro hne
          exact absurd heq.symm (hne (mid - 1) (by omega))
      · simp only [TimeM.ret_bind]
        refine ih ((mid - 1) + 1 - lower) (by omega) lower (mid - 1) hlo hlo_le (by omega) hL ?_ rfl
        intro m _hm hmi
        exact lt_of_lt_of_le hlt (pairwise_take_mono hi₀ hsort (by omega) hmi (by omega))
      · simp only [TimeM.ret_bind]
        have hgt : key a[mid - 1] < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        refine ih (upper + 1 - (mid + 1)) (by omega) (mid + 1) upper (by omega) (by omega) hup
          ?_ hR rfl
        intro m _hm
        exact lt_of_le_of_lt (pairwise_take_mono hi₀ hsort (by omega) (by omega) (by omega)) hgt
    · rw [iSearchLoop_of_gt key a x hlo (by omega) hle]
      simp only [TimeM.ret_pure]
      refine ⟨hlo, hlo_le,
        fun m hm _ ↦ le_of_lt (hL m hm),
        fun m hm hmi ↦ le_of_lt (hR m (by omega) hmi),
        fun _ ↦ ⟨fun m hm _ ↦ hL m hm, fun m hm hmi ↦ hR m (by omega) hmi⟩⟩

/-! ### Correctness of `RAHMANI-SORT` (Section 3.3.1 & Definition 2) -/

/-- One outer iteration of `RAHMANI-SORT` preserves permutation, prefix sortedness, and
untouched suffix `drop (i₀ + 1)`. -/
theorem rahmaniStepBy_spec {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hi : i₀ < a.length)
    (hpref : (a.take i₀).Pairwise (fun u v ↦ key u ≤ key v)) :
    let a' := (rahmaniStepBy key a i₀ h1 hi).ret
    a'.Perm a ∧
      (a'.take (i₀ + 1)).Pairwise (fun u v ↦ key u ≤ key v) ∧
      a'.drop (i₀ + 1) = a.drop (i₀ + 1) := by
  by_cases hle : key a[i₀ - 1] ≤ key a[i₀]
  · rw [rahmaniStepBy_of_le key a h1 hi hle]
    refine ⟨by simp, ?_, by simp⟩
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have htake : a.take (i₀ + 1) = a.take i₀ ++ [a[i₀]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    rw [htake, List.pairwise_append]
    refine ⟨hpref, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy; subst hy
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨m, hm, rfl⟩
    simp only [List.length_take] at hm
    rw [List.getElem_take]
    exact (pairwise_take_mono (le_of_lt hi) hpref (by omega) (by omega) (by omega)).trans hle
  · by_cases hfirst : key a[i₀] ≤ key a[0]
    · rw [rahmaniStepBy_of_lt_le_first key a h1 hi hle hfirst]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨shiftInsert_perm a (Nat.zero_le i₀) hi, ?_, shiftInsert_drop a (Nat.zero_le i₀) hi⟩
      exact shiftInsert_pairwise_take a (Nat.zero_le i₀) hi hpref
        (fun _ hm ↦ absurd hm (Nat.not_lt_zero _))
        (fun m _ hmi ↦ hfirst.trans
          (pairwise_take_mono (le_of_lt hi) hpref (by omega) hmi (Nat.zero_le m)))
    · rw [rahmaniStepBy_of_mid key a h1 hi hle hfirst]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      have hsr := iSearchLoop_spec key a (key a[i₀]) (le_of_lt hi) hpref 1 i₀ (le_refl 1)
        (by omega) (le_refl i₀) (fun _ hm ↦ absurd hm (by omega))
        (fun _ hm hmi ↦ absurd hm (by omega))
      rcases hsr with ⟨hj1, hji, hL, hR, _⟩
      set j₀ := (iSearchLoop key a (key a[i₀]) 1 i₀ (by omega) (by omega)).ret - 1
      have hj₀ : j₀ ≤ i₀ := by omega
      exact ⟨shiftInsert_perm a hj₀ hi,
        shiftInsert_pairwise_take a hj₀ hi hpref (fun m hm ↦ hL m hm (by omega)) hR,
        shiftInsert_drop a hj₀ hi⟩

/-- Loop invariant for `rahmaniLoopBy`: preserves permutation and sorts the entire list. -/
theorem rahmaniLoopBy_spec {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀)
    (hpref : (a.take i₀).Pairwise (fun u v ↦ key u ≤ key v)) :
    (rahmaniLoopBy key a i₀ h1).ret.Perm a ∧
      (rahmaniLoopBy key a i₀ h1).ret.Pairwise (fun u v ↦ key u ≤ key v) := by
  suffices h : ∀ d, a.length - i₀ = d →
      (rahmaniLoopBy key a i₀ h1).ret.Perm a ∧
        (rahmaniLoopBy key a i₀ h1).ret.Pairwise (fun u v ↦ key u ≤ key v) from h _ rfl
  intro d
  induction d generalizing a i₀ with
  | zero =>
    intro hd
    have hge : ¬ i₀ < a.length := by omega
    rw [rahmaniLoopBy_of_ge key a h1 hge]
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have htake : a.take i₀ = a := List.take_of_length_le (by omega)
    rw [htake] at hpref
    exact ⟨List.Perm.refl a, hpref⟩
  | succ d ih =>
    intro hd
    have hi : i₀ < a.length := by omega
    rw [rahmaniLoopBy_of_lt key a h1 hi]
    simp only [TimeM.ret_bind]
    have hstep := rahmaniStepBy_spec key a h1 hi hpref
    have hrec := ih (rahmaniStepBy key a i₀ h1 hi).ret (by omega) hstep.2.1
      (by simp only [rahmaniStepBy_ret_length]; omega)
    exact ⟨hrec.1.trans hstep.1, hrec.2⟩

/-- `rahmaniSortBy key a` is always a permutation of `a`. -/
theorem rahmaniSortBy_perm {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) :
    (rahmaniSortBy key a).Perm a := by
  rw [rahmaniSortBy_eq_ret, rahmaniSortByTime_eq_loop]
  refine (rahmaniLoopBy_spec key a (le_refl 1) ?_).1
  cases a with
  | nil => simp
  | cons x xs => simp

/-- `rahmaniSortBy key a` preserves length. -/
@[simp]
theorem rahmaniSortBy_length {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) :
    (rahmaniSortBy key a).length = a.length :=
  (rahmaniSortBy_perm key a).length_eq

/-- `rahmaniSortBy key a` is pairwise non-decreasing by `key`. -/
theorem rahmaniSortBy_pairwise {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α) :
    (rahmaniSortBy key a).Pairwise (fun u v ↦ key u ≤ key v) := by
  rw [rahmaniSortBy_eq_ret, rahmaniSortByTime_eq_loop]
  refine (rahmaniLoopBy_spec key a (le_refl 1) ?_).2
  cases a with
  | nil => simp
  | cons x xs => simp

/-- Correctness of `RAHMANI-SORT` (Section 3.3.1, Definition 2, `paper.md:54, 156-170`):
for any `LinearOrder α`, `rahmaniSort a` is a valid sorting of `a`. -/
theorem rahmaniSort_isValidSortResult {α : Type*} [LinearOrder α] (a : List α) :
    IsValidSortResult (· ≤ ·) a (rahmaniSort a) := by
  rw [isValidSortResult_iff, rahmaniSort_eq_by]
  exact ⟨rahmaniSortBy_perm id a, rahmaniSortBy_pairwise id a⟩

/-- `rahmaniSort a` produces the exact same sorted list as Mathlib's `List.insertionSort`. -/
theorem rahmaniSort_eq_insertionSort {α : Type*} [LinearOrder α] (a : List α) :
    rahmaniSort a = a.insertionSort (· ≤ ·) := by
  have hv := rahmaniSort_isValidSortResult a
  rw [isValidSortResult_iff] at hv
  exact (hv.1.trans (List.perm_insertionSort (· ≤ ·) a).symm).eq_of_pairwise'
    hv.2 (List.pairwise_insertionSort (· ≤ ·) a)

/-- Worked example from Definition 2 (`paper.md:54`):
`<13, 4, 1, 45, 30, 8, 10, 7, 5>` sorts to `<1, 4, 5, 7, 8, 10, 13, 30, 45>`. -/
theorem rahmaniSort_paper_example :
    rahmaniSort ([13, 4, 1, 45, 30, 8, 10, 7, 5] : List ℕ) = [1, 4, 5, 7, 8, 10, 13, 30, 45] := by
  rw [rahmaniSort_eq_insertionSort]
  simp [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
    List.orderedInsert_nil]

/-! ### Refutation of Table 1 Stability Claim (`paper.md:113`) and Stable Repair -/

/-- Counterexample 1 (boundary branch `if a[i] ≤ a[1] then j ← 1`, `paper.md:162-163`):
on `[(1, 0), (2, 0), (1, 1)]`, `RAHMANI-SORT` places `(1, 1)` ahead of `(1, 0)`. -/
theorem rahmaniSortBy_counterexample_boundary :
    rahmaniSortBy Prod.fst ([(1, 0), (2, 0), (1, 1)] : List (ℕ × ℕ)) =
      [(1, 1), (1, 0), (2, 0)] := by
  rw [rahmaniSortBy_eq_ret, rahmaniSortByTime_eq_loop]
  rw [rahmaniLoopBy_of_lt _ _ (by decide) (by decide)]
  simp only [TimeM.ret_bind]
  rw [rahmaniStepBy_of_le _ _ (by decide) (by decide) (by decide)]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rw [rahmaniLoopBy_of_lt _ _ (by decide) (by decide)]
  simp only [TimeM.ret_bind]
  rw [rahmaniStepBy_of_lt_le_first _ _ (by decide) (by decide) (by decide) (by decide)]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rw [shiftLoop_succ_of_lt _ (by decide) (by decide)]
  simp only [TimeM.ret_bind]
  rw [shiftLoop_succ_of_lt _ (by decide) (by decide)]
  simp only [TimeM.ret_bind, shiftLoop_zero, TimeM.ret_pure]
  rw [rahmaniLoopBy_of_ge _ _ (by decide) (by decide)]
  simp

/-- Counterexample 2 (`ISEARCH` branch `if key = a[mid] then return mid + 1`, `paper.md:182-183`):
on `[(0, 0), (1, 0), (1, 1), (2, 0), (1, 2)]`, `a[5] = (1, 2)` has key strictly between
`a[1] = (0, 0)` and `a[4] = (2, 0)`, so `ISEARCH` is invoked and returns `mid + 1 = 3`,
placing `(1, 2)` ahead of `(1, 1)`. -/
theorem rahmaniSortBy_counterexample_isearch :
    rahmaniSortBy Prod.fst ([(0, 0), (1, 0), (1, 1), (2, 0), (1, 2)] : List (ℕ × ℕ)) =
      [(0, 0), (1, 0), (1, 2), (1, 1), (2, 0)] := by
  rw [rahmaniSortBy_eq_ret, rahmaniSortByTime_eq_loop]
  rw [rahmaniLoopBy_of_lt _ _ (by decide) (by decide)]
  simp only [TimeM.ret_bind]
  rw [rahmaniStepBy_of_le _ _ (by decide) (by decide) (by decide)]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rw [rahmaniLoopBy_of_lt _ _ (by decide) (by decide)]
  simp only [TimeM.ret_bind]
  rw [rahmaniStepBy_of_le _ _ (by decide) (by decide) (by decide)]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rw [rahmaniLoopBy_of_lt _ _ (by decide) (by decide)]
  simp only [TimeM.ret_bind]
  rw [rahmaniStepBy_of_le _ _ (by decide) (by decide) (by decide)]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rw [rahmaniLoopBy_of_lt _ _ (by decide) (by decide)]
  simp only [TimeM.ret_bind]
  rw [rahmaniStepBy_of_mid _ _ (by decide) (by decide) (by decide) (by decide)]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  have hsr :
      (iSearchLoop Prod.fst ([(0, 0), (1, 0), (1, 1), (2, 0), (1, 2)] : List (ℕ × ℕ))
        ([(0, 0), (1, 0), (1, 1), (2, 0), (1, 2)][1 + 1 + 1 + 1]).1 1 (1 + 1 + 1 + 1)
        (by decide) (by decide)).ret = 3 := by
    rw [iSearchLoop_of_le _ _ _ (by decide) (by decide) (by decide)]
    simp
  rw [hsr]
  rw [shiftLoop_succ_of_lt _ (by decide) (by decide)]
  simp only [TimeM.ret_bind]
  rw [shiftLoop_succ_of_lt _ (by decide) (by decide)]
  simp only [TimeM.ret_bind]
  rw [shiftLoop_succ_of_ge _ (by decide) (by decide)]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  rw [rahmaniLoopBy_of_ge _ _ (by decide) (by decide)]
  simp

/-- Refutation of Table 1 (`paper.md:113`): `RAHMANI-SORT` is NOT stable. -/
theorem not_isStableSortOn_rahmaniSortBy :
    ¬ IsStableSortOn (Prod.fst : ℕ × ℕ → ℕ) (rahmaniSortBy Prod.fst) := by
  rw [isStableSortOn_iff]
  intro hstable
  have h := hstable [(1, 0), (2, 0), (1, 1)] 1
  rw [rahmaniSortBy_counterexample_boundary] at h
  simp at h

/-- Specification of `upperBoundSearchLoop`: returns the smallest 1-based index `j₁` such that
all elements before `j₁ - 1` have key `≤ x` and all elements from `j₁ - 1` have key `> x`. -/
theorem upperBoundSearchLoop_spec {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (x : κ) {i₀ : ℕ} (hi₀ : i₀ ≤ a.length)
    (hsort : (a.take i₀).Pairwise (fun u v ↦ key u ≤ key v)) :
    ∀ (lower upper : ℕ) (hlo : 1 ≤ lower) (hlo_le : lower ≤ i₀ + 1) (hup : upper ≤ i₀),
      (∀ (m : ℕ) (hm : m < lower - 1), key (a[m]'(by omega)) ≤ x) →
      (∀ (m : ℕ), upper ≤ m → (hm : m < i₀) → x < key (a[m]'(by omega))) →
      let j₁ := upperBoundSearchLoop key a x lower upper hlo (by omega)
      1 ≤ j₁ ∧ j₁ ≤ i₀ + 1 ∧
        (∀ (m : ℕ), m < j₁ - 1 → (hmi : m < i₀) → key (a[m]'(by omega)) ≤ x) ∧
        (∀ (m : ℕ), j₁ - 1 ≤ m → (hm : m < i₀) → x < key (a[m]'(by omega))) := by
  intro lower upper hlo hlo_le hup hL hR
  suffices h : ∀ d, upper + 1 - lower = d →
      let j₁ := upperBoundSearchLoop key a x lower upper hlo (by omega)
      1 ≤ j₁ ∧ j₁ ≤ i₀ + 1 ∧
        (∀ (m : ℕ), m < j₁ - 1 → (hmi : m < i₀) → key (a[m]'(by omega)) ≤ x) ∧
        (∀ (m : ℕ), j₁ - 1 ≤ m → (hm : m < i₀) → x < key (a[m]'(by omega))) from h _ rfl
  intro d
  induction d using Nat.strong_induction_on generalizing lower upper with
  | ind d ih =>
    intro hd
    by_cases hle : lower ≤ upper
    · rw [upperBoundSearchLoop_of_le key a x hlo (by omega) hle]
      dsimp only
      set mid := (lower + upper) / 2
      split_ifs with hlt
      · refine ih ((mid - 1) + 1 - lower) (by omega) lower (mid - 1) hlo hlo_le (by omega) hL
          ?_ rfl
        intro m _hm hmi
        exact lt_of_lt_of_le hlt (pairwise_take_mono hi₀ hsort (by omega) hmi (by omega))
      · refine ih (upper + 1 - (mid + 1)) (by omega) (mid + 1) upper (by omega) (by omega) hup
          ?_ hR rfl
        intro m _hm
        exact (pairwise_take_mono hi₀ hsort (by omega) (by omega) (by omega)).trans (not_lt.mp hlt)
    · rw [upperBoundSearchLoop_of_gt key a x hlo (by omega) hle]
      exact ⟨hlo, hlo_le, fun m hm _ ↦ hL m hm, fun m hm hmi ↦ hR m (by omega) hmi⟩

/-- One step of `stableRahmaniSortBy` preserves permutation, sorted prefix, and equal-key order. -/
private theorem stableRahmaniStepBy_spec {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hi : i₀ < a.length)
    (hpref : (a.take i₀).Pairwise (fun u v ↦ key u ≤ key v)) :
    let a' := stableRahmaniStepBy key a i₀ h1 hi
    a'.Perm a ∧
      (a'.take (i₀ + 1)).Pairwise (fun u v ↦ key u ≤ key v) ∧
      ∀ k : κ, a'.filter (fun x ↦ decide (key x = k)) =
        a.filter (fun x ↦ decide (key x = k)) := by
  by_cases hle : key a[i₀ - 1] ≤ key a[i₀]
  · rw [stableRahmaniStepBy_of_le key a h1 hi hle]
    refine ⟨List.Perm.refl a, ?_, fun _ ↦ rfl⟩
    have htake : a.take (i₀ + 1) = a.take i₀ ++ [a[i₀]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    rw [htake, List.pairwise_append]
    refine ⟨hpref, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy; subst hy
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨m, hm, rfl⟩
    simp only [List.length_take] at hm
    rw [List.getElem_take]
    exact (pairwise_take_mono (le_of_lt hi) hpref (by omega) (by omega) (by omega)).trans hle
  · by_cases hfirst : key a[i₀] < key a[0]
    · rw [stableRahmaniStepBy_of_lt_first key a h1 hi hle hfirst]
      refine ⟨shiftInsert_perm a (Nat.zero_le i₀) hi, ?_, ?_⟩
      · exact shiftInsert_pairwise_take a (Nat.zero_le i₀) hi hpref
          (fun _ hm ↦ absurd hm (Nat.not_lt_zero _))
          (fun m _ hmi ↦ le_of_lt (lt_of_lt_of_le hfirst
            (pairwise_take_mono (le_of_lt hi) hpref (by omega) hmi (Nat.zero_le m))))
      · intro k
        exact shiftInsert_filter key a (Nat.zero_le i₀) hi
          (fun m _ hmi ↦ ne_of_gt (lt_of_lt_of_le hfirst
            (pairwise_take_mono (le_of_lt hi) hpref (by omega) hmi (Nat.zero_le m)))) k
    · rw [stableRahmaniStepBy_of_mid key a h1 hi hle hfirst]
      dsimp only
      have hub := upperBoundSearchLoop_spec key a (key a[i₀]) (le_of_lt hi) hpref 1 i₀
        (le_refl 1) (by omega) (le_refl i₀) (fun _ hm ↦ absurd hm (by omega))
        (fun _ hm hmi ↦ absurd hm (by omega))
      rcases hub with ⟨hj1, hji, hL, hR⟩
      set j₀ := upperBoundSearchLoop key a (key a[i₀]) 1 i₀ (by omega) (by omega) - 1
      have hj₀ : j₀ ≤ i₀ := by omega
      refine ⟨shiftInsert_perm a hj₀ hi,
        shiftInsert_pairwise_take a hj₀ hi hpref (fun m hm ↦ hL m hm (by omega))
          (fun m hm hmi ↦ le_of_lt (hR m hm hmi)), ?_⟩
      intro k
      exact shiftInsert_filter key a hj₀ hi (fun m hm hmi ↦ ne_of_gt (hR m hm hmi)) k

private theorem stableRahmaniLoopBy_spec {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀)
    (hpref : (a.take i₀).Pairwise (fun u v ↦ key u ≤ key v)) :
    (stableRahmaniLoopBy key a i₀ h1).Perm a ∧
      (stableRahmaniLoopBy key a i₀ h1).Pairwise (fun u v ↦ key u ≤ key v) ∧
      ∀ k : κ, (stableRahmaniLoopBy key a i₀ h1).filter (fun x ↦ decide (key x = k)) =
        a.filter (fun x ↦ decide (key x = k)) := by
  suffices h : ∀ d, a.length - i₀ = d →
      (stableRahmaniLoopBy key a i₀ h1).Perm a ∧
        (stableRahmaniLoopBy key a i₀ h1).Pairwise (fun u v ↦ key u ≤ key v) ∧
        ∀ k : κ, (stableRahmaniLoopBy key a i₀ h1).filter (fun x ↦ decide (key x = k)) =
          a.filter (fun x ↦ decide (key x = k)) from h _ rfl
  intro d
  induction d generalizing a i₀ with
  | zero =>
    intro hd
    have hge : ¬ i₀ < a.length := by omega
    rw [stableRahmaniLoopBy_of_ge key a h1 hge]
    have htake : a.take i₀ = a := List.take_of_length_le (by omega)
    rw [htake] at hpref
    exact ⟨List.Perm.refl a, hpref, fun _ ↦ rfl⟩
  | succ d ih =>
    intro hd
    have hi : i₀ < a.length := by omega
    rw [stableRahmaniLoopBy_of_lt key a h1 hi]
    have hstep := stableRahmaniStepBy_spec key a h1 hi hpref
    have hrec := ih (stableRahmaniStepBy key a i₀ h1 hi) (by omega) hstep.2.1
      (by simp only [stableRahmaniStepBy_length]; omega)
    exact ⟨hrec.1.trans hstep.1, hrec.2.1, fun k ↦ (hrec.2.2 k).trans (hstep.2.2 k)⟩

/-- The stability-repaired variant `stableRahmaniSortBy` produces a sorted permutation. -/
theorem stableRahmaniSortBy_perm_and_pairwise {α κ : Type*} [LinearOrder κ]
    (key : α → κ) (a : List α) :
    (stableRahmaniSortBy key a).Perm a ∧
      (stableRahmaniSortBy key a).Pairwise (fun u v ↦ key u ≤ key v) := by
  rw [stableRahmaniSortBy_eq_loop]
  have h := stableRahmaniLoopBy_spec key a (le_refl 1) (by cases a <;> simp)
  exact ⟨h.1, h.2.1⟩

/-- The stability-repaired variant `stableRahmaniSortBy` IS stable. -/
theorem stableRahmaniSortBy_stable {α κ : Type*} [LinearOrder κ] (key : α → κ) :
    IsStableSortOn key (stableRahmaniSortBy key) := by
  rw [isStableSortOn_iff]
  intro a k
  rw [stableRahmaniSortBy_eq_loop]
  exact (stableRahmaniLoopBy_spec key a (le_refl 1) (by cases a <;> simp)).2.2 k

/-! ### Correctness and Stability of Classical `INSERTION-SORT` (Section 4.2, Table 2) -/

/-- Exact specification of `insertionWhileLoop`: connects its returned list to `shiftLoop` and
gives exact counts of `whileTest`, `shiftWrite`, `shiftDec`, and `keyComparisons`. -/
theorem insertionWhileLoop_spec {α κ : Type*} [LinearOrder κ] (key : α → κ) (v : α) (a : List α) :
    ∀ (i : ℕ) (hi : i < a.length),
      (insertionWhileLoop key v a i hi).ret.2 ≤ i ∧
        (insertionWhileLoop key v a i hi).ret.1 =
          (shiftLoop a (insertionWhileLoop key v a i hi).ret.2 i hi).ret ∧
        (∀ (m : ℕ), (insertionWhileLoop key v a i hi).ret.2 ≤ m →
          (hm : m < i) → key v < key (a[m]'(by omega))) ∧
        (∀ (_hpos_pos : 0 < (insertionWhileLoop key v a i hi).ret.2),
          ¬ key v < key (a[(insertionWhileLoop key v a i hi).ret.2 - 1]'(by
            have := (insertionWhileLoop_ret_length_and_le key v a i hi).2
            omega))) ∧
        (insertionWhileLoop key v a i hi).time =
          { whileTest := i - (insertionWhileLoop key v a i hi).ret.2 + 1
            shiftWrite := i - (insertionWhileLoop key v a i hi).ret.2
            shiftDec := i - (insertionWhileLoop key v a i hi).ret.2
            keyComparisons :=
              if (insertionWhileLoop key v a i hi).ret.2 = 0 then i
              else i - (insertionWhileLoop key v a i hi).ret.2 + 1 }
  | 0, h0 => by
    have hpos0 : (insertionWhileLoop key v a 0 h0).ret.2 = 0 := by
      simp [insertionWhileLoop_zero]
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · simp [insertionWhileLoop_zero, shiftLoop_zero]
    · intro m _ hm; exact absurd hm (Nat.not_lt_zero _)
    · intro hlt; omega
    · simp only [hpos0, Nat.sub_zero, zero_add, ↓reduceIte]
      ext <;> simp [insertionWhileLoop_zero]
  | m + 1, hm => by
    by_cases hlt : key v < key a[m]
    · have ih := insertionWhileLoop_spec key v (a.set (m + 1) a[m]) m
        (by simpa [List.length_set] using Nat.lt_of_succ_lt hm)
      rcases ih with ⟨hpos, hret, hright, hleft, htime⟩
      have heq := insertionWhileLoop_succ_of_lt key v a hm hlt
      have hret_eq : (insertionWhileLoop key v a (m + 1) hm).ret =
          (insertionWhileLoop key v (a.set (m + 1) a[m]) m
            (by simpa [List.length_set] using Nat.lt_of_succ_lt hm)).ret := by
        simp [heq]
      have htime_eq : (insertionWhileLoop key v a (m + 1) hm).time =
          .oneWhileCmp + (.oneShiftWrite + (.oneShiftDec +
            (insertionWhileLoop key v (a.set (m + 1) a[m]) m
              (by simpa [List.length_set] using Nat.lt_of_succ_lt hm)).time)) := by
        simp [heq]
      have hpos_lt :
          (insertionWhileLoop key v (a.set (m + 1) a[m]) m
            (by simpa [List.length_set] using Nat.lt_of_succ_lt hm)).ret.2 < m + 1 := by omega
      refine ⟨by rw [hret_eq]; omega, ?_, ?_, ?_, ?_⟩
      · rw [hret_eq, shiftLoop_succ_of_lt a hm hpos_lt]
        simpa [TimeM.ret_bind] using hret
      · intro t ht htm
        rw [hret_eq] at ht
        by_cases hteq : t = m
        · subst hteq; exact hlt
        · have h1 := hright t ht (by omega)
          rwa [List.getElem_set_ne (by omega)] at h1
      · intro hpos_pos
        have hpos_pos' : 0 < (insertionWhileLoop key v (a.set (m + 1) a[m]) m
            (by simpa [List.length_set] using Nat.lt_of_succ_lt hm)).ret.2 := by
          rwa [hret_eq] at hpos_pos
        have h1 := hleft hpos_pos'
        rw [List.getElem_set_ne (by omega)] at h1
        simpa only [hret_eq] using h1
      · rw [htime_eq, htime, hret_eq]
        by_cases hp0 : (insertionWhileLoop key v (a.set (m + 1) a[m]) m
            (by simpa [List.length_set] using Nat.lt_of_succ_lt hm)).ret.2 = 0
        · ext <;> simp [hp0] <;> omega
        · ext <;> simp [hp0] <;> omega
    · have heq := insertionWhileLoop_succ_of_ge key v a hm hlt
      have hret_eq : (insertionWhileLoop key v a (m + 1) hm).ret = (a, m + 1) := by
        simp [heq]
      have htime_eq : (insertionWhileLoop key v a (m + 1) hm).time = .oneWhileCmp := by
        simp [heq]
      refine ⟨by rw [hret_eq], ?_, ?_, ?_, ?_⟩
      · rw [hret_eq, shiftLoop_succ_of_ge a hm (by omega)]
        simp
      · intro t ht htm; rw [hret_eq] at ht; omega
      · intro _; simpa only [hret_eq, Nat.add_sub_cancel] using hlt
      · rw [htime_eq, hret_eq]
        ext <;> simp

/-- One outer iteration of classical `INSERTION-SORT` preserves permutation, sorted prefix,
and equal-key filter. -/
private theorem insertionStepBy_spec {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    {j₀ : ℕ} (hj : j₀ < a.length)
    (hpref : (a.take j₀).Pairwise (fun u v ↦ key u ≤ key v)) :
    let a' := (insertionStepBy key a j₀ hj).ret
    a'.Perm a ∧
      (a'.take (j₀ + 1)).Pairwise (fun u v ↦ key u ≤ key v) ∧
      a'.drop (j₀ + 1) = a.drop (j₀ + 1) ∧
      ∀ k : κ, a'.filter (fun x ↦ decide (key x = k)) =
        a.filter (fun x ↦ decide (key x = k)) := by
  rw [insertionStepBy_eq]
  simp only [TimeM.ret_bind, TimeM.ret_pure]
  have hw := insertionWhileLoop_spec key a[j₀] a j₀ hj
  rcases hw with ⟨hpos, hret, hright, hleft, _⟩
  set pos := (insertionWhileLoop key a[j₀] a j₀ hj).ret.2
  rw [hret]
  refine ⟨shiftInsert_perm a hpos hj, ?_, shiftInsert_drop a hpos hj, ?_⟩
  · refine shiftInsert_pairwise_take a hpos hj hpref ?_ (fun m hm hmj ↦ le_of_lt (hright m hm hmj))
    intro m hm
    have hge := hleft (by omega)
    exact (pairwise_take_mono (le_of_lt hj) hpref (by omega) (by omega) (by omega)).trans
      (not_lt.mp hge)
  · intro k
    exact shiftInsert_filter key a hpos hj (fun m hm hmj ↦ ne_of_gt (hright m hm hmj)) k

private theorem insertionLoopBy_spec {α κ : Type*} [LinearOrder κ] (key : α → κ) (a : List α)
    (j₀ : ℕ) (hpref : (a.take j₀).Pairwise (fun u v ↦ key u ≤ key v)) :
    (insertionLoopBy key a j₀).ret.Perm a ∧
      (insertionLoopBy key a j₀).ret.Pairwise (fun u v ↦ key u ≤ key v) ∧
      ∀ k : κ, (insertionLoopBy key a j₀).ret.filter (fun x ↦ decide (key x = k)) =
        a.filter (fun x ↦ decide (key x = k)) := by
  suffices h : ∀ d, a.length - j₀ = d →
      (insertionLoopBy key a j₀).ret.Perm a ∧
        (insertionLoopBy key a j₀).ret.Pairwise (fun u v ↦ key u ≤ key v) ∧
        ∀ k : κ, (insertionLoopBy key a j₀).ret.filter (fun x ↦ decide (key x = k)) =
          a.filter (fun x ↦ decide (key x = k)) from h _ rfl
  intro d
  induction d generalizing a j₀ with
  | zero =>
    intro hd
    have hge : ¬ j₀ < a.length := by omega
    have hret : (insertionLoopBy key a j₀).ret = a := by
      rw [insertionLoopBy_of_ge key a hge]
      simp
    rw [hret]
    have htake : a.take j₀ = a := List.take_of_length_le (by omega)
    rw [htake] at hpref
    exact ⟨List.Perm.refl a, hpref, fun _ ↦ rfl⟩
  | succ d ih =>
    intro hd
    have hj : j₀ < a.length := by omega
    rw [insertionLoopBy_of_lt key a hj]
    simp only [TimeM.ret_bind]
    have hstep := insertionStepBy_spec key a hj hpref
    have hrec := ih (insertionStepBy key a j₀ hj).ret (j₀ + 1) hstep.2.1
      (by simp only [insertionStepBy_ret_length]; omega)
    exact ⟨hrec.1.trans hstep.1, hrec.2.1, fun k ↦ (hrec.2.2 k).trans (hstep.2.2.2 k)⟩

/-- Classical `INSERTION-SORT` (Section 4.2, Table 2) produces a valid sorted permutation. -/
theorem insertionSortImperative_isValidSortResult {α : Type*} [LinearOrder α] (a : List α) :
    IsValidSortResult (· ≤ ·) a (insertionSortImperative a) := by
  rw [isValidSortResult_iff, insertionSortImperative_eq_by, insertionSortBy_eq_ret,
    insertionSortByTime_eq_loop]
  have h := insertionLoopBy_spec id a 1 (by cases a <;> simp)
  exact ⟨h.1, h.2.1⟩

/-- Classical imperative `INSERTION-SORT` matches Mathlib's `List.insertionSort`. -/
theorem insertionSortImperative_eq_insertionSort {α : Type*} [LinearOrder α] (a : List α) :
    insertionSortImperative a = a.insertionSort (· ≤ ·) := by
  have hv := insertionSortImperative_isValidSortResult a
  rw [isValidSortResult_iff] at hv
  exact (hv.1.trans (List.perm_insertionSort (· ≤ ·) a).symm).eq_of_pairwise'
    hv.2 (List.pairwise_insertionSort (· ≤ ·) a)

/-- Classical `INSERTION-SORT` IS stable (Table 1, `paper.md:110`). -/
theorem insertionSortBy_stable {α κ : Type*} [LinearOrder κ] (key : α → κ) :
    IsStableSortOn key (insertionSortBy key) := by
  rw [isStableSortOn_iff]
  intro a k
  rw [insertionSortBy_eq_ret, insertionSortByTime_eq_loop]
  exact (insertionLoopBy_spec key a 1 (by cases a <;> simp)).2.2 k

/-! ### Exact Shift Count = Inversion Count on Duplicate-Free Inputs -/

/-- `countP (fun y ↦ decide (x < y))` on a sorted prefix `a.take i₀` equals `i₀ - j₀` whenever
`j₀` is the strict cut separating `< x` from `> x`. -/
private theorem countP_gt_of_strict_cut {α : Type*} [LinearOrder α] (a : List α) (x : α)
    {j₀ i₀ : ℕ} (hji : j₀ ≤ i₀) (hi : i₀ ≤ a.length)
    (hL : ∀ (m : ℕ) (hm : m < j₀), a[m]'(by omega) < x)
    (hR : ∀ (m : ℕ), j₀ ≤ m → (hm : m < i₀) → x < a[m]'(by omega)) :
    (a.take i₀).countP (fun y ↦ decide (x < y)) = i₀ - j₀ := by
  rw [← list_take_two_cuts a hji hi, List.countP_append]
  have hzero : (a.take j₀).countP (fun y ↦ decide (x < y)) = 0 := by
    rw [List.countP_eq_zero]
    intro y hy
    rw [List.mem_iff_getElem] at hy
    rcases hy with ⟨m, hm, rfl⟩
    simp only [List.length_take] at hm
    rw [List.getElem_take]
    simp [not_lt_of_gt (hL m (by omega))]
  have hall : ((a.drop j₀).take (i₀ - j₀)).countP (fun y ↦ decide (x < y)) =
      ((a.drop j₀).take (i₀ - j₀)).length := by
    rw [List.countP_eq_length]
    intro y hy
    rw [List.mem_iff_getElem] at hy
    rcases hy with ⟨t, ht, rfl⟩
    simp only [List.length_take, List.length_drop] at ht
    rw [List.getElem_take, List.getElem_drop]
    simp [hR (j₀ + t) (by omega) (by omega)]
  rw [hzero, hall, zero_add, List.length_take, List.length_drop]
  omega

private theorem inversionCount_append {α : Type*} [LinearOrder α] (l₁ l₂ : List α) :
    inversionCount (l₁ ++ l₂) =
      inversionCount l₁ + inversionCount l₂ +
        (l₂.map (fun x ↦ l₁.countP (fun y ↦ decide (x < y)))).sum := by
  induction l₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton l₂ x ih =>
    rw [← List.append_assoc, inversionCount_append_singleton, ih,
      inversionCount_append_singleton, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, List.countP_append]
    omega

/-- Inversions of a sorted list are zero. -/
theorem inversionCount_eq_zero_of_pairwise {α : Type*} [LinearOrder α] {a : List α}
    (h : a.Pairwise (· ≤ ·)) : inversionCount a = 0 := by
  induction a with
  | nil => exact inversionCount_nil
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    rw [inversionCount_cons, ih h.2, add_zero, List.countP_eq_zero]
    intro y hy
    simp [not_lt_of_ge (h.1 y hy)]

/-- Inversions of a strictly decreasing list of length `n` equal `n * (n - 1) / 2`. -/
theorem inversionCount_of_pairwise_gt {α : Type*} [LinearOrder α] {a : List α}
    (h : a.Pairwise (· > ·)) : inversionCount a = a.length * (a.length - 1) / 2 := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    rw [inversionCount_cons, ih h.2]
    have hall : xs.countP (fun y ↦ decide (y < x)) = xs.length := by
      rw [List.countP_eq_length]
      intro y hy
      simp [h.1 y hy]
    rw [hall, List.length_cons, Nat.add_sub_cancel]
    exact nat_tri_succ xs.length

/-- Fundamental involution identity: for any duplicate-free list `a`,
`inversionCount a + inversionCount a.reverse = a.length * (a.length - 1) / 2`. -/
theorem inversionCount_add_reverse {α : Type*} [LinearOrder α] {a : List α} (hnd : a.Nodup) :
    inversionCount a + inversionCount a.reverse = a.length * (a.length - 1) / 2 := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [inversionCount_cons, List.reverse_cons, inversionCount_append_singleton,
      List.countP_reverse]
    have hpart : xs.countP (fun y ↦ decide (y < x)) + xs.countP (fun y ↦ decide (x < y)) =
        xs.length := by
      clear ih
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.mem_cons, not_or] at hnd
        simp only [List.countP_cons, List.length_cons]
        have hrec := ihy ⟨hnd.1.2, (List.nodup_cons.mp hnd.2).2⟩
        rcases lt_trichotomy y x with hlt | rfl | hgt
        · simp [hlt, not_lt_of_gt hlt]; omega
        · exact absurd rfl hnd.1.1
        · simp [hgt, not_lt_of_gt hgt]; omega
    have hih := ih hnd.2
    rw [List.length_cons, Nat.add_sub_cancel]
    have htri := nat_tri_succ xs.length
    omega

/-- Shared step-reduction helper for relating shift counts to `inversionCount`. -/
private theorem inversionCount_step_diff {α : Type*} [LinearOrder α] (a a' : List α) {i₀ : ℕ}
    (hi : i₀ < a.length) (hperm : a'.Perm a)
    (hpref : (a.take i₀).Pairwise (· ≤ ·)) (hpref' : (a'.take (i₀ + 1)).Pairwise (· ≤ ·))
    (hdrop : a'.drop (i₀ + 1) = a.drop (i₀ + 1)) :
    inversionCount a =
      inversionCount a' + (a.take i₀).countP (fun y ↦ decide (a[i₀] < y)) := by
  have ha_split : a = a.take (i₀ + 1) ++ a.drop (i₀ + 1) := (List.take_append_drop _ _).symm
  have ht_split : a.take (i₀ + 1) = a.take i₀ ++ [a[i₀]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  have hinv_a : inversionCount a =
      inversionCount (a.drop (i₀ + 1)) +
        ((a.drop (i₀ + 1)).map (fun x ↦ (a.take (i₀ + 1)).countP (fun y ↦ decide (x < y)))).sum +
        (a.take i₀).countP (fun y ↦ decide (a[i₀] < y)) := by
    conv_lhs => rw [ha_split]
    rw [inversionCount_append, ht_split, inversionCount_append_singleton,
      inversionCount_eq_zero_of_pairwise hpref]
    omega
  have hperm_take : (a'.take (i₀ + 1)).Perm (a.take (i₀ + 1)) := by
    have hp : (a'.take (i₀ + 1) ++ a.drop (i₀ + 1)).Perm
        (a.take (i₀ + 1) ++ a.drop (i₀ + 1)) := by
      have h1 : a'.take (i₀ + 1) ++ a.drop (i₀ + 1) = a' := by
        rw [← hdrop, List.take_append_drop]
      rw [h1, List.take_append_drop]
      exact hperm
    exact (List.perm_append_right_iff (a.drop (i₀ + 1))).mp hp
  have hinv_a' : inversionCount a' =
      inversionCount (a.drop (i₀ + 1)) +
        ((a.drop (i₀ + 1)).map
          (fun x ↦ (a.take (i₀ + 1)).countP (fun y ↦ decide (x < y)))).sum := by
    have ha'_split : a' = a'.take (i₀ + 1) ++ a'.drop (i₀ + 1) := (List.take_append_drop _ _).symm
    conv_lhs => rw [ha'_split]
    rw [inversionCount_append, inversionCount_eq_zero_of_pairwise hpref', hdrop, zero_add]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    exact hperm_take.countP_eq _
  omega

/-- At step `i₀`, on a `Nodup` list with sorted prefix `a.take i₀`, `rahmaniStepBy` performs
exactly `(a.take i₀).countP (fun y ↦ decide (a[i₀] < y))` shifts. -/
private theorem rahmaniStepBy_shiftWrite_nodup {α : Type*} [LinearOrder α] (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hi : i₀ < a.length) (hnd : a.Nodup)
    (hpref : (a.take i₀).Pairwise (· ≤ ·)) :
    (rahmaniStepBy id a i₀ h1 hi).time.shiftWrite =
      (a.take i₀).countP (fun y ↦ decide (a[i₀] < y)) := by
  have hne : ∀ (m : ℕ) (hm : m < i₀), a[m]'(by omega) ≠ a[i₀] := fun m hm heq ↦ by
    have hinj := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨m, by omega⟩) (a₂ := ⟨i₀, hi⟩) heq
    simp at hinj; omega
  by_cases hle : a[i₀ - 1] ≤ a[i₀]
  · rw [rahmaniStepBy_of_le id a h1 hi hle]
    have hcut := countP_gt_of_strict_cut a a[i₀] (le_refl i₀) (le_of_lt hi)
      (fun m hm ↦ lt_of_le_of_ne
        ((pairwise_take_mono (le_of_lt hi) hpref hm (by omega) (by omega)).trans hle) (hne m hm))
      (fun _ hm hmi ↦ absurd hm (by omega))
    simp [hcut]
  · by_cases hfirst : a[i₀] ≤ a[0]
    · rw [rahmaniStepBy_of_lt_le_first id a h1 hi hle hfirst]
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      rw [shiftLoop_time a 0 i₀ hi (Nat.zero_le i₀)]
      have hcut := countP_gt_of_strict_cut a a[i₀] (Nat.zero_le i₀) (le_of_lt hi)
        (fun _ hm ↦ absurd hm (Nat.not_lt_zero _))
        (fun m _ hmi ↦ lt_of_le_of_ne
          (hfirst.trans (pairwise_take_mono (le_of_lt hi) hpref (by omega) hmi (Nat.zero_le m)))
          (Ne.symm (hne m hmi)))
      simp [hcut]
    · rw [rahmaniStepBy_of_mid id a h1 hi hle hfirst]
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, id_eq]
      have hsr := iSearchLoop_spec id a a[i₀] (le_of_lt hi) hpref 1 i₀ (le_refl 1) (by omega)
        (le_refl i₀) (fun _ hm ↦ absurd hm (by omega)) (fun _ hm hmi ↦ absurd hm (by omega))
      rcases hsr with ⟨hj1, hji, _, _, hstrict⟩
      rcases hstrict hne with ⟨hL, hR⟩
      set j₀ := (iSearchLoop id a a[i₀] 1 i₀ (by omega) (by omega)).ret - 1
      have hj₀ : j₀ ≤ i₀ := by omega
      have hts := (iSearchLoop_time_spec id a a[i₀] 1 i₀ (by omega) (by omega)).2.2.2.2.2.2.2.2.2.1
      rw [shiftLoop_time a j₀ i₀ hi hj₀]
      have hcut := countP_gt_of_strict_cut a a[i₀] hj₀ (le_of_lt hi)
        (fun m hm ↦ hL m hm (by omega)) hR
      simp [hts, hcut]

private theorem rahmaniLoopBy_shiftWrite_nodup {α : Type*} [LinearOrder α] (a : List α)
    {i₀ : ℕ} (h1 : 1 ≤ i₀) (hnd : a.Nodup) (hpref : (a.take i₀).Pairwise (· ≤ ·)) :
    (rahmaniLoopBy id a i₀ h1).time.shiftWrite = inversionCount a := by
  suffices h : ∀ d, a.length - i₀ = d →
      (rahmaniLoopBy id a i₀ h1).time.shiftWrite = inversionCount a from h _ rfl
  intro d
  induction d generalizing a i₀ with
  | zero =>
    intro hd
    have hge : ¬ i₀ < a.length := by omega
    rw [rahmaniLoopBy_of_ge id a h1 hge]
    have htake : a.take i₀ = a := List.take_of_length_le (by omega)
    rw [htake] at hpref
    simp [inversionCount_eq_zero_of_pairwise hpref]
  | succ d ih =>
    intro hd
    have hi : i₀ < a.length := by omega
    rw [rahmaniLoopBy_of_lt id a h1 hi]
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hstep := rahmaniStepBy_spec id a h1 hi hpref
    set a' := (rahmaniStepBy id a i₀ h1 hi).ret
    have hnd' : a'.Nodup := hstep.1.nodup_iff.mpr hnd
    have hrec := ih a' (by omega) hnd' hstep.2.1
      (by simp only [a', rahmaniStepBy_ret_length]; omega)
    have hsw := rahmaniStepBy_shiftWrite_nodup a h1 hi hnd hpref
    have hdiff := inversionCount_step_diff a a' hi hstep.1 hpref hstep.2.1 hstep.2.2
    simp only [RahmaniStepCounts.add_shiftWrite, hsw, hrec]
    omega

/-- On any duplicate-free input list `a`, the total number of array shifts (`shiftWrite`)
performed by `RAHMANI-SORT` equals `inversionCount a`. -/
theorem rahmaniSortTime_shiftWrite_eq_inversionCount {α : Type*} [LinearOrder α]
    {a : List α} (hnd : a.Nodup) :
    (rahmaniSortTime a).time.shiftWrite = inversionCount a := by
  rw [rahmaniSortTime_eq_by, rahmaniSortByTime_eq_loop]
  exact rahmaniLoopBy_shiftWrite_nodup a (le_refl 1) hnd (by cases a <;> simp)

private theorem insertionStepBy_shiftWrite_nodup {α : Type*} [LinearOrder α] (a : List α)
    {j₀ : ℕ} (hj : j₀ < a.length) (hnd : a.Nodup)
    (hpref : (a.take j₀).Pairwise (· ≤ ·)) :
    (insertionStepBy id a j₀ hj).time.shiftWrite =
      (a.take j₀).countP (fun y ↦ decide (a[j₀] < y)) := by
  have hne : ∀ (m : ℕ) (hm : m < j₀), a[m]'(by omega) ≠ a[j₀] := fun m hm heq ↦ by
    have hinj := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨m, by omega⟩) (a₂ := ⟨j₀, hj⟩) heq
    simp at hinj; omega
  rw [insertionStepBy_eq]
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  have hw := insertionWhileLoop_spec id a[j₀] a j₀ hj
  rcases hw with ⟨hpos, _, hright, hleft, htime⟩
  set pos := (insertionWhileLoop id a[j₀] a j₀ hj).ret.2
  have hL : ∀ (m : ℕ) (hm : m < pos), a[m]'(by omega) < a[j₀] := fun m hm ↦
    lt_of_le_of_ne
      ((pairwise_take_mono (le_of_lt hj) hpref (by omega) (by omega) (by omega)).trans
        (not_lt.mp (hleft (by omega))))
      (hne m (by omega))
  have hcut := countP_gt_of_strict_cut a a[j₀] hpos (le_of_lt hj) hL hright
  simp [htime, hcut]

private theorem insertionLoopBy_shiftWrite_nodup {α : Type*} [LinearOrder α] (a : List α)
    (j₀ : ℕ) (hnd : a.Nodup) (hpref : (a.take j₀).Pairwise (· ≤ ·)) :
    (insertionLoopBy id a j₀).time.shiftWrite = inversionCount a := by
  suffices h : ∀ d, a.length - j₀ = d →
      (insertionLoopBy id a j₀).time.shiftWrite = inversionCount a from h _ rfl
  intro d
  induction d generalizing a j₀ with
  | zero =>
    intro hd
    have hge : ¬ j₀ < a.length := by omega
    rw [insertionLoopBy_of_ge id a hge]
    have htake : a.take j₀ = a := List.take_of_length_le (by omega)
    rw [htake] at hpref
    simp [inversionCount_eq_zero_of_pairwise hpref]
  | succ d ih =>
    intro hd
    have hj : j₀ < a.length := by omega
    rw [insertionLoopBy_of_lt id a hj]
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hstep := insertionStepBy_spec id a hj hpref
    set a' := (insertionStepBy id a j₀ hj).ret
    have hnd' : a'.Nodup := hstep.1.nodup_iff.mpr hnd
    have hrec := ih a' (j₀ + 1) hnd' hstep.2.1
      (by simp only [a', insertionStepBy_ret_length]; omega)
    have hsw := insertionStepBy_shiftWrite_nodup a hj hnd hpref
    have hdiff := inversionCount_step_diff a a' hj hstep.1 hpref hstep.2.1 hstep.2.2.1
    simp only [InsertionStepCounts.add_shiftWrite, hsw, hrec]
    omega

/-- On any duplicate-free input list `a`, the total number of array shifts (`shiftWrite`)
performed by classical `INSERTION-SORT` equals `inversionCount a`. -/
theorem insertionSortTime_shiftWrite_eq_inversionCount {α : Type*} [LinearOrder α]
    {a : List α} (hnd : a.Nodup) :
    (insertionSortTime a).time.shiftWrite = inversionCount a := by
  rw [insertionSortTime_eq_by, insertionSortByTime_eq_loop]
  exact insertionLoopBy_shiftWrite_nodup a 1 hnd (by cases a <;> simp)

/-- On every duplicate-free input, `RAHMANI-SORT` and classical `INSERTION-SORT` perform the
exact same number of array shifts. -/
theorem rahmaniSortTime_shiftWrite_eq_insertionSortTime_shiftWrite {α : Type*} [LinearOrder α]
    {a : List α} (hnd : a.Nodup) :
    (rahmaniSortTime a).time.shiftWrite = (insertionSortTime a).time.shiftWrite := by
  rw [rahmaniSortTime_shiftWrite_eq_inversionCount hnd,
    insertionSortTime_shiftWrite_eq_inversionCount hnd]

end Papers.arxiv_2402_19107

end
