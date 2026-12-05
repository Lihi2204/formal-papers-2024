module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Junyoung Kim and Kyungsik Lee, "Non-convex relaxation and 1/2-approximation algorithm for the
chance-constrained binary knapsack problem", arXiv:2403.06686, https://arxiv.org/abs/2403.06686.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.Log

/-!
# Comparison-Counted Merge Sort and Asymptotic Operation Bounds

This module provides the explicit sorting and greedy-scan operation-count model supporting the
polynomial-time complexity theorems of Sections 3.2 and 4 of Kim and Lee (arXiv:2403.06686). We
define a top-down binary merge sort `mergeSortWithCount` tracking exact element comparisons, prove
that it returns a sorted permutation in at most `l.length * Nat.clog 2 l.length` comparisons, lift
it via `sortFinWithCount` to recover `Tuple.sort` on injective keys over `Fin n`, and prove the
asymptotic bounds `O(n log n)` for variance-bound computation and `O(n^3 log n)` for Algorithms 1
and 2.

## Main declarations

* `Papers.«arxiv-2403.06686».mergeWithCount`,
  `Papers.«arxiv-2403.06686».mergeSortWithCount`,
  `Papers.«arxiv-2403.06686».mergeSortWithCount_perm`,
  `Papers.«arxiv-2403.06686».mergeSortWithCount_pairwise`,
  `Papers.«arxiv-2403.06686».mergeSortWithCount_cost_le`: comparison-counted list merge and binary
  merge sort with permutation, sortedness, and `n * ⌈log₂ n⌉` comparison bound.
* `Papers.«arxiv-2403.06686».sortFinWithCount`,
  `Papers.«arxiv-2403.06686».sortFinWithCount_fst_eq`,
  `Papers.«arxiv-2403.06686».sortFinWithCount_snd_le`: permutation constructor on `Fin n`
  recovering `Tuple.sort` in at most `n * Nat.clog 2 n` comparisons.
* `Papers.«arxiv-2403.06686».greedyScanCost`,
  `Papers.«arxiv-2403.06686».deltaBoundCost`,
  `Papers.«arxiv-2403.06686».algEnumCostBound`,
  `Papers.«arxiv-2403.06686».algApproxCostBound`: step-count upper bounds for linear greedy scans,
  computing `(δ_U, δ_L)`, Algorithm 1, and Algorithm 2.
* `Papers.«arxiv-2403.06686».isBigO_deltaBoundCost`,
  `Papers.«arxiv-2403.06686».isBigO_algEnumCostBound`,
  `Papers.«arxiv-2403.06686».isBigO_algApproxCostBound`: asymptotic `O(n log n)` and `O(n^3 log n)`
  bounds as `n → ∞`.

## Source correspondence

Supports the sorting and complexity statements in Sections 3.2 and 4 of Junyoung Kim and Kyungsik
Lee, arXiv:2403.06686:

* `\label{prop:bound}`: `sortFinWithCount`, `deltaBoundCost`, `isBigO_deltaBoundCost`.
* `\label{thm:poly}`: `algEnumCostBound`, `isBigO_algEnumCostBound`.
* `\label{thm:approx}`: `algApproxCostBound`, `isBigO_algApproxCostBound`.
-/

public section

open scoped List

namespace Papers.arxiv_2403_06686

/-! ### Comparison-counted binary merge sort -/

/-- Merge two lists with respect to a boolean comparator `le`, returning the merged list paired
with the exact number of element comparisons performed. -/
def mergeWithCount {α : Type*} (le : α → α → Bool) : List α → List α → List α × ℕ
  | [], ys => (ys, 0)
  | x :: xs, [] => (x :: xs, 0)
  | x :: xs, y :: ys =>
    if le x y then
      let res := mergeWithCount le xs (y :: ys)
      (x :: res.1, res.2 + 1)
    else
      let res := mergeWithCount le (x :: xs) ys
      (y :: res.1, res.2 + 1)

@[simp, grind =] theorem mergeWithCount_nil_left {α : Type*} (le : α → α → Bool) (ys : List α) :
    mergeWithCount le [] ys = (ys, 0) := by
  simp [mergeWithCount]

@[simp, grind =] theorem mergeWithCount_nil_right {α : Type*} (le : α → α → Bool) (xs : List α) :
    mergeWithCount le xs [] = (xs, 0) := by
  cases xs <;> simp [mergeWithCount]

theorem mergeWithCount_cons_cons {α : Type*} (le : α → α → Bool) (x y : α) (xs ys : List α) :
    mergeWithCount le (x :: xs) (y :: ys) =
      if le x y then
        let res := mergeWithCount le xs (y :: ys)
        (x :: res.1, res.2 + 1)
      else
        let res := mergeWithCount le (x :: xs) ys
        (y :: res.1, res.2 + 1) := by
  simp [mergeWithCount]

/-- The merged list produced by `mergeWithCount` is a permutation of `xs ++ ys`. -/
theorem mergeWithCount_perm {α : Type*} (le : α → α → Bool) :
    ∀ (xs ys : List α), (mergeWithCount le xs ys).1 ~ xs ++ ys
  | [], ys => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
    rw [mergeWithCount_cons_cons]
    split_ifs
    · simpa using (mergeWithCount_perm le xs (y :: ys)).cons x
    · exact ((mergeWithCount_perm le (x :: xs) ys).cons y).trans List.perm_middle.symm

/-- Merging `xs` and `ys` performs at most `xs.length + ys.length` comparisons. -/
theorem mergeWithCount_snd_le {α : Type*} (le : α → α → Bool) :
    ∀ (xs ys : List α), (mergeWithCount le xs ys).2 ≤ xs.length + ys.length
  | [], ys => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
    rw [mergeWithCount_cons_cons]
    split_ifs
    · have ih := mergeWithCount_snd_le le xs (y :: ys)
      simp only [List.length_cons] at ih ⊢
      omega
    · have ih := mergeWithCount_snd_le le (x :: xs) ys
      simp only [List.length_cons] at ih ⊢
      omega

/-- If `xs` and `ys` are `Pairwise` sorted under a total transitive relation `r`, then so is the
merged list produced by `mergeWithCount`. -/
theorem mergeWithCount_pairwise {α : Type*} {r : α → α → Prop} [DecidableRel r]
    [Std.Total r] [IsTrans α r] :
    ∀ {xs ys : List α}, xs.Pairwise r → ys.Pairwise r →
      (mergeWithCount (fun a b ↦ decide (r a b)) xs ys).1.Pairwise r
  | [], _, _, hys => by simpa using hys
  | _ :: _, [], hxs, _ => by simpa using hxs
  | x :: xs, y :: ys, hxs, hys => by
    rw [mergeWithCount_cons_cons]
    split_ifs with hxy
    · have hxy' : r x y := of_decide_eq_true hxy
      have htl := mergeWithCount_pairwise hxs.of_cons hys
      rw [List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, htl⟩
      rcases List.mem_append.mp ((mergeWithCount_perm _ xs (y :: ys)).mem_iff.mp hz) with
        hmem | hmem
      · exact (List.pairwise_cons.mp hxs).1 z hmem
      · rcases List.mem_cons.mp hmem with rfl | hy
        · exact hxy'
        · exact _root_.trans hxy' ((List.pairwise_cons.mp hys).1 z hy)
    · have hyx' : r y x := (Std.Total.total x y).resolve_left fun h ↦ hxy (decide_eq_true h)
      have htl := mergeWithCount_pairwise hxs hys.of_cons
      rw [List.pairwise_cons]
      refine ⟨fun z hz ↦ ?_, htl⟩
      rcases List.mem_append.mp ((mergeWithCount_perm _ (x :: xs) ys).mem_iff.mp hz) with
        hmem | hmem
      · rcases List.mem_cons.mp hmem with rfl | hx
        · exact hyx'
        · exact _root_.trans hyx' ((List.pairwise_cons.mp hxs).1 z hx)
      · exact (List.pairwise_cons.mp hys).1 z hmem

/-- Top-down binary merge sort returning `(sortedList, comparisonCount)`. -/
def mergeSortWithCount {α : Type*} (le : α → α → Bool) (l : List α) : List α × ℕ :=
  if h : l.length ≤ 1 then (l, 0)
  else
    let leftList := l.take (l.length / 2)
    let rightList := l.drop (l.length / 2)
    have hlt1 : leftList.length < l.length := by
      rw [List.length_take_of_le (Nat.div_le_self _ _)]
      exact Nat.div_lt_self (by omega) one_lt_two
    have hlt2 : rightList.length < l.length := by
      rw [List.length_drop]
      have : 0 < l.length / 2 := Nat.div_pos (by omega) zero_lt_two
      omega
    let left := mergeSortWithCount le leftList
    let right := mergeSortWithCount le rightList
    let merged := mergeWithCount le left.1 right.1
    (merged.1, left.2 + right.2 + merged.2)
termination_by l.length

/-- The list returned by `mergeSortWithCount le l` is a permutation of `l`. -/
theorem mergeSortWithCount_perm {α : Type*} (le : α → α → Bool) (l : List α) :
    (mergeSortWithCount le l).1 ~ l := by
  fun_induction mergeSortWithCount le l with
  | case1 l h => exact List.Perm.refl l
  | case2 l h leftList rightList hlt1 hlt2 left right merged ih1 ih2 =>
    have hsp : leftList ++ rightList = l := List.take_append_drop (l.length / 2) l
    exact (mergeWithCount_perm le left.1 right.1).trans ((ih1.append ih2).trans (by rw [hsp]))

/-- For a total transitive relation `r`, `(mergeSortWithCount (fun a b ↦ decide (r a b)) l).1`
is `Pairwise r`. -/
theorem mergeSortWithCount_pairwise {α : Type*} (r : α → α → Prop) [DecidableRel r]
    [Std.Total r] [IsTrans α r] (l : List α) :
    (mergeSortWithCount (fun a b ↦ decide (r a b)) l).1.Pairwise r := by
  fun_induction mergeSortWithCount (fun a b ↦ decide (r a b)) l with
  | case1 l h =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton r a
    · simp at h
  | case2 l h leftList rightList hlt1 hlt2 left right merged ih1 ih2 =>
    exact mergeWithCount_pairwise ih1 ih2

private lemma clog_two_div_le {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) ≤ Nat.clog 2 n - 1 ∧
      Nat.clog 2 (n - n / 2) ≤ Nat.clog 2 n - 1 := by
  have hk_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
  have hn_le : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
    have hk_eq : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
    conv_lhs => rw [hk_eq]
    exact pow_succ' 2 (Nat.clog 2 n - 1)
  have h1 : n / 2 ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
  have h2 : n - n / 2 ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
  exact ⟨Nat.clog_le_of_le_pow h1, Nat.clog_le_of_le_pow h2⟩

/-- Worst-case comparison count of `mergeSortWithCount`: at most `l.length * Nat.clog 2 l.length`
comparisons on any input list `l`. -/
theorem mergeSortWithCount_cost_le {α : Type*} (le : α → α → Bool) (l : List α) :
    (mergeSortWithCount le l).2 ≤ l.length * Nat.clog 2 l.length := by
  fun_induction mergeSortWithCount le l with
  | case1 l h => simp
  | case2 l h leftList rightList hlt1 hlt2 left right merged ih1 ih2 =>
    have hn : 2 ≤ l.length := by omega
    have hsp1 : leftList.length = l.length / 2 :=
      List.length_take_of_le (Nat.div_le_self _ _)
    have hsp2 : rightList.length = l.length - l.length / 2 := List.length_drop
    obtain ⟨hc1, hc2⟩ := clog_two_div_le hn
    have hk_pos : 1 ≤ Nat.clog 2 l.length := Nat.clog_pos one_lt_two (by omega)
    have hperm1 : left.1.length = leftList.length := (mergeSortWithCount_perm le leftList).length_eq
    have hperm2 : right.1.length = rightList.length :=
      (mergeSortWithCount_perm le rightList).length_eq
    have hm : merged.2 ≤ left.1.length + right.1.length :=
      mergeWithCount_snd_le le left.1 right.1
    have hc1' : left.2 ≤ leftList.length * (Nat.clog 2 l.length - 1) :=
      ih1.trans (Nat.mul_le_mul_left _ (hsp1 ▸ hc1))
    have hc2' : right.2 ≤ rightList.length * (Nat.clog 2 l.length - 1) :=
      ih2.trans (Nat.mul_le_mul_left _ (hsp2 ▸ hc2))
    have hsum_len : leftList.length + rightList.length = l.length := by omega
    calc
      left.2 + right.2 + merged.2
          ≤ leftList.length * (Nat.clog 2 l.length - 1) +
              rightList.length * (Nat.clog 2 l.length - 1) +
              (leftList.length + rightList.length) := by omega
      _ = (leftList.length + rightList.length) * ((Nat.clog 2 l.length - 1) + 1) := by ring
      _ = l.length * Nat.clog 2 l.length := by rw [hsum_len, Nat.sub_add_cancel hk_pos]

/-- Construct a sorting permutation `Fin n ≃ Fin n` for a key `key : Fin n → β` via
`mergeSortWithCount`, returning both the permutation and the exact comparison count
`≤ n * Nat.clog 2 n`. -/
noncomputable def sortFinWithCount {n : ℕ} {β : Type*} [LinearOrder β] (key : Fin n → β) :
    (Fin n ≃ Fin n) × ℕ :=
  let res := mergeSortWithCount (fun i j : Fin n ↦ decide (key i ≤ key j)) (List.finRange n)
  have hperm : res.1 ~ List.finRange n := mergeSortWithCount_perm _ _
  have hlen : res.1.length = n := hperm.length_eq.trans List.length_finRange
  have hnodup : res.1.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hfun_inj :
      Function.Injective (fun i : Fin n ↦ res.1[i.val]'(i.isLt.trans_eq hlen.symm)) :=
    fun i j hij ↦ by
      have hfin : (⟨i.val, i.isLt.trans_eq hlen.symm⟩ : Fin res.1.length) =
          ⟨j.val, j.isLt.trans_eq hlen.symm⟩ :=
        List.nodup_iff_injective_getElem.mp hnodup hij
      exact Fin.ext (Fin.mk.inj hfin)
  have hsurj :
      Function.Surjective (fun i : Fin n ↦ res.1[i.val]'(i.isLt.trans_eq hlen.symm)) :=
    Finite.injective_iff_surjective.mp hfun_inj
  (Equiv.ofBijective _ ⟨hfun_inj, hsurj⟩, res.2)

/-- For every injective key `key : Fin n → β`, `sortFinWithCount` recovers `Tuple.sort key`. -/
theorem sortFinWithCount_fst_eq {n : ℕ} {β : Type*} [LinearOrder β] {key : Fin n → β}
    (hinj : Function.Injective key) : (sortFinWithCount key).1 = Tuple.sort key := by
  unfold sortFinWithCount
  dsimp only
  set res := mergeSortWithCount (fun i j : Fin n ↦ decide (key i ≤ key j)) (List.finRange n)
  have hperm : res.1 ~ List.finRange n := mergeSortWithCount_perm _ _
  have hlen : res.1.length = n := hperm.length_eq.trans List.length_finRange
  have hpair : res.1.Pairwise (fun a b : Fin n ↦ key a ≤ key b) :=
    mergeSortWithCount_pairwise _ (List.finRange n)
  rw [Tuple.eq_sort_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j _ heq ↦ ?_⟩
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpair i.val j.val
        (i.isLt.trans_eq hlen.symm) (j.isLt.trans_eq hlen.symm) hlt
  · exact (hinj heq).le

/-- The comparison count of `sortFinWithCount` is at most `n * Nat.clog 2 n`. -/
theorem sortFinWithCount_snd_le {n : ℕ} {β : Type*} [LinearOrder β] (key : Fin n → β) :
    (sortFinWithCount key).2 ≤ n * Nat.clog 2 n := by
  unfold sortFinWithCount
  simpa only [List.length_finRange] using
    mergeSortWithCount_cost_le (fun i j : Fin n ↦ decide (key i ≤ key j)) (List.finRange n)

/-! ### Step-count functions and asymptotic `O(n log n)` / `O(n^3 log n)` bounds -/

/-- Linear greedy scan operation count (`3 * n`) for scanning prefix capacities, identifying the
critical item `t` and fill fraction `θ*`, and evaluating objective/variance sums on `n` items. -/
def greedyScanCost (n : ℕ) : ℕ := 3 * n

/-- Definitional formula for `greedyScanCost`. -/
theorem greedyScanCost_def (n : ℕ) : greedyScanCost n = 3 * n := by rfl

/-- Total operation bound for computing both `δ_U` and `δ_L` on `n` items (two `O(n log n)`
sorts plus two linear greedy scans). -/
def deltaBoundCost (n : ℕ) : ℕ := 2 * (n * Nat.clog 2 n + greedyScanCost n)

/-- Definitional formula for `deltaBoundCost`. -/
theorem deltaBoundCost_def (n : ℕ) :
    deltaBoundCost n = 2 * (n * Nat.clog 2 n + greedyScanCost n) := by rfl

/-- Total operation bound for the candidate-enumeration algorithm on `n` items: computing
`δ_U, δ_L`, scanning all `n * (n - 1) / 2` pairs for `Q` and `δ₁`, and sorting/evaluating each of
the at most `n * (n - 1) / 2 + 1` candidate parameters. -/
def algEnumCostBound (n : ℕ) : ℕ :=
  deltaBoundCost n + n * (n - 1) / 2 +
    (n * (n - 1) / 2 + 1) * (n * Nat.clog 2 n + greedyScanCost n)

/-- Definitional formula for `algEnumCostBound`. -/
theorem algEnumCostBound_def (n : ℕ) :
    algEnumCostBound n =
      deltaBoundCost n + n * (n - 1) / 2 +
        (n * (n - 1) / 2 + 1) * (n * Nat.clog 2 n + greedyScanCost n) := by rfl

/-- Total operation bound for the `1/2`-approximation algorithm on `n` items: running candidate
enumeration followed by `4 * n` operations to extract `t`, construct `x^D` and `x^U`, and compare
their objectives. -/
def algApproxCostBound (n : ℕ) : ℕ := algEnumCostBound n + 4 * n

/-- Definitional formula for `algApproxCostBound`. -/
theorem algApproxCostBound_def (n : ℕ) : algApproxCostBound n = algEnumCostBound n + 4 * n := by rfl

private lemma nat_clog_two_le_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * Real.log n := by
  have hk_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
  have hpow : 2 ^ (Nat.clog 2 n - 1) < n := by
    by_contra! hle
    have := Nat.clog_le_of_le_pow hle
    omega
  have hpowR : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by exact_mod_cast hpow
  have hlog_lt : Real.log ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < Real.log (n : ℝ) :=
    Real.log_lt_log (pow_pos zero_lt_two _) hpowR
  rw [Real.log_pow] at hlog_lt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2_le_logn : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two hn_ge2
  have hk1_le : ((Nat.clog 2 n - 1 : ℕ) : ℝ) ≤ Real.log n / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_lt.le
  have hk_cast : (Nat.clog 2 n : ℝ) = ((Nat.clog 2 n - 1 : ℕ) : ℝ) + 1 := by
    have : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
    exact_mod_cast this
  have h1_le : (1 : ℝ) ≤ Real.log n / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le_logn
  have hrhs : (2 / Real.log 2) * Real.log n =
      Real.log n / Real.log 2 + Real.log n / Real.log 2 := by ring
  rw [hk_cast, hrhs]
  linarith

private lemma one_le_log_div_log2 {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ Real.log n / Real.log 2 :=
  (one_le_div (Real.log_pos one_lt_two)).mpr (Real.log_le_log zero_lt_two (by exact_mod_cast hn))

private lemma sort_and_scan_le_mul_n_log {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (Nat.clog 2 n : ℝ) + 3 * (n : ℝ) ≤
      (5 / Real.log 2) * ((n : ℝ) * Real.log n) := by
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hclog := nat_clog_two_le_mul_log hn
  have h1 := one_le_log_div_log2 hn
  have hn_le_nlog : (n : ℝ) ≤ (1 / Real.log 2) * ((n : ℝ) * Real.log n) := by
    have : (n : ℝ) * 1 ≤ (n : ℝ) * (Real.log n / Real.log 2) := mul_le_mul_of_nonneg_left h1 hnR
    linarith [show (n : ℝ) * (Real.log n / Real.log 2) =
      (1 / Real.log 2) * ((n : ℝ) * Real.log n) by ring]
  have hnclog : (n : ℝ) * (Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * ((n : ℝ) * Real.log n) := by
    calc
      (n : ℝ) * (Nat.clog 2 n : ℝ)
          ≤ (n : ℝ) * ((2 / Real.log 2) * Real.log n) := mul_le_mul_of_nonneg_left hclog hnR
      _ = (2 / Real.log 2) * ((n : ℝ) * Real.log n) := by ring
  calc
    (n : ℝ) * (Nat.clog 2 n : ℝ) + 3 * (n : ℝ)
        ≤ (2 / Real.log 2) * ((n : ℝ) * Real.log n) +
            3 * ((1 / Real.log 2) * ((n : ℝ) * Real.log n)) := by linarith
    _ = (5 / Real.log 2) * ((n : ℝ) * Real.log n) := by ring

/-- Computing both `δ_U` and `δ_L` via sorting and greedy scanning takes `O(n log n)` operations
as `n → ∞`. -/
theorem isBigO_deltaBoundCost :
    (fun n : ℕ ↦ (deltaBoundCost n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10 / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h5 := sort_and_scan_le_mul_n_log hn
  have hcast : (deltaBoundCost n : ℝ) =
      2 * ((n : ℝ) * (Nat.clog 2 n : ℝ) + 3 * (n : ℝ)) := by
    simp only [deltaBoundCost_def, greedyScanCost_def]
    push_cast; ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (mul_nonneg hnR hlog_nonneg),
    hcast]
  calc
    2 * ((n : ℝ) * (Nat.clog 2 n : ℝ) + 3 * (n : ℝ))
        ≤ 2 * ((5 / Real.log 2) * ((n : ℝ) * Real.log n)) := by linarith
    _ = (10 / Real.log 2) * ((n : ℝ) * Real.log n) := by ring

private lemma algEnumCostBound_le_mul_n_cube_log {n : ℕ} (hn : 2 ≤ n) :
    (algEnumCostBound n : ℝ) ≤ (21 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h1 := one_le_log_div_log2 hn
  have hstep := sort_and_scan_le_mul_n_log hn
  have hhalf_le : (n * (n - 1) / 2 : ℕ) ≤ n ^ 2 := by
    have : n * (n - 1) / 2 ≤ n * n :=
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (by omega))
    simpa [pow_two] using this
  have hhalfR : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hhalf_le
  have hcandR : ((n * (n - 1) / 2 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    push_cast; linarith
  have hstep_nonneg : 0 ≤ (n : ℝ) * (Nat.clog 2 n : ℝ) + 3 * (n : ℝ) := by positivity
  have hterm3 : ((n * (n - 1) / 2 + 1 : ℕ) : ℝ) *
      ((n : ℝ) * (Nat.clog 2 n : ℝ) + 3 * (n : ℝ)) ≤
      (10 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) := by
    calc
      ((n * (n - 1) / 2 + 1 : ℕ) : ℝ) * ((n : ℝ) * (Nat.clog 2 n : ℝ) + 3 * (n : ℝ))
          ≤ (2 * (n : ℝ) ^ 2) * ((5 / Real.log 2) * ((n : ℝ) * Real.log n)) :=
            mul_le_mul hcandR hstep hstep_nonneg (by positivity)
      _ = (10 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) := by ring
  have hn1_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
  have hn2_le_n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
  have hn3_le_log : (n : ℝ) ^ 3 ≤ (1 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) := by
    have : (n : ℝ) ^ 3 * 1 ≤ (n : ℝ) ^ 3 * (Real.log n / Real.log 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show (n : ℝ) ^ 3 * (Real.log n / Real.log 2) =
      (1 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) by ring]
  have hnlog_le_cube : (n : ℝ) * Real.log n ≤ (n : ℝ) ^ 3 * Real.log n :=
    mul_le_mul_of_nonneg_right hn1_le_n3 hlog_nonneg
  have hterm1 : (deltaBoundCost n : ℝ) ≤ (10 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) := by
    have hdb : (deltaBoundCost n : ℝ) =
        2 * ((n : ℝ) * (Nat.clog 2 n : ℝ) + 3 * (n : ℝ)) := by
      simp only [deltaBoundCost_def, greedyScanCost_def]; push_cast; ring
    have hc_nonneg : 0 ≤ (10 : ℝ) / Real.log 2 := div_nonneg (by norm_num) hlog2_pos.le
    calc
      (deltaBoundCost n : ℝ)
          = 2 * ((n : ℝ) * (Nat.clog 2 n : ℝ) + 3 * (n : ℝ)) := hdb
      _ ≤ 2 * ((5 / Real.log 2) * ((n : ℝ) * Real.log n)) := by linarith
      _ = (10 / Real.log 2) * ((n : ℝ) * Real.log n) := by ring
      _ ≤ (10 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) :=
          mul_le_mul_of_nonneg_left hnlog_le_cube hc_nonneg
  have hterm2 : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (1 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) :=
    hhalfR.trans (hn2_le_n3.trans hn3_le_log)
  have hcast : (algEnumCostBound n : ℝ) =
      (deltaBoundCost n : ℝ) + ((n * (n - 1) / 2 : ℕ) : ℝ) +
        ((n * (n - 1) / 2 + 1 : ℕ) : ℝ) * ((n : ℝ) * (Nat.clog 2 n : ℝ) + 3 * (n : ℝ)) := by
    simp only [algEnumCostBound_def, greedyScanCost_def]; push_cast; ring
  rw [hcast]
  calc
    (deltaBoundCost n : ℝ) + ((n * (n - 1) / 2 : ℕ) : ℝ) +
        ((n * (n - 1) / 2 + 1 : ℕ) : ℝ) * ((n : ℝ) * (Nat.clog 2 n : ℝ) + 3 * (n : ℝ))
        ≤ (10 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) +
            (1 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) +
            (10 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = (21 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) := by ring

/-- Candidate enumeration solves the reformulated non-convex relaxation in `O(n^3 log n)`
operations as `n → ∞`. -/
theorem isBigO_algEnumCostBound :
    (fun n : ℕ ↦ (algEnumCostBound n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 3 * Real.log n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨21 / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (by positivity) hlog_nonneg)]
  exact algEnumCostBound_le_mul_n_cube_log hn

/-- The rounding-and-singleton `1/2`-approximation procedure runs in `O(n^3 log n)` operations
as `n → ∞`. -/
theorem isBigO_algApproxCostBound :
    (fun n : ℕ ↦ (algApproxCostBound n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 3 * Real.log n) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨25 / Real.log 2, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h1 := one_le_log_div_log2 hn
  have henum := algEnumCostBound_le_mul_n_cube_log hn
  have hn_le_n3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
  have hn3_le_log : (n : ℝ) ^ 3 ≤ (1 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) := by
    have : (n : ℝ) ^ 3 * 1 ≤ (n : ℝ) ^ 3 * (Real.log n / Real.log 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show (n : ℝ) ^ 3 * (Real.log n / Real.log 2) =
      (1 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) by ring]
  have h4n : 4 * (n : ℝ) ≤ (4 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) := by
    have h4 : 4 * (n : ℝ) ≤ 4 * ((1 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n)) :=
      mul_le_mul_of_nonneg_left (hn_le_n3.trans hn3_le_log) (by norm_num)
    linarith [show 4 * ((1 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n)) =
      (4 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) by ring]
  have hcast : (algApproxCostBound n : ℝ) = (algEnumCostBound n : ℝ) + 4 * (n : ℝ) := by
    rw [algApproxCostBound_def]; push_cast; ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (by positivity) hlog_nonneg), hcast]
  calc
    (algEnumCostBound n : ℝ) + 4 * (n : ℝ)
        ≤ (21 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) +
            (4 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) := add_le_add henum h4n
    _ = (25 / Real.log 2) * ((n : ℝ) ^ 3 * Real.log n) := by ring

end Papers.arxiv_2403_06686
