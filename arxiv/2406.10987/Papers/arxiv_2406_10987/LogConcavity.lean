module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser,
   "Inequalities for $k$-regular partitions", arXiv:2406.10987,
   https://arxiv.org/abs/2406.10987v1, DOI: https://doi.org/10.1007/s40993-025-00684-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.LogConcaveThreshold
public import Papers.arxiv_2406_10987.Defs

/-!
# Eventual Log-Concavity Thresholds, Stabilization Conjecture, and Exception Catalog

This module specializes eventual log-concavity thresholds and positive-index exception sets from
`PaperLib.Combinatorics.Enumerative.LogConcaveThreshold` to the $k$-regular partition counts
$p_k(n)$ (`regularCount k`) and the ordinary partition function $p(n) = p_\infty(n)$
(`partitionCount`), proves the stabilization bridge for $n + 1 < k$ and exact finite-prefix
exception classifications, connects `regularLogConcaveThreshold` to the canonical eventual
threshold stabilization conjecture `Nat.Partition.RegularLogConcaveThresholdConjecture` for
$k \ge 30$, derives its conditional consequences for $p(n)$ and $p_k(n)$, establishes sharpness
of the modulus bound $k \ge 30$ at $k = 29$, and verifies the complete $19$-column exception
catalog for $2 \le k \le 20$ and $1 \le n \le 45$ together with the odd exception range
$1 \le n \le 57$ for $k = 3$, proved under standard Lean axioms.

## Main declarations
- Partition and $k$-regular thresholds, exception sets, stabilization, and prefix verification:
  `regularLogConcaveThreshold`, `partitionLogConcaveThreshold`, `regularLogConcaveExceptionSet`,
  `partitionLogConcaveExceptionSet`, `isLogConcaveAt_regularCount_iff_partitionCount_of_lt`,
  `mem_regularLogConcaveExceptionSet_iff_partition_of_lt`,
  `not_isLogConcaveAt_partitionCount_iff_odd_of_le_25`,
  `isLogConcaveAt_partitionCount_iff_even_of_le_25`,
  `natLogConcaveDiscr_partitionCount_25`, `not_isLogConcaveAt_partitionCount_25`,
  `isLogConcaveAt_partitionCount_26`.
- Stabilization conjecture bridges and conditional consequences:
  `partitionLogConcaveTarget`, `regularLogConcaveThreshold_eq_26_iff_conjectureAt`,
  `regularLogConcaveThreshold_eq_target_iff_conjectureAt`,
  `regularLogConcaveThresholdConjecture_iff_forall_regularLogConcaveThreshold`,
  `isLogConcaveAt_partitionCount_of_ge_26_of_conjecture`,
  `partitionLogConcaveThreshold_eq_26_of_conjecture`,
  `regularLogConcaveThreshold_eq_partitionLogConcaveThreshold_of_conjecture`,
  `isLogConcaveAt_partitionCount_iff_of_conjecture`,
  `partitionLogConcaveExceptionSet_eq_of_conjecture`,
  `isLogConcaveAt_regularCount_iff_partitionCount_of_conjecture`,
  `regularLogConcaveExceptionSet_eq_partition_of_conjecture`,
  `regularLogConcaveExceptionSet_eq_odd_le_25_of_conjecture`.
- Sharpness at $k = 29$, $k = 3$ odd exception range, exception catalog, and witnesses:
  `natLogConcaveDiscr_regularCount_29_29`, `not_isLogConcaveAt_regularCount_29_29`,
  `regularLogConcaveThreshold_29_ne_26`, `not_regularLogConcaveThresholdConjectureAt_29`,
  `not_isLogConcaveAt_regularCount_three_iff_of_le_60`,
  `not_isLogConcaveAt_regularCount_three_iff_odd_of_le_57`, `regularLogConcaveTable45`,
  `not_isLogConcaveAt_regularCount_iff_mem_table45`,
  `isLogConcaveAt_regularCount_iff_notMem_table45`,
  `filter_not_isLogConcaveAt_regularCount_Icc_45`, `regularCount_logConcave_domain_witnesses`.

## Source correspondence
- Source file: `main.tex`, `arXiv:2406.10987v1`, Section 4
  (`\section{Log-concavity}`, lines 815--927):
  - Pointwise log-concavity, eventual thresholds $N_k$ and $N_\infty := 26$, exception sets,
    stabilization for $k > n$, and prefix behavior of $p_\infty(n)$ (lines 825--853, 862--863):
    `regularLogConcaveThreshold`, `partitionLogConcaveThreshold`, `regularLogConcaveExceptionSet`,
    `partitionLogConcaveExceptionSet`, `partitionLogConcaveTarget`,
    `isLogConcaveAt_regularCount_iff_partitionCount_of_lt`,
    `mem_regularLogConcaveExceptionSet_iff_partition_of_lt`,
    `not_isLogConcaveAt_partitionCount_iff_odd_of_le_25`,
    `isLogConcaveAt_partitionCount_iff_even_of_le_25`,
    `natLogConcaveDiscr_partitionCount_25`, `not_isLogConcaveAt_partitionCount_25`,
    `isLogConcaveAt_partitionCount_26`.
  - Unnumbered Conjecture on $N_k = N_\infty$ for $k \ge 30$ and modulus sharpness at $k = 29$
    (lines 854--861): `Nat.Partition.RegularLogConcaveThresholdConjectureAt`,
    `Nat.Partition.RegularLogConcaveThresholdConjecture`,
    `regularLogConcaveThreshold_eq_26_iff_conjectureAt`,
    `regularLogConcaveThreshold_eq_target_iff_conjectureAt`,
    `regularLogConcaveThresholdConjecture_iff_forall_regularLogConcaveThreshold`,
    `natLogConcaveDiscr_regularCount_29_29`, `not_isLogConcaveAt_regularCount_29_29`,
    `regularLogConcaveThreshold_29_ne_26`, `not_regularLogConcaveThresholdConjectureAt_29`.
  - Unnumbered Corollary on stabilization of exceptions for $k \ge 30$ (lines 865--870):
    `isLogConcaveAt_partitionCount_of_ge_26_of_conjecture`,
    `partitionLogConcaveThreshold_eq_26_of_conjecture`,
    `regularLogConcaveThreshold_eq_partitionLogConcaveThreshold_of_conjecture`,
    `isLogConcaveAt_partitionCount_iff_of_conjecture`,
    `partitionLogConcaveExceptionSet_eq_of_conjecture`,
    `isLogConcaveAt_regularCount_iff_partitionCount_of_conjecture`,
    `regularLogConcaveExceptionSet_eq_partition_of_conjecture`,
    `regularLogConcaveExceptionSet_eq_odd_le_25_of_conjecture`.
  - Odd exception range $1 \le n \le 57$ for $k = 3$ (lines 842--845) and Table `\label{ex}` for
    $2 \le k \le 20$, $1 \le n \le 45$ (lines 872--927):
    `not_isLogConcaveAt_regularCount_three_iff_of_le_60`,
    `not_isLogConcaveAt_regularCount_three_iff_odd_of_le_57`, `regularLogConcaveTable45`,
    `not_isLogConcaveAt_regularCount_iff_mem_table45`,
    `isLogConcaveAt_regularCount_iff_notMem_table45`,
    `filter_not_isLogConcaveAt_regularCount_Icc_45`.

## Formalization Notes
- In Section 4 (`arXiv:2406.10987v1`, line 830), the introductory prose summary writes that
  $p_\infty(n)$ is log-concave at $n$ if and only if "$n \ge 25$ or $n$ is even", whereas line
  853 states the exact exception set as all odd integers $1 \le n \le 25$ and defines
  $N_\infty := 26$. At $n = 25$,
  $p(25)^2 - p(24)\,p(26) = 1958^2 - 1575 \cdot 2436 = 3833764 - 3836700 = -2936 < 0$
  (`natLogConcaveDiscr_partitionCount_25`, `not_isLogConcaveAt_partitionCount_25`), so
  log-concavity fails at $n = 25$ and the sharp characterization is $n \ge 26$ or $n$ is even
  (`isLogConcaveAt_partitionCount_iff_of_conjecture`).
-/

public section

namespace Papers.arxiv_2406_10987

open Combinatorics Nat.Partition
open scoped BigOperators Finset

/-! ### 1. Partition and $k$-Regular Thresholds, Stabilization, and Prefix Computations -/

/-- Eventual log-concavity threshold $N_k$ of the $k$-regular partition function
`regularCount k`. -/
noncomputable def regularLogConcaveThreshold (k : ℕ) : ℕ :=
  Combinatorics.logConcaveThreshold (regularCount k)

/-- Definitional unfolding of `regularLogConcaveThreshold`. -/
theorem regularLogConcaveThreshold_def (k : ℕ) :
    regularLogConcaveThreshold k = Combinatorics.logConcaveThreshold (regularCount k) := by rfl

/-- Bidirectional characterization of `regularLogConcaveThreshold k = M` for $1 \le M$. -/
theorem regularLogConcaveThreshold_eq_iff {k M : ℕ} (hM : 1 ≤ M) :
    regularLogConcaveThreshold k = M ↔
      (∀ n ≥ M, IsLogConcaveAt (regularCount k) n) ∧ ¬ IsLogConcaveAt (regularCount k) (M - 1) := by
  rw [regularLogConcaveThreshold_def]
  exact Combinatorics.logConcaveThreshold_eq_iff hM

/-- Eventual log-concavity threshold of the ordinary partition function `partitionCount`. -/
noncomputable def partitionLogConcaveThreshold : ℕ :=
  Combinatorics.logConcaveThreshold partitionCount

/-- Definitional unfolding of `partitionLogConcaveThreshold`. -/
theorem partitionLogConcaveThreshold_def :
    partitionLogConcaveThreshold = Combinatorics.logConcaveThreshold partitionCount := by rfl

/-- Bidirectional characterization of `partitionLogConcaveThreshold = M` for $1 \le M$. -/
theorem partitionLogConcaveThreshold_eq_iff {M : ℕ} (hM : 1 ≤ M) :
    partitionLogConcaveThreshold = M ↔
      (∀ n ≥ M, IsLogConcaveAt partitionCount n) ∧ ¬ IsLogConcaveAt partitionCount (M - 1) := by
  rw [partitionLogConcaveThreshold_def]
  exact Combinatorics.logConcaveThreshold_eq_iff hM

/-- Positive-index log-concavity exception set of the $k$-regular partition function
`regularCount k`. -/
def regularLogConcaveExceptionSet (k : ℕ) : Set ℕ :=
  Combinatorics.logConcaveExceptionSet (regularCount k)

/-- Definitional unfolding of `regularLogConcaveExceptionSet`. -/
theorem regularLogConcaveExceptionSet_def (k : ℕ) :
    regularLogConcaveExceptionSet k = Combinatorics.logConcaveExceptionSet (regularCount k) := by
  rfl

@[simp, grind =] theorem mem_regularLogConcaveExceptionSet {k n : ℕ} :
    n ∈ regularLogConcaveExceptionSet k ↔ 1 ≤ n ∧ ¬ IsLogConcaveAt (regularCount k) n := by
  rw [regularLogConcaveExceptionSet_def, Combinatorics.mem_logConcaveExceptionSet]

/-- Positive-index log-concavity exception set of the ordinary partition function
`partitionCount`. -/
def partitionLogConcaveExceptionSet : Set ℕ :=
  Combinatorics.logConcaveExceptionSet partitionCount

/-- Definitional unfolding of `partitionLogConcaveExceptionSet`. -/
theorem partitionLogConcaveExceptionSet_def :
    partitionLogConcaveExceptionSet = Combinatorics.logConcaveExceptionSet partitionCount := by rfl

@[simp, grind =] theorem mem_partitionLogConcaveExceptionSet {n : ℕ} :
    n ∈ partitionLogConcaveExceptionSet ↔ 1 ≤ n ∧ ¬ IsLogConcaveAt partitionCount n := by
  rw [partitionLogConcaveExceptionSet_def, Combinatorics.mem_logConcaveExceptionSet]

/-- **Stabilization of pointwise log-concavity**: whenever $n + 1 < k$, `regularCount k` is
log-concave at $n$ if and only if `partitionCount` is log-concave at $n$. -/
theorem isLogConcaveAt_regularCount_iff_partitionCount_of_lt {k n : ℕ} (h : n + 1 < k) :
    IsLogConcaveAt (regularCount k) n ↔ IsLogConcaveAt partitionCount n := by
  rw [isLogConcaveAt_iff, isLogConcaveAt_iff,
    regularCount_eq_partitionCount_of_lt (by omega : n - 1 < k),
    regularCount_eq_partitionCount_of_lt (by omega : n + 1 < k),
    regularCount_eq_partitionCount_of_lt (by omega : n < k)]

/-- Whenever $n + 1 < k$, $n$ belongs to `regularLogConcaveExceptionSet k` if and only if $n$
belongs to `partitionLogConcaveExceptionSet`. -/
theorem mem_regularLogConcaveExceptionSet_iff_partition_of_lt {k n : ℕ} (h : n + 1 < k) :
    n ∈ regularLogConcaveExceptionSet k ↔ n ∈ partitionLogConcaveExceptionSet := by
  rw [mem_regularLogConcaveExceptionSet, mem_partitionLogConcaveExceptionSet,
    isLogConcaveAt_regularCount_iff_partitionCount_of_lt h]

/-! #### Tail-Recursive Dynamic-Programming Prefix Scanner for Log-Concavity Exceptions -/

private def withStrictNatList : ℕ → (ℕ → List ℕ) → List ℕ
  | 0, k => k 0
  | m + 1, k => k (m + 1)

private lemma withStrictNatList_eq (x : ℕ) (k : ℕ → List ℕ) : withStrictNatList x k = k x := by
  cases x <;> rfl

private def addStrictNat : ℕ → (ℕ → ℕ) → ℕ
  | 0, f => f 0
  | m + 1, f => f (m + 1)

private lemma addStrictNat_eq (x : ℕ) (f : ℕ → ℕ) : addStrictNat x f = f x := by
  cases x <;> rfl

private def fastDivisorDot (α : ℕ → ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | m, v :: vs, acc =>
    addStrictNat (acc + Combinatorics.weightedDivisorSumLoop α m m * v)
      (fastDivisorDot α (m + 1) vs)

private lemma fastDivisorDot_eq (α : ℕ → ℕ) (start : ℕ) (hstart : 1 ≤ start)
    (l : List ℕ) (acc : ℕ) :
    fastDivisorDot α start l acc =
      acc + ∑ i ∈ Finset.range l.length,
        Combinatorics.weightedDivisorSum α (start + i) * l.getD i 0 := by
  induction l generalizing start acc with
  | nil => simp [fastDivisorDot]
  | cons v vs ih =>
    rw [fastDivisorDot, addStrictNat_eq, ih (start + 1) (by omega),
      Combinatorics.weightedDivisorSumLoop_self α hstart, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
    have hshift :
        (∑ i ∈ Finset.range vs.length,
          Combinatorics.weightedDivisorSum α (start + 1 + i) * vs.getD i 0) =
        ∑ i ∈ Finset.range vs.length,
          Combinatorics.weightedDivisorSum α (start + (i + 1)) * vs.getD i 0 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [add_assoc, add_comm 1 i]
    rw [hshift]; omega

private def fastWeightedRevListLoop (α : ℕ → ℕ) (step : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | r + 1, acc =>
    withStrictNatList (fastDivisorDot α 1 acc 0 / step) fun head ↦
      fastWeightedRevListLoop α (step + 1) r (head :: acc)

private def withStrictList {α : Type*} : List α → (List α → List α) → List α
  | [], k => k []
  | x :: xs, k => k (x :: xs)

private lemma withStrictList_eq {α : Type*} (l : List α) (k : List α → List α) :
    withStrictList l k = k l := by cases l <;> rfl

private def fastWeightedRevList (α : ℕ → ℕ) (n : ℕ) : List ℕ :=
  let n₁ := n / 3
  let n₂ := (n - n₁) / 2
  let n₃ := n - n₁ - n₂
  withStrictList (fastWeightedRevListLoop α 1 n₁ [1]) fun mid₁ ↦
    withStrictList (fastWeightedRevListLoop α (n₁ + 1) n₂ mid₁) fun mid₂ ↦
      fastWeightedRevListLoop α (n₁ + n₂ + 1) n₃ mid₂

private def specWeightedRevList (α : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let prev := specWeightedRevList α k
    (fastDivisorDot α 1 prev 0 / (k + 1)) :: prev

private lemma fastWeightedRevListLoop_spec (α : ℕ → ℕ) :
    ∀ (r k : ℕ),
      fastWeightedRevListLoop α (k + 1) r (specWeightedRevList α k) =
        specWeightedRevList α (k + r)
  | 0, k => by simp [fastWeightedRevListLoop]
  | r + 1, k => by
    rw [fastWeightedRevListLoop, withStrictNatList_eq]
    have hstep : ((fastDivisorDot α 1 (specWeightedRevList α k) 0 / (k + 1)) ::
        specWeightedRevList α k) = specWeightedRevList α (k + 1) := rfl
    rw [hstep, fastWeightedRevListLoop_spec α r (k + 1), add_right_comm, add_assoc]

private lemma fastWeightedRevList_eq_spec (α : ℕ → ℕ) (n : ℕ) :
    fastWeightedRevList α n = specWeightedRevList α n := by
  simp only [fastWeightedRevList, withStrictList_eq]
  have h1 := fastWeightedRevListLoop_spec α (n / 3) 0
  simp only [zero_add] at h1
  have hinit : specWeightedRevList α 0 = [1] := rfl
  rw [← hinit, h1, fastWeightedRevListLoop_spec α ((n - n / 3) / 2) (n / 3),
    fastWeightedRevListLoop_spec α (n - n / 3 - (n - n / 3) / 2) (n / 3 + (n - n / 3) / 2)]
  congr 1; omega

private lemma fastWeightedRevList_spec (α : ℕ → ℕ) (n : ℕ) :
    (fastWeightedRevList α n).length = n + 1 ∧
      ∀ i ≤ n, (fastWeightedRevList α n).getD i 0 =
        Combinatorics.weightedPartitionCount α (n - i) := by
  rw [fastWeightedRevList_eq_spec]
  induction n with
  | zero =>
    refine ⟨rfl, fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simp [specWeightedRevList]
  | succ k ih =>
    obtain ⟨hlen, hget⟩ := ih
    set prev := specWeightedRevList α k
    have hdot : fastDivisorDot α 1 prev 0 =
        (k + 1) * Combinatorics.weightedPartitionCount α (k + 1) := by
      rw [fastDivisorDot_eq α 1 le_rfl prev 0, zero_add, hlen,
        Combinatorics.mul_weightedPartitionCount_eq_sum_Icc α (k + 1)]
      refine Finset.sum_bij (fun i _ ↦ 1 + i)
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
          by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [hget i (by omega)]; congr 2; omega)
    refine ⟨by simp [specWeightedRevList, prev, hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      simp only [specWeightedRevList, List.getD_cons_zero, Nat.sub_zero]
      rw [hdot, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]
    | succ j =>
      simp only [specWeightedRevList, List.getD_cons_succ, Nat.succ_sub_succ]
      exact hget j (by omega)

private def revListExceptions : List ℕ → List ℕ
  | x :: y :: z :: rest =>
    let tail := revListExceptions (y :: z :: rest)
    if y ^ 2 < z * x then (rest.length + 1) :: tail else tail
  | _ => []

private lemma mem_revListExceptions_iff {a : ℕ → ℕ} :
    ∀ (l : List ℕ), (∀ i < l.length, l.getD i 0 = a (l.length - 1 - i)) →
      ∀ n : ℕ, n ∈ revListExceptions l ↔ 1 ≤ n ∧ n + 1 < l.length ∧ ¬ IsLogConcaveAt a n
  | [], _, _ => by simp [revListExceptions]
  | [_], _, _ => by simp [revListExceptions]
  | [_, _], _, _ => by
    simp only [revListExceptions, List.not_mem_nil, List.length_cons, List.length_nil, false_iff]
    omega
  | x :: y :: z :: rest, hl, n => by
    have hlen : (x :: y :: z :: rest).length = rest.length + 3 := rfl
    have hl' : ∀ i < (y :: z :: rest).length,
        (y :: z :: rest).getD i 0 = a ((y :: z :: rest).length - 1 - i) := fun i hi ↦ by
      have hi' : i + 1 < (x :: y :: z :: rest).length := by simp at hi ⊢; omega
      have hstep := hl (i + 1) hi'
      simp only [List.getD_cons_succ, List.length_cons] at hstep ⊢
      convert hstep using 2
      omega
    have ih := mem_revListExceptions_iff (y :: z :: rest) hl'
    have hx : x = a (rest.length + 2) := by simpa [hlen] using hl 0 (by simp)
    have hy : y = a (rest.length + 1) := by simpa [hlen] using hl 1 (by simp)
    have hz : z = a rest.length := by simpa [hlen] using hl 2 (by simp)
    have hnot_top : (y ^ 2 < z * x) ↔ ¬ IsLogConcaveAt a (rest.length + 1) := by
      rw [hx, hy, hz, isLogConcaveAt_succ_iff, not_le]
    simp only [revListExceptions]
    split_ifs with hcond
    · rw [List.mem_cons, ih n]
      have htop : ¬ IsLogConcaveAt a (rest.length + 1) := hnot_top.mp hcond
      simp only [List.length_cons]
      rcases eq_or_ne n (rest.length + 1) with rfl | hne
      · exact ⟨fun _ ↦ ⟨by omega, by omega, htop⟩, fun _ ↦ Or.inl rfl⟩
      · simp only [hne, false_or]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩⟩
    · rw [ih n]
      have htop : IsLogConcaveAt a (rest.length + 1) := Classical.not_not.mp (hnot_top.not.mp hcond)
      simp only [List.length_cons]
      rcases eq_or_ne n (rest.length + 1) with rfl | hne
      · exact ⟨fun ⟨_, hlt, _⟩ ↦ by omega, fun ⟨_, _, hn_lc⟩ ↦ absurd htop hn_lc⟩
      · exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩⟩

private def weightedExceptionList (α : ℕ → ℕ) (M : ℕ) : List ℕ :=
  (revListExceptions (fastWeightedRevList α (M + 1))).reverse

private lemma mem_weightedExceptionList_iff (α : ℕ → ℕ) {M n : ℕ}
    (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    n ∈ weightedExceptionList α M ↔
      ¬ IsLogConcaveAt (Combinatorics.weightedPartitionCount α) n := by
  obtain ⟨hlen, hget⟩ := fastWeightedRevList_spec α (M + 1)
  have hspec : ∀ i < (fastWeightedRevList α (M + 1)).length,
      (fastWeightedRevList α (M + 1)).getD i 0 =
        Combinatorics.weightedPartitionCount α
          ((fastWeightedRevList α (M + 1)).length - 1 - i) := by
    intro i hi
    rw [hlen] at hi ⊢
    simpa using hget i (by omega)
  rw [weightedExceptionList, List.mem_reverse, mem_revListExceptions_iff _ hspec n, hlen]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hn1, by omega, h⟩⟩

private def oddPrefixList (c : ℕ) : List ℕ :=
  (List.range' 1 c).filter (fun m ↦ m % 2 == 1)

private lemma mem_oddPrefixList_iff {c n : ℕ} :
    n ∈ oddPrefixList c ↔ 1 ≤ n ∧ n ≤ c ∧ Odd n := by
  simp only [oddPrefixList, List.mem_filter, List.mem_range'_1, beq_iff_eq, ← Nat.odd_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, hodd⟩ ↦ ⟨h1, by omega, hodd⟩,
    fun ⟨h1, h2, hodd⟩ ↦ ⟨⟨h1, by omega⟩, hodd⟩⟩

private lemma mem_oddPrefixList_iff_mem_filter_Icc {c n : ℕ} :
    n ∈ oddPrefixList c ↔ n ∈ (Finset.Icc 1 c).filter Odd := by
  rw [mem_oddPrefixList_iff, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma partitionCount_eq_weightedFun :
    partitionCount = Combinatorics.weightedPartitionCount (fun _ ↦ 1) :=
  funext partitionCount_eq_weightedPartitionCount

private lemma regularCount_eq_weightedFun (k : ℕ) :
    regularCount k = Combinatorics.weightedPartitionCount (regularWeight k) :=
  funext (regularCount_eq_weightedPartitionCount k)

private lemma weightedExceptionList_const_one_26 :
    weightedExceptionList (fun _ ↦ 1) 26 = oddPrefixList 25 := by decide

private lemma not_isLogConcaveAt_partitionCount_iff_of_le_26 {n : ℕ}
    (hn1 : 1 ≤ n) (hn26 : n ≤ 26) :
    ¬ IsLogConcaveAt partitionCount n ↔ n ≤ 25 ∧ Odd n := by
  rw [partitionCount_eq_weightedFun, ← mem_weightedExceptionList_iff (fun _ ↦ 1) hn1 hn26,
    weightedExceptionList_const_one_26, mem_oddPrefixList_iff, and_iff_right hn1]

/-- For $1 \le n \le 25$, `partitionCount` fails to be log-concave at $n$ if and only if $n$ is
odd. -/
theorem not_isLogConcaveAt_partitionCount_iff_odd_of_le_25 {n : ℕ}
    (hn1 : 1 ≤ n) (hn25 : n ≤ 25) :
    ¬ IsLogConcaveAt partitionCount n ↔ Odd n := by
  rw [not_isLogConcaveAt_partitionCount_iff_of_le_26 hn1 (by omega), and_iff_right hn25]

/-- For $1 \le n \le 25$, `partitionCount` is log-concave at $n$ if and only if $n$ is even. -/
theorem isLogConcaveAt_partitionCount_iff_even_of_le_25 {n : ℕ}
    (hn1 : 1 ≤ n) (hn25 : n ≤ 25) :
    IsLogConcaveAt partitionCount n ↔ Even n := by
  rw [← not_iff_not, not_isLogConcaveAt_partitionCount_iff_odd_of_le_25 hn1 hn25,
    Nat.not_even_iff_odd]

/-- Exact signed log-concavity discriminant of `partitionCount` at $n = 25$:
$p(25)^2 - p(24)\,p(26) = 1958^2 - 1575 \cdot 2436 = 3833764 - 3836700 = -2936$. -/
theorem natLogConcaveDiscr_partitionCount_25 :
    natLogConcaveDiscr partitionCount 25 = -2936 := by
  obtain ⟨_, hget⟩ := fastWeightedRevList_spec (fun _ ↦ 1) 26
  have h24 : partitionCount 24 = (fastWeightedRevList (fun _ ↦ 1) 26).getD 2 0 := by
    rw [partitionCount_eq_weightedPartitionCount, hget 2 (by decide)]
  have h25 : partitionCount 25 = (fastWeightedRevList (fun _ ↦ 1) 26).getD 1 0 := by
    rw [partitionCount_eq_weightedPartitionCount, hget 1 (by decide)]
  have h26 : partitionCount 26 = (fastWeightedRevList (fun _ ↦ 1) 26).getD 0 0 := by
    rw [partitionCount_eq_weightedPartitionCount, hget 0 (by decide)]
  rw [natLogConcaveDiscr_succ, h25, h24, h26]
  decide

/-- At $n = 25$, `partitionCount` is not log-concave
($p(25)^2 = 3833764 < 3836700 = p(24)\,p(26)$). -/
theorem not_isLogConcaveAt_partitionCount_25 : ¬ IsLogConcaveAt partitionCount 25 :=
  (natLogConcaveDiscr_neg_iff.mp
    (by rw [natLogConcaveDiscr_partitionCount_25]; decide)).not_isLogConcaveAt

/-- At $n = 26$, `partitionCount` is log-concave
($p(26)^2 = 5934096 \ge 5893580 = p(25)\,p(27)$). -/
theorem isLogConcaveAt_partitionCount_26 : IsLogConcaveAt partitionCount 26 := by
  by_contra h
  have h25 := (not_isLogConcaveAt_partitionCount_iff_of_le_26 (by decide) le_rfl).mp h
  omega

/-! ### 2. Eventual Threshold Stabilization Conjecture Bridges and Conditional Consequences -/

/-- Target eventual log-concavity threshold $N_\infty := 26$ for ordinary partitions. -/
def partitionLogConcaveTarget : ℕ := 26

/-- Definitional unfolding of `partitionLogConcaveTarget`. -/
theorem partitionLogConcaveTarget_def : partitionLogConcaveTarget = 26 := by rfl

@[simp, grind =] theorem partitionLogConcaveTarget_eq : partitionLogConcaveTarget = 26 := by rfl

/-- Bridge identifying `regularLogConcaveThreshold k = 26` with the pointwise regular-partition
stabilization predicate `Nat.Partition.RegularLogConcaveThresholdConjectureAt k`. -/
theorem regularLogConcaveThreshold_eq_26_iff_conjectureAt {k : ℕ} :
    regularLogConcaveThreshold k = 26 ↔
      Nat.Partition.RegularLogConcaveThresholdConjectureAt k := by
  have hfun : regularCount k = fun n ↦ #(Nat.Partition.restricted n (fun m ↦ ¬ k ∣ m)) :=
    funext (regularCount_def k)
  rw [regularLogConcaveThreshold_def, hfun,
    ← Nat.Partition.regularLogConcaveThresholdConjectureAt_iff]

/-- Reformulation of `regularLogConcaveThreshold k = partitionLogConcaveTarget` as
`Nat.Partition.RegularLogConcaveThresholdConjectureAt k`. -/
theorem regularLogConcaveThreshold_eq_target_iff_conjectureAt {k : ℕ} :
    regularLogConcaveThreshold k = partitionLogConcaveTarget ↔
      Nat.Partition.RegularLogConcaveThresholdConjectureAt k := by
  rw [partitionLogConcaveTarget_def, regularLogConcaveThreshold_eq_26_iff_conjectureAt]

/-- Equivalence between `Nat.Partition.RegularLogConcaveThresholdConjecture` and
`∀ k : ℕ, 30 ≤ k → regularLogConcaveThreshold k = 26`. -/
theorem regularLogConcaveThresholdConjecture_iff_forall_regularLogConcaveThreshold :
    Nat.Partition.RegularLogConcaveThresholdConjecture ↔
      ∀ k : ℕ, 30 ≤ k → regularLogConcaveThreshold k = 26 := by
  rw [Nat.Partition.regularLogConcaveThresholdConjecture_iff_forall_at]
  exact forall₂_congr fun _ _ ↦ regularLogConcaveThreshold_eq_26_iff_conjectureAt.symm

/-- Under `Nat.Partition.RegularLogConcaveThresholdConjecture`, the ordinary partition function
`partitionCount` is log-concave at every index $n \ge 26$, deduced under standard Lean axioms via
stabilization at $k = \max(30, n + 2)$. -/
theorem isLogConcaveAt_partitionCount_of_ge_26_of_conjecture
    (h : Nat.Partition.RegularLogConcaveThresholdConjecture) {n : ℕ} (hn : 26 ≤ n) :
    IsLogConcaveAt partitionCount n := by
  let k := max 30 (n + 2)
  have hth : Combinatorics.logConcaveThreshold (regularCount k) = 26 := by
    rw [← regularLogConcaveThreshold_def]
    exact regularLogConcaveThresholdConjecture_iff_forall_regularLogConcaveThreshold.mp h k
      (le_max_left 30 (n + 2))
  have hreg : IsLogConcaveAt (regularCount k) n :=
    Combinatorics.isLogConcaveAt_of_logConcaveThreshold_eq (by decide : 1 ≤ 26) hth hn
  exact (isLogConcaveAt_regularCount_iff_partitionCount_of_lt (by omega : n + 1 < k)).mp hreg

/-- Under `Nat.Partition.RegularLogConcaveThresholdConjecture`, `partitionLogConcaveThreshold`
equals $26$. -/
theorem partitionLogConcaveThreshold_eq_26_of_conjecture
    (h : Nat.Partition.RegularLogConcaveThresholdConjecture) :
    partitionLogConcaveThreshold = 26 :=
  (partitionLogConcaveThreshold_eq_iff (by decide : 1 ≤ 26)).mpr
    ⟨fun _ hn ↦ isLogConcaveAt_partitionCount_of_ge_26_of_conjecture h hn,
      not_isLogConcaveAt_partitionCount_25⟩

/-- Under `Nat.Partition.RegularLogConcaveThresholdConjecture`, `regularLogConcaveThreshold k`
coincides with `partitionLogConcaveThreshold` for every $k \ge 30$. -/
theorem regularLogConcaveThreshold_eq_partitionLogConcaveThreshold_of_conjecture
    (h : Nat.Partition.RegularLogConcaveThresholdConjecture) {k : ℕ} (hk : 30 ≤ k) :
    regularLogConcaveThreshold k = partitionLogConcaveThreshold := by
  rw [regularLogConcaveThresholdConjecture_iff_forall_regularLogConcaveThreshold.mp h k hk,
    partitionLogConcaveThreshold_eq_26_of_conjecture h]

/-- Under `Nat.Partition.RegularLogConcaveThresholdConjecture`, for $n \ge 1$, `partitionCount` is
log-concave at $n$ if and only if $26 \le n$ or $n$ is even. -/
theorem isLogConcaveAt_partitionCount_iff_of_conjecture
    (h : Nat.Partition.RegularLogConcaveThresholdConjecture) {n : ℕ} (hn : 1 ≤ n) :
    IsLogConcaveAt partitionCount n ↔ 26 ≤ n ∨ Even n := by
  by_cases hn26 : 26 ≤ n
  · exact ⟨fun _ ↦ Or.inl hn26,
      fun _ ↦ isLogConcaveAt_partitionCount_of_ge_26_of_conjecture h hn26⟩
  · rw [isLogConcaveAt_partitionCount_iff_even_of_le_25 hn (by omega)]
    exact ⟨Or.inr, fun hor ↦ hor.elim (fun hge ↦ absurd hge hn26) id⟩

/-- Under `Nat.Partition.RegularLogConcaveThresholdConjecture`, the positive-index log-concavity
exception set of `partitionCount` is
$\{n \in \mathbb{N} : 1 \le n \le 25 \text{ and } n \text{ is odd}\}$. -/
theorem partitionLogConcaveExceptionSet_eq_of_conjecture
    (h : Nat.Partition.RegularLogConcaveThresholdConjecture) :
    partitionLogConcaveExceptionSet = {n : ℕ | 1 ≤ n ∧ n ≤ 25 ∧ Odd n} := by
  ext n
  rw [mem_partitionLogConcaveExceptionSet, Set.mem_ofPred_eq]
  by_cases hn1 : 1 ≤ n
  · rw [isLogConcaveAt_partitionCount_iff_of_conjecture h hn1, not_or, not_le,
      Nat.not_even_iff_odd]
    exact ⟨fun ⟨_, hlt, hodd⟩ ↦ ⟨hn1, by omega, hodd⟩,
      fun ⟨_, hle, hodd⟩ ↦ ⟨hn1, by omega, hodd⟩⟩
  · simp [hn1]

/-- **Conditional stabilization of pointwise log-concavity**: under
`Nat.Partition.RegularLogConcaveThresholdConjecture`, for every $k \ge 30$ and every
$n \in \mathbb{N}$, `regularCount k` is log-concave at $n$ if and only if `partitionCount` is
log-concave at $n$. -/
theorem isLogConcaveAt_regularCount_iff_partitionCount_of_conjecture
    (h : Nat.Partition.RegularLogConcaveThresholdConjecture) {k : ℕ} (hk : 30 ≤ k) (n : ℕ) :
    IsLogConcaveAt (regularCount k) n ↔ IsLogConcaveAt partitionCount n := by
  by_cases hn26 : 26 ≤ n
  · have hth : Combinatorics.logConcaveThreshold (regularCount k) = 26 := by
      rw [← regularLogConcaveThreshold_def]
      exact regularLogConcaveThresholdConjecture_iff_forall_regularLogConcaveThreshold.mp h k hk
    have hreg : IsLogConcaveAt (regularCount k) n :=
      Combinatorics.isLogConcaveAt_of_logConcaveThreshold_eq (by decide : 1 ≤ 26) hth hn26
    have hpart : IsLogConcaveAt partitionCount n :=
      isLogConcaveAt_partitionCount_of_ge_26_of_conjecture h hn26
    exact ⟨fun _ ↦ hpart, fun _ ↦ hreg⟩
  · exact isLogConcaveAt_regularCount_iff_partitionCount_of_lt (by omega : n + 1 < k)

/-- **Conditional exception-set stabilization**: under
`Nat.Partition.RegularLogConcaveThresholdConjecture`, for every $k \ge 30$, the log-concavity
exception set of `regularCount k` coincides with `partitionLogConcaveExceptionSet`. -/
theorem regularLogConcaveExceptionSet_eq_partition_of_conjecture
    (h : Nat.Partition.RegularLogConcaveThresholdConjecture) {k : ℕ} (hk : 30 ≤ k) :
    regularLogConcaveExceptionSet k = partitionLogConcaveExceptionSet := by
  ext n
  simp only [mem_regularLogConcaveExceptionSet, mem_partitionLogConcaveExceptionSet,
    isLogConcaveAt_regularCount_iff_partitionCount_of_conjecture h hk n]

/-- Under `Nat.Partition.RegularLogConcaveThresholdConjecture`, for every $k \ge 30$, the
log-concavity exception set of `regularCount k` is
$\{n \in \mathbb{N} : 1 \le n \le 25 \text{ and } n \text{ is odd}\}$. -/
theorem regularLogConcaveExceptionSet_eq_odd_le_25_of_conjecture
    (h : Nat.Partition.RegularLogConcaveThresholdConjecture) {k : ℕ} (hk : 30 ≤ k) :
    regularLogConcaveExceptionSet k = {n : ℕ | 1 ≤ n ∧ n ≤ 25 ∧ Odd n} := by
  rw [regularLogConcaveExceptionSet_eq_partition_of_conjecture h hk,
    partitionLogConcaveExceptionSet_eq_of_conjecture h]

/-! ### 3. Sharpness at $k = 29$, $k = 3$ Odd Range, Exception Catalog, and Witnesses -/

/-- Exact signed log-concavity discriminant of `regularCount 29` at $n = 29$:
$p_{29}(29)^2 - p_{29}(28)\,p_{29}(30) = -1858$. -/
theorem natLogConcaveDiscr_regularCount_29_29 :
    natLogConcaveDiscr (regularCount 29) 29 = -1858 := by
  obtain ⟨_, hget⟩ := fastWeightedRevList_spec (regularWeight 29) 30
  have h28 : regularCount 29 28 = (fastWeightedRevList (regularWeight 29) 30).getD 2 0 := by
    rw [regularCount_eq_weightedPartitionCount, hget 2 (by decide)]
  have h29 : regularCount 29 29 = (fastWeightedRevList (regularWeight 29) 30).getD 1 0 := by
    rw [regularCount_eq_weightedPartitionCount, hget 1 (by decide)]
  have h30 : regularCount 29 30 = (fastWeightedRevList (regularWeight 29) 30).getD 0 0 := by
    rw [regularCount_eq_weightedPartitionCount, hget 0 (by decide)]
  rw [natLogConcaveDiscr_succ, h29, h28, h30]
  decide

/-- Sharpness of the modulus lower bound $k \ge 30$: at $k = 29$ and $n = 29$, `regularCount 29`
is not log-concave. -/
theorem not_isLogConcaveAt_regularCount_29_29 : ¬ IsLogConcaveAt (regularCount 29) 29 :=
  (natLogConcaveDiscr_neg_iff.mp
    (by rw [natLogConcaveDiscr_regularCount_29_29]; decide)).not_isLogConcaveAt

/-- At $k = 29$, the eventual log-concavity threshold `regularLogConcaveThreshold 29` is not equal
to $26$. -/
theorem regularLogConcaveThreshold_29_ne_26 : regularLogConcaveThreshold 29 ≠ 26 := by
  rw [regularLogConcaveThreshold_def]
  exact fun hth ↦ not_isLogConcaveAt_regularCount_29_29
    (Combinatorics.isLogConcaveAt_of_logConcaveThreshold_eq (by decide : 1 ≤ 26) hth
      (by decide : 26 ≤ 29))

/-- At $k = 29$, `Nat.Partition.RegularLogConcaveThresholdConjectureAt 29` is false, showing that
$30 \le k$ cannot be relaxed to $29 \le k$ in
`Nat.Partition.RegularLogConcaveThresholdConjecture`. -/
theorem not_regularLogConcaveThresholdConjectureAt_29 :
    ¬ Nat.Partition.RegularLogConcaveThresholdConjectureAt 29 :=
  regularLogConcaveThreshold_eq_26_iff_conjectureAt.not.mp regularLogConcaveThreshold_29_ne_26

private lemma weightedExceptionList_regularWeight_three_60 :
    weightedExceptionList (regularWeight 3) 60 = oddPrefixList 57 := by decide

/-- For $1 \le n \le 60$, the $3$-regular partition count `regularCount 3` fails to be log-concave
at $n$ if and only if $n \le 57$ and $n$ is odd. -/
theorem not_isLogConcaveAt_regularCount_three_iff_of_le_60 {n : ℕ}
    (hn1 : 1 ≤ n) (hn60 : n ≤ 60) :
    ¬ IsLogConcaveAt (regularCount 3) n ↔ n ≤ 57 ∧ Odd n := by
  rw [regularCount_eq_weightedFun 3,
    ← mem_weightedExceptionList_iff (regularWeight 3) hn1 hn60,
    weightedExceptionList_regularWeight_three_60, mem_oddPrefixList_iff, and_iff_right hn1]

/-- For $1 \le n \le 57$, the $3$-regular partition count `regularCount 3` fails to be log-concave
at $n$ if and only if $n$ is odd. -/
theorem not_isLogConcaveAt_regularCount_three_iff_odd_of_le_57 {n : ℕ}
    (hn1 : 1 ≤ n) (hn57 : n ≤ 57) :
    ¬ IsLogConcaveAt (regularCount 3) n ↔ Odd n := by
  rw [not_isLogConcaveAt_regularCount_three_iff_of_le_60 hn1 (by omega), and_iff_right hn57]

/-- Explicit finite catalog of log-concavity exception indices $1 \le n \le 45$ for $k$-regular
partitions across $2 \le k \le 20$ (evaluating to $\emptyset$ outside $2 \le k \le 20$). -/
def regularLogConcaveTable45 : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => ∅
  | 2 => {2, 4, 8, 11, 13, 14, 16, 17, 19, 20, 23, 26, 29, 32}
  | 3 => (Finset.Icc 1 45).filter Odd
  | 4 => {1, 4, 8, 11, 13, 16}
  | 5 => (Finset.Icc 1 41).filter Odd
  | 6 => (Finset.Icc 1 11).filter Odd
  | 7 => (Finset.Icc 1 35).filter Odd
  | 8 => {1, 3, 5, 7, 11, 13, 17, 19}
  | 9 => (Finset.Icc 1 33).filter Odd
  | 10 => (Finset.Icc 1 19).filter Odd
  | 11 => (Finset.Icc 1 31).filter Odd
  | 12 => (Finset.Icc 1 21).filter Odd
  | 13 => (Finset.Icc 1 31).filter Odd
  | 14 => {1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23}
  | 15 => (Finset.Icc 1 29).filter Odd
  | 16 => (Finset.Icc 1 25).filter Odd
  | 17 => (Finset.Icc 1 29).filter Odd
  | 18 => (Finset.Icc 1 25).filter Odd
  | 19 => (Finset.Icc 1 29).filter Odd
  | 20 => (Finset.Icc 1 25).filter Odd
  | _ + 21 => ∅

/-- Definitional unfolding of `regularLogConcaveTable45`. -/
theorem regularLogConcaveTable45_def (k : ℕ) :
    regularLogConcaveTable45 k =
      match k with
      | 0 => ∅
      | 1 => ∅
      | 2 => {2, 4, 8, 11, 13, 14, 16, 17, 19, 20, 23, 26, 29, 32}
      | 3 => (Finset.Icc 1 45).filter Odd
      | 4 => {1, 4, 8, 11, 13, 16}
      | 5 => (Finset.Icc 1 41).filter Odd
      | 6 => (Finset.Icc 1 11).filter Odd
      | 7 => (Finset.Icc 1 35).filter Odd
      | 8 => {1, 3, 5, 7, 11, 13, 17, 19}
      | 9 => (Finset.Icc 1 33).filter Odd
      | 10 => (Finset.Icc 1 19).filter Odd
      | 11 => (Finset.Icc 1 31).filter Odd
      | 12 => (Finset.Icc 1 21).filter Odd
      | 13 => (Finset.Icc 1 31).filter Odd
      | 14 => {1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23}
      | 15 => (Finset.Icc 1 29).filter Odd
      | 16 => (Finset.Icc 1 25).filter Odd
      | 17 => (Finset.Icc 1 29).filter Odd
      | 18 => (Finset.Icc 1 25).filter Odd
      | 19 => (Finset.Icc 1 29).filter Odd
      | 20 => (Finset.Icc 1 25).filter Odd
      | _ + 21 => ∅ := by rfl

@[simp, grind =] theorem regularLogConcaveTable45_zero :
    regularLogConcaveTable45 0 = ∅ := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_one :
    regularLogConcaveTable45 1 = ∅ := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_two :
    regularLogConcaveTable45 2 = {2, 4, 8, 11, 13, 14, 16, 17, 19, 20, 23, 26, 29, 32} := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_three :
    regularLogConcaveTable45 3 = (Finset.Icc 1 45).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_four :
    regularLogConcaveTable45 4 = {1, 4, 8, 11, 13, 16} := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_five :
    regularLogConcaveTable45 5 = (Finset.Icc 1 41).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_six :
    regularLogConcaveTable45 6 = (Finset.Icc 1 11).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_seven :
    regularLogConcaveTable45 7 = (Finset.Icc 1 35).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_eight :
    regularLogConcaveTable45 8 = {1, 3, 5, 7, 11, 13, 17, 19} := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_nine :
    regularLogConcaveTable45 9 = (Finset.Icc 1 33).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_ten :
    regularLogConcaveTable45 10 = (Finset.Icc 1 19).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_eleven :
    regularLogConcaveTable45 11 = (Finset.Icc 1 31).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_twelve :
    regularLogConcaveTable45 12 = (Finset.Icc 1 21).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_thirteen :
    regularLogConcaveTable45 13 = (Finset.Icc 1 31).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_fourteen :
    regularLogConcaveTable45 14 = {1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23} := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_fifteen :
    regularLogConcaveTable45 15 = (Finset.Icc 1 29).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_sixteen :
    regularLogConcaveTable45 16 = (Finset.Icc 1 25).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_seventeen :
    regularLogConcaveTable45 17 = (Finset.Icc 1 29).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_eighteen :
    regularLogConcaveTable45 18 = (Finset.Icc 1 25).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_nineteen :
    regularLogConcaveTable45 19 = (Finset.Icc 1 29).filter Odd := by rfl
@[simp, grind =] theorem regularLogConcaveTable45_twenty :
    regularLogConcaveTable45 20 = (Finset.Icc 1 25).filter Odd := by rfl

/-- For every $k \ge 21$, `regularLogConcaveTable45 k = ∅`. -/
@[simp, grind =] theorem regularLogConcaveTable45_of_ge_21 {k : ℕ} (hk : 21 ≤ k) :
    regularLogConcaveTable45 k = ∅ := by obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

private def regularLogConcaveList45 : ℕ → List ℕ
  | 2 => [2, 4, 8, 11, 13, 14, 16, 17, 19, 20, 23, 26, 29, 32]
  | 3 => oddPrefixList 45
  | 4 => [1, 4, 8, 11, 13, 16]
  | 5 => oddPrefixList 41
  | 6 => oddPrefixList 11
  | 7 => oddPrefixList 35
  | 8 => [1, 3, 5, 7, 11, 13, 17, 19]
  | 9 => oddPrefixList 33
  | 10 => oddPrefixList 19
  | 11 => oddPrefixList 31
  | 12 => oddPrefixList 21
  | 13 => oddPrefixList 31
  | 14 => [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23]
  | 15 => oddPrefixList 29
  | 16 => oddPrefixList 25
  | 17 => oddPrefixList 29
  | 18 => oddPrefixList 25
  | 19 => oddPrefixList 29
  | 20 => oddPrefixList 25
  | _ => []

private lemma weightedExceptionList_regularWeight_45 {k : ℕ} (hk2 : 2 ≤ k) (hk20 : k ≤ 20) :
    weightedExceptionList (regularWeight k) 45 = regularLogConcaveList45 k := by
  interval_cases k <;> decide

private lemma mem_regularLogConcaveList45_iff {k n : ℕ} (hk2 : 2 ≤ k) (hk20 : k ≤ 20) :
    n ∈ regularLogConcaveList45 k ↔ n ∈ regularLogConcaveTable45 k := by
  interval_cases k <;>
    simp only [regularLogConcaveList45, regularLogConcaveTable45,
      mem_oddPrefixList_iff_mem_filter_Icc, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]

/-- Exact characterization of log-concavity exceptions for $2 \le k \le 20$ and $1 \le n \le 45$:
`regularCount k` fails to be log-concave at $n$ if and only if $n$ belongs to
`regularLogConcaveTable45 k`. -/
theorem not_isLogConcaveAt_regularCount_iff_mem_table45 {k n : ℕ}
    (hk2 : 2 ≤ k) (hk20 : k ≤ 20) (hn1 : 1 ≤ n) (hn45 : n ≤ 45) :
    ¬ IsLogConcaveAt (regularCount k) n ↔ n ∈ regularLogConcaveTable45 k := by
  rw [regularCount_eq_weightedFun k,
    ← mem_weightedExceptionList_iff (regularWeight k) hn1 hn45,
    weightedExceptionList_regularWeight_45 hk2 hk20,
    mem_regularLogConcaveList45_iff hk2 hk20]

/-- For $2 \le k \le 20$ and $1 \le n \le 45$, `regularCount k` is log-concave at $n$ if and only
if $n \notin \mathrm{regularLogConcaveTable45}\ k$. -/
theorem isLogConcaveAt_regularCount_iff_notMem_table45 {k n : ℕ}
    (hk2 : 2 ≤ k) (hk20 : k ≤ 20) (hn1 : 1 ≤ n) (hn45 : n ≤ 45) :
    IsLogConcaveAt (regularCount k) n ↔ n ∉ regularLogConcaveTable45 k := by
  rw [← not_iff_not, Classical.not_not,
    not_isLogConcaveAt_regularCount_iff_mem_table45 hk2 hk20 hn1 hn45]

private lemma regularLogConcaveTable45_subset_Icc {k : ℕ} (hk2 : 2 ≤ k) (hk20 : k ≤ 20) :
    regularLogConcaveTable45 k ⊆ Finset.Icc 1 45 := by
  intro n hn
  rw [← mem_regularLogConcaveList45_iff hk2 hk20,
    ← weightedExceptionList_regularWeight_45 hk2 hk20, weightedExceptionList, List.mem_reverse]
    at hn
  obtain ⟨hlen, hget⟩ := fastWeightedRevList_spec (regularWeight k) 46
  have hspec : ∀ i < (fastWeightedRevList (regularWeight k) 46).length,
      (fastWeightedRevList (regularWeight k) 46).getD i 0 =
        Combinatorics.weightedPartitionCount (regularWeight k)
          ((fastWeightedRevList (regularWeight k) 46).length - 1 - i) := by
    intro i hi; rw [hlen] at hi ⊢; simpa using hget i (by omega)
  rw [mem_revListExceptions_iff _ hspec n, hlen] at hn
  exact Finset.mem_Icc.mpr ⟨hn.1, by omega⟩

/-- Filtering `Finset.Icc 1 45` by failure of `IsLogConcaveAt (regularCount k)` yields
`regularLogConcaveTable45 k` for every $2 \le k \le 20$. -/
theorem filter_not_isLogConcaveAt_regularCount_Icc_45 {k : ℕ} (hk2 : 2 ≤ k) (hk20 : k ≤ 20) :
    (Finset.Icc 1 45).filter (fun n ↦ ¬ IsLogConcaveAt (regularCount k) n) =
      regularLogConcaveTable45 k := by
  ext n
  by_cases hn : n ∈ Finset.Icc 1 45
  · obtain ⟨hn1, hn45⟩ := Finset.mem_Icc.mp hn
    rw [Finset.mem_filter, and_iff_right hn,
      not_isLogConcaveAt_regularCount_iff_mem_table45 hk2 hk20 hn1 hn45]
  · simp only [Finset.mem_filter, hn, false_and, false_iff]
    exact fun hmem ↦ hn (regularLogConcaveTable45_subset_Icc hk2 hk20 hmem)

/-! #### Intended-Domain Non-Vacuity Witnesses -/

private lemma weightedExceptionList_regularWeight_30_30 :
    weightedExceptionList (regularWeight 30) 30 = oddPrefixList 25 := by decide

/-- Bundled intended-domain non-vacuity witnesses verifying both positive and negative pointwise
log-concavity instances across genuine $k$-regular partition sequences ($k = 2, 3, 4, 29, 30$)
together with unconditional threshold attainment at $M = 1$ and $M = 26$. -/
theorem regularCount_logConcave_domain_witnesses :
    (IsLogConcaveAt (regularCount 2) 3 ∧ ¬ IsLogConcaveAt (regularCount 2) 32 ∧
      IsLogConcaveAt (regularCount 2) 33) ∧
    (¬ IsLogConcaveAt (regularCount 3) 57 ∧ IsLogConcaveAt (regularCount 3) 58 ∧
      IsLogConcaveAt (regularCount 3) 59) ∧
    (¬ IsLogConcaveAt (regularCount 4) 16 ∧ IsLogConcaveAt (regularCount 4) 17) ∧
    (¬ IsLogConcaveAt (regularCount 29) 29 ∧ regularLogConcaveThreshold 29 ≠ 26 ∧
      ¬ Nat.Partition.RegularLogConcaveThresholdConjectureAt 29) ∧
    (¬ IsLogConcaveAt (regularCount 30) 25 ∧ IsLogConcaveAt (regularCount 30) 26 ∧
      IsLogConcaveAt (regularCount 30) 29 ∧ IsLogConcaveAt (regularCount 30) 30) ∧
    (Combinatorics.logConcaveThreshold (fun n ↦ 2 ^ n) = 1 ∧
      Combinatorics.logConcaveThreshold (fun n ↦ if n = 24 then 2 else 1) = 26) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨not_isLogConcaveAt_regularCount_29_29, regularLogConcaveThreshold_29_ne_26,
      not_regularLogConcaveThresholdConjectureAt_29⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (isLogConcaveAt_regularCount_iff_notMem_table45 (by decide) (by decide)
      (by decide) (by decide)).mpr (by decide)
  · exact (not_isLogConcaveAt_regularCount_iff_mem_table45 (by decide) (by decide)
      (by decide) (by decide)).mpr (by decide)
  · exact (isLogConcaveAt_regularCount_iff_notMem_table45 (by decide) (by decide)
      (by decide) (by decide)).mpr (by decide)
  · exact (not_isLogConcaveAt_regularCount_three_iff_of_le_60 (by decide) (by decide)).mpr
      ⟨by decide, by decide⟩
  · by_contra h
    have h57 := (not_isLogConcaveAt_regularCount_three_iff_of_le_60 (by decide) (by decide)).mp h
    omega
  · by_contra h
    have h57 := (not_isLogConcaveAt_regularCount_three_iff_of_le_60 (by decide) (by decide)).mp h
    omega
  · exact (not_isLogConcaveAt_regularCount_iff_mem_table45 (by decide) (by decide)
      (by decide) (by decide)).mpr (by decide)
  · exact (isLogConcaveAt_regularCount_iff_notMem_table45 (by decide) (by decide)
      (by decide) (by decide)).mpr (by decide)
  · exact (isLogConcaveAt_regularCount_iff_partitionCount_of_lt (by decide)).not.mpr
      not_isLogConcaveAt_partitionCount_25
  · exact (isLogConcaveAt_regularCount_iff_partitionCount_of_lt (by decide)).mpr
      isLogConcaveAt_partitionCount_26
  · rw [regularCount_eq_weightedFun 30]
    by_contra h
    have hm : 29 ∈ oddPrefixList 25 := by
      rw [← weightedExceptionList_regularWeight_30_30]
      exact (mem_weightedExceptionList_iff (regularWeight 30) (by decide) (by decide)).mpr h
    rw [mem_oddPrefixList_iff] at hm; omega
  · rw [regularCount_eq_weightedFun 30]
    by_contra h
    have hm : 30 ∈ oddPrefixList 25 := by
      rw [← weightedExceptionList_regularWeight_30_30]
      exact (mem_weightedExceptionList_iff (regularWeight 30) (by decide) (by decide)).mpr h
    rw [mem_oddPrefixList_iff] at hm; omega
  · rw [Combinatorics.logConcaveThreshold_eq_one_iff]
    simpa only [one_mul] using isLogConcaveSeq_geom (1 : ℕ) 2
  · rw [Combinatorics.logConcaveThreshold_eq_iff (by decide : 1 ≤ 26)]
    refine ⟨fun n hn ↦ isLogConcaveAt_iff.mpr ⟨by omega, ?_⟩, ?_⟩
    · simp only [show n - 1 ≠ 24 by omega, show n + 1 ≠ 24 by omega, show n ≠ 24 by omega,
        ↓reduceIte]
      decide
    · rw [isLogConcaveAt_iff]; decide

end Papers.arxiv_2406_10987
