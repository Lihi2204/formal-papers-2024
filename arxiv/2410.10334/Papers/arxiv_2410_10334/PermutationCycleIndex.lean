module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Symmetric-Group Cycle Index and Exact Joint Cycle-Count Moments

This module formalizes the symmetric-group cycle-count combinatorics and formal power series
cycle index identities from Section 2 of Souvik Ray,
*Component Spectrum of Large Sparse Uniformly Random Magical Squares* (`arXiv:2410.10334v1`):

1. **Permutation cycle-count spectrum & Cauchy's formula**: `permCycleCount` ($c_i(\pi)$),
   `nonFixedCycleCount` ($c_{-1}(\pi) = C(\pi) - c_1(\pi)$), `largestCycleLength` ($L(\pi)$),
   `permCountWithCycleCounts` ($h^{(n)}(a_1, \ldots, a_n)$), and Cauchy's cycle-type formula.
2. **Formal power series cycle index**:
   `permCycleIndexSeries_eq_exp_subst` and `permCycleIndexSeries_eq_sum_counts` over any
   commutative $\mathbb{Q}$-algebra.
3. **Exact finite-`n` joint moments and joint PMFs**:
   `integral_prod_descPochhammer_permCycleCount` and `uniformMeasure_real_forall_permCycleCount_eq`.

## Main declarations

* `Papers.arxiv_2410_10334.permCycleCount`, `nonFixedCycleCount`, `largestCycleLength`,
  `permCountWithCycleCounts`, `permCountWithCycleCounts_mul_eq_factorial`.
* `Papers.arxiv_2410_10334.permCycleIndexSeries`, `permCycleIndexSeries_eq_exp_subst`,
  `permCycleIndexSeries_eq_sum_counts`.
* `Papers.arxiv_2410_10334.integral_prod_descPochhammer_permCycleCount`,
  `Papers.arxiv_2410_10334.uniformMeasure_real_forall_permCycleCount_eq`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 2):

* Equations `\label{cycleindex}`, and Cauchy's formula:
  `permCycleCount`, `permCountWithCycleCounts_mul_eq_factorial`,
  `permCycleIndexSeries_eq_exp_subst`, `permCycleIndexSeries_eq_sum_counts`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset NNReal Nat PowerSeries Topology

namespace Papers.arxiv_2410_10334

/-! ### 1. Permutation Cycle-Count Spectrum & Cauchy's Formula -/

section CycleCounts

/-- Number $c_i(\pi)$ of cycles of length $i$ in $\pi \in \mathrm{Perm}(\mathrm{Fin}\ n)$. -/
def permCycleCount {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if i = 1 then π.fixedPointCount else if 2 ≤ i then π.cycleType.count i else 0

/-- Definitional unfolding of `permCycleCount`. -/
theorem permCycleCount_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) :
    permCycleCount π i =
      if i = 1 then π.fixedPointCount else if 2 ≤ i then π.cycleType.count i else 0 :=
  rfl

/-- There are no $0$-cycles in any permutation. -/
@[simp, grind =]
theorem permCycleCount_zero {n : ℕ} (π : Equiv.Perm (Fin n)) : permCycleCount π 0 = 0 := by
  simp [permCycleCount_def]

/-- The $1$-cycle count $c_1(\pi)$ equals `π.fixedPointCount`. -/
@[simp, grind =]
theorem permCycleCount_one {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permCycleCount π 1 = π.fixedPointCount := by
  simp [permCycleCount_def]

/-- For $2 \le i$, $c_i(\pi)$ equals `π.cycleType.count i`. -/
@[simp, grind =]
theorem permCycleCount_of_two_le {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : 2 ≤ i) :
    permCycleCount π i = π.cycleType.count i := by
  rw [permCycleCount_def, ite_eq_right (by omega), ite_eq_left hi]

/-- No permutation on `Fin n` has a cycle of length strictly exceeding `n`. -/
theorem permCycleCount_eq_zero_of_gt {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : n < i) :
    permCycleCount π i = 0 := by
  rcases eq_or_ne i 1 with rfl | hi1
  · have hn0 : n = 0 := by omega
    subst hn0
    have hle := π.fixedPointCount_le_card
    simp at hle
    simp [permCycleCount_one, hle]
  · rw [permCycleCount_def, ite_eq_right hi1]
    split_ifs with hi2
    · refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
      have hle : i ≤ π.cycleType.sum := Multiset.le_sum_of_mem hmem
      have hsum : π.cycleType.sum ≤ n := by simpa using π.sum_cycleType_le
      omega
    · rfl

/-- The sum of `permCycleCount π i` over $1 \le i \le n$ equals `π.totalCycleCount`. -/
theorem sum_permCycleCount_eq_totalCycleCount {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∑ i ∈ Finset.Icc 1 n, permCycleCount π i = π.totalCycleCount := by
  cases n with
  | zero =>
    have hle := π.totalCycleCount_le_card
    simp at hle; simp [hle]
  | succ m =>
    have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ hmem1, permCycleCount_one]
    have herase : (Finset.Icc 1 (m + 1)).erase 1 = Finset.Icc 2 (m + 1) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase, Finset.sum_congr rfl fun i hi ↦
      permCycleCount_of_two_le π (Finset.mem_Icc.mp hi).1]
    have hsub : π.cycleType.toFinset ⊆ Finset.Icc 2 (m + 1) := fun i hi ↦ by
      rw [Multiset.mem_toFinset] at hi
      exact Finset.mem_Icc.mpr ⟨Equiv.Perm.two_le_of_mem_cycleType hi,
        (Multiset.le_sum_of_mem hi).trans (by simpa using π.sum_cycleType_le)⟩
    have hcard : ∑ i ∈ Finset.Icc 2 (m + 1), π.cycleType.count i = π.cycleType.card := by
      rw [← Finset.sum_subset hsub (fun i _ hi ↦ Multiset.count_eq_zero.mpr (by simpa using hi))]
      exact Multiset.toFinset_sum_count_eq π.cycleType
    rw [hcard, add_comm, Equiv.Perm.totalCycleCount_eq_card_cycleType_add_fixedPointCount]

/-- Size-sum identity $\sum_{i=1}^n i\, c_i(\pi) = n$. -/
theorem sum_mul_permCycleCount_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∑ i ∈ Finset.Icc 1 n, i * permCycleCount π i = n := by
  cases n with
  | zero => simp
  | succ m =>
    have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ hmem1, permCycleCount_one, one_mul]
    have herase : (Finset.Icc 1 (m + 1)).erase 1 = Finset.Icc 2 (m + 1) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase, Finset.sum_congr rfl fun i hi ↦ by
      rw [permCycleCount_of_two_le π (Finset.mem_Icc.mp hi).1]]
    have hsub : π.cycleType.toFinset ⊆ Finset.Icc 2 (m + 1) := fun i hi ↦ by
      rw [Multiset.mem_toFinset] at hi
      exact Finset.mem_Icc.mpr ⟨Equiv.Perm.two_le_of_mem_cycleType hi,
        (Multiset.le_sum_of_mem hi).trans (by simpa using π.sum_cycleType_le)⟩
    have hsum : ∑ i ∈ Finset.Icc 2 (m + 1), i * π.cycleType.count i = π.cycleType.sum := by
      rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
          rw [Multiset.count_eq_zero.mpr (by simpa using hi), mul_zero])]
      induction π.cycleType using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        classical
        rw [Multiset.toFinset_cons, Multiset.sum_cons]
        by_cases ha : a ∈ s.toFinset
        · rw [Finset.insert_eq_of_mem ha, ← ih, ← Finset.add_sum_erase _ _ ha,
            ← Finset.add_sum_erase _ _ ha, Multiset.count_cons_self,
            Finset.sum_congr rfl fun x hx ↦ by
              rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]]
          ring
        · rw [Finset.sum_insert ha, Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha), zero_add, mul_one,
            Finset.sum_congr rfl fun i hi ↦ by
              have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
              rw [Multiset.count_cons_of_ne hne], ih]
    rw [hsum, Equiv.Perm.sum_cycleType, Equiv.Perm.fixedPointCount_add_card_support,
      Fintype.card_fin]

/-- Group inversion preserves all cycle counts $c_i(\pi)$. -/
@[simp]
theorem permCycleCount_inv {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) :
    permCycleCount π⁻¹ i = permCycleCount π i := by
  simp only [permCycleCount_def, Equiv.Perm.fixedPointCount_inv, Equiv.Perm.cycleType_inv]

/-- Conjugation preserves all cycle counts $c_i(\pi)$. -/
@[simp]
theorem permCycleCount_conj {n : ℕ} (τ π : Equiv.Perm (Fin n)) (i : ℕ) :
    permCycleCount (τ * π * τ⁻¹) i = permCycleCount π i := by
  simp only [permCycleCount_def, Equiv.Perm.fixedPointCount_conj, Equiv.Perm.cycleType_conj]

/-- Number $c_{-1}(\pi) = C(\pi) - c_1(\pi)$ of non-fixed cycles of $\pi$. -/
def nonFixedCycleCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  π.totalCycleCount - π.fixedPointCount

/-- Definitional unfolding of `nonFixedCycleCount`. -/
theorem nonFixedCycleCount_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    nonFixedCycleCount π = π.totalCycleCount - π.fixedPointCount :=
  rfl

/-- `nonFixedCycleCount π` equals `π.cycleType.card`. -/
theorem nonFixedCycleCount_eq_card_cycleType {n : ℕ} (π : Equiv.Perm (Fin n)) :
    nonFixedCycleCount π = π.cycleType.card := by
  rw [nonFixedCycleCount_def, Equiv.Perm.totalCycleCount_eq_card_cycleType_add_fixedPointCount,
    Nat.add_sub_cancel]

/-- `nonFixedCycleCount π` equals $\sum_{i=2}^n c_i(\pi)$. -/
theorem nonFixedCycleCount_eq_sum {n : ℕ} (π : Equiv.Perm (Fin n)) :
    nonFixedCycleCount π = ∑ i ∈ Finset.Icc 2 n, permCycleCount π i := by
  cases n with
  | zero =>
    rw [nonFixedCycleCount_eq_card_cycleType, Subsingleton.elim π 1]
    simp
  | succ m =>
    have htot := sum_permCycleCount_eq_totalCycleCount π
    have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ hmem1, permCycleCount_one] at htot
    have herase : (Finset.Icc 1 (m + 1)).erase 1 = Finset.Icc 2 (m + 1) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [herase] at htot
    rw [nonFixedCycleCount_def, ← htot, Nat.add_sub_cancel_left]

/-- Largest cycle length $L(\pi) = \sup\{k \ge 1 : c_k(\pi) > 0\}$ of $\pi$. -/
noncomputable def largestCycleLength {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧ 0 < permCycleCount π k}

/-- Definitional unfolding of `largestCycleLength`. -/
theorem largestCycleLength_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    largestCycleLength π = sSup {k : ℕ | 1 ≤ k ∧ 0 < permCycleCount π k} :=
  rfl

/-- For $1 \le n$, `1 ≤ largestCycleLength π`. -/
theorem one_le_largestCycleLength {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    1 ≤ largestCycleLength π := by
  have hsum : ∑ i ∈ Finset.Icc 1 n, i * permCycleCount π i = n := sum_mul_permCycleCount_eq π
  have hpos : ∃ k ∈ Finset.Icc 1 n, 0 < permCycleCount π k := by
    by_contra hnone
    push Not at hnone
    have hz : ∑ i ∈ Finset.Icc 1 n, i * permCycleCount π i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [Nat.eq_zero_of_le_zero (hnone i hi), mul_zero]
    omega
  obtain ⟨k, hk, hkc⟩ := hpos
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hbdd : BddAbove {j : ℕ | 1 ≤ j ∧ 0 < permCycleCount π j} :=
    ⟨n, fun j hj ↦ by_contra fun hgt ↦ by
      have := permCycleCount_eq_zero_of_gt π (not_le.mp hgt)
      have := hj.2
      omega⟩
  exact hk1.trans (le_csSup hbdd ⟨hk1, hkc⟩)

/-- For every $\pi \in \mathrm{Perm}(\mathrm{Fin}\ n)$, `largestCycleLength π ≤ n`. -/
theorem largestCycleLength_le {n : ℕ} (π : Equiv.Perm (Fin n)) : largestCycleLength π ≤ n := by
  rw [largestCycleLength_def]
  exact csSup_le' fun k hk ↦ by_contra fun hgt ↦ by
    have := permCycleCount_eq_zero_of_gt π (not_le.mp hgt)
    have := hk.2
    omega

/-- Count $h^{(n)}(a_1, \ldots, a_n)$ of permutations $\pi \in \mathscr{S}_n$ with
$c_i(\pi) = a_i$ for all $1 \le i \le n$. -/
noncomputable def permCountWithCycleCounts (n : ℕ) (a : ℕ → ℕ) : ℕ := by
  classical
  exact #{π : Equiv.Perm (Fin n) | ∀ i ∈ Finset.Icc 1 n, permCycleCount π i = a i}

/-- Definitional unfolding of `permCountWithCycleCounts`. -/
theorem permCountWithCycleCounts_def (n : ℕ) (a : ℕ → ℕ) :
    permCountWithCycleCounts n a = by
      classical
      exact #{π : Equiv.Perm (Fin n) | ∀ i ∈ Finset.Icc 1 n, permCycleCount π i = a i} :=
  rfl

/-- If $\sum_{i=1}^n i\, a_i \ne n$, then `permCountWithCycleCounts n a = 0`. -/
theorem permCountWithCycleCounts_eq_zero_of_sum_ne {n : ℕ} {a : ℕ → ℕ}
    (ha : ∑ i ∈ Finset.Icc 1 n, i * a i ≠ n) :
    permCountWithCycleCounts n a = 0 := by
  classical
  rw [permCountWithCycleCounts_def]
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left]
  intro π hπ
  refine ha ?_
  calc ∑ i ∈ Finset.Icc 1 n, i * a i
      = ∑ i ∈ Finset.Icc 1 n, i * permCycleCount π i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hπ i hi]
    _ = n := sum_mul_permCycleCount_eq π

/-- **Cauchy's cycle-type formula** (multiplicative form): if $\sum_{i=1}^n i\, a_i = n$, then
$h^{(n)}(a) \prod_{i=1}^n i^{a_i} a_i! = n!$. -/
theorem permCountWithCycleCounts_mul_eq_factorial {n : ℕ} {a : ℕ → ℕ}
    (ha : ∑ i ∈ Finset.Icc 1 n, i * a i = n) :
    permCountWithCycleCounts n a * ∏ i ∈ Finset.Icc 1 n, i ^ a i * (a i)! = n ! := by
  classical
  cases n with
  | zero =>
    rw [permCountWithCycleCounts_def]
    simp
  | succ k =>
    let m : Multiset ℕ := ∑ i ∈ Finset.Icc 2 (k + 1), Multiset.replicate (a i) i
    have hm_count (i : ℕ) : m.count i = if i ∈ Finset.Icc 2 (k + 1) then a i else 0 := by
      simp only [m, Multiset.count_sum', Multiset.count_replicate]
      split_ifs with hi
      · rw [Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right hj) (fun h ↦ absurd hi h),
          ite_eq_left rfl]
      · exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (fun (hji : j = i) ↦ hi (hji.symm ▸ hj))
    have hm_mem {b : ℕ} (hb : b ∈ m) : b ∈ Finset.Icc 2 (k + 1) := by
      have hc : 0 < m.count b := Multiset.count_pos.mpr hb
      rw [hm_count] at hc
      split_ifs at hc with hmem <;> [exact hmem; simp at hc]
    have hm2 : ∀ b ∈ m, 2 ≤ b := fun b hb ↦ (Finset.mem_Icc.mp (hm_mem hb)).1
    have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have herase : (Finset.Icc 1 (k + 1)).erase 1 = Finset.Icc 2 (k + 1) := by
      ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have hm_sum : m.sum = ∑ i ∈ Finset.Icc 2 (k + 1), i * a i := by
      simp [m, Multiset.sum_sum, mul_comm]
    have ha_split : a 1 + ∑ i ∈ Finset.Icc 2 (k + 1), i * a i = k + 1 := by
      rw [← Finset.add_sum_erase _ _ hmem1, one_mul, herase] at ha; exact ha
    have hm_le : m.sum ≤ k + 1 := by omega
    have hsub_eq : k + 1 - m.sum = a 1 := by omega
    have hfilt : Finset.univ.filter (fun π : Equiv.Perm (Fin (k + 1)) ↦
          ∀ i ∈ Finset.Icc 1 (k + 1), permCycleCount π i = a i) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin (k + 1)) ↦ π.cycleType = m) := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hπ; ext i; rw [hm_count]
        split_ifs with hi
        · rw [← permCycleCount_of_two_le π (Finset.mem_Icc.mp hi).1]
          exact hπ i (Finset.Icc_subset_Icc_left (by omega) hi)
        · rw [Multiset.count_eq_zero]; intro hmem
          exact hi (Finset.mem_Icc.mpr ⟨Equiv.Perm.two_le_of_mem_cycleType hmem,
            (Multiset.le_sum_of_mem hmem).trans (by simpa using π.sum_cycleType_le)⟩)
      · intro hπ i hi
        rcases eq_or_ne i 1 with rfl | hi1
        · have hsum := sum_mul_permCycleCount_eq π
          rw [← Finset.add_sum_erase _ _ hmem1, one_mul, permCycleCount_one, herase] at hsum
          have htail : ∑ j ∈ Finset.Icc 2 (k + 1), j * permCycleCount π j = m.sum := by
            rw [hm_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
              rw [permCycleCount_of_two_le π (Finset.mem_Icc.mp hj).1, hπ, hm_count, ite_eq_left hj]
          rw [htail] at hsum
          rw [permCycleCount_one]; omega
        · have hi2 : 2 ≤ i := by have := Finset.mem_Icc.mp hi; omega
          rw [permCycleCount_of_two_le π hi2, hπ, hm_count,
            ite_eq_left (Finset.mem_Icc.mpr ⟨hi2, (Finset.mem_Icc.mp hi).2⟩)]
    have hprod_m : m.prod = ∏ i ∈ Finset.Icc 2 (k + 1), i ^ a i := by
      simp [m, Multiset.prod_sum, Multiset.prod_replicate]
    have hsub_toFinset : m.toFinset ⊆ Finset.Icc 2 (k + 1) :=
      fun b hb ↦ hm_mem (Multiset.mem_toFinset.mp hb)
    have hprod_fac : (∏ b ∈ m.toFinset, (m.count b)!) = ∏ i ∈ Finset.Icc 2 (k + 1), (a i)! := by
      rw [← Finset.prod_subset hsub_toFinset (fun i hi_icc hi ↦ by
          have hc0 : Multiset.count i m = 0 :=
            Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hi)
          rw [hm_count, ite_eq_left hi_icc] at hc0
          rw [hc0, Nat.factorial_zero])]
      exact Finset.prod_congr rfl fun i hi ↦ by rw [hm_count, ite_eq_left (hsub_toFinset hi)]
    have hprod_all : (k + 1 - m.sum)! * m.prod * (∏ b ∈ m.toFinset, (m.count b)!) =
        ∏ i ∈ Finset.Icc 1 (k + 1), i ^ a i * (a i)! := by
      rw [hsub_eq, hprod_m, hprod_fac, ← Finset.prod_erase_mul _ _ hmem1, one_pow, one_mul, herase,
        Finset.prod_mul_distrib]
      ring
    have hcauchy := Equiv.Perm.card_of_cycleType_mul_eq (Fin (k + 1)) m
    simp only [Fintype.card_fin, ite_eq_left (And.intro hm_le hm2)] at hcauchy
    have hcard : permCountWithCycleCounts (k + 1) a =
        #{π : Equiv.Perm (Fin (k + 1)) | π.cycleType = m} := by
      rw [permCountWithCycleCounts_def, ← hfilt]
    rw [hcard, ← hprod_all]
    exact hcauchy

/-- **Cauchy's cycle-type formula** (division form). -/
theorem permCountWithCycleCounts_eq_factorial_div {n : ℕ} {a : ℕ → ℕ}
    (ha : ∑ i ∈ Finset.Icc 1 n, i * a i = n) :
    permCountWithCycleCounts n a = n ! / ∏ i ∈ Finset.Icc 1 n, i ^ a i * (a i)! := by
  refine (Nat.div_eq_of_eq_mul_left ?_ (permCountWithCycleCounts_mul_eq_factorial ha).symm).symm
  exact Finset.prod_pos fun i hi ↦ Nat.mul_pos (Nat.pow_pos (Finset.mem_Icc.mp hi).1)
    (Nat.factorial_pos _)

end CycleCounts

/-! ### 2. Formal Power Series Cycle Index & Exact Joint Moments -/

section CycleIndex

private lemma sum_fin_eq_sum_Icc {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ j : Fin k, f (j.1 + 1) = ∑ i ∈ Finset.Icc 1 k, f i :=
  Finset.sum_bij (fun (j : Fin k) _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _, by
      have := Finset.mem_Icc.mp hi; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma prod_fin_eq_prod_Icc {M : Type*} [CommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∏ j : Fin k, f (j.1 + 1) = ∏ i ∈ Finset.Icc 1 k, f i :=
  Finset.prod_bij (fun (j : Fin k) _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _, by
      have := Finset.mem_Icc.mp hi; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

/-- Formal cycle index power series $\sum_{n \ge 0} \sum_{\pi \in \mathscr{S}_n}
\prod_{i=1}^n t_i^{c_i(\pi)} \frac{x^n}{n!}$ over any commutative $\mathbb{Q}$-algebra `R`. -/
noncomputable def permCycleIndexSeries (R : Type*) [CommRing R] [Algebra ℚ R] (t : ℕ → R) :
    PowerSeries R :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n ! : ℚ)) *
      ∑ π : Equiv.Perm (Fin n), ∏ i ∈ Finset.Icc 1 n, t i ^ permCycleCount π i

/-- Coefficient of `x^n` in `permCycleIndexSeries R t`. -/
@[simp]
theorem coeff_permCycleIndexSeries (R : Type*) [CommRing R] [Algebra ℚ R] (t : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (permCycleIndexSeries R t) =
      algebraMap ℚ R (1 / (n ! : ℚ)) *
        ∑ π : Equiv.Perm (Fin n), ∏ i ∈ Finset.Icc 1 n, t i ^ permCycleCount π i :=
  PowerSeries.coeff_mk _ _

private lemma constantCoeff_subst_of_zero {R : Type*} [CommRing R]
    {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) (f : PowerSeries R) :
    PowerSeries.constantCoeff (f.subst g) = PowerSeries.constantCoeff f := by
  have hsg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hsg]
  have hterm (d : ℕ) : PowerSeries.coeff d f • PowerSeries.coeff 0 (g ^ d) =
      if d = 0 then PowerSeries.coeff 0 f else 0 := by
    cases d with
    | zero => simp
    | succ k =>
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
  simp_rw [hterm]
  rw [finsum_eq_single _ 0 (fun d hd ↦ ite_eq_right hd), ite_eq_left rfl]

private lemma subst_exp_mul_subst_exp_neg {R : Type*} [CommRing R] [Algebra ℚ R]
    {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp R).subst g * (PowerSeries.exp R).subst (-g) = 1 := by
  have hsg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have hneg : (PowerSeries.exp R).subst (-g) =
      (PowerSeries.evalNegHom (PowerSeries.exp R)).subst g := by
    have hr : PowerSeries.evalNegHom (PowerSeries.exp R) =
        (PowerSeries.exp R).subst (-PowerSeries.X : PowerSeries R) := by
      change PowerSeries.rescale (-1 : R) (PowerSeries.exp R) = _
      rw [PowerSeries.rescale_eq_subst, neg_one_smul]
    rw [hr, PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X'.neg hsg,
      ← PowerSeries.coe_substAlgHom hsg, map_neg, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hsg]
  rw [hneg, ← PowerSeries.subst_mul hsg, PowerSeries.exp_mul_exp_neg_eq_one,
    ← PowerSeries.coe_substAlgHom hsg, map_one]

private lemma eq_exp_subst_of_derivative_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {f g : PowerSeries R} (hd : d⁄dX f = f * d⁄dX g)
    (hf0 : PowerSeries.constantCoeff f = 1) (hg0 : PowerSeries.constantCoeff g = 0) :
    f = (PowerSeries.exp R).subst g := by
  have : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  have hg_neg : PowerSeries.constantCoeff (-g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, neg_zero]
  have hsng : PowerSeries.HasSubst (-g) := PowerSeries.HasSubst.of_constantCoeff_zero' hg_neg
  have hprod : f * (PowerSeries.exp R).subst (-g) = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [Derivation.leibniz, PowerSeries.derivative_subst hsng, PowerSeries.derivative_exp,
        hd, Derivation.map_neg, Derivation.map_one_eq_zero]
      simp only [smul_eq_mul]; ring
    · rw [map_mul, hf0, one_mul, constantCoeff_subst_of_zero hg_neg,
        PowerSeries.constantCoeff_exp, map_one]
  calc f = f * ((PowerSeries.exp R).subst (-g) * (PowerSeries.exp R).subst g) := by
        rw [mul_comm ((PowerSeries.exp R).subst (-g)), subst_exp_mul_subst_exp_neg hg0, mul_one]
    _ = (f * (PowerSeries.exp R).subst (-g)) * (PowerSeries.exp R).subst g := by ring
    _ = (PowerSeries.exp R).subst g := by rw [hprod, one_mul]

private lemma exp_subst_add {R : Type*} [CommRing R] [Algebra ℚ R] {a b : PowerSeries R}
    (ha : PowerSeries.constantCoeff a = 0) (hb : PowerSeries.constantCoeff b = 0) :
    (PowerSeries.exp R).subst (a + b) =
      (PowerSeries.exp R).subst a * (PowerSeries.exp R).subst b := by
  symm
  have hab : PowerSeries.constantCoeff (a + b) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ha, hb, add_zero]
  refine eq_exp_subst_of_derivative_eq ?_ ?_ hab
  · have hsa := PowerSeries.HasSubst.of_constantCoeff_zero' ha
    have hsb := PowerSeries.HasSubst.of_constantCoeff_zero' hb
    rw [Derivation.leibniz, PowerSeries.derivative_subst hsa, PowerSeries.derivative_subst hsb,
      PowerSeries.derivative_exp, Derivation.map_add]
    simp only [smul_eq_mul]; ring
  · rw [map_mul, constantCoeff_subst_of_zero ha, constantCoeff_subst_of_zero hb,
      PowerSeries.constantCoeff_exp, mul_one]

/-- Zero-extended finite cycle-count vector `(a_1, ..., a_n)` as a map `ℕ → ℕ`. -/
def extendCycleVec (n : ℕ) (a : Fin n → Fin (n + 1)) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ n then (a ⟨i - 1, by omega⟩ : ℕ) else 0

/-- Definitional unfolding of `extendCycleVec`. -/
theorem extendCycleVec_def (n : ℕ) (a : Fin n → Fin (n + 1)) (i : ℕ) :
    extendCycleVec n a i = if h : 1 ≤ i ∧ i ≤ n then (a ⟨i - 1, by omega⟩ : ℕ) else 0 :=
  rfl

/-- Evaluation of `extendCycleVec n a` at `j.1 + 1` for `j : Fin n`. -/
@[simp]
theorem extendCycleVec_apply {n : ℕ} (a : Fin n → Fin (n + 1)) (j : Fin n) :
    extendCycleVec n a (j.1 + 1) = (a j : ℕ) := by
  have hj := j.2
  rw [extendCycleVec_def, dite_eq_left ⟨by omega, by omega⟩]
  simp

private lemma extendCycleVec_inj (n : ℕ) : Function.Injective (extendCycleVec n) := by
  intro a b hab; ext j
  have h1 := congrFun hab (j.1 + 1)
  simpa using h1

private lemma sum_perm_eq_sum_cycleCounts (R : Type*) [CommRing R] (n : ℕ) (t : ℕ → R) :
    (∑ π : Equiv.Perm (Fin n), ∏ i ∈ Finset.Icc 1 n, t i ^ permCycleCount π i) =
      ∑ a : Fin n → Fin (n + 1),
        (permCountWithCycleCounts n (extendCycleVec n a) : R) *
          ∏ j : Fin n, t (j.1 + 1) ^ (a j : ℕ) := by
  classical
  let enc (π : Equiv.Perm (Fin n)) : Fin n → Fin (n + 1) := fun j ↦
    ⟨permCycleCount π (j.1 + 1), by
      have hj := j.2
      have hle : (j.1 + 1) * permCycleCount π (j.1 + 1) ≤ n :=
        (Finset.single_le_sum (f := fun i ↦ i * permCycleCount π i)
          (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans
          (sum_mul_permCycleCount_eq π).le
      nlinarith⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := enc)
    (t := (Finset.univ : Finset (Fin n → Fin (n + 1)))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfilt : Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ enc π = a) =
      Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦
        ∀ i ∈ Finset.Icc 1 n, permCycleCount π i = extendCycleVec n a i) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Fin.ext_iff, enc]
    constructor
    · intro h i hi; obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
      dsimp only [extendCycleVec]; rw [dite_eq_left ⟨hi1, hin⟩]
      simpa [Nat.sub_add_cancel hi1] using h ⟨i - 1, by omega⟩
    · intro h j
      have hj2 := j.2
      have hj := h (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      dsimp only [extendCycleVec] at hj
      rw [dite_eq_left ⟨by omega, by omega⟩] at hj
      simpa using hj
  have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ enc π = a),
      (∏ i ∈ Finset.Icc 1 n, t i ^ permCycleCount π i) = ∏ j : Fin n, t (j.1 + 1) ^ (a j : ℕ) := by
    intro π hπ
    have hπ' := (Finset.mem_filter.mp hπ).2
    rw [← prod_fin_eq_prod_Icc]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have := congrArg Fin.val (congrFun hπ' j)
    dsimp only [enc] at this; rw [this]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfilt,
    permCountWithCycleCounts_def]

/-- **Cycle index theorem, version 2**: coefficients of
`permCycleIndexSeries R t` expanded over cycle-count vectors `(a_1, ..., a_n)`. -/
theorem permCycleIndexSeries_eq_sum_counts (R : Type*) [CommRing R] [Algebra ℚ R] (t : ℕ → R) :
    permCycleIndexSeries R t =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n ! : ℚ)) *
        ∑ a : Fin n → Fin (n + 1),
          (permCountWithCycleCounts n (extendCycleVec n a) : R) *
            ∏ j : Fin n, t (j.1 + 1) ^ (a j : ℕ) := by
  ext n; rw [coeff_permCycleIndexSeries, PowerSeries.coeff_mk, sum_perm_eq_sum_cycleCounts]

private noncomputable def cycleCountSet (m : ℕ) : Finset (ℕ → ℕ) :=
  by
    classical
    exact (Finset.univ.filter fun a : Fin m → Fin (m + 1) ↦
      ∑ j : Fin m, (j.1 + 1) * (a j : ℕ) = m).image (extendCycleVec m)

private lemma mem_cycleCountSet_iff {m : ℕ} {a : ℕ → ℕ} :
    a ∈ cycleCountSet m ↔
      (∀ i ∉ Finset.Icc 1 m, a i = 0) ∧ ∑ i ∈ Finset.Icc 1 m, i * a i = m := by
  classical
  dsimp only [cycleCountSet]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hi
      dsimp only [extendCycleVec]; split_ifs with h <;> [omega; rfl]
    · calc ∑ i ∈ Finset.Icc 1 m, i * extendCycleVec m f i
        _ = ∑ j : Fin m, (j.1 + 1) * extendCycleVec m f (j.1 + 1) :=
            (sum_fin_eq_sum_Icc m (fun i ↦ i * extendCycleVec m f i)).symm
        _ = ∑ j : Fin m, (j.1 + 1) * (f j : ℕ) :=
            Finset.sum_congr rfl fun j _ ↦ by
              have := j.2; dsimp only [extendCycleVec]; rw [dite_eq_left ⟨by omega, by omega⟩]
              congr 2
        _ = m := (Finset.mem_filter.mp hf).2
  · rintro ⟨hsupp, hsum⟩
    have hle (j : Fin m) : a (j.1 + 1) < m + 1 := by
      have := j.2
      have h1 : (j.1 + 1) * a (j.1 + 1) ≤ m :=
        (Finset.single_le_sum (f := fun i ↦ i * a i)
          (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).trans hsum.le
      nlinarith
    refine ⟨fun j ↦ ⟨a (j.1 + 1), hle j⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · calc ∑ j : Fin m, (j.1 + 1) * a (j.1 + 1)
        _ = ∑ i ∈ Finset.Icc 1 m, i * a i := sum_fin_eq_sum_Icc m (fun i ↦ i * a i)
        _ = m := hsum
    · ext i; dsimp only [extendCycleVec]; split_ifs with hi
      · congr 1; exact Nat.sub_add_cancel hi.1
      · exact (hsupp i (by simpa [Finset.mem_Icc] using hi)).symm

private lemma sum_perm_eq_sum_cycleCountSet (R : Type*) [CommRing R] (n : ℕ) (t : ℕ → R) :
    (∑ π : Equiv.Perm (Fin n), ∏ i ∈ Finset.Icc 1 n, t i ^ permCycleCount π i) =
      ∑ a ∈ cycleCountSet n, (permCountWithCycleCounts n a : R) *
        ∏ i ∈ Finset.Icc 1 n, t i ^ a i := by
  classical
  rw [sum_perm_eq_sum_cycleCounts]
  have hzero : ∀ a : Fin n → Fin (n + 1),
      a ∉ Finset.univ.filter (fun a : Fin n → Fin (n + 1) ↦
        ∑ j : Fin n, (j.1 + 1) * (a j : ℕ) = n) →
      (permCountWithCycleCounts n (extendCycleVec n a) : R) *
        ∏ j : Fin n, t (j.1 + 1) ^ (a j : ℕ) = 0 := by
    intro a ha; rw [Finset.mem_filter, not_and] at ha
    have hne : ∑ i ∈ Finset.Icc 1 n, i * extendCycleVec n a i ≠ n := fun heq ↦ by
      apply ha (Finset.mem_univ _)
      calc ∑ j : Fin n, (j.1 + 1) * (a j : ℕ)
        _ = ∑ j : Fin n, (j.1 + 1) * extendCycleVec n a (j.1 + 1) :=
            Finset.sum_congr rfl fun j _ ↦ by
              have := j.2; dsimp only [extendCycleVec]; rw [dite_eq_left ⟨by omega, by omega⟩]
              congr 2
        _ = ∑ i ∈ Finset.Icc 1 n, i * extendCycleVec n a i :=
            sum_fin_eq_sum_Icc n (fun i ↦ i * extendCycleVec n a i)
        _ = n := heq
    rw [permCountWithCycleCounts_eq_zero_of_sum_ne hne, Nat.cast_zero, zero_mul]
  rw [← Finset.sum_filter_of_ne (fun a _ hnz ↦ by_contra fun hnmem ↦ hnz (hzero a hnmem)),
    cycleCountSet, Finset.sum_image (fun a _ b _ h ↦ extendCycleVec_inj n h)]
  refine Finset.sum_congr (by ext; simp) fun a _ ↦ ?_
  congr 1; rw [← prod_fin_eq_prod_Icc]
  exact Finset.prod_congr rfl fun j _ ↦ by
    have := j.2; dsimp only [extendCycleVec]; rw [dite_eq_left ⟨by omega, by omega⟩]
    congr 2

private lemma dec_mem_cycleCountSet {n k : ℕ} {a : ℕ → ℕ} (ha : a ∈ cycleCountSet (n + 1))
    (hk : k ∈ Finset.Icc 1 (n + 1)) (hak : 0 < a k) :
    (fun i ↦ if i = k then a k - 1 else a i) ∈ cycleCountSet (n + 1 - k) := by
  obtain ⟨hsupp, hsum⟩ := mem_cycleCountSet_iff.mp ha
  let dec (i : ℕ) : ℕ := if i = k then a k - 1 else a i
  have hsum_all : ∑ i ∈ Finset.Icc 1 (n + 1), i * dec i = n + 1 - k := by
    have h1 := (Finset.add_sum_erase (Finset.Icc 1 (n + 1)) (fun i ↦ i * dec i) hk).symm
    have h2 := (Finset.add_sum_erase (Finset.Icc 1 (n + 1)) (fun i ↦ i * a i) hk).symm
    have herase : ∑ j ∈ (Finset.Icc 1 (n + 1)).erase k, j * dec j =
        ∑ j ∈ (Finset.Icc 1 (n + 1)).erase k, j * a j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [dec, (Finset.mem_erase.mp hj).1]
    have hdec_k : k * dec k + k = k * a k := by
      simp only [dec, ↓reduceIte]
      calc k * (a k - 1) + k = k * (a k - 1 + 1) := by ring
        _ = k * a k := by rw [Nat.sub_add_cancel hak]
    omega
  have hsupp_dec : ∀ i ∉ Finset.Icc 1 (n + 1 - k), dec i = 0 := by
    intro i hi
    by_cases hi_big : n + 1 < i
    · have hai : a i = 0 := hsupp i (by simp only [Finset.mem_Icc]; omega)
      have hik : i ≠ k := by have := (Finset.mem_Icc.mp hk).2; omega
      simp [dec, hik, hai]
    · by_cases hi0 : i = 0
      · subst hi0; have hai : a 0 = 0 := hsupp 0 (by simp [Finset.mem_Icc])
        have hk0 : (0 : ℕ) ≠ k := by have := (Finset.mem_Icc.mp hk).1; omega
        simp [dec, hk0, hai]
      · have hi_mem : i ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hgt : n + 1 - k < i := by simp only [Finset.mem_Icc, not_and_or, not_le] at hi; omega
        have hle : i * dec i ≤ n + 1 - k :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi_mem).trans hsum_all.le
        by_contra hnz
        have : i ≤ i * dec i := Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero hnz)
        omega
  refine mem_cycleCountSet_iff.mpr ⟨hsupp_dec, ?_⟩
  have hsub : ∑ i ∈ Finset.Icc 1 (n + 1 - k), i * dec i = ∑ i ∈ Finset.Icc 1 (n + 1), i * dec i :=
    Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le (n + 1) k))
      (fun i _ hi ↦ by rw [hsupp_dec i hi, mul_zero])
  exact hsub.trans hsum_all

private lemma cycle_recurrence_nat (R : Type*) [CommRing R] (n : ℕ) (t : ℕ → R) :
    ((n + 1 : ℕ) : R) *
        (∑ π : Equiv.Perm (Fin (n + 1)), ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ permCycleCount π i) =
      ∑ k ∈ Finset.Icc 1 (n + 1), ((n + 1) * n.descFactorial (k - 1) : R) * t k *
        ∑ π : Equiv.Perm (Fin (n + 1 - k)),
          ∏ i ∈ Finset.Icc 1 (n + 1 - k), t i ^ permCycleCount π i := by
  classical
  simp_rw [sum_perm_eq_sum_cycleCountSet]
  have hlhs : ((n + 1 : ℕ) : R) * ∑ a ∈ cycleCountSet (n + 1),
        (permCountWithCycleCounts (n + 1) a : R) * ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ a i =
      ∑ a ∈ cycleCountSet (n + 1), ∑ k ∈ Finset.Icc 1 (n + 1),
        ((k * a k * permCountWithCycleCounts (n + 1) a : ℕ) : R) *
          ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ a i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨_, hsum⟩ := mem_cycleCountSet_iff.mp ha
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← Finset.sum_mul, hsum]; push_cast; ring
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n + 1 := (Finset.mem_Icc.mp hk).2
  have hfilt :
      (∑ a ∈ cycleCountSet (n + 1), ((k * a k * permCountWithCycleCounts (n + 1) a : ℕ) : R) *
          ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ a i) =
      ∑ a ∈ (cycleCountSet (n + 1)).filter (fun a : ℕ → ℕ ↦ 0 < a k),
        ((k * a k * permCountWithCycleCounts (n + 1) a : ℕ) : R) *
          ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ a i := by
    rw [← Finset.sum_filter_of_ne (p := fun a : ℕ → ℕ ↦ 0 < a k)]
    intro a _ hnz; by_contra hle; simp only [not_lt, Nat.le_zero] at hle; simp [hle] at hnz
  rw [hfilt, Finset.mul_sum]
  let dec (a : ℕ → ℕ) (i : ℕ) : ℕ := if i = k then a k - 1 else a i
  let inc (b : ℕ → ℕ) (i : ℕ) : ℕ := if i = k then b k + 1 else b i
  refine Finset.sum_bij (fun a _ ↦ dec a)
    (fun a ha ↦ dec_mem_cycleCountSet (Finset.mem_filter.mp ha).1 hk (Finset.mem_filter.mp ha).2)
    (fun a₁ ha₁ a₂ ha₂ h ↦ by
      have hak₁ := (Finset.mem_filter.mp ha₁).2
      have hak₂ := (Finset.mem_filter.mp ha₂).2
      ext i; have hi := congrFun h i; dsimp only [dec] at hi
      split_ifs at hi with hik
      · subst hik; omega
      · exact hi)
    (fun b hb ↦ by
      refine ⟨inc b, Finset.mem_filter.mpr ⟨mem_cycleCountSet_iff.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro i hi; obtain ⟨hsupp, _⟩ := mem_cycleCountSet_iff.mp hb
        have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
        simp [inc, hik, hsupp i (fun h ↦ hi (Finset.Icc_subset_Icc_right (Nat.sub_le _ _) h))]
      · obtain ⟨hsupp, hsum⟩ := mem_cycleCountSet_iff.mp hb
        have herase : ∑ i ∈ (Finset.Icc 1 (n + 1)).erase k, i * inc b i =
            ∑ i ∈ (Finset.Icc 1 (n + 1)).erase k, i * b i :=
          Finset.sum_congr rfl fun i hi ↦ by simp [inc, (Finset.mem_erase.mp hi).1]
        have hsub_sum : ∑ i ∈ Finset.Icc 1 (n + 1), i * b i = n + 1 - k :=
          (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le (n + 1) k))
            (fun i _ hi ↦ by rw [hsupp i hi, mul_zero])).symm.trans hsum
        calc ∑ i ∈ Finset.Icc 1 (n + 1), i * inc b i
          _ = k * inc b k + ∑ i ∈ (Finset.Icc 1 (n + 1)).erase k, i * inc b i :=
              (Finset.add_sum_erase (Finset.Icc 1 (n + 1)) (fun i ↦ i * inc b i) hk).symm
          _ = k * b k + k + ∑ i ∈ (Finset.Icc 1 (n + 1)).erase k, i * b i := by
              rw [herase]; simp [inc, mul_add]
          _ = (k * b k + ∑ i ∈ (Finset.Icc 1 (n + 1)).erase k, i * b i) + k := by ring
          _ = (∑ i ∈ Finset.Icc 1 (n + 1), i * b i) + k := by
              rw [Finset.add_sum_erase (Finset.Icc 1 (n + 1)) (fun i ↦ i * b i) hk]
          _ = (n + 1 - k) + k := by rw [hsub_sum]
          _ = n + 1 := Nat.sub_add_cancel hkn
      · simp [inc]
      · ext i; by_cases hik : i = k <;> simp [dec, inc, hik])
    (fun a ha ↦ by
      obtain ⟨ha_set, hak⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, hsum⟩ := mem_cycleCountSet_iff.mp ha_set
      obtain ⟨hsupp_dec, hsum_dec⟩ := mem_cycleCountSet_iff.mp (dec_mem_cycleCountSet ha_set hk hak)
      have hprod_t : ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ a i =
          t k * ∏ i ∈ Finset.Icc 1 (n + 1 - k), t i ^ dec a i := by
        have hsub_t : ∏ i ∈ Finset.Icc 1 (n + 1 - k), t i ^ dec a i =
            ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ dec a i :=
          Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.sub_le (n + 1) k))
            (fun i _ hi ↦ by dsimp only [dec]; rw [hsupp_dec i hi, pow_zero])
        have herase_t : ∏ i ∈ (Finset.Icc 1 (n + 1)).erase k, t i ^ dec a i =
            ∏ i ∈ (Finset.Icc 1 (n + 1)).erase k, t i ^ a i :=
          Finset.prod_congr rfl fun i hi ↦ by
            dsimp only [dec]; rw [ite_eq_right (Finset.mem_erase.mp hi).1]
        rw [hsub_t, ← Finset.mul_prod_erase _ (fun i ↦ t i ^ dec a i) hk,
          ← Finset.mul_prod_erase _ (fun i ↦ t i ^ a i) hk, herase_t,
          show dec a k = a k - 1 by simp [dec], ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hak]
      have hnat_eq : k * a k * permCountWithCycleCounts (n + 1) a =
          (n + 1) * n.descFactorial (k - 1) * permCountWithCycleCounts (n + 1 - k) (dec a) := by
        let D : ℕ := ∏ i ∈ Finset.Icc 1 (n + 1), i ^ dec a i * (dec a i)!
        have hD_pos : 0 < D := Finset.prod_pos fun i hi ↦
          Nat.mul_pos (Nat.pow_pos (Finset.mem_Icc.mp hi).1) (Nat.factorial_pos _)
        have hDa : ∏ i ∈ Finset.Icc 1 (n + 1), i ^ a i * (a i)! = k * a k * D := by
          dsimp only [D]
          have herase_d : ∏ i ∈ (Finset.Icc 1 (n + 1)).erase k, i ^ dec a i * (dec a i)! =
              ∏ i ∈ (Finset.Icc 1 (n + 1)).erase k, i ^ a i * (a i)! :=
            Finset.prod_congr rfl fun i hi ↦ by
              dsimp only [dec]; rw [ite_eq_right (Finset.mem_erase.mp hi).1]
          rw [← Finset.mul_prod_erase _ _ hk, ← Finset.mul_prod_erase _ _ hk, herase_d,
            show dec a k = a k - 1 by simp [dec]]
          have hpow : k ^ a k = k * k ^ (a k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hak, pow_succ']
          calc k ^ a k * (a k)! * ∏ x ∈ (Finset.Icc 1 (n + 1)).erase k, x ^ a x * (a x)!
            _ = (k * k ^ (a k - 1)) * (a k * (a k - 1)!) *
                  ∏ x ∈ (Finset.Icc 1 (n + 1)).erase k, x ^ a x * (a x)! := by
                rw [hpow, Nat.mul_factorial_pred hak.ne']
            _ = k * a k * (k ^ (a k - 1) * (a k - 1)! *
                  ∏ x ∈ (Finset.Icc 1 (n + 1)).erase k, x ^ a x * (a x)!) := by ring
        have hDb : ∏ i ∈ Finset.Icc 1 (n + 1 - k), i ^ dec a i * (dec a i)! = D :=
          Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.sub_le (n + 1) k))
            (fun i _ hi ↦ by
              dsimp only [dec]; rw [hsupp_dec i hi, pow_zero, Nat.factorial_zero, mul_one])
        have hfac_n : (n + 1)! = (n + 1) * n.descFactorial (k - 1) * (n + 1 - k)! := by
          have hch := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ n)
          rw [mul_comm (n.choose (k - 1)), ← Nat.descFactorial_eq_factorial_mul_choose,
            show n - (k - 1) = n + 1 - k by omega] at hch
          rw [Nat.factorial_succ, ← hch, mul_assoc]
        refine Nat.eq_of_mul_eq_mul_right hD_pos ?_
        calc k * a k * permCountWithCycleCounts (n + 1) a * D
          _ = permCountWithCycleCounts (n + 1) a * (k * a k * D) := by ring
          _ = (n + 1)! := by rw [← hDa, permCountWithCycleCounts_mul_eq_factorial hsum]
          _ = (n + 1) * n.descFactorial (k - 1) *
                (permCountWithCycleCounts (n + 1 - k) (dec a) * D) := by
              rw [← hDb, permCountWithCycleCounts_mul_eq_factorial hsum_dec, hfac_n]
          _ = (n + 1) * n.descFactorial (k - 1) *
                permCountWithCycleCounts (n + 1 - k) (dec a) * D := by ring
      have hnat_r : ((k * a k * permCountWithCycleCounts (n + 1) a : ℕ) : R) =
          (((n + 1) * n.descFactorial (k - 1) * permCountWithCycleCounts (n + 1 - k) (dec a) :
            ℕ) : R) := congrArg Nat.cast hnat_eq
      rw [hprod_t, hnat_r]; push_cast; ring)

/-- **Cycle index theorem**: over any commutative $\mathbb{Q}$-algebra `R`,
$\sum_{n \ge 0} \sum_{\pi \in \mathscr{S}_n} \prod_{i=1}^n t_i^{c_i(\pi)} \frac{x^n}{n!}
= \exp\left(\sum_{n \ge 1} \frac{t_n x^n}{n}\right)$. -/
theorem permCycleIndexSeries_eq_exp_subst (R : Type*) [CommRing R] [Algebra ℚ R] (t : ℕ → R) :
    permCycleIndexSeries R t =
      (PowerSeries.exp R).subst
        (PowerSeries.mk fun n ↦ if 1 ≤ n then algebraMap ℚ R (1 / (n : ℚ)) * t n else 0) := by
  let g : PowerSeries R :=
    PowerSeries.mk fun n ↦ if 1 ≤ n then algebraMap ℚ R (1 / (n : ℚ)) * t n else 0
  refine eq_exp_subst_of_derivative_eq ?_ ?_ ?_
  · ext n
    rw [PowerSeries.coeff_derivative, coeff_permCycleIndexSeries, PowerSeries.coeff_mul]
    have hlhs : algebraMap ℚ R (1 / ((n + 1)! : ℚ)) *
          (∑ π : Equiv.Perm (Fin (n + 1)), ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ permCycleCount π i) *
          ((n : R) + 1) =
        algebraMap ℚ R (1 / ((n + 1)! : ℚ)) *
          (((n + 1 : ℕ) : R) *
            ∑ π : Equiv.Perm (Fin (n + 1)),
              ∏ i ∈ Finset.Icc 1 (n + 1), t i ^ permCycleCount π i) := by
      push_cast; ring
    rw [hlhs, cycle_recurrence_nat, Finset.mul_sum]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (permCycleIndexSeries R t) *
        PowerSeries.coeff j (d⁄dX g))]
    have hsum_eq : ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (permCycleIndexSeries R t) * PowerSeries.coeff (n - k) (d⁄dX g) =
        ∑ k ∈ Finset.Icc 1 (n + 1),
          PowerSeries.coeff (n + 1 - k) (permCycleIndexSeries R t) *
            PowerSeries.coeff (k - 1) (d⁄dX g) :=
      Finset.sum_bij (fun m _ ↦ n + 1 - m)
        (fun m hm ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega, by omega⟩)
        (fun m₁ hm₁ m₂ hm₂ h ↦ by
          have := Finset.mem_range.mp hm₁; have := Finset.mem_range.mp hm₂; omega)
        (fun k hk ↦ ⟨n + 1 - k, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun m hm ↦ by
          have hm' := Finset.mem_range.mp hm
          have hsub1 : n - m = n + 1 - m - 1 := by omega
          have hsub2 : n + 1 - (n + 1 - m) = m := by omega
          rw [hsub1, hsub2])
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [coeff_permCycleIndexSeries, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
      show k - 1 + 1 = k by omega, ite_eq_left hk1]
    have hrat_k : algebraMap ℚ R (1 / (k : ℚ)) * t k * (k : R) = t k := by
      have hk0 : (k : ℚ) ≠ 0 := by positivity
      calc algebraMap ℚ R (1 / (k : ℚ)) * t k * (k : R)
        _ = (algebraMap ℚ R (1 / (k : ℚ)) * algebraMap ℚ R (k : ℚ)) * t k := by
            rw [map_natCast]; ring
        _ = algebraMap ℚ R (1 / (k : ℚ) * (k : ℚ)) * t k := by rw [← map_mul]
        _ = t k := by rw [one_div_mul_cancel hk0, map_one, one_mul]
    have hk_cast : ((k - 1 : ℕ) : R) + 1 = (k : R) := by
      rw [← Nat.cast_one (R := R), ← Nat.cast_add, Nat.sub_add_cancel hk1]
    rw [hk_cast, hrat_k]
    have hrat_fac : algebraMap ℚ R (1 / ((n + 1)! : ℚ)) *
          ((n + 1) * n.descFactorial (k - 1) : R) =
        algebraMap ℚ R (1 / ((n + 1 - k)! : ℚ)) := by
      have hfac : ((n + 1)! : ℚ) =
          (((n + 1) * n.descFactorial (k - 1) : ℕ) : ℚ) * ((n + 1 - k)! : ℚ) := by
        exact_mod_cast (by
          rw [Nat.factorial_succ, Nat.mul_assoc,
            ← Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ n),
            mul_comm (n.choose (k - 1)), ← Nat.descFactorial_eq_factorial_mul_choose,
            show n - (k - 1) = n + 1 - k by omega])
      have hne : (((n + 1) * n.descFactorial (k - 1) : ℕ) : ℚ) ≠ 0 := by
        have := Nat.descFactorial_pos.mpr (by omega : k - 1 ≤ n); positivity
      have hcast : (((n + 1) * n.descFactorial (k - 1) : R)) =
          algebraMap ℚ R (((n + 1) * n.descFactorial (k - 1) : ℕ) : ℚ) := by
        rw [map_natCast]; push_cast; ring
      rw [hcast, ← map_mul]; congr 1; rw [hfac]; field_simp
    calc algebraMap ℚ R (1 / ((n + 1)! : ℚ)) *
          (((n + 1) * n.descFactorial (k - 1) : R) * t k *
            ∑ π : Equiv.Perm (Fin (n + 1 - k)),
              ∏ i ∈ Finset.Icc 1 (n + 1 - k), t i ^ permCycleCount π i)
      _ = (algebraMap ℚ R (1 / ((n + 1)! : ℚ)) * ((n + 1) * n.descFactorial (k - 1) : R)) *
            (∑ π : Equiv.Perm (Fin (n + 1 - k)),
              ∏ i ∈ Finset.Icc 1 (n + 1 - k), t i ^ permCycleCount π i) * t k := by ring
      _ = _ := by rw [hrat_fac]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_permCycleIndexSeries]; simp
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp

/-- Specialization of `permCycleIndexSeries` at $t_i \equiv 1$ equals $\sum_{n \ge 0} x^n$. -/
theorem permCycleIndexSeries_const_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    permCycleIndexSeries R (fun _ ↦ 1) = PowerSeries.mk (fun _ ↦ (1 : R)) := by
  ext n; rw [coeff_permCycleIndexSeries, PowerSeries.coeff_mk]
  have hsum : (∑ π : Equiv.Perm (Fin n), ∏ i ∈ Finset.Icc 1 n, (1 : R) ^ permCycleCount π i) =
      (n ! : R) := by simp [Fintype.card_perm]
  have hne : (n ! : ℚ) ≠ 0 := by positivity
  rw [hsum, ← map_natCast (algebraMap ℚ R), ← map_mul, one_div_mul_cancel hne, map_one]

private noncomputable def expTermSeries {k : ℕ} (j : Fin k) :
    PowerSeries (MvPolynomial (Fin k) ℚ) :=
  (PowerSeries.exp (MvPolynomial (Fin k) ℚ)).subst
    (PowerSeries.C (algebraMap ℚ (MvPolynomial (Fin k) ℚ) (1 / ((j.1 + 1 : ℕ) : ℚ)) *
      MvPolynomial.X j) * PowerSeries.X ^ (j.1 + 1))

private lemma coeff_expTermSeries {k : ℕ} (a : Fin k) (m : ℕ) :
    PowerSeries.coeff m (expTermSeries a) =
      if a.1 + 1 ∣ m then
        MvPolynomial.monomial (Finsupp.single a (m / (a.1 + 1)))
          (1 / (((m / (a.1 + 1))! : ℕ) : ℚ) * (1 / ((a.1 + 1 : ℕ) : ℚ)) ^ (m / (a.1 + 1)))
      else 0 := by
  let A := MvPolynomial (Fin k) ℚ
  let u : A := algebraMap ℚ A (1 / ((a.1 + 1 : ℕ) : ℚ)) * MvPolynomial.X a
  let b : PowerSeries A := PowerSeries.C u * PowerSeries.X ^ (a.1 + 1)
  have hb : PowerSeries.HasSubst b := (PowerSeries.HasSubst.X_pow (Nat.succ_ne_zero a.1)).mul_right
  rw [expTermSeries, PowerSeries.coeff_subst' hb]
  have hterm (d : ℕ) : PowerSeries.coeff d (PowerSeries.exp A) • PowerSeries.coeff m (b ^ d) =
      if m = (a.1 + 1) * d then
        MvPolynomial.monomial (Finsupp.single a d)
          (1 / (d ! : ℚ) * (1 / ((a.1 + 1 : ℕ) : ℚ)) ^ d)
      else 0 := by
    have hb_pow : b ^ d = PowerSeries.C (u ^ d) * PowerSeries.X ^ ((a.1 + 1) * d) := by
      dsimp only [b]; rw [mul_pow, ← map_pow, ← pow_mul]
    rw [hb_pow, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_exp]
    split_ifs with hm
    · rw [smul_eq_mul, MvPolynomial.algebraMap_eq,
        show u = MvPolynomial.C (1 / ((a.1 + 1 : ℕ) : ℚ)) * MvPolynomial.X a from rfl,
        mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add, mul_one]
    · exact smul_zero _
  rw [finsum_congr hterm]
  split_ifs with hdvd
  · rw [finsum_eq_single _ (m / (a.1 + 1))]
    · rw [ite_eq_left (Nat.mul_div_cancel' hdvd).symm]
    · intro d hd; rw [ite_eq_right]; intro heq; apply hd
      rw [heq, Nat.mul_div_cancel_left d (Nat.succ_pos a.1)]
  · exact finsum_eq_zero_of_forall_eq_zero fun d ↦ ite_eq_right fun heq ↦ hdvd ⟨d, heq⟩

private lemma mvCoeff_coeff_prod_exp {k : ℕ} (P : PowerSeries ℚ) (s : Finset (Fin k))
    (n : ℕ) (r : Fin k →₀ ℕ) :
    AddMonoidAlgebra.coeff (PowerSeries.coeff n
        (PowerSeries.map (algebraMap ℚ (MvPolynomial (Fin k) ℚ)) P *
          ∏ j ∈ s, expTermSeries j)) r =
      if (∀ j ∉ s, r j = 0) ∧ ∑ j ∈ s, (j.1 + 1) * r j ≤ n then
        PowerSeries.coeff (n - ∑ j ∈ s, (j.1 + 1) * r j) P *
          ∏ j ∈ s, (1 / (((r j)! : ℕ) : ℚ)) * (1 / ((j.1 + 1 : ℕ) : ℚ)) ^ (r j)
      else 0 := by
  classical
  induction s using Finset.induction_on generalizing n r with
  | empty =>
    simp only [Finset.prod_empty, mul_one, Finset.notMem_empty, not_false_eq_true, forall_const,
      Finset.sum_empty, Nat.zero_le, and_true, tsub_zero]
    have h0 : PowerSeries.coeff n (PowerSeries.map (algebraMap ℚ (MvPolynomial (Fin k) ℚ)) P) =
        MvPolynomial.C (PowerSeries.coeff n P) := by
      rw [PowerSeries.coeff_map, MvPolynomial.algebraMap_eq]
    rw [h0, MvPolynomial.coeff_C]
    by_cases hr : ∀ j : Fin k, r j = 0
    · have h0r : (0 : Fin k →₀ ℕ) = r := eq_comm.mpr (Finsupp.ext hr)
      rw [ite_eq_left h0r, ite_eq_left hr]
    · have h0r : ¬ ((0 : Fin k →₀ ℕ) = r) := fun h ↦ hr fun j ↦ by rw [← h]; rfl
      rw [ite_eq_right h0r, ite_eq_right hr]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_comm (expTermSeries a), ← mul_assoc, PowerSeries.coeff_mul,
      MvPolynomial.coeff_sum]
    conv_lhs => arg 2; ext p; rw [coeff_expTermSeries a]
    let d₀ : ℕ := r a; let m₂₀ : ℕ := (a.1 + 1) * d₀
    let Qs := PowerSeries.map (algebraMap ℚ (MvPolynomial (Fin k) ℚ)) P * ∏ j ∈ s, expTermSeries j
    have huniq : ∀ p ∈ Finset.antidiagonal n, AddMonoidAlgebra.coeff (PowerSeries.coeff p.1 Qs *
          if a.1 + 1 ∣ p.2 then
            MvPolynomial.monomial (Finsupp.single a (p.2 / (a.1 + 1)))
              (1 / (((p.2 / (a.1 + 1))! : ℕ) : ℚ) * (1 / ((a.1 + 1 : ℕ) : ℚ)) ^ (p.2 / (a.1 + 1)))
          else 0) r ≠ 0 → p = (n - m₂₀, m₂₀) := by
      rintro ⟨m₁, m₂⟩ hm hnz; rw [Finset.mem_antidiagonal] at hm
      by_cases hdvd : a.1 + 1 ∣ m₂
      · rw [ite_eq_left hdvd, MvPolynomial.coeff_mul_monomial'] at hnz
        split_ifs at hnz with hle
        · rw [ih m₁ (r - Finsupp.single a (m₂ / (a.1 + 1)))] at hnz
          split_ifs at hnz with hcond
          · have hra : (r - Finsupp.single a (m₂ / (a.1 + 1))) a = 0 := hcond.1 a ha
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hra
            have hle_a : m₂ / (a.1 + 1) ≤ r a := by simpa using hle a
            have hm2_eq : m₂ = m₂₀ := by
              rw [← Nat.mul_div_cancel' hdvd, show m₂ / (a.1 + 1) = d₀ by omega]
            ext <;> dsimp only <;> omega
          · simp at hnz
        · simp at hnz
      · simp [hdvd] at hnz
    by_cases hm₂ : m₂₀ ≤ n
    · have hmem : (n - m₂₀, m₂₀) ∈ Finset.antidiagonal n :=
        Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hm₂)
      rw [Finset.sum_eq_single (n - m₂₀, m₂₀)
        (fun p hp hne ↦ by_contra fun hnz ↦ hne (huniq p hp hnz))
        (fun h ↦ absurd hmem h)]
      have hle_single : Finsupp.single a d₀ ≤ r := fun j ↦ by by_cases hj : j = a <;> simp [hj, d₀]
      rw [ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left d₀ (Nat.succ_pos a.1),
        MvPolynomial.coeff_mul_monomial', ite_eq_left hle_single,
        ih (n - m₂₀) (r - Finsupp.single a d₀)]
      have hsum_eq : ∑ j ∈ s, (j.1 + 1) * (r - Finsupp.single a d₀) j = ∑ j ∈ s, (j.1 + 1) * r j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [show j ≠ a from fun h ↦ ha (h ▸ hj)]
      have hsupp_iff : (∀ j ∉ s, (r - Finsupp.single a d₀) j = 0) ↔ ∀ j ∉ insert a s, r j = 0 :=
        ⟨fun h j hj ↦ by rw [Finset.mem_insert, not_or] at hj; simpa [hj.1] using h j hj.2,
         fun h j hj ↦ by
           by_cases hja : j = a
           · simp [hja, d₀]
           · simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply,
               ite_eq_right (Ne.symm hja), tsub_zero]
             exact h j (by simp [hja, hj])⟩
      have hcond_iff :
          ((∀ j ∉ s, (r - Finsupp.single a d₀) j = 0) ∧
            ∑ j ∈ s, (j.1 + 1) * (r - Finsupp.single a d₀) j ≤ n - m₂₀) ↔
          ((∀ j ∉ insert a s, r j = 0) ∧ ∑ j ∈ insert a s, (j.1 + 1) * r j ≤ n) := by
        rw [hsum_eq, hsupp_iff, Finset.sum_insert ha]
        have hm₂₀ : m₂₀ = (a.1 + 1) * r a := rfl
        rw [hm₂₀]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      by_cases hcond : (∀ j ∉ insert a s, r j = 0) ∧ ∑ j ∈ insert a s, (j.1 + 1) * r j ≤ n
      · have hprod_t :
            (∏ j ∈ s, (1 / (((r - Finsupp.single a d₀) j)! : ℕ) : ℚ) *
              (1 / ((j.1 + 1 : ℕ) : ℚ)) ^ ((r - Finsupp.single a d₀) j)) =
            ∏ j ∈ s, (1 / (((r j)! : ℕ) : ℚ)) * (1 / ((j.1 + 1 : ℕ) : ℚ)) ^ (r j) :=
          Finset.prod_congr rfl fun j hj ↦ by
            have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply,
              ite_eq_right (Ne.symm hja), tsub_zero]
        rw [ite_eq_left (hcond_iff.mpr hcond), ite_eq_left hcond, hsum_eq, Finset.sum_insert ha,
          Finset.prod_insert ha, hprod_t]
        dsimp only [m₂₀, d₀]
        rw [show n - (a.1 + 1) * r a - ∑ j ∈ s, (j.1 + 1) * r j =
            n - ((a.1 + 1) * r a + ∑ j ∈ s, (j.1 + 1) * r j) by omega]; ring
      · rw [ite_eq_right (mt hcond_iff.mp hcond), ite_eq_right hcond, zero_mul]
    · rw [Finset.sum_eq_zero (fun p hp ↦ by_contra fun hnz ↦ by
          have := huniq p hp hnz; rw [this, Finset.mem_antidiagonal] at hp
          exact hm₂ (hp ▸ le_add_self)),
        ite_eq_right]
      rintro ⟨_, hle⟩
      exact hm₂
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_insert_self a s)).trans hle)

private lemma permCycleIndexSeries_mvpoly_coeff {k : ℕ} (c : Fin k → ℚ) (n : ℕ) (r : Fin k → ℕ) :
    let A := MvPolynomial (Fin k) ℚ
    let t : ℕ → A := fun i ↦
      if h : 1 ≤ i ∧ i ≤ k then
        MvPolynomial.C (c ⟨i - 1, by omega⟩) + MvPolynomial.X ⟨i - 1, by omega⟩
      else 1
    let P : PowerSeries ℚ := permCycleIndexSeries ℚ fun i ↦
      if h : 1 ≤ i ∧ i ≤ k then c ⟨i - 1, by omega⟩ else 1
    AddMonoidAlgebra.coeff
        (PowerSeries.coeff n (permCycleIndexSeries A t)) (Finsupp.equivFunOnFinite.symm r) =
      if ∑ j : Fin k, (j.1 + 1) * r j ≤ n then
        PowerSeries.coeff (n - ∑ j : Fin k, (j.1 + 1) * r j) P *
          ∏ j : Fin k, (1 / ((r j)! : ℚ)) * (1 / ((j.1 + 1 : ℕ) : ℚ)) ^ (r j)
      else 0 := by
  intro A t P
  let g₀ : PowerSeries A := PowerSeries.mk fun m ↦
    if 1 ≤ m then algebraMap ℚ A (1 / (m : ℚ)) *
      (if h : 1 ≤ m ∧ m ≤ k then MvPolynomial.C (c ⟨m - 1, by omega⟩) else 1) else 0
  let g₁ : PowerSeries A := ∑ j : Fin k,
    PowerSeries.C (algebraMap ℚ A (1 / ((j.1 + 1 : ℕ) : ℚ)) * MvPolynomial.X j) *
      PowerSeries.X ^ (j.1 + 1)
  have hg_split :
      (PowerSeries.mk fun m ↦ if 1 ≤ m then algebraMap ℚ A (1 / (m : ℚ)) * t m else 0) =
      g₀ + g₁ := by
    ext m; rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sum]
    have hg₁ : ∑ j : Fin k, PowerSeries.coeff m
          (PowerSeries.C (algebraMap ℚ A (1 / ((j.1 + 1 : ℕ) : ℚ)) * MvPolynomial.X j) *
            PowerSeries.X ^ (j.1 + 1)) =
        if h : 1 ≤ m ∧ m ≤ k then
          algebraMap ℚ A (1 / (m : ℚ)) * MvPolynomial.X ⟨m - 1, by omega⟩ else 0 := by
      simp_rw [PowerSeries.coeff_C_mul_X_pow]
      split_ifs with hm
      · rcases hm with ⟨hm1, hmk⟩
        have hlt : m - 1 < k := by omega
        rw [Finset.sum_eq_single (⟨m - 1, hlt⟩ : Fin k)]
        · dsimp only
          rw [ite_eq_left (by omega), show m - 1 + 1 = m by omega]
        · intro j _ hj; rw [ite_eq_right]; intro hmj; apply hj; ext
          have := j.2; change j.1 = m - 1; omega
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
    rw [hg₁]; split_ifs with hm1 hm2
    · dsimp only [t]; rw [dite_eq_left hm2, mul_add]
    · dsimp only [t]; rw [dite_eq_right hm2, add_zero]
    · omega
    · simp
  have hg₀_const : PowerSeries.constantCoeff g₀ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  have hg₁_const : PowerSeries.constantCoeff g₁ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (Nat.succ_ne_zero j.1).symm]
  have hexp_sum : (PowerSeries.exp A).subst g₁ = ∏ j : Fin k, expTermSeries j := by
    have hprod : ∀ s : Finset (Fin k),
        (PowerSeries.exp A).subst (∑ j ∈ s,
          PowerSeries.C (algebraMap ℚ A (1 / ((j.1 + 1 : ℕ) : ℚ)) * MvPolynomial.X j) *
            PowerSeries.X ^ (j.1 + 1)) = ∏ j ∈ s, expTermSeries j := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, Finset.prod_empty, PowerSeries.subst_zero_eq_C_constantCoeff,
          PowerSeries.constantCoeff_exp, map_one]
      | @insert a s ha ih =>
        have ha0 : PowerSeries.constantCoeff (PowerSeries.C (algebraMap ℚ A
            (1 / ((a.1 + 1 : ℕ) : ℚ)) * MvPolynomial.X a) * PowerSeries.X ^ (a.1 + 1)) = 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul_X_pow,
            ite_eq_right (Nat.succ_ne_zero a.1).symm]
        have hs0 : PowerSeries.constantCoeff (∑ j ∈ s, PowerSeries.C (algebraMap ℚ A
            (1 / ((j.1 + 1 : ℕ) : ℚ)) * MvPolynomial.X j) * PowerSeries.X ^ (j.1 + 1)) = 0 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
          exact Finset.sum_eq_zero fun j _ ↦ by
            rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (Nat.succ_ne_zero j.1).symm]
        rw [Finset.sum_insert ha, exp_subst_add ha0 hs0, ih, Finset.prod_insert ha]; rfl
    exact hprod Finset.univ
  have hP_map : PowerSeries.map (algebraMap ℚ A) P = (PowerSeries.exp A).subst g₀ := by
    have hrhs : PowerSeries.map (algebraMap ℚ A) P = permCycleIndexSeries A fun i ↦
        if h : 1 ≤ i ∧ i ≤ k then MvPolynomial.C (c ⟨i - 1, by omega⟩) else 1 := by
      refine PowerSeries.ext fun m ↦ ?_
      rw [PowerSeries.coeff_map, coeff_permCycleIndexSeries, coeff_permCycleIndexSeries,
        map_mul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow]; split_ifs <;> [rfl; simp]
    rw [hrhs, permCycleIndexSeries_eq_exp_subst]
  rw [permCycleIndexSeries_eq_exp_subst, hg_split, exp_subst_add hg₀_const hg₁_const, ← hP_map,
    hexp_sum]
  have hmv := mvCoeff_coeff_prod_exp P Finset.univ n (Finsupp.equivFunOnFinite.symm r)
  convert hmv using 2
  · simp
  · rfl

private lemma permCycleIndexSeries_lhs_eq (R : Type*) [CommRing R] (k n : ℕ) (f : Fin k → R) :
    let t : ℕ → R := fun i ↦ if h : 1 ≤ i ∧ i ≤ k then f ⟨i - 1, by omega⟩ else 1
    (∑ π : Equiv.Perm (Fin n), ∏ i ∈ Finset.Icc 1 n, t i ^ permCycleCount π i) =
      ∑ π : Equiv.Perm (Fin n), ∏ j : Fin k, f j ^ permCycleCount π (j.1 + 1) := by
  intro t; refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hl : ∏ i ∈ Finset.Icc 1 n, t i ^ permCycleCount π i =
      ∏ i ∈ Finset.Icc 1 (min n k), (if h : 1 ≤ i ∧ i ≤ k then f ⟨i - 1, by omega⟩ else 1) ^
        permCycleCount π i :=
    (Finset.prod_subset (Finset.Icc_subset_Icc_right (min_le_left n k)) fun i hi1 hi2 ↦ by
      have hi1' := Finset.mem_Icc.mp hi1
      have hik : k < i := by simp only [Finset.mem_Icc, not_and_or, not_le] at hi2; omega
      dsimp only [t]; rw [dite_eq_right (by omega), one_pow]).symm
  have hr : ∏ j : Fin k, f j ^ permCycleCount π (j.1 + 1) =
      ∏ i ∈ Finset.Icc 1 (min n k), (if h : 1 ≤ i ∧ i ≤ k then f ⟨i - 1, by omega⟩ else 1) ^
        permCycleCount π i := by
    have hr1 : ∏ j : Fin k, f j ^ permCycleCount π (j.1 + 1) =
        ∏ i ∈ Finset.Icc 1 k, (if h : 1 ≤ i ∧ i ≤ k then f ⟨i - 1, by omega⟩ else 1) ^
          permCycleCount π i :=
      Finset.prod_bij (fun (j : Fin k) _ ↦ j.1 + 1)
        (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _, by
          have := Finset.mem_Icc.mp hi; dsimp; omega⟩)
        (fun j _ ↦ by
          rw [dite_eq_left ⟨by omega, by omega⟩]
          congr 2)
    rw [hr1]
    exact (Finset.prod_subset (Finset.Icc_subset_Icc_right (min_le_right n k)) fun i hi1 hi2 ↦ by
      have hi1' := Finset.mem_Icc.mp hi1
      have hin : n < i := by simp only [Finset.mem_Icc, not_and_or, not_le] at hi2; omega
      rw [permCycleCount_eq_zero_of_gt π hin, pow_zero]).symm
  exact hl.trans hr.symm

private lemma mvCoeff_prod_one_add_X_pow {k : ℕ} (m : Fin k → ℕ) (s : Finset (Fin k))
    (r : Fin k →₀ ℕ) :
    AddMonoidAlgebra.coeff (∏ j ∈ s, (1 + MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ m j) r =
      if ∀ j ∉ s, r j = 0 then ∏ j ∈ s, ((m j).choose (r j) : ℚ) else 0 := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, not_false_eq_true, forall_const]
    change AddMonoidAlgebra.coeff (1 : MvPolynomial (Fin k) ℚ) r = _
    rw [MvPolynomial.coeff_one]
    by_cases hr : ∀ j : Fin k, r j = 0
    · have h0r : (0 : Fin k →₀ ℕ) = r := eq_comm.mpr (Finsupp.ext hr)
      rw [ite_eq_left h0r, ite_eq_left hr]
    · have h0r : ¬ ((0 : Fin k →₀ ℕ) = r) := fun h ↦ hr fun j ↦ by rw [← h]; rfl
      rw [ite_eq_right h0r, ite_eq_right hr]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, add_comm (1 : MvPolynomial (Fin k) ℚ), add_pow, Finset.sum_mul,
      MvPolynomial.coeff_sum]
    have hterm (d : ℕ) : AddMonoidAlgebra.coeff
          ((MvPolynomial.X a : MvPolynomial (Fin k) ℚ) ^ d * 1 ^ (m a - d) *
            ((m a).choose d : MvPolynomial (Fin k) ℚ) *
            ∏ j ∈ s, (1 + MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ m j) r =
        if d = r a then ((m a).choose (r a) : ℚ) *
            (if ∀ j ∉ insert a s, r j = 0 then ∏ j ∈ s, ((m j).choose (r j) : ℚ) else 0)
        else 0 := by
      rw [one_pow, mul_one, ← MvPolynomial.C_eq_natCast, MvPolynomial.X_pow_eq_monomial,
        mul_comm (MvPolynomial.monomial _ _), MvPolynomial.C_mul_monomial, mul_one,
        mul_comm (MvPolynomial.monomial _ _), MvPolynomial.coeff_mul_monomial']
      by_cases hle : Finsupp.single a d ≤ r
      · rw [ite_eq_left hle, ih (r - Finsupp.single a d)]
        by_cases hd : d = r a
        · subst hd; rw [ite_eq_left rfl]
          have hsupp :
              (∀ j ∉ s, (r - Finsupp.single a (r a)) j = 0) ↔ ∀ j ∉ insert a s, r j = 0 :=
            ⟨fun h j hj ↦ by rw [Finset.mem_insert, not_or] at hj; simpa [hj.1] using h j hj.2,
             fun h j hj ↦ by
               by_cases hja : j = a
               · simp [hja]
               · simp only [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hja),
                   tsub_zero]
                 exact h j (by simp [hja, hj])⟩
          have hprod : ∏ j ∈ s, ((m j).choose ((r - Finsupp.single a (r a)) j) : ℚ) =
              ∏ j ∈ s, ((m j).choose (r j) : ℚ) :=
            Finset.prod_congr rfl fun j hj ↦ by simp [show j ≠ a from fun h ↦ ha (h ▸ hj)]
          by_cases hcond : ∀ j ∉ insert a s, r j = 0
          · rw [ite_eq_left (hsupp.mpr hcond), ite_eq_left hcond, hprod, mul_comm]
          · rw [ite_eq_right (mt hsupp.mp hcond), ite_eq_right hcond, zero_mul, mul_zero]
        · rw [ite_eq_right hd]
          by_cases hcond : ∀ j ∉ s, (r - Finsupp.single a d) j = 0
          · exfalso; have hra := hcond a ha
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hra
            have hle_a : d ≤ r a := by simpa using hle a
            exact hd (by omega)
          · rw [ite_eq_right hcond, zero_mul]
      · rw [ite_eq_right hle]
        by_cases hd : d = r a
        · subst hd; exfalso; exact hle fun j ↦ by by_cases hj : j = a <;> simp [hj]
        · rw [ite_eq_right hd]
    simp_rw [hterm]
    by_cases hmem : r a ∈ Finset.range (m a + 1)
    · rw [Finset.sum_eq_single (r a) (fun _ _ hd ↦ ite_eq_right hd) (fun h ↦ absurd hmem h),
        ite_eq_left rfl]
      by_cases hcond : ∀ j ∉ insert a s, r j = 0
      · rw [ite_eq_left hcond, ite_eq_left hcond, Finset.prod_insert ha]
      · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]
    · have hlt : m a < r a := by simp only [Finset.mem_range, not_lt] at hmem; omega
      rw [Finset.sum_eq_zero fun d hd ↦ ite_eq_right (by have := Finset.mem_range.mp hd; omega)]
      by_cases hcond : ∀ j ∉ insert a s, r j = 0
      · rw [ite_eq_left hcond, Finset.prod_insert ha, Nat.choose_eq_zero_of_lt hlt,
          Nat.cast_zero, zero_mul]
      · rw [ite_eq_right hcond]

/-- **Exact joint falling-factorial moments** of `(c_1(\pi), ..., c_k(\pi))` under
`Equiv.Perm.uniformMeasure (Fin n)`:
$\mathbb{E}[\prod_{i=1}^k (c_i(\Pi_n))_{(r_i)}] =
\mathbf{1}_{\sum i r_i \le n} \prod_{i=1}^k i^{-r_i}$. -/
theorem integral_prod_descPochhammer_permCycleCount
    (n k : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (r : ℕ → ℕ) :
    ∫ π, (∏ i ∈ Finset.Icc 1 k,
        (descPochhammer ℝ (r i)).eval (permCycleCount π i : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin n) =
      if ∑ i ∈ Finset.Icc 1 k, i * r i ≤ n then
        ∏ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) ^ r i
      else 0 := by
  let r' : Fin k → ℕ := fun j ↦ r (j.1 + 1)
  have hmv := permCycleIndexSeries_mvpoly_coeff (fun _ : Fin k ↦ (1 : ℚ)) n r'
  simp only [MvPolynomial.C_1] at hmv
  have hP : (permCycleIndexSeries ℚ fun i ↦ if _ : 1 ≤ i ∧ i ≤ k then (1 : ℚ) else 1) =
      PowerSeries.mk (fun _ ↦ (1 : ℚ)) := by
    convert permCycleIndexSeries_const_one ℚ using 2; ext i; split_ifs <;> rfl
  rw [hP, PowerSeries.coeff_mk, one_mul] at hmv
  have hlhs_coeff :
      AddMonoidAlgebra.coeff
          (PowerSeries.coeff n (permCycleIndexSeries (MvPolynomial (Fin k) ℚ) fun i ↦
            if h : 1 ≤ i ∧ i ≤ k then 1 + MvPolynomial.X ⟨i - 1, by omega⟩ else 1))
          (Finsupp.equivFunOnFinite.symm r') =
        (1 / (n ! : ℚ)) * ∑ π : Equiv.Perm (Fin n),
          ∏ j : Fin k, ((permCycleCount π (j.1 + 1)).choose (r' j) : ℚ) := by
    rw [coeff_permCycleIndexSeries, permCycleIndexSeries_lhs_eq (MvPolynomial (Fin k) ℚ) k n
        (fun j ↦ 1 + MvPolynomial.X j),
      MvPolynomial.algebraMap_eq, MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_sum]
    congr 1; refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hprod := mvCoeff_prod_one_add_X_pow (fun j ↦ permCycleCount π (j.1 + 1)) Finset.univ
      (Finsupp.equivFunOnFinite.symm r')
    rw [ite_eq_left (fun _ h ↦ absurd (Finset.mem_univ _) h)] at hprod
    simpa only [Finsupp.equivFunOnFinite_symm_apply_apply] using hprod
  rw [hlhs_coeff] at hmv
  have hrat_eq : (1 / (n ! : ℚ)) * ∑ π : Equiv.Perm (Fin n),
        ∏ j : Fin k, ((permCycleCount π (j.1 + 1)).descFactorial (r' j) : ℚ) =
      if ∑ j : Fin k, (j.1 + 1) * r' j ≤ n then
        ∏ j : Fin k, (1 / ((j.1 + 1 : ℕ) : ℚ)) ^ r' j
      else 0 := by
    have hchoose (π : Equiv.Perm (Fin n)) :
        ∏ j : Fin k, ((permCycleCount π (j.1 + 1)).descFactorial (r' j) : ℚ) =
          (∏ j : Fin k, ((r' j)! : ℚ)) *
            ∏ j : Fin k, ((permCycleCount π (j.1 + 1)).choose (r' j) : ℚ) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact_mod_cast (by
        rw [Nat.descFactorial_eq_factorial_mul_choose (permCycleCount π (j.1 + 1)) (r' j),
          mul_comm])
    simp_rw [hchoose, ← Finset.mul_sum]; rw [mul_left_comm, hmv]
    split_ifs with hle
    · rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hfac : ((r' j)! : ℚ) ≠ 0 := by positivity
      field_simp
    · rw [mul_zero]
  have hreal_eq := congrArg (Rat.cast : ℚ → ℝ) hrat_eq
  rw [Equiv.Perm.integral_uniformMeasure, Fintype.card_fin, smul_eq_mul]
  have hprod_icc (π : Equiv.Perm (Fin n)) :
      (∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (r i)).eval (permCycleCount π i : ℝ)) =
        ((∏ j : Fin k, ((permCycleCount π (j.1 + 1)).descFactorial (r' j) : ℚ) : ℚ) : ℝ) := by
    push_cast; rw [← prod_fin_eq_prod_Icc]
    exact (Finset.prod_congr rfl fun j _ ↦ by rw [descPochhammer_eval_eq_descFactorial]).symm
  have hsum_icc : ∑ i ∈ Finset.Icc 1 k, i * r i = ∑ j : Fin k, (j.1 + 1) * r' j :=
    (sum_fin_eq_sum_Icc k (fun i ↦ i * r i)).symm
  have hrhs_icc : (∏ i ∈ Finset.Icc 1 k, (1 / (i : ℝ)) ^ r i) =
      ((∏ j : Fin k, (1 / ((j.1 + 1 : ℕ) : ℚ)) ^ r' j : ℚ) : ℝ) := by
    rw [← prod_fin_eq_prod_Icc k (fun i ↦ (1 / (i : ℝ)) ^ r i)]
    push_cast; rfl
  simp_rw [hprod_icc, hsum_icc, hrhs_icc]
  simpa only [apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_inv, Rat.cast_natCast, Rat.cast_pow, one_div] using hreal_eq

/-- Exact finite-`n` joint PMF of `(c_1(\Pi_n), ..., c_k(\Pi_n))` under `uniformMeasure (Fin n)`. -/
theorem uniformMeasure_real_forall_permCycleCount_eq
    (n k : ℕ) [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (q : Fin k → ℕ) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {π | ∀ j : Fin k, permCycleCount π (j.1 + 1) = q j} =
      if ∑ j : Fin k, (j.1 + 1) * q j ≤ n then
        Rat.cast (PowerSeries.coeff (n - ∑ j : Fin k, (j.1 + 1) * q j)
          (permCycleIndexSeries ℚ (fun i ↦ if i ≤ k then 0 else 1))) *
          ∏ j : Fin k, (1 / ((j.1 + 1 : ℕ) : ℝ)) ^ q j / ((q j)! : ℝ)
      else 0 := by
  have hmv := permCycleIndexSeries_mvpoly_coeff (fun _ : Fin k ↦ (0 : ℚ)) n q
  simp only [map_zero, zero_add] at hmv
  have hlhs_coeff :
      AddMonoidAlgebra.coeff
          (PowerSeries.coeff n (permCycleIndexSeries (MvPolynomial (Fin k) ℚ) fun i ↦
            if h : 1 ≤ i ∧ i ≤ k then MvPolynomial.X ⟨i - 1, by omega⟩ else 1))
          (Finsupp.equivFunOnFinite.symm q) =
        (1 / (n ! : ℚ)) *
          (#(Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
            ∀ j : Fin k, permCycleCount π (j.1 + 1) = q j) : ℚ) := by
    rw [coeff_permCycleIndexSeries, permCycleIndexSeries_lhs_eq (MvPolynomial (Fin k) ℚ) k n
        (fun j ↦ MvPolynomial.X j),
      MvPolynomial.algebraMap_eq, MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_sum]
    congr 1; rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hmon :
        ∏ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ permCycleCount π (j.1 + 1) =
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun j ↦ permCycleCount π (j.1 + 1)) 1 := by
      have hprod_s (s : Finset (Fin k)) :
          ∏ j ∈ s, (MvPolynomial.X j : MvPolynomial (Fin k) ℚ) ^ permCycleCount π (j.1 + 1) =
            MvPolynomial.monomial (∑ j ∈ s, Finsupp.single j (permCycleCount π (j.1 + 1))) 1 := by
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, MvPolynomial.X_pow_eq_monomial, ih,
            MvPolynomial.monomial_mul_monomial, mul_one]
      have hsum_eval (s : Finset (Fin k)) (j : Fin k) :
          (∑ i ∈ s, Finsupp.single i (permCycleCount π (i.1 + 1))) j =
            if j ∈ s then permCycleCount π (j.1 + 1) else 0 := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finsupp.add_apply, ih]; by_cases hja : j = a <;> simp [hja, ha]
      rw [hprod_s]; congr 2
      ext j
      rw [Finsupp.equivFunOnFinite_symm_apply_apply]
      exact (hsum_eval Finset.univ j).trans (ite_eq_left (Finset.mem_univ j))
    rw [hmon, MvPolynomial.coeff_monomial]
    have hiff : (Finsupp.equivFunOnFinite.symm fun j ↦ permCycleCount π (j.1 + 1)) =
        Finsupp.equivFunOnFinite.symm q ↔ ∀ j : Fin k, permCycleCount π (j.1 + 1) = q j := by
      rw [Equiv.apply_eq_iff_eq, funext_iff]
    by_cases h2 : ∀ j : Fin k, permCycleCount π (j.1 + 1) = q j
    · rw [ite_eq_left (hiff.mpr h2), ite_eq_left h2, Nat.cast_one]
    · rw [ite_eq_right (mt hiff.mp h2), ite_eq_right h2, Nat.cast_zero]
  have hP : (permCycleIndexSeries ℚ fun i ↦ if h : 1 ≤ i ∧ i ≤ k then (0 : ℚ) else 1) =
      permCycleIndexSeries ℚ (fun i ↦ if i ≤ k then 0 else 1) := by
    ext m; rw [coeff_permCycleIndexSeries, coeff_permCycleIndexSeries]; congr 2
    ext π; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi1 := (Finset.mem_Icc.mp hi).1; by_cases hik : i ≤ k <;> simp [hi1, hik]
  rw [hlhs_coeff, hP] at hmv
  rw [Equiv.Perm.uniformMeasure_real_setOf, Fintype.card_fin, div_eq_inv_mul]
  split_ifs at hmv with hle
  · rw [ite_eq_left hle]
    have hreal := congrArg (Rat.cast : ℚ → ℝ) hmv
    simp only [div_eq_mul_inv, Rat.cast_mul, Rat.cast_prod, Rat.cast_inv, Rat.cast_natCast,
      Rat.cast_pow, one_mul] at hreal ⊢
    rw [hreal]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ by ring
  · rw [ite_eq_right hle]
    have hreal := congrArg (Rat.cast : ℚ → ℝ) hmv
    simpa using hreal

end CycleIndex

end Papers.arxiv_2410_10334
