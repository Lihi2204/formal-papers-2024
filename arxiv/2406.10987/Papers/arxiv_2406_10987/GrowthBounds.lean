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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_10987.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Growth Bounds, Exponential Thresholds, and $L + R$ Discriminant Decomposition

Explicit upper bounds on $\sigma_1(n)$ and $g_k(n)$, combinatorial lower bounds and doubling
estimates for the $k$-regular partition counts $p_k(n)$, concrete logarithm and exponential
threshold inequalities, and the Euler-recurrence $L + R$ decomposition and unconditional $L$ and
$R_3 = R_{31} + R_{32} + R_{33}$ lower bounds for the $k$-regular Bessenrodt--Ono discriminant
$\Delta_k(a, b)$, proved under standard Lean axioms.

## Main declarations
- Divisor-sum and $k$-regular partition lower bounds: `sigma_one_le_mul_one_add_log`,
  `regularDivisorSum_le_mul_one_add_log`, `two_pow_floor_sqrt_le_regularCount`,
  `two_zpow_floor_sqrt_le_regularCount`, `two_rpow_sqrt_lt_regularCount`.
- Combinatorial doubling and odd-divisor recurrence growth bounds:
  `regularCount_succ_le_two_mul`, `regularCount_add_two_le_four_mul`,
  `sq_mul_regularCount_two_le`.
- Explicit logarithm and exponential threshold inequalities: `one_add_log_two_mul_lt_ten`,
  `forty_eight_mul_sq_mul_one_add_log_lt_two_rpow`,
  `five_eighty_four_mul_sq_mul_one_add_log_lt_two_rpow`.
- Euler-recurrence $L + R$ decomposition and unconditional sum bounds: `regularLeftSum`,
  `regularRightTerm`, `regularRightSum`, `regularRightCut`, `regularRightSum1`,
  `regularRightSum2`, `regularRightSum3`, `regularRightSum31`, `regularRightSum32`,
  `regularRightSum33`, `realCast_regularBessenrodtOnoDiscr_eq_add`, `regularRightSum_eq_add`,
  `regularRightSum3_eq_add`, `regularLeftSum_gt`, `regularRightSum31_gt`,
  `regularRightSum32_gt`, `regularRightSum33_nonneg`, `regularRightSum3_gt`.

## Source correspondence
- Source file: `main.tex`, `arXiv:2406.10987v1`, Section 3
  (lines 496--814):
  - Equation `\label{easy}` and unnumbered Remark (lines 508--588):
    `sigma_one_le_mul_one_add_log`, `regularDivisorSum_le_mul_one_add_log`,
    `two_pow_floor_sqrt_le_regularCount`, `two_zpow_floor_sqrt_le_regularCount`,
    `two_rpow_sqrt_lt_regularCount`.
  - Doubling and recurrence growth estimates supporting the $R_{32}$ and $k \in \{2, 3\}$ analyses
    (lines 723--729, 799--814): `regularCount_succ_le_two_mul`,
    `regularCount_add_two_le_four_mul`, `sq_mul_regularCount_two_le`.
  - Equations `\label{startl}`, and
    `\label{big}` (lines 614--754): `regularLeftSum`, `regularRightTerm`, `regularRightSum`,
    `regularRightCut`, `regularRightSum1`, `regularRightSum2`, `regularRightSum3`,
    `regularRightSum31`, `regularRightSum32`, `regularRightSum33`,
    `realCast_regularBessenrodtOnoDiscr_eq_add`, `regularRightSum_eq_add`,
    `regularRightSum3_eq_add`, `regularLeftSum_gt`, `regularRightSum31_gt`,
    `regularRightSum32_gt`, `regularRightSum33_nonneg`, `regularRightSum3_gt`.
  - Equation `\label{final}` threshold positivity and $k \in \{2, 3\}$ remark thresholds
    (lines 757--814): `one_add_log_two_mul_lt_ten`,
    `forty_eight_mul_sq_mul_one_add_log_lt_two_rpow`,
    `five_eighty_four_mul_sq_mul_one_add_log_lt_two_rpow`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_10987

open Combinatorics Nat.Partition
open scoped BigOperators Finset

/-! ### 1. Divisor-sum upper bounds and exponential lower bounds on $p_k(n)$ -/

/-- For every positive integer $n \ge 1$, the sum-of-divisors function satisfies
$\sigma_1(n) \le n\,(1 + \ln n)$. -/
theorem sigma_one_le_mul_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma 1 n : ℝ) ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) := by
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
  have hbij : (∑ d ∈ n.divisors, (d : ℝ)) = ∑ q ∈ n.divisors, (n : ℝ) * (q : ℝ)⁻¹ := by
    refine Finset.sum_bij (fun d _ ↦ n / d) ?_ ?_ ?_ ?_
    · intro d hd; rw [Nat.mem_divisors] at hd ⊢; exact ⟨Nat.div_dvd_of_dvd hd.1, hn0⟩
    · intro d₁ hd₁ d₂ hd₂ heq; rw [Nat.mem_divisors] at hd₁ hd₂
      rw [← Nat.div_div_self hd₁.1 hn0, heq, Nat.div_div_self hd₂.1 hn0]
    · intro q hq; rw [Nat.mem_divisors] at hq
      exact ⟨n / q, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hq.1, hn0⟩,
        Nat.div_div_self hq.1 hn0⟩
    · intro d hd; rw [Nat.mem_divisors] at hd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd.1
      have hq_ne : ((n / d : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast fun hzero ↦ hn0 (by rw [← hmul, hzero, mul_zero])
      have hmulR : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
      rw [← hmulR, mul_assoc, mul_inv_cancel₀ hq_ne, mul_one]
  rw [hbij, ← Finset.mul_sum]
  have hsub : n.divisors ⊆ Finset.Icc 1 n := fun q hq ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hq, Nat.le_of_dvd hn (Nat.mem_divisors.mp hq).1⟩
  have hle_harm : (∑ q ∈ n.divisors, (q : ℝ)⁻¹) ≤ (harmonic n : ℝ) := by
    calc (∑ q ∈ n.divisors, (q : ℝ)⁻¹)
        ≤ ∑ q ∈ Finset.Icc 1 n, (q : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (harmonic n : ℝ) := by
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact mul_le_mul_of_nonneg_left (hle_harm.trans (harmonic_le_one_add_log n)) (Nat.cast_nonneg n)

/-- For every modulus $k \in \mathbb{N}$ and every $n \ge 1$,
$g_k(n) \le n\,(1 + \ln n)$. -/
theorem regularDivisorSum_le_mul_one_add_log (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (regularDivisorSum k n : ℝ) ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) :=
  (Nat.cast_le.mpr (regularDivisorSum_le_sigma k n)).trans (sigma_one_le_mul_one_add_log hn)

private lemma sum_range_two_mul_add_one (m : ℕ) :
    ∑ j ∈ Finset.range m, (2 * j + 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma multiset_sum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.sum_add, ih, Finset.sum_insert ha]

private def oddCoreMultiset (r : ℕ) (c : Fin r → Fin 4) : Multiset ℕ :=
  ∑ j : Fin r, Multiset.replicate (c j).1 (2 * j.1 + 3)

private lemma oddCoreMultiset_sum_le (r : ℕ) (c : Fin r → Fin 4) :
    (oddCoreMultiset r c).sum ≤ 3 * (r * (r + 2)) := by
  rw [oddCoreMultiset, multiset_sum_finset_sum]
  have hle : (∑ j : Fin r, (Multiset.replicate (c j).1 (2 * j.1 + 3)).sum) ≤
      ∑ j : Fin r, 3 * (2 * j.1 + 3) := Finset.sum_le_sum fun j _ ↦ by
    rw [Multiset.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (c j).2)
  have hsum : (∑ j : Fin r, 3 * (2 * j.1 + 3)) = 3 * (r * (r + 2)) := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ 2 * j + 3) r,
      show (∑ j ∈ Finset.range r, (2 * j + 3)) =
        (∑ j ∈ Finset.range r, (2 * j + 1)) + ∑ _j ∈ Finset.range r, 2 by
        rw [← Finset.sum_add_distrib],
      sum_range_two_mul_add_one, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  exact hle.trans_eq hsum

private lemma oddCoreMultiset_count (r : ℕ) (c : Fin r → Fin 4) (j₀ : Fin r) :
    (oddCoreMultiset r c).count (2 * j₀.1 + 3) = (c j₀).1 := by
  rw [oddCoreMultiset, Multiset.count_sum', Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj; rw [Multiset.count_replicate, ite_eq_right]
    exact fun heq ↦ hj (Fin.ext (by omega))
  · exact fun hmem ↦ absurd (Finset.mem_univ j₀) hmem

private lemma sqrt_arg_sub_half_nonneg (n : ℕ) :
    0 ≤ Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) - 1 / 2 := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hquarter : (1 / 2 : ℝ) ≤ Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

private lemma floor_sqrt_arg_le {n m : ℕ}
    (h : 2 * (n : ℝ) / 3 + 1 / 4 < ((m : ℝ) + 3 / 2) ^ 2) :
    ⌊Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) - 1 / 2⌋₊ ≤ m := by
  rw [← Nat.lt_succ_iff, Nat.floor_lt (sqrt_arg_sub_half_nonneg n)]
  push_cast
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsqrt : Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) < (m : ℝ) + 3 / 2 :=
    (Real.sqrt_lt' (by linarith)).mpr h
  linarith

private lemma regularCount_two_three : regularCount 2 3 = 2 := by
  rw [regularCount_eq_weightedPartitionCompute]; decide

private lemma regularCount_two_nine : regularCount 2 9 = 8 := by
  rw [regularCount_eq_weightedPartitionCompute]; decide

private lemma two_pow_floor_sqrt_le_regularCount_two_of_ge {n : ℕ} (hn : 24 ≤ n) :
    2 ^ ⌊Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) - 1 / 2⌋₊ ≤ regularCount 2 n := by
  let s := Nat.sqrt (n / 3 + 1)
  let r := s - 1
  have hs_ge : 3 ≤ s := Nat.le_sqrt.mpr (by omega : 3 * 3 ≤ n / 3 + 1)
  have hr_ge : 2 ≤ r := by omega
  have hsr : s = r + 1 := by omega
  have hsq_le : s * s ≤ n / 3 + 1 := Nat.sqrt_le (n / 3 + 1)
  have hsq_lt : n / 3 + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (n / 3 + 1)
  have hr_bound : 3 * (r * (r + 2)) ≤ n := by
    have h1 : (r + 1) * (r + 1) ≤ n / 3 + 1 := hsr ▸ hsq_le
    have h2 : r * (r + 2) ≤ n / 3 := by nlinarith
    omega
  let mkPart : (Fin r → Fin 4) → ↥(Nat.Partition.restricted n (fun m ↦ ¬ 2 ∣ m)) := fun c ↦
    have hle_n : (oddCoreMultiset r c).sum ≤ n := (oddCoreMultiset_sum_le r c).trans hr_bound
    ⟨{ parts := Multiset.replicate (n - (oddCoreMultiset r c).sum) 1 + oddCoreMultiset r c
       parts_pos := fun {x} hx ↦ by
         rcases Multiset.mem_add.mp hx with hx1 | hx2
         · rw [(Multiset.mem_replicate.mp hx1).2]; exact zero_lt_one
         · rw [oddCoreMultiset, Multiset.mem_sum] at hx2; obtain ⟨j, _, hj⟩ := hx2
           rw [(Multiset.mem_replicate.mp hj).2]; omega
       parts_sum := by
         rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
           Nat.sub_add_cancel hle_n] },
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm ↦ by
       rcases Multiset.mem_add.mp hm with hm1 | hm2
       · rw [(Multiset.mem_replicate.mp hm1).2]; omega
       · rw [oddCoreMultiset, Multiset.mem_sum] at hm2; obtain ⟨j, _, hj⟩ := hm2
         rw [(Multiset.mem_replicate.mp hj).2]; omega⟩⟩
  have hinj : Function.Injective mkPart := fun c₁ c₂ heq ↦ by
    funext j₀; apply Fin.ext
    have hparts := congrArg (fun p : ↥(Nat.Partition.restricted n (fun m ↦ ¬ 2 ∣ m)) ↦
      p.1.parts.count (2 * j₀.1 + 3)) heq
    simpa only [mkPart, Multiset.count_add, Multiset.count_replicate,
      ite_eq_right (by omega : ¬ 1 = 2 * j₀.1 + 3), zero_add, oddCoreMultiset_count] using hparts
  have hcard : 2 ^ (2 * r) ≤ regularCount 2 n := by
    rw [regularCount_def, ← Fintype.card_coe]
    calc 2 ^ (2 * r) = 4 ^ r := by rw [pow_mul]; norm_num
      _ = Fintype.card (Fin r → Fin 4) := by simp
      _ ≤ Fintype.card ↥(Nat.Partition.restricted n (fun m ↦ ¬ 2 ∣ m)) :=
          Fintype.card_le_of_injective mkPart hinj
  have hfloor_le : ⌊Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) - 1 / 2⌋₊ ≤ 2 * r := by
    refine floor_sqrt_arg_le ?_
    have hn_lt : n < 6 * r ^ 2 + 9 * r + 3 := by
      have h1 : n / 3 + 1 < (r + 2) * (r + 2) := by rw [hsr] at hsq_lt; exact hsq_lt
      have h2 : n ≤ 3 * (n / 3) + 2 := by omega
      nlinarith
    have hn_ltR : (n : ℝ) < 6 * (r : ℝ) ^ 2 + 9 * (r : ℝ) + 3 := by exact_mod_cast hn_lt
    push_cast; linarith
  exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hfloor_le).trans hcard

private lemma two_pow_floor_sqrt_le_regularCount_two (n : ℕ) :
    2 ^ ⌊Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) - 1 / 2⌋₊ ≤ regularCount 2 n := by
  by_cases hn24 : 24 ≤ n
  · exact two_pow_floor_sqrt_le_regularCount_two_of_ge hn24
  by_cases hn3 : n < 3
  · have hnR : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    have hfloor : ⌊Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) - 1 / 2⌋₊ = 0 :=
      Nat.eq_zero_of_le_zero (floor_sqrt_arg_le (m := 0) (by push_cast; linarith))
    rw [hfloor, pow_zero]; exact regularCount_pos (by decide : 2 ≤ 2) n
  by_cases hn9 : n < 9
  · have hnR : (n : ℝ) ≤ 8 := by exact_mod_cast (by omega : n ≤ 8)
    have hfloor := floor_sqrt_arg_le (n := n) (m := 1) (by push_cast; linarith)
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hfloor).trans
      (regularCount_two_three.symm.trans_le (monotone_regularCount (by decide : 2 ≤ 2) (by omega)))
  · have hnR : (n : ℝ) ≤ 23 := by exact_mod_cast (by omega : n ≤ 23)
    have hfloor := floor_sqrt_arg_le (n := n) (m := 3) (by push_cast; linarith)
    exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hfloor).trans
      (regularCount_two_nine.symm.trans_le (monotone_regularCount (by decide : 2 ≤ 2) (by omega)))

/-- For every modulus $k \ge 2$ and every $n \in \mathbb{N}$,
$2^{\lfloor \sqrt{2n/3 + 1/4} - 1/2 \rfloor} \le p_k(n)$. -/
theorem two_pow_floor_sqrt_le_regularCount {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    2 ^ ⌊Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) - 1 / 2⌋₊ ≤ regularCount k n :=
  (two_pow_floor_sqrt_le_regularCount_two n).trans (regularCount_mono_left (by decide : 1 ≤ 2) hk n)

/-- Integer-floor real-power form of the exponential lower bound on $p_k(n)$: for $k \ge 2$ and
every $n \in \mathbb{N}$,
$2^{\lfloor \sqrt{2n/3 + 1/4} - 1/2 \rfloor} \le p_k(n)$ in $\mathbb{R}$. -/
theorem two_zpow_floor_sqrt_le_regularCount {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (2 : ℝ) ^ (⌊Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) - 1 / 2⌋ : ℤ) ≤ (regularCount k n : ℝ) := by
  rw [← Int.natCast_floor_eq_floor (sqrt_arg_sub_half_nonneg n), zpow_natCast]
  exact_mod_cast two_pow_floor_sqrt_le_regularCount hk n

/-- Strict real-power exponential lower bound on $p_k(n)$: for every $k \ge 2$ and
$n \in \mathbb{N}$, $2^{\sqrt{2n/3 + 1/4} - 3/2} < p_k(n)$. -/
theorem two_rpow_sqrt_lt_regularCount {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (2 : ℝ) ^ (Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) - 3 / 2) < (regularCount k n : ℝ) := by
  let x := Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) - 1 / 2
  have hx_lt : Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) - 3 / 2 < (⌊x⌋₊ : ℝ) := by
    have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hx_sub : Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) - 3 / 2 = x - 1 := by simp [x]; ring
    linarith
  calc (2 : ℝ) ^ (Real.sqrt (2 * (n : ℝ) / 3 + 1 / 4) - 3 / 2)
      < (2 : ℝ) ^ (⌊x⌋₊ : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hx_lt
    _ = ((2 ^ ⌊x⌋₊ : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ (regularCount k n : ℝ) := Nat.cast_le.mpr (two_pow_floor_sqrt_le_regularCount hk n)

/-! ### 2. Combinatorial doubling and odd-divisor recurrence growth bounds -/

private lemma partition_toFinset_nonempty {m : ℕ} (hm : 1 ≤ m) (q : m.Partition) :
    q.parts.toFinset.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hzero : q.parts = 0 := by simpa using hemp
  have hsum := q.parts_sum
  rw [hzero, Multiset.sum_zero] at hsum; omega

/-- Combinatorial doubling bound for $k$-regular partitions: for every $k \ge 2$ and $n \ge 1$,
$p_k(n + 1) \le 2\,p_k(n)$. -/
theorem regularCount_succ_le_two_mul {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    regularCount k (n + 1) ≤ 2 * regularCount k n := by
  classical
  let R := fun m ↦ Nat.Partition.restricted m (fun x ↦ ¬ k ∣ x)
  rw [regularCount_def, regularCount_def, two_mul,
    ← Finset.card_filter_add_card_filter_not (s := R (n + 1)) (fun p ↦ 1 ∈ p.parts)]
  refine Nat.add_le_add ?_ ?_
  · let eraseOne : (n + 1).Partition → n.Partition := fun p ↦
      if h1 : 1 ∈ p.parts then
        { parts := p.parts.erase 1
          parts_pos := fun hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx)
          parts_sum := by
            have hs := congrArg Multiset.sum (Multiset.cons_erase h1)
            rw [Multiset.sum_cons, p.parts_sum] at hs; omega }
      else
        { parts := Multiset.replicate n 1
          parts_pos := fun hx ↦ by rw [(Multiset.mem_replicate.mp hx).2]; exact zero_lt_one
          parts_sum := by simp }
    refine Finset.card_le_card_of_injOn eraseOne (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · obtain ⟨hpR, h1⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
      simp only [eraseOne, dite_eq_left h1] at hx
      exact (Finset.mem_filter.mp hpR).2 x (Multiset.mem_of_mem_erase hx)
    · have h1₁ := (Finset.mem_filter.mp hp₁).2
      have h1₂ := (Finset.mem_filter.mp hp₂).2
      have hparts := congrArg Nat.Partition.parts heq
      simp only [eraseOne, dite_eq_left h1₁, dite_eq_left h1₂] at hparts
      exact Nat.Partition.ext (by rw [← Multiset.cons_erase h1₁, hparts, Multiset.cons_erase h1₂])
  · let S₂ := (R (n + 1)).filter (fun p ↦ 1 ∉ p.parts)
    let minP : (n + 1).Partition → ℕ := fun p ↦
      p.parts.toFinset.min' (partition_toFinset_nonempty (Nat.le_add_left 1 n) p)
    have hminP_mem : ∀ p : (n + 1).Partition, minP p ∈ p.parts := fun p ↦
      Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
    have hminP_ge2 : ∀ p ∈ S₂, 2 ≤ minP p := fun p hp ↦ by
      have hpos := p.parts_pos (hminP_mem p)
      have hnot1 := (Finset.mem_filter.mp hp).2
      by_contra hlt; have hm1 : minP p = 1 := by omega
      exact hnot1 (@Eq.subst ℕ (· ∈ p.parts) (minP p) 1 hm1 (hminP_mem p))
    have hnot_dvd_one : ¬ k ∣ 1 := Nat.not_dvd_of_pos_of_lt zero_lt_one hk
    let fwd : ↥S₂ → ↥(R n) := fun ⟨p, hp⟩ ↦
      have hm_ge2 := hminP_ge2 p hp
      have hp'_sum : (p.parts.erase (minP p)).sum = n + 1 - minP p := by
        have hs := congrArg Multiset.sum (Multiset.cons_erase (hminP_mem p))
        rw [Multiset.sum_cons, p.parts_sum] at hs
        change minP p + (p.parts.erase (minP p)).sum = n + 1 at hs; omega
      have hp_ndvd := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      if hdvd : k ∣ (minP p - 1) then
        ⟨{ parts := Multiset.replicate (minP p - 1) 1 + p.parts.erase (minP p)
           parts_pos := fun {x} hx ↦ by
             rcases Multiset.mem_add.mp hx with hx1 | hx2
             · rw [(Multiset.mem_replicate.mp hx1).2]; exact zero_lt_one
             · exact p.parts_pos (Multiset.mem_of_mem_erase hx2)
           parts_sum := by
             rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, hp'_sum]
             have := p.le_of_mem_parts (hminP_mem p); omega },
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ by
           rcases Multiset.mem_add.mp hx with hx1 | hx2
           · rw [(Multiset.mem_replicate.mp hx1).2]; exact hnot_dvd_one
           · exact hp_ndvd x (Multiset.mem_of_mem_erase hx2)⟩⟩
      else
        ⟨{ parts := (minP p - 1) ::ₘ p.parts.erase (minP p)
           parts_pos := fun {x} hx ↦ by
             rcases Multiset.mem_cons.mp hx with rfl | hx2
             · omega
             · exact p.parts_pos (Multiset.mem_of_mem_erase hx2)
           parts_sum := by
             rw [Multiset.sum_cons, hp'_sum]
             have := p.le_of_mem_parts (hminP_mem p); omega },
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ by
           rcases Multiset.mem_cons.mp hx with rfl | hx2
           · exact hdvd
           · exact hp_ndvd x (Multiset.mem_of_mem_erase hx2)⟩⟩
    let inv : ↥(R n) → Multiset ℕ := fun q ↦
      if 2 ≤ q.1.parts.count 1 then
        (q.1.parts.count 1 + 1) ::ₘ q.1.parts.filter (· ≠ 1)
      else
        let μ := q.1.parts.toFinset.min' (partition_toFinset_nonempty hn q.1)
        (μ + 1) ::ₘ q.1.parts.erase μ
    have hleft : ∀ x : ↥S₂, inv (fwd x) = x.1.parts := by
      rintro ⟨p, hp⟩
      have hm_ge2 := hminP_ge2 p hp
      have hnot1 : 1 ∉ p.parts.erase (minP p) := fun h1 ↦
        (Finset.mem_filter.mp hp).2 (Multiset.mem_of_mem_erase h1)
      have hp'_cnt : (p.parts.erase (minP p)).count 1 = 0 := Multiset.count_eq_zero.mpr hnot1
      by_cases hdvd : k ∣ (minP p - 1)
      · have hm_sub_ge2 : 2 ≤ minP p - 1 := hk.trans (Nat.le_of_dvd (by omega) hdvd)
        have hfq : (fwd ⟨p, hp⟩).1.parts =
            Multiset.replicate (minP p - 1) 1 + p.parts.erase (minP p) := by
          simp only [fwd, dite_eq_left hdvd]
        have hcnt : (fwd ⟨p, hp⟩).1.parts.count 1 = minP p - 1 := by
          rw [hfq, Multiset.count_add, Multiset.count_replicate_self, hp'_cnt, add_zero]
        have hflt : (fwd ⟨p, hp⟩).1.parts.filter (· ≠ 1) = p.parts.erase (minP p) := by
          rw [hfq, Multiset.filter_add,
            Multiset.filter_eq_nil.mpr (fun y hy ↦ by
              rw [(Multiset.mem_replicate.mp hy).2]; exact not_not.mpr rfl),
            zero_add, Multiset.filter_eq_self]
          intro y hy hyeq; exact hnot1 (hyeq ▸ hy)
        simp only [inv, hcnt, ite_eq_left hm_sub_ge2, hflt,
          Nat.sub_add_cancel (by omega : 1 ≤ minP p)]
        exact Multiset.cons_erase (hminP_mem p)
      · have hfq : (fwd ⟨p, hp⟩).1.parts = (minP p - 1) ::ₘ p.parts.erase (minP p) := by
          simp only [fwd, dite_eq_right hdvd]
        have hcnt_lt : ¬ 2 ≤ (fwd ⟨p, hp⟩).1.parts.count 1 := by
          rw [hfq, Multiset.count_cons, hp'_cnt, zero_add]; split_ifs <;> omega
        let μ := (fwd ⟨p, hp⟩).1.parts.toFinset.min'
          (partition_toFinset_nonempty hn (fwd ⟨p, hp⟩).1)
        have hμ_eq : μ = minP p - 1 := by
          apply le_antisymm
          · exact Finset.min'_le _ (minP p - 1) (Multiset.mem_toFinset.mpr (by rw [hfq]; simp))
          · have hμ_mem : μ ∈ (fwd ⟨p, hp⟩).1.parts :=
              Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
            rw [hfq, Multiset.mem_cons] at hμ_mem
            rcases hμ_mem with hμ_hd | hμ_tl
            · omega
            · have : minP p ≤ μ := Finset.min'_le _ μ
                (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hμ_tl))
              omega
        have hinv_eq : inv (fwd ⟨p, hp⟩) = (μ + 1) ::ₘ (fwd ⟨p, hp⟩).1.parts.erase μ := by
          simp only [inv, ite_eq_right hcnt_lt, μ]
        rw [hinv_eq, hμ_eq, hfq, Multiset.erase_cons_head,
          Nat.sub_add_cancel (by omega : 1 ≤ minP p)]
        exact Multiset.cons_erase (hminP_mem p)
    have hinj : Function.Injective fwd := fun x₁ x₂ heq ↦
      Subtype.ext (Nat.Partition.ext (by rw [← hleft x₁, heq, hleft x₂]))
    rw [← Fintype.card_coe S₂, ← Fintype.card_coe (R n)]
    exact Fintype.card_le_of_injective fwd hinj

/-- Two-step doubling bound for $k$-regular partitions: for every $k \ge 2$ and $n \ge 1$,
$p_k(n + 2) \le 4\,p_k(n)$. -/
theorem regularCount_add_two_le_four_mul {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    regularCount k (n + 2) ≤ 4 * regularCount k n := by
  calc regularCount k (n + 2)
      ≤ 2 * regularCount k (n + 1) := regularCount_succ_le_two_mul hk (Nat.le_add_right_of_le hn)
    _ ≤ 2 * (2 * regularCount k n) := Nat.mul_le_mul_left 2 (regularCount_succ_le_two_mul hk hn)
    _ = 4 * regularCount k n := by ring

/-- Odd-divisor Euler-recurrence lower bound at $k = 2$: whenever $2m - 1 \le n$,
$m^2\,p_2(n - (2m - 1)) \le n\,p_2(n)$. -/
theorem sq_mul_regularCount_two_le {n m : ℕ} (hm : 2 * m - 1 ≤ n) :
    m ^ 2 * regularCount 2 (n - (2 * m - 1)) ≤ n * regularCount 2 n := by
  rcases m with _ | m'
  · simp
  · rw [mul_regularCount_eq_sum_Icc (by decide : 1 ≤ 2) n]
    let oddEmb : ℕ ↪ ℕ := ⟨fun j ↦ 2 * j + 1, fun j₁ j₂ h ↦ by dsimp only at h; omega⟩
    have hsub : (Finset.range (m' + 1)).map oddEmb ⊆ Finset.Icc 1 n := by
      intro l hl; obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hl
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by change 1 ≤ 2 * j + 1; omega, by change 2 * j + 1 ≤ n; omega⟩
    calc (m' + 1) ^ 2 * regularCount 2 (n - (2 * (m' + 1) - 1))
        = (∑ j ∈ Finset.range (m' + 1), (2 * j + 1)) *
            regularCount 2 (n - (2 * (m' + 1) - 1)) := by rw [sum_range_two_mul_add_one]
      _ = ∑ j ∈ Finset.range (m' + 1),
            (2 * j + 1) * regularCount 2 (n - (2 * (m' + 1) - 1)) := Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ Finset.range (m' + 1),
            regularDivisorSum 2 (2 * j + 1) * regularCount 2 (n - (2 * j + 1)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          exact Nat.mul_le_mul (le_regularDivisorSum_of_not_dvd (by omega : ¬ 2 ∣ 2 * j + 1))
            (monotone_regularCount (by decide : 2 ≤ 2) (by omega))
      _ = ∑ l ∈ (Finset.range (m' + 1)).map oddEmb,
            regularDivisorSum 2 l * regularCount 2 (n - l) :=
          (Finset.sum_map (Finset.range (m' + 1)) oddEmb
            (fun l ↦ regularDivisorSum 2 l * regularCount 2 (n - l))).symm
      _ ≤ ∑ l ∈ Finset.Icc 1 n, regularDivisorSum 2 l * regularCount 2 (n - l) :=
          Finset.sum_le_sum_of_subset hsub

/-! ### 3. Explicit logarithm and exponential threshold inequalities -/

/-- For every integer $a$ with $1 \le a \le 2500$, $1 + \ln(2a) < 10$. -/
theorem one_add_log_two_mul_lt_ten {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 2500) :
    1 + Real.log (2 * (a : ℝ)) < 10 := by
  have ha_pos : (0 : ℝ) < 2 * (a : ℝ) := mul_pos zero_lt_two (Nat.cast_pos.mpr ha1)
  have ha_le : 2 * (a : ℝ) ≤ 5000 := by
    have : (a : ℝ) ≤ 2500 := by exact_mod_cast ha2
    linarith
  have hexp9 : (5000 : ℝ) < Real.exp 9 := by
    have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc (5000 : ℝ) < (2.718 : ℝ) ^ 9 := by norm_num
      _ < (Real.exp 1) ^ 9 := pow_lt_pow_left₀ he1 (by norm_num) (by decide)
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
  linarith [(Real.log_lt_iff_lt_exp ha_pos).mpr (ha_le.trans_lt hexp9)]

private lemma one_add_log_two_mul_lt_linear {a : ℕ} (ha : 1 ≤ a) :
    1 + Real.log (2 * (a : ℝ)) < 8 + (a : ℝ) / 1470 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hlog_split : Real.log (2 * (a : ℝ)) = Real.log ((a : ℝ) / 1470) + Real.log 2940 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
  have hlog_div : Real.log ((a : ℝ) / 1470) ≤ (a : ℝ) / 1470 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_2940 : Real.log 2940 < 8 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc (2940 : ℝ) < (2.718 : ℝ) ^ 8 := by norm_num
      _ < (Real.exp 1) ^ 8 := pow_lt_pow_left₀ he1 (by norm_num) (by decide)
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  linarith

private lemma two_rpow_ge_taylor7 (m : ℕ) {u : ℝ} (hu : (m : ℝ) ≤ u) :
    (2 : ℝ) ^ m *
      (∑ i ∈ Finset.range 7, (((u - (m : ℝ)) * (6931 / 10000 : ℝ)) ^ i / (i.factorial : ℝ))) ≤
      (2 : ℝ) ^ u := by
  have hsplit : u = (m : ℝ) + (u - (m : ℝ)) := by ring
  have hrpow : (2 : ℝ) ^ u = (2 : ℝ) ^ m * Real.exp ((u - (m : ℝ)) * Real.log 2) := by
    conv_lhs => rw [hsplit]
    rw [Real.rpow_add zero_lt_two, Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two,
      mul_comm (Real.log 2)]
  have hlog2 : (6931 / 10000 : ℝ) ≤ Real.log 2 :=
    le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
  have hum : 0 ≤ u - (m : ℝ) := sub_nonneg.mpr hu
  rw [hrpow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (∑ i ∈ Finset.range 7, (((u - (m : ℝ)) * (6931 / 10000 : ℝ)) ^ i / (i.factorial : ℝ)))
      ≤ ∑ i ∈ Finset.range 7, (((u - (m : ℝ)) * Real.log 2) ^ i / (i.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hlog2 hum) i
    _ ≤ Real.exp ((u - (m : ℝ)) * Real.log 2) :=
        Real.sum_le_exp_of_nonneg (mul_nonneg hum (by positivity)) 7

private lemma sq_mul_one_add_log_lt_two_rpow_of_taylor {a m : ℕ} {C u₀ : ℝ}
    (ha1 : 1 ≤ a) (hC : 0 < C) (hu₀_nn : 0 ≤ u₀ + 3 / 2)
    (hrad_lo : (u₀ + 3 / 2) ^ 2 ≤ 2 * ((a : ℝ) - 1) / 3 + 1 / 4) (hm_le : (m : ℝ) ≤ u₀)
    (hpoly : ∀ t : ℝ, 0 ≤ t → 0 ≤
      (2 : ℝ) ^ m *
        (∑ i ∈ Finset.range 7,
          (((u₀ + t - (m : ℝ)) * (6931 / 10000 : ℝ)) ^ i / (i.factorial : ℝ))) -
      C * (3 / 2 * (u₀ + t + 1) * (u₀ + t + 2) + 1) ^ 2 *
        (8 + (3 / 2 * (u₀ + t + 1) * (u₀ + t + 2) + 1) / 1470)) :
    C * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) <
      (2 : ℝ) ^ (Real.sqrt (2 * ((a - 1 : ℕ) : ℝ) / 3 + 1 / 4) - 3 / 2) := by
  let rad : ℝ := 2 * ((a - 1 : ℕ) : ℝ) / 3 + 1 / 4
  let u : ℝ := Real.sqrt rad - 3 / 2
  have hrad_eq : rad = 2 * ((a : ℝ) - 1) / 3 + 1 / 4 := by
    simp only [rad, Nat.cast_sub ha1, Nat.cast_one]
  have hu_lo : u₀ ≤ u := by
    have hsq : u₀ + 3 / 2 ≤ Real.sqrt rad := by
      rw [← Real.sqrt_sq hu₀_nn]; exact Real.sqrt_le_sqrt (hrad_eq ▸ hrad_lo)
    change u₀ ≤ Real.sqrt rad - 3 / 2; linarith
  have ha_eq : (a : ℝ) = 3 / 2 * (u + 1) * (u + 2) + 1 := by
    have hsq : (u + 3 / 2) ^ 2 = 2 * ((a : ℝ) - 1) / 3 + 1 / 4 := by
      rw [show u + 3 / 2 = Real.sqrt rad by simp [u], Real.sq_sqrt (by positivity), hrad_eq]
    linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hlhs_lt : C * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) <
      C * (a : ℝ) ^ 2 * (8 + (a : ℝ) / 1470) :=
    mul_lt_mul_of_pos_left (one_add_log_two_mul_lt_linear ha1) (by positivity)
  have hmid : C * (a : ℝ) ^ 2 * (8 + (a : ℝ) / 1470) ≤
      (2 : ℝ) ^ m *
        ∑ i ∈ Finset.range 7, (((u - (m : ℝ)) * (6931 / 10000 : ℝ)) ^ i / (i.factorial : ℝ)) := by
    have hp := hpoly (u - u₀) (sub_nonneg.mpr hu_lo)
    simp only [add_sub_cancel] at hp; rw [ha_eq]; linarith
  exact hlhs_lt.trans_le (hmid.trans (two_rpow_ge_taylor7 m (hm_le.trans hu_lo)))

/-- Explicit threshold inequality for the $k > 3$ Bessenrodt--Ono discriminant bound: for every
$a \ge 1470$, $48\,a^2\,(1 + \ln(2a)) < 2^{\sqrt{2(a - 1)/3 + 1/4} - 3/2}$. -/
theorem forty_eight_mul_sq_mul_one_add_log_lt_two_rpow {a : ℕ} (ha : 1470 ≤ a) :
    48 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) <
      (2 : ℝ) ^ (Real.sqrt (2 * ((a - 1 : ℕ) : ℝ) / 3 + 1 / 4) - 3 / 2) := by
  have haR : (1470 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  refine sq_mul_one_add_log_lt_two_rpow_of_taylor (m := 29) (u₀ := 148991 / 5000)
    (by omega) (by norm_num) (by norm_num) (by linarith) (by norm_num) fun t ht ↦ ?_
  calc (0 : ℝ)
      ≤ (97217586671455861224494801445300229488458033783 /
          2053566277027130126953125000000000000000000 : ℝ) +
        (35673636385760036888537551981525267947528228413 /
          68452209234237670898437500000000000000 : ℝ) * t +
        (397031544023540236839156704799404163155781 /
          1825392246246337890625000000000000 : ℝ) * t ^ 2 +
        (42302523414072739100659223242536473573 /
          821426510810852050781250000000 : ℝ) * t ^ 3 +
        (1928873800637838755717342767000103 / 219047069549560546875000000 : ℝ) * t ^ 4 +
        (40577256477015319182900043311 / 36507844924926757812500 : ℝ) * t ^ 5 +
        (10864278494996548157576063 / 131428241729736328125 : ℝ) * t ^ 6 := by positivity
    _ = _ := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring

/-- Explicit threshold inequality for the small-modulus Bessenrodt--Ono discriminant bound: for
every $a \ge 2000$, $584\,a^2\,(1 + \ln(2a)) < 2^{\sqrt{2(a - 1)/3 + 1/4} - 3/2}$. -/
theorem five_eighty_four_mul_sq_mul_one_add_log_lt_two_rpow {a : ℕ} (ha : 2000 ≤ a) :
    584 * (a : ℝ) ^ 2 * (1 + Real.log (2 * (a : ℝ))) <
      (2 : ℝ) ^ (Real.sqrt (2 * ((a - 1 : ℕ) : ℝ) / 3 + 1 / 4) - 3 / 2) := by
  have haR : (2000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  refine sq_mul_one_add_log_lt_two_rpow_of_taylor (m := 35) (u₀ := 35)
    (by omega) (by norm_num) (by norm_num) (by linarith) (by norm_num) fun t ht ↦ ?_
  calc (0 : ℝ)
      ≤ (9199962194852 / 735 : ℝ) + (650717526573362 / 30625 : ℝ) * t +
        (22239353948008153 / 2734375 : ℝ) * t ^ 2 +
        (136655323394364481997 / 71777343750 : ℝ) * t ^ 3 +
        (2117105581403831787359 / 6408691406250 : ℝ) * t ^ 4 +
        (6420409569367325502999983 / 140190124511718750 : ℝ) * t ^ 5 +
        (1390629148860164701034970439 / 262856483459472656250 : ℝ) * t ^ 6 := by positivity
    _ = _ := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring

/-! ### 4. Euler-recurrence $L + R$ decomposition and unconditional sum bounds -/

/-- The **left sum** $L = -\sum_{\ell = 1}^b \frac{g_k(\ell + a)}{a + b}\,p_k(b - \ell)$ in the
Euler-recurrence decomposition $\Delta_k(a, b) = L + R$. -/
noncomputable def regularLeftSum (k a b : ℕ) : ℝ :=
  -∑ l ∈ Finset.Icc 1 b,
    (regularDivisorSum k (l + a) : ℝ) / ((a + b : ℕ) : ℝ) * (regularCount k (b - l) : ℝ)
/-- Definitional unfolding of `regularLeftSum`. -/
theorem regularLeftSum_def (k a b : ℕ) :
    regularLeftSum k a b =
      -∑ l ∈ Finset.Icc 1 b,
        (regularDivisorSum k (l + a) : ℝ) / ((a + b : ℕ) : ℝ) *
          (regularCount k (b - l) : ℝ) := by rfl

/-- The $\ell$-th **right summand**
$f_\ell(a, b) := \frac{g_k(\ell)}{a}\,p_k(a - \ell)\,p_k(b) -
\frac{g_k(\ell)}{a + b}\,p_k(a + b - \ell)$ in the decomposition of $\Delta_k(a, b)$. -/
noncomputable def regularRightTerm (k a b l : ℕ) : ℝ :=
  (regularDivisorSum k l : ℝ) / (a : ℝ) * (regularCount k (a - l) : ℝ) * (regularCount k b : ℝ) -
    (regularDivisorSum k l : ℝ) / ((a + b : ℕ) : ℝ) * (regularCount k (a + b - l) : ℝ)
/-- Definitional unfolding of `regularRightTerm`. -/
theorem regularRightTerm_def (k a b l : ℕ) :
    regularRightTerm k a b l =
      (regularDivisorSum k l : ℝ) / (a : ℝ) * (regularCount k (a - l) : ℝ) *
          (regularCount k b : ℝ) -
        (regularDivisorSum k l : ℝ) / ((a + b : ℕ) : ℝ) *
          (regularCount k (a + b - l) : ℝ) := by rfl

/-- The **right sum** $R = \sum_{\ell = 1}^a f_\ell(a, b)$ in the Euler-recurrence decomposition
$\Delta_k(a, b) = L + R$. -/
noncomputable def regularRightSum (k a b : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 a, regularRightTerm k a b l
/-- Definitional unfolding of `regularRightSum`. -/
theorem regularRightSum_def (k a b : ℕ) :
    regularRightSum k a b = ∑ l ∈ Finset.Icc 1 a, regularRightTerm k a b l := by rfl

/-- Cut index $\ell_0 := a - \max(9 - b, 1)$ splitting the right sum $R = R_1 + R_2 + R_3$. -/
def regularRightCut (a b : ℕ) : ℕ := a - max (9 - b) 1
/-- Definitional unfolding of `regularRightCut`. -/
theorem regularRightCut_def (a b : ℕ) : regularRightCut a b = a - max (9 - b) 1 := by rfl

/-- First block $R_1 := \sum_{\ell = 1}^1 f_\ell(a, b)$ of the right sum $R$. -/
noncomputable def regularRightSum1 (k a b : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 1, regularRightTerm k a b l
/-- Definitional unfolding of `regularRightSum1`. -/
theorem regularRightSum1_def (k a b : ℕ) :
    regularRightSum1 k a b = ∑ l ∈ Finset.Icc 1 1, regularRightTerm k a b l := by rfl

/-- Second block $R_2 := \sum_{\ell = 2}^{\ell_0 - 1} f_\ell(a, b)$ of the right sum $R$. -/
noncomputable def regularRightSum2 (k a b : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 2 (regularRightCut a b - 1), regularRightTerm k a b l
/-- Definitional unfolding of `regularRightSum2`. -/
theorem regularRightSum2_def (k a b : ℕ) :
    regularRightSum2 k a b =
      ∑ l ∈ Finset.Icc 2 (regularRightCut a b - 1), regularRightTerm k a b l := by rfl

/-- Third block $R_3 := \sum_{\ell = \ell_0}^a f_\ell(a, b)$ of the right sum $R$. -/
noncomputable def regularRightSum3 (k a b : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc (regularRightCut a b) a, regularRightTerm k a b l
/-- Definitional unfolding of `regularRightSum3`. -/
theorem regularRightSum3_def (k a b : ℕ) :
    regularRightSum3 k a b =
      ∑ l ∈ Finset.Icc (regularRightCut a b) a, regularRightTerm k a b l := by rfl

/-- Sub-block $R_{31} := \sum_{\ell = \ell_0}^{a - 2} f_\ell(a, b)$ of $R_3$. -/
noncomputable def regularRightSum31 (k a b : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc (regularRightCut a b) (a - 2), regularRightTerm k a b l
/-- Definitional unfolding of `regularRightSum31`. -/
theorem regularRightSum31_def (k a b : ℕ) :
    regularRightSum31 k a b =
      ∑ l ∈ Finset.Icc (regularRightCut a b) (a - 2), regularRightTerm k a b l := by rfl

/-- Sub-block $R_{32} := \sum_{\ell = a - 1}^{a - 1} f_\ell(a, b)$ of $R_3$. -/
noncomputable def regularRightSum32 (k a b : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc (a - 1) (a - 1), regularRightTerm k a b l
/-- Definitional unfolding of `regularRightSum32`. -/
theorem regularRightSum32_def (k a b : ℕ) :
    regularRightSum32 k a b =
      ∑ l ∈ Finset.Icc (a - 1) (a - 1), regularRightTerm k a b l := by rfl

/-- Sub-block $R_{33} := \sum_{\ell = a}^a f_\ell(a, b)$ of $R_3$. -/
noncomputable def regularRightSum33 (k a b : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc a a, regularRightTerm k a b l
/-- Definitional unfolding of `regularRightSum33`. -/
theorem regularRightSum33_def (k a b : ℕ) :
    regularRightSum33 k a b = ∑ l ∈ Finset.Icc a a, regularRightTerm k a b l := by rfl

private lemma sum_Icc_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {u v w : ℕ}
    (huv : u ≤ v + 1) (hvw : v ≤ w) :
    ∑ l ∈ Finset.Icc u w, f l =
      (∑ l ∈ Finset.Icc u v, f l) + ∑ l ∈ Finset.Icc (v + 1) w, f l := by
  have heq : Finset.Icc u w = Finset.Icc u v ∪ Finset.Icc (v + 1) w := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc u v) (Finset.Icc (v + 1) w) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [heq, Finset.sum_union hdisj]

private lemma two_le_regularRightCut {a b : ℕ} (ha : 9 ≤ a) (hb : 2 ≤ b) :
    2 ≤ regularRightCut a b := by
  rw [regularRightCut_def]; omega

/-- **Euler-recurrence $L + R$ decomposition**: for $k \ge 1$, $a \ge 1$, and $b \ge 1$,
$\Delta_k(a, b) = L + R$ in $\mathbb{R}$. -/
theorem realCast_regularBessenrodtOnoDiscr_eq_add {k a b : ℕ}
    (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (regularBessenrodtOnoDiscr k a b : ℝ) = regularLeftSum k a b + regularRightSum k a b := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp ha)
  have hab0 : ((a + b : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.add_pos_right a hb))
  have hrec_a : (regularCount k a : ℝ) =
      ∑ l ∈ Finset.Icc 1 a,
        (regularDivisorSum k l : ℝ) / (a : ℝ) * (regularCount k (a - l) : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (mul_regularCount_eq_sum_Icc hk a)
    simp only [Nat.cast_mul, Nat.cast_sum] at h
    rw [eq_comm, ← mul_right_inj' ha0, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ ha0]
  have hrec_ab : (regularCount k (a + b) : ℝ) =
      (∑ l ∈ Finset.Icc 1 a,
        (regularDivisorSum k l : ℝ) / ((a + b : ℕ) : ℝ) * (regularCount k (a + b - l) : ℝ)) +
      ∑ l ∈ Finset.Icc 1 b,
        (regularDivisorSum k (l + a) : ℝ) / ((a + b : ℕ) : ℝ) * (regularCount k (b - l) : ℝ) := by
    have hnat := mul_regularCount_eq_sum_Icc hk (a + b)
    rw [sum_Icc_split _ (by omega : 1 ≤ a + 1) (Nat.le_add_right a b)] at hnat
    have hshift : (∑ m ∈ Finset.Icc (a + 1) (a + b),
        regularDivisorSum k m * regularCount k (a + b - m)) =
        ∑ l ∈ Finset.Icc 1 b, regularDivisorSum k (l + a) * regularCount k (b - l) := by
      refine Finset.sum_bij (fun m _ ↦ m - a) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro l hl; rw [Finset.mem_Icc] at hl
        exact ⟨l + a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel l a⟩
      · intro m hm; rw [Finset.mem_Icc] at hm
        rw [Nat.sub_add_cancel (by omega : a ≤ m), show a + b - m = b - (m - a) by omega]
    rw [hshift] at hnat
    have h := congrArg (Nat.cast (R := ℝ)) hnat
    rw [Nat.cast_mul] at h
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at h
    have hab_cast : ((a + b : ℕ) : ℝ) * (regularCount k (a + b) : ℝ) =
        (∑ x ∈ Finset.Icc 1 a, (regularDivisorSum k x : ℝ) * (regularCount k (a + b - x) : ℝ)) +
        ∑ x ∈ Finset.Icc 1 b,
          (regularDivisorSum k (x + a) : ℝ) * (regularCount k (b - x) : ℝ) := by
      rwa [Nat.cast_add]
    rw [eq_comm, ← mul_right_inj' hab0, hab_cast, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ ?_ <;>
      rw [← mul_assoc, mul_div_cancel₀ _ hab0]
  rw [realCast_regularBessenrodtOnoDiscr, hrec_a, Finset.sum_mul, hrec_ab, regularLeftSum_def,
    regularRightSum_def]
  simp only [regularRightTerm_def, Finset.sum_sub_distrib]; ring

/-- Three-block decomposition $R = R_1 + R_2 + R_3$ for $a \ge 9$ and $b \ge 2$. -/
theorem regularRightSum_eq_add {a b : ℕ} (ha : 9 ≤ a) (hb : 2 ≤ b) (k : ℕ) :
    regularRightSum k a b =
      regularRightSum1 k a b + regularRightSum2 k a b + regularRightSum3 k a b := by
  have hcut2 : 2 ≤ regularRightCut a b := two_le_regularRightCut ha hb
  have hcut_le : regularRightCut a b ≤ a := Nat.sub_le _ _
  rw [regularRightSum_def, regularRightSum1_def, regularRightSum2_def, regularRightSum3_def,
    sum_Icc_split _ (by decide : 1 ≤ 1 + 1) (by omega : 1 ≤ a),
    sum_Icc_split _ (by omega : 2 ≤ (regularRightCut a b - 1) + 1)
      (by omega : regularRightCut a b - 1 ≤ a),
    Nat.sub_add_cancel (by omega : 1 ≤ regularRightCut a b), add_assoc]

/-- Sub-block decomposition $R_3 = R_{31} + R_{32} + R_{33}$ for $a \ge 9$ and $b \ge 2$. -/
theorem regularRightSum3_eq_add {a b : ℕ} (ha : 9 ≤ a) (hb : 2 ≤ b) (k : ℕ) :
    regularRightSum3 k a b =
      regularRightSum31 k a b + regularRightSum32 k a b + regularRightSum33 k a b := by
  have hcut2 : 2 ≤ regularRightCut a b := two_le_regularRightCut ha hb
  have ha2 : 2 ≤ a := hcut2.trans (Nat.sub_le _ _)
  have hcut_hi : regularRightCut a b ≤ a - 1 := by rw [regularRightCut_def]; omega
  rw [regularRightSum3_def, regularRightSum31_def, regularRightSum32_def, regularRightSum33_def,
    sum_Icc_split _ (by omega : regularRightCut a b ≤ (a - 2) + 1) (by omega : a - 2 ≤ a),
    show a - 2 + 1 = a - 1 by omega,
    sum_Icc_split _ (by omega : a - 1 ≤ (a - 1) + 1) (by omega : a - 1 ≤ a),
    show a - 1 + 1 = a by omega, add_assoc]

private lemma regularDivisorSum_div_le_one_add_log (k : ℕ) {m N : ℕ}
    (hm : 1 ≤ m) (hN : m ≤ N) :
    (regularDivisorSum k m : ℝ) / (N : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hm.trans hN)
  rw [div_le_iff₀ hN_pos]
  have hg := regularDivisorSum_le_mul_one_add_log k hm
  have hlog_le : 1 + Real.log (m : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    have := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hN); linarith
  have hlog_nn : 0 ≤ 1 + Real.log (m : ℝ) := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr hm); linarith
  linarith [mul_le_mul (Nat.cast_le.mpr hN) hlog_le hlog_nn (le_of_lt hN_pos)]

private lemma regularDivisorSum_div_lt_one_add_log (k : ℕ) {m N : ℕ}
    (hm : 1 ≤ m) (hN : m < N) :
    (regularDivisorSum k m : ℝ) / (N : ℝ) < 1 + Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hm.trans (le_of_lt hN))
  rw [div_lt_iff₀ hN_pos]
  have hg := regularDivisorSum_le_mul_one_add_log k hm
  have hlog_le : 1 + Real.log (m : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    have := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr (le_of_lt hN)); linarith
  have hlog_pos : 0 < 1 + Real.log (m : ℝ) := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr hm); linarith
  have hlt1 := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hN) hlog_pos
  have hle2 := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hN_pos)
  linarith

/-- Unconditional lower bound on the left sum $L$: for $k \ge 2$, $a \ge 1$, and $b \ge 2$,
$-b\,p_k(b)\,(1 + \ln(a + b)) < L$. -/
theorem regularLeftSum_gt {k a b : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    -(b : ℝ) * (regularCount k b : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) <
      regularLeftSum k a b := by
  rw [regularLeftSum_def]
  have hlog_pos : 0 < 1 + Real.log ((a + b : ℕ) : ℝ) := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ a + b)); linarith
  have hsum_lt :
      (∑ l ∈ Finset.Icc 1 b,
        (regularDivisorSum k (l + a) : ℝ) / ((a + b : ℕ) : ℝ) * (regularCount k (b - l) : ℝ)) <
      ∑ _l ∈ Finset.Icc 1 b,
        (regularCount k b : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) := by
    refine Finset.sum_lt_sum (fun l hl ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    · have hl_le : l ≤ b := (Finset.mem_Icc.mp hl).2
      have hdiv := regularDivisorSum_div_le_one_add_log k
        (Nat.le_trans ha (Nat.le_add_left a l)) (by omega : l + a ≤ a + b)
      have hp_le : (regularCount k (b - l) : ℝ) ≤ (regularCount k b : ℝ) :=
        Nat.cast_le.mpr (monotone_regularCount hk (Nat.sub_le b l))
      linarith [mul_le_mul hdiv hp_le (Nat.cast_nonneg _) (le_of_lt hlog_pos)]
    · have hdiv := regularDivisorSum_div_lt_one_add_log k
        (Nat.le_trans ha (Nat.le_add_left a 1)) (by omega : 1 + a < a + b)
      have hp_pos : (0 : ℝ) < (regularCount k (b - 1) : ℝ) :=
        Nat.cast_pos.mpr (regularCount_pos hk (b - 1))
      have hp_le : (regularCount k (b - 1) : ℝ) ≤ (regularCount k b : ℝ) :=
        Nat.cast_le.mpr (monotone_regularCount hk (Nat.sub_le b 1))
      linarith [mul_lt_mul_of_pos_right hdiv hp_pos,
        mul_le_mul_of_nonneg_left hp_le (le_of_lt hlog_pos)]
  rw [Finset.sum_const, Nat.card_Icc, show b + 1 - 1 = b by omega, nsmul_eq_mul] at hsum_lt
  linarith

private lemma partitionCount_eight : partitionCount 8 = 22 := by
  rw [partitionCount_eq_weightedPartitionCompute]; decide

private lemma compute_nine_le_mul_table :
    ∀ p ∈ Finset.Icc 4 10 ×ˢ Finset.Icc 2 7,
      Combinatorics.weightedPartitionCompute (regularWeight p.1) 9 ≤
        Combinatorics.weightedPartitionCompute (regularWeight p.1) (9 - p.2) *
          Combinatorics.weightedPartitionCompute (regularWeight p.1) p.2 := by
  decide

private lemma regularCount_nine_le_mul {k b : ℕ} (hk : 4 ≤ k) (hb2 : 2 ≤ b) (hb7 : b ≤ 7) :
    regularCount k 9 ≤ regularCount k (9 - b) * regularCount k b := by
  by_cases hk10 : k ≤ 10
  · rw [regularCount_eq_weightedPartitionCompute, regularCount_eq_weightedPartitionCompute,
      regularCount_eq_weightedPartitionCompute]
    exact compute_nine_le_mul_table (k, b)
      (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hk10⟩, Finset.mem_Icc.mpr ⟨hb2, hb7⟩⟩)
  · rw [regularCount_eq_partitionCount_of_lt (by omega : 9 < k),
      regularCount_eq_partitionCount_of_lt (by omega : 9 - b < k),
      regularCount_eq_partitionCount_of_lt (by omega : b < k),
      ← regularCount_eq_partitionCount_of_lt (by decide : 9 < 10),
      ← regularCount_eq_partitionCount_of_lt (by omega : 9 - b < 10),
      ← regularCount_eq_partitionCount_of_lt (by omega : b < 10),
      regularCount_eq_weightedPartitionCompute, regularCount_eq_weightedPartitionCompute,
      regularCount_eq_weightedPartitionCompute]
    exact compute_nine_le_mul_table (10, b)
      (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
        Finset.mem_Icc.mpr ⟨hb2, hb7⟩⟩)

/-- Unconditional lower bound on $R_{31}$: for $k \ge 4$, $a \ge 9$, and $b \ge 2$,
$5\,(4 - p_\infty(8))\,(1 + \ln a) < R_{31}$. -/
theorem regularRightSum31_gt {k a b : ℕ} (hk : 4 ≤ k) (ha : 9 ≤ a) (hb : 2 ≤ b) :
    5 * (4 - (partitionCount 8 : ℝ)) * (1 + Real.log (a : ℝ)) < regularRightSum31 k a b := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < 1 + Real.log (a : ℝ) := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ a)); linarith
  have hp8_neg : 4 - (partitionCount 8 : ℝ) < 0 := by
    rw [partitionCount_eight]; push_cast; norm_num
  by_cases hb8 : 8 ≤ b
  · have hcut : regularRightCut a b = a - 1 := by rw [regularRightCut_def]; omega
    rw [regularRightSum31_def, hcut, Finset.Icc_eq_empty (by omega : ¬ a - 1 ≤ a - 2),
      Finset.sum_empty]
    exact mul_neg_of_neg_of_pos (by linarith) hlog_pos
  · have hb7 : b ≤ 7 := by omega
    let l₀ := regularRightCut a b
    have hl₀_eq : l₀ = a - (9 - b) := by
      change regularRightCut a b = _; rw [regularRightCut_def]; omega
    have hl₀_ge2 : 2 ≤ l₀ := two_le_regularRightCut ha hb
    rw [regularRightSum31_def,
      sum_Icc_split _ (Nat.le_succ l₀) (by omega : l₀ ≤ a - 2), Finset.Icc_self,
      Finset.sum_singleton]
    have hfirst_pos : 0 < regularRightTerm k a b l₀ := by
      rw [regularRightTerm_def, show a - l₀ = 9 - b by omega, show a + b - l₀ = 9 by omega]
      have hg_pos : (0 : ℝ) < (regularDivisorSum k l₀ : ℝ) :=
        Nat.cast_pos.mpr (one_le_regularDivisorSum (by omega) (by omega))
      have hp9_pos : (0 : ℝ) < (regularCount k 9 : ℝ) :=
        Nat.cast_pos.mpr (regularCount_pos (by omega) 9)
      have hp9_le : (regularCount k 9 : ℝ) ≤
          (regularCount k (9 - b) : ℝ) * (regularCount k b : ℝ) := by
        exact_mod_cast regularCount_nine_le_mul hk hb hb7
      have hdiv_lt : (regularDivisorSum k l₀ : ℝ) / ((a + b : ℕ) : ℝ) <
          (regularDivisorSum k l₀ : ℝ) / (a : ℝ) :=
        div_lt_div_of_pos_left hg_pos ha_pos (Nat.cast_lt.mpr (by omega : a < a + b))
      linarith [mul_lt_mul_of_pos_right hdiv_lt hp9_pos,
        mul_le_mul_of_nonneg_left hp9_le (show 0 ≤ (regularDivisorSum k l₀ : ℝ) / (a : ℝ) by
          positivity)]
    have hpk2 : regularCount k 2 = 2 := by
      rw [regularCount_two (by omega : 2 ≤ k), ite_eq_right (by omega : ¬ k = 2)]
    have hpkb_ge2 : (2 : ℝ) ≤ (regularCount k b : ℝ) := by
      exact_mod_cast (hpk2 ▸ monotone_regularCount (by omega) hb : 2 ≤ regularCount k b)
    have htail_ge : 5 * (4 - (partitionCount 8 : ℝ)) * (1 + Real.log (a : ℝ)) ≤
        ∑ l ∈ Finset.Icc (l₀ + 1) (a - 2), regularRightTerm k a b l := by
      have hterm_ge : ∀ l ∈ Finset.Icc (l₀ + 1) (a - 2),
          (4 - (partitionCount 8 : ℝ)) * (1 + Real.log (a : ℝ)) ≤
            regularRightTerm k a b l := fun l hl ↦ by
        obtain ⟨hl_lo, hl_hi⟩ := Finset.mem_Icc.mp hl
        have hp_al : (2 : ℝ) ≤ (regularCount k (a - l) : ℝ) := by
          exact_mod_cast (hpk2 ▸ monotone_regularCount (by omega) (by omega : 2 ≤ a - l) :
            2 ≤ regularCount k (a - l))
        have hprod_ge4 : (4 : ℝ) ≤ (regularCount k (a - l) : ℝ) * (regularCount k b : ℝ) := by
          nlinarith
        have hp_abl : (regularCount k (a + b - l) : ℝ) ≤ (partitionCount 8 : ℝ) := by
          exact_mod_cast (monotone_regularCount (by omega) (by omega : a + b - l ≤ 8)).trans
            (regularCount_le_partitionCount k 8)
        have hdiv_le : (regularDivisorSum k l : ℝ) / ((a + b : ℕ) : ℝ) ≤
            (regularDivisorSum k l : ℝ) / (a : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha_pos
            (Nat.cast_le.mpr (Nat.le_add_right a b))
        have hpos_div : 0 ≤ (regularDivisorSum k l : ℝ) / (a : ℝ) := by positivity
        have hstep1 : (regularDivisorSum k l : ℝ) / (a : ℝ) *
            (4 - (partitionCount 8 : ℝ)) ≤ regularRightTerm k a b l := by
          rw [regularRightTerm_def]
          linarith [mul_le_mul hdiv_le hp_abl (Nat.cast_nonneg _) hpos_div,
            mul_le_mul_of_nonneg_left hprod_ge4 hpos_div]
        have hgl_div_le := regularDivisorSum_div_le_one_add_log k (by omega : 1 ≤ l)
          (by omega : l ≤ a)
        exact (by nlinarith : (4 - (partitionCount 8 : ℝ)) * (1 + Real.log (a : ℝ)) ≤
          (regularDivisorSum k l : ℝ) / (a : ℝ) * (4 - (partitionCount 8 : ℝ))).trans hstep1
      have hcard_le : (#(Finset.Icc (l₀ + 1) (a - 2)) : ℝ) ≤ 5 := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : a - 2 + 1 - (l₀ + 1) ≤ 5)
      have hprod_neg : (4 - (partitionCount 8 : ℝ)) * (1 + Real.log (a : ℝ)) ≤ 0 :=
        le_of_lt (mul_neg_of_neg_of_pos hp8_neg hlog_pos)
      calc 5 * (4 - (partitionCount 8 : ℝ)) * (1 + Real.log (a : ℝ))
          = 5 * ((4 - (partitionCount 8 : ℝ)) * (1 + Real.log (a : ℝ))) := mul_assoc _ _ _
        _ ≤ (#(Finset.Icc (l₀ + 1) (a - 2)) : ℝ) *
              ((4 - (partitionCount 8 : ℝ)) * (1 + Real.log (a : ℝ))) :=
            mul_le_mul_of_nonpos_right hcard_le hprod_neg
        _ = ∑ _l ∈ Finset.Icc (l₀ + 1) (a - 2),
              (4 - (partitionCount 8 : ℝ)) * (1 + Real.log (a : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ l ∈ Finset.Icc (l₀ + 1) (a - 2), regularRightTerm k a b l :=
            Finset.sum_le_sum hterm_ge
    linarith

/-- Unconditional lower bound on $R_{32}$: for $k \ge 2$, $a \ge 2$, and $b \ge 1$,
$-p_k(b)\,(1 + \ln a) < R_{32}$. -/
theorem regularRightSum32_gt {k a b : ℕ} (hk : 2 ≤ k) (ha : 2 ≤ a) (hb : 1 ≤ b) :
    -(regularCount k b : ℝ) * (1 + Real.log (a : ℝ)) < regularRightSum32 k a b := by
  rw [regularRightSum32_def, Finset.Icc_self, Finset.sum_singleton, regularRightTerm_def,
    show a - (a - 1) = 1 by omega, show a + b - (a - 1) = b + 1 by omega,
    regularCount_one hk, Nat.cast_one, mul_one]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_pos : (0 : ℝ) < (regularDivisorSum k (a - 1) : ℝ) :=
    Nat.cast_pos.mpr (one_le_regularDivisorSum hk (by omega))
  have hpb_pos : (0 : ℝ) < (regularCount k b : ℝ) := Nat.cast_pos.mpr (regularCount_pos hk b)
  have hdoub : (regularCount k (b + 1) : ℝ) ≤ 2 * (regularCount k b : ℝ) := by
    exact_mod_cast regularCount_succ_le_two_mul hk hb
  have hdiv_lt : (regularDivisorSum k (a - 1) : ℝ) / ((a + b : ℕ) : ℝ) <
      (regularDivisorSum k (a - 1) : ℝ) / (a : ℝ) :=
    div_lt_div_of_pos_left hg_pos ha_pos (Nat.cast_lt.mpr (by omega : a < a + b))
  have hsub_lt : (regularDivisorSum k (a - 1) : ℝ) / ((a + b : ℕ) : ℝ) *
      (regularCount k (b + 1) : ℝ) <
      (regularDivisorSum k (a - 1) : ℝ) / (a : ℝ) * (2 * (regularCount k b : ℝ)) :=
    (mul_le_mul_of_nonneg_left hdoub (by positivity)).trans_lt
      (mul_lt_mul_of_pos_right hdiv_lt (by positivity))
  have hg_div_lt := regularDivisorSum_div_lt_one_add_log k (by omega : 1 ≤ a - 1)
    (by omega : a - 1 < a)
  linarith [mul_lt_mul_of_pos_right hg_div_lt hpb_pos]

/-- Nonnegativity of $R_{33}$ for all $k, a, b \in \mathbb{N}$. -/
theorem regularRightSum33_nonneg (k a b : ℕ) : 0 ≤ regularRightSum33 k a b := by
  rw [regularRightSum33_def, Finset.Icc_self, Finset.sum_singleton, regularRightTerm_def,
    Nat.sub_self, regularCount_zero, Nat.cast_one, mul_one, Nat.add_sub_cancel_left]
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [regularDivisorSum_zero]
  · have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
    have hdiv_le : (regularDivisorSum k a : ℝ) / ((a + b : ℕ) : ℝ) ≤
        (regularDivisorSum k a : ℝ) / (a : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha_pos
        (Nat.cast_le.mpr (Nat.le_add_right a b))
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg _))

/-- Unconditional lower bound on $R_3 = R_{31} + R_{32} + R_{33}$: for $k \ge 4$, $a \ge 9$, and
$b \ge 2$, $-23\,b\,p_k(b)\,(1 + \ln(a + b)) < R_3$. -/
theorem regularRightSum3_gt {k a b : ℕ} (hk : 4 ≤ k) (ha : 9 ≤ a) (hb : 2 ≤ b) :
    -23 * (b : ℝ) * (regularCount k b : ℝ) * (1 + Real.log ((a + b : ℕ) : ℝ)) <
      regularRightSum3 k a b := by
  rw [regularRightSum3_eq_add ha hb k]
  have h31 := regularRightSum31_gt hk ha hb
  have h32 := regularRightSum32_gt (by omega : 2 ≤ k) (by omega : 2 ≤ a) (by omega : 1 ≤ b)
  have h33 := regularRightSum33_nonneg k a b
  rw [partitionCount_eight] at h31; push_cast at h31
  have hpk2 : regularCount k 2 = 2 := by
    rw [regularCount_two (by omega : 2 ≤ k), ite_eq_right (by omega : ¬ k = 2)]
  have hpb_ge2 : (2 : ℝ) ≤ (regularCount k b : ℝ) := by
    exact_mod_cast (hpk2 ▸ monotone_regularCount (by omega) hb : 2 ≤ regularCount k b)
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := Nat.ofNat_le_cast.mpr hb
  have hlog_pos : 0 < 1 + Real.log (a : ℝ) := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ a)); linarith
  have hlog_lt : 1 + Real.log (a : ℝ) < 1 + Real.log ((a + b : ℕ) : ℝ) := by
    have := Real.log_lt_log (Nat.cast_pos.mpr (by omega : 0 < a))
      (Nat.cast_lt.mpr (by omega : a < a + b))
    linarith
  have hcoef : 90 + (regularCount k b : ℝ) ≤ 23 * (b : ℝ) * (regularCount k b) := by nlinarith
  have hstep1 := mul_le_mul_of_nonneg_right
    (show -(23 * (b : ℝ) * (regularCount k b : ℝ)) ≤ -(90 + (regularCount k b : ℝ)) by linarith)
    (le_of_lt hlog_pos)
  have hstep2 := mul_lt_mul_of_pos_left hlog_lt
    (show 0 < 23 * (b : ℝ) * (regularCount k b : ℝ) by positivity)
  linarith

end Papers.arxiv_2406_10987
