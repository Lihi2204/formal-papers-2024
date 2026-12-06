module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael P. May, "Application of the
   Inclusion-Exclusion Principle to Prime Number Subsequences", arXiv:2402.13214 (v1),
   https://arxiv.org/abs/2402.13214, DOI: https://doi.org/10.29020/nybg.ejpam.v17i1.4979.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13214.Superprimes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorization.Defs

/-!
# Heuristic Densities, Legendre Inclusion-Exclusion Sieve, and Density Ratios

This module formalizes Section 2, Section 4, and the Lemma of Section 5 of Michael P. May,
*Application of the Inclusion-Exclusion Principle to Prime Number Subsequences*
(`arXiv:2402.13214v1`).

## Main declarations

- `Papers.«arxiv-2402.13214».heuristicDensity1`,
  `Papers.«arxiv-2402.13214».heuristicDensity2`: heuristic asymptotic densities
  $d'(y) = (\ln y + 1)^{-1}$ and $d''(y) = (\ln y (\ln y + 1))^{-1}$ of $\mathbb{P}'$ and
  $\mathbb{P}''$ (Eqs. 6–7).
- `Papers.«arxiv-2402.13214».hasSum_altGeomSeries`,
  `Papers.«arxiv-2402.13214».hasSum_densitySeries1`,
  `Papers.«arxiv-2402.13214».hasSum_densitySeries2`,
  `Papers.«arxiv-2402.13214».tsum_densitySeries1_inv_log`,
  `Papers.«arxiv-2402.13214».tsum_densitySeries2_inv_log`: alternating geometric generating
  functions and their evaluation at $x = 1 / \ln y$.
- `Papers.«arxiv-2402.13214».unsiftedCount`: Legendre sieve count $A(x, r)$ of integers
  $1 < n \le x$ indivisible by $p_1, \dots, p_r$.
- `Papers.«arxiv-2402.13214».primeCounting_le_add_unsiftedCount`,
  `Papers.«arxiv-2402.13214».one_add_unsiftedCount_eq_inclusion_exclusion`,
  `Papers.«arxiv-2402.13214».primeCounting_le_inclusion_exclusion`: exact inclusion-exclusion
  identity on $\{1, \dots, \lfloor x \rfloor\}$ (repaired Eq. 8) and upper bound for $\pi(x)$
  (Eq. 9).
- `Papers.«arxiv-2402.13214».prod_one_sub_inv_prime_lt_inv_log`: Theorem 1,
  $\prod_{p \le x} (1 - 1/p) < 1 / \ln x$ for $x \ge 2$, and corollary
  `Papers.«arxiv-2402.13214».primeCounting_le_add_div_log_nthPrime` (Eq. 10).
- `Papers.«arxiv-2402.13214».prod_one_sub_inv_prime_split`,
  `Papers.«arxiv-2402.13214».densityRatio2`,
  `Papers.«arxiv-2402.13214».densityRatio1`,
  `Papers.«arxiv-2402.13214».densityRatio2_add_densityRatio1`,
  `Papers.«arxiv-2402.13214».rpow_log_split`: product splitting over $\mathbb{P}'$ and
  $\mathbb{P}''$ (Eq. 11), the Section 5 Lemma $j + k = 1$, and logarithmic exponent
  splitting (Eqs. 12–13).

## Source correspondence

- `EJPAM_4979.tex` (`arXiv:2402.13214v1`):
  - Section 2 (`lines 201–299`): Eqs. (6), (7), and average gaps $g' = 1/d'$, $g'' = 1/d''$.
  - Section 4 (`lines 318–393`): Eq. (8), Eq. (9), Theorem 1, and Eq. (10).
  - Section 5 (`lines 396–464`): Eq. (11), Eq. (12), Eq. (13), and the Lemma ($j + k = 1$).
-/

public section

open Finset Set

namespace Papers.arxiv_2402_13214

/-! ### 1. Alternating Geometric Series and Heuristic Densities (Section 2) -/

/-- Heuristic asymptotic density $d'(y) = \frac{1}{\ln y + 1}$ of the prime subsequence
$\mathbb{P}'$ (Section 2, Eq. 6). -/
@[nolint defsWithUnderscore]
noncomputable def heuristicDensity1 (y : ℝ) : ℝ :=
  1 / (Real.log y + 1)

/-- Definitional unfolding of `heuristicDensity1`. -/
lemma heuristicDensity1_def (y : ℝ) : heuristicDensity1 y = 1 / (Real.log y + 1) := by
  rfl

/-- Heuristic asymptotic density $d''(y) = \frac{1}{\ln y (\ln y + 1)}$ of the prime subsequence
$\mathbb{P}''$ (Section 2, Eq. 7). -/
@[nolint defsWithUnderscore]
noncomputable def heuristicDensity2 (y : ℝ) : ℝ :=
  1 / (Real.log y * (Real.log y + 1))

/-- Definitional unfolding of `heuristicDensity2`. -/
lemma heuristicDensity2_def (y : ℝ) :
    heuristicDensity2 y = 1 / (Real.log y * (Real.log y + 1)) := by
  rfl

/-- Alternating geometric series $S(x) = \sum_{k=0}^\infty (-1)^k x^k = \frac{1}{1+x}$
for $|x| < 1$ (Section 2). -/
theorem hasSum_altGeomSeries {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * x ^ k) (1 / (1 + x)) := by
  have hnorm : ‖-x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg]
    exact hx
  have hgeom := hasSum_geometric_of_norm_lt_one hnorm
  have hterm : (fun k : ℕ ↦ (-x) ^ k) = fun k : ℕ ↦ (-1 : ℝ) ^ k * x ^ k := by
    ext k
    exact neg_pow x k
  have hsum : (1 - -x)⁻¹ = 1 / (1 + x) := by
    rw [sub_neg_eq_add, one_div]
  rwa [hterm, hsum] at hgeom

/-- Generating series $T'(x) = 1 - S(x) = \sum_{k=0}^\infty (-1)^k x^{k+1} = \frac{x}{1+x}$
for $|x| < 1$ (Section 2). -/
theorem hasSum_densitySeries1 {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * x ^ (k + 1)) (x / (1 + x)) := by
  have hmul := (hasSum_altGeomSeries hx).mul_left x
  have hterm :
      (fun k : ℕ ↦ x * ((-1 : ℝ) ^ k * x ^ k)) = fun k : ℕ ↦ (-1 : ℝ) ^ k * x ^ (k + 1) := by
    ext k
    rw [pow_succ']
    ring
  have hsum : x * (1 / (1 + x)) = x / (1 + x) := by
    ring
  rwa [hterm, hsum] at hmul

/-- Generating series $T''(x) = S(x) - (1 - x) = \sum_{k=0}^\infty (-1)^k x^{k+2} =
\frac{x^2}{1+x}$ for $|x| < 1$ (Section 2). -/
theorem hasSum_densitySeries2 {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * x ^ (k + 2)) (x ^ 2 / (1 + x)) := by
  have hmul := (hasSum_altGeomSeries hx).mul_left (x ^ 2)
  have hterm :
      (fun k : ℕ ↦ x ^ 2 * ((-1 : ℝ) ^ k * x ^ k)) =
        fun k : ℕ ↦ (-1 : ℝ) ^ k * x ^ (k + 2) := by
    ext k
    rw [pow_add]
    ring
  have hsum : x ^ 2 * (1 / (1 + x)) = x ^ 2 / (1 + x) := by
    ring
  rwa [hterm, hsum] at hmul

/-- Helper: for $e < y$, $|1 / \ln y| < 1$. -/
private lemma abs_one_div_log_lt_one {y : ℝ} (hy : Real.exp 1 < y) :
    |1 / Real.log y| < 1 := by
  have hlog1 : 1 < Real.log y := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hy
  have hpos : 0 < 1 / Real.log y := by positivity
  rw [abs_of_pos hpos, div_lt_one (by linarith)]
  exact hlog1

/-- Equation (6): for $y > e$, the alternating superprime density series evaluates to
$d'(y) = \frac{1}{\ln y + 1}$. -/
theorem tsum_densitySeries1_inv_log {y : ℝ} (hy : Real.exp 1 < y) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (1 / Real.log y) ^ (k + 1)) = heuristicDensity1 y := by
  have hlog1 : 1 < Real.log y := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hy
  have hne0 : Real.log y ≠ 0 := by linarith
  have hne1 : Real.log y + 1 ≠ 0 := by linarith
  rw [(hasSum_densitySeries1 (abs_one_div_log_lt_one hy)).tsum_eq, heuristicDensity1_def]
  field_simp

/-- Equation (7): for $y > e$, the alternating superprime density series evaluates to
$d''(y) = \frac{1}{\ln y (\ln y + 1)}$. -/
theorem tsum_densitySeries2_inv_log {y : ℝ} (hy : Real.exp 1 < y) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * (1 / Real.log y) ^ (k + 2)) = heuristicDensity2 y := by
  have hlog1 : 1 < Real.log y := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hy
  have hne0 : Real.log y ≠ 0 := by linarith
  have hne1 : Real.log y + 1 ≠ 0 := by linarith
  rw [(hasSum_densitySeries2 (abs_one_div_log_lt_one hy)).tsum_eq, heuristicDensity2_def]
  field_simp

/-- Heuristic average gap $g'(y) = 1 / d'(y) = \ln y + 1$ for $\mathbb{P}'$ (Section 2). -/
theorem inv_heuristicDensity1 (y : ℝ) : (heuristicDensity1 y)⁻¹ = Real.log y + 1 := by
  simp [heuristicDensity1_def]

/-- Heuristic average gap $g''(y) = 1 / d''(y) = \ln y (\ln y + 1)$ for $\mathbb{P}''$
(Section 2). -/
theorem inv_heuristicDensity2 (y : ℝ) :
    (heuristicDensity2 y)⁻¹ = Real.log y * (Real.log y + 1) := by
  simp [heuristicDensity2_def]

/-! ### 2. Legendre Inclusion-Exclusion Sieve and Theorem 1 (Section 4) -/

/-- The Legendre sieve count $A(x, r)$ of integers $1 < n \le x$ not divisible by any of the
first $r$ primes $p_1, \dots, p_r$ (Section 4). -/
@[nolint defsWithUnderscore]
noncomputable def unsiftedCount (x : ℝ) (r : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioc 1 ⌊x⌋₊).filter (fun n ↦ ∀ i ∈ Finset.Icc 1 r, ¬ nthPrimeOne i ∣ n)).card

/-- Definitional unfolding of `unsiftedCount`. -/
lemma unsiftedCount_def (x : ℝ) (r : ℕ) :
    unsiftedCount x r = by
      classical
      exact ((Finset.Ioc 1 ⌊x⌋₊).filter
        (fun n ↦ ∀ i ∈ Finset.Icc 1 r, ¬ nthPrimeOne i ∣ n)).card := by
  rfl

/-- Section 4 sieve inequality $\pi(x) \le r + A(x, r)$ (which holds unconditionally for all
$x \in \mathbb{R}$ and $r \in \mathbb{N}$ since every prime $\le x$ is either among
$p_1, \dots, p_r$ or indivisible by all of them). -/
theorem primeCounting_le_add_unsiftedCount (x : ℝ) (r : ℕ) :
    Nat.primeCounting ⌊x⌋₊ ≤ r + unsiftedCount x r := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting, unsiftedCount_def]
  set S₁ : Finset ℕ := (Finset.Icc 1 r).image nthPrimeOne
  have hsub :
      Nat.primesLE ⌊x⌋₊ ⊆
        S₁ ∪ (Finset.Ioc 1 ⌊x⌋₊).filter (fun n ↦ ∀ i ∈ Finset.Icc 1 r, ¬ nthPrimeOne i ∣ n) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    rw [Finset.mem_union]
    by_cases hpS₁ : p ∈ S₁
    · exact Or.inl hpS₁
    · right
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hp.2.one_lt, hp.1⟩, fun i hi hdvd ↦ hpS₁ ?_⟩
      rw [Finset.mem_image]
      refine ⟨i, hi, ?_⟩
      exact (Nat.prime_dvd_prime_iff_eq (prime_nthPrimeOne i) hp.2).mp hdvd
  have hS₁_card : S₁.card ≤ r := by
    calc S₁.card ≤ (Finset.Icc 1 r).card := Finset.card_image_le
      _ = r := by rw [Nat.card_Icc]; omega
  calc (Nat.primesLE ⌊x⌋₊).card
      ≤ (S₁ ∪ (Finset.Ioc 1 ⌊x⌋₊).filter
          (fun n ↦ ∀ i ∈ Finset.Icc 1 r, ¬ nthPrimeOne i ∣ n)).card :=
        Finset.card_le_card hsub
    _ ≤ S₁.card + ((Finset.Ioc 1 ⌊x⌋₊).filter
          (fun n ↦ ∀ i ∈ Finset.Icc 1 r, ¬ nthPrimeOne i ∣ n)).card :=
        Finset.card_union_le _ _
    _ ≤ r + ((Finset.Ioc 1 ⌊x⌋₊).filter
          (fun n ↦ ∀ i ∈ Finset.Icc 1 r, ¬ nthPrimeOne i ∣ n)).card :=
        Nat.add_le_add_right hS₁_card _

/-- Helper: a prime `p` coprime to every factor `nthPrimeOne i` (`i ∈ s`) is coprime to their
product. -/
private lemma coprime_prod_nthPrimeOne {p : ℕ} {s : Finset ℕ}
    (hs : ∀ i ∈ s, Nat.Coprime p (nthPrimeOne i)) :
    Nat.Coprime p (∏ i ∈ s, nthPrimeOne i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.Coprime.mul_right (hs a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))

/-- Helper: for $S \subseteq [1, r]$, $\prod_{i \in S} p_i \mid n$ if and only if $p_i \mid n$
for every $i \in S$. -/
private lemma prod_nthPrimeOne_dvd_iff {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) {n : ℕ} :
    (∏ i ∈ S, nthPrimeOne i) ∣ n ↔ ∀ i ∈ S, nthPrimeOne i ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha1 : 1 ≤ a := hS a (Finset.mem_insert_self a s)
    have hs1 : ∀ i ∈ s, 1 ≤ i := fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.forall_mem_insert, ← ih hs1]
    constructor
    · intro hdvd
      exact ⟨dvd_trans (dvd_mul_right _ _) hdvd, dvd_trans (dvd_mul_left _ _) hdvd⟩
    · rintro ⟨hda, hds⟩
      have hcop : Nat.Coprime (nthPrimeOne a) (∏ i ∈ s, nthPrimeOne i) := by
        refine coprime_prod_nthPrimeOne fun i hi ↦ ?_
        rw [Nat.coprime_primes (prime_nthPrimeOne a) (prime_nthPrimeOne i)]
        intro heq
        have hai : a = i := nthPrimeOne_strictMonoOn.injOn ha1 (hs1 i hi) heq
        exact ha (hai ▸ hi)
      exact hcop.mul_dvd_of_dvd_of_dvd hda hds

/-- Helper: number of multiples of $d > 0$ in $\{1, \dots, M\}$ equals $M / d$. -/
private lemma card_filter_dvd_Icc_one (M d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 M).filter (fun n ↦ d ∣ n)).card = M / d := by
  have heq : (Finset.Icc 1 M).filter (fun n ↦ d ∣ n) = (Finset.Icc 1 (M / d)).image (d * ·) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnM⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        omega
      · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hkM⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · exact Nat.mul_pos hd hk1
      · calc d * k ≤ d * (M / d) := Nat.mul_le_mul_left d hkM
          _ ≤ M := Nat.mul_div_le M d
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Icc]
  simp

/-- Exact Inclusion-Exclusion identity on $\{1, \dots, \lfloor x \rfloor\}$ (repaired Eq. 8,
accounting for $1 \in \{1, \dots, \lfloor x \rfloor\}$):
$1 + A(x, r) = \sum_{S \subseteq \{1, \dots, r\}} (-1)^{|S|} \lfloor x / \prod_{i \in S} p_i
\rfloor$. -/
theorem one_add_unsiftedCount_eq_inclusion_exclusion (x : ℝ) (hx : 1 ≤ x) (r : ℕ) :
    (1 + unsiftedCount x r : ℤ) =
      ∑ S ∈ (Finset.Icc 1 r).powerset,
        (-1 : ℤ) ^ S.card * ⌊x / (∏ i ∈ S, (nthPrimeOne i : ℝ))⌋ := by
  classical
  have hx0 : 0 ≤ x := by linarith
  have hfloor1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hIcc_split : Finset.Icc 1 ⌊x⌋₊ = insert 1 (Finset.Ioc 1 ⌊x⌋₊) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have h1_notMem : (1 : ℕ) ∉ Finset.Ioc 1 ⌊x⌋₊ := by simp
  have h1_pred : ∀ i ∈ Finset.Icc 1 r, ¬ nthPrimeOne i ∣ 1 := fun i _ ↦
    (prime_nthPrimeOne i).not_dvd_one
  have hcard1 :
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ∀ i ∈ Finset.Icc 1 r, ¬ nthPrimeOne i ∣ n)).card =
        1 + unsiftedCount x r := by
    rw [hIcc_split, Finset.filter_insert]
    split_ifs
    rw [Finset.card_insert_of_notMem, unsiftedCount_def]
    · omega
    · simp [h1_notMem]
  have hcard1_int :
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ ∀ i ∈ Finset.Icc 1 r, ¬ nthPrimeOne i ∣ n)).card : ℤ) =
        (1 : ℤ) + (unsiftedCount x r : ℤ) := by
    exact_mod_cast hcard1
  have hind_sum :
      (1 + unsiftedCount x r : ℤ) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ∏ i ∈ Finset.Icc 1 r, (-(if nthPrimeOne i ∣ n then (1 : ℤ) else 0) + 1) := by
    rw [← hcard1_int, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hn
    · rw [Nat.cast_one]
      symm
      refine Finset.prod_eq_one fun i hi ↦ ?_
      simp [hn i hi]
    · rw [Nat.cast_zero]
      push Not at hn
      obtain ⟨i, hi, hdvd⟩ := hn
      symm
      refine Finset.prod_eq_zero hi ?_
      simp [hdvd]
  rw [hind_sum]
  have hexpand :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∏ i ∈ Finset.Icc 1 r, (-(if nthPrimeOne i ∣ n then (1 : ℤ) else 0) + 1)) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ S ∈ (Finset.Icc 1 r).powerset,
          (-1 : ℤ) ^ S.card * (if (∏ i ∈ S, nthPrimeOne i) ∣ n then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hS1 : ∀ i ∈ S, 1 ≤ i := fun i hi ↦ (Finset.mem_Icc.mp (Finset.mem_powerset.mp hS hi)).1
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
    congr 1
    have hdvd_iff := prod_nthPrimeOne_dvd_iff hS1 (n := n)
    split_ifs with h1
    · have h2 := hdvd_iff.mp h1
      exact Finset.prod_eq_one fun i hi ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (h2 i hi) h)
    · have h2 : ¬ ∀ i ∈ S, nthPrimeOne i ∣ n := fun hall ↦ h1 (hdvd_iff.mpr hall)
      push Not at h2
      obtain ⟨i, hi, hndvd⟩ := h2
      exact Finset.prod_eq_zero hi (ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd))
  rw [hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  set D : ℕ := ∏ i ∈ S, nthPrimeOne i
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (prime_nthPrimeOne i).pos
  have hsum_card :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if D ∣ n then (1 : ℤ) else 0)) =
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ D ∣ n)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_card, card_filter_dvd_Icc_one ⌊x⌋₊ D hD_pos]
  have hcast : ((∏ i ∈ S, (nthPrimeOne i : ℝ))) = (D : ℝ) := by
    simp [D, Nat.cast_prod]
  rw [hcast, Int.floor_div_natCast, ← Int.natCast_floor_eq_floor hx0, Int.natCast_ediv]

/-- Equation (9): Inclusion-Exclusion upper bound
$\pi(x) \le r + x \prod_{i=1}^r (1 - 1/p_i) + 2^r$ for all $x \ge 1$ and $r \in \mathbb{N}$. -/
theorem primeCounting_le_inclusion_exclusion {x : ℝ} (hx : 1 ≤ x) (r : ℕ) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      r + x * ∏ i ∈ Finset.Icc 1 r, (1 - 1 / (nthPrimeOne i : ℝ)) + (2 : ℝ) ^ r := by
  have h1 : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ r + (1 + unsiftedCount x r : ℤ) := by
    have hnat := primeCounting_le_add_unsiftedCount x r
    have hreal : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (r : ℝ) + (unsiftedCount x r : ℝ) := by
      exact_mod_cast hnat
    push_cast
    linarith
  have hie :
      ((1 + unsiftedCount x r : ℤ) : ℝ) =
        ∑ S ∈ (Finset.Icc 1 r).powerset,
          (-1 : ℝ) ^ S.card * (⌊x / (∏ i ∈ S, (nthPrimeOne i : ℝ))⌋ : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ))
      (one_add_unsiftedCount_eq_inclusion_exclusion x hx r)
    simpa [Int.cast_sum] using h
  have hterm_le :
      ∀ S ∈ (Finset.Icc 1 r).powerset,
        (-1 : ℝ) ^ S.card * (⌊x / (∏ i ∈ S, (nthPrimeOne i : ℝ))⌋ : ℝ) ≤
          (-1 : ℝ) ^ S.card * (x / (∏ i ∈ S, (nthPrimeOne i : ℝ))) + 1 := by
    intro S _
    set q : ℝ := x / (∏ i ∈ S, (nthPrimeOne i : ℝ))
    rcases Nat.even_or_odd S.card with heven | hodd
    · rw [heven.neg_one_pow, one_mul, one_mul]
      have hfl := Int.floor_le q
      linarith
    · rw [hodd.neg_one_pow, neg_one_mul, neg_one_mul]
      have hfl := Int.sub_one_lt_floor q
      linarith
  have hsum_le :
      ((1 + unsiftedCount x r : ℤ) : ℝ) ≤
        x * ∏ i ∈ Finset.Icc 1 r, (1 - 1 / (nthPrimeOne i : ℝ)) + (2 : ℝ) ^ r := by
    rw [hie]
    calc ∑ S ∈ (Finset.Icc 1 r).powerset,
            (-1 : ℝ) ^ S.card * (⌊x / (∏ i ∈ S, (nthPrimeOne i : ℝ))⌋ : ℝ)
        ≤ ∑ S ∈ (Finset.Icc 1 r).powerset,
            ((-1 : ℝ) ^ S.card * (x / (∏ i ∈ S, (nthPrimeOne i : ℝ))) + 1) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ S ∈ (Finset.Icc 1 r).powerset,
            (-1 : ℝ) ^ S.card * (x / (∏ i ∈ S, (nthPrimeOne i : ℝ)))) +
          ∑ _S ∈ (Finset.Icc 1 r).powerset, (1 : ℝ) := Finset.sum_add_distrib
      _ = x * ∏ i ∈ Finset.Icc 1 r, (1 - 1 / (nthPrimeOne i : ℝ)) + (2 : ℝ) ^ r := by
          congr 1
          · rw [Finset.prod_sub, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            simp only [Finset.prod_const_one, mul_one, div_eq_mul_inv, one_mul]
            rw [Finset.prod_inv_distrib]
            ring
          · simp [Finset.card_powerset, Nat.card_Icc]
  linarith

/-- Helper: harmonic sum lower bound $\ln x < \sum_{m=1}^N \frac{1}{m}$ for $0 < x < N + 1$. -/
private lemma log_lt_harmonic_sum {x : ℝ} (hx : 0 < x) {N : ℕ} (hxN : x < (N : ℝ) + 1) :
    Real.log x < ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) := by
  have htel : ∀ n : ℕ, Real.log ((n : ℝ) + 1) =
      ∑ m ∈ Finset.Icc 1 n, (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih]
      push_cast
      ring
  have hstep :
      ∀ m ∈ Finset.Icc 1 N, Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_pos : 0 < ((m : ℝ) + 1) / (m : ℝ) := by positivity
    rw [← Real.log_div (by positivity) hmpos.ne']
    calc Real.log (((m : ℝ) + 1) / (m : ℝ))
        ≤ ((m : ℝ) + 1) / (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hdiv_pos
      _ = 1 / (m : ℝ) := by field_simp; ring
  calc Real.log x < Real.log ((N : ℝ) + 1) := Real.log_lt_log hx hxN
    _ = ∑ m ∈ Finset.Icc 1 N, (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) := htel N
    _ ≤ ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) := Finset.sum_le_sum hstep

/-- Helper: strict inequality of finite products over a nonempty `Finset` when factors are
strictly positive. -/
private lemma prod_lt_prod_of_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a t)
    have hlta : f a < g a := hlt a (Finset.mem_insert_self a t)
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp [hlta]
    · have hft : 0 < ∏ i ∈ t, f i :=
        Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hltt : ∏ i ∈ t, f i < ∏ i ∈ t, g i :=
        ih ht (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi))
      exact mul_lt_mul'' hlta hltt hfa.le hft.le

/-- Theorem 1 (`EJPAM_4979.tex:364–368`, Section 4): if $x \ge 2$, then
$\prod_{p \le x} \left(1 - \frac{1}{p}\right) < \frac{1}{\ln x}$. -/
theorem prod_one_sub_inv_prime_lt_inv_log {x : ℝ} (hx : 2 ≤ x) :
    ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ)) < 1 / Real.log x := by
  set N : ℕ := ⌊x⌋₊
  set P : Finset ℕ := Nat.primesLE N
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have h2P : 2 ∈ P := Nat.mem_primesLE.mpr ⟨hN2, Nat.prime_two⟩
  have hfac_pos : ∀ p ∈ P, 0 < 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.two_le_of_mem_primesLE hp)
    have hlt : 1 / (p : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hprod_pos : 0 < ∏ p ∈ P, (1 - 1 / (p : ℝ)) := Finset.prod_pos hfac_pos
  have hgeom_lt :
      ∀ p ∈ P, (∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k) < (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.two_le_of_mem_primesLE hp)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (1 : ℝ) - (p : ℝ) ≠ 0 := by linarith
    have hfac := hfac_pos p hp
    have hgs := geom_sum_eq (x := 1 / (p : ℝ)) (by
      intro h1
      rw [div_eq_one_iff_eq hp_pos.ne'] at h1
      linarith) (N + 1)
    have hmul :
        (∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k) * (1 - 1 / (p : ℝ)) =
          1 - (1 / (p : ℝ)) ^ (N + 1) := by
      rw [hgs]
      field_simp
      ring
    have hpow_pos : 0 < (1 / (p : ℝ)) ^ (N + 1) := by positivity
    rw [← one_div, lt_div_iff₀ hfac]
    linarith
  have hgeom_pos : ∀ p ∈ P, 0 < ∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Nat.two_le_of_mem_primesLE hp)
    calc (0 : ℝ) < (1 / (p : ℝ)) ^ 0 := by norm_num
      _ ≤ ∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k :=
        Finset.single_le_sum (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos N))
  have hprod_lt_inv :
      (∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k) <
        (∏ p ∈ P, (1 - 1 / (p : ℝ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact prod_lt_prod_of_pos P ⟨2, h2P⟩ hgeom_pos hgeom_lt
  have hfac_le_N : ∀ m ∈ Finset.Icc 1 N, ∀ p : P, m.factorization p.1 ≤ N := by
    intro m hm p
    have hm_bounds := Finset.mem_Icc.mp hm
    have hp2 : 2 ≤ p.1 := Nat.two_le_of_mem_primesLE p.2
    have hdvd : p.1 ^ m.factorization p.1 ∣ m := Nat.ordProj_dvd m p.1
    have hle1 : m.factorization p.1 < 2 ^ m.factorization p.1 := Nat.lt_two_pow_self
    have hle2 : 2 ^ m.factorization p.1 ≤ p.1 ^ m.factorization p.1 :=
      Nat.pow_le_pow_left hp2 _
    have hle3 : p.1 ^ m.factorization p.1 ≤ m := Nat.le_of_dvd (by omega) hdvd
    omega
  let φ : ℕ → P → Finset.range (N + 1) := fun m p ↦
    ⟨min (m.factorization p.1) N, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))⟩
  have hφ_eq : ∀ m ∈ Finset.Icc 1 N, ∀ p : P, (φ m p).1 = m.factorization p.1 := by
    intro m hm p
    exact Nat.min_eq_left (hfac_le_N m hm p)
  have hφ_inj : Set.InjOn φ (Finset.Icc 1 N) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hm₁_bounds := Finset.mem_Icc.mp hm₁
    have hm₂_bounds := Finset.mem_Icc.mp hm₂
    have hfac_eq : m₁.factorization = m₂.factorization := by
      ext q
      by_cases hqP : q ∈ P
      · have h1 := hφ_eq m₁ hm₁ ⟨q, hqP⟩
        have h2 := hφ_eq m₂ hm₂ ⟨q, hqP⟩
        have h3 : (φ m₁ ⟨q, hqP⟩).1 = (φ m₂ ⟨q, hqP⟩).1 :=
          congrArg Subtype.val (congrFun heq ⟨q, hqP⟩)
        dsimp only at h1 h2
        omega
      · by_cases hqp : q.Prime
        · have hqN : N < q := by
            by_contra hle
            exact hqP (Nat.mem_primesLE.mpr ⟨by omega, hqp⟩)
          have h1 : m₁.factorization q = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hqm ↦
              by have := Nat.le_of_dvd (by omega) hqm; omega
          have h2 : m₂.factorization q = 0 :=
            Nat.factorization_eq_zero_of_not_dvd fun hqm ↦
              by have := Nat.le_of_dvd (by omega) hqm; omega
          rw [h1, h2]
        · rw [Nat.factorization_eq_zero_of_not_prime m₁ hqp,
            Nat.factorization_eq_zero_of_not_prime m₂ hqp]
    exact Nat.factorization_inj (by omega : m₁ ≠ 0) (by omega : m₂ ≠ 0) hfac_eq
  have hφ_val :
      ∀ m ∈ Finset.Icc 1 N,
        (∏ p : P, (1 / (p.1 : ℝ)) ^ (φ m p).1) = 1 / (m : ℝ) := by
    intro m hm
    have hm_bounds := Finset.mem_Icc.mp hm
    have hsupp : m.factorization.support ⊆ P := by
      intro q hq
      have hqp_mem : q ∈ m.primeFactors := by rwa [← Nat.support_factorization]
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqp_mem
      have hqdvd : q ∣ m := Nat.dvd_of_mem_primeFactors hqp_mem
      have hqm : q ≤ m := Nat.le_of_dvd (by omega) hqdvd
      exact Nat.mem_primesLE.mpr ⟨by omega, hqp⟩
    have hprod_nat : (∏ p : P, p.1 ^ m.factorization p.1) = m := by
      rw [Finset.prod_coe_sort P (fun p ↦ p ^ m.factorization p)]
      have hfp :
          (∏ p ∈ P, p ^ m.factorization p) =
            m.factorization.prod (fun p e ↦ p ^ e) := by
        rw [Finsupp.prod]
        symm
        refine Finset.prod_subset hsupp fun q _ hq_not ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hq_not, pow_zero]
      have hprimes_supp : ∀ q ∈ m.factorization.support, q.Prime := fun q hq ↦
        Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
      have hprod_ne : m.factorization.prod (fun p e ↦ p ^ e) ≠ 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_ne_zero_iff.mpr fun q hq ↦ pow_ne_zero _ (hprimes_supp q hq).ne_zero
      rw [hfp]
      exact Nat.factorization_inj hprod_ne (by omega : m ≠ 0)
        (Nat.factorization_prod_pow_eq_self hprimes_supp)
    have hprod_real : (∏ p : P, (p.1 : ℝ) ^ m.factorization p.1) = (m : ℝ) := by
      exact_mod_cast hprod_nat
    have hpow_congr :
        (∏ p : P, (1 / (p.1 : ℝ)) ^ (φ m p).1) =
          ∏ p : P, (1 / (p.1 : ℝ)) ^ m.factorization p.1 := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [hφ_eq m hm p]
    rw [hpow_congr]
    simp only [one_div, inv_pow, Finset.prod_inv_distrib, hprod_real]
  have hharm_le :
      (∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ))) ≤
        ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k := by
    have hsort :
        (∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k) =
          ∏ p : P, ∑ k : Finset.range (N + 1), (1 / (p.1 : ℝ)) ^ k.1 := by
      rw [← Finset.prod_coe_sort P (fun p ↦ ∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_coe_sort (Finset.range (N + 1)) (fun k ↦ (1 / (p.1 : ℝ)) ^ k)]
    rw [hsort, Fintype.prod_sum]
    calc (∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)))
        = ∑ m ∈ Finset.Icc 1 N, ∏ p : P, (1 / (p.1 : ℝ)) ^ (φ m p).1 :=
          Finset.sum_congr rfl fun m hm ↦ (hφ_val m hm).symm
      _ = ∑ f ∈ (Finset.Icc 1 N).image φ,
            ∏ p : P, (1 / (p.1 : ℝ)) ^ ((f : P → Finset.range (N + 1)) p).1 := by
          rw [Finset.sum_image hφ_inj]
      _ ≤ ∑ f : P → Finset.range (N + 1), ∏ p : P, (1 / (p.1 : ℝ)) ^ (f p).1 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (f := fun g : P → Finset.range (N + 1) ↦
              ∏ p : P, (1 / (p.1 : ℝ)) ^ (g p).1) fun g _ _ ↦ ?_
          exact Finset.prod_nonneg fun (p : P) _ ↦ by positivity
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_lt_inv : Real.log x < (∏ p ∈ P, (1 - 1 / (p : ℝ)))⁻¹ := by
    calc Real.log x < ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) :=
          log_lt_harmonic_sum (by linarith) (Nat.lt_floor_add_one x)
      _ ≤ ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), (1 / (p : ℝ)) ^ k := hharm_le
      _ < (∏ p ∈ P, (1 - 1 / (p : ℝ)))⁻¹ := hprod_lt_inv
  rw [lt_div_iff₀ hlog_pos]
  have hmul_lt := mul_lt_mul_of_pos_left hlog_lt_inv hprod_pos
  rwa [mul_inv_cancel₀ hprod_pos.ne'] at hmul_lt

/-- Helper: `(Finset.Icc 1 r).image nthPrimeOne = Nat.primesLE (nthPrimeOne r)` for $1 \le r$. -/
private lemma image_Icc_nthPrimeOne_eq_primesLE {r : ℕ} (hr : 1 ≤ r) :
    (Finset.Icc 1 r).image nthPrimeOne = Nat.primesLE (nthPrimeOne r) := by
  ext p
  simp only [Finset.mem_image, Finset.mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro ⟨i, ⟨hi1, hir⟩, rfl⟩
    refine ⟨?_, prime_nthPrimeOne i⟩
    rcases eq_or_lt_of_le hir with rfl | hlt
    · exact le_rfl
    · exact (nthPrimeOne_strictMonoOn hi1 hr hlt).le
  · rintro ⟨hple, hp⟩
    refine ⟨Nat.primeCounting p, ⟨?_, ?_⟩, nthPrimeOne_primeCounting hp⟩
    · rw [← nthPrimeOne_le_iff_le_primeCounting le_rfl, nthPrimeOne_one]
      exact hp.two_le
    · calc Nat.primeCounting p ≤ Nat.primeCounting (nthPrimeOne r) :=
            Nat.monotone_primeCounting hple
        _ = r := primeCounting_nthPrimeOne hr

/-- Corollary Eq. (10): for $x \ge 1$ and $r \ge 1$,
$\pi(x) \le r + \frac{x}{\ln p_r} + 2^r$. -/
theorem primeCounting_le_add_div_log_nthPrime {x : ℝ} (hx : 1 ≤ x) {r : ℕ} (hr1 : 1 ≤ r) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ r + x / Real.log (nthPrimeOne r) + (2 : ℝ) ^ r := by
  have hpr2 : 2 ≤ nthPrimeOne r := (prime_nthPrimeOne r).two_le
  have hpr_real : (2 : ℝ) ≤ (nthPrimeOne r : ℝ) := Nat.cast_le.mpr hpr2
  have hprod_eq :
      (∏ i ∈ Finset.Icc 1 r, (1 - 1 / (nthPrimeOne i : ℝ))) =
        ∏ p ∈ Nat.primesLE ⌊(nthPrimeOne r : ℝ)⌋₊, (1 - 1 / (p : ℝ)) := by
    rw [Nat.floor_natCast, ← image_Icc_nthPrimeOne_eq_primesLE hr1, Finset.prod_image]
    intro a ha b hb hab
    exact nthPrimeOne_strictMonoOn.injOn
      (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1 hab
  have hthm1 :
      (∏ i ∈ Finset.Icc 1 r, (1 - 1 / (nthPrimeOne i : ℝ))) < 1 / Real.log (nthPrimeOne r) := by
    rw [hprod_eq]
    exact prod_one_sub_inv_prime_lt_inv_log hpr_real
  have hmul :
      x * (∏ i ∈ Finset.Icc 1 r, (1 - 1 / (nthPrimeOne i : ℝ))) ≤ x / Real.log (nthPrimeOne r) := by
    calc x * (∏ i ∈ Finset.Icc 1 r, (1 - 1 / (nthPrimeOne i : ℝ)))
        ≤ x * (1 / Real.log (nthPrimeOne r)) :=
          mul_le_mul_of_nonneg_left hthm1.le (by linarith)
      _ = x / Real.log (nthPrimeOne r) := by ring
  linarith [primeCounting_le_inclusion_exclusion hx r]

/-! ### 3. Product Splitting and the Section 5 Lemma ($j + k = 1$) -/

/-- Equation (11): splitting the Euler factor product $\prod_{i=1}^r (1 - 1/p_i)$ over
$\mathbb{P}'$ and $\mathbb{P}''$. -/
theorem prod_one_sub_inv_prime_split (r : ℕ) (hr : 1 ≤ r)
    [DecidablePred (· ∈ primeSubseq1)] [DecidablePred (· ∈ primeSubseq2)] :
    (∏ i ∈ Finset.Icc 1 r, (1 - 1 / (nthPrimeOne i : ℝ))) =
      (∏ p ∈ (Finset.Icc 1 (nthPrimeOne r)).filter (· ∈ primeSubseq1), (1 - 1 / (p : ℝ))) *
        (∏ p ∈ (Finset.Icc 1 (nthPrimeOne r)).filter (· ∈ primeSubseq2), (1 - 1 / (p : ℝ))) := by
  have hprod_eq :
      (∏ i ∈ Finset.Icc 1 r, (1 - 1 / (nthPrimeOne i : ℝ))) =
        ∏ p ∈ Nat.primesLE (nthPrimeOne r), (1 - 1 / (p : ℝ)) := by
    rw [← image_Icc_nthPrimeOne_eq_primesLE hr, Finset.prod_image]
    intro a ha b hb hab
    exact nthPrimeOne_strictMonoOn.injOn
      (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1 hab
  have hpart :
      Nat.primesLE (nthPrimeOne r) =
        (Finset.Icc 1 (nthPrimeOne r)).filter (· ∈ primeSubseq1) ∪
          (Finset.Icc 1 (nthPrimeOne r)).filter (· ∈ primeSubseq2) := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    have hset := Set.ext_iff.mp primeSubseq1_union_primeSubseq2 p
    simp only [mem_union, mem_ofPred_eq] at hset
    tauto
  have hdisj :
      Disjoint ((Finset.Icc 1 (nthPrimeOne r)).filter (· ∈ primeSubseq1))
        ((Finset.Icc 1 (nthPrimeOne r)).filter (· ∈ primeSubseq2)) := by
    rw [Finset.disjoint_filter]
    intro p _ hp1 hp2
    exact Set.disjoint_left.mp disjoint_primeSubseq1_primeSubseq2 hp1 hp2
  rw [hprod_eq, hpart, Finset.prod_union hdisj]

/-- Density ratio $j(x) = \frac{\ln x}{\ln x (\ln x + 1)}$ comparing the heuristic density of
$\mathbb{P}''$ to that of $\mathbb{P}$ (Section 5). -/
@[nolint defsWithUnderscore]
noncomputable def densityRatio2 (x : ℝ) : ℝ :=
  Real.log x / (Real.log x * (Real.log x + 1))

/-- Definitional unfolding of `densityRatio2`. -/
lemma densityRatio2_def (x : ℝ) :
    densityRatio2 x = Real.log x / (Real.log x * (Real.log x + 1)) := by
  rfl

/-- Density ratio $k(x) = \frac{\ln x}{\ln x + 1}$ comparing the heuristic density of
$\mathbb{P}'$ to that of $\mathbb{P}$ (Section 5). -/
@[nolint defsWithUnderscore]
noncomputable def densityRatio1 (x : ℝ) : ℝ :=
  Real.log x / (Real.log x + 1)

/-- Definitional unfolding of `densityRatio1`. -/
lemma densityRatio1_def (x : ℝ) :
    densityRatio1 x = Real.log x / (Real.log x + 1) := by
  rfl

/-- Section 5 Lemma: for $x > 1$, $j(x) + k(x) = 1$. -/
theorem densityRatio2_add_densityRatio1 {x : ℝ} (hx : 1 < x) :
    densityRatio2 x + densityRatio1 x = 1 := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hne0 : Real.log x ≠ 0 := by linarith
  have hne1 : Real.log x + 1 ≠ 0 := by linarith
  rw [densityRatio2_def, densityRatio1_def]
  field_simp
  ring

/-- Equations (12)–(13): for $y > 1$ and $j + k = 1$,
$\frac{1}{(\ln y)^j \cdot (\ln y)^k} = \frac{1}{\ln y} = \frac{1}{\ln y}(j + k)$. -/
theorem rpow_log_split {y j k : ℝ} (hy : 1 < y) (hjk : j + k = 1) :
    1 / (Real.log y ^ j * Real.log y ^ k) = 1 / Real.log y ∧
      1 / (Real.log y ^ j * Real.log y ^ k) = (1 / Real.log y) * (j + k) := by
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hrpow : Real.log y ^ j * Real.log y ^ k = Real.log y := by
    rw [← Real.rpow_add hlog, hjk, Real.rpow_one]
  rw [hrpow, hjk, mul_one]
  exact ⟨rfl, rfl⟩

end Papers.arxiv_2402_13214
