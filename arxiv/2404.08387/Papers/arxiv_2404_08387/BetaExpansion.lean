
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira W. Herbst, Jesper Møller, Anne Marie
   Svane, "The asymptotic distribution of the scaled remainder for pseudo golden ratio
   expansions of a continuous random variable", arXiv:2404.08387,
   https://arxiv.org/abs/2404.08387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08387.PolynomialRoots
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Greedy Base-$\beta$ Expansions and Cylinder Intervals

This module formalizes the greedy base-$\beta$ map $t(x) = \beta x - \lfloor \beta x \rfloor$,
the greedy digit sequence $(x_k)_{k \ge 0}$ (where 0-indexed $k$ corresponds to the $(k+1)$-th
digit in the paper), the standard admissibility restrictions, the cylinder intervals
$I_{J,m} = [L_{J,m}, L_{J,m} + \beta^{-m} K(J))$ for $J \in \Omega_m$, and the partition and
uniqueness results of Proposition 3.1 and Appendix A.

## Main declarations

* `Papers.arxiv_2404_08387.betaMap`: the greedy transformation
  $t(x) = \beta x - \lfloor \beta x \rfloor$.
* `Papers.arxiv_2404_08387.betaDigit`: the greedy digits
  $x_k = \lfloor \beta t^k(x) \rfloor \in \{0, 1\}$.
* `Papers.arxiv_2404_08387.extremalSeq`: the periodic extremal sequence $S = (1^{n-1} 0)^\infty$.
* `Papers.arxiv_2404_08387.IsStandardAdmissible`: the standard admissibility condition on infinite
  binary sequences.
* `Papers.arxiv_2404_08387.AdmissibleWord`: the finite set $\Omega_m$ of admissible prefixes of
  length $m$.
* `Papers.arxiv_2404_08387.cylinderInterval`: the cylinder interval $I_{J,m}$ of `(3.1)`.

## Source correspondence

* Equations `(1.2)` and `(1.3)` (`\eqref{beta expansion}`, `\eqref{e:main}`):
  `eq_tsum_betaDigit`, `betaMap_iterate_eq_tsum`
* Equation `(3.1)` (`\eqref{IJdef}`): `cylinderInterval_def`
* Proposition 3.1: `cylinderInterval_pairwiseDisjoint`,
  `iUnion_cylinderInterval_eq_Ico`, `existsUnique_admissible_expansion`,
  `prefix_eq_iff_mem_cylinderInterval`
* Appendix A, Lemmas A.1–A.3:
  `tsum_mem_Ico_of_isStandardAdmissible`, `greedy_betaDigit_unique`, `tsum_lt_iff_lex`,
  `prefix_eq_iff_mem_cylinderInterval`

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2404_08387

/-- The greedy base-$\beta$ transformation $t(x) = \beta x - \lfloor \beta x \rfloor$ on
$[0, 1)$ for $\beta = \beta_n$. -/
noncomputable def betaMap (n : ℕ) (x : ℝ) : ℝ :=
  Int.fract (pseudoGoldenMean n * x)

lemma betaMap_def (n : ℕ) (x : ℝ) :
    betaMap n x = Int.fract (pseudoGoldenMean n * x) := rfl

lemma betaMap_mem_Ico (n : ℕ) (x : ℝ) : betaMap n x ∈ Set.Ico 0 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma betaMap_nonneg (n : ℕ) (x : ℝ) : 0 ≤ betaMap n x :=
  (betaMap_mem_Ico n x).1

lemma betaMap_lt_one (n : ℕ) (x : ℝ) : betaMap n x < 1 :=
  (betaMap_mem_Ico n x).2

lemma betaMap_iterate_mem_Ico (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ico 0 1) (k : ℕ) :
    (betaMap n)^[k] x ∈ Set.Ico 0 1 := by
  induction k with
  | zero => exact hx
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    exact betaMap_mem_Ico n _

/-- The $k$-th greedy digit (0-indexed, corresponding to $x_{k+1} = \lfloor \beta t^k(x) \rfloor$
in Section 1). -/
noncomputable def betaDigit (n : ℕ) (x : ℝ) (k : ℕ) : ℕ :=
  ⌊pseudoGoldenMean n * (betaMap n)^[k] x⌋.toNat

lemma betaDigit_def (n : ℕ) (x : ℝ) (k : ℕ) :
    betaDigit n x k = ⌊pseudoGoldenMean n * (betaMap n)^[k] x⌋.toNat := rfl

lemma betaDigit_lt_two {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico 0 1) (k : ℕ) :
    betaDigit n x k < 2 := by
  have hk := betaMap_iterate_mem_Ico n hx k
  have hβpos := pseudoGoldenMean_pos hn
  have hβlt2 := pseudoGoldenMean_lt_two hn
  have hlt2 : pseudoGoldenMean n * (betaMap n)^[k] x < 2 := by
    nlinarith [hk.1, hk.2]
  have hfl_lt : ⌊pseudoGoldenMean n * (betaMap n)^[k] x⌋ < (2 : ℤ) :=
    Int.floor_lt.mpr (by exact_mod_cast hlt2)
  rw [betaDigit_def]
  omega

lemma betaDigit_eq_zero_or_one {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico 0 1) (k : ℕ) :
    betaDigit n x k = 0 ∨ betaDigit n x k = 1 := by
  have h := betaDigit_lt_two hn hx k
  omega

lemma betaMap_iterate_succ {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico 0 1) (k : ℕ) :
    (betaMap n)^[k + 1] x =
      pseudoGoldenMean n * (betaMap n)^[k] x - (betaDigit n x k : ℝ) := by
  have hk := betaMap_iterate_mem_Ico n hx k
  have hnonneg : 0 ≤ pseudoGoldenMean n * (betaMap n)^[k] x :=
    mul_nonneg (pseudoGoldenMean_pos hn).le hk.1
  rw [Function.iterate_succ_apply', betaMap_def, Int.fract, betaDigit_def,
    ← Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnonneg)]
  rfl

lemma betaDigit_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico 0 1) (k : ℕ) :
    betaDigit n x k = 0 ↔ pseudoGoldenMean n * (betaMap n)^[k] x < 1 := by
  have hk := betaMap_iterate_mem_Ico n hx k
  have hnonneg : 0 ≤ pseudoGoldenMean n * (betaMap n)^[k] x :=
    mul_nonneg (pseudoGoldenMean_pos hn).le hk.1
  rw [betaDigit_def]
  constructor
  · intro h0
    have hfl_lt : ⌊pseudoGoldenMean n * (betaMap n)^[k] x⌋ < (1 : ℤ) := by omega
    have hlt := Int.floor_lt.mp hfl_lt
    simpa using hlt
  · intro hlt1
    have hfl_lt : ⌊pseudoGoldenMean n * (betaMap n)^[k] x⌋ < (1 : ℤ) :=
      Int.floor_lt.mpr (by simpa using hlt1)
    have hfl_nonneg : (0 : ℤ) ≤ ⌊pseudoGoldenMean n * (betaMap n)^[k] x⌋ :=
      Int.floor_nonneg.mpr hnonneg
    omega

lemma eq_sum_betaDigit_add_rem {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico 0 1) (m : ℕ) :
    x = ∑ k ∈ Finset.range m, (betaDigit n x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) +
      (pseudoGoldenMean n)⁻¹ ^ m * (betaMap n)^[m] x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc x = ∑ k ∈ Finset.range m, (betaDigit n x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) +
          (pseudoGoldenMean n)⁻¹ ^ m * (betaMap n)^[m] x := ih
      _ = ∑ k ∈ Finset.range m, (betaDigit n x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) +
            (betaDigit n x m : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (m + 1) +
            (pseudoGoldenMean n)⁻¹ ^ (m + 1) * (betaMap n)^[m + 1] x := by
          rw [betaMap_iterate_succ hn hx m, pow_succ']
          have hinv : (pseudoGoldenMean n)⁻¹ * pseudoGoldenMean n = 1 :=
            inv_mul_cancel₀ (pseudoGoldenMean_ne_zero hn)
          linear_combination -((pseudoGoldenMean n)⁻¹ ^ m * (betaMap n)^[m] x) * hinv

lemma summable_digit_geom {n : ℕ} (hn : 2 ≤ n) {x : ℕ → ℕ} (hx : ∀ k, x k < 2) :
    Summable (fun k : ℕ ↦ (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1)) := by
  have hβ1 : (pseudoGoldenMean n)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (pseudoGoldenMean_gt_one hn)
  have hβ0 : 0 ≤ (pseudoGoldenMean n)⁻¹ := inv_nonneg.mpr (pseudoGoldenMean_pos hn).le
  have hgeom : Summable (fun k : ℕ ↦ (2 : ℝ) * (pseudoGoldenMean n)⁻¹ *
      (pseudoGoldenMean n)⁻¹ ^ k) :=
    (summable_geometric_of_lt_one hβ0 hβ1).mul_left _
  refine hgeom.of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ0 _))
    (fun k ↦ ?_)
  have hxk : (x k : ℝ) ≤ 2 := by exact_mod_cast (hx k).le
  have hpow0 : 0 ≤ (pseudoGoldenMean n)⁻¹ * (pseudoGoldenMean n)⁻¹ ^ k :=
    mul_nonneg hβ0 (pow_nonneg hβ0 k)
  rw [pow_succ']
  nlinarith

lemma hasSum_betaDigit {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    HasSum (fun k : ℕ ↦ (betaDigit n x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1)) x := by
  have hβ0 : 0 ≤ (pseudoGoldenMean n)⁻¹ := inv_nonneg.mpr (pseudoGoldenMean_pos hn).le
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ0 _)]
  have hβ1 : (pseudoGoldenMean n)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (pseudoGoldenMean_gt_one hn)
  have ht0 : Filter.Tendsto (fun m : ℕ ↦ (pseudoGoldenMean n)⁻¹ ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun m ↦ norm_nonneg _) (fun m ↦ ?_) ht0
  have hrem := eq_sum_betaDigit_add_rem hn hx m
  have hm := betaMap_iterate_mem_Ico n hx m
  have hdiff : ∑ k ∈ Finset.range m, (betaDigit n x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) - x =
      -((pseudoGoldenMean n)⁻¹ ^ m * (betaMap n)^[m] x) := by linarith
  rw [hdiff, norm_neg, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hβ0 m) hm.1)]
  nlinarith [pow_nonneg hβ0 m, hm.2]

/-- Equation `(1.2)` (`\eqref{beta expansion}`): $x = \sum_{k=0}^\infty x_k \beta^{-(k+1)}$. -/
theorem eq_tsum_betaDigit {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    x = ∑' k : ℕ, (betaDigit n x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) :=
  (hasSum_betaDigit hn hx).tsum_eq.symm

lemma betaDigit_iterate {n : ℕ} (x : ℝ) (m k : ℕ) :
    betaDigit n ((betaMap n)^[m] x) k = betaDigit n x (m + k) := by
  simp only [betaDigit_def, ← Function.iterate_add_apply, Nat.add_comm k m]

/-- Equation `(1.3)` (`\eqref{e:main}`): $t^m(x) = \sum_{k=0}^\infty x_{m+k} \beta^{-(k+1)}$. -/
theorem betaMap_iterate_eq_tsum {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico 0 1) (m : ℕ) :
    (betaMap n)^[m] x =
      ∑' k : ℕ, (betaDigit n x (m + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
  have h := eq_tsum_betaDigit hn (betaMap_iterate_mem_Ico n hx m)
  simpa only [betaDigit_iterate] using h

/-- The extremal periodic sequence $S = (1^{n-1} 0)^\infty$ from Appendix A (0-indexed). -/
def extremalSeq (n : ℕ) (k : ℕ) : ℕ :=
  if (k + 1) % n = 0 then 0 else 1

lemma extremalSeq_lt_two (n k : ℕ) : extremalSeq n k < 2 := by
  dsimp [extremalSeq]
  split_ifs <;> omega

lemma extremalSeq_shift (n l k : ℕ) : extremalSeq n (l * n + k) = extremalSeq n k := by
  dsimp [extremalSeq]
  have hmod : (l * n + k + 1) % n = (k + 1) % n := by
    have : l * n + k + 1 = (k + 1) + l * n := by ring
    rw [this, Nat.add_mul_mod_self_right]
  simp [hmod]

/-- The standard admissibility restrictions on an infinite sequence $(x_k)_{k \ge 0}$:
digits lie in $\{0, 1\}$, no $n$ consecutive digits equal $1$, and no tail equals $S$. -/
def IsStandardAdmissible (n : ℕ) (x : ℕ → ℕ) : Prop :=
  (∀ k : ℕ, x k < 2) ∧
  (∀ k : ℕ, ∃ i < n, x (k + i) = 0) ∧
  (∀ m : ℕ, ∃ k : ℕ, x (m + k) ≠ extremalSeq n k)

lemma IsStandardAdmissible.shift {n : ℕ} {x : ℕ → ℕ} (hx : IsStandardAdmissible n x) (m : ℕ) :
    IsStandardAdmissible n (fun k ↦ x (m + k)) := by
  refine ⟨fun k ↦ hx.1 (m + k), fun k ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨i, hi, h0⟩ := hx.2.1 (m + k)
    exact ⟨i, hi, by simpa [Nat.add_assoc] using h0⟩
  · obtain ⟨k, hne⟩ := hx.2.2 (m + r)
    exact ⟨k, by simpa [Nat.add_assoc] using hne⟩

private lemma sum_range_n_extremalSeq {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range n, (extremalSeq n k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
      1 - (pseudoGoldenMean n)⁻¹ ^ n := by
  have h1 := sum_inv_pseudoGoldenMean_pow hn
  have hsplit : ∑ k ∈ Finset.range n, (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
      (∑ k ∈ Finset.range (n - 1), (pseudoGoldenMean n)⁻¹ ^ (k + 1)) +
        (pseudoGoldenMean n)⁻¹ ^ n := by
    have h := Finset.sum_range_succ (fun k ↦ (pseudoGoldenMean n)⁻¹ ^ (k + 1)) (n - 1)
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hext_split :
      ∑ k ∈ Finset.range n, (extremalSeq n k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
        ∑ k ∈ Finset.range (n - 1), (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
    have h := Finset.sum_range_succ
      (fun k ↦ (extremalSeq n k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1)) (n - 1)
    rw [Nat.sub_add_cancel (by omega)] at h
    rw [h]
    have hlast : extremalSeq n (n - 1) = 0 := by
      dsimp [extremalSeq]
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rfl
    rw [hlast, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hne0 : (k + 1) % n ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hext1 : extremalSeq n k = 1 := by simp [extremalSeq, hne0]
    rw [hext1, Nat.cast_one, one_mul]
  linarith

private lemma sum_block_extremalSeq {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    ∑ k ∈ Finset.range (N * n), (extremalSeq n k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
      1 - ((pseudoGoldenMean n)⁻¹ ^ n) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : (N + 1) * n = N * n + n := by ring
    rw [hsplit, Finset.sum_range_add, ih]
    have hblock :
        ∑ k ∈ Finset.range n,
          (extremalSeq n (N * n + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (N * n + k + 1) =
        (pseudoGoldenMean n)⁻¹ ^ (N * n) *
          ∑ k ∈ Finset.range n, (extremalSeq n k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [extremalSeq_shift]
      have hexp : N * n + k + 1 = N * n + (k + 1) := by ring
      rw [hexp, pow_add]
      ring
    rw [hblock, sum_range_n_extremalSeq hn, pow_mul, pow_succ]
    ring

/-- The extremal sequence $S = (1^{n-1} 0)^\infty$ sums to $1$. -/
theorem tsum_extremalSeq {n : ℕ} (hn : 2 ≤ n) :
    ∑' k : ℕ, (extremalSeq n k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) = 1 := by
  have hsum := summable_digit_geom hn (extremalSeq_lt_two n)
  have ht1 := hsum.hasSum.tendsto_sum_nat
  have hsub : Filter.Tendsto (fun N : ℕ ↦ N * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by nlinarith⟩
  have ht2 := ht1.comp hsub
  simp_rw [Function.comp_def, sum_block_extremalSeq hn] at ht2
  have hβ0 : 0 ≤ (pseudoGoldenMean n)⁻¹ := inv_nonneg.mpr (pseudoGoldenMean_pos hn).le
  have hβ1 : (pseudoGoldenMean n)⁻¹ ^ n < 1 :=
    pow_lt_one₀ hβ0 (inv_lt_one_of_one_lt₀ (pseudoGoldenMean_gt_one hn)) (by omega)
  have ht3 : Filter.Tendsto (fun N : ℕ ↦ 1 - ((pseudoGoldenMean n)⁻¹ ^ n) ^ N)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hβ0 n) hβ1)
  exact tendsto_nhds_unique ht2 ht3

private lemma sum_block_le_of_no_consec_ones {n : ℕ} (hn : 2 ≤ n) :
    ∀ (N : ℕ) {x : ℕ → ℕ}, (∀ k, x k < 2) → (∀ k, ∃ i < n, x (k + i) = 0) →
      ∑ k ∈ Finset.range (N * n), (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) ≤
        1 - ((pseudoGoldenMean n)⁻¹ ^ n) ^ N
  | 0, _, _, _ => by simp
  | N + 1, x, hx2, hx0 => by
    have hsplit : (N + 1) * n = n + N * n := by ring
    rw [hsplit, Finset.sum_range_add]
    obtain ⟨i0, hi0, hx_i0⟩ := hx0 0
    simp only [zero_add] at hx_i0
    have hhead : ∑ k ∈ Finset.range n, (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) ≤
        1 - (pseudoGoldenMean n)⁻¹ ^ n := by
      have hle_ind :
          ∑ k ∈ Finset.range n, (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) ≤
            ∑ k ∈ Finset.range n,
              (if k = i0 then (0 : ℝ) else 1) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs with hki
        · subst hki; simp [hx_i0]
        · have : (x k : ℝ) ≤ 1 := by
            have := hx2 k
            exact_mod_cast (show x k ≤ 1 by omega)
          nlinarith [pow_nonneg (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le) (k + 1)]
      have hsum_ind :
          ∑ k ∈ Finset.range n,
            (if k = i0 then (0 : ℝ) else 1) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
          1 - (pseudoGoldenMean n)⁻¹ ^ (i0 + 1) := by
        have h1 := sum_inv_pseudoGoldenMean_pow hn
        have hadd := Finset.add_sum_erase (Finset.range n)
          (fun k ↦ (pseudoGoldenMean n)⁻¹ ^ (k + 1)) (Finset.mem_range.mpr hi0)
        have herase :
            ∑ k ∈ Finset.range n,
              (if k = i0 then (0 : ℝ) else 1) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
            ∑ k ∈ (Finset.range n).erase i0, (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
          rw [← Finset.sum_erase_add (Finset.range n)
            (fun k ↦ (if k = i0 then (0 : ℝ) else 1) * (pseudoGoldenMean n)⁻¹ ^ (k + 1))
            (Finset.mem_range.mpr hi0)]
          simp only [↓reduceIte, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hk), one_mul]
        linarith
      have hpow_le : (pseudoGoldenMean n)⁻¹ ^ n ≤ (pseudoGoldenMean n)⁻¹ ^ (i0 + 1) :=
        pow_le_pow_of_le_one (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le)
          (inv_le_one_of_one_le₀ (pseudoGoldenMean_gt_one hn).le) (by omega)
      linarith
    have htail :
        ∑ k ∈ Finset.range (N * n), (x (n + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (n + k + 1) ≤
          (pseudoGoldenMean n)⁻¹ ^ n * (1 - ((pseudoGoldenMean n)⁻¹ ^ n) ^ N) := by
      have hfact :
          ∑ k ∈ Finset.range (N * n), (x (n + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (n + k + 1) =
            (pseudoGoldenMean n)⁻¹ ^ n *
              ∑ k ∈ Finset.range (N * n), (x (n + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp : n + k + 1 = n + (k + 1) := by ring
        rw [hexp, pow_add]; ring
      rw [hfact]
      refine mul_le_mul_of_nonneg_left
        (sum_block_le_of_no_consec_ones hn N (fun k ↦ hx2 (n + k)) (fun k ↦ ?_))
        (pow_nonneg (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le) n)
      obtain ⟨i, hi, h0⟩ := hx0 (n + k)
      exact ⟨i, hi, by simpa [Nat.add_assoc] using h0⟩
    calc ∑ k ∈ Finset.range n, (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) +
          ∑ k ∈ Finset.range (N * n), (x (n + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (n + k + 1)
        ≤ (1 - (pseudoGoldenMean n)⁻¹ ^ n) +
            (pseudoGoldenMean n)⁻¹ ^ n * (1 - ((pseudoGoldenMean n)⁻¹ ^ n) ^ N) :=
          add_le_add hhead htail
      _ = 1 - ((pseudoGoldenMean n)⁻¹ ^ n) ^ (N + 1) := by
          rw [pow_succ']; ring

lemma tsum_le_one_of_no_consec_ones {n : ℕ} (hn : 2 ≤ n) {x : ℕ → ℕ}
    (hx2 : ∀ k, x k < 2) (hx0 : ∀ k, ∃ i < n, x (k + i) = 0) :
    ∑' k : ℕ, (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) ≤ 1 := by
  have hsum := summable_digit_geom hn hx2
  have hsub : Filter.Tendsto (fun N : ℕ ↦ N * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by nlinarith⟩
  have ht1 := hsum.hasSum.tendsto_sum_nat.comp hsub
  refine le_of_tendsto' ht1 fun N ↦ ?_
  calc ∑ k ∈ Finset.range (N * n), (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1)
      ≤ 1 - ((pseudoGoldenMean n)⁻¹ ^ n) ^ N := sum_block_le_of_no_consec_ones hn N hx2 hx0
    _ ≤ 1 := by linarith [pow_nonneg (pow_nonneg (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le) n) N]

lemma tsum_lt_one_of_no_consec_ones_ne {n : ℕ} (hn : 2 ≤ n) {x : ℕ → ℕ}
    (hx2 : ∀ k, x k < 2) (hx0 : ∀ k, ∃ i < n, x (k + i) = 0) (hne : x ≠ extremalSeq n) :
    ∑' k : ℕ, (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) < 1 := by
  classical
  have hex : ∃ m, x m ≠ extremalSeq n m := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let m := Nat.find hex
  have hm_ne : x m ≠ extremalSeq n m := Nat.find_spec hex
  have hm_min : ∀ k < m, x k = extremalSeq n k := fun k hk ↦ not_not.mp (Nat.find_min hex hk)
  let l := m / n
  let r := m % n
  have hmr : l * n + r = m := Nat.div_add_mod' m n
  have hr_lt : r < n := Nat.mod_lt m (by omega)
  have hr_ne_last : r ≠ n - 1 := by
    intro hlast
    obtain ⟨i, hi, hxi0⟩ := hx0 (l * n)
    have hlt_m : l * n + i < m := by
      rw [← hmr]
      have hin : i ≠ n - 1 := by
        intro heq_n
        have hm_eq : m = l * n + i := by omega
        rw [← hm_eq] at hxi0
        have hext0 : extremalSeq n m = 0 := by
          rw [← hmr, hlast, extremalSeq_shift, extremalSeq,
            Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
          rfl
        exact hm_ne (hxi0.trans hext0.symm)
      have hir : i < r := by rw [hlast]; omega
      exact Nat.add_lt_add_left hir (l * n)
    have heq := hm_min (l * n + i) hlt_m
    have hne0 : (i + 1) % n ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [extremalSeq_shift, extremalSeq, ite_eq_right hne0] at heq
    rw [hxi0] at heq
    exact absurd heq (by decide)
  have hr_lt_pred : r < n - 1 := by omega
  have hxm0 : x (l * n + r) = 0 := by
    have hext1 : extremalSeq n m = 1 := by
      rw [← hmr, extremalSeq_shift]
      have hne0 : (r + 1) % n ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [extremalSeq, hne0]
    have hlt2 := hx2 m
    have hm_ne' : x (l * n + r) ≠ 1 := by
      rw [hmr, ← hext1]
      exact hm_ne
    rw [← hmr] at hlt2
    omega
  have hsum := summable_digit_geom hn hx2
  have hsplit1 := (hsum.sum_add_tsum_nat_add ((l + 1) * n)).symm
  simp_rw [Nat.add_comm _ ((l + 1) * n)] at hsplit1
  have hsplit2 :
      ∑ k ∈ Finset.range ((l + 1) * n), (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
        ∑ k ∈ Finset.range (l * n), (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) +
          ∑ k ∈ Finset.range n,
            (x (l * n + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (l * n + k + 1) := by
    have h := Finset.sum_range_add
      (fun k ↦ (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1)) (l * n) n
    rwa [show l * n + n = (l + 1) * n by ring] at h
  have hhead_eq :
      ∑ k ∈ Finset.range (l * n), (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
        1 - ((pseudoGoldenMean n)⁻¹ ^ n) ^ l := by
    rw [← sum_block_extremalSeq hn l]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk_lt_m : k < m := by
      rw [← hmr]
      omega
    rw [hm_min k hk_lt_m]
  have hblock_le :
      ∑ k ∈ Finset.range n,
        (x (l * n + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (l * n + k + 1) ≤
      ((pseudoGoldenMean n)⁻¹ ^ n) ^ l * (1 - (pseudoGoldenMean n)⁻¹ ^ (r + 1)) := by
    have hfact :
        ∑ k ∈ Finset.range n,
          (x (l * n + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (l * n + k + 1) =
        ((pseudoGoldenMean n)⁻¹ ^ n) ^ l *
          ∑ k ∈ Finset.range n, (x (l * n + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
      rw [← pow_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : l * n + k + 1 = l * n + (k + 1) := by ring
      rw [hexp, pow_add]; ring
    rw [hfact]
    refine mul_le_mul_of_nonneg_left ?_
      (pow_nonneg (pow_nonneg (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le) n) l)
    have hle_ind :
        ∑ k ∈ Finset.range n, (x (l * n + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) ≤
          ∑ k ∈ Finset.range n,
            (if k = r then (0 : ℝ) else 1) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs with hkr
      · subst hkr; simp [hxm0]
      · have : (x (l * n + k) : ℝ) ≤ 1 := by
          have := hx2 (l * n + k)
          exact_mod_cast (show x (l * n + k) ≤ 1 by omega)
        nlinarith [pow_nonneg (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le) (k + 1)]
    have hsum_ind :
        ∑ k ∈ Finset.range n,
          (if k = r then (0 : ℝ) else 1) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
        1 - (pseudoGoldenMean n)⁻¹ ^ (r + 1) := by
      have h1 := sum_inv_pseudoGoldenMean_pow hn
      have hadd := Finset.add_sum_erase (Finset.range n)
        (fun k ↦ (pseudoGoldenMean n)⁻¹ ^ (k + 1)) (Finset.mem_range.mpr hr_lt)
      have herase :
          ∑ k ∈ Finset.range n,
            (if k = r then (0 : ℝ) else 1) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
          ∑ k ∈ (Finset.range n).erase r, (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
        rw [← Finset.sum_erase_add (Finset.range n)
          (fun k ↦ (if k = r then (0 : ℝ) else 1) * (pseudoGoldenMean n)⁻¹ ^ (k + 1))
          (Finset.mem_range.mpr hr_lt)]
        simp only [↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hk), one_mul]
      linarith
    linarith
  have htail_le :
      ∑' k : ℕ, (x ((l + 1) * n + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ ((l + 1) * n + k + 1) ≤
        ((pseudoGoldenMean n)⁻¹ ^ n) ^ (l + 1) := by
    have hfact :
        ∑' k : ℕ, (x ((l + 1) * n + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ ((l + 1) * n + k + 1) =
          ((pseudoGoldenMean n)⁻¹ ^ n) ^ (l + 1) *
            ∑' k : ℕ, (x ((l + 1) * n + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
      rw [← pow_mul, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hexp : (l + 1) * n + k + 1 = (l + 1) * n + (k + 1) := by ring
      rw [hexp, pow_add]; ring
    rw [hfact]
    have htail1 := tsum_le_one_of_no_consec_ones hn (fun k ↦ hx2 ((l + 1) * n + k)) fun k ↦ by
      obtain ⟨i, hi, h0⟩ := hx0 ((l + 1) * n + k)
      exact ⟨i, hi, by simpa [Nat.add_assoc] using h0⟩
    nlinarith [pow_nonneg (pow_nonneg (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le) n) (l + 1)]
  have hstrict : (pseudoGoldenMean n)⁻¹ ^ n < (pseudoGoldenMean n)⁻¹ ^ (r + 1) :=
    pow_lt_pow_right_of_lt_one₀ (inv_pos.mpr (pseudoGoldenMean_pos hn))
      (inv_lt_one_of_one_lt₀ (pseudoGoldenMean_gt_one hn)) (by omega)
  have hl_pos : 0 < ((pseudoGoldenMean n)⁻¹ ^ n) ^ l :=
    pow_pos (pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hn)) n) l
  rw [hsplit1, hsplit2, hhead_eq]
  have halg :
      (1 - ((pseudoGoldenMean n)⁻¹ ^ n) ^ l) +
        ((pseudoGoldenMean n)⁻¹ ^ n) ^ l * (1 - (pseudoGoldenMean n)⁻¹ ^ (r + 1)) +
        ((pseudoGoldenMean n)⁻¹ ^ n) ^ (l + 1) =
      1 - ((pseudoGoldenMean n)⁻¹ ^ n) ^ l *
        ((pseudoGoldenMean n)⁻¹ ^ (r + 1) - (pseudoGoldenMean n)⁻¹ ^ n) := by
    rw [pow_succ']; ring
  nlinarith

/-- Lemma A.1(1): any sequence satisfying the standard restrictions
has base-$\beta$ sum in $[0, 1)$. -/
theorem tsum_mem_Ico_of_isStandardAdmissible {n : ℕ} (hn : 2 ≤ n) {x : ℕ → ℕ}
    (hx : IsStandardAdmissible n x) :
    (∑' k : ℕ, (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1)) ∈ Set.Ico 0 1 := by
  have hβ0 : 0 ≤ (pseudoGoldenMean n)⁻¹ := inv_nonneg.mpr (pseudoGoldenMean_pos hn).le
  refine ⟨tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ0 _), ?_⟩
  refine tsum_lt_one_of_no_consec_ones_ne hn hx.1 hx.2.1 ?_
  intro heq
  obtain ⟨k, hne⟩ := hx.2.2 0
  simp only [zero_add] at hne
  exact hne (congrFun heq k)

/-- The greedy digit sequence of any $x \in [0, 1)$ satisfies the standard restrictions. -/
theorem betaDigit_isStandardAdmissible {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    IsStandardAdmissible n (betaDigit n x) := by
  have hβ0 : 0 ≤ (pseudoGoldenMean n)⁻¹ := inv_nonneg.mpr (pseudoGoldenMean_pos hn).le
  refine ⟨betaDigit_lt_two hn hx, fun k ↦ ?_, fun m ↦ ?_⟩
  · by_contra hall
    push Not at hall
    have hrem := betaMap_iterate_eq_tsum hn hx k
    have hle : ∑ i ∈ Finset.range n,
          (betaDigit n x (k + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1) ≤
        ∑' i : ℕ, (betaDigit n x (k + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1) :=
      (summable_digit_geom hn (fun i ↦ betaDigit_lt_two hn hx (k + i))).sum_le_tsum
        (Finset.range n) (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ0 _))
    have hsum1 :
        ∑ i ∈ Finset.range n,
          (betaDigit n x (k + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1) = 1 := by
      rw [← sum_inv_pseudoGoldenMean_pow hn]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have h1 : betaDigit n x (k + i) = 1 := by
        have hlt := betaDigit_lt_two hn hx (k + i)
        have hne := hall i hi
        omega
      rw [h1, Nat.cast_one, one_mul]
    linarith [(betaMap_iterate_mem_Ico n hx k).2]
  · by_contra hall
    push Not at hall
    have hrem := betaMap_iterate_eq_tsum hn hx m
    have heq :
        (∑' k : ℕ, (betaDigit n x (m + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1)) = 1 := by
      have hcongr :
          (fun k : ℕ ↦ (betaDigit n x (m + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1)) =
            fun k : ℕ ↦ (extremalSeq n k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
        ext k
        rw [hall k]
      rw [hcongr, tsum_extremalSeq hn]
    linarith [(betaMap_iterate_mem_Ico n hx m).2]

/-- Lemma A.1(2): the greedy expansion is the unique base-$\beta$ expansion
of $x \in [0, 1)$ satisfying the standard restrictions. -/
theorem greedy_betaDigit_unique {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico 0 1)
    {y : ℕ → ℕ} (hy : IsStandardAdmissible n y)
    (hsum : x = ∑' k : ℕ, (y k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1)) :
    y = betaDigit n x := by
  classical
  by_contra hne
  have hex : ∃ m, y m ≠ betaDigit n x m := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let m := Nat.find hex
  have hm_ne : y m ≠ betaDigit n x m := Nat.find_spec hex
  have hm_min : ∀ k < m, y k = betaDigit n x k := fun k hk ↦ not_not.mp (Nat.find_min hex hk)
  have hx_adm := betaDigit_isStandardAdmissible hn hx
  have hsum_eq : (∑' k : ℕ, (y k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1)) =
      ∑' k : ℕ, (betaDigit n x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) :=
    hsum.symm.trans (eq_tsum_betaDigit hn hx)
  have hsy := summable_digit_geom hn hy.1
  have hsx := summable_digit_geom hn hx_adm.1
  rw [← hsy.sum_add_tsum_nat_add (m + 1), ← hsx.sum_add_tsum_nat_add (m + 1),
    Finset.sum_range_succ, Finset.sum_range_succ] at hsum_eq
  simp_rw [Nat.add_comm _ (m + 1)] at hsum_eq
  have hhead :
      ∑ k ∈ Finset.range m, (y k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
        ∑ k ∈ Finset.range m, (betaDigit n x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hm_min k (Finset.mem_range.mp hk)]
  have htail_y :
      ∑' k : ℕ, (y (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (m + 1 + k + 1) =
        (pseudoGoldenMean n)⁻¹ ^ (m + 1) *
          ∑' k : ℕ, (y (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hexp : m + 1 + k + 1 = (m + 1) + (k + 1) := by ring
    rw [hexp, pow_add]; ring
  have htail_x :
      ∑' k : ℕ, (betaDigit n x (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (m + 1 + k + 1) =
        (pseudoGoldenMean n)⁻¹ ^ (m + 1) *
          ∑' k : ℕ, (betaDigit n x (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hexp : m + 1 + k + 1 = (m + 1) + (k + 1) := by ring
    rw [hexp, pow_add]; ring
  rw [hhead, htail_y, htail_x] at hsum_eq
  have hcancel :
      (y m : ℝ) + ∑' k : ℕ, (y (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
        (betaDigit n x m : ℝ) +
          ∑' k : ℕ, (betaDigit n x (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
    have hpow_ne : (pseudoGoldenMean n)⁻¹ ^ (m + 1) ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero (pseudoGoldenMean_ne_zero hn))
    exact mul_left_cancel₀ hpow_ne (by linarith)
  have hy_tail := tsum_mem_Ico_of_isStandardAdmissible hn (hy.shift (m + 1))
  have hx_tail := tsum_mem_Ico_of_isStandardAdmissible hn (hx_adm.shift (m + 1))
  have hym2 := hy.1 m
  have hxm2 := hx_adm.1 m
  rcases Nat.eq_zero_or_pos (y m) with hy0 | hy1 <;>
    rcases Nat.eq_zero_or_pos (betaDigit n x m) with hx0 | hx1
  · omega
  · have hy0' : (y m : ℝ) = 0 := by simp [hy0]
    have hx1' : (betaDigit n x m : ℝ) = 1 := by
      have : betaDigit n x m = 1 := by omega
      simp [this]
    linarith [hy_tail.2, hx_tail.1]
  · have hy1' : (y m : ℝ) = 1 := by
      have : y m = 1 := by omega
      simp [this]
    have hx0' : (betaDigit n x m : ℝ) = 0 := by simp [hx0]
    linarith [hy_tail.1, hx_tail.2]
  · omega

/-- Lemma A.2: for two standard admissible sequences, the base-$\beta$ sum
order coincides with the lexicographic order. -/
theorem tsum_lt_iff_lex {n : ℕ} (hn : 2 ≤ n) {x y : ℕ → ℕ}
    (hx : IsStandardAdmissible n x) (hy : IsStandardAdmissible n y) :
    (∑' k : ℕ, (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1)) <
      (∑' k : ℕ, (y k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1)) ↔
    ∃ m : ℕ, (∀ k < m, x k = y k) ∧ x m < y m := by
  classical
  constructor
  · intro hlt
    have hne : x ≠ y := fun heq ↦ by subst heq; exact lt_irrefl _ hlt
    have hex : ∃ m, x m ≠ y m := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    let m := Nat.find hex
    have hm_ne : x m ≠ y m := Nat.find_spec hex
    have hm_min : ∀ k < m, x k = y k := fun k hk ↦ not_not.mp (Nat.find_min hex hk)
    refine ⟨m, hm_min, ?_⟩
    by_contra hge
    push Not at hge
    have hxm2 := hx.1 m
    have hym2 := hy.1 m
    have hxm1 : (x m : ℝ) = 1 := by
      have : x m = 1 := by omega
      simp [this]
    have hym0 : (y m : ℝ) = 0 := by
      have : y m = 0 := by omega
      simp [this]
    have hsx := summable_digit_geom hn hx.1
    have hsy := summable_digit_geom hn hy.1
    rw [← hsx.sum_add_tsum_nat_add (m + 1), ← hsy.sum_add_tsum_nat_add (m + 1),
      Finset.sum_range_succ, Finset.sum_range_succ] at hlt
    simp_rw [Nat.add_comm _ (m + 1)] at hlt
    have hhead :
        ∑ k ∈ Finset.range m, (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
          ∑ k ∈ Finset.range m, (y k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hm_min k (Finset.mem_range.mp hk)]
    have htail_x :
        ∑' k : ℕ, (x (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (m + 1 + k + 1) =
          (pseudoGoldenMean n)⁻¹ ^ (m + 1) *
            ∑' k : ℕ, (x (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hexp : m + 1 + k + 1 = (m + 1) + (k + 1) := by ring
      rw [hexp, pow_add]; ring
    have htail_y :
        ∑' k : ℕ, (y (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (m + 1 + k + 1) =
          (pseudoGoldenMean n)⁻¹ ^ (m + 1) *
            ∑' k : ℕ, (y (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hexp : m + 1 + k + 1 = (m + 1) + (k + 1) := by ring
      rw [hexp, pow_add]; ring
    rw [hhead, htail_x, htail_y, hxm1, hym0] at hlt
    have hpow_pos : 0 < (pseudoGoldenMean n)⁻¹ ^ (m + 1) :=
      pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hn)) _
    have hxt := tsum_mem_Ico_of_isStandardAdmissible hn (hx.shift (m + 1))
    have hyt := tsum_mem_Ico_of_isStandardAdmissible hn (hy.shift (m + 1))
    nlinarith [hxt.1, hyt.2]
  · rintro ⟨m, hm_min, hxm_lt⟩
    have hym2 := hy.1 m
    have hxm0 : (x m : ℝ) = 0 := by
      have : x m = 0 := by omega
      simp [this]
    have hym1 : (y m : ℝ) = 1 := by
      have : y m = 1 := by omega
      simp [this]
    have hsx := summable_digit_geom hn hx.1
    have hsy := summable_digit_geom hn hy.1
    rw [← hsx.sum_add_tsum_nat_add (m + 1), ← hsy.sum_add_tsum_nat_add (m + 1),
      Finset.sum_range_succ, Finset.sum_range_succ]
    simp_rw [Nat.add_comm _ (m + 1)]
    have hhead :
        ∑ k ∈ Finset.range m, (x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
          ∑ k ∈ Finset.range m, (y k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hm_min k (Finset.mem_range.mp hk)]
    have htail_x :
        ∑' k : ℕ, (x (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (m + 1 + k + 1) =
          (pseudoGoldenMean n)⁻¹ ^ (m + 1) *
            ∑' k : ℕ, (x (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hexp : m + 1 + k + 1 = (m + 1) + (k + 1) := by ring
      rw [hexp, pow_add]; ring
    have htail_y :
        ∑' k : ℕ, (y (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (m + 1 + k + 1) =
          (pseudoGoldenMean n)⁻¹ ^ (m + 1) *
            ∑' k : ℕ, (y (m + 1 + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hexp : m + 1 + k + 1 = (m + 1) + (k + 1) := by ring
      rw [hexp, pow_add]; ring
    rw [hhead, htail_x, htail_y, hxm0, hym1]
    have hpow_pos : 0 < (pseudoGoldenMean n)⁻¹ ^ (m + 1) :=
      pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hn)) _
    have hxt := tsum_mem_Ico_of_isStandardAdmissible hn (hx.shift (m + 1))
    have hyt := tsum_mem_Ico_of_isStandardAdmissible hn (hy.shift (m + 1))
    nlinarith [hxt.2, hyt.1]

/-- Predicate that a finite binary word `w : Fin m → ℕ` belongs to $\Omega_m$:
every digit is in $\{0, 1\}$ and there are no $n$ consecutive $1$'s. -/
def IsAdmissibleWord (n m : ℕ) (w : Fin m → ℕ) : Prop :=
  (∀ k : Fin m, w k < 2) ∧
  ∀ k : Fin (m + 1 - n), ∃ i : Fin n, w ⟨k.1 + i.1, by omega⟩ = 0

instance instDecidablePredIsAdmissibleWord (n m : ℕ) :
    DecidablePred (IsAdmissibleWord n m) := fun w ↦ by
  unfold IsAdmissibleWord
  infer_instance

/-- The finite set $\Omega_m$ of admissible prefixes of length $m$. -/
abbrev AdmissibleWord (n m : ℕ) := { w : Fin m → ℕ // IsAdmissibleWord n m w }

instance instFintypeAdmissibleWord (n m : ℕ) : Fintype (AdmissibleWord n m) :=
  Fintype.ofEquiv
    { w : Fin m → Fin 2 // IsAdmissibleWord n m (fun i ↦ (w i).1) }
    { toFun := fun w ↦ ⟨fun i ↦ (w.1 i).1, w.2⟩
      invFun := fun w ↦ ⟨fun i ↦ ⟨w.1 i, w.2.1 i⟩, by
        convert w.2 using 1⟩
      left_inv := fun w ↦ by ext i; rfl
      right_inv := fun w ↦ by ext i; rfl }

lemma betaDigit_prefix_isAdmissibleWord {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico 0 1)
    (m : ℕ) : IsAdmissibleWord n m (fun k : Fin m ↦ betaDigit n x k.1) := by
  refine ⟨fun k ↦ betaDigit_lt_two hn hx k.1, fun k ↦ ?_⟩
  obtain ⟨i, hi, h0⟩ := (betaDigit_isStandardAdmissible hn hx).2.1 k.1
  exact ⟨⟨i, hi⟩, h0⟩

/-- Recursive helper computing the number $r(w)$ of trailing $1$'s at the end of a finite word. -/
def trailingOnesAux : ∀ {m : ℕ}, (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, w =>
    if w ⟨m, Nat.lt_succ_self m⟩ = 1 then trailingOnesAux (fun i ↦ w i.castSucc) + 1 else 0

lemma trailingOnesAux_zero (w : Fin 0 → ℕ) : trailingOnesAux w = 0 := rfl

lemma trailingOnesAux_succ {m : ℕ} (w : Fin (m + 1) → ℕ) :
    trailingOnesAux w =
      if w ⟨m, Nat.lt_succ_self m⟩ = 1 then trailingOnesAux (fun i ↦ w i.castSucc) + 1 else 0 :=
  rfl

/-- The number $r(J)$ of $1$'s in succession at the end of $J \in \Omega_m$. -/
def trailingOnes {n m : ℕ} (J : AdmissibleWord n m) : ℕ :=
  trailingOnesAux J.1

lemma trailingOnes_def {n m : ℕ} (J : AdmissibleWord n m) :
    trailingOnes J = trailingOnesAux J.1 := rfl

lemma trailingOnesAux_le_len : ∀ {m : ℕ} (w : Fin m → ℕ), trailingOnesAux w ≤ m
  | 0, _ => le_rfl
  | m + 1, w => by
    simp only [trailingOnesAux]
    split_ifs
    · exact Nat.succ_le_succ (trailingOnesAux_le_len _)
    · exact Nat.zero_le _

lemma trailingOnes_le_len {n m : ℕ} (J : AdmissibleWord n m) : trailingOnes J ≤ m :=
  trailingOnesAux_le_len J.1

lemma trailingOnesAux_eq_one_of_lt :
    ∀ {m : ℕ} (w : Fin m → ℕ) {i : ℕ} (hi : i < trailingOnesAux w),
      w ⟨m - 1 - i, by have := trailingOnesAux_le_len w; omega⟩ = 1
  | 0, _, i, hi => by simp [trailingOnesAux] at hi
  | m + 1, w, i, hi => by
    simp only [trailingOnesAux] at hi
    split_ifs at hi with hlast
    · rcases i with _ | i
      · simpa using hlast
      · have hi' : i < trailingOnesAux (fun j : Fin m ↦ w j.castSucc) := by omega
        have hrec := trailingOnesAux_eq_one_of_lt (fun j : Fin m ↦ w j.castSucc) hi'
        have hidx : (⟨m + 1 - 1 - (i + 1), by
            have := trailingOnesAux_le_len (fun j : Fin m ↦ w j.castSucc); omega⟩ : Fin (m + 1)) =
            (⟨m - 1 - i, by
              have := trailingOnesAux_le_len (fun j : Fin m ↦ w j.castSucc)
              omega⟩ : Fin m).castSucc := by
          simp only [Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.mk.injEq]
          omega
        rw [hidx]
        exact hrec
    · omega

lemma trailingOnesAux_stop_ne_one :
    ∀ {m : ℕ} (w : Fin m → ℕ) (hlt : trailingOnesAux w < m),
      w ⟨m - 1 - trailingOnesAux w, by omega⟩ ≠ 1
  | 0, _, hlt => by simp at hlt
  | m + 1, w, hlt => by
    simp only [trailingOnesAux] at hlt ⊢
    split_ifs with hlast
    · have hlen := trailingOnesAux_le_len (fun j : Fin m ↦ w j.castSucc)
      have hlt' : trailingOnesAux (fun j : Fin m ↦ w j.castSucc) < m := by
        simp only [hlast, ↓reduceIte] at hlt
        omega
      have hrec := trailingOnesAux_stop_ne_one (fun j : Fin m ↦ w j.castSucc) hlt'
      have hidx : (⟨m + 1 - 1 - (trailingOnesAux (fun j : Fin m ↦ w j.castSucc) + 1),
          by omega⟩ : Fin (m + 1)) =
          (⟨m - 1 - trailingOnesAux (fun j : Fin m ↦ w j.castSucc),
            by omega⟩ : Fin m).castSucc := by
        simp only [Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.mk.injEq]
        omega
      rw [hidx]
      exact hrec
    · simpa using hlast

lemma trailingOnes_lt_n {n m : ℕ} (hn : 2 ≤ n) (J : AdmissibleWord n m) :
    trailingOnes J < n := by
  by_contra hge
  push Not at hge
  have hlen := trailingOnes_le_len J
  have hk : m - n < m + 1 - n := by omega
  obtain ⟨i, hi0⟩ := J.2.2 ⟨m - n, hk⟩
  have hlt_tr : m - 1 - (m - n + i.1) < trailingOnes J := by omega
  have heq1 := trailingOnesAux_eq_one_of_lt J.1 hlt_tr
  have hidx : (⟨m - 1 - (m - 1 - (m - n + i.1)), by
      have := trailingOnesAux_le_len J.1; omega⟩ : Fin m) = ⟨m - n + i.1, by omega⟩ := by
    simp only [Fin.mk.injEq]
    omega
  have heq' := congrArg J.1 hidx
  rw [heq'] at heq1
  rw [heq1] at hi0
  exact absurd hi0 (by decide)

/-- Left endpoint $L_{J,m} = \sum_{k=0}^{m-1} j_k \beta^{-(k+1)}$ of the cylinder $I_{J,m}$. -/
noncomputable def cylinderLeft {n m : ℕ} (J : AdmissibleWord n m) : ℝ :=
  ∑ k : Fin m, (J.1 k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k.1 + 1)

lemma cylinderLeft_def {n m : ℕ} (J : AdmissibleWord n m) :
    cylinderLeft J = ∑ k : Fin m, (J.1 k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k.1 + 1) := rfl

/-- Normalized cylinder width $K(J) = \sum_{k=1}^{n - r(J)} \beta^{-k}$ of Section 3. -/
noncomputable def cylinderScale {n m : ℕ} (J : AdmissibleWord n m) : ℝ :=
  ∑ k ∈ Finset.range (n - trailingOnes J), (pseudoGoldenMean n)⁻¹ ^ (k + 1)

lemma cylinderScale_def {n m : ℕ} (J : AdmissibleWord n m) :
    cylinderScale J =
      ∑ k ∈ Finset.range (n - trailingOnes J), (pseudoGoldenMean n)⁻¹ ^ (k + 1) := rfl

lemma cylinderScale_pos {n m : ℕ} (hn : 2 ≤ n) (J : AdmissibleWord n m) :
    0 < cylinderScale J := by
  have htr := trailingOnes_lt_n hn J
  refine Finset.sum_pos (fun k _ ↦ pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hn)) _)
    ⟨0, Finset.mem_range.mpr (by omega)⟩

lemma cylinderScale_le_one {n m : ℕ} (hn : 2 ≤ n) (J : AdmissibleWord n m) :
    cylinderScale J ≤ 1 := by
  have hβ0 : 0 ≤ (pseudoGoldenMean n)⁻¹ := inv_nonneg.mpr (pseudoGoldenMean_pos hn).le
  rw [cylinderScale, ← sum_inv_pseudoGoldenMean_pow hn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le n _))
    (fun _ _ _ ↦ pow_nonneg hβ0 _)

/-- Equation `(3.1)` (`\eqref{IJdef}`): the cylinder interval
$I_{J,m} = [L_{J,m}, L_{J,m} + \beta^{-m} K(J))$. -/
noncomputable def cylinderInterval {n m : ℕ} (J : AdmissibleWord n m) : Set ℝ :=
  Set.Ico (cylinderLeft J)
    (cylinderLeft J + (pseudoGoldenMean n)⁻¹ ^ m * cylinderScale J)

lemma cylinderInterval_def {n m : ℕ} (J : AdmissibleWord n m) :
    cylinderInterval J = Set.Ico (cylinderLeft J)
      (cylinderLeft J + (pseudoGoldenMean n)⁻¹ ^ m * cylinderScale J) := rfl

private def canonicalExt {n m : ℕ} (J : AdmissibleWord n m) (k : ℕ) : ℕ :=
  if hk : k < m then J.1 ⟨k, hk⟩
  else extremalSeq n (k - m + trailingOnes J)

private def zeroExt {n m : ℕ} (J : AdmissibleWord n m) (k : ℕ) : ℕ :=
  if hk : k < m then J.1 ⟨k, hk⟩ else 0

private lemma zeroExt_isStandardAdmissible {n m : ℕ} (hn : 2 ≤ n) (J : AdmissibleWord n m) :
    IsStandardAdmissible n (zeroExt J) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun l ↦ ?_⟩
  · dsimp [zeroExt]
    split_ifs with hk
    · exact J.2.1 ⟨k, hk⟩
    · omega
  · by_cases hkm : k + n ≤ m
    · obtain ⟨i, hi0⟩ := J.2.2 ⟨k, by omega⟩
      refine ⟨i.1, i.2, ?_⟩
      dsimp [zeroExt]
      rw [dite_eq_left (by omega)]
      exact hi0
    · refine ⟨n - 1, by omega, ?_⟩
      dsimp [zeroExt]
      rw [dite_eq_right (by omega)]
  · by_cases h0 : (max l m - l + 1) % n = 0
    · have h1 : (max l m + 1 - l + 1) % n ≠ 0 := by
        have hid : max l m + 1 - l + 1 = (max l m - l + 1) + 1 := by omega
        rw [hid, Nat.add_mod, h0]
        simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
      refine ⟨max l m + 1 - l, ?_⟩
      dsimp [zeroExt, extremalSeq]
      rw [dite_eq_right (by omega), ite_eq_right h1]
      omega
    · refine ⟨max l m - l, ?_⟩
      dsimp [zeroExt, extremalSeq]
      rw [dite_eq_right (by omega), ite_eq_right h0]
      omega

private lemma zeroExt_tsum_eq {n m : ℕ} (hn : 2 ≤ n) (J : AdmissibleWord n m) :
    (∑' i : ℕ, (zeroExt J i : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1)) = cylinderLeft J := by
  have hsy := summable_digit_geom hn (zeroExt_isStandardAdmissible hn J).1
  rw [← hsy.sum_add_tsum_nat_add m]
  simp_rw [Nat.add_comm _ m]
  have hhead : ∑ i ∈ Finset.range m, (zeroExt J i : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1) =
      cylinderLeft J := by
    rw [cylinderLeft, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [zeroExt, i.2]
  have htail :
      ∑' i : ℕ, (zeroExt J (m + i) : ℝ) * ((pseudoGoldenMean n) ^ (m + i + 1))⁻¹ = 0 := by
    have hzero : ∀ i : ℕ,
        (zeroExt J (m + i) : ℝ) * ((pseudoGoldenMean n) ^ (m + i + 1))⁻¹ = 0 := fun i ↦ by
      dsimp [zeroExt]
      rw [dite_eq_right (by omega), Nat.cast_zero, zero_mul]
    simp [hzero]
  have htail' :
      ∑' i : ℕ, (zeroExt J (m + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (m + i + 1) = 0 := by
    simpa [inv_pow] using htail
  rw [hhead, htail', add_zero]

private lemma canonicalExt_digits_no_consec_ones {n m : ℕ} (hn : 2 ≤ n)
    (J : AdmissibleWord n m) :
    (∀ k : ℕ, canonicalExt J k < 2) ∧ (∀ k : ℕ, ∃ i < n, canonicalExt J (k + i) = 0) := by
  have htr := trailingOnes_lt_n hn J
  have hlen := trailingOnes_le_len J
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · dsimp [canonicalExt]
    split_ifs with hk
    · exact J.2.1 ⟨k, hk⟩
    · exact extremalSeq_lt_two n _
  · by_cases hkm : k + n ≤ m
    · obtain ⟨i, hi0⟩ := J.2.2 ⟨k, by omega⟩
      refine ⟨i.1, i.2, ?_⟩
      dsimp [canonicalExt]
      rw [dite_eq_left (by omega)]
      exact hi0
    · by_cases hk_ge_m : m ≤ k
      · let q := k - m + trailingOnes J
        let r0 := q % n
        let i0 := n - 1 - r0
        have hr0_lt : r0 < n := Nat.mod_lt q (by omega)
        have hi0_lt : i0 < n := by omega
        refine ⟨i0, hi0_lt, ?_⟩
        dsimp [canonicalExt]
        rw [dite_eq_right (by omega)]
        have hmod0 : ((k + i0 - m + trailingOnes J) + 1) % n = 0 := by
          have hdm : n * (q / n) + r0 = q := Nat.div_add_mod q n
          have hk_sub : k - m + m = k := Nat.sub_add_cancel hk_ge_m
          have h1 : k + i0 - m + trailingOnes J = q + i0 := by
            dsimp only [q]
            omega
          have h2 : q + i0 + 1 = n * (q / n + 1) := by
            dsimp only [i0]
            rw [Nat.mul_add, mul_one]
            omega
          rw [h1, h2, Nat.mul_mod_right]
        simp [extremalSeq, hmod0]
      · let s := m - k
        have hs1 : 1 ≤ s := by omega
        have hsn : s < n := by omega
        by_cases htr_ge : s ≤ trailingOnes J
        · refine ⟨s + (n - 1 - trailingOnes J), by omega, ?_⟩
          dsimp [canonicalExt]
          rw [dite_eq_right (by omega)]
          have hidx : k + (s + (n - 1 - trailingOnes J)) - m + trailingOnes J = n - 1 := by
            omega
          rw [hidx]
          simp [extremalSeq, Nat.sub_add_cancel (by omega : 1 ≤ n)]
        · have htr_lt_s : trailingOnes J < s := by omega
          have htr_lt_m : trailingOnes J < m := by omega
          have hstop := trailingOnesAux_stop_ne_one J.1 htr_lt_m
          have hlt2 := J.2.1 ⟨m - 1 - trailingOnes J, by omega⟩
          refine ⟨m - 1 - trailingOnes J - k, by omega, ?_⟩
          dsimp [canonicalExt]
          rw [dite_eq_left (by omega)]
          have hidx : (⟨k + (m - 1 - trailingOnes J - k), by omega⟩ : Fin m) =
              ⟨m - 1 - trailingOnes J, by omega⟩ := by
            simp only [Fin.mk.injEq]
            omega
          rw [hidx]
          change J.1 ⟨m - 1 - trailingOnes J, _⟩ = 0
          change J.1 ⟨m - 1 - trailingOnes J, _⟩ ≠ 1 at hstop
          omega

private lemma canonicalExt_tsum_eq {n m : ℕ} (hn : 2 ≤ n) (J : AdmissibleWord n m) :
    (∑' i : ℕ, (canonicalExt J i : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1)) =
      cylinderLeft J + (pseudoGoldenMean n)⁻¹ ^ m * cylinderScale J := by
  have htr := trailingOnes_lt_n hn J
  let y := canonicalExt J
  have hy_adm := canonicalExt_digits_no_consec_ones hn J
  have hsy := summable_digit_geom hn hy_adm.1
  rw [← hsy.sum_add_tsum_nat_add m]
  simp_rw [Nat.add_comm _ m]
  have hhead_y :
      ∑ i ∈ Finset.range m, (y i : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1) =
        cylinderLeft J := by
    rw [cylinderLeft, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [y, canonicalExt, i.2]
  have htail_y :
      ∑' i : ℕ, (y (m + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (m + i + 1) =
        (pseudoGoldenMean n)⁻¹ ^ m * cylinderScale J := by
    have hfact :
        ∑' i : ℕ, (y (m + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (m + i + 1) =
          (pseudoGoldenMean n)⁻¹ ^ m *
            ∑' i : ℕ, (y (m + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun i ↦ ?_
      have hexp : m + i + 1 = m + (i + 1) := by ring
      rw [hexp, pow_add]; ring
    rw [hfact]
    congr 1
    have hext_shift :
        (∑' i : ℕ, (y (m + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1)) =
          ∑' i : ℕ,
            (extremalSeq n (trailingOnes J + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1) := by
      refine tsum_congr fun i ↦ ?_
      dsimp [y, canonicalExt]
      rw [dite_eq_right (by omega),
        Nat.add_sub_cancel_left, Nat.add_comm i (trailingOnes J)]
    rw [hext_shift]
    have hs_ext := summable_digit_geom hn (fun i ↦ extremalSeq_lt_two n (trailingOnes J + i))
    rw [← hs_ext.sum_add_tsum_nat_add (n - trailingOnes J)]
    simp_rw [Nat.add_comm _ (n - trailingOnes J)]
    have hhead_K :
        ∑ i ∈ Finset.range (n - trailingOnes J),
          (extremalSeq n (trailingOnes J + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1) =
        ∑ i ∈ Finset.range (n - 1 - trailingOnes J), (pseudoGoldenMean n)⁻¹ ^ (i + 1) := by
      have hsub1 : n - 1 - trailingOnes J + 1 = n - trailingOnes J := by omega
      have hsp := Finset.sum_range_succ
        (fun i ↦ (extremalSeq n (trailingOnes J + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1))
        (n - 1 - trailingOnes J)
      rw [hsub1] at hsp
      rw [hsp]
      have hzero : extremalSeq n (trailingOnes J + (n - 1 - trailingOnes J)) = 0 := by
        dsimp [extremalSeq]
        have hmod : (trailingOnes J + (n - 1 - trailingOnes J) + 1) % n = 0 := by
          rw [show trailingOnes J + (n - 1 - trailingOnes J) + 1 = n by omega, Nat.mod_self]
        simp [hmod]
      rw [hzero, Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hne0 : (trailingOnes J + i + 1) % n ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [extremalSeq, hne0]
    have htail_1 :
        ∑' i : ℕ, (extremalSeq n (trailingOnes J + (n - trailingOnes J + i)) : ℝ) *
          (pseudoGoldenMean n)⁻¹ ^ (n - trailingOnes J + i + 1) =
        (pseudoGoldenMean n)⁻¹ ^ (n - trailingOnes J) := by
      have harg : ∀ i : ℕ, extremalSeq n (trailingOnes J + (n - trailingOnes J + i)) =
          extremalSeq n i := fun i ↦ by
        have hid : trailingOnes J + (n - trailingOnes J + i) = 1 * n + i := by omega
        rw [hid, extremalSeq_shift]
      have hfact2 :
          ∑' i : ℕ, (extremalSeq n (trailingOnes J + (n - trailingOnes J + i)) : ℝ) *
            (pseudoGoldenMean n)⁻¹ ^ (n - trailingOnes J + i + 1) =
          (pseudoGoldenMean n)⁻¹ ^ (n - trailingOnes J) *
            ∑' i : ℕ, (extremalSeq n i : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun i ↦ ?_
        rw [harg i]
        have hexp : n - trailingOnes J + i + 1 = (n - trailingOnes J) + (i + 1) := by ring
        rw [hexp, pow_add]; ring
      rw [hfact2, tsum_extremalSeq hn, mul_one]
    rw [hhead_K, htail_1, cylinderScale]
    have hsub1 : n - 1 - trailingOnes J + 1 = n - trailingOnes J := by omega
    have hK := Finset.sum_range_succ (fun i ↦ (pseudoGoldenMean n)⁻¹ ^ (i + 1))
      (n - 1 - trailingOnes J)
    rw [hsub1] at hK
    exact hK.symm
  rw [hhead_y, htail_y]

lemma cylinderInterval_subset_Ico {n m : ℕ} (hn : 2 ≤ n) (J : AdmissibleWord n m) :
    cylinderInterval J ⊆ Set.Ico 0 1 := by
  intro x hx
  have hβ0 : 0 ≤ (pseudoGoldenMean n)⁻¹ := inv_nonneg.mpr (pseudoGoldenMean_pos hn).le
  have hleft : 0 ≤ cylinderLeft J :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ0 _)
  have hy := canonicalExt_digits_no_consec_ones hn J
  have hright := tsum_le_one_of_no_consec_ones hn hy.1 hy.2
  rw [canonicalExt_tsum_eq hn J] at hright
  exact ⟨hleft.trans hx.1, lt_of_lt_of_le hx.2 hright⟩

/-- Lemma A.3 and Proposition 3.1(4):
$x \in [0, 1)$ has greedy prefix $J \in \Omega_m$ if and only if $x \in I_{J,m}$. -/
theorem prefix_eq_iff_mem_cylinderInterval {n m : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico 0 1) (J : AdmissibleWord n m) :
    (∀ k : Fin m, betaDigit n x k.1 = J.1 k) ↔ x ∈ cylinderInterval J := by
  have hx_adm := betaDigit_isStandardAdmissible hn hx
  have hsum_x := eq_tsum_betaDigit hn hx
  have hsx := summable_digit_geom hn hx_adm.1
  have htr := trailingOnes_lt_n hn J
  have hlen := trailingOnes_le_len J
  have hβ0 : 0 ≤ (pseudoGoldenMean n)⁻¹ := inv_nonneg.mpr (pseudoGoldenMean_pos hn).le
  constructor
  · intro hpref
    rw [cylinderInterval_def, Set.mem_Ico]
    rw [← hsx.sum_add_tsum_nat_add m] at hsum_x
    simp_rw [Nat.add_comm _ m] at hsum_x
    have hhead :
        ∑ k ∈ Finset.range m, (betaDigit n x k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
          cylinderLeft J := by
      rw [cylinderLeft, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hpref k]
    have htail :
        ∑' k : ℕ, (betaDigit n x (m + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (m + k + 1) =
          (pseudoGoldenMean n)⁻¹ ^ m *
            ∑' k : ℕ, (betaDigit n x (m + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hexp : m + k + 1 = m + (k + 1) := by ring
      rw [hexp, pow_add]; ring
    rw [hhead, htail] at hsum_x
    have hrem_nonneg :
        0 ≤ ∑' k : ℕ, (betaDigit n x (m + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) :=
      tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ0 _)
    refine ⟨by nlinarith [pow_nonneg hβ0 m], ?_⟩
    have hrem_lt :
        (∑' k : ℕ, (betaDigit n x (m + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1)) <
          cylinderScale J := by
      have hex0 : ∃ s < n - trailingOnes J, betaDigit n x (m + s) = 0 := by
        by_contra hall
        push Not at hall
        obtain ⟨i, hi_lt, hi0⟩ := hx_adm.2.1 (m - trailingOnes J)
        have hm_sub : m - trailingOnes J + trailingOnes J = m := Nat.sub_add_cancel hlen
        by_cases hitr : i < trailingOnes J
        · have hidx_lt : m - trailingOnes J + i < m := by omega
          have heq_pref := hpref ⟨m - trailingOnes J + i, hidx_lt⟩
          have htr_lt : m - 1 - (m - trailingOnes J + i) < trailingOnes J := by omega
          have heq1 := trailingOnesAux_eq_one_of_lt J.1 htr_lt
          have hfin : (⟨m - 1 - (m - 1 - (m - trailingOnes J + i)), by
              have := trailingOnesAux_le_len J.1; omega⟩ : Fin m) =
              ⟨m - trailingOnes J + i, hidx_lt⟩ := by
            simp only [Fin.mk.injEq]
            omega
          have heq1' := congrArg J.1 hfin
          rw [heq1'] at heq1
          rw [heq_pref, heq1] at hi0
          exact absurd hi0 (by decide)
        · have hs_lt : i - trailingOnes J < n - trailingOnes J := by omega
          have hs_eq : m - trailingOnes J + i = m + (i - trailingOnes J) := by omega
          rw [hs_eq] at hi0
          exact hall (i - trailingOnes J) hs_lt hi0
      classical
      let s := Nat.find hex0
      have hs_lt : s < n - trailingOnes J := (Nat.find_spec hex0).1
      have hs0 : betaDigit n x (m + s) = 0 := (Nat.find_spec hex0).2
      have hst := summable_digit_geom hn (fun k ↦ hx_adm.1 (m + k))
      rw [← hst.sum_add_tsum_nat_add (s + 1), Finset.sum_range_succ, hs0, Nat.cast_zero,
        zero_mul, add_zero]
      simp_rw [Nat.add_comm _ (s + 1)]
      have hsum_s :
          ∑ k ∈ Finset.range s, (betaDigit n x (m + k) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) =
            ∑ k ∈ Finset.range s, (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hne0 : betaDigit n x (m + k) ≠ 0 := fun h0 ↦
          Nat.find_min hex0 hk ⟨by omega, h0⟩
        have h1 : betaDigit n x (m + k) = 1 := by
          have := hx_adm.1 (m + k)
          omega
        rw [h1, Nat.cast_one, one_mul]
      have htail_s :
          ∑' k : ℕ, (betaDigit n x (m + (s + 1 + k)) : ℝ) *
              (pseudoGoldenMean n)⁻¹ ^ (s + 1 + k + 1) =
            (pseudoGoldenMean n)⁻¹ ^ (s + 1) *
              ∑' k : ℕ, (betaDigit n x (m + s + 1 + k) : ℝ) *
                (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        have hexp : s + 1 + k + 1 = (s + 1) + (k + 1) := by ring
        have harg : m + (s + 1 + k) = m + s + 1 + k := by ring
        rw [hexp, harg, pow_add]; ring
      rw [hsum_s, htail_s]
      have htail_lt1 := tsum_mem_Ico_of_isStandardAdmissible hn (hx_adm.shift (m + s + 1))
      have hsplit_K : cylinderScale J =
          (∑ k ∈ Finset.range s, (pseudoGoldenMean n)⁻¹ ^ (k + 1)) +
            (pseudoGoldenMean n)⁻¹ ^ (s + 1) +
            ∑ k ∈ Finset.range (n - trailingOnes J - (s + 1)),
              (pseudoGoldenMean n)⁻¹ ^ (s + 1 + k + 1) := by
        rw [cylinderScale]
        have h1 := Finset.sum_range_add (fun k ↦ (pseudoGoldenMean n)⁻¹ ^ (k + 1))
          (s + 1) (n - trailingOnes J - (s + 1))
        rw [Nat.add_sub_of_le (by omega), Finset.sum_range_succ] at h1
        exact h1
      rw [hsplit_K]
      have hpow_pos : 0 < (pseudoGoldenMean n)⁻¹ ^ (s + 1) :=
        pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hn)) _
      have hrest_nonneg :
          0 ≤ ∑ k ∈ Finset.range (n - trailingOnes J - (s + 1)),
            (pseudoGoldenMean n)⁻¹ ^ (s + 1 + k + 1) :=
        Finset.sum_nonneg fun k _ ↦ pow_nonneg hβ0 _
      nlinarith [htail_lt1.2]
    have hpow_pos : 0 < (pseudoGoldenMean n)⁻¹ ^ m :=
      pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hn)) m
    nlinarith
  · intro hxI
    rw [cylinderInterval_def, Set.mem_Ico] at hxI
    classical
    by_contra hne_pref
    push Not at hne_pref
    obtain ⟨k0, hk0⟩ := hne_pref
    have hex : ∃ k, ∃ (hk : k < m), betaDigit n x k ≠ J.1 ⟨k, hk⟩ :=
      ⟨k0.1, k0.2, hk0⟩
    let k := Nat.find hex
    obtain ⟨hk_lt, hk_ne⟩ := Nat.find_spec hex
    change betaDigit n x k ≠ J.1 ⟨k, hk_lt⟩ at hk_ne
    have hk_min : ∀ j < k, ∀ (hj : j < m), betaDigit n x j = J.1 ⟨j, hj⟩ := fun j hj hj_m ↦
      not_not.mp (Nat.find_min hex hj ⟨hj_m, ·⟩)
    have hxj := hx_adm.1 k
    have hJk := J.2.1 ⟨k, hk_lt⟩
    rcases Nat.eq_zero_or_pos (betaDigit n x k) with hxk0 | hxk1
    · have hJk1 : J.1 ⟨k, hk_lt⟩ = 1 := by omega
      let z := zeroExt J
      have hz_adm := zeroExt_isStandardAdmissible hn J
      have hz_sum := zeroExt_tsum_eq hn J
      have hlex : ∃ i, (∀ j < i, betaDigit n x j = z j) ∧ betaDigit n x i < z i := by
        refine ⟨k, fun j hj ↦ ?_, ?_⟩
        · dsimp [z, zeroExt]
          rw [dite_eq_left (by omega)]
          exact hk_min j hj (by omega)
        · dsimp [z, zeroExt]
          rw [dite_eq_left hk_lt]
          omega
      have hlt_x := (tsum_lt_iff_lex hn hx_adm hz_adm).mpr hlex
      rw [← hsum_x, hz_sum] at hlt_x
      linarith [hxI.1]
    · have hxk_eq1 : betaDigit n x k = 1 := by omega
      have hJk0 : J.1 ⟨k, hk_lt⟩ = 0 := by omega
      let y := canonicalExt J
      have hy_dig := canonicalExt_digits_no_consec_ones hn J
      have hy_sum := canonicalExt_tsum_eq hn J
      have hsy := summable_digit_geom hn hy_dig.1
      have hle_yx :
          (∑' i : ℕ, (y i : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1)) ≤
            ∑' i : ℕ, (betaDigit n x i : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1) := by
        rw [← hsy.sum_add_tsum_nat_add (k + 1), ← hsx.sum_add_tsum_nat_add (k + 1),
          Finset.sum_range_succ, Finset.sum_range_succ]
        simp_rw [Nat.add_comm _ (k + 1)]
        have hpre_eq :
            ∑ i ∈ Finset.range k, (y i : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1) =
              ∑ i ∈ Finset.range k, (betaDigit n x i : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          dsimp [y, canonicalExt]
          rw [dite_eq_left (by omega), hk_min i hi (by omega)]
        have hyk0 : y k = 0 := by
          dsimp [y, canonicalExt]
          rw [dite_eq_left hk_lt, hJk0]
        have htail_y_le :
            (∑' i : ℕ, (y (k + 1 + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1 + i + 1)) ≤
              (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
          have hfact :
              ∑' i : ℕ, (y (k + 1 + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1 + i + 1) =
                (pseudoGoldenMean n)⁻¹ ^ (k + 1) *
                  ∑' i : ℕ, (y (k + 1 + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (i + 1) := by
            rw [← tsum_mul_left]
            refine tsum_congr fun i ↦ ?_
            have hexp : k + 1 + i + 1 = (k + 1) + (i + 1) := by ring
            rw [hexp, pow_add]; ring
          rw [hfact]
          have h1 := tsum_le_one_of_no_consec_ones hn (fun i ↦ hy_dig.1 (k + 1 + i)) fun i ↦ by
            obtain ⟨j, hj, hj0⟩ := hy_dig.2 (k + 1 + i)
            exact ⟨j, hj, by simpa [Nat.add_assoc] using hj0⟩
          nlinarith [pow_nonneg hβ0 (k + 1)]
        have htail_x_nonneg :
            0 ≤ ∑' i : ℕ,
              (betaDigit n x (k + 1 + i) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1 + i + 1) :=
          tsum_nonneg fun i ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ0 _)
        dsimp only [y] at hyk0 htail_y_le
        rw [hpre_eq, hyk0, hxk_eq1, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero]
        linarith
      rw [hy_sum, ← hsum_x] at hle_yx
      linarith [hxI.2]

/-- Proposition 3.1(1): distinct cylinder intervals $I_{J,m}$ and $I_{J',m}$
are disjoint. -/
theorem cylinderInterval_pairwiseDisjoint {n m : ℕ} (hn : 2 ≤ n) :
    Pairwise fun J J' : AdmissibleWord n m ↦
      Disjoint (cylinderInterval J) (cylinderInterval J') := by
  intro J J' hne
  rw [Set.disjoint_left]
  intro x hxJ hxJ'
  have hx : x ∈ Set.Ico 0 1 := cylinderInterval_subset_Ico hn J hxJ
  have h1 := (prefix_eq_iff_mem_cylinderInterval hn hx J).mpr hxJ
  have h2 := (prefix_eq_iff_mem_cylinderInterval hn hx J').mpr hxJ'
  apply hne
  ext k
  exact (h1 k).symm.trans (h2 k)

/-- Proposition 3.1(2): the cylinder intervals $I_{J,m}$ for $J \in \Omega_m$
partition $[0, 1)$. -/
theorem iUnion_cylinderInterval_eq_Ico {n m : ℕ} (hn : 2 ≤ n) :
    (⋃ J : AdmissibleWord n m, cylinderInterval J) = Set.Ico 0 1 := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨J, hxJ⟩
    exact cylinderInterval_subset_Ico hn J hxJ
  · intro hx
    let J : AdmissibleWord n m :=
      ⟨fun k : Fin m ↦ betaDigit n x k.1, betaDigit_prefix_isAdmissibleWord hn hx m⟩
    exact ⟨J, (prefix_eq_iff_mem_cylinderInterval hn hx J).mp fun _ ↦ rfl⟩

/-- Proposition 3.1(3): every $x \in [0, 1)$ has a unique base-$\beta$
expansion $x = \sum_{k=0}^\infty x_k \beta^{-(k+1)}$ obeying the standard restrictions. -/
theorem existsUnique_admissible_expansion {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    ∃! y : ℕ → ℕ, IsStandardAdmissible n y ∧
      x = ∑' k : ℕ, (y k : ℝ) * (pseudoGoldenMean n)⁻¹ ^ (k + 1) := by
  refine ⟨betaDigit n x, ⟨betaDigit_isStandardAdmissible hn hx, eq_tsum_betaDigit hn hx⟩, ?_⟩
  rintro y ⟨hy_adm, hy_sum⟩
  exact greedy_betaDigit_unique hn hx hy_adm hy_sum

end Papers.arxiv_2404_08387
