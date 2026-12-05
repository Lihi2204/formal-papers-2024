module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Zhen-Hang Yang, "Absolutely
   monotonic functions related to the asymptotic formula for the complete elliptic integral of
   the first kind", arXiv:2405.19651, https://arxiv.org/abs/2405.19651. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19651.Step1

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.MonotoneConvergence
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic

/-!
# Step 2 and Step 3: Absolute Monotonicity of `G'` and Monotonicity and Limit of `b_n / W_n`

Establishes the Maclaurin series representations of `g_0` and `g`, proves the sign pattern of
`u_n`, the zero-sum identity `∑ u_n = 0`, and the strict positivity of the partial sums `v_n`.
Deduces the absolute monotonicity of `g` and `G'` on `(0, 1)` (Step 2), and proves that
`{b_n / W_n}_{n ≥ 1}` is strictly increasing with limit `4` (Step 3).

## Main declarations

* `Papers.arxiv_2405_19651.hasSum_auxLittleG0`: Maclaurin series `g_0(x) = ∑ u_n x^n` on
  `(-1, 1)`.
* `Papers.arxiv_2405_19651.uSeq_zero`, `Papers.arxiv_2405_19651.uSeq_one`,
  `Papers.arxiv_2405_19651.uSeq_neg`: signs of `u_0`, `u_1 > 0` and `u_n < 0` for `n ≥ 2`.
* `Papers.arxiv_2405_19651.tendsto_auxLittleG0_one`, `Papers.arxiv_2405_19651.hasSum_uSeq`,
  `Papers.arxiv_2405_19651.tendsto_vSeq`: boundary limit `g_0(1⁻) = 0`, `∑ u_n = 0`, and
  `v_n → 0`.
* `Papers.arxiv_2405_19651.vSeq_strictAnti`, `Papers.arxiv_2405_19651.vSeq_pos`: strict
  positivity of `v_n` for all `n : ℕ`.
* `Papers.arxiv_2405_19651.hasSum_auxLittleG`,
  `Papers.arxiv_2405_19651.absolutelyMonotoneOn_auxLittleG`,
  `Papers.arxiv_2405_19651.absolutelyMonotoneOn_deriv_auxG`: power series and absolute
  monotonicity of `g` and `G'` on `(0, 1)`.
* `Papers.arxiv_2405_19651.succ_mul_expEllipticCoeff_sub_gt`,
  `Papers.arxiv_2405_19651.strictMonoOn_expEllipticCoeff_div_wallisRatio`,
  `Papers.arxiv_2405_19651.tendsto_expEllipticCoeff_div_wallisRatio`: strict monotonicity and
  limit `b_n / W_n → 4`.

## Source correspondence

* `main.tex` (`arXiv:2405.19651v1`):
  - Eq. & Lemma 2: `hasSum_auxLittleG0`, `uSeq_neg`,
    `hasSum_uSeq`, `vSeq_pos`, `hasSum_auxLittleG`, `absolutelyMonotoneOn_auxLittleG`,
    `absolutelyMonotoneOn_deriv_auxG`.
  - Lemma 3, Eq., & Eq.:
    `succ_mul_expEllipticCoeff_sub_gt`, `strictMonoOn_expEllipticCoeff_div_wallisRatio`,
    `tendsto_expEllipticCoeff_div_wallisRatio`.

## Formalization Notes

None for the results in this file.
-/

namespace Papers.arxiv_2405_19651

open Finset Filter Real Set TauCeti.Real
open scoped ContDiff ENNReal Topology

public section

private lemma summable_norm_wallisSq_div_succ_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖(wallisRatio n ^ 2 / ((n : ℝ) + 1)) * x ^ n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (abs_nonneg x) hx)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hw1 : wallisRatio n ≤ 1 := by rw [wallisRatio_def]; exact Real.centralBinomHalf_le_one n
  have hfrac0 : 0 ≤ wallisRatio n ^ 2 / ((n : ℝ) + 1) := by positivity
  have hfrac1 : wallisRatio n ^ 2 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n, wallisRatio_nonneg n]
  rw [abs_of_nonneg hfrac0]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) n) hfrac1

/-- Maclaurin power series representation `g_0(x) = ∑_{n=0}^∞ u_n x^n` on `(-1, 1)`. -/
theorem hasSum_auxLittleG0 {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ uSeq n * x ^ n) (auxLittleG0 x) := by
  let a : ℕ → ℝ := fun n ↦ 8 * (((n : ℝ) + 1) / ((n : ℝ) + 2)) * wallisRatio (n + 1) ^ 2
  let c : ℕ → ℝ := fun n ↦ 8 * ((n : ℝ) / ((n : ℝ) + 1)) * wallisRatio n ^ 2
  have ha : HasSum (fun n : ℕ ↦ a n * x ^ n)
      (ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x) :=
    hasSum_ordinaryHypergeometric_three_halves_three hx
  have hxa : HasSum (fun n : ℕ ↦ a n * x ^ (n + 1))
      (x * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x) :=
    (ha.mul_left x).congr_fun fun n ↦ by rw [pow_succ]; ring
  have hc : HasSum (fun n : ℕ ↦ c n * x ^ n)
      (x * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.range_one, Finset.sum_singleton, c, Nat.cast_zero, zero_div, mul_zero,
      zero_mul, sub_zero]
    exact hxa.congr_fun fun n ↦ by dsimp only [a, c]; push_cast; ring
  have h1xa : HasSum (fun n : ℕ ↦ (a n - c n) * x ^ n)
      ((1 - x) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x) := by
    rw [one_sub_mul]
    exact (ha.sub hc).congr_fun fun n ↦ by ring
  have hF2 := hasSum_ordinaryHypergeometric_half_half_two hx
  have hlin : HasSum
      (fun n : ℕ ↦ (-6 * (2 * (n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) *
        wallisRatio n ^ 2) * x ^ n)
      ((1 - x) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x -
        4 * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x) := by
    refine (h1xa.sub (hF2.mul_left 4)).congr_fun fun n ↦ ?_
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    simp only [a, c, wallisRatio_succ]; field_simp; ring
  have hnorm := summable_norm_wallisSq_div_succ_pow hx
  have hprod := hasSum_sum_range_mul_of_summable_norm hnorm hnorm
  rw [hF2.tsum_eq, ← sq] at hprod
  have hsq : HasSum
      (fun n : ℕ ↦ (Real.pi * ∑ k ∈ range (n + 1),
        (wallisRatio k ^ 2 * wallisRatio (n - k) ^ 2) /
          (((k : ℝ) + 1) * ((n - k : ℕ) + 1))) * x ^ n)
      (Real.pi * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x ^ 2) := by
    refine (hprod.mul_left Real.pi).congr_fun fun n ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hnk1 : ((n - k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hpow : x ^ n = x ^ k * x ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hk)]
    rw [hpow]; field_simp
  have htot := hsq.add hlin
  rw [show Real.pi * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x ^ 2 +
      ((1 - x) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 3 x -
        4 * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x) = auxLittleG0 x by
    rw [auxLittleG0_def]; ring] at htot
  exact htot.congr_fun fun n ↦ by rw [uSeq_def]; ring

/-! ### Explicit Values and Sign Pattern of `u_n` -/

/-- Exact value `u_0 = π - 3`. -/
theorem uSeq_zero : uSeq 0 = Real.pi - 3 := by
  rw [uSeq_def]
  simp only [Nat.cast_zero, Finset.range_one, Finset.sum_singleton, tsub_zero,
    wallisRatio_zero, one_pow, mul_one, zero_add, div_one]
  ring

/-- Positivity `u_0 > 0`. -/
theorem uSeq_zero_pos : 0 < uSeq 0 := by
  rw [uSeq_zero]; linarith [Real.pi_gt_three]

/-- Exact value `u_1 = (π - 3) / 4`. -/
theorem uSeq_one : uSeq 1 = (Real.pi - 3) / 4 := by
  rw [uSeq_def]
  simp only [Nat.cast_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.cast_zero, tsub_zero, Nat.sub_self, wallisRatio_zero, wallisRatio_one]
  ring

/-- Positivity `u_1 > 0`. -/
theorem uSeq_one_pos : 0 < uSeq 1 := by
  rw [uSeq_one]; linarith [Real.pi_gt_three]

private lemma mul_wallisRatio_sq_mono : Monotone fun m : ℕ ↦ (m : ℝ) * wallisRatio m ^ 2 := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rw [Nat.cast_add_one, wallisRatio_succ]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hdiff : ((m : ℝ) + 1) * (((m : ℝ) + 1 / 2) / ((m : ℝ) + 1) * wallisRatio m) ^ 2 -
      (m : ℝ) * wallisRatio m ^ 2 = wallisRatio m ^ 2 / (4 * ((m : ℝ) + 1)) := by
    field_simp; ring
  have hpos : 0 ≤ wallisRatio m ^ 2 / (4 * ((m : ℝ) + 1)) := by positivity
  linarith

private lemma sum_range_symm_le (n : ℕ) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) :
    ∑ k ∈ range (n + 1), f k * f (n - k) ≤ 2 * ∑ k ∈ range (n / 2 + 1), f k * f (n - k) := by
  let g : ℕ → ℝ := fun k ↦ f k * f (n - k)
  have hg0 (k : ℕ) : 0 ≤ g k := mul_nonneg (hf k) (hf (n - k))
  have hpt : ∀ k ∈ range (n + 1),
      g k ≤ (if k ≤ n / 2 then g k else 0) + (if n - k ≤ n / 2 then g (n - k) else 0) := by
    intro k hk
    have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hsym : g (n - k) = g k := by dsimp [g]; rw [Nat.sub_sub_self hkn, mul_comm]
    rw [hsym]
    rcases (by omega : k ≤ n / 2 ∨ n - k ≤ n / 2) with h | h <;> split_ifs <;> linarith [hg0 k]
  have hsum_le := (Finset.sum_le_sum hpt).trans_eq Finset.sum_add_distrib
  have hrefl : (∑ k ∈ range (n + 1), if n - k ≤ n / 2 then g (n - k) else 0) =
      ∑ k ∈ range (n + 1), if k ≤ n / 2 then g k else 0 := by
    simpa [Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun k ↦ if k ≤ n / 2 then g k else 0) (n + 1)
  have hcut : (∑ k ∈ range (n + 1), if k ≤ n / 2 then g k else 0) =
      ∑ k ∈ range (n / 2 + 1), g k := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n / 2 + 1 ≤ n + 1)]
    rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦
        (h (Finset.mem_range_succ_iff.mp hk)).elim,
      Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := (Finset.mem_Ico.mp hk).1; omega, add_zero]
  rw [hrefl, hcut] at hsum_le; linarith

private lemma uSeq_neg_small (m : ℕ) (hm : 2 ≤ m) (hm8 : m ≤ 8) : uSeq m < 0 := by
  have hw3 : wallisRatio 3 = 5 / 16 := by rw [wallisRatio_succ, wallisRatio_two]; norm_num
  have hw4 : wallisRatio 4 = 35 / 128 := by rw [wallisRatio_succ, hw3]; norm_num
  have hw5 : wallisRatio 5 = 63 / 256 := by rw [wallisRatio_succ, hw4]; norm_num
  have hw6 : wallisRatio 6 = 231 / 1024 := by rw [wallisRatio_succ, hw5]; norm_num
  have hw7 : wallisRatio 7 = 429 / 2048 := by rw [wallisRatio_succ, hw6]; norm_num
  have hw8 : wallisRatio 8 = 6435 / 32768 := by rw [wallisRatio_succ, hw7]; norm_num
  rw [uSeq_def]
  rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · repeat rw [Finset.sum_range_succ]
    rw [Finset.sum_range_zero, zero_add]
    norm_num
    try rw [hw3]
    try rw [hw4]
    try rw [hw5]
    try rw [hw6]
    try rw [hw7]
    try rw [hw8]
    norm_num
    linarith [Real.pi_lt_d4]

private noncomputable def uTermF (k : ℕ) : ℝ := wallisRatio k ^ 2 / ((k : ℝ) + 1)
private lemma uTermF_nonneg (k : ℕ) : 0 ≤ uTermF k := by dsimp [uTermF]; positivity
private lemma uTermF_pos (k : ℕ) : 0 < uTermF k := by
  dsimp [uTermF]; have := wallisRatio_pos k; positivity
private lemma uTermF_zero : uTermF 0 = 1 := by simp [uTermF]
private lemma uTermF_one : uTermF 1 = 1 / 8 := by simp [uTermF]; norm_num
private lemma uTermF_two : uTermF 2 = 3 / 64 := by simp [uTermF]; norm_num

private noncomputable def uRatioR (n k : ℕ) : ℝ :=
  (((n : ℝ) + 1) / (((n - k : ℕ) : ℝ) + 1)) * (wallisRatio (n - k) ^ 2 / wallisRatio n ^ 2)

private lemma wallisRatio_sub_one {n : ℕ} (hn : 1 ≤ n) :
    wallisRatio n = ((n : ℝ) - 1 / 2) / (n : ℝ) * wallisRatio (n - 1) := by
  have hm := wallisRatio_succ (n - 1)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rwa [Nat.sub_add_cancel hn, hcast, show (n : ℝ) - 1 + 1 / 2 = (n : ℝ) - 1 / 2 by ring,
    show (n : ℝ) - 1 + 1 = (n : ℝ) by ring] at hm

private lemma uRatioR_one_le {n : ℕ} (hn : 9 ≤ n) : uRatioR n 1 ≤ 5 / 4 := by
  have hnR : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by rw [Nat.cast_sub (by omega)]; norm_num
  have hs1 := wallisRatio_sub_one (by omega : 1 ≤ n)
  have hwn1 : wallisRatio (n - 1) ≠ 0 := wallisRatio_ne_zero (n - 1)
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hnh : (n : ℝ) - 1 / 2 ≠ 0 := by linarith
  have hReq : uRatioR n 1 = ((n : ℝ) + 1) * (n : ℝ) / ((n : ℝ) - 1 / 2) ^ 2 := by
    rw [uRatioR, hcast1, hs1]; field_simp
  rw [hReq, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

private lemma uRatioR_two_le {n : ℕ} (hn : 9 ≤ n) : uRatioR n 2 ≤ 80 / 49 := by
  have hnR : (9 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 := wallisRatio_sub_one (by omega : 1 ≤ n)
  have hsub2 : wallisRatio (n - 1) =
      ((n : ℝ) - 3 / 2) / ((n : ℝ) - 1) * wallisRatio (n - 2) := by
    have hm := wallisRatio_succ (n - 2)
    have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rwa [show n - 2 + 1 = n - 1 by omega, hcast,
      show (n : ℝ) - 2 + 1 / 2 = (n : ℝ) - 3 / 2 by ring,
      show (n : ℝ) - 2 + 1 = (n : ℝ) - 1 by ring] at hm
  have hcast2 : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; ring
  have hwn2 : wallisRatio (n - 2) ≠ 0 := wallisRatio_ne_zero (n - 2)
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnh : (n : ℝ) - 1 / 2 ≠ 0 := by linarith
  have hn3h : (n : ℝ) - 3 / 2 ≠ 0 := by linarith
  have hReq : uRatioR n 2 = (((n : ℝ) + 1) / ((n : ℝ) - 1)) *
      (((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) - 1 / 2) * ((n : ℝ) - 3 / 2))) ^ 2 := by
    rw [uRatioR, hcast2, hs1, hsub2]; field_simp
  have ha : ((n : ℝ) + 1) / ((n : ℝ) - 1) ≤ 5 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hb : ((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) - 1 / 2) * ((n : ℝ) - 3 / 2)) ≤ 8 / 7 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
  have hb2 : (((n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) - 1 / 2) * ((n : ℝ) - 3 / 2))) ^ 2 ≤
      64 / 49 :=
    (pow_le_pow_left₀ (div_nonneg (by nlinarith) (by nlinarith)) hb 2).trans_eq (by norm_num)
  have hmul := mul_le_mul ha hb2 (sq_nonneg _) (by norm_num)
  rw [hReq]; linarith

private lemma uRatioR_le_four {n k : ℕ} (hn : 9 ≤ n) (hkn : k ≤ n / 2) : uRatioR n k ≤ 4 := by
  have h1nk : 1 ≤ n - k := by omega
  have h2kR : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - k))
  have hfrac1 : ((n : ℝ) + 1) / (((n - k : ℕ) : ℝ) + 1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hmono := mul_wallisRatio_sq_mono (Nat.sub_le n k)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast h1nk
  have hwn_sq : 0 < wallisRatio n ^ 2 := sq_pos_of_pos (wallisRatio_pos n)
  have hfrac2 : wallisRatio (n - k) ^ 2 / wallisRatio n ^ 2 ≤ 2 :=
    (div_le_div_iff₀ hwn_sq hnk_pos |>.mpr (by linarith)).trans
      (div_le_iff₀ hnk_pos |>.mpr h2kR)
  rw [uRatioR]
  have hfrac1_nn : 0 ≤ ((n : ℝ) + 1) / (((n - k : ℕ) : ℝ) + 1) := by positivity
  have hfrac2_nn : 0 ≤ wallisRatio (n - k) ^ 2 / wallisRatio n ^ 2 := by positivity
  nlinarith

/-- Strict negativity `u_n < 0` for all `n ≥ 2`. -/
theorem uSeq_neg {n : ℕ} (hn : 2 ≤ n) : uSeq n < 0 := by
  by_cases hn8 : n ≤ 8
  · exact uSeq_neg_small n hn hn8
  · have hn9 : 9 ≤ n := by omega
    have hnR : (9 : ℝ) ≤ n := by exact_mod_cast hn9
    have hfn : 0 < uTermF n := uTermF_pos n
    have hu_eq : uSeq n = Real.pi * ∑ k ∈ range (n + 1), uTermF k * uTermF (n - k) -
        (6 * (2 * (n : ℝ) + 1) / ((n : ℝ) + 2)) * uTermF n := by
      rw [uSeq_def]
      have hs : ∑ k ∈ range (n + 1), (wallisRatio k ^ 2 * wallisRatio (n - k) ^ 2) /
          (((k : ℝ) + 1) * ((n - k : ℕ) + 1)) = ∑ k ∈ range (n + 1), uTermF k * uTermF (n - k) :=
        Finset.sum_congr rfl fun k _ ↦ by
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have hnk1 : ((n - k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          dsimp [uTermF]; field_simp
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      rw [hs]; dsimp [uTermF]; field_simp
    have hfactor : ∑ k ∈ range (n / 2 + 1), uTermF k * uTermF (n - k) =
        (∑ k ∈ range (n / 2 + 1), uTermF k * uRatioR n k) * uTermF n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hwn : wallisRatio n ≠ 0 := wallisRatio_ne_zero n
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hnk1 : ((n - k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      rw [uTermF, uTermF, uTermF, uRatioR]; field_simp
    have hsplit : ∑ k ∈ range (n / 2 + 1), uTermF k * uRatioR n k =
        uTermF 0 * uRatioR n 0 + uTermF 1 * uRatioR n 1 + uTermF 2 * uRatioR n 2 +
          ∑ k ∈ Finset.Ico 3 (n / 2 + 1), uTermF k * uRatioR n k := by
      rw [← Finset.sum_range_add_sum_Ico (fun k ↦ uTermF k * uRatioR n k)
        (by omega : 3 ≤ n / 2 + 1)]
      simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    have hR0 : uRatioR n 0 = 1 := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [uRatioR]; simp [hn1, wallisRatio_ne_zero n]
    have htail_le : ∑ k ∈ Finset.Ico 3 (n / 2 + 1), uTermF k * uRatioR n k ≤
        4 * ∑ k ∈ Finset.Ico 3 (n / 2 + 1), uTermF k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_le := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
      exact (mul_le_mul_of_nonneg_left (uRatioR_le_four hn9 hk_le) (uTermF_nonneg k)).trans_eq
        (mul_comm _ _)
    have hsum_f : ∑ k ∈ Finset.Ico 3 (n / 2 + 1), uTermF k ≤ 4 / Real.pi - 75 / 64 := by
      have hle_tot : ∑ k ∈ range (n / 2 + 1), uTermF k ≤ 4 / Real.pi := by
        simpa [uTermF, hasSum_wallisRatio_sq_div_succ.tsum_eq] using
          hasSum_wallisRatio_sq_div_succ.summable.sum_le_tsum (range (n / 2 + 1))
            fun k _ ↦ uTermF_nonneg k
      have hsplit_f : ∑ k ∈ range (n / 2 + 1), uTermF k =
          uTermF 0 + uTermF 1 + uTermF 2 + ∑ k ∈ Finset.Ico 3 (n / 2 + 1), uTermF k := by
        rw [← Finset.sum_range_add_sum_Ico uTermF (by omega : 3 ≤ n / 2 + 1)]
        simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      rw [hsplit_f, uTermF_zero, uTermF_one, uTermF_two] at hle_tot; linarith
    have htail_bd :
        ∑ k ∈ Finset.Ico 3 (n / 2 + 1), uTermF k * uRatioR n k ≤ 16 / Real.pi - 75 / 16 :=
      htail_le.trans ((mul_le_mul_of_nonneg_left hsum_f (by norm_num)).trans_eq (by ring))
    have hmain : ∑ k ∈ range (n / 2 + 1), uTermF k * uRatioR n k ≤
        16 / Real.pi - 5417 / 1568 := by
      have h1 : (1 / 8 : ℝ) * uRatioR n 1 ≤ (1 / 8) * (5 / 4) := by linarith [uRatioR_one_le hn9]
      have h2 : (3 / 64 : ℝ) * uRatioR n 2 ≤ (3 / 64) * (80 / 49) := by
        linarith [uRatioR_two_le hn9]
      rw [hsplit, uTermF_zero, uTermF_one, uTermF_two, hR0]
      linarith [h1, h2, htail_bd]
    have hle1 : ∑ k ∈ range (n + 1), uTermF k * uTermF (n - k) ≤
        2 * ((16 / Real.pi - 5417 / 1568) * uTermF n) := by
      have h2 : 2 * ((∑ k ∈ range (n / 2 + 1), uTermF k * uRatioR n k) * uTermF n) ≤
          2 * ((16 / Real.pi - 5417 / 1568) * uTermF n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmain hfn.le) (by norm_num)
      linarith [sum_range_symm_le n uTermF_nonneg, hfactor]
    have hpi_bound : Real.pi * ∑ k ∈ range (n + 1), uTermF k * uTermF (n - k) ≤
        (32 - (5417 / 784) * Real.pi) * uTermF n := by
      have hle2 := mul_le_mul_of_nonneg_left hle1 Real.pi_pos.le
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have heq : Real.pi * (2 * ((16 / Real.pi - 5417 / 1568) * uTermF n)) =
          (32 - (5417 / 784) * Real.pi) * uTermF n := by field_simp; ring
      linarith
    have hcmp1 : 32 - (5417 / 784) * Real.pi < 103 / 10 := by linarith [Real.pi_gt_d4]
    have hcmp2 : (103 / 10 : ℝ) < 6 * (2 * (n : ℝ) + 1) / ((n : ℝ) + 2) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    have hstrict := mul_lt_mul_of_pos_right (hcmp1.trans hcmp2) hfn
    linarith

/-! ### Boundary Limit `g_0(1⁻) = 0`, Zero Sum `∑ u_n = 0`, and Positivity of `v_n` -/

/-- Boundary limit `g_0(x) → 0` as `x → 1⁻`. -/
theorem tendsto_auxLittleG0_one : Tendsto auxLittleG0 (𝓝[<] 1) (𝓝 0) := by
  have h1 := tendsto_one_sub_mul_ordinaryHypergeometric_three_halves_three_one
  have h2 := tendsto_ordinaryHypergeometric_half_half_two_one
  have htot := (h1.add ((h2.pow 2).const_mul Real.pi)).sub (h2.const_mul 4)
  have hlim : 0 + Real.pi * (4 / Real.pi) ^ 2 - 4 * (4 / Real.pi) = 0 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  rw [hlim] at htot
  exact htot.congr fun x ↦ (auxLittleG0_def x).symm

private lemma summable_neg_uSeq_add_two : Summable (fun n : ℕ ↦ -uSeq (n + 2)) := by
  refine summable_of_sum_range_le (fun n ↦ by linarith [uSeq_neg (by omega : 2 ≤ n + 2)])
    (c := uSeq 0 + uSeq 1) fun N ↦ ?_
  have hle : ∀ x ∈ Ioo (0 : ℝ) 1,
      ∑ n ∈ range N, (-uSeq (n + 2)) * x ^ (n + 2) ≤ uSeq 0 + uSeq 1 * x - auxLittleG0 x := by
    intro x hx
    have hsum := hasSum_auxLittleG0 (by rw [abs_of_pos hx.1]; exact hx.2)
    have hsplit := hsum.summable.sum_add_tsum_nat_add (N + 2)
    rw [hsum.tsum_eq] at hsplit
    have htail : ∑' k : ℕ, uSeq (k + (N + 2)) * x ^ (k + (N + 2)) ≤ 0 := by
      have hpos : 0 ≤ ∑' k : ℕ, -(uSeq (k + (N + 2)) * x ^ (k + (N + 2))) :=
        tsum_nonneg fun k ↦ by
          have := uSeq_neg (by omega : 2 ≤ k + (N + 2))
          nlinarith [pow_nonneg hx.1.le (k + (N + 2))]
      rw [tsum_neg] at hpos; linarith
    have hfront : ∑ n ∈ range (N + 2), uSeq n * x ^ n =
        uSeq 0 + uSeq 1 * x + ∑ n ∈ range N, uSeq (n + 2) * x ^ (n + 2) := by
      rw [add_comm N 2, Finset.sum_range_add]
      simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
        mul_one, pow_one]
      exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ by rw [add_comm 2 n])
    have hneg_sum : ∑ n ∈ range N, (-uSeq (n + 2)) * x ^ (n + 2) =
        -(∑ n ∈ range N, uSeq (n + 2) * x ^ (n + 2)) := by
      simp [neg_mul, Finset.sum_neg_distrib]
    linarith
  have hlim_lhs : Tendsto (fun x : ℝ ↦ ∑ n ∈ range N, (-uSeq (n + 2)) * x ^ (n + 2))
      (𝓝[<] 1) (𝓝 (∑ n ∈ range N, (-uSeq (n + 2)))) := by
    have hc : Continuous fun x : ℝ ↦ ∑ n ∈ range N, (-uSeq (n + 2)) * x ^ (n + 2) :=
      continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_pow _)
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun x : ℝ ↦ uSeq 0 + uSeq 1 * x - auxLittleG0 x)
      (𝓝[<] 1) (𝓝 (uSeq 0 + uSeq 1)) := by
    have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds.add (hid.const_mul (uSeq 1))).sub tendsto_auxLittleG0_one
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (by filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx; exact hle x hx)

private lemma summable_norm_uSeq : Summable (fun n : ℕ ↦ ‖uSeq n‖) := by
  rw [← summable_nat_add_iff 2]
  exact summable_neg_uSeq_add_two.congr fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_neg (uSeq_neg (by omega))]

/-- Convergence of the coefficient series `∑_{n=0}^∞ u_n = 0`. -/
theorem hasSum_uSeq : HasSum uSeq 0 := by
  have hsum_u : Summable uSeq := by
    rw [← summable_nat_add_iff 2]; simpa using summable_neg_uSeq_add_two.neg
  have hdom : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, uSeq n * x ^ n) (𝓝[<] 1)
      (𝓝 (∑' n : ℕ, uSeq n)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun n ↦ ‖uSeq n‖) summable_norm_uSeq
      (fun n ↦ ?_) ?_
    · have hc : Continuous fun x : ℝ ↦ uSeq n * x ^ n := continuous_const.mul (continuous_pow n)
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx n
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx.1]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
  have hlim_g0 : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, uSeq n * x ^ n) (𝓝[<] 1) (𝓝 0) :=
    tendsto_auxLittleG0_one.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      exact (hasSum_auxLittleG0 (by rw [abs_of_pos hx.1]; exact hx.2)).tsum_eq.symm)
  rw [← tendsto_nhds_unique hdom hlim_g0]; exact hsum_u.hasSum

/-- Vanishing of the partial sums `v_n = ∑_{k=0}^n u_k → 0` as `n → ∞`. -/
theorem tendsto_vSeq : Tendsto vSeq atTop (𝓝 0) :=
  ((tendsto_add_atTop_iff_nat 1).mpr hasSum_uSeq.tendsto_sum_nat).congr fun n ↦ (vSeq_def n).symm

/-- Explicit value `v_0 = π - 3`. -/
theorem vSeq_zero : vSeq 0 = Real.pi - 3 := by
  rw [vSeq_def, Finset.range_one, Finset.sum_singleton, uSeq_zero]

/-- Explicit value `v_1 = 5 (π - 3) / 4`. -/
theorem vSeq_one : vSeq 1 = 5 * (Real.pi - 3) / 4 := by
  rw [vSeq_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, uSeq_zero, uSeq_one]
  ring

/-- Strict monotonicity (decreasing) of `{v_n}_{n ≥ 1}`. -/
theorem vSeq_strictAnti : StrictAntiOn vSeq (Set.Ici 1) := by
  have hanti : StrictAnti fun k : ℕ ↦ vSeq (k + 1) :=
    strictAnti_nat_of_succ_lt fun k ↦ by
      have hdiff : vSeq (k + 2) - vSeq (k + 1) = uSeq (k + 2) := by
        rw [vSeq_def, vSeq_def, Finset.sum_range_succ]; ring
      linarith [uSeq_neg (by omega : 2 ≤ k + 2)]
  intro m hm n hn hmn
  rw [Set.mem_Ici] at hm hn
  rw [show m = (m - 1) + 1 by omega, show n = (n - 1) + 1 by omega]
  exact hanti (by omega)

/-- Strict positivity `v_n > 0` for all `n : ℕ`. -/
theorem vSeq_pos (n : ℕ) : 0 < vSeq n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [vSeq_zero]; linarith [Real.pi_gt_three]
  · have hlt := vSeq_strictAnti (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr (by omega))
      (Nat.lt_succ_self n)
    have hge : 0 ≤ vSeq (n + 1) := le_of_tendsto tendsto_vSeq
      (eventually_atTop.mpr ⟨n + 1, fun m hm ↦ vSeq_strictAnti.antitoneOn
        (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hm⟩)
    linarith

/-! ### Power Series and Absolute Monotonicity of `g` and `G'` (Step 2) -/

private lemma summable_norm_uSeq_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖uSeq n * x ^ n‖) := by
  refine summable_norm_uSeq.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg x) hx.le)

/-- Maclaurin power series representation `g(x) = ∑_{n=0}^∞ v_n x^n` on `(-1, 1)`. -/
theorem hasSum_auxLittleG {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ vSeq n * x ^ n) (auxLittleG x) := by
  have heuler := Real.ordinaryHypergeometric_euler_transform (3 / 2 : ℝ) (3 / 2) (c := 2)
    (fun n ↦ by positivity) hx
  have h1x_ne : 1 - x ≠ 0 := (sub_pos.mpr (abs_lt.mp hx).2).ne'
  rw [show (2 - 3 / 2 - 3 / 2 : ℝ) = -1 by norm_num, show (2 - 3 / 2 : ℝ) = 1 / 2 by norm_num,
    Real.rpow_neg_one] at heuler
  have hFmul : (1 - x) * ordinaryHypergeometric (3 / 2 : ℝ) (3 / 2) 2 x =
      ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x := by rw [heuler]; field_simp
  have hg_eq : auxLittleG0 x * (1 - x)⁻¹ = auxLittleG x := by
    have hg_rel : (1 - x) * auxLittleG x = auxLittleG0 x := by
      rw [auxLittleG_def, auxLittleG0_def]
      linear_combination
        (Real.pi * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x - 4) * hFmul
    rw [← hg_rel]; field_simp
  have hnorm_geom : Summable (fun n : ℕ ↦ ‖x ^ n‖) := by
    simpa [Real.norm_eq_abs, abs_pow] using summable_geometric_of_lt_one (abs_nonneg x) hx
  have hprod := hasSum_sum_range_mul_of_summable_norm (summable_norm_uSeq_pow hx) hnorm_geom
  rw [(hasSum_auxLittleG0 hx).tsum_eq, (hasSum_geometric_of_abs_lt_one hx).tsum_eq,
    hg_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [vSeq_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow : x ^ n = x ^ k * x ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hk)]
  rw [hpow]; ring

/-- Scalar power series representation of `g` on `(-1, 1)`. -/
theorem hasFPowerSeriesOnBall_auxLittleG :
    HasFPowerSeriesOnBall auxLittleG (FormalMultilinearSeries.ofScalars ℝ vSeq) 0 1 := by
  rw [← ENNReal.ofReal_one]
  exact hasFPowerSeriesOnBall_of_hasSum_pow zero_lt_one fun _ hx ↦ hasSum_auxLittleG hx

/-- Absolute monotonicity of `g` on `(0, 1)`. -/
theorem absolutelyMonotoneOn_auxLittleG :
    AbsolutelyMonotoneOn auxLittleG (Ioo 0 1) :=
  (absolutelyMonotoneOn_Ioo_iff_coeff_nonneg hasFPowerSeriesOnBall_auxLittleG
    zero_lt_one ENNReal.ofReal_one.le).mpr fun n ↦ (vSeq_pos n).le

private lemma absolutelyMonotoneOn_congr {f g : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hfg : EqOn f g s) (hg : AbsolutelyMonotoneOn g s) : AbsolutelyMonotoneOn f s := by
  rw [AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg hs.uniqueDiffOn]
  refine ⟨hg.contDiffOn.congr hfg, fun n x hx ↦ ?_⟩
  rw [iteratedDerivWithin_congr hfg hx]
  exact hg.iteratedDerivWithin_nonneg hs.uniqueDiffOn n hx

/-- Absolute monotonicity of `exp(K(√x))` on `(0, 1)`. -/
theorem absolutelyMonotoneOn_exp_legendreK_sqrt :
    AbsolutelyMonotoneOn (fun x : ℝ ↦ Real.exp (legendreK (Real.sqrt x))) (Ioo 0 1) := by
  have ham : AbsolutelyMonotoneOn
      (fun x : ℝ ↦ Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x))
      (Ioo 0 1) :=
    (absolutelyMonotoneOn_Ioo_iff_coeff_nonneg hasFPowerSeriesOnBall_exp_analytic
      zero_lt_one ENNReal.ofReal_one.le).mpr fun n ↦ (expEllipticCoeff_pos n).le
  exact absolutelyMonotoneOn_congr isOpen_Ioo
    (fun x hx ↦ by rw [legendreK_sqrt_eq hx.1.le hx.2]) ham

/-- Absolute monotonicity of `G'` on `(0, 1)`. -/
theorem absolutelyMonotoneOn_deriv_auxG :
    AbsolutelyMonotoneOn (deriv auxG) (Ioo 0 1) := by
  have hprod := absolutelyMonotoneOn_mul isOpen_Ioo absolutelyMonotoneOn_exp_legendreK_sqrt
    absolutelyMonotoneOn_auxLittleG
  refine absolutelyMonotoneOn_congr isOpen_Ioo (fun x hx ↦ ?_)
    (hprod.smul (c := Real.pi / 64) (by positivity))
  rw [(hasDerivAt_auxG hx.1 hx.2).deriv]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-! ### Monotonicity and Limit of `{b_n / W_n}_{n ≥ 1}` (Step 3) -/

private lemma eq_coeff_of_hasFPowerSeriesOnBall_eqOn {f₁ f₂ : ℝ → ℝ} {c₁ c₂ : ℕ → ℝ}
    (hf₁ : HasFPowerSeriesOnBall f₁ (FormalMultilinearSeries.ofScalars ℝ c₁) 0 1)
    (hf₂ : HasFPowerSeriesOnBall f₂ (FormalMultilinearSeries.ofScalars ℝ c₂) 0 1)
    (heq0 : EqOn f₁ f₂ (Ioo 0 1)) (m : ℕ) : c₁ m = c₂ m := by
  have heq : EqOn (iteratedDeriv m f₁) (iteratedDeriv m f₂) (Ioo 0 1) := fun x hx ↦ by
    rw [← iteratedDerivWithin_of_isOpen isOpen_Ioo hx,
      ← iteratedDerivWithin_of_isOpen isOpen_Ioo hx]
    exact iteratedDerivWithin_congr heq0 hx
  have hlim {f : ℝ → ℝ} {c : ℕ → ℝ}
      (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ c) 0 1) :
      Tendsto (iteratedDeriv m f) (𝓝[>] 0) (𝓝 (iteratedDeriv m f 0)) := by
    have hc : ContinuousOn (iteratedDeriv m f) (Metric.eball (0 : ℝ) 1) :=
      (hf.analyticOnNhd.contDiffOn_of_completeSpace.continuousOn_iteratedDerivWithin
        (mod_cast le_top) Metric.isOpen_eball.uniqueDiffOn).congr fun x hx ↦
        (iteratedDerivWithin_of_isOpen Metric.isOpen_eball hx).symm
    exact (hc.continuousAt (Metric.isOpen_eball.mem_nhds
      (Metric.mem_eball_self zero_lt_one))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim₁' : Tendsto (iteratedDeriv m f₁) (𝓝[>] 0) (𝓝 (iteratedDeriv m f₂ 0)) :=
    (hlim hf₂).congr'
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx; exact (heq hx).symm)
  have h0eq : iteratedDeriv m f₁ 0 = iteratedDeriv m f₂ 0 := tendsto_nhds_unique (hlim hf₁) hlim₁'
  rw [iteratedDeriv_at_zero_of_hasFPowerSeriesOnBall hf₁ m,
    iteratedDeriv_at_zero_of_hasFPowerSeriesOnBall hf₂ m] at h0eq
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) h0eq

/-- Strict positivity `(n + 1) b_{n+1} - (n + 1/2) b_n > 0` for all `n ≥ 1`.
Nonnegativity `≥ 0` already follows directly from `absolutelyMonotoneOn_deriv_auxG` via
`absolutelyMonotoneOn_Ioo_iteratedDeriv_iff`, while strict positivity follows by comparing the
power series coefficients of `G'(x)` and `(π / 64) exp(K(√x)) g(x)`. -/
theorem succ_mul_expEllipticCoeff_sub_gt {n : ℕ} (hn : 1 ≤ n) :
    0 < ((n : ℝ) + 1) * expEllipticCoeff (n + 1) - ((n : ℝ) + 1 / 2) * expEllipticCoeff n := by
  let G_an : ℝ → ℝ := fun x ↦
    ((Real.pi / 8) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 2 x - 1 / 2) *
      Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x)
  let cG : ℕ → ℝ := fun k ↦
    ((k : ℝ) + 1) * expEllipticCoeff (k + 1) - ((k : ℝ) + 1 / 2) * expEllipticCoeff k
  have hG1 : HasFPowerSeriesOnBall (iteratedDeriv 1 G_an)
      (FormalMultilinearSeries.ofScalars ℝ fun m : ℕ ↦ ((m + 1).descFactorial 1 : ℝ) * cG (m + 1))
      0 1 := by
    simpa only [ENNReal.ofReal_one] using hasFPowerSeriesOnBall_iteratedDeriv
      hasFPowerSeriesOnBall_auxG zero_lt_one ENNReal.ofReal_one.le 1
  let exp_an : ℝ → ℝ := fun x ↦
    Real.exp ((Real.pi / 2) * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 x)
  let cProd : ℕ → ℝ := fun m ↦
    (Real.pi / 64) * ∑ k ∈ range (m + 1), expEllipticCoeff k * vSeq (m - k)
  have hProd : HasFPowerSeriesOnBall (fun x : ℝ ↦ (Real.pi / 64) * (exp_an x * auxLittleG x))
      (FormalMultilinearSeries.ofScalars ℝ cProd) 0 1 := by
    rw [← ENNReal.ofReal_one]
    refine hasFPowerSeriesOnBall_of_hasSum_pow zero_lt_one fun x hx ↦ ?_
    have hnorm_v : Summable (fun k : ℕ ↦ ‖vSeq k * x ^ k‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left (vSeq 1 + vSeq 0))
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (vSeq_pos k)]
      have hvk : vSeq k ≤ vSeq 1 + vSeq 0 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · linarith [vSeq_pos 1]
        · have hle := vSeq_strictAnti.antitoneOn (Set.mem_Ici.mpr (le_refl 1))
            (Set.mem_Ici.mpr hk) hk
          linarith [vSeq_pos 0]
      exact mul_le_mul_of_nonneg_right hvk (pow_nonneg (abs_nonneg x) k)
    have hcauchy := hasSum_sum_range_mul_of_summable_norm
      (summable_norm_expEllipticCoeff_pow hx) hnorm_v
    rw [(hasSum_expEllipticCoeff_pow hx).tsum_eq, (hasSum_auxLittleG hx).tsum_eq] at hcauchy
    refine (hcauchy.mul_left (Real.pi / 64)).congr_fun fun m ↦ ?_
    dsimp only [cProd]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpow : x ^ m = x ^ k * x ^ (m - k) := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hk)]
    rw [hpow]; ring
  have heqOn : EqOn (iteratedDeriv 1 G_an)
      (fun x : ℝ ↦ (Real.pi / 64) * (exp_an x * auxLittleG x)) (Ioo 0 1) := fun x hx ↦ by
    rw [iteratedDeriv_one]
    have hev : G_an =ᶠ[𝓝 x] auxG := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact (eqOn_auxG_analytic ⟨ht.1.le, ht.2⟩).symm
    rw [hev.deriv_eq, (hasDerivAt_auxG hx.1 hx.2).deriv, legendreK_sqrt_eq hx.1.le hx.2]
    dsimp only [exp_an]; ring
  have hcoeff := eq_coeff_of_hasFPowerSeriesOnBall_eqOn hG1 hProd heqOn (n - 1)
  rw [Nat.descFactorial_one, Nat.sub_add_cancel hn] at hcoeff
  dsimp only [cProd] at hcoeff; rw [Nat.sub_add_cancel hn] at hcoeff
  have hrhs_pos : 0 < (Real.pi / 64) * ∑ k ∈ range n, expEllipticCoeff k * vSeq (n - 1 - k) :=
    mul_pos (by positivity)
      (Finset.sum_pos (fun k _ ↦ mul_pos (expEllipticCoeff_pos k) (vSeq_pos _))
        (Finset.nonempty_range_iff.mpr (by omega)))
  rw [← hcoeff] at hrhs_pos
  exact pos_of_mul_pos_right hrhs_pos (by positivity)

/-- Strict monotonicity (increasing) of `{b_n / W_n}_{n ≥ 1}`. -/
theorem strictMonoOn_expEllipticCoeff_div_wallisRatio :
    StrictMonoOn (fun n : ℕ ↦ expEllipticCoeff n / wallisRatio n) (Set.Ici 1) := by
  have hmono : StrictMono fun k : ℕ ↦ expEllipticCoeff (k + 1) / wallisRatio (k + 1) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hgt := succ_mul_expEllipticCoeff_sub_gt (by omega : 1 ≤ k + 1)
    rw [wallisRatio_succ (k + 1)]
    have hwk : wallisRatio (k + 1) ≠ 0 := wallisRatio_ne_zero (k + 1)
    have hwk_pos : 0 < wallisRatio (k + 1) := wallisRatio_pos (k + 1)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
    have hdiff : expEllipticCoeff (k + 2) /
          ((((k + 1 : ℕ) : ℝ) + 1 / 2) / (((k + 1 : ℕ) : ℝ) + 1) * wallisRatio (k + 1)) -
        expEllipticCoeff (k + 1) / wallisRatio (k + 1) =
        ((((k + 1 : ℕ) : ℝ) + 1) * expEllipticCoeff (k + 2) -
          (((k + 1 : ℕ) : ℝ) + 1 / 2) * expEllipticCoeff (k + 1)) /
          ((((k + 1 : ℕ) : ℝ) + 1 / 2) * wallisRatio (k + 1)) := by field_simp
    have hpos := hdiff ▸ div_pos hgt (mul_pos hk_pos hwk_pos)
    linarith
  intro m hm n hn hmn
  rw [Set.mem_Ici] at hm hn
  rw [show m = (m - 1) + 1 by omega, show n = (n - 1) + 1 by omega]
  exact hmono (by omega)

/-- Asymptotic limit `√(1 - x) exp(K(√x)) → 4` as `x → 1⁻`. -/
theorem tendsto_sqrt_one_sub_mul_exp_legendreK_sqrt :
    Tendsto (fun x : ℝ ↦ Real.sqrt (1 - x) * Real.exp (legendreK (Real.sqrt x)))
      (𝓝[<] 1) (𝓝 4) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[<] (1 : ℝ)) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds,
        by filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
           exact (Real.sqrt_lt_sqrt hx.1.le hx.2).trans_eq Real.sqrt_one⟩
  have hk : Tendsto (fun x : ℝ ↦ legendreK (Real.sqrt x) - Real.log (4 / Real.sqrt (1 - x)))
      (𝓝[<] 1) (𝓝 0) :=
    (TauCeti.Real.tendsto_legendreK_sub_log_nhdsLT_one.comp hsqrt).congr'
      (by filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
          simp [Function.comp_apply, Real.sq_sqrt hx.1.le])
  have hexp : Tendsto
      (fun x : ℝ ↦ Real.exp (legendreK (Real.sqrt x) - Real.log (4 / Real.sqrt (1 - x))))
      (𝓝[<] 1) (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hk
  refine (by simpa using hexp.const_mul 4 : Tendsto
      (fun x : ℝ ↦ 4 * Real.exp (legendreK (Real.sqrt x) - Real.log (4 / Real.sqrt (1 - x))))
      (𝓝[<] 1) (𝓝 4)).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  have hs : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr (sub_pos.mpr hx.2)
  rw [Real.exp_sub, Real.exp_log (div_pos (by norm_num) hs)]; field_simp

/-- Asymptotic limit `b_n / W_n → 4` as `n → ∞`. -/
theorem tendsto_expEllipticCoeff_div_wallisRatio :
    Tendsto (fun n : ℕ ↦ expEllipticCoeff n / wallisRatio n) atTop (𝓝 4) := by
  let r : ℕ → ℝ := fun n ↦ expEllipticCoeff (n + 1) / wallisRatio (n + 1)
  have hmono : Monotone r := fun m n hmn ↦ strictMonoOn_expEllipticCoeff_div_wallisRatio.monotoneOn
    (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
  have hsqrt_lim : Tendsto (fun x : ℝ ↦ Real.sqrt (1 - x)) (𝓝[<] 1) (𝓝 0) := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1)).const_sub 1
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsub
  have hle4 : ∀ n : ℕ, r n ≤ 4 := by
    intro n; by_contra hgt; push Not at hgt
    set pStar : ℝ := r n
    have hcoeff : ∀ m : ℕ, n + 1 ≤ m → 0 ≤ gCoeff pStar m := fun m hm ↦ by
      have hrm := strictMonoOn_expEllipticCoeff_div_wallisRatio.monotoneOn
        (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hm
      rw [gCoeff_def, ← sub_nonneg]; rw [le_div_iff₀ (wallisRatio_pos m)] at hrm; linarith
    have hle_G : ∀ x ∈ Ioo (0 : ℝ) 1,
        Real.sqrt (1 - x) * ∑ m ∈ range (n + 1), gCoeff pStar m * x ^ m ≤
          Real.sqrt (1 - x) * Real.exp (legendreK (Real.sqrt x)) - pStar := fun x hx ↦ by
      have hsum := hasSum_funcG hx.1.le hx.2 pStar
      have hsplit := hsum.summable.sum_add_tsum_nat_add (n + 1); rw [hsum.tsum_eq] at hsplit
      have htail : 0 ≤ ∑' k : ℕ, gCoeff pStar (k + (n + 1)) * x ^ (k + (n + 1)) :=
        tsum_nonneg fun k ↦ mul_nonneg (hcoeff (k + (n + 1)) (by omega)) (pow_nonneg hx.1.le _)
      have hmul := mul_le_mul_of_nonneg_left (show ∑ m ∈ range (n + 1), gCoeff pStar m * x ^ m ≤
        funcG pStar x by linarith) (Real.sqrt_nonneg (1 - x))
      have hs_ne : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hx.2)).ne'
      rwa [funcG_def, mul_sub, mul_div_cancel₀ _ hs_ne] at hmul
    have hpoly_lim : Tendsto (fun x : ℝ ↦ ∑ m ∈ range (n + 1), gCoeff pStar m * x ^ m)
        (𝓝[<] 1) (𝓝 (∑ m ∈ range (n + 1), gCoeff pStar m)) := by
      have hc : Continuous fun x : ℝ ↦ ∑ m ∈ range (n + 1), gCoeff pStar m * x ^ m :=
        continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_pow m)
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have h0le := le_of_tendsto_of_tendsto (by simpa using hsqrt_lim.mul hpoly_lim)
      (tendsto_sqrt_one_sub_mul_exp_legendreK_sqrt.sub (tendsto_const_nhds (x := pStar)))
      (by filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx; exact hle_G x hx)
    linarith
  have hbdd : BddAbove (Set.range r) := ⟨4, fun y hy ↦ by rcases hy with ⟨n, rfl⟩; exact hle4 n⟩
  have hlim : Tendsto r atTop (𝓝 (⨆ n : ℕ, r n)) := tendsto_atTop_ciSup hmono hbdd
  set p₀ : ℝ := ⨆ n : ℕ, r n
  have hp0_ge : ¬ p₀ < 4 := by
    intro hp0_lt
    have hcoeff : ∀ m : ℕ, 1 ≤ m → gCoeff p₀ m ≤ 0 := fun m hm ↦ by
      have hrm : expEllipticCoeff m / wallisRatio m ≤ p₀ := by
        rw [show m = (m - 1) + 1 by omega]; exact le_ciSup hbdd (m - 1)
      rw [gCoeff_def]; rw [div_le_iff₀ (wallisRatio_pos m)] at hrm; linarith
    have hle_G : ∀ x ∈ Ioo (0 : ℝ) 1,
        Real.sqrt (1 - x) * Real.exp (legendreK (Real.sqrt x)) - p₀ ≤
          Real.sqrt (1 - x) * gCoeff p₀ 0 := fun x hx ↦ by
      have hsum := hasSum_funcG hx.1.le hx.2 p₀
      have hsplit := hsum.summable.sum_add_tsum_nat_add 1; rw [hsum.tsum_eq] at hsplit
      have htail : ∑' k : ℕ, gCoeff p₀ (k + 1) * x ^ (k + 1) ≤ 0 := by
        have hpos : 0 ≤ ∑' k : ℕ, -(gCoeff p₀ (k + 1) * x ^ (k + 1)) := tsum_nonneg fun k ↦ by
          have := hcoeff (k + 1) (by omega); nlinarith [pow_nonneg hx.1.le (k + 1)]
        rw [tsum_neg] at hpos; linarith
      have hfg : funcG p₀ x ≤ gCoeff p₀ 0 := by
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] at hsplit; linarith
      have hmul := mul_le_mul_of_nonneg_left hfg (Real.sqrt_nonneg (1 - x))
      have hs_ne : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hx.2)).ne'
      rwa [funcG_def, mul_sub, mul_div_cancel₀ _ hs_ne] at hmul
    have hle0 := le_of_tendsto_of_tendsto
      (tendsto_sqrt_one_sub_mul_exp_legendreK_sqrt.sub (tendsto_const_nhds (x := p₀)))
      (by simpa using hsqrt_lim.mul tendsto_const_nhds :
        Tendsto (fun x : ℝ ↦ Real.sqrt (1 - x) * gCoeff p₀ 0) (𝓝[<] 1) (𝓝 0))
      (by filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx; exact hle_G x hx)
    linarith
  rw [show p₀ = 4 from le_antisymm (ciSup_le hle4) (not_lt.mp hp0_ge)] at hlim
  exact (tendsto_add_atTop_iff_nat 1).mp hlim

end

end Papers.arxiv_2405_19651
