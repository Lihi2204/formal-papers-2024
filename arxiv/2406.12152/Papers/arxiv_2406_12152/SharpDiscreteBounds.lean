module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonatan Gomez, "On the Stieltjes
   Approximation Error to the Logarithmic Integral", arXiv:2406.12152 (v4),
   https://arxiv.org/abs/2406.12152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2406_12152.Defs

import Papers.arxiv_2406_12152.PartialError
import Papers.arxiv_2406_12152.PrincipalValueTail
import Papers.arxiv_2406_12152.KernelEstimates
import Papers.arxiv_2406_12152.SmallNodeBounds

/-!
# Sharp Discrete Bounds and Asymptotics for the Stieltjes Approximation Error

This module establishes Section 2 Theorem 1 (`section2.tex`),
Section 6 Corollary 13 (`section6.tex`), and the Section 6.1
technical algebraic support lemmas (`section6.tex`) of Jonatan Gomez,
*On the Stieltjes Approximation Error to the Logarithmic Integral* (`arXiv:2406.12152v4`),
under standard Lean axioms.

## Main results

* `inv_sqrt_succ_eq`: Lemma 16, exact rationalization identity for
  $1 / \sqrt{k + 1}$.
* `stieltjesKernel_fractions_low_pos`: Lemma 17, strict positivity
  of the residual remainder difference for $n \ge 10$.
* `stieltjesLowerCorr_succ_gt`: Lemma 18, strict lower bound on
  $h_{n+1}$ for $n \ge 10$.
* `stieltjesSeqError_sharp_bounds`: Theorem 1, sharp explicit
  bounds $0 \le \frac{\sqrt{2\pi}}{3\sqrt{n}} - h_n \le \varepsilon_n \le
  \frac{\sqrt{2\pi}}{3\sqrt{n}}$ for all $n \ge 1$.
* `stieltjesSeqError_sub_lt_inv_six`, `stieltjesSeqError_sub_le_inv_six`,
  `stieltjesSeqError_sub_isBigO`: Corollary 13, explicit
  $O(1 / n)$ error estimates for $\varepsilon_n - \frac{\sqrt{2\pi}}{3\sqrt{n}}$.
-/

public section

namespace Papers.arxiv_2406_12152

open Filter Real
open scoped Topology

/-! ### 1. Section 6.1 technical algebraic support lemmas -/

/-- Rationalization identity for inverse square roots (`section6.tex`):
$\frac{1}{\sqrt{k+1}} = \frac{1}{\sqrt{k}} - \frac{1}{(k+1)\sqrt{k}(1+\sqrt{k/(k+1)})}$
for $k \ge 1$. -/
theorem inv_sqrt_succ_eq {k : ℕ} (hk : 1 ≤ k) :
    1 / √((k : ℝ) + 1) =
      1 / √(k : ℝ) -
        1 / (((k : ℝ) + 1) * √(k : ℝ) * (1 + √((k : ℝ) / ((k : ℝ) + 1)))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsn : 0 < √(k : ℝ) := sqrt_pos.mpr hk_pos
  have h1p : 0 < 1 + √((k : ℝ) / ((k : ℝ) + 1)) := by positivity
  have hbase :
      1 / (3 * √(k : ℝ) * ((k : ℝ) + 1) * (1 + √((k : ℝ) / ((k : ℝ) + 1)))) =
        (1 / √(k : ℝ) - 1 / √((k : ℝ) + 1)) / 3 :=
    stieltjesKernelBase_eq_sub hk
  have h3 : 3 * (1 / (3 * √(k : ℝ) * ((k : ℝ) + 1) * (1 + √((k : ℝ) / ((k : ℝ) + 1))))) =
      1 / (((k : ℝ) + 1) * √(k : ℝ) * (1 + √((k : ℝ) / ((k : ℝ) + 1)))) := by
    field_simp
  linarith

/-- Strict positivity of the auxiliary fractional remainder difference for $n \ge 10$
(`section6.tex`). -/
theorem stieltjesKernel_fractions_low_pos {n : ℕ} (hn : 10 ≤ n) :
    0 < 2 / (3 * ((n : ℝ) + 1) * (√((n : ℝ) + 1) + √(n : ℝ))) -
      (7 / 1440 + 1 / (8 * (n : ℝ))) / (n : ℝ) ^ 2 := by
  have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hsn : 0 < √(n : ℝ) := sqrt_pos.mpr hn_pos
  have hsn1_le : √((n : ℝ) + 1) ≤ 2 * √(n : ℝ) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_sqrt hn_pos.le]
  have hden_le : 3 * ((n : ℝ) + 1) * (√((n : ℝ) + 1) + √(n : ℝ)) ≤ 18 * ((n : ℝ) * √(n : ℝ)) := by
    have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have h2 : √((n : ℝ) + 1) + √(n : ℝ) ≤ 3 * √(n : ℝ) := by linarith
    nlinarith
  have hfirst : 1 / (9 * ((n : ℝ) * √(n : ℝ))) ≤
      2 / (3 * ((n : ℝ) + 1) * (√((n : ℝ) + 1) + √(n : ℝ))) := by
    rw [show 1 / (9 * ((n : ℝ) * √(n : ℝ))) = 2 / (18 * ((n : ℝ) * √(n : ℝ))) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
  have htail_coeff : 7 / 1440 + 1 / (8 * (n : ℝ)) ≤ 5 / 288 := by
    have hinv : 1 / (8 * (n : ℝ)) ≤ 1 / 80 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsecond : (7 / 1440 + 1 / (8 * (n : ℝ))) / (n : ℝ) ^ 2 ≤ (5 / 288) / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right htail_coeff (by positivity)
  have hsqrt10 : (5 : ℝ) / 32 < √(10 : ℝ) := lt_sqrt_of_sq_lt (by norm_num)
  have hsqrtn : √(10 : ℝ) ≤ √(n : ℝ) := sqrt_le_sqrt hn10
  have hcmp : (5 : ℝ) / 288 < √(n : ℝ) / 9 := by linarith
  have hstrict : (5 / 288 : ℝ) / (n : ℝ) ^ 2 < 1 / (9 * ((n : ℝ) * √(n : ℝ))) := by
    have heq : (√(n : ℝ) / 9) / (n : ℝ) ^ 2 = 1 / (9 * ((n : ℝ) * √(n : ℝ))) := by
      have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := sq_sqrt hn_pos.le
      field_simp
      nlinarith
    rw [← heq]
    exact div_lt_div_of_pos_right hcmp (by positivity)
  linarith

private lemma sqrt_two_pi_div_eighteen_le_stieltjesLowerCorr {m : ℕ} (hm : 10 ≤ m) :
    √(2 * π) / (18 * (m : ℝ)) ≤ stieltjesLowerCorr m := by
  have hm10 : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hsm : 0 < √(m : ℝ) := sqrt_pos.mpr hm_pos
  have hsm1 : 0 < √((m : ℝ) + 1) := sqrt_pos.mpr (by positivity)
  have hsm1_ge2 : (2 : ℝ) ≤ √((m : ℝ) + 1) := le_sqrt_of_sq_le (by linarith)
  have hsm1_le : √((m : ℝ) + 1) ≤ 2 * √(m : ℝ) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_sqrt hm_pos.le]
  have hden_le :
      3 * √(m : ℝ) * √((m : ℝ) + 1) * (√(m : ℝ) + √((m : ℝ) + 1)) ≤
        9 * (m : ℝ) * √((m : ℝ) + 1) := by
    have hsq : √(m : ℝ) ^ 2 = (m : ℝ) := sq_sqrt hm_pos.le
    calc
      3 * √(m : ℝ) * √((m : ℝ) + 1) * (√(m : ℝ) + √((m : ℝ) + 1))
        ≤ 3 * √(m : ℝ) * √((m : ℝ) + 1) * (3 * √(m : ℝ)) := by gcongr; linarith
      _ = 9 * √(m : ℝ) ^ 2 * √((m : ℝ) + 1) := by ring
      _ = 9 * (m : ℝ) * √((m : ℝ) + 1) := by rw [hsq]
  have hsc : stieltjesLowerCorr m =
      √(2 * π) * (√((m : ℝ) + 1) - 1) /
        (3 * √(m : ℝ) * √((m : ℝ) + 1) * (√(m : ℝ) + √((m : ℝ) + 1))) := rfl
  rw [hsc]
  have h1 : √(2 * π) * (√((m : ℝ) + 1) / 2) / (9 * (m : ℝ) * √((m : ℝ) + 1)) ≤
      √(2 * π) * (√((m : ℝ) + 1) - 1) /
        (3 * √(m : ℝ) * √((m : ℝ) + 1) * (√(m : ℝ) + √((m : ℝ) + 1))) :=
    div_le_div₀ (mul_nonneg (sqrt_nonneg _) (by linarith)) (by gcongr; linarith)
      (by positivity) hden_le
  refine le_trans (le_of_eq ?_) h1
  field_simp
  ring

/-- Strict lower bound on the shifted correction $h_{n+1}$ for $n \ge 10$
(`section6.tex`). -/
theorem stieltjesLowerCorr_succ_gt {n : ℕ} (hn : 10 ≤ n) :
    √(2 * π) * (49 / 720 + 97 / (1000 * (n : ℝ))) / (n : ℝ) ^ ((5 : ℝ) / 2) <
      stieltjesLowerCorr (n + 1) := by
  have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hpi_pos : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  have hh_low : √(2 * π) / (18 * ((n : ℝ) + 1)) ≤ stieltjesLowerCorr (n + 1) := by
    simpa using sqrt_two_pi_div_eighteen_le_stieltjesLowerCorr (by omega : 10 ≤ n + 1)
  have hcoeff_lt : 49 / 720 + 97 / (1000 * (n : ℝ)) < 1 / 10 := by
    have hinv : 97 / (1000 * (n : ℝ)) ≤ 97 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hrpow_eq : (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) * ((n : ℝ) * √(n : ℝ)) := by
    rw [show (5 : ℝ) / 2 = 1 + (1 + 1 / 2) by norm_num, rpow_add hn_pos, rpow_one,
      rpow_add hn_pos, rpow_one, sqrt_eq_rpow]
  have hpow32 : 18 * ((n : ℝ) + 1) < 10 * (n : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [hrpow_eq]
    have hsqrt10 : (99 : ℝ) / 50 < 10 * √(10 : ℝ) := by
      have : (1 : ℝ) < √(10 : ℝ) := lt_sqrt_of_sq_lt (by norm_num)
      linarith
    have hmul : 10 * √(10 : ℝ) ≤ (n : ℝ) * √(n : ℝ) :=
      mul_le_mul hn10 (sqrt_le_sqrt hn10) (by positivity) (by positivity)
    nlinarith
  calc
    √(2 * π) * (49 / 720 + 97 / (1000 * (n : ℝ))) / (n : ℝ) ^ ((5 : ℝ) / 2)
      < √(2 * π) * (1 / 10) / (n : ℝ) ^ ((5 : ℝ) / 2) := by gcongr
    _ = √(2 * π) / (10 * (n : ℝ) ^ ((5 : ℝ) / 2)) := by ring
    _ < √(2 * π) / (18 * ((n : ℝ) + 1)) := by gcongr
    _ ≤ stieltjesLowerCorr (n + 1) := hh_low

/-! ### 2. Theorem 1: sharp explicit bounds for $\varepsilon_n$ -/

private lemma sum_Ico_sub_succ (f : ℕ → ℝ) {n M : ℕ} (hnM : n ≤ M) :
    ∑ k ∈ Finset.Ico n M, (f k - f (k + 1)) = f n - f M := by
  induction M, hnM using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    rw [Finset.sum_Ico_succ_top hnm, ih]
    ring

private lemma tendsto_inv_sqrt_nat_atTop :
    Tendsto (fun M : ℕ ↦ 1 / √(M : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop |>.congr (fun M ↦ (sqrt_eq_rpow (M : ℝ)).symm))

private lemma stieltjesSeqError_le_upper_ge_ten {n : ℕ} (hn : 10 ≤ n) :
    stieltjesSeqError n ≤ √(2 * π) / (3 * √(n : ℝ)) := by
  have hbound : ∀ M : ℕ, n ≤ M →
      stieltjesSeqError n - stieltjesSeqError M ≤
        (√(2 * π) / 3) * (1 / √(n : ℝ) - 1 / √(M : ℝ)) := by
    intro M hM
    have hsub := stieltjesSeqError_eq_sub_sum (by omega : 1 ≤ n) hM
    have hdiff : stieltjesSeqError n - stieltjesSeqError M =
        ∑ k ∈ Finset.Ico n M, stieltjesPartialSeqError (k + 1) := by linarith
    rw [hdiff]
    have hsum_le : (∑ k ∈ Finset.Ico n M, stieltjesPartialSeqError (k + 1)) ≤
        ∑ k ∈ Finset.Ico n M,
          (√(2 * π) / 3) * (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk10 : 10 ≤ k := hn.trans (Finset.mem_Ico.mp hk).1
      have h1 := stieltjesPartialSeqError_succ_le_sqrt_two_pi_mul_base hk10
      have h2 := stieltjesKernelBase_eq_sub (by omega : 1 ≤ k)
      rw [h2] at h1
      push_cast
      linarith
    refine hsum_le.trans ?_
    rw [← Finset.mul_sum, sum_Ico_sub_succ (fun k : ℕ ↦ 1 / √(k : ℝ)) hM]
  have hlim_lhs : Tendsto (fun M : ℕ ↦ stieltjesSeqError n - stieltjesSeqError M) atTop
      (𝓝 (stieltjesSeqError n - 0)) :=
    tendsto_const_nhds.sub tendsto_stieltjesSeqError_atTop_zero
  have hlim_rhs : Tendsto (fun M : ℕ ↦ (√(2 * π) / 3) * (1 / √(n : ℝ) - 1 / √(M : ℝ)))
      atTop (𝓝 ((√(2 * π) / 3) * (1 / √(n : ℝ) - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_inv_sqrt_nat_atTop)
  have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (eventually_atTop.mpr ⟨n, hbound⟩)
  have heq : (√(2 * π) / 3) * (1 / √(n : ℝ) - 0) = √(2 * π) / (3 * √(n : ℝ)) := by ring
  linarith

private lemma stieltjesKernelResidualLower_le {k : ℕ} (hk : 10 ≤ k) :
    stieltjesKernelResidualLower k ≤
      (1 / 18 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
  have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hcoeff : 7 / 1440 + 1 / (8 * (k : ℝ)) ≤ 5 / 288 := by
    have hinv : 1 / (8 * (k : ℝ)) ≤ 1 / 80 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hres_le : stieltjesKernelResidualLower k ≤ 5 / (288 * (k : ℝ) ^ ((5 : ℝ) / 2)) := by
    have hres_eq : stieltjesKernelResidualLower k =
        (7 / 1440 + 1 / (8 * (k : ℝ))) / (k : ℝ) ^ ((5 : ℝ) / 2) := rfl
    rw [hres_eq]
    calc
      (7 / 1440 + 1 / (8 * (k : ℝ))) / (k : ℝ) ^ ((5 : ℝ) / 2)
        ≤ (5 / 288) / (k : ℝ) ^ ((5 : ℝ) / 2) :=
          div_le_div_of_nonneg_right hcoeff (by positivity)
      _ = 5 / (288 * (k : ℝ) ^ ((5 : ℝ) / 2)) := by ring
  have hrpow_eq : (k : ℝ) ^ ((5 : ℝ) / 2) = (k : ℝ) * ((k : ℝ) * √(k : ℝ)) := by
    rw [show (5 : ℝ) / 2 = 1 + (1 + 1 / 2) by norm_num, rpow_add hk_pos, rpow_one,
      rpow_add hk_pos, rpow_one, sqrt_eq_rpow]
  have hsqrt_ge3 : (3 : ℝ) ≤ √(k : ℝ) := le_sqrt_of_sq_le (by linarith)
  have hcross : 5 * 18 * ((k : ℝ) + 1) ≤ 288 * ((k : ℝ) * √(k : ℝ)) := by
    have h1 : 5 * 18 * ((k : ℝ) + 1) ≤ 180 * (k : ℝ) := by linarith
    have h2 : 864 * (k : ℝ) ≤ 288 * ((k : ℝ) * √(k : ℝ)) := by nlinarith
    linarith
  have hsub_eq :
      (1 / 18 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 / (18 * (k : ℝ) * ((k : ℝ) + 1)) := by
    field_simp
    ring
  refine hres_le.trans ?_
  rw [hrpow_eq, hsub_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma lower_le_stieltjesSeqError_ge_ten {n : ℕ} (hn : 10 ≤ n) :
    √(2 * π) / (3 * √(n : ℝ)) - stieltjesLowerCorr n ≤ stieltjesSeqError n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hbound : ∀ M : ℕ, n ≤ M →
      (√(2 * π) / 3) * (1 / √(n : ℝ) - 1 / √(M : ℝ)) - √(2 * π) / (18 * (n : ℝ)) ≤
        stieltjesSeqError n - stieltjesSeqError M := by
    intro M hM
    have hsub := stieltjesSeqError_eq_sub_sum (by omega : 1 ≤ n) hM
    have hdiff : stieltjesSeqError n - stieltjesSeqError M =
        ∑ k ∈ Finset.Ico n M, stieltjesPartialSeqError (k + 1) := by linarith
    rw [hdiff]
    have hsum_ge :
        (∑ k ∈ Finset.Ico n M,
          ((√(2 * π) / 3) * (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ)) -
            (√(2 * π) / 18) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)))) ≤
          ∑ k ∈ Finset.Ico n M, stieltjesPartialSeqError (k + 1) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk10 : 10 ≤ k := hn.trans (Finset.mem_Ico.mp hk).1
      have h1 := (stieltjesPartialSeqError_succ_kernel_bounds hk10).1
      have h2 := stieltjesKernelBase_eq_sub (by omega : 1 ≤ k)
      have h3 := stieltjesKernelResidualLower_le hk10
      have hpi_nn : 0 ≤ √(2 * π) := by positivity
      have hpt : √(2 * π) * ((1 / √(k : ℝ) - 1 / √((k : ℝ) + 1)) / 3 -
          (1 / 18 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))) ≤
          √(2 * π) * (stieltjesKernelBase k - stieltjesKernelResidualLower k) := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left h3 _) hpi_nn
      push_cast
      linarith
    have htel :
        (∑ k ∈ Finset.Ico n M,
          ((√(2 * π) / 3) * (1 / √(k : ℝ) - 1 / √((k + 1 : ℕ) : ℝ)) -
            (√(2 * π) / 18) * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)))) =
          (√(2 * π) / 3) * (1 / √(n : ℝ) - 1 / √(M : ℝ)) -
            (√(2 * π) / 18) * (1 / (n : ℝ) - 1 / (M : ℝ)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_Ico_sub_succ (fun k : ℕ ↦ 1 / √(k : ℝ)) hM,
        sum_Ico_sub_succ (fun k : ℕ ↦ 1 / (k : ℝ)) hM]
    have hdrop : 0 ≤ (√(2 * π) / 18) * (1 / (M : ℝ)) := by positivity
    have hmul_eq : (√(2 * π) / 18) * (1 / (n : ℝ)) = √(2 * π) / (18 * (n : ℝ)) := by ring
    linarith
  have hlim_lhs : Tendsto (fun M : ℕ ↦
      (√(2 * π) / 3) * (1 / √(n : ℝ) - 1 / √(M : ℝ)) - √(2 * π) / (18 * (n : ℝ))) atTop
      (𝓝 ((√(2 * π) / 3) * (1 / √(n : ℝ) - 0) - √(2 * π) / (18 * (n : ℝ)))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_inv_sqrt_nat_atTop)).sub
      tendsto_const_nhds
  have hlim_rhs : Tendsto (fun M : ℕ ↦ stieltjesSeqError n - stieltjesSeqError M) atTop
      (𝓝 (stieltjesSeqError n - 0)) :=
    tendsto_const_nhds.sub tendsto_stieltjesSeqError_atTop_zero
  have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (eventually_atTop.mpr ⟨n, hbound⟩)
  have hcorr := sqrt_two_pi_div_eighteen_le_stieltjesLowerCorr hn
  have heq : (√(2 * π) / 3) * (1 / √(n : ℝ) - 0) = √(2 * π) / (3 * √(n : ℝ)) := by ring
  linarith

/-- Theorem 1 (`section2.tex`): for every integer $n \ge 1$,
$0 \le \frac{\sqrt{2\pi}}{3\sqrt{n}} - h_n \le \varepsilon_n \le \frac{\sqrt{2\pi}}{3\sqrt{n}}$. -/
theorem stieltjesSeqError_sharp_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ √(2 * π) / (3 * √(n : ℝ)) - stieltjesLowerCorr n ∧
      √(2 * π) / (3 * √(n : ℝ)) - stieltjesLowerCorr n ≤ stieltjesSeqError n ∧
      stieltjesSeqError n ≤ √(2 * π) / (3 * √(n : ℝ)) := by
  refine ⟨zero_le_sub_stieltjesLowerCorr hn, ?_⟩
  rcases le_or_gt n 10 with hn10 | hn10
  · exact stieltjesSeqError_sharp_bounds_le_ten hn hn10
  · exact ⟨lower_le_stieltjesSeqError_ge_ten (by omega),
      stieltjesSeqError_le_upper_ge_ten (by omega)⟩

/-! ### 3. Corollary 13: $O(1 / n)$ convergence rate for $\varepsilon_n$ -/

private lemma stieltjesLowerCorr_lt_inv_six {n : ℕ} (hn : 1 ≤ n) :
    stieltjesLowerCorr n < √(2 * π) / (6 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi_pos : 0 < √(2 * π) := sqrt_pos.mpr (by positivity)
  have hsn : 0 < √(n : ℝ) := sqrt_pos.mpr hn_pos
  have hsn1 : 0 < √((n : ℝ) + 1) := sqrt_pos.mpr (by positivity)
  have hsn_le : √(n : ℝ) ≤ √((n : ℝ) + 1) := sqrt_le_sqrt (by linarith)
  have hfrac1 : (√((n : ℝ) + 1) - 1) / (√((n : ℝ) + 1) * (√(n : ℝ) + √((n : ℝ) + 1))) <
      1 / (√(n : ℝ) + √((n : ℝ) + 1)) := by
    have heq : 1 / (√(n : ℝ) + √((n : ℝ) + 1)) =
        √((n : ℝ) + 1) / (√((n : ℝ) + 1) * (√(n : ℝ) + √((n : ℝ) + 1))) := by
      field_simp
    rw [heq]
    gcongr
    linarith
  have hfrac2 : 1 / (√(n : ℝ) + √((n : ℝ) + 1)) ≤ 1 / (2 * √(n : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hlt : stieltjesLowerCorr n < (√(2 * π) / (3 * √(n : ℝ))) * (1 / (2 * √(n : ℝ))) := by
    have hsc : stieltjesLowerCorr n =
        √(2 * π) * (√((n : ℝ) + 1) - 1) /
          (3 * √(n : ℝ) * √((n : ℝ) + 1) * (√(n : ℝ) + √((n : ℝ) + 1))) := rfl
    have heq : stieltjesLowerCorr n = (√(2 * π) / (3 * √(n : ℝ))) *
        ((√((n : ℝ) + 1) - 1) / (√((n : ℝ) + 1) * (√(n : ℝ) + √((n : ℝ) + 1)))) := by
      rw [hsc]
      field_simp
    rw [heq]
    exact mul_lt_mul_of_pos_left (hfrac1.trans_le hfrac2) (by positivity)
  have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := sq_sqrt hn_pos.le
  have hrhs : (√(2 * π) / (3 * √(n : ℝ))) * (1 / (2 * √(n : ℝ))) = √(2 * π) / (6 * (n : ℝ)) := by
    calc
      (√(2 * π) / (3 * √(n : ℝ))) * (1 / (2 * √(n : ℝ)))
        = √(2 * π) / (6 * √(n : ℝ) ^ 2) := by ring
      _ = √(2 * π) / (6 * (n : ℝ)) := by rw [hsq]
  linarith

/-- Strict explicit remainder bound (`section6.tex`):
$0 \le \frac{\sqrt{2\pi}}{3\sqrt{n}} - \varepsilon_n < \frac{\sqrt{2\pi}}{6n}$
for all $n \ge 1$. -/
theorem stieltjesSeqError_sub_lt_inv_six {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ √(2 * π) / (3 * √(n : ℝ)) - stieltjesSeqError n ∧
      √(2 * π) / (3 * √(n : ℝ)) - stieltjesSeqError n < √(2 * π) / (6 * (n : ℝ)) := by
  have hsharp := stieltjesSeqError_sharp_bounds hn
  exact ⟨sub_nonneg.mpr hsharp.2.2,
    lt_of_le_of_lt (by linarith [hsharp.2.1]) (stieltjesLowerCorr_lt_inv_six hn)⟩

/-- Non-strict explicit remainder bound (`section6.tex`):
$0 \le \frac{\sqrt{2\pi}}{3\sqrt{n}} - \varepsilon_n \le \frac{\sqrt{2\pi}}{6n}$
for all $n \ge 1$. -/
theorem stieltjesSeqError_sub_le_inv_six {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ √(2 * π) / (3 * √(n : ℝ)) - stieltjesSeqError n ∧
      √(2 * π) / (3 * √(n : ℝ)) - stieltjesSeqError n ≤ √(2 * π) / (6 * (n : ℝ)) :=
  ⟨(stieltjesSeqError_sub_lt_inv_six hn).1, (stieltjesSeqError_sub_lt_inv_six hn).2.le⟩

/-- Corollary 13 (`section6.tex`):
$\varepsilon_n - \frac{\sqrt{2\pi}}{3\sqrt{n}} = O(1 / n)$ as $n \to \infty$. -/
theorem stieltjesSeqError_sub_isBigO :
    (fun n : ℕ ↦ stieltjesSeqError n - √(2 * π) / (3 * √(n : ℝ))) =O[atTop]
      fun n : ℕ ↦ 1 / (n : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨√(2 * π) / 6, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have h := stieltjesSeqError_sub_le_inv_six hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg h.1,
    abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
  calc
    √(2 * π) / (3 * √(n : ℝ)) - stieltjesSeqError n ≤ √(2 * π) / (6 * (n : ℝ)) := h.2
    _ = √(2 * π) / 6 * (1 / (n : ℝ)) := by ring

end Papers.arxiv_2406_12152
end
