module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v4),
   https://arxiv.org/abs/2410.07922v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07922.CharacteristicPoly
public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Growth Bounds, Formal Lagrange Inversion, and Canonical Fuss-Catalan Bridges

This module establishes the series convergence bounds, formal power series Lagrange inversion
identities, and canonical Fuss-Catalan generating series bridges underlying Section 2 of
S. R. Mane, *Solutions for $k$-generalized Fibonacci numbers using Fuss-Catalan numbers*
(`arXiv:2410.07922v4`):

* Rising-factorial product formula $b_n = \frac{1}{n!} \prod_{j=0}^{n-2} (n/k + j)$, base value
  $b_1 = 1$, positivity $0 < b_n$, and sharp exponential growth bounds.
* Absolute convergence of the Fuss-Catalan series for the principal root $\zeta_0$
  (`principalRoot k`), Wolfram's series $\varepsilon_k$ (`wolframEpsilon k`), and the secondary
  roots $\zeta_j$ (`secondaryRoot k j`, $1 \le j \le k-1$) for every $k \ge 2$.
* Specialization of `PowerSeries.lagrangeSeries`
  (`PaperLib.Combinatorics.Analytic.LagrangeInversion`) to $\Phi(Y) = (1 - Y)^{-\alpha}$
  ($\alpha \in \{k, 1/k\}$), identifying the Lagrange inversion coefficients with the
  Fuss-Catalan numbers $b_n$ and $k \, b_{mk}$.
* Canonical bridges to `Nat.fussCatalan` and `PowerSeries.fussCatalanSeries`
  (`PaperLib.Combinatorics.NoncrossingPartition.BoxedConvolution`), including the exact
  power series identity $\mathrm{lagrangeSeries}((1 - Y)^{-k}) = X \cdot F_k(X)^k$ and
  generating-series representations of `principalRoot k` and `wolframEpsilon k`.

## Main declarations

* `Papers.arxiv_2410_07922.fussCatalanCoeff_eq_prod`,
  `Papers.arxiv_2410_07922.fussCatalanCoeff_one`,
  `Papers.arxiv_2410_07922.fussCatalanCoeff_pos`: product formula and positivity of $b_n$.
* `Papers.arxiv_2410_07922.summable_principalRoot_series`,
  `Papers.arxiv_2410_07922.summable_wolframEpsilon_series`,
  `Papers.arxiv_2410_07922.summable_secondaryRoot_series`: absolute convergence for $k \ge 2$.
* `Papers.arxiv_2410_07922.invOneSubSeries`,
  `Papers.arxiv_2410_07922.coeff_lagrangeSeries_invOneSub_eq_fussCatalan`,
  `Papers.arxiv_2410_07922.coeff_lagrangeSeries_invOneSub_nat_eq_mul_fussCatalan`,
  `Papers.arxiv_2410_07922.lagrangeSeries_invOneSub_nat_poly`,
  `Papers.arxiv_2410_07922.lagrangeSeries_invOneSub_div_poly`: Lagrange inversion bridge via
  `PowerSeries.lagrangeSeries`.
* `Papers.arxiv_2410_07922.fussCatalanCoeff_mul_eq_fussCatalan`,
  `Papers.arxiv_2410_07922.lagrangeSeries_invOneSub_nat_eq_X_mul_fussCatalanSeries`,
  `Papers.arxiv_2410_07922.coeff_fussCatalanSeries_pow_k_eq`,
  `Papers.arxiv_2410_07922.principalRoot_eq_two_sub_tsum_fussCatalanSeries`,
  `Papers.arxiv_2410_07922.wolframEpsilon_eq_tsum_fussCatalanSeries`: canonical bridges to
  `Nat.fussCatalan` and `PowerSeries.fussCatalanSeries`.

## Source correspondence

* `\label{eq:def_bn}`: `fussCatalanCoeff_eq_prod`, `fussCatalanCoeff_one`, `fussCatalanCoeff_pos`
* `\label{eq:DM_prin}`, `\label{eq:W_vareps_k}`: `summable_principalRoot_series`,
  `summable_wolframEpsilon_series`
* `\label{eq:secroots}`: `summable_secondaryRoot_series`

## Formalization Notes

None.
-/

public section

open Finset Filter Polynomial PowerSeries PaperLib
open scoped Topology

namespace Papers.arxiv_2410_07922

/-! ### 1. Rising-factorial product formula and bounds for $b_n$ -/

section GrowthBounds

private lemma gamma_nat_add_eq_prod (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.Gamma ((m : ℝ) + x) = (∏ j ∈ Finset.range m, (x + (j : ℝ))) * Real.Gamma x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < (m : ℝ) + x := by positivity
    have harg : ((m + 1 : ℕ) : ℝ) + x = ((m : ℝ) + x) + 1 := by push_cast; ring
    rw [harg, Real.Gamma_add_one hpos.ne', ih, Finset.prod_range_succ]
    ring

/-- Rising-factorial product representation of $b_n$ for $n \ge 1$ and $k \ge 1$:
$b_n = \frac{1}{n!} \prod_{j=0}^{n-2} \left(\frac{n}{k} + j\right)$. -/
theorem fussCatalanCoeff_eq_prod {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    fussCatalanCoeff n k =
      (∏ j ∈ Finset.range (n - 1), ((n : ℝ) / (k : ℝ) + (j : ℝ))) /
        (Nat.factorial n : ℝ) := by
  have hx : 0 < (n : ℝ) / (k : ℝ) := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity
  have harg : (n : ℝ) - 1 + (n : ℝ) / (k : ℝ) = ((n - 1 : ℕ) : ℝ) + (n : ℝ) / (k : ℝ) := by
    push_cast [Nat.cast_sub hn]
    ring
  rw [fussCatalanCoeff_def, harg, gamma_nat_add_eq_prod (n - 1) hx]
  have hg_ne : Real.Gamma ((n : ℝ) / (k : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hf_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hg_ne, hf_ne]

/-- Base value $b_1 = 1$ for every $k \ge 1$. -/
@[simp]
theorem fussCatalanCoeff_one {k : ℕ} (hk : 1 ≤ k) :
    fussCatalanCoeff 1 k = 1 := by
  rw [fussCatalanCoeff_eq_prod le_rfl hk]
  simp

/-- Positivity $0 < b_n$ for every $n \ge 1$ and $k \ge 1$. -/
theorem fussCatalanCoeff_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    0 < fussCatalanCoeff n k := by
  rw [fussCatalanCoeff_eq_prod hn hk]
  have hpos_prod : 0 < ∏ j ∈ Finset.range (n - 1), ((n : ℝ) / (k : ℝ) + (j : ℝ)) := by
    refine Finset.prod_pos fun j _ ↦ ?_
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    positivity
  have hpos_fac : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
  exact div_pos hpos_prod hpos_fac

/-- Binomial upper bound $\binom{(k+1)m}{m} \le \left(\frac{(k+1)^{k+1}}{k^k}\right)^m$. -/
theorem choose_mul_le_ratio_pow (m k : ℕ) (hk : 1 ≤ k) :
    (Nat.choose ((k + 1) * m) m : ℝ) ≤
      (((k + 1 : ℝ) ^ (k + 1)) / ((k : ℝ) ^ k)) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hbin := add_pow (m : ℝ) ((k * m : ℕ) : ℝ) ((k + 1) * m)
    have hsum_eq : (m : ℝ) + ((k * m : ℕ) : ℝ) = (((k + 1) * m : ℕ) : ℝ) := by
      push_cast; ring
    have hle_sum :
        (m : ℝ) ^ m * ((k * m : ℕ) : ℝ) ^ ((k + 1) * m - m) *
            (Nat.choose ((k + 1) * m) m : ℝ) ≤
          ∑ i ∈ Finset.range ((k + 1) * m + 1),
            (m : ℝ) ^ i * ((k * m : ℕ) : ℝ) ^ ((k + 1) * m - i) *
              (Nat.choose ((k + 1) * m) i : ℝ) := by
      refine Finset.single_le_sum
        (f := fun i ↦ (m : ℝ) ^ i * ((k * m : ℕ) : ℝ) ^ ((k + 1) * m - i) *
          (Nat.choose ((k + 1) * m) i : ℝ))
        (fun i _ ↦ by positivity) ?_
      rw [Finset.mem_range]
      nlinarith
    rw [← hbin, hsum_eq] at hle_sum
    have hexp : (k + 1) * m - m = k * m := by
      zify [show m ≤ (k + 1) * m by nlinarith]
      ring
    rw [hexp] at hle_sum
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hm) m
    have hkm_pos : (0 : ℝ) < ((k * m : ℕ) : ℝ) ^ (k * m) :=
      pow_pos (Nat.cast_pos.mpr (Nat.mul_pos hk hm)) (k * m)
    have hrewrite :
        (((k + 1) * m : ℕ) : ℝ) ^ ((k + 1) * m) =
          (((k + 1 : ℝ) ^ (k + 1)) / ((k : ℝ) ^ k)) ^ m *
            ((m : ℝ) ^ m * ((k * m : ℕ) : ℝ) ^ (k * m)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hkm_pow : ((m : ℝ) ^ m * ((k * m : ℕ) : ℝ) ^ (k * m)) =
          ((k : ℝ) ^ k) ^ m * ((m : ℝ) ^ ((k + 1) * m)) := by
        push_cast
        rw [mul_pow, pow_mul, pow_mul, ← mul_left_comm, ← pow_mul (m : ℝ) k m, ← pow_add]
        congr 2
        ring
      have hbase_pow : (((k + 1) * m : ℕ) : ℝ) ^ ((k + 1) * m) =
          ((k + 1 : ℝ) ^ (k + 1)) ^ m * ((m : ℝ) ^ ((k + 1) * m)) := by
        push_cast
        rw [mul_pow, pow_mul]
      rw [hbase_pow, hkm_pow, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ (by positivity)]
    rw [hrewrite] at hle_sum
    have hprod_pos : 0 < (m : ℝ) ^ m * ((k * m : ℕ) : ℝ) ^ (k * m) := mul_pos hm_pos hkm_pos
    nlinarith

/-- Exponential upper bound $b_{mk} \le \left(\frac{(k+1)^{k+1}}{k^k}\right)^m$ for $m, k \ge 1$. -/
theorem fussCatalanCoeff_mul_le_ratio_pow {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    fussCatalanCoeff (m * k) k ≤
      (((k + 1 : ℝ) ^ (k + 1)) / ((k : ℝ) ^ k)) ^ m := by
  rw [fussCatalanCoeff_mul_eq_choose hm hk]
  have hmk_ge : (1 : ℝ) ≤ ((m * k : ℕ) : ℝ) := by
    have : 1 ≤ m * k := Nat.mul_pos hm hk
    exact_mod_cast this
  have hchoose_le : Nat.choose ((k + 1) * m - 2) (m - 1) ≤ Nat.choose ((k + 1) * m) m := by
    have h1 : Nat.choose ((k + 1) * m - 2) (m - 1) ≤ Nat.choose ((k + 1) * m - 1) (m - 1) :=
      Nat.choose_le_choose (m - 1) (by omega)
    have h2 : Nat.choose ((k + 1) * m - 1) (m - 1) ≤ Nat.choose ((k + 1) * m) m := by
      have hmul := Nat.add_one_mul_choose_eq ((k + 1) * m - 1) (m - 1)
      rw [Nat.sub_add_cancel (by nlinarith), Nat.sub_add_cancel hm] at hmul
      have hle :
          m * Nat.choose ((k + 1) * m - 1) (m - 1) ≤ m * Nat.choose ((k + 1) * m) m := by
        rw [mul_comm m (Nat.choose ((k + 1) * m) m), ← hmul]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      exact Nat.le_of_mul_le_mul_left hle hm
    exact h1.trans h2
  have h1 :
      (Nat.choose ((k + 1) * m - 2) (m - 1) : ℝ) / ((m * k : ℕ) : ℝ) ≤
        (Nat.choose ((k + 1) * m) m : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    calc
      (Nat.choose ((k + 1) * m - 2) (m - 1) : ℝ)
        ≤ (Nat.choose ((k + 1) * m) m : ℝ) := Nat.cast_le.mpr hchoose_le
      _ ≤ (Nat.choose ((k + 1) * m) m : ℝ) * ((m * k : ℕ) : ℝ) := by nlinarith
  exact h1.trans (choose_mul_le_ratio_pow m k hk)

/-- Strict inequality $(k+1)^{k+1} < 2 (2k)^k$ for every $k \ge 2$, ensuring strict geometric
convergence of the Fuss-Catalan root series. -/
theorem two_mul_two_mul_pow_gt_succ_pow {k : ℕ} (hk : 2 ≤ k) :
    ((k + 1 : ℝ) ^ (k + 1)) < 2 * (2 * (k : ℝ)) ^ k := by
  have hbern : 1 + (k : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) ≤
      (1 + ((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ k := by
    refine one_add_mul_le_pow ?_ k
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have : 0 < (k : ℝ) + 1 := by linarith
    rw [le_div_iff₀ this]
    linarith
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hfrac : 1 + ((k : ℝ) - 1) / ((k : ℝ) + 1) = (2 * (k : ℝ)) / ((k : ℝ) + 1) := by
    field_simp [hk1_pos.ne']
    ring
  rw [hfrac, div_pow] at hbern
  have hk1_pow_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ k := pow_pos hk1_pos k
  rw [le_div_iff₀ hk1_pow_pos] at hbern
  have hquad : ((k : ℝ) + 1) / 2 < 1 + (k : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) + 1)) := by
    rw [div_lt_iff₀ zero_lt_two]
    have hmul :
        (1 + (k : ℝ) * (((k : ℝ) - 1) / ((k : ℝ) + 1))) * 2 * ((k : ℝ) + 1) =
          (2 * ((k : ℝ) + 1) + 2 * (k : ℝ) * ((k : ℝ) - 1)) := by
      field_simp [hk1_pos.ne']
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  have hhalf : ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k < 2 * (2 * (k : ℝ)) ^ k := by
    nlinarith
  calc
    ((k + 1 : ℝ) ^ (k + 1)) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k := by ring
    _ < 2 * (2 * (k : ℝ)) ^ k := hhalf

/-- Summability of the Fuss-Catalan series defining `principalRoot k` for $k \ge 2$. -/
theorem summable_principalRoot_series {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun m : ℕ ↦ fussCatalanCoeff ((m + 1) * k) k / (2 : ℝ) ^ ((m + 1) * (k + 1))) := by
  have hk1 : 1 ≤ k := by omega
  let r : ℝ := ((k + 1 : ℝ) ^ (k + 1)) / ((k : ℝ) ^ k * (2 : ℝ) ^ (k + 1))
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by
    have hgt := two_mul_two_mul_pow_gt_succ_pow hk
    have hden_pos : 0 < (k : ℝ) ^ k * (2 : ℝ) ^ (k + 1) := by positivity
    rw [div_lt_one hden_pos]
    calc
      ((k + 1 : ℝ) ^ (k + 1)) < 2 * (2 * (k : ℝ)) ^ k := hgt
      _ = (k : ℝ) ^ k * (2 : ℝ) ^ (k + 1) := by rw [mul_pow]; ring
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left r)
  · exact div_nonneg (fussCatalanCoeff_pos (Nat.mul_pos (Nat.succ_pos m) hk1) hk1).le
      (by positivity)
  · have hbound := fussCatalanCoeff_mul_le_ratio_pow (Nat.succ_pos m) hk1
    have hpow2 : (2 : ℝ) ^ ((m + 1) * (k + 1)) = ((2 : ℝ) ^ (k + 1)) ^ (m + 1) := by
      rw [mul_comm, pow_mul]
    rw [hpow2]
    calc
      fussCatalanCoeff ((m + 1) * k) k / ((2 : ℝ) ^ (k + 1)) ^ (m + 1)
        ≤ (((k + 1 : ℝ) ^ (k + 1)) / ((k : ℝ) ^ k)) ^ (m + 1) /
            ((2 : ℝ) ^ (k + 1)) ^ (m + 1) := by gcongr
      _ = r ^ (m + 1) := by
          dsimp [r]
          rw [div_pow, div_pow, mul_pow, div_div]
      _ = r * r ^ m := by ring

/-- Summability of Wolfram's binomial series defining `wolframEpsilon k` for $k \ge 2$. -/
theorem summable_wolframEpsilon_series {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun m : ℕ ↦
      (Nat.choose ((k + 1) * (m + 1) - 2) m : ℝ) /
        (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k + 1) * (m + 1)))) := by
  have hk1 : 1 ≤ k := by omega
  have hs := (summable_principalRoot_series hk).mul_left (k : ℝ)
  refine hs.congr fun m ↦ ?_
  rw [fussCatalanCoeff_mul_eq_choose (Nat.succ_pos m) hk1]
  simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.mul_comm (m + 1) (k + 1)]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk_ne]

private lemma fussCatalanCoeff_le_step {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    fussCatalanCoeff n k ≤ (k : ℝ) * fussCatalanCoeff (n + 1) k := by
  have hk1 : 1 ≤ k := by omega
  rw [fussCatalanCoeff_eq_prod hn hk1, fussCatalanCoeff_eq_prod (by omega : 1 ≤ n + 1) hk1]
  simp only [Nat.add_sub_cancel]
  have hfac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac, ← Nat.sub_add_cancel hn, Finset.prod_range_succ, Nat.sub_add_cancel hn]
  have hprod_le :
      ∏ j ∈ Finset.range (n - 1), ((n : ℝ) / (k : ℝ) + (j : ℝ)) ≤
        ∏ j ∈ Finset.range (n - 1), (((n + 1 : ℕ) : ℝ) / (k : ℝ) + (j : ℝ)) := by
    induction (n - 1) with
    | zero => simp
    | succ d ihd =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      refine mul_le_mul ihd ?_ (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
      gcongr
      omega
  have hk_ge : ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) * (((n + 1 : ℕ) : ℝ) / (k : ℝ) + ((n - 1 : ℕ) : ℝ)) := by
    have hk_pos : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hmul_k : (k : ℝ) * (((n + 1 : ℕ) : ℝ) / (k : ℝ) + ((n - 1 : ℕ) : ℝ)) =
        ((n + 1 : ℕ) : ℝ) + (k : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      rw [mul_add, mul_div_cancel₀ _ hk_ne]
    rw [hmul_k]
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) * ((n - 1 : ℕ) : ℝ) by positivity]
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [div_le_iff₀ hfac_pos, mul_div_assoc', div_mul_eq_mul_div,
    le_div_iff₀ (mul_pos hnp1_pos hfac_pos)]
  calc
    (∏ j ∈ Finset.range (n - 1), ((n : ℝ) / (k : ℝ) + (j : ℝ))) * (((n + 1 : ℕ) : ℝ) *
        (Nat.factorial n : ℝ))
      ≤ (∏ j ∈ Finset.range (n - 1), (((n + 1 : ℕ) : ℝ) / (k : ℝ) + (j : ℝ))) *
          (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ)) := by gcongr
    _ ≤ (∏ j ∈ Finset.range (n - 1), (((n + 1 : ℕ) : ℝ) / (k : ℝ) + (j : ℝ))) *
          (((k : ℝ) * (((n + 1 : ℕ) : ℝ) / (k : ℝ) + ((n - 1 : ℕ) : ℝ))) *
            (Nat.factorial n : ℝ)) := by gcongr
    _ = (k : ℝ) * ((∏ j ∈ Finset.range (n - 1), (((n + 1 : ℕ) : ℝ) / (k : ℝ) + (j : ℝ))) *
          (((n + 1 : ℕ) : ℝ) / (k : ℝ) + ((n - 1 : ℕ) : ℝ))) * (Nat.factorial n : ℝ) := by
        ring

private lemma fussCatalanCoeff_le_iterate {n d k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    fussCatalanCoeff n k ≤ (k : ℝ) ^ d * fussCatalanCoeff (n + d) k := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      fussCatalanCoeff n k ≤ (k : ℝ) ^ d * fussCatalanCoeff (n + d) k := ih
      _ ≤ (k : ℝ) ^ d * ((k : ℝ) * fussCatalanCoeff (n + d + 1) k) := by
          gcongr
          exact fussCatalanCoeff_le_step (by omega) hk
      _ = (k : ℝ) ^ (d + 1) * fussCatalanCoeff (n + (d + 1)) k := by
          rw [Nat.add_assoc, pow_succ']; ring

/-- Summability of the Fuss-Catalan series defining `secondaryRoot k j` for $k \ge 2$. -/
theorem summable_secondaryRoot_series {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    Summable (fun n : ℕ ↦
      (fussCatalanCoeff (n + 1) k : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) /
          (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ))) ^ (n + 1)) := by
  refine Summable.of_norm ?_
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnorm_base :
      ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) /
        (2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ))‖ =
          (2 : ℝ) ^ (-(((k : ℝ) + 1) / (k : ℝ))) := by
    rw [norm_div]
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ))‖ = 1 := by
      have harg : (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)) =
          ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hpow_norm : ‖(2 : ℂ) ^ (((k : ℂ) + 1) / (k : ℂ))‖ =
        (2 : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)) := by
      have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      have hexp : (((k : ℂ) + 1) / (k : ℂ)) = ((((k : ℝ) + 1) / (k : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [h2, hexp, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]
      simp
    rw [hexp_norm, hpow_norm, one_div, ← Real.rpow_neg zero_le_two]
  let ρ : ℝ := ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) *
    (2 : ℝ) ^ (-(((k : ℝ) + 1) / (k : ℝ)))
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hρ_lt_one : ρ < 1 := by
    have hρk : ρ ^ k = ((k + 1 : ℝ) ^ (k + 1)) / ((k : ℝ) ^ k * (2 : ℝ) ^ (k + 1)) := by
      dsimp [ρ]
      rw [mul_pow,
        ← Real.rpow_natCast (((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ))) k,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(((k : ℝ) + 1) / (k : ℝ)))) k,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul zero_le_two]
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have h1 : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := one_div_mul_cancel hk_ne
      have h2 : -(((k : ℝ) + 1) / (k : ℝ)) * (k : ℝ) = -(((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk_ne]
      rw [h1, h2, Real.rpow_one, Real.rpow_neg zero_le_two, Real.rpow_natCast]
      ring
    by_contra hge
    push Not at hge
    have hpow_ge : (1 : ℝ) ≤ ρ ^ k := one_le_pow₀ hge
    rw [hρk] at hpow_ge
    have hgt := two_mul_two_mul_pow_gt_succ_pow hk
    have hden_pos : 0 < (k : ℝ) ^ k * (2 : ℝ) ^ (k + 1) := by positivity
    rw [le_div_iff₀ hden_pos] at hpow_ge
    have : (k : ℝ) ^ k * (2 : ℝ) ^ (k + 1) = 2 * (2 * (k : ℝ)) ^ k := by rw [mul_pow]; ring
    linarith
  let C : ℝ := (k : ℝ) ^ k * ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hρ_nonneg hρ_lt_one).mul_left (C * ρ))
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (fussCatalanCoeff_pos (Nat.succ_pos n) hk1).le,
    norm_pow, hnorm_base]
  let m : ℕ := n / k + 1
  have hle_mk : n + 1 ≤ m * k := by
    have : n < (n / k + 1) * k := Nat.mul_comm k (n / k + 1) ▸ Nat.lt_mul_div_succ n hk1
    dsimp [m]; omega
  have hdiff_le : m * k - (n + 1) ≤ k := by
    have hdiv_le : (n / k) * k ≤ n := Nat.div_mul_le_self n k
    have hmul_eq : m * k = (n / k) * k + k := by
      dsimp [m]; ring
    omega
  have hbn_le : fussCatalanCoeff (n + 1) k ≤
      C * (((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ))) ^ (n + 1) := by
    have hstep := fussCatalanCoeff_le_iterate (n := n + 1) (d := m * k - (n + 1))
      (Nat.succ_pos n) hk
    rw [Nat.add_sub_of_le hle_mk] at hstep
    have hmk_bound := fussCatalanCoeff_mul_le_ratio_pow (Nat.succ_pos (n / k)) hk1
    have hpow_k_le : (k : ℝ) ^ (m * k - (n + 1)) ≤ (k : ℝ) ^ k :=
      pow_le_pow_right₀ (by exact_mod_cast hk1) hdiff_le
    have hratio_ge : (1 : ℝ) ≤ (k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k := by
      rw [le_div_iff₀ (by positivity), one_mul]
      calc
        (k : ℝ) ^ k ≤ (k : ℝ) ^ (k + 1) :=
          pow_le_pow_right₀ (by exact_mod_cast hk1) (Nat.le_succ k)
        _ ≤ (k + 1 : ℝ) ^ (k + 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) (k + 1)
    have hm_le : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (k : ℝ) + 1 := by
      have : (n / k) * k ≤ n := Nat.div_mul_le_self n k
      have hcast : (((n / k) * k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
      rw [div_add_one hk_pos.ne', le_div_iff₀ hk_pos]
      dsimp [m]; push_cast at hcast ⊢; linarith
    have hrpow_le :
        ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) ^ m ≤
          ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) *
            (((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ))) ^ (n + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast _ (n + 1),
        ← Real.rpow_mul (by positivity), ← Real.rpow_one_add' (by positivity) (by positivity)]
      refine Real.rpow_le_rpow_of_exponent_le hratio_ge ?_
      linarith [show (1 : ℝ) / (k : ℝ) * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) / (k : ℝ) by ring]
    have hfc_nonneg : 0 ≤ fussCatalanCoeff (m * k) k :=
      (fussCatalanCoeff_pos (Nat.mul_pos (Nat.succ_pos (n / k)) hk1) hk1).le
    calc
      fussCatalanCoeff (n + 1) k
        ≤ (k : ℝ) ^ (m * k - (n + 1)) * fussCatalanCoeff (m * k) k := hstep
      _ ≤ (k : ℝ) ^ k * ((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) ^ m := by
          gcongr
      _ ≤ (k : ℝ) ^ k * (((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) *
            (((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ))) ^ (n + 1)) := by
          gcongr
      _ = C * (((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ))) ^ (n + 1) := by
          dsimp [C]; ring
  calc
    fussCatalanCoeff (n + 1) k * ((2 : ℝ) ^ (-(((k : ℝ) + 1) / (k : ℝ)))) ^ (n + 1)
      ≤ C * (((k + 1 : ℝ) ^ (k + 1) / (k : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ))) ^ (n + 1) *
          ((2 : ℝ) ^ (-(((k : ℝ) + 1) / (k : ℝ)))) ^ (n + 1) := by gcongr
    _ = C * ρ ^ (n + 1) := by dsimp [ρ]; rw [mul_pow]; ring
    _ = C * ρ * ρ ^ n := by ring

end GrowthBounds

/-! ### 2. Formal power series Lagrange inversion for $(1 - Y)^{-\alpha}$ -/

section FormalLagrange

/-- Formal power series $(1 - X)^{-\alpha} \in \mathbb{Q}⟦X⟧$ for $\alpha \in \mathbb{Q}$. -/
@[expose] noncomputable def invOneSubSeries (α : ℚ) : PowerSeries ℚ :=
  PowerSeries.rescale (-1 : ℚ) (PowerSeries.binomialSeries ℚ (-α))

/-- Unfolding lemma for `invOneSubSeries`. -/
theorem invOneSubSeries_def (α : ℚ) :
    invOneSubSeries α = PowerSeries.rescale (-1 : ℚ) (PowerSeries.binomialSeries ℚ (-α)) := rfl

/-- Identity $(1 - X)^0 = 1$ in $\mathbb{Q}⟦X⟧$. -/
theorem invOneSubSeries_zero : invOneSubSeries 0 = 1 := by
  simp [invOneSubSeries_def]

/-- Multiplicative law $(1 - X)^{-(\alpha + \beta)} = (1 - X)^{-\alpha} (1 - X)^{-\beta}$. -/
theorem invOneSubSeries_add (α β : ℚ) :
    invOneSubSeries (α + β) = invOneSubSeries α * invOneSubSeries β := by
  have hneg : -(α + β) = -α + -β := by ring
  rw [invOneSubSeries_def, invOneSubSeries_def, invOneSubSeries_def, hneg,
    PowerSeries.binomialSeries_add, map_mul]

/-- Power law $((1 - X)^{-\alpha})^n = (1 - X)^{-n\alpha}$. -/
theorem invOneSubSeries_pow (α : ℚ) (n : ℕ) :
    (invOneSubSeries α) ^ n = invOneSubSeries ((n : ℚ) * α) := by
  induction n with
  | zero => simp [invOneSubSeries_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← invOneSubSeries_add]
    congr 1; push_cast; ring

/-- Identity $(1 - X)^{-(-1)} = 1 - X$. -/
theorem invOneSubSeries_neg_one : invOneSubSeries (-1) = 1 - PowerSeries.X := by
  have h1 : invOneSubSeries (-1) =
      PowerSeries.rescale (-1 : ℚ) (PowerSeries.binomialSeries ℚ ((1 : ℕ) : ℚ)) := by
    simp [invOneSubSeries_def]
  rw [h1, PowerSeries.binomialSeries_nat 1, pow_one, map_add, map_one, PowerSeries.rescale_X]
  simp [sub_eq_add_neg]

/-- Coefficient formula $[X^m] (1 - X)^{-\alpha} = \frac{1}{m!} \prod_{j=0}^{m-1} (\alpha + j)$. -/
theorem coeff_invOneSubSeries (α : ℚ) (m : ℕ) :
    PowerSeries.coeff m (invOneSubSeries α) =
      (∏ j ∈ Finset.range m, (α + (j : ℚ))) / (Nat.factorial m : ℚ) := by
  rw [invOneSubSeries_def, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff,
    smul_eq_mul, mul_one, Ring.choose_eq_smul, smul_eq_mul]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C,
      Finset.prod_range_succ, Nat.factorial_succ]
    simp only [pow_one, pow_zero, zsmul_eq_mul, mul_one, Int.cast_natCast]
    push_cast
    have hnum :
        (-1 : ℚ) ^ (m + 1) * (((m + 1 : ℚ) * (Nat.factorial m : ℚ))⁻¹ *
            ((descPochhammer ℤ m).smeval (-α) * (-α - (m : ℚ)))) =
          ((-1 : ℚ) ^ m * ((Nat.factorial m : ℚ)⁻¹ * (descPochhammer ℤ m).smeval (-α))) *
            ((α + (m : ℚ)) / ((m : ℚ) + 1)) := by
      rw [pow_succ, mul_inv]
      ring
    rw [hnum, ih]
    field_simp

/-- Constant term of `invOneSubSeries α` is `1`. -/
theorem constantCoeff_invOneSubSeries (α : ℚ) :
    PowerSeries.constantCoeff (invOneSubSeries α) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_invOneSubSeries]
  simp

/-- The constant term of `invOneSubSeries α` is a unit in `ℚ`. -/
theorem isUnit_constantCoeff_invOneSubSeries (α : ℚ) :
    IsUnit (PowerSeries.constantCoeff (invOneSubSeries α)) :=
  (constantCoeff_invOneSubSeries α).symm ▸ isUnit_one

/-- Identification of the Lagrange inversion coefficients of $(1 - Y)^{-1/k}$ with the
Fuss-Catalan coefficients $b_n$ for $n, k \ge 1$. -/
theorem coeff_lagrangeSeries_invOneSub_eq_fussCatalan {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((PowerSeries.coeff n
        (PowerSeries.lagrangeSeries (invOneSubSeries (1 / (k : ℚ)))
          (isUnit_constantCoeff_invOneSubSeries _)) : ℚ) : ℝ) = fussCatalanCoeff n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [PowerSeries.coeff_succ_lagrangeSeries, Algebra.algebraMap_self, RingHom.id_apply,
    invOneSubSeries_pow, coeff_invOneSubSeries, fussCatalanCoeff_eq_prod hn hk]
  have hfac : (Nat.factorial (m + 1) : ℝ) = (Nat.factorial m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
  push_cast
  rw [hfac]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hf_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_eq :
      (∏ j ∈ Finset.range m, (((m : ℝ) + 1) * (1 / (k : ℝ)) + (j : ℝ))) =
        ∏ j ∈ Finset.range m, (((m : ℝ) + 1) / (k : ℝ) + (j : ℝ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hprod_eq]
  push_cast
  field_simp [hk_ne, hm_ne, hf_ne]

private lemma invOneSubSeries_subst_pow_mul {α : ℚ} {a b : ℕ}
    (hα : (a : ℚ) * α + (b : ℚ) * (-1) = 0) {Z : PowerSeries ℚ}
    (hZ : PowerSeries.HasSubst Z) :
    (invOneSubSeries α).subst Z ^ a * (1 - Z) ^ b = 1 := by
  have h1 : (1 : PowerSeries ℚ) = PowerSeries.C 1 := rfl
  have h1_subst : (1 : PowerSeries ℚ).subst Z = 1 := by
    rw [h1, PowerSeries.subst_C]
    rfl
  have h1sub : (1 - Z) ^ b = (invOneSubSeries (-1)).subst Z ^ b := by
    rw [invOneSubSeries_neg_one, PowerSeries.subst_sub hZ, h1_subst, PowerSeries.subst_X hZ]
  rw [h1sub, ← PowerSeries.subst_pow hZ, ← PowerSeries.subst_pow hZ,
    ← PowerSeries.subst_mul hZ, invOneSubSeries_pow, invOneSubSeries_pow,
    ← invOneSubSeries_add, hα, invOneSubSeries_zero, h1_subst]

/-- Formal power series polynomial relation $Z(X) (1 - Z(X))^k = X$ for
$Z = \mathrm{lagrangeSeries}((1 - Y)^{-k})$. -/
theorem lagrangeSeries_invOneSub_nat_poly (k : ℕ) :
    PowerSeries.lagrangeSeries (invOneSubSeries (k : ℚ))
          (isUnit_constantCoeff_invOneSubSeries _) *
        (1 - PowerSeries.lagrangeSeries (invOneSubSeries (k : ℚ))
          (isUnit_constantCoeff_invOneSubSeries _)) ^ k =
      PowerSeries.X := by
  let Z := PowerSeries.lagrangeSeries (invOneSubSeries (k : ℚ))
    (isUnit_constantCoeff_invOneSubSeries _)
  have hZ : Z = PowerSeries.X * (invOneSubSeries (k : ℚ)).subst Z :=
    PowerSeries.lagrangeSeries_eq_X_mul_subst _ _
  have hmul : (invOneSubSeries (k : ℚ)).subst Z * (1 - Z) ^ k = 1 := by
    simpa using invOneSubSeries_subst_pow_mul (a := 1) (b := k) (by ring)
      (PowerSeries.hasSubst_lagrangeSeries _ _)
  calc
    Z * (1 - Z) ^ k = (PowerSeries.X * (invOneSubSeries (k : ℚ)).subst Z) * (1 - Z) ^ k :=
      congrArg (· * (1 - Z) ^ k) hZ
    _ = PowerSeries.X * ((invOneSubSeries (k : ℚ)).subst Z * (1 - Z) ^ k) := by ring
    _ = PowerSeries.X := by rw [hmul, mul_one]

/-- Formal power series polynomial relation $Z(X)^k (1 - Z(X)) = X^k$ for
$Z = \mathrm{lagrangeSeries}((1 - Y)^{-1/k})$ and $k \ge 1$. -/
theorem lagrangeSeries_invOneSub_div_poly {k : ℕ} (hk : 1 ≤ k) :
    (PowerSeries.lagrangeSeries (invOneSubSeries (1 / (k : ℚ)))
          (isUnit_constantCoeff_invOneSubSeries _)) ^ k *
        (1 - PowerSeries.lagrangeSeries (invOneSubSeries (1 / (k : ℚ)))
          (isUnit_constantCoeff_invOneSubSeries _)) =
      PowerSeries.X ^ k := by
  let Z := PowerSeries.lagrangeSeries (invOneSubSeries (1 / (k : ℚ)))
    (isUnit_constantCoeff_invOneSubSeries _)
  have hZ : Z = PowerSeries.X * (invOneSubSeries (1 / (k : ℚ))).subst Z :=
    PowerSeries.lagrangeSeries_eq_X_mul_subst _ _
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (invOneSubSeries (1 / (k : ℚ))).subst Z ^ k * (1 - Z) = 1 := by
    simpa using invOneSubSeries_subst_pow_mul (a := k) (b := 1) (by field_simp [hk_ne]; ring)
      (PowerSeries.hasSubst_lagrangeSeries _ _)
  calc
    Z ^ k * (1 - Z) =
        (PowerSeries.X * (invOneSubSeries (1 / (k : ℚ))).subst Z) ^ k * (1 - Z) :=
      congrArg (fun u ↦ u ^ k * (1 - Z)) hZ
    _ = PowerSeries.X ^ k * ((invOneSubSeries (1 / (k : ℚ))).subst Z ^ k * (1 - Z)) := by
      rw [mul_pow]; ring
    _ = PowerSeries.X ^ k := by rw [hmul, mul_one]

end FormalLagrange

/-! ### 3. Canonical Fuss-Catalan generating series bridges -/

section CanonicalFussCatalan

/-- Bridge between `fussCatalanCoeff (m * k) k` and the canonical natural-number Fuss-Catalan
sequence `Nat.fussCatalan k m` (`PaperLib.Combinatorics.NoncrossingPartition.BoxedConvolution`)
for $m \ge 1$ and $k \ge 1$. -/
theorem fussCatalanCoeff_mul_eq_fussCatalan {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    fussCatalanCoeff (m * k) k =
      (((k * m + 1 : ℕ) : ℝ) * (Nat.fussCatalan k m : ℝ)) /
        (((k + 1) * ((k + 1) * m - 1) : ℕ) : ℝ) := by
  rw [fussCatalanCoeff_mul_eq_choose hm hk]
  have hfc : (k * m + 1) * Nat.fussCatalan k m = ((k + 1) * m).choose m :=
    Nat.mul_fussCatalan_eq_choose k m
  have hN_ge : 2 ≤ (k + 1) * m := by nlinarith
  have h1 : ((k + 1) * m) * ((k + 1) * m - 1).choose (m - 1) =
      ((k + 1) * m).choose m * m := by
    have h := Nat.add_one_mul_choose_eq ((k + 1) * m - 1) (m - 1)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hm] at h
  have h2 : ((k + 1) * m - 2).choose (m - 1) * ((k + 1) * m - 1) =
      ((k + 1) * m - 1).choose (m - 1) * (m * k) := by
    have h := Nat.choose_mul_succ_eq ((k + 1) * m - 2) (m - 1)
    have hsub1 : (k + 1) * m - 2 + 1 = (k + 1) * m - 1 := by omega
    have hsub2 : (k + 1) * m - 1 - (m - 1) = m * k := by
      calc
        (k + 1) * m - 1 - (m - 1) = m * k + m - (1 + (m - 1)) := by
          rw [Nat.sub_sub]
          congr 1
          ring
        _ = m * k + m - m := by rw [Nat.add_sub_of_le hm]
        _ = m * k := Nat.add_sub_cancel _ _
    rwa [hsub1, hsub2] at h
  have hnat :
      ((k + 1) * ((k + 1) * m - 1)) * ((k + 1) * m - 2).choose (m - 1) =
        (m * k) * ((k + 1) * m).choose m := by
    refine Nat.eq_of_mul_eq_mul_right hm ?_
    calc
      ((k + 1) * ((k + 1) * m - 1)) * ((k + 1) * m - 2).choose (m - 1) * m
        = ((k + 1) * m) * (((k + 1) * m - 2).choose (m - 1) * ((k + 1) * m - 1)) := by ring
      _ = ((k + 1) * m) * (((k + 1) * m - 1).choose (m - 1) * (m * k)) := by rw [h2]
      _ = (((k + 1) * m) * ((k + 1) * m - 1).choose (m - 1)) * (m * k) := by ring
      _ = (((k + 1) * m).choose m * m) * (m * k) := by rw [h1]
      _ = (m * k) * ((k + 1) * m).choose m * m := by ring
  rw [← hfc] at hnat
  have hcast :
      (Nat.choose ((k + 1) * m - 2) (m - 1) : ℝ) *
          (((k + 1) * ((k + 1) * m - 1) : ℕ) : ℝ) =
        (((k * m + 1 : ℕ) : ℝ) * (Nat.fussCatalan k m : ℝ)) * ((m * k : ℕ) : ℝ) := by
    have hnat' :
        ((k + 1) * m - 2).choose (m - 1) * ((k + 1) * ((k + 1) * m - 1)) =
          ((k * m + 1) * Nat.fussCatalan k m) * (m * k) := by
      linarith
    exact_mod_cast hnat'
  have hmk_ne : ((m * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hm hk).ne'
  have hden_ne : (((k + 1) * ((k + 1) * m - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'
  rw [div_eq_div_iff hmk_ne hden_ne]
  exact hcast

/-- Exact formal power series identity
$\mathrm{lagrangeSeries}((1 - Y)^{-k}) = X \cdot F_k(X)^k$ relating `invOneSubSeries (k : ℚ)` to
the canonical Fuss-Catalan generating series `PowerSeries.fussCatalanSeries k`. -/
theorem lagrangeSeries_invOneSub_nat_eq_X_mul_fussCatalanSeries (k : ℕ) :
    PowerSeries.lagrangeSeries (invOneSubSeries (k : ℚ))
        (isUnit_constantCoeff_invOneSubSeries _) =
      PowerSeries.X * (PowerSeries.fussCatalanSeries k : ℚ⟦X⟧) ^ k := by
  let F : ℚ⟦X⟧ := PowerSeries.fussCatalanSeries k
  let T : ℚ⟦X⟧ := PowerSeries.X * F ^ k
  have hT0 : PowerSeries.constantCoeff T = 0 := by simp [T]
  have hF : F = 1 + PowerSeries.X * F ^ (k + 1) :=
    PowerSeries.fussCatalanSeries_eq_one_add_X_mul_pow k
  have hFT : F * (1 - T) = 1 := by
    calc
      F * (1 - T) = F - F * T := mul_sub F 1 T |>.trans (by rw [mul_one])
      _ = F - PowerSeries.X * F ^ (k + 1) := by
        dsimp [T]
        rw [← mul_assoc, mul_comm F PowerSeries.X, mul_assoc, ← pow_succ']
      _ = 1 := sub_eq_of_eq_add hF
  have hmul : (invOneSubSeries (k : ℚ)).subst T * (1 - T) ^ k = 1 := by
    simpa using invOneSubSeries_subst_pow_mul (a := 1) (b := k) (by ring)
      (.of_constantCoeff_zero' hT0)
  have hsubst : (invOneSubSeries (k : ℚ)).subst T = F ^ k := by
    calc
      (invOneSubSeries (k : ℚ)).subst T =
          (invOneSubSeries (k : ℚ)).subst T * (F * (1 - T)) ^ k := by
        rw [hFT, one_pow, mul_one]
      _ = ((invOneSubSeries (k : ℚ)).subst T * (1 - T) ^ k) * F ^ k := by
        rw [mul_pow]; ring
      _ = F ^ k := by rw [hmul, one_mul]
  have hT_eq : T = PowerSeries.X * (invOneSubSeries (k : ℚ)).subst T := by
    rw [hsubst]
  exact ((PowerSeries.eq_lagrangeSeries_iff (invOneSubSeries (k : ℚ))
    (isUnit_constantCoeff_invOneSubSeries _)).mpr ⟨hT0, hT_eq⟩).symm

/-- Coefficient identity $[X^m] F_k(X)^k = k \, b_{(m+1)k}$ for the $k$-th power of the
canonical Fuss-Catalan generating series `PowerSeries.fussCatalanSeries k` ($k \ge 1$). -/
theorem coeff_fussCatalanSeries_pow_k_eq (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ((PowerSeries.coeff m ((PowerSeries.fussCatalanSeries k : ℚ⟦X⟧) ^ k) : ℚ) : ℝ) =
      (k : ℝ) * fussCatalanCoeff ((m + 1) * k) k := by
  have hrl := PowerSeries.mul_coeff_pow_eq_mul_choose_of_eq_one_add_X_mul_pow
    (by omega : 1 ≤ k + 1) (PowerSeries.fussCatalanSeries_eq_one_add_X_mul_pow k) m k
  have hidx : (k + 1) * m + k = (k + 1) * (m + 1) - 1 := by
    zify [show 1 ≤ (k + 1) * (m + 1) by nlinarith]
    ring
  rw [hidx] at hrl
  have hbinom := Nat.choose_mul_succ_eq ((k + 1) * (m + 1) - 2) m
  have hsub1 : (k + 1) * (m + 1) - 2 + 1 = (k + 1) * (m + 1) - 1 := by
    have : 2 ≤ (k + 1) * (m + 1) := by nlinarith
    omega
  have hsub2 : (k + 1) * (m + 1) - 1 - m = (m + 1) * k := by
    have hm_le : m ≤ (k + 1) * (m + 1) - 1 := by nlinarith
    zify [hm_le, show 1 ≤ (k + 1) * (m + 1) by nlinarith]
    ring
  rw [hsub1, hsub2] at hbinom
  have hcast1 :
      (((k + 1) * (m + 1) - 1 : ℕ) : ℝ) *
          ((PowerSeries.coeff m ((PowerSeries.fussCatalanSeries k : ℚ⟦X⟧) ^ k) : ℚ) : ℝ) =
        (k : ℝ) * (Nat.choose ((k + 1) * (m + 1) - 1) m : ℝ) := by
    exact_mod_cast hrl
  have hcast2 :
      (Nat.choose ((k + 1) * (m + 1) - 2) m : ℝ) * (((k + 1) * (m + 1) - 1 : ℕ) : ℝ) =
        (Nat.choose ((k + 1) * (m + 1) - 1) m : ℝ) * (((m + 1) * k : ℕ) : ℝ) := by
    exact_mod_cast hbinom
  rw [fussCatalanCoeff_mul_eq_choose (Nat.succ_pos m) hk]
  have hden_ne : (((k + 1) * (m + 1) - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 2 ≤ (k + 1) * (m + 1) := by nlinarith
    exact Nat.cast_ne_zero.mpr (by omega)
  have hmk_ne : (((m + 1) * k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.succ_pos m) hk).ne'
  rw [mul_comm, ← eq_div_iff hden_ne] at hcast1
  rw [hcast1]
  have hchoose_eq :
      (Nat.choose ((k + 1) * (m + 1) - 1) m : ℝ) =
        (Nat.choose ((k + 1) * (m + 1) - 2) m : ℝ) * (((k + 1) * (m + 1) - 1 : ℕ) : ℝ) /
          (((m + 1) * k : ℕ) : ℝ) :=
    (eq_div_iff hmk_ne).mpr hcast2.symm
  rw [hchoose_eq]
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  field_simp [hden_ne, hmk_ne]

/-- Identification of the Lagrange inversion coefficients of $(1 - Y)^{-k}$ with $k \, b_{mk}$
for $m, k \ge 1$. -/
theorem coeff_lagrangeSeries_invOneSub_nat_eq_mul_fussCatalan {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ((PowerSeries.coeff m
        (PowerSeries.lagrangeSeries (invOneSubSeries (k : ℚ))
          (isUnit_constantCoeff_invOneSubSeries _)) : ℚ) : ℝ) =
      (k : ℝ) * fussCatalanCoeff (m * k) k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [lagrangeSeries_invOneSub_nat_eq_X_mul_fussCatalanSeries, PowerSeries.coeff_succ_X_mul]
  exact coeff_fussCatalanSeries_pow_k_eq r hk

/-- Representation of Mane's principal root `principalRoot k` via the $k$-th power of the
canonical Fuss-Catalan generating series `PowerSeries.fussCatalanSeries k` for $k \ge 1$. -/
theorem principalRoot_eq_two_sub_tsum_fussCatalanSeries {k : ℕ} (hk : 1 ≤ k) :
    principalRoot k =
      2 - 2 * ∑' m : ℕ,
        ((PowerSeries.coeff m ((PowerSeries.fussCatalanSeries k : ℚ⟦X⟧) ^ k) : ℚ) : ℝ) /
          (2 : ℝ) ^ ((m + 1) * (k + 1)) := by
  rw [principalRoot_def]
  have hterm :
      (fun m : ℕ ↦
        ((PowerSeries.coeff m ((PowerSeries.fussCatalanSeries k : ℚ⟦X⟧) ^ k) : ℚ) : ℝ) /
          (2 : ℝ) ^ ((m + 1) * (k + 1))) =
        fun m : ℕ ↦ (k : ℝ) *
          (fussCatalanCoeff ((m + 1) * k) k / (2 : ℝ) ^ ((m + 1) * (k + 1))) := by
    ext m
    rw [coeff_fussCatalanSeries_pow_k_eq m hk, mul_div_assoc]
  rw [hterm, tsum_mul_left]
  ring

/-- Representation of Wolfram's series `wolframEpsilon k` via the $k$-th power of the canonical
Fuss-Catalan generating series `PowerSeries.fussCatalanSeries k` for $k \ge 1$. -/
theorem wolframEpsilon_eq_tsum_fussCatalanSeries {k : ℕ} (hk : 1 ≤ k) :
    wolframEpsilon k =
      ∑' m : ℕ,
        ((PowerSeries.coeff m ((PowerSeries.fussCatalanSeries k : ℚ⟦X⟧) ^ k) : ℚ) : ℝ) /
          (2 : ℝ) ^ ((k + 1) * (m + 1)) := by
  rw [wolframEpsilon_def]
  congr 1
  ext m
  have h1 := coeff_fussCatalanSeries_pow_k_eq m hk
  have h2 := fussCatalanCoeff_mul_eq_choose (Nat.succ_pos m) hk
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h2
  rw [h1, h2]
  push_cast
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk_ne, hm_ne]

end CanonicalFussCatalan

end Papers.arxiv_2410_07922
