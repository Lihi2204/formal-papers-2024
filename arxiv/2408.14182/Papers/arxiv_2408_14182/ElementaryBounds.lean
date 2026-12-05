module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Grunwald, Grzegorz Serafin, "Explicit
   bounds for Bell numbers and their ratios", arXiv:2408.14182,
   https://arxiv.org/abs/2408.14182, DOI: https://doi.org/10.1016/j.jmaa.2025.129527. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Bell

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Papers.arxiv_2408_14182.DobinskiCert
import Papers.arxiv_2408_14182.ExplicitBounds
import Papers.arxiv_2408_14182.LambertWCert
import Papers.arxiv_2408_14182.Preliminaries

/-!
# Explicit Elementary Bounds and Root Asymptotics for Bell Numbers

This module formalizes Proposition 4.7 and Remark 4.8 from Section 4 of
`arXiv:2408.14182`:

* Two-sided elementary bounds:
  $\left(\frac{1}{e} \frac{n}{\ln n}\right)^n \le B_n \le
   \left(\frac{3}{4} \frac{n}{\ln n}\right)^n$
  for all $n \ge 2$.
* Refined elementary upper bound:
  $B_n \le \left(\frac{1}{e} \frac{n}{\ln n} \left(1 + \frac{3 \ln \ln n}{\ln n}\right)\right)^n$
  for all $n \ge 6$.
* Remark 4.8 optimality consequences: for every $c > 1 / e$, eventually
  $B_n \le \left(c \frac{n}{\ln n}\right)^n$, and
  $\lim_{n \to \infty} \frac{B_n^{1 / n}}{\frac{1}{e} \frac{n}{\ln n}} = 1$.

## Main declarations

* `pow_div_exp_mul_log_le_bell`: elementary lower bound
  $\left(\frac{1}{e} \frac{n}{\ln n}\right)^n \le B_n$ for all $n \ge 2$.
* `bell_le_pow_three_quarters_mul_div_log`: elementary upper bound
  $B_n \le \left(\frac{3}{4} \frac{n}{\ln n}\right)^n$ for all $n \ge 2$.
* `bell_elementary_bounds`: combined two-sided elementary bounds for all
  $n \ge 2$.
* `bell_le_pow_div_exp_mul_log_mul_one_add`: refined iterated-logarithm upper bound for all $n
  \ge 6$.
* `eventually_bell_le_pow_mul_div_log`, `tendsto_bell_rpow_inv_div_elementary`: Remark 4.8
  eventual upper bound for every constant $c > 1 / e$ and $n$-th root asymptotic limit.

## Source correspondence

* `Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`):
  - Introduction equation (lines 202–203) and `\label{prop:ele}`,
    `\label{eq:expl2}` (Proposition 4.7, lines 822–886): `pow_div_exp_mul_log_le_bell`,
    `bell_le_pow_three_quarters_mul_div_log`, `bell_elementary_bounds`,
    `bell_le_pow_div_exp_mul_log_mul_one_add`.
  - Remark 4.8 (lines 888–894): `eventually_bell_le_pow_mul_div_log`,
    `tendsto_bell_rpow_inv_div_elementary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14182

open Filter Real Set
open scoped Topology

/-! ### Exact representation of $E_n^*$ relative to $\left(\frac{n}{e \ln n}\right)^n$ -/

private lemma bellAsympEStar_eq_pow_mul_exp {n : ℕ} (hn : 2 ≤ n) :
    let w := Real.lambertW (n : ℝ)
    bellAsympEStar n =
      ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) ^ n *
        Real.exp ((n : ℝ) * (1 / w + Real.log (1 + Real.log w / w) -
          1 / (n : ℝ) - Real.log (1 + w) / (2 * (n : ℝ)))) := by
  dsimp only
  set w : ℝ := Real.lambertW (n : ℝ)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hw_pos : 0 < w := Real.lambertW_pos hn_pos
  have h1w_pos : 0 < 1 + w := by linarith
  have hw_add_log : w + Real.log w = Real.log (n : ℝ) := Real.lambertW_add_log_eq_log hn_pos
  have hexp_w : Real.exp w = (n : ℝ) / w := exp_lambertW_eq_div hn_pos
  have h1_log_w : 1 + Real.log w / w = Real.log (n : ℝ) / w := by
    rw [← hw_add_log]
    field_simp [hw_pos.ne']
  have hlog_ratio : Real.log (1 + Real.log w / w) = Real.log (Real.log (n : ℝ)) - Real.log w := by
    rw [h1_log_w, Real.log_div hlog_pos.ne' hw_pos.ne']
  have hbase_pos : 0 < (n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)) := by positivity
  have hpow_eq : ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) ^ n =
      Real.exp ((n : ℝ) * (Real.log (n : ℝ) - 1 - Real.log (Real.log (n : ℝ)))) := by
    have hlog_base : Real.log ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) =
        Real.log (n : ℝ) - 1 - Real.log (Real.log (n : ℝ)) := by
      rw [Real.log_div hn_pos.ne' (by positivity),
        Real.log_mul (Real.exp_ne_zero 1) hlog_pos.ne', Real.log_exp]
      ring
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, hlog_base, mul_comm]
  have hsqrt_eq : Real.sqrt (1 + w) = Real.exp (Real.log (1 + w) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1w_pos]
    congr 1
    ring
  rw [bellAsympEStar_def]
  change Real.exp (Real.exp w + (n : ℝ) * w - ((n : ℝ) + 1)) / Real.sqrt (1 + w) = _
  rw [hsqrt_eq, ← Real.exp_sub, hpow_eq, ← Real.exp_add, hexp_w, hlog_ratio]
  congr 1
  have hlogw : Real.log w = Real.log (n : ℝ) - w := by linarith
  rw [hlogw]
  field_simp [hn_pos.ne', hw_pos.ne']
  ring

private lemma bellAsympEStar_le_pow_mul_exp_one_div {n : ℕ} (hn : 2 ≤ n) :
    let w := Real.lambertW (n : ℝ)
    bellAsympEStar n ≤
      ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)) *
        Real.exp (1 / w) * (1 + Real.log w / w)) ^ n := by
  dsimp only
  set w : ℝ := Real.lambertW (n : ℝ)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt1
  have hw_pos : 0 < w := Real.lambertW_pos hn_pos
  have h1_log_w_pos : 0 < 1 + Real.log w / w := by
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hw_add_log : w + Real.log w = Real.log (n : ℝ) := Real.lambertW_add_log_eq_log hn_pos
    have h1 : 1 + Real.log w / w = Real.log (n : ℝ) / w := by
      rw [← hw_add_log]
      field_simp [hw_pos.ne']
    rw [h1]
    positivity
  have hdrop : (n : ℝ) * (1 / w + Real.log (1 + Real.log w / w) -
        1 / (n : ℝ) - Real.log (1 + w) / (2 * (n : ℝ))) ≤
      (n : ℝ) * (1 / w + Real.log (1 + Real.log w / w)) := by
    refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
    have hlog1w : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
    have hdiv_nn : 0 ≤ Real.log (1 + w) / (2 * (n : ℝ)) := by positivity
    have hinv_nn : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hexp_pow : Real.exp ((n : ℝ) * (1 / w + Real.log (1 + Real.log w / w))) =
      (Real.exp (1 / w) * (1 + Real.log w / w)) ^ n := by
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log h1_log_w_pos]
  rw [bellAsympEStar_eq_pow_mul_exp hn]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdrop) (by positivity)).trans_eq ?_
  rw [hexp_pow, ← mul_pow, ← mul_assoc]

/-! ### Elementary lower bound for $n \ge 2$ -/

private lemma log_div_self_le_inv_exp {x : ℝ} (hx : 0 < x) :
    Real.log x / x ≤ 1 / Real.exp 1 := by
  have h1 : Real.log (x / Real.exp 1) ≤ x / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_ne_zero 1), Real.log_exp] at h1
  have h2 : Real.log x ≤ x / Real.exp 1 := by linarith
  rw [div_le_div_iff₀ hx (Real.exp_pos 1)]
  have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
  rw [div_mul_cancel₀ _ (Real.exp_ne_zero 1)] at hmul
  linarith

private lemma sq_log_div_self_le_four_div_sq_exp {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ^ 2 / y ≤ 4 / Real.exp 1 ^ 2 := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt y := Real.one_le_sqrt.mpr hy
  have hlog_sqrt_nn : 0 ≤ Real.log (Real.sqrt y) := Real.log_nonneg hsqrt_ge1
  have h1 : Real.log (Real.sqrt y) / Real.sqrt y ≤ 1 / Real.exp 1 :=
    log_div_self_le_inv_exp hsqrt_pos
  have hsq : (Real.log (Real.sqrt y) / Real.sqrt y) ^ 2 ≤ (1 / Real.exp 1) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hlog_sqrt_nn hsqrt_pos.le) h1 2
  have hlog_eq : Real.log y = 2 * Real.log (Real.sqrt y) := by
    conv_lhs => rw [← Real.sq_sqrt hy_pos.le, Real.log_pow]
    push_cast
    rfl
  rw [div_pow, Real.sq_sqrt hy_pos.le, one_div_pow] at hsq
  rw [hlog_eq, show (2 * Real.log (Real.sqrt y)) ^ 2 / y =
      4 * (Real.log (Real.sqrt y) ^ 2 / y) by ring,
    show (4 : ℝ) / Real.exp 1 ^ 2 = 4 * (1 / Real.exp 1 ^ 2) by ring]
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

private lemma exp_neg_two_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hlow := Real.sum_le_exp_of_nonneg (x := 2 * x) (by linarith) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hlow
  norm_num at hlow
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have hpoly : 1 ≤ (1 - x) * (1 + 2 * x + (2 * x) ^ 2 / 2) := by
      nlinarith [sq_nonneg x]
    exact hpoly.trans (mul_le_mul_of_nonneg_left hlow (by linarith))
  have hexp_neg : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
    rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  rw [hexp_neg]
  exact (inv_le_iff_one_le_mul₀ (Real.exp_pos (2 * x))).mpr (by linarith)

/-- Elementary lower bound on the Bell numbers: for every $n \ge 2$,
$$\left(\frac{1}{e} \frac{n}{\ln n}\right)^n \le B_n.$$ -/
theorem pow_div_exp_mul_log_le_bell {n : ℕ} (hn : 2 ≤ n) :
    (1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ))) ^ n ≤ (Nat.bell n : ℝ) := by
  by_cases hn2 : n = 2
  · subst hn2
    have hb2 : Nat.bell 2 = 2 := by
      simp [bell_succ_eq_sum_range, Finset.sum_range_succ]
    rw [hb2]
    push_cast
    have he_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hl2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hprod_gt : (1.88 : ℝ) < Real.exp 1 * Real.log 2 := by nlinarith
    have hrew : (1 / Real.exp 1 * (2 / Real.log 2)) ^ 2 =
        4 / (Real.exp 1 * Real.log 2) ^ 2 := by
      field_simp [Real.exp_ne_zero 1, (by linarith : Real.log 2 ≠ 0)]
      norm_num
    rw [hrew, div_le_iff₀ (by positivity)]
    nlinarith
  · have hn3 : 3 ≤ n := by omega
    have hn_cast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have he_lt : Real.exp 1 < 2.71829 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he_gt : 2.71828 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hn_ge_e : Real.exp 1 ≤ (n : ℝ) := by linarith
    set w : ℝ := Real.lambertW (n : ℝ)
    have hw_ge1 : 1 ≤ w := by
      rw [Real.le_lambertW_iff (by linarith [Real.exp_pos (-1)]) (by norm_num)]
      linarith
    have hw_pos : 0 < w := by linarith
    have hw_le_log : w ≤ Real.log (n : ℝ) := Real.lambertW_le_log hn_ge_e
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hn_ge_e
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hEStar_ge :
        ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) ^ n *
          Real.exp ((n : ℝ) * (1 / w - 1 / (n : ℝ) - w / (2 * (n : ℝ)))) ≤
        bellAsympEStar n := by
      rw [bellAsympEStar_eq_pow_mul_exp hn]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
      have hlogw_nn : 0 ≤ Real.log w := Real.log_nonneg hw_ge1
      have h1 : 0 ≤ Real.log (1 + Real.log w / w) :=
        Real.log_nonneg (by linarith [div_nonneg hlogw_nn hw_pos.le])
      have h2 : Real.log (1 + w) ≤ w := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + w)]
      have h3 : Real.log (1 + w) / (2 * (n : ℝ)) ≤ w / (2 * (n : ℝ)) :=
        div_le_div_of_nonneg_right h2 (by positivity)
      linarith
    set x : ℝ := 1 / 5 * (Real.log (n : ℝ) / (n : ℝ))
    have hx0 : 0 ≤ x := by positivity
    have hx_half : x ≤ 1 / 2 := by
      dsimp [x]
      have h1 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hn_pos])
      linarith
    have hfac_ge : Real.exp (-2 * x) ≤ 1 - x := exp_neg_two_le_one_sub hx0 hx_half
    have hB_ge_EStar := (bell_bounds_bellAsympEStar hn).1
    have hcomb_exp :
        ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) ^ n *
          Real.exp ((n : ℝ) * (1 / w - 1 / (n : ℝ) - w / (2 * (n : ℝ)) -
            2 / 5 * (Real.log (n : ℝ) / (n : ℝ) ^ 2))) ≤
        (Nat.bell n : ℝ) := by
      have hexp_split :
          Real.exp ((n : ℝ) * (1 / w - 1 / (n : ℝ) - w / (2 * (n : ℝ)) -
              2 / 5 * (Real.log (n : ℝ) / (n : ℝ) ^ 2))) =
            Real.exp (-2 * x) *
              Real.exp ((n : ℝ) * (1 / w - 1 / (n : ℝ) - w / (2 * (n : ℝ)))) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [x]
        field_simp [hn_pos.ne']
        ring
      calc
        ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) ^ n *
            Real.exp ((n : ℝ) * (1 / w - 1 / (n : ℝ) - w / (2 * (n : ℝ)) -
              2 / 5 * (Real.log (n : ℝ) / (n : ℝ) ^ 2)))
            = Real.exp (-2 * x) *
                (((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) ^ n *
                  Real.exp ((n : ℝ) * (1 / w - 1 / (n : ℝ) - w / (2 * (n : ℝ))))) := by
          rw [hexp_split]
          ring
        _ ≤ (1 - x) * bellAsympEStar n :=
          mul_le_mul hfac_ge hEStar_ge (by positivity) (by linarith)
        _ ≤ (Nat.bell n : ℝ) := hB_ge_EStar
    have harg_nonneg :
        0 ≤ 1 / w - 1 / (n : ℝ) - w / (2 * (n : ℝ)) -
          2 / 5 * (Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
      have hrew : 1 / w - 1 / (n : ℝ) - w / (2 * (n : ℝ)) -
            2 / 5 * (Real.log (n : ℝ) / (n : ℝ) ^ 2) =
          (1 - w / (n : ℝ) - w ^ 2 / (2 * (n : ℝ)) -
            2 / 5 * (w * Real.log (n : ℝ) / (n : ℝ) ^ 2)) / w := by
        field_simp [hw_pos.ne', hn_pos.ne']
      rw [hrew]
      refine div_nonneg ?_ hw_pos.le
      have ht1 : w / (n : ℝ) ≤ 1 / Real.exp 1 :=
        (div_le_div_of_nonneg_right hw_le_log hn_pos.le).trans (log_div_self_le_inv_exp hn_pos)
      have ht2 : w ^ 2 / (2 * (n : ℝ)) ≤ 2 / Real.exp 1 ^ 2 := by
        have hsq_le : w ^ 2 ≤ Real.log (n : ℝ) ^ 2 := pow_le_pow_left₀ hw_pos.le hw_le_log 2
        calc
          w ^ 2 / (2 * (n : ℝ)) ≤ Real.log (n : ℝ) ^ 2 / (2 * (n : ℝ)) :=
            div_le_div_of_nonneg_right hsq_le (by positivity)
          _ = (1 / 2 : ℝ) * (Real.log (n : ℝ) ^ 2 / (n : ℝ)) := by ring
          _ ≤ (1 / 2 : ℝ) * (4 / Real.exp 1 ^ 2) :=
            mul_le_mul_of_nonneg_left
              (sq_log_div_self_le_four_div_sq_exp (by linarith)) (by norm_num)
          _ = 2 / Real.exp 1 ^ 2 := by ring
      have ht3 : 2 / 5 * (w * Real.log (n : ℝ) / (n : ℝ) ^ 2) ≤ 2 / (5 * Real.exp 1 ^ 2) := by
        have hmul_w : w * Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤ (Real.log (n : ℝ) / (n : ℝ)) ^ 2 := by
          rw [div_pow]
          exact div_le_div_of_nonneg_right
            (by nlinarith : w * Real.log (n : ℝ) ≤ Real.log (n : ℝ) ^ 2) (by positivity)
        have hsq_e : (Real.log (n : ℝ) / (n : ℝ)) ^ 2 ≤ (1 / Real.exp 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (log_div_self_le_inv_exp hn_pos) 2
        rw [one_div_pow] at hsq_e
        calc
          2 / 5 * (w * Real.log (n : ℝ) / (n : ℝ) ^ 2) ≤ 2 / 5 * (1 / Real.exp 1 ^ 2) :=
            mul_le_mul_of_nonneg_left (hmul_w.trans hsq_e) (by norm_num)
          _ = 2 / (5 * Real.exp 1 ^ 2) := by ring
      have hpos_rem : 0 ≤ 1 - 1 / Real.exp 1 - 2 / Real.exp 1 ^ 2 - 2 / (5 * Real.exp 1 ^ 2) := by
        have hcomb : 1 - 1 / Real.exp 1 - 2 / Real.exp 1 ^ 2 - 2 / (5 * Real.exp 1 ^ 2) =
            (5 * Real.exp 1 ^ 2 - 5 * Real.exp 1 - 12) / (5 * Real.exp 1 ^ 2) := by
          field_simp [Real.exp_ne_zero 1]
          ring
        rw [hcomb]
        exact div_nonneg (by nlinarith) (by positivity)
      linarith
    have hexp_ge1 : 1 ≤ Real.exp ((n : ℝ) * (1 / w - 1 / (n : ℝ) - w / (2 * (n : ℝ)) -
        2 / 5 * (Real.log (n : ℝ) / (n : ℝ) ^ 2))) :=
      Real.one_le_exp (mul_nonneg hn_pos.le harg_nonneg)
    have hbase_eq : 1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ)) =
        (n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)) := by ring
    rw [hbase_eq]
    calc
      ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) ^ n
          = ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) ^ n * 1 := (mul_one _).symm
      _ ≤ ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ))) ^ n *
            Real.exp ((n : ℝ) * (1 / w - 1 / (n : ℝ) - w / (2 * (n : ℝ)) -
              2 / 5 * (Real.log (n : ℝ) / (n : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
      _ ≤ (Nat.bell n : ℝ) := hcomb_exp

/-! ### Certified small-index upper bounds for $2 \le n \le 41$ -/

private def elemScale : ℕ := 100000

private lemma elemScale_def : elemScale = 100000 := rfl

private def elemLogHiTree : CertTree :=
  certTreeNode4
    (certTreeMk16 0 0 69317 109864 138632 160946 179178 194594
      207947 219725 230261 239792 248493 256497 263908 270808)
    (certTreeMk16 277261 283324 289040 294446 299576 304455 309107 313552
      317808 321890 325812 329586 333223 336732 340122 343401)
    (certTreeMk16 346576 349653 352639 355537 358354 361094 363761 366359
      368890 371360 0 0 0 0 0 0)
    (certTreeMk16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)

private def elemLogLogLoTree : CertTree :=
  certTreeNode4
    (certTreeMk16 0 0 0 0 0 0 58317 66570 73207 78717
      83401 87457 91021 94191 97040 99620)
    (certTreeMk16 101976 104139 106136 107989 109716 111332 112848 114276
      115624 116901 118112 119264 120361 121408 122410 123370)
    (certTreeMk16 124290 125174 126024 126843 127632 128394 129130 129841
      130530 131197 0 0 0 0 0 0)
    (certTreeMk16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)

private def elemLogHi (n : ℕ) : ℕ :=
  certTreeGet 6 elemLogHiTree 0 n

private def elemLogLogLo (n : ℕ) : ℕ :=
  certTreeGet 6 elemLogLogLoTree 0 n

private def checkElemAt (s es ls eLo6 eHi6 n bHi bDen u k l7 eLoU eDenU eHiK eDenK : ℕ) : Bool :=
  Nat.ble 1 u &&
    Nat.ble (u + 1) (256 * s) &&
    Nat.ble (n * eDenU) eLoU &&
    Nat.ble (bHi * es * fastPow16 (4 * u) n) (bDen * eLo6 * fastPow16 (3 * n * s) n) &&
    cond (Nat.ble 6 n)
      (Nat.ble 1 k &&
        Nat.ble (k + 1) (256 * s) &&
        Nat.ble (ls * eHiK) (l7 * eDenK) &&
        Nat.ble (bHi * es * fastPow16 (eHi6 * u * u) n)
          (bDen * eLo6 * fastPow16 (es * s * n * (u + 3 * k)) n))
      true

private lemma checkElemAt_def (s es ls eLo6 eHi6 n bHi bDen u k l7 eLoU eDenU eHiK eDenK : ℕ) :
    checkElemAt s es ls eLo6 eHi6 n bHi bDen u k l7 eLoU eDenU eHiK eDenK =
      (Nat.ble 1 u &&
        Nat.ble (u + 1) (256 * s) &&
        Nat.ble (n * eDenU) eLoU &&
        Nat.ble (bHi * es * fastPow16 (4 * u) n) (bDen * eLo6 * fastPow16 (3 * n * s) n) &&
        cond (Nat.ble 6 n)
          (Nat.ble 1 k &&
            Nat.ble (k + 1) (256 * s) &&
            Nat.ble (ls * eHiK) (l7 * eDenK) &&
            Nat.ble (bHi * es * fastPow16 (eHi6 * u * u) n)
              (bDen * eLo6 * fastPow16 (es * s * n * (u + 3 * k)) n))
          true) := rfl

private def checkElemGen
    (s es ls eLo6 eHi6 : ℕ)
    (fDob : ℕ → ℕ × ℕ × ℕ)
    (fU fK fL7 : ℕ → ℕ)
    (fExp : ℕ → ℕ → ℕ × ℕ × ℕ)
    (n : ℕ) : Bool :=
  cond (Nat.ble 2 n && Nat.ble n 41)
    (Prod.casesOn (fDob n) fun _ restB ↦
      Prod.casesOn restB fun bHi bDen ↦
        forceNat (fU n) fun u ↦
          forceNat (fK n) fun k ↦
            forceNat (fL7 n) fun l7 ↦
              Prod.casesOn (fExp u s) fun eLoU restU ↦
                Prod.casesOn restU fun _ eDenU ↦
                  Prod.casesOn (fExp k s) fun _ restK ↦
                    Prod.casesOn restK fun eHiK eDenK ↦
                      checkElemAt s es ls eLo6 eHi6 n bHi bDen u k l7 eLoU eDenU eHiK eDenK)
    true

private abbrev checkElemEntry : ℕ → Bool :=
  checkElemGen elemScale 1000000 logNatScale 2718281 2718282
    dobBounds elemLogHi elemLogLogLo logNatLo expRatBounds

private def checkElem_cert : PLift (allTree 6 checkElemEntry 0 = true) := ⟨rfl⟩

private lemma checkElemAt_true
    {s es ls eLo6 eHi6 n bLo bHi bDen u k l7 eLoU eHiU eDenU eLoK eHiK eDenK : ℕ}
    (hn1 : 2 ≤ n) (hn2 : n ≤ 41)
    (hs : elemScale = s) (hes : 1000000 = es) (hls : logNatScale = ls)
    (heLo6 : 2718281 = eLo6) (heHi6 : 2718282 = eHi6)
    (hdob : dobBounds n = (bLo, bHi, bDen))
    (hu : elemLogHi n = u) (hk : elemLogLogLo n = k) (hl7 : logNatLo n = l7)
    (hexU : expRatBounds u s = (eLoU, eHiU, eDenU))
    (hexK : expRatBounds k s = (eLoK, eHiK, eDenK)) :
    checkElemAt s es ls eLo6 eHi6 n bHi bDen u k l7 eLoU eDenU eHiK eDenK = true := by
  have hchk : checkElemEntry n = true := by
    simpa using (allTree_eq_true_iff 6 checkElemEntry 0).mp checkElem_cert.down n (by omega)
  change checkElemGen elemScale 1000000 logNatScale 2718281 2718282
    dobBounds elemLogHi elemLogLogLo logNatLo expRatBounds n = true at hchk
  have hcond : (Nat.ble 2 n && Nat.ble n 41) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
    exact ⟨hn1, hn2⟩
  rw [hs, hes, hls, heLo6, heHi6] at hchk
  generalize hfDob : dobBounds = fDob at hchk hdob
  generalize hfU : elemLogHi = fU at hchk hu
  generalize hfK : elemLogLogLo = fK at hchk hk
  generalize hfL7 : logNatLo = fL7 at hchk hl7
  generalize hfExp : expRatBounds = fExp at hchk hexU hexK
  delta checkElemGen at hchk
  rw [hcond, Bool.cond_true, hdob, hu, hk, hl7] at hchk
  dsimp only [Prod.casesOn] at hchk
  simp only [forceNat_eq] at hchk
  rw [hexU, hexK] at hchk
  dsimp only [Prod.casesOn] at hchk
  exact hchk

private lemma bell_elementary_upper_finite {n : ℕ} (hn1 : 2 ≤ n) (hn2 : n ≤ 41) :
    (Nat.bell n : ℝ) ≤ (3 / 4 * ((n : ℝ) / Real.log (n : ℝ))) ^ n ∧
      (6 ≤ n → (Nat.bell n : ℝ) ≤
        (1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ)) *
          (1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) ^ n) := by
  obtain ⟨hbDen_pos, _, _, hb_hi⟩ := dobBounds_spec (n := n) (by omega) (by omega)
  rcases hdob : dobBounds n with ⟨bLo, bHi, bDen⟩
  generalize hs : elemScale = s
  generalize hes : (1000000 : ℕ) = es
  generalize hls : logNatScale = ls
  generalize heLo6 : (2718281 : ℕ) = eLo6
  generalize heHi6 : (2718282 : ℕ) = eHi6
  generalize hu : elemLogHi n = u
  generalize hk : elemLogLogLo n = k
  generalize hl7 : logNatLo n = l7
  rcases hexU : expRatBounds u s with ⟨eLoU, eHiU, eDenU⟩
  rcases hexK : expRatBounds k s with ⟨eLoK, eHiK, eDenK⟩
  have hchk := checkElemAt_true hn1 hn2 hs hes hls heLo6 heHi6 hdob hu hk hl7 hexU hexK
  rw [checkElemAt_def] at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
  obtain ⟨⟨⟨⟨hu_pos, hu_top⟩, hn_le_eLoU⟩, hpow1⟩, hcond6⟩ := hchk
  rw [fastPow16_eq (4 * u) (by omega), fastPow16_eq (3 * n * s) (by omega)] at hpow1
  rw [hdob] at hbDen_pos hb_hi
  dsimp only at hbDen_pos hb_hi
  have hs_pos_nat : 1 ≤ s := by rw [← hs, elemScale_def]; norm_num
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_pos_r : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_pos
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  obtain ⟨heDenU_pos, _, hexpU_lo, _⟩ := expRatBounds_spec hs_pos_nat (num := u) (by omega)
  rw [hexU] at heDenU_pos hexpU_lo
  dsimp only at heDenU_pos hexpU_lo
  have hlog_le_u : Real.log (n : ℝ) ≤ (u : ℝ) / (s : ℝ) := by
    rw [Real.log_le_iff_le_exp hn_pos]
    refine le_trans ?_ hexpU_lo
    rw [le_div_iff₀ (Nat.cast_pos.mpr heDenU_pos)]
    exact_mod_cast hn_le_eLoU
  have he1_gt : (eLo6 : ℝ) / (es : ℝ) ≤ Real.exp 1 := by
    rw [← heLo6, ← hes]
    push_cast
    exact (lt_trans (by norm_num) Real.exp_one_gt_d9).le
  have he1_lt : Real.exp 1 ≤ (eHi6 : ℝ) / (es : ℝ) := by
    rw [← heHi6, ← hes]
    push_cast
    exact (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  have hes_pos : (0 : ℝ) < (es : ℝ) := by rw [← hes]; norm_num
  have heLo6_pos : (0 : ℝ) < (eLo6 : ℝ) := by rw [← heLo6]; norm_num
  have heHi6_pos : (0 : ℝ) < (eHi6 : ℝ) := by rw [← heHi6]; norm_num
  have hb_ub : (Nat.bell n : ℝ) ≤ ((bHi : ℝ) * (es : ℝ)) / ((bDen : ℝ) * (eLo6 : ℝ)) := by
    have h1 : ((eLo6 : ℝ) / (es : ℝ)) * (Nat.bell n : ℝ) ≤ (bHi : ℝ) / (bDen : ℝ) :=
      (mul_le_mul_of_nonneg_right he1_gt (Nat.cast_nonneg _)).trans hb_hi
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hes_pos (Nat.cast_pos.mpr hbDen_pos)] at h1
    linarith
  refine ⟨?_, fun hn6 ↦ ?_⟩
  · have hbase1 : (3 * (n : ℝ) * (s : ℝ)) / (4 * (u : ℝ)) ≤
        3 / 4 * ((n : ℝ) / Real.log (n : ℝ)) := by
      have hrew : (3 * (n : ℝ) * (s : ℝ)) / (4 * (u : ℝ)) =
          3 / 4 * ((n : ℝ) / ((u : ℝ) / (s : ℝ))) := by
        field_simp [hs_pos.ne', hu_pos_r.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hn_pos.le hlog_pos hlog_le_u) (by norm_num)
    calc
      (Nat.bell n : ℝ) ≤ ((bHi : ℝ) * (es : ℝ)) / ((bDen : ℝ) * (eLo6 : ℝ)) := hb_ub
      _ ≤ ((3 * (n : ℝ) * (s : ℝ)) / (4 * (u : ℝ))) ^ n := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : ((bHi * es * (4 * u) ^ n : ℕ) : ℝ) ≤
            ((bDen * eLo6 * (3 * n * s) ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hpow1
        push_cast at hcast
        linarith
      _ ≤ (3 / 4 * ((n : ℝ) / Real.log (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) hbase1 n
  · have hc6 : Nat.ble 6 n = true := Nat.ble_eq.mpr hn6
    rw [hc6, Bool.cond_true] at hcond6
    simp only [Bool.and_eq_true, Nat.ble_eq] at hcond6
    obtain ⟨⟨⟨hk_pos, hk_top⟩, hl7_ge_eHiK⟩, hpow2⟩ := hcond6
    rw [fastPow16_eq (eHi6 * u * u) (by omega),
      fastPow16_eq (es * s * n * (u + 3 * k)) (by omega)] at hpow2
    obtain ⟨_, hlog_ge_l7⟩ := log_nat_ge_cert hn1 (by omega)
    rw [hl7, hls] at hlog_ge_l7
    obtain ⟨heDenK_pos, _, _, hexpK_hi⟩ := expRatBounds_spec hs_pos_nat (num := k) (by omega)
    rw [hexK] at heDenK_pos hexpK_hi
    dsimp only at heDenK_pos hexpK_hi
    have hls_pos : (0 : ℝ) < (ls : ℝ) := by rw [← hls, logNatScale_def]; norm_num
    have hloglog_ge_k : (k : ℝ) / (s : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
      rw [Real.le_log_iff_exp_le hlog_pos]
      refine hexpK_hi.trans (le_trans ?_ hlog_ge_l7)
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr heDenK_pos) hls_pos]
      have hcast : ((ls * eHiK : ℕ) : ℝ) ≤ ((l7 * eDenK : ℕ) : ℝ) := Nat.cast_le.mpr hl7_ge_eHiK
      push_cast at hcast
      linarith
    have hbase2 :
        ((es : ℝ) * (s : ℝ) * (n : ℝ) * ((u : ℝ) + 3 * (k : ℝ))) /
          ((eHi6 : ℝ) * (u : ℝ) * (u : ℝ)) ≤
        1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ)) *
          (1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
      have hrew :
          ((es : ℝ) * (s : ℝ) * (n : ℝ) * ((u : ℝ) + 3 * (k : ℝ))) /
              ((eHi6 : ℝ) * (u : ℝ) * (u : ℝ)) =
            (1 / ((eHi6 : ℝ) / (es : ℝ))) * ((n : ℝ) / ((u : ℝ) / (s : ℝ))) *
              (1 + 3 * ((k : ℝ) / (s : ℝ)) / ((u : ℝ) / (s : ℝ))) := by
        field_simp [hes_pos.ne', hs_pos.ne', heHi6_pos.ne', hu_pos_r.ne']
      rw [hrew]
      have hf1 : 1 / ((eHi6 : ℝ) / (es : ℝ)) ≤ 1 / Real.exp 1 :=
        one_div_le_one_div_of_le (Real.exp_pos 1) he1_lt
      have hf2 : (n : ℝ) / ((u : ℝ) / (s : ℝ)) ≤ (n : ℝ) / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_left hn_pos.le hlog_pos hlog_le_u
      have hf3 : 1 + 3 * ((k : ℝ) / (s : ℝ)) / ((u : ℝ) / (s : ℝ)) ≤
          1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
        have hdiv_kl : 3 * ((k : ℝ) / (s : ℝ)) / ((u : ℝ) / (s : ℝ)) ≤
            3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) :=
          div_le_div₀ (by linarith [show (0 : ℝ) ≤ (k : ℝ) / s by positivity])
            (by linarith) hlog_pos hlog_le_u
        linarith
      exact mul_le_mul (mul_le_mul hf1 hf2 (by positivity) (by positivity)) hf3
        (by positivity) (by positivity)
    calc
      (Nat.bell n : ℝ) ≤ ((bHi : ℝ) * (es : ℝ)) / ((bDen : ℝ) * (eLo6 : ℝ)) := hb_ub
      _ ≤ (((es : ℝ) * (s : ℝ) * (n : ℝ) * ((u : ℝ) + 3 * (k : ℝ))) /
            ((eHi6 : ℝ) * (u : ℝ) * (u : ℝ))) ^ n := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : ((bHi * es * (eHi6 * u * u) ^ n : ℕ) : ℝ) ≤
            ((bDen * eLo6 * (es * s * n * (u + 3 * k)) ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hpow2
        push_cast at hcast
        linarith
      _ ≤ (1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ)) *
            (1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) hbase2 n

/-! ### Analytical regime $n \ge 42$ ($W_0(n) \ge e$) and elementary upper bounds -/

private lemma exp_one_le_lambertW_of_forty_two_le {n : ℕ} (hn : 42 ≤ n) :
    Real.exp 1 ≤ Real.lambertW (n : ℝ) := by
  rw [Real.le_lambertW_iff (by linarith [Real.exp_pos (-1)]) (by linarith [Real.exp_pos 1])]
  have he_lt : Real.exp 1 < 2.718282 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_gt : 2.718281 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_rem : Real.exp (Real.exp 1 - 2) < 2.052 := by
    have h1 : Real.exp (Real.exp 1 - 2) ≤ Real.exp (0.7183 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    have hb := Real.exp_bound' (x := (0.7183 : ℝ)) (by norm_num) (by norm_num)
      (n := 5) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    linarith
  have hexp_prod : Real.exp 1 * Real.exp (Real.exp 1) =
      Real.exp 1 ^ 3 * Real.exp (Real.exp 1 - 2) := by
    have h1 : Real.exp 1 ^ 3 = Real.exp 1 * Real.exp 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      ring
    conv_rhs => rw [h1, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hpow3 : Real.exp 1 ^ 3 < (2.718282 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
  have hlt42 : Real.exp 1 * Real.exp (Real.exp 1) < 42 := by
    rw [hexp_prod]
    nlinarith [Real.exp_pos (Real.exp 1 - 2)]
  have hn_cast : (42 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Elementary upper bound on the Bell numbers: for every $n \ge 2$,
$$B_n \le \left(\frac{3}{4} \frac{n}{\ln n}\right)^n.$$ -/
theorem bell_le_pow_three_quarters_mul_div_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.bell n : ℝ) ≤ (3 / 4 * ((n : ℝ) / Real.log (n : ℝ))) ^ n := by
  by_cases hn_le : n ≤ 41
  · exact (bell_elementary_upper_finite hn hn_le).1
  · have hn42 : 42 ≤ n := by omega
    set w : ℝ := Real.lambertW (n : ℝ)
    have hw_ge_e : Real.exp 1 ≤ w := exp_one_le_lambertW_of_forty_two_le hn42
    have he_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hw_pos : 0 < w := (Real.exp_pos 1).trans_le hw_ge_e
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hinv_e_lt : 1 / Real.exp 1 ≤ (0.368 : ℝ) := by
      rw [div_le_iff₀ (Real.exp_pos 1)]
      linarith
    have hinv_w_le : 1 / w ≤ (0.368 : ℝ) :=
      (one_div_le_one_div_of_le (Real.exp_pos 1) hw_ge_e).trans hinv_e_lt
    have hexp_sub_le : Real.exp (1 / w - 1) ≤ (0.546 : ℝ) := by
      have h1 : Real.exp (1 / w - 1) ≤ Real.exp (-(0.632 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg] at h1
      have hlow := Real.sum_le_exp_of_nonneg (x := (0.632 : ℝ)) (by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hlow
      have hinv : (Real.exp (0.632 : ℝ))⁻¹ ≤ (0.546 : ℝ) :=
        (inv_anti₀ (by positivity) hlow).trans (by norm_num)
      exact h1.trans hinv
    have h1_log_w : 1 + Real.log w / w ≤ 1 + (0.368 : ℝ) := by
      linarith [(log_div_self_le_inv_exp hw_pos).trans hinv_e_lt]
    have hcoef_le : Real.exp (1 / w) / Real.exp 1 * (1 + Real.log w / w) ≤ 3 / 4 := by
      rw [← Real.exp_sub]
      have hlogw_nn : 0 ≤ Real.log w := Real.log_nonneg (by linarith)
      have hprod := mul_le_mul hexp_sub_le h1_log_w (by positivity) (by norm_num)
      linarith
    have hbase_le : (n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)) *
          Real.exp (1 / w) * (1 + Real.log w / w) ≤
        3 / 4 * ((n : ℝ) / Real.log (n : ℝ)) := by
      have hrew : (n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)) *
            Real.exp (1 / w) * (1 + Real.log w / w) =
          (Real.exp (1 / w) / Real.exp 1 * (1 + Real.log w / w)) *
            ((n : ℝ) / Real.log (n : ℝ)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hcoef_le (by positivity)
    calc
      (Nat.bell n : ℝ) ≤ bellAsympEStar n := (bell_bounds_bellAsympEStar hn).2
      _ ≤ ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)) *
            Real.exp (1 / w) * (1 + Real.log w / w)) ^ n :=
        bellAsympEStar_le_pow_mul_exp_one_div hn
      _ ≤ (3 / 4 * ((n : ℝ) / Real.log (n : ℝ))) ^ n :=
        pow_le_pow_left₀
          (by have : 0 ≤ Real.log w := Real.log_nonneg (by linarith); positivity) hbase_le n

/-- Combined two-sided elementary bounds on the Bell numbers: for every $n \ge 2$,
$$\left(\frac{1}{e} \frac{n}{\ln n}\right)^n \le B_n \le
  \left(\frac{3}{4} \frac{n}{\ln n}\right)^n.$$ -/
theorem bell_elementary_bounds {n : ℕ} (hn : 2 ≤ n) :
    (1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ))) ^ n ≤ (Nat.bell n : ℝ) ∧
      (Nat.bell n : ℝ) ≤ (3 / 4 * ((n : ℝ) / Real.log (n : ℝ))) ^ n :=
  ⟨pow_div_exp_mul_log_le_bell hn, bell_le_pow_three_quarters_mul_div_log hn⟩

/-- Refined elementary iterated-logarithm upper bound on the Bell numbers: for every $n \ge 6$,
$$B_n \le \left(\frac{1}{e} \frac{n}{\ln n}
  \left(1 + \frac{3 \ln \ln n}{\ln n}\right)\right)^n.$$ -/
theorem bell_le_pow_div_exp_mul_log_mul_one_add {n : ℕ} (hn : 6 ≤ n) :
    (Nat.bell n : ℝ) ≤
      (1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ)) *
        (1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) ^ n := by
  by_cases hn_le : n ≤ 41
  · exact (bell_elementary_upper_finite (by omega) hn_le).2 hn
  · have hn42 : 42 ≤ n := by omega
    set w : ℝ := Real.lambertW (n : ℝ)
    have hw_ge_e : Real.exp 1 ≤ w := exp_one_le_lambertW_of_forty_two_le hn42
    have he_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hw_pos : 0 < w := (Real.exp_pos 1).trans_le hw_ge_e
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hw_add_log : w + Real.log w = Real.log (n : ℝ) := Real.lambertW_add_log_eq_log hn_pos
    have hlogw_ge1 : 1 ≤ Real.log w := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hw_ge_e
    set s : ℝ := Real.log w - 1
    set t : ℝ := Real.log w / w
    have hs_nn : 0 ≤ s := by dsimp [s]; linarith
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_le : t ≤ (0.368 : ℝ) := by
      dsimp [t]
      refine (log_div_self_le_inv_exp hw_pos).trans ?_
      rw [div_le_iff₀ (Real.exp_pos 1)]
      linarith
    have hinv_w_le : 1 / w ≤ (0.368 : ℝ) := by
      refine (one_div_le_one_div_of_le (Real.exp_pos 1) hw_ge_e).trans ?_
      rw [div_le_iff₀ (Real.exp_pos 1)]
      linarith
    have hexp_le : Real.exp (1 / w) ≤ (1.45 : ℝ) := by
      have h1 : Real.exp (1 / w) ≤ Real.exp (0.368 : ℝ) := Real.exp_le_exp.mpr hinv_w_le
      have hb := Real.exp_bound' (x := (0.368 : ℝ)) (by norm_num) (by norm_num)
        (n := 4) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      linarith
    have hexp_sub_one_le : w * (Real.exp (1 / w) - 1) ≤ (1.25 : ℝ) := by
      have hb := Real.exp_bound' (x := 1 / w) (by positivity) (by linarith) (n := 3) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      have h1 : Real.exp (1 / w) - 1 ≤ 1 / w + (1 / w) ^ 2 / 2 + (2 / 9 : ℝ) * (1 / w) ^ 3 := by
        norm_num [Nat.succ_eq_add_one] at hb ⊢
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hw_pos.le
      have hsimp : w * (1 / w + (1 / w) ^ 2 / 2 + (2 / 9 : ℝ) * (1 / w) ^ 3) =
          1 + (1 / 2 : ℝ) * (1 / w) + (2 / 9 : ℝ) * (1 / w) ^ 2 := by
        field_simp [hw_pos.ne']
      rw [hsimp] at hmul
      have hinv_sq : (1 / w) ^ 2 ≤ (0.368 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv_w_le 2
      linarith
    have hloglog_ge : 1 + s + (0.72 : ℝ) * t ≤ Real.log (Real.log (n : ℝ)) := by
      have hlogn_eq : Real.log (n : ℝ) = w * (1 + t) := by
        dsimp [t]
        rw [← hw_add_log]
        field_simp [hw_pos.ne']
      have hlog1t : (0.72 : ℝ) * t ≤ Real.log (1 + t) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + t)
        have h2 : 1 - (1 + t)⁻¹ = t / (1 + t) := by
          field_simp [(by linarith : 1 + t ≠ 0)]
          ring
        rw [h2] at h1
        have h3 : (0.72 : ℝ) * t ≤ t / (1 + t) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith
        exact h3.trans h1
      rw [hlogn_eq, Real.log_mul hw_pos.ne' (by linarith)]
      dsimp [s]
      linarith
    have hcore : Real.exp (1 / w) * (1 + t) ≤
        1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
      suffices hmul_log : (Real.exp (1 / w) * (1 + t) - 1) * Real.log (n : ℝ) ≤
          3 * Real.log (Real.log (n : ℝ)) by
        have hdiv := (le_div_iff₀ hlog_pos).mpr hmul_log
        linarith
      have hlhs_eq : (Real.exp (1 / w) * (1 + t) - 1) * Real.log (n : ℝ) =
          (w * (Real.exp (1 / w) - 1) + Real.exp (1 / w) * (1 + s)) * (1 + t) := by
        rw [← hw_add_log]
        dsimp [s, t]
        field_simp [hw_pos.ne']
        ring
      rw [hlhs_eq]
      have hlhs_le : (w * (Real.exp (1 / w) - 1) + Real.exp (1 / w) * (1 + s)) * (1 + t) ≤
          (1.25 + 1.45 * (1 + s)) * (1 + t) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        nlinarith
      have hlin : (1.25 + 1.45 * (1 + s)) * (1 + t) ≤ 3 * (1 + s + (0.72 : ℝ) * t) := by
        nlinarith
      exact hlhs_le.trans (hlin.trans (by linarith))
    have hbase_le : (n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)) *
          Real.exp (1 / w) * (1 + Real.log w / w) ≤
        1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ)) *
          (1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
      have hrew : (n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)) *
            Real.exp (1 / w) * (1 + Real.log w / w) =
          (1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ))) * (Real.exp (1 / w) * (1 + t)) := by
        dsimp [t]
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hcore (by positivity)
    calc
      (Nat.bell n : ℝ) ≤ bellAsympEStar n := (bell_bounds_bellAsympEStar (by omega)).2
      _ ≤ ((n : ℝ) / (Real.exp 1 * Real.log (n : ℝ)) *
            Real.exp (1 / w) * (1 + Real.log w / w)) ^ n :=
        bellAsympEStar_le_pow_mul_exp_one_div (by omega)
      _ ≤ (1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ)) *
            (1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) hbase_le n

/-! ### Eventual constant optimality and $n$-th root asymptotics -/

private lemma tendsto_log_log_div_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have hbase := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp := hbase.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa [Function.comp_def] using hcomp

/-- For every constant $c > 1 / e$, eventually $B_n \le \left(c \frac{n}{\ln n}\right)^n$. -/
theorem eventually_bell_le_pow_mul_div_log {c : ℝ} (hc : 1 / Real.exp 1 < c) :
    ∀ᶠ n : ℕ in atTop, (Nat.bell n : ℝ) ≤ (c * ((n : ℝ) / Real.log (n : ℝ))) ^ n := by
  have hlim : Tendsto (fun n : ℕ ↦ 1 / Real.exp 1 *
      (1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop
      (𝓝 (1 / Real.exp 1 * (1 + 3 * 0))) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_log_log_div_log_atTop.const_mul 3)).const_mul (1 / Real.exp 1)).congr
      (fun n ↦ by ring)
  simp only [mul_zero, add_zero, mul_one] at hlim
  have hev_lt : ∀ᶠ n : ℕ in atTop,
      1 / Real.exp 1 * (1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) < c :=
    hlim.eventually (gt_mem_nhds hc)
  filter_upwards [eventually_ge_atTop 6, hev_lt] with n hn6 hlt
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := by
    have he_lt6 : Real.exp 1 ≤ (n : ℝ) :=
      (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 6)).le.trans
        (by exact_mod_cast hn6)
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) he_lt6
    exact Real.log_nonneg hlog_ge1
  refine (bell_le_pow_div_exp_mul_log_mul_one_add hn6).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ n
  have hrew : 1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ)) *
        (1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) =
      (1 / Real.exp 1 * (1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) *
        ((n : ℝ) / Real.log (n : ℝ)) := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hlt.le (by positivity)

/-- Root asymptotic equivalence of the Bell numbers:
$$\lim_{n \to \infty} \frac{B_n^{1 / n}}{\frac{1}{e} \frac{n}{\ln n}} = 1.$$ -/
theorem tendsto_bell_rpow_inv_div_elementary :
    Tendsto (fun n : ℕ ↦ ((Nat.bell n : ℝ) ^ (1 / (n : ℝ))) /
      (1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ)))) atTop (𝓝 1) := by
  have hupper : Tendsto (fun n : ℕ ↦ 1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 (1 + 3 * 0)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_log_log_div_log_atTop.const_mul 3)).congr (fun n ↦ by ring)
  simp only [mul_zero, add_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 6] with n hn6
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    set b : ℝ := 1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ))
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hlow := pow_div_exp_mul_log_le_bell (n := n) (by omega)
    have hrpow := Real.rpow_le_rpow (pow_nonneg hb_pos.le n) hlow (by positivity : 0 ≤ 1 / (n : ℝ))
    have hb_rpow : (b ^ n) ^ (1 / (n : ℝ)) = b := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le, mul_one_div_cancel hn_pos.ne',
        Real.rpow_one]
    rw [hb_rpow] at hrpow
    exact (one_le_div hb_pos).mpr hrpow
  · filter_upwards [eventually_ge_atTop 6] with n hn6
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := by
      have he_lt6 : Real.exp 1 ≤ (n : ℝ) :=
        (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 6)).le.trans
          (by exact_mod_cast hn6)
      exact Real.log_nonneg
        (by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he_lt6)
    set b : ℝ := 1 / Real.exp 1 * ((n : ℝ) / Real.log (n : ℝ))
    set f : ℝ := 1 + 3 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
    have hb_pos : 0 < b := by dsimp [b]; positivity
    have hf_pos : 0 < f := by dsimp [f]; positivity
    have hhi := bell_le_pow_div_exp_mul_log_mul_one_add hn6
    have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hhi (by positivity : 0 ≤ 1 / (n : ℝ))
    have hbf_rpow : ((b * f) ^ n) ^ (1 / (n : ℝ)) = b * f := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hb_pos hf_pos).le,
        mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    rw [hbf_rpow] at hrpow
    rw [div_le_iff₀ hb_pos]
    linarith

end Papers.arxiv_2408_14182
