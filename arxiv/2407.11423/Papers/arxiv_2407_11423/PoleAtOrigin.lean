module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Virginia X. He, Matt P. Wand, "The Grouped
   Horseshoe distribution and its statistical properties", arXiv:2407.11423,
   https://arxiv.org/abs/2407.11423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11423.Density

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pole at the Origin for the Grouped Horseshoe Density

This module formalizes Section 3.1, Result 2, and
Section 7 of Virginia X. He and Matt P. Wand,
*The Grouped Horseshoe distribution and its statistical properties* (`arXiv:2407.11423`).

## Main declarations

- `Papers.arxiv_2407_11423.expIntegralReal_one_gt_half_log_one_add_inv` and
  `Papers.arxiv_2407_11423.groupedHorseshoePDFReal_one_gt_log_one`: explicit logarithmic lower
  bounds on $E_1(u)$ and $\mathfrak{p}_{\mathrm{HS}, 1}(x)$ for all $x \ne 0$.
- `Papers.arxiv_2407_11423.groupedHorseshoePDFReal_one_gt_log_four_near_zero`: the Carvalho et
  al. (2010) Theorem 1 lower bound
  $\mathfrak{p}_{\mathrm{HS}, 1}(x) > \frac{1}{2\sqrt{2\pi^3}}\log(1 + 4/x^2)$ on a punctured
  neighborhood of $0$.
- `Papers.arxiv_2407_11423.tendsto_groupedHorseshoePDFReal_one_nhdsNE_zero`: divergence
  $\lim_{x \to 0, x \ne 0} \mathfrak{p}_{\mathrm{HS}, 1}(x) = +\infty$ in dimension $d = 1$.
- `Papers.arxiv_2407_11423.continuousOn_expIntegralReal_Ici` and
  `Papers.arxiv_2407_11423.tendsto_groupedHorseshoePDFReal_nhdsNE_zero_of_two_le`: continuity
  of $E_\nu$ on $[0, \infty)$ for $\nu > 1$ and divergence
  $\lim_{\mathbf{x} \to \mathbf{0}, \mathbf{x} \ne \mathbf{0}}
  \mathfrak{p}_{\mathrm{HS}, d}(\mathbf{x}) = +\infty$ for all $d \ge 2$.
- `tendsto_groupedHorseshoePDFReal_nhdsNE_zero`: **Result 2**, establishing the pole at the
  origin for every dimension $d \ge 1$.

## Source correspondence

- `ghspapPreSplit.tex`:
  - Section 3.1, Result 2:
    `tendsto_groupedHorseshoePDFReal_nhdsNE_zero`.
  - Section 7:
    - The $d = 1$ case: `expIntegralReal_one_gt_half_log_one_add_inv`,
      `groupedHorseshoePDFReal_one_gt_log_one`,
      `groupedHorseshoePDFReal_one_gt_log_four_near_zero`,
      `tendsto_groupedHorseshoePDFReal_one_nhdsNE_zero`.
    - The $d \ge 2$ case: `continuousOn_expIntegralReal_Ici`,
      `tendsto_expIntegralReal_norm_sq_div_two_nhds_zero`,
      `tendsto_groupedHorseshoePDFReal_nhdsNE_zero_of_two_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2407_11423

/-! ### Univariate ($d = 1$) Logarithmic Lower Bounds and Pole at the Origin -/

private lemma expIntegralReal_one_ge_exp_neg_mul_log {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    Real.exp (-u) * Real.exp (-c) * Real.log (1 + c / u) ≤ expIntegralReal 1 u := by
  have hc_div_pos : 0 < c / u := div_pos hc hu
  have h1_le : (1 : ℝ) ≤ 1 + c / u := by linarith
  have h1_lt : (1 : ℝ) < 1 + c / u := by linarith
  have h1_pos : (0 : ℝ) < 1 + c / u := zero_lt_one.trans h1_lt
  have hsub : Ioc (1 : ℝ) (1 + c / u) ⊆ Ioi (1 : ℝ) := fun t ht ↦ ht.1
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) / t ^ (1 : ℝ)) (Ioi (1 : ℝ)) :=
    integrableOn_expIntegralReal_Ioi 1 hu
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) / t ^ (1 : ℝ))
      (Ioc (1 : ℝ) (1 + c / u)) :=
    hint_Ioi.mono_set hsub
  have hint_low : IntegrableOn (fun t : ℝ ↦ Real.exp (-u) * Real.exp (-c) * t⁻¹)
      (Ioc (1 : ℝ) (1 + c / u)) := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 1 (1 + c / u) :=
      intervalIntegral.intervalIntegrable_inv
        (fun t ht ↦ by
          rw [uIcc_of_le h1_le] at ht
          have ht1 : 1 ≤ t := ht.1
          linarith)
        continuous_id.continuousOn
    exact h1.1.const_mul (Real.exp (-u) * Real.exp (-c))
  have hpt : ∀ t ∈ Ioc (1 : ℝ) (1 + c / u),
      Real.exp (-u) * Real.exp (-c) * t⁻¹ ≤ Real.exp (-u * t) / t ^ (1 : ℝ) := by
    intro t ht
    have ht1 : 1 < t := ht.1
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have htle : t ≤ 1 + c / u := ht.2
    have hut : u * t ≤ u + c := by
      calc
        u * t ≤ u * (1 + c / u) := mul_le_mul_of_nonneg_left htle hu.le
        _ = u + c := by field_simp
    have hexp_le : Real.exp (-u) * Real.exp (-c) ≤ Real.exp (-u * t) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [rpow_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hexp_le (inv_nonneg.mpr ht0.le)
  have hmono : ∫ t in Ioc (1 : ℝ) (1 + c / u), Real.exp (-u) * Real.exp (-c) * t⁻¹ ≤
      ∫ t in Ioc (1 : ℝ) (1 + c / u), Real.exp (-u * t) / t ^ (1 : ℝ) :=
    setIntegral_mono_on hint_low hint_Ioc measurableSet_Ioc hpt
  have hset_mono : ∫ t in Ioc (1 : ℝ) (1 + c / u), Real.exp (-u * t) / t ^ (1 : ℝ) ≤
      expIntegralReal 1 u := by
    rw [expIntegralReal_def]
    refine setIntegral_mono_set hint_Ioi ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    positivity
  have heval : ∫ t in Ioc (1 : ℝ) (1 + c / u), Real.exp (-u) * Real.exp (-c) * t⁻¹ =
      Real.exp (-u) * Real.exp (-c) * Real.log (1 + c / u) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le h1_le,
      integral_inv_of_pos zero_lt_one h1_pos, div_one]
  linarith

/-- Global logarithmic lower bound for $E_1(u)$:
$E_1(u) > \frac{1}{2} e^{-u} \log(1 + \frac{1}{2u})$ for all $u > 0$. -/
theorem expIntegralReal_one_gt_half_log_one_add_inv {u : ℝ} (hu : 0 < u) :
    (1 / 2 : ℝ) * Real.exp (-u) * Real.log (1 + 1 / (2 * u)) < expIntegralReal 1 u := by
  have hc_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbase := expIntegralReal_one_ge_exp_neg_mul_log hu hc_pos
  have hexp_log2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
  rw [hexp_log2] at hbase
  have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlt_arg : 1 + 1 / (2 * u) < 1 + Real.log 2 / u := by
    have hdiv : 1 / (2 * u) < Real.log 2 / u := by
      rw [div_lt_div_iff₀ (by positivity) hu]
      nlinarith
    linarith
  have hlog_lt := Real.log_lt_log (by positivity) hlt_arg
  have hmul : (1 / 2 : ℝ) * Real.exp (-u) * Real.log (1 + 1 / (2 * u)) <
      Real.exp (-u) * (1 / 2) * Real.log (1 + Real.log 2 / u) := by
    have h1 := mul_lt_mul_of_pos_left hlog_lt (by positivity : 0 < (1 / 2 : ℝ) * Real.exp (-u))
    refine h1.trans_eq ?_
    ring
  exact hmul.trans_le hbase

/-- Univariate ($d = 1$) global logarithmic lower bound on the Grouped Horseshoe density:
$\mathfrak{p}_{\mathrm{HS}, 1}(x) > \frac{1}{2\sqrt{2\pi^3}}\log(1 + 1 / \|x\|^2)$ for all
$x \ne 0$. -/
theorem groupedHorseshoePDFReal_one_gt_log_one {x : EuclideanSpace ℝ (Fin 1)} (hx : x ≠ 0) :
    1 / (2 * Real.sqrt (2 * Real.pi ^ 3)) * Real.log (1 + 1 / ‖x‖ ^ 2) <
      groupedHorseshoePDFReal 1 x := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : 0 < ‖x‖ ^ 2 / 2 := by positivity
  have hE := expIntegralReal_one_gt_half_log_one_add_inv hu
  rw [groupedHorseshoePDFReal_one]
  have h1u : 1 + 1 / (2 * (‖x‖ ^ 2 / 2)) = 1 + 1 / ‖x‖ ^ 2 := by
    field_simp
  rw [h1u] at hE
  have hconst : 0 < 1 / Real.sqrt (2 * Real.pi ^ 3) := by positivity
  have hexp_pos : 0 < Real.exp (‖x‖ ^ 2 / 2) := Real.exp_pos _
  have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hE hexp_pos) hconst
  have hexp_cancel : Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    1 / (2 * Real.sqrt (2 * Real.pi ^ 3)) * Real.log (1 + 1 / ‖x‖ ^ 2)
        = 1 / Real.sqrt (2 * Real.pi ^ 3) *
            ((Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2 / 2))) *
              ((1 / 2 : ℝ) * Real.log (1 + 1 / ‖x‖ ^ 2))) := by
          rw [hexp_cancel]
          ring
    _ = 1 / Real.sqrt (2 * Real.pi ^ 3) *
          (Real.exp (‖x‖ ^ 2 / 2) *
            ((1 / 2 : ℝ) * Real.exp (-(‖x‖ ^ 2 / 2)) * Real.log (1 + 1 / ‖x‖ ^ 2))) := by ring
    _ < 1 / Real.sqrt (2 * Real.pi ^ 3) *
          (Real.exp (‖x‖ ^ 2 / 2) * expIntegralReal 1 (‖x‖ ^ 2 / 2)) := hmul
    _ = 1 / Real.sqrt (2 * Real.pi ^ 3) *
          Real.exp (‖x‖ ^ 2 / 2) * expIntegralReal 1 (‖x‖ ^ 2 / 2) := by ring

/-- Univariate ($d = 1$) Carvalho et al. (2010) Theorem 1 lower bound on a punctured neighborhood
of the origin:
$\mathfrak{p}_{\mathrm{HS}, 1}(x) > \frac{1}{2\sqrt{2\pi^3}}\log(1 + 4 / \|x\|^2)$ whenever
$0 < \|x\| \le 1 / 100$. -/
theorem groupedHorseshoePDFReal_one_gt_log_four_near_zero {x : EuclideanSpace ℝ (Fin 1)}
    (hx0 : x ≠ 0) (hx1 : ‖x‖ ≤ 1 / 100) :
    1 / (2 * Real.sqrt (2 * Real.pi ^ 3)) * Real.log (1 + 4 / ‖x‖ ^ 2) <
      groupedHorseshoePDFReal 1 x := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hu0 : 0 < ‖x‖ ^ 2 / 2 := by positivity
  have hu_le : ‖x‖ ^ 2 / 2 ≤ 1 / 20000 := by nlinarith
  have hbase := expIntegralReal_one_ge_exp_neg_mul_log hu0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hexp_half : (3 / 5 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have hexp1 : Real.exp 1 < 25 / 9 := by
      have h := Real.exp_one_lt_d9
      linarith
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith
    have hlt53 : Real.exp (1 / 2 : ℝ) < 5 / 3 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    rw [Real.exp_neg]
    have hinv : (5 / 3 : ℝ)⁻¹ < (Real.exp (1 / 2 : ℝ))⁻¹ :=
      inv_strictAnti₀ (Real.exp_pos _) hlt53
    linarith [show (5 / 3 : ℝ)⁻¹ = 3 / 5 by norm_num]
  have hlog_cmp : (1 / 2 : ℝ) * Real.log (1 + 4 / ‖x‖ ^ 2) <
      (3 / 5 : ℝ) * Real.log (1 + 1 / (2 * (‖x‖ ^ 2 / 2))) := by
    have h1u : 1 + 1 / (2 * (‖x‖ ^ 2 / 2)) = 1 + 1 / ‖x‖ ^ 2 := by field_simp
    rw [h1u]
    have hpos4 : 0 < 1 + 4 / ‖x‖ ^ 2 := by positivity
    have hpos1 : 0 < 1 + 1 / ‖x‖ ^ 2 := by positivity
    have hpow_lt : (1 + 4 / ‖x‖ ^ 2) ^ 5 < (1 + 1 / ‖x‖ ^ 2) ^ 6 := by
      have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxnorm
      have hsq_le : ‖x‖ ^ 2 ≤ 1 / 10000 := by nlinarith
      have h4_le : 1 + 4 / ‖x‖ ^ 2 ≤ 5 / ‖x‖ ^ 2 := by
        rw [one_add_div hsq_pos.ne', div_le_div_iff₀ hsq_pos hsq_pos]
        nlinarith
      have h1_gt : 1 / ‖x‖ ^ 2 < 1 + 1 / ‖x‖ ^ 2 := by linarith
      have hlhs_le : (1 + 4 / ‖x‖ ^ 2) ^ 5 ≤ 3125 / (‖x‖ ^ 2) ^ 5 := by
        calc
          (1 + 4 / ‖x‖ ^ 2) ^ 5 ≤ (5 / ‖x‖ ^ 2) ^ 5 := pow_le_pow_left₀ hpos4.le h4_le 5
          _ = 3125 / (‖x‖ ^ 2) ^ 5 := by
            rw [div_pow]
            norm_num
      have hrhs_gt : 1 / (‖x‖ ^ 2) ^ 6 < (1 + 1 / ‖x‖ ^ 2) ^ 6 := by
        have h := pow_lt_pow_left₀ h1_gt (by positivity) (by omega : 6 ≠ 0)
        rwa [one_div_pow] at h
      have hmid : 3125 / (‖x‖ ^ 2) ^ 5 < 1 / (‖x‖ ^ 2) ^ 6 := by
        rw [div_lt_div_iff₀ (pow_pos hsq_pos 5) (pow_pos hsq_pos 6)]
        have hpow6 : (‖x‖ ^ 2) ^ 6 = ‖x‖ ^ 2 * (‖x‖ ^ 2) ^ 5 := by ring
        rw [hpow6]
        nlinarith [pow_pos hsq_pos 5]
      linarith
    have hlog_pow := Real.log_lt_log (pow_pos hpos4 5) hpow_lt
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    linarith
  rw [groupedHorseshoePDFReal_one]
  have hconst : 0 < 1 / Real.sqrt (2 * Real.pi ^ 3) := by positivity
  have hexp_pos : 0 < Real.exp (‖x‖ ^ 2 / 2) := Real.exp_pos _
  have hstep : (1 / 2 : ℝ) * Real.exp (-(‖x‖ ^ 2 / 2)) * Real.log (1 + 4 / ‖x‖ ^ 2) <
      expIntegralReal 1 (‖x‖ ^ 2 / 2) := by
    have h1 : (1 / 2 : ℝ) * Real.exp (-(‖x‖ ^ 2 / 2)) * Real.log (1 + 4 / ‖x‖ ^ 2) <
        Real.exp (-(‖x‖ ^ 2 / 2)) *
          ((3 / 5 : ℝ) * Real.log (1 + 1 / (2 * (‖x‖ ^ 2 / 2)))) := by
      calc
        (1 / 2 : ℝ) * Real.exp (-(‖x‖ ^ 2 / 2)) * Real.log (1 + 4 / ‖x‖ ^ 2)
            = Real.exp (-(‖x‖ ^ 2 / 2)) *
                ((1 / 2 : ℝ) * Real.log (1 + 4 / ‖x‖ ^ 2)) := by ring
        _ < Real.exp (-(‖x‖ ^ 2 / 2)) *
              ((3 / 5 : ℝ) * Real.log (1 + 1 / (2 * (‖x‖ ^ 2 / 2)))) :=
            mul_lt_mul_of_pos_left hlog_cmp (Real.exp_pos _)
    have h2 : Real.exp (-(‖x‖ ^ 2 / 2)) *
          ((3 / 5 : ℝ) * Real.log (1 + 1 / (2 * (‖x‖ ^ 2 / 2)))) <
        Real.exp (-(‖x‖ ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ)) *
          Real.log (1 + 1 / (2 * (‖x‖ ^ 2 / 2))) := by
      have hlog_pos : 0 < Real.log (1 + 1 / (2 * (‖x‖ ^ 2 / 2))) :=
        Real.log_pos (by linarith [show 0 < 1 / (2 * (‖x‖ ^ 2 / 2)) by positivity])
      calc
        Real.exp (-(‖x‖ ^ 2 / 2)) *
              ((3 / 5 : ℝ) * Real.log (1 + 1 / (2 * (‖x‖ ^ 2 / 2))))
            = (3 / 5 : ℝ) *
                (Real.exp (-(‖x‖ ^ 2 / 2)) * Real.log (1 + 1 / (2 * (‖x‖ ^ 2 / 2)))) := by ring
        _ < Real.exp (-(1 / 2 : ℝ)) *
              (Real.exp (-(‖x‖ ^ 2 / 2)) * Real.log (1 + 1 / (2 * (‖x‖ ^ 2 / 2)))) :=
            mul_lt_mul_of_pos_right hexp_half (mul_pos (Real.exp_pos _) hlog_pos)
        _ = Real.exp (-(‖x‖ ^ 2 / 2)) * Real.exp (-(1 / 2 : ℝ)) *
              Real.log (1 + 1 / (2 * (‖x‖ ^ 2 / 2))) := by ring
    rw [div_div] at hbase
    exact (h1.trans h2).trans_le hbase
  have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hstep hexp_pos) hconst
  have hexp_cancel : Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    1 / (2 * Real.sqrt (2 * Real.pi ^ 3)) * Real.log (1 + 4 / ‖x‖ ^ 2)
        = 1 / Real.sqrt (2 * Real.pi ^ 3) *
            ((Real.exp (‖x‖ ^ 2 / 2) * Real.exp (-(‖x‖ ^ 2 / 2))) *
              ((1 / 2 : ℝ) * Real.log (1 + 4 / ‖x‖ ^ 2))) := by
          rw [hexp_cancel]
          ring
    _ = 1 / Real.sqrt (2 * Real.pi ^ 3) *
          (Real.exp (‖x‖ ^ 2 / 2) *
            ((1 / 2 : ℝ) * Real.exp (-(‖x‖ ^ 2 / 2)) * Real.log (1 + 4 / ‖x‖ ^ 2))) := by ring
    _ < 1 / Real.sqrt (2 * Real.pi ^ 3) *
          (Real.exp (‖x‖ ^ 2 / 2) * expIntegralReal 1 (‖x‖ ^ 2 / 2)) := hmul
    _ = 1 / Real.sqrt (2 * Real.pi ^ 3) *
          Real.exp (‖x‖ ^ 2 / 2) * expIntegralReal 1 (‖x‖ ^ 2 / 2) := by ring

/-- **Result 2** (`\label{res:poleExist}`, $d = 1$ case):
$\lim_{x \to 0,\, x \ne 0} \mathfrak{p}_{\mathrm{HS}, 1}(x) = +\infty$. -/
theorem tendsto_groupedHorseshoePDFReal_one_nhdsNE_zero :
    Tendsto (groupedHorseshoePDFReal 1) (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 1))) atTop := by
  have hsq_gt : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)
      (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 1))) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)
          (𝓝 (0 : EuclideanSpace ℝ (Fin 1))) (𝓝 (‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2)) :=
        (continuous_norm.pow 2).tendsto (0 : EuclideanSpace ℝ (Fin 1))
      rw [norm_zero, zero_pow two_ne_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hinv : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ (‖x‖ ^ 2)⁻¹)
      (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 1))) atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero hsq_gt
  have harg : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ 1 + 1 / ‖x‖ ^ 2)
      (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 1))) atTop := by
    have hadd :=
      Filter.tendsto_atTop_add_const_left (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 1))) (1 : ℝ) hinv
    refine hadd.congr fun x ↦ ?_
    rw [one_div]
  have hlog : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.log (1 + 1 / ‖x‖ ^ 2))
      (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 1))) atTop :=
    Real.tendsto_log_atTop.comp harg
  have hlow : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦
      1 / (2 * Real.sqrt (2 * Real.pi ^ 3)) * Real.log (1 + 1 / ‖x‖ ^ 2))
      (𝓝[≠] (0 : EuclideanSpace ℝ (Fin 1))) atTop :=
    Tendsto.const_mul_atTop (by positivity) hlog
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (groupedHorseshoePDFReal_one_gt_log_one hx).le

/-! ### Multivariate ($d \ge 2$) Continuity of $E_\nu$ and Pole at the Origin -/

/-- For $\nu > 1$, the generalized exponential integral $x \mapsto E_\nu(x)$ is continuous on
$[0, \infty)$. -/
theorem continuousOn_expIntegralReal_Ici {ν : ℝ} (hν : 1 < ν) :
    ContinuousOn (expIntegralReal ν) (Ici (0 : ℝ)) := by
  have hint_dom : IntegrableOn (fun t : ℝ ↦ t ^ (-ν)) (Ioi (1 : ℝ)) := by
    rw [integrableOn_Ioi_rpow_iff zero_lt_one]
    linarith
  refine continuousOn_of_dominated
    (F := fun x t : ℝ ↦ Real.exp (-x * t) / t ^ ν)
    (bound := fun t : ℝ ↦ t ^ (-ν))
    ?_ ?_ hint_dom ?_
  · intro x _
    have hmeas : Measurable fun t : ℝ ↦ Real.exp (-x * t) / t ^ ν :=
      (Real.measurable_exp.comp (measurable_const.mul measurable_id)).div
        (measurable_id.pow_const ν)
    exact hmeas.aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hx0 : 0 ≤ x := hx
    have hnonneg : 0 ≤ Real.exp (-x * t) / t ^ ν := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, div_eq_mul_inv, ← rpow_neg ht0.le]
    have hexp_le : Real.exp (-x * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact mul_le_of_le_one_left (rpow_nonneg ht0.le _) hexp_le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    exact ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).div_const
      (t ^ ν)).continuousOn

/-- For $d \ge 2$, $\lim_{\mathbf{x} \to \mathbf{0}} E_{(d+1)/2}(\|\mathbf{x}\|^2 / 2) =
\frac{2}{d - 1}$ (Section 7 of the paper). -/
theorem tendsto_expIntegralReal_norm_sq_div_two_nhds_zero {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
        expIntegralReal ((d + 1 : ℝ) / 2) (‖x‖ ^ 2 / 2))
      (𝓝 0) (𝓝 (2 / ((d : ℝ) - 1))) := by
  have hν : 1 < (d + 1 : ℝ) / 2 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  have hcont := continuousOn_expIntegralReal_Ici hν
  have harg : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2)
      (𝓝 (0 : EuclideanSpace ℝ (Fin d))) (𝓝[Ici (0 : ℝ)] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun x ↦ div_nonneg (sq_nonneg _) zero_le_two⟩
    have h0 : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 / 2)
        (𝓝 (0 : EuclideanSpace ℝ (Fin d))) (𝓝 (‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 / 2)) :=
      ((continuous_norm.pow 2).div_const 2).tendsto (0 : EuclideanSpace ℝ (Fin d))
    simpa using h0
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have hcomp := (hcont 0 h0_mem).tendsto.comp harg
  rw [expIntegralReal_zero_of_one_lt hν] at hcomp
  have hval : 1 / ((d + 1 : ℝ) / 2 - 1) = 2 / ((d : ℝ) - 1) := by
    have hd1 : (d : ℝ) - 1 ≠ 0 := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      linarith
    have hsub : (d + 1 : ℝ) / 2 - 1 = ((d : ℝ) - 1) / 2 := by ring
    rw [hsub]
    field_simp
  rwa [hval] at hcomp

/-- **Result 2** (`\label{res:poleExist}`, $d \ge 2$ case):
$\lim_{\mathbf{x} \to \mathbf{0},\, \mathbf{x} \ne \mathbf{0}}
\mathfrak{p}_{\mathrm{HS}, d}(\mathbf{x}) = +\infty$ for every $d \ge 2$. -/
theorem tendsto_groupedHorseshoePDFReal_nhdsNE_zero_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (groupedHorseshoePDFReal d) (𝓝[≠] (0 : EuclideanSpace ℝ (Fin d))) atTop := by
  have hd_sub_ne : d - 1 ≠ 0 := by omega
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hlim_exp : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (‖x‖ ^ 2 / 2))
      (𝓝[≠] 0) (𝓝 1) := by
    have h0 : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (‖x‖ ^ 2 / 2))
        (𝓝 (0 : EuclideanSpace ℝ (Fin d)))
        (𝓝 (Real.exp (‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 / 2))) :=
      (Real.continuous_exp.comp ((continuous_norm.pow 2).div_const 2)).tendsto
        (0 : EuclideanSpace ℝ (Fin d))
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.exp_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim_E : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      expIntegralReal ((d + 1 : ℝ) / 2) (‖x‖ ^ 2 / 2))
      (𝓝[≠] 0) (𝓝 (2 / ((d : ℝ) - 1))) :=
    (tendsto_expIntegralReal_norm_sq_div_two_nhds_zero hd).mono_left nhdsWithin_le_nhds
  have hlim_pref : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      groupedHorseshoeConst d * Real.exp (‖x‖ ^ 2 / 2) *
        expIntegralReal ((d + 1 : ℝ) / 2) (‖x‖ ^ 2 / 2))
      (𝓝[≠] 0) (𝓝 (groupedHorseshoeConst d * 1 * (2 / ((d : ℝ) - 1)))) :=
    (tendsto_const_nhds.mul hlim_exp).mul hlim_E
  have hlim_pow : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (d - 1))
      (𝓝[≠] (0 : EuclideanSpace ℝ (Fin d))) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (d - 1))
          (𝓝 (0 : EuclideanSpace ℝ (Fin d))) (𝓝 (‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ (d - 1))) :=
        (continuous_norm.pow (d - 1)).tendsto (0 : EuclideanSpace ℝ (Fin d))
      rw [norm_zero, zero_pow hd_sub_ne] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact pow_pos (norm_pos_iff.mpr hx) _
  have hlim_inv : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ ^ (d - 1))⁻¹)
      (𝓝[≠] (0 : EuclideanSpace ℝ (Fin d))) atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero hlim_pow
  have hc_pos : 0 < groupedHorseshoeConst d * 1 * (2 / ((d : ℝ) - 1)) := by
    have hK := groupedHorseshoeConst_pos d
    have hd1 : 0 < (d : ℝ) - 1 := by linarith
    positivity
  have hprod := Tendsto.pos_mul_atTop hc_pos hlim_pref hlim_inv
  refine hprod.congr fun x ↦ ?_
  rw [groupedHorseshoePDFReal_def, div_eq_mul_inv]
  ring

/-- **Result 2**:
For every dimension $d \ge 1$, the Grouped Horseshoe density has a pole at the origin:
$\lim_{\mathbf{x} \to \mathbf{0},\, \mathbf{x} \ne \mathbf{0}}
\mathfrak{p}_{\mathrm{HS}, d}(\mathbf{x}) = +\infty$. -/
theorem tendsto_groupedHorseshoePDFReal_nhdsNE_zero {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (groupedHorseshoePDFReal d) (𝓝[≠] (0 : EuclideanSpace ℝ (Fin d))) atTop := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · exact tendsto_groupedHorseshoePDFReal_one_nhdsNE_zero
  · exact tendsto_groupedHorseshoePDFReal_nhdsNE_zero_of_two_le hd2

end Papers.arxiv_2407_11423
