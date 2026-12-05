module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine H. Cossaboom, "Hook length biases
   for self-conjugate partitions and partitions with distinct odd parts", arXiv:2406.18480,
   https://arxiv.org/abs/2406.18480, DOI: https://doi.org/10.1016/j.jnt.2025.02.002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2406_18480.BetaLimit
public import Papers.arxiv_2406_18480.XiModularBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Companion Disproofs for Modular, Evaluation, Bounds, and Limit Errata

This module provides compiling Lean 4 counterexamples on the paper's canonical objects for the
compiled-source discrepancies in Sections 1 and 4.4–7 of `main.tex`
(recorded in `README.md#formalization-notes`).

## Main declarations

- **Section 1 (L205, Figure 2 L228)**:
  `ratio_limit_in_t_counterexample`, `gammaStar_thousand_counterexample`.
- **Section 4.4 (`\eqref{modular}`)**:
  `modular_printed_counterexample`, `xiH2_printed_counterexample`,
  `xiH4_eps_nonpos_counterexample`, `xiH4_delta_zero_counterexample`,
  `xiH4_limiting_eps_counterexample`.
- **Section 5**:
  `srst_and_almostthetheorem_neg_diff_counterexample`,
  `almostthetheorem_r_ge_three_counterexample`, `oddeq_unparenthesized_exponent_counterexample`.
- **Section 6 (`\label{bound2}`, recurrences, tail sums, numerical values)**:
  `betaStepF2_printed_indicator_counterexample`, `betaStar_printed_recurrence_counterexample`,
  `bound2_at_six_counterexample`, `bound3_at_one_counterexample`,
  `section6_tail_fixed_t_not_summable`, `betaStar_nineteen_and_twentyone_bounds`.
- **Section 7 (L1071, L1112)**:
  `betaLimitG2_two_sign_counterexample`, `hypergeom_cot_coth_sign_counterexample`.

## Source correspondence

Source file: `main.tex`:
- Section 1: L205, L228.
- Section 4.4: L723, L726–728, L753–757.
- Section 5: L857–858, L893, L926–935.
- Section 6: L980, L985, L987, L990–991, L993, L999, L1003, L1006.
- Section 7: L1071, L1112.

## Formalization Notes

See `README.md#formalization-notes` for the complete list of compiled-source discrepancies and
their corresponding repaired statements across the formalization.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Finset

namespace Papers.arxiv_2406_18480

/-! ### Section 5: Dedekind Eta Modular Law and Arc Bounds -/

section XiModularErrata

/-- Companion disproof for the printed modular relation: at `z = π` (`0 < π`),
`ξ(e^{-π}) ≠ exp(π^2 / (24 π) + π / 12) * ξ(e^{-π^2 / π})⁻¹`. -/
theorem modular_printed_counterexample :
    xi (Complex.exp (-(Real.pi : ℂ))) ≠
      Complex.exp ((Real.pi : ℂ) ^ 2 / (24 * (Real.pi : ℂ)) + (Real.pi : ℂ) / 12) *
        (xi (Complex.exp (-(Real.pi : ℂ) ^ 2 / (Real.pi : ℂ))))⁻¹ := by
  intro heq
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg_pi : -(Real.pi : ℂ) ^ 2 / (Real.pi : ℂ) = -(Real.pi : ℂ) := by field_simp [hpi0]
  have harg_exp : (Real.pi : ℂ) ^ 2 / (24 * (Real.pi : ℂ)) + (Real.pi : ℂ) / 12 =
      ((Real.pi / 8 : ℝ) : ℂ) := by push_cast; field_simp [hpi0]; ring
  have hq : ‖Complex.exp (-(Real.pi : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, show (-(Real.pi : ℂ)).re = -Real.pi by simp, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr Real.pi_pos
  have hxi0 : xi (Complex.exp (-(Real.pi : ℂ))) ≠ 0 := xi_ne_zero hq
  rw [harg_pi, harg_exp] at heq
  have hsq : xi (Complex.exp (-(Real.pi : ℂ))) ^ 2 = Complex.exp ((Real.pi / 8 : ℝ) : ℂ) := by
    calc xi (Complex.exp (-(Real.pi : ℂ))) ^ 2
        = xi (Complex.exp (-(Real.pi : ℂ))) * xi (Complex.exp (-(Real.pi : ℂ))) := sq _
      _ = Complex.exp ((Real.pi / 8 : ℝ) : ℂ) * (xi (Complex.exp (-(Real.pi : ℂ))))⁻¹ *
            xi (Complex.exp (-(Real.pi : ℂ))) := by rw [← heq]
      _ = Complex.exp ((Real.pi / 8 : ℝ) : ℂ) := inv_mul_cancel_right₀ hxi0 _
  have hnorm_sq : ‖xi (Complex.exp (-(Real.pi : ℂ)))‖ ^ 2 = Real.exp (Real.pi / 8) := by
    have := congrArg norm hsq; rwa [norm_pow, Complex.norm_exp, Complex.ofReal_re] at this
  have hexp_pi_lt : Real.exp (-Real.pi) < 1 / 8 := by
    have he3 : (8 : ℝ) < Real.exp 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide)
        _ = Real.exp ((3 : ℕ) * 1) := (Real.exp_nat_mul 1 3).symm
        _ = Real.exp 3 := by norm_num
    exact (Real.exp_lt_exp.mpr (neg_lt_neg Real.pi_gt_three)).trans
      (by rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) he3)
  have hxi_ub : ‖xi (Complex.exp (-(Real.pi : ℂ)))‖ < Real.exp (Real.pi / 16) := by
    have hr_nn : 0 ≤ Real.exp (-Real.pi) := (Real.exp_pos _).le
    have hr_lt1 : Real.exp (-Real.pi) < 1 := hexp_pi_lt.trans (by norm_num)
    have hq_eq : Complex.exp (-(Real.pi : ℂ)) = ((Real.exp (-Real.pi) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg]
    rw [xi_eq_tprod hq, hq_eq]
    have hprod_le :
        ‖∏' n : ℕ, (1 + ((Real.exp (-Real.pi) : ℝ) : ℂ) ^ (2 * n + 1))‖ ≤
          Real.exp (Real.exp (-Real.pi) / (1 - Real.exp (-Real.pi) ^ 2)) := by
      have hm_base := TauCeti.multipliable_one_sub_pow_mul
        (q := ((Real.exp (-Real.pi) : ℝ) : ℂ) ^ 2) (w := -(((Real.exp (-Real.pi) : ℝ) : ℂ)⁻¹))
        (by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_nn]
            exact pow_lt_one₀ hr_nn hr_lt1 two_ne_zero)
      have hre_ne : ((Real.exp (-Real.pi) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      have hm_eq :
          (fun n : ℕ ↦ 1 - (((Real.exp (-Real.pi) : ℝ) : ℂ) ^ 2) ^ (n + 1) *
            (-(((Real.exp (-Real.pi) : ℝ) : ℂ)⁻¹))) =
          fun n : ℕ ↦ 1 + ((Real.exp (-Real.pi) : ℝ) : ℂ) ^ (2 * n + 1) := by
        funext n
        rw [← pow_mul, mul_neg, sub_neg_eq_add, show 2 * (n + 1) = (2 * n + 1) + 1 by ring,
          pow_succ, mul_inv_cancel_right₀ hre_ne]
      rw [hm_eq] at hm_base
      refine le_of_tendsto hm_base.hasProd.tendsto_prod_nat.norm
        (Filter.Eventually.of_forall fun N ↦ ?_)
      rw [norm_prod]
      have hfac : ∀ n ∈ Finset.range N,
          ‖1 + ((Real.exp (-Real.pi) : ℝ) : ℂ) ^ (2 * n + 1)‖ =
            1 + Real.exp (-Real.pi) ^ (2 * n + 1) := fun n _ ↦ by
        rw [show 1 + ((Real.exp (-Real.pi) : ℝ) : ℂ) ^ (2 * n + 1) =
            ((1 + Real.exp (-Real.pi) ^ (2 * n + 1) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [Finset.prod_congr rfl hfac]
      calc ∏ n ∈ Finset.range N, (1 + Real.exp (-Real.pi) ^ (2 * n + 1))
          ≤ ∏ n ∈ Finset.range N, Real.exp (Real.exp (-Real.pi) ^ (2 * n + 1)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun n _ ↦ by
              rw [add_comm]; exact Real.add_one_le_exp _)
        _ = Real.exp (∑ n ∈ Finset.range N, Real.exp (-Real.pi) ^ (2 * n + 1)) :=
            (Real.exp_sum _ _).symm
        _ ≤ Real.exp (Real.exp (-Real.pi) / (1 - Real.exp (-Real.pi) ^ 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsum_eq : ∑ n ∈ Finset.range N, Real.exp (-Real.pi) ^ (2 * n + 1) =
                Real.exp (-Real.pi) * ∑ n ∈ Finset.range N, (Real.exp (-Real.pi) ^ 2) ^ n := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ', pow_mul]
            rw [hsum_eq, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left
              (((summable_geometric_of_lt_one (sq_nonneg _)
                (pow_lt_one₀ hr_nn hr_lt1 two_ne_zero)).sum_le_tsum (Finset.range N)
                fun _ _ ↦ by positivity).trans_eq
                (tsum_geometric_of_lt_one (sq_nonneg _) (pow_lt_one₀ hr_nn hr_lt1 two_ne_zero)))
              hr_nn
    have hfrac_lt : Real.exp (-Real.pi) / (1 - Real.exp (-Real.pi) ^ 2) < Real.pi / 16 := by
      have h1 : Real.exp (-Real.pi) / (1 - Real.exp (-Real.pi) ^ 2) < 8 / 63 := by
        rw [div_lt_div_iff₀ (sub_pos.mpr (pow_lt_one₀ hr_nn hr_lt1 two_ne_zero)) (by norm_num)]
        nlinarith
      linarith [Real.pi_gt_three]
    exact hprod_le.trans_lt (Real.exp_lt_exp.mpr hfrac_lt)
  have hsq_lt : ‖xi (Complex.exp (-(Real.pi : ℂ)))‖ ^ 2 < Real.exp (Real.pi / 8) := by
    calc ‖xi (Complex.exp (-(Real.pi : ℂ)))‖ ^ 2 < Real.exp (Real.pi / 16) ^ 2 :=
          pow_lt_pow_left₀ hxi_ub (norm_nonneg _) two_ne_zero
      _ = Real.exp (Real.pi / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring
  linarith

/-- Companion disproof for the major-arc `ξ(e^{-z})` approximation with `+ z / 12` at `Δ = 1 > 0.62`
and `z = 1`: `Ψ_printed(1) := exp(π^2 / 24 + 1 / 12)` fails
`‖ξ(e^{-1}) - Ψ_printed(1)‖ < 214 ‖Ψ_printed(1) e^{-π^2}‖`. -/
theorem xiH2_printed_counterexample :
    let psiPrinted : ℂ := Complex.exp ((Real.pi : ℂ) ^ 2 / 24 + 1 / 12)
    (0.62 : ℝ) < 1 ∧ |(1 : ℂ).im| ≤ 1 * (1 : ℂ).re ∧
      0 ≤ (1 : ℂ).re ∧ (1 : ℂ).re < 2 * Real.pi ^ 2 / (1 + (1 : ℝ) ^ 2) ∧
      ¬ (‖xi (Complex.exp (-1)) - psiPrinted‖ <
        214 * ‖psiPrinted * Complex.exp (-(Real.pi : ℂ) ^ 2)‖) := by
  intro psiPrinted
  have hpi_gt : 1 < 2 * Real.pi ^ 2 / (1 + (1 : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (by norm_num)]; nlinarith [Real.pi_gt_three]
  refine ⟨by norm_num, by simp, by simp, hpi_gt, fun hlt ↦ ?_⟩
  have htrue := xi_major_arc_bound (Δ := 1) zero_lt_one (z := 1) (by simp) hpi_gt (by simp)
  rw [← xi_def, div_one] at htrue
  have htri : ‖psiPrinted - xiPsi 1‖ ≤
      ‖xi (Complex.exp (-1)) - psiPrinted‖ + ‖xi (Complex.exp (-1)) - xiPsi 1‖ := by
    calc ‖psiPrinted - xiPsi 1‖
        = ‖(xi (Complex.exp (-1)) - xiPsi 1) - (xi (Complex.exp (-1)) - psiPrinted)‖ := by ring_nf
      _ ≤ ‖xi (Complex.exp (-1)) - xiPsi 1‖ + ‖xi (Complex.exp (-1)) - psiPrinted‖ :=
          norm_sub_le _ _
      _ = _ := add_comm _ _
  have hpsi_norm : ‖psiPrinted‖ = Real.exp (Real.pi ^ 2 / 24 + 1 / 12) := by
    dsimp only [psiPrinted]
    rw [show (Real.pi : ℂ) ^ 2 / 24 + 1 / 12 = ((Real.pi ^ 2 / 24 + 1 / 12 : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re]
  have hxipsi_eq : xiPsi 1 = psiPrinted * Complex.exp (-(1 / 8 : ℂ)) := by
    rw [xiPsi_def]; dsimp only [psiPrinted]; rw [← Complex.exp_add]; congr 1; ring
  have hdiff_norm : ‖psiPrinted - xiPsi 1‖ =
      Real.exp (Real.pi ^ 2 / 24 + 1 / 12) * (1 - Real.exp (-1 / 8)) := by
    rw [hxipsi_eq, show psiPrinted - psiPrinted * Complex.exp (-(1 / 8 : ℂ)) =
        psiPrinted * (1 - Complex.exp (-(1 / 8 : ℂ))) by ring, norm_mul, hpsi_norm]
    congr 1
    rw [show (1 : ℂ) - Complex.exp (-(1 / 8 : ℂ)) = ((1 - Real.exp (-1 / 8) : ℝ) : ℂ) by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]; push_cast; congr 2; ring,
      Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))]
  have hexp_pi2 : Real.exp (-Real.pi ^ 2) < 1 / 6859 := by
    have he1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he9 : (6859 : ℝ) < Real.exp 9 := by
      calc (6859 : ℝ) < (27 / 10 : ℝ) ^ 9 := by norm_num
        _ < Real.exp 1 ^ 9 := pow_lt_pow_left₀ he1 (by norm_num) (by decide)
        _ = Real.exp ((9 : ℕ) * 1) := (Real.exp_nat_mul 1 9).symm
        _ = Real.exp 9 := by norm_num
    have hpi9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) (he9.trans (Real.exp_lt_exp.mpr hpi9))
  have h18_ge : (1 / 9 : ℝ) ≤ 1 - Real.exp (-1 / 8) := by
    have hex : (9 / 8 : ℝ) ≤ Real.exp (1 / 8) := by linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
    have hinv : Real.exp (-1 / 8) ≤ 8 / 9 := by
      rw [show (-1 / 8 : ℝ) = -(1 / 8) by ring, Real.exp_neg, one_div]
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 8) hex,
        show (9 / 8 : ℝ)⁻¹ = 8 / 9 by norm_num]
    linarith
  have hrhs_lt : 214 * ‖psiPrinted * Complex.exp (-(Real.pi : ℂ) ^ 2)‖ +
      214 * ‖xiPsi 1 * Complex.exp (-(Real.pi : ℂ) ^ 2)‖ <
      Real.exp (Real.pi ^ 2 / 24 + 1 / 12) * (1 - Real.exp (-1 / 8)) := by
    have hexp_norm : ‖Complex.exp (-(Real.pi : ℂ) ^ 2)‖ = Real.exp (-Real.pi ^ 2) := by
      rw [show -(Real.pi : ℂ) ^ 2 = ((-Real.pi ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re]
    have hxipsi_norm : ‖xiPsi 1‖ ≤ Real.exp (Real.pi ^ 2 / 24 + 1 / 12) := by
      rw [hxipsi_eq, norm_mul, hpsi_norm,
        show -(1 / 8 : ℂ) = ((-1 / 8 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num))
    rw [norm_mul, norm_mul, hpsi_norm, hexp_norm]
    have hsum_le : 214 * (Real.exp (Real.pi ^ 2 / 24 + 1 / 12) * Real.exp (-Real.pi ^ 2)) +
        214 * (‖xiPsi 1‖ * Real.exp (-Real.pi ^ 2)) ≤
        Real.exp (Real.pi ^ 2 / 24 + 1 / 12) * (428 * Real.exp (-Real.pi ^ 2)) := by
      nlinarith [Real.exp_pos (-Real.pi ^ 2)]
    exact hsum_le.trans_lt (mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _))
  linarith

/-- Companion disproof for positivity of `ε` in the minor-arc `ξ(e^{-z})` bound: at `Δ = 2 ≥ 0`
and `k = 4 ≥ 4`, `-(π^2 / 24) * (1 - 1 / (1 + Δ^2)) + 5 / (4 k) < 0`. -/
theorem xiH4_eps_nonpos_counterexample :
    -(Real.pi ^ 2 / 24) * (1 - 1 / (1 + (2 : ℝ) ^ 2)) + 5 / (4 * (4 : ℝ)) < 0 := by
  nlinarith [Real.pi_gt_d2]

/-- Companion disproof for the minor-arc `ξ(e^{-z})` bound at `Δ = 0, k = 4, z = 1 / 16`:
`0 * (1 / 16) ≤ |(1 / 16 : ℂ).im| ≤ π`, yet
`‖ξ(e^{-1/16})‖ > 4^2 * exp(5 π / 24) * ‖ξ(|e^{-1/16}|)‖ * exp(-(5 / 16) / (1 / 16))`. -/
theorem xiH4_delta_zero_counterexample :
    let z : ℂ := (1 / 16 : ℂ)
    0 * z.re ≤ |z.im| ∧ |z.im| ≤ Real.pi ∧
      ¬ (‖xi (Complex.exp (-z))‖ ≤
        ((4 : ℝ) ^ 2 * Real.exp (5 * Real.pi / (24 * Real.sqrt (1 + (0 : ℝ) ^ 2)))) *
          ‖xi (‖Complex.exp (-z)‖ : ℂ)‖ *
          Real.exp (-((-(Real.pi ^ 2 / 24) * (1 - 1 / (1 + (0 : ℝ) ^ 2)) +
            5 / (4 * (4 : ℝ))) / z.re))) := by
  intro z
  have hz_re : z.re = 1 / 16 := by dsimp only [z]; simp
  have hz_im : z.im = 0 := by dsimp only [z]; simp
  refine ⟨by rw [hz_re, hz_im]; norm_num, by rw [hz_im]; simpa using Real.pi_pos.le, fun hle ↦ ?_⟩
  have hnorm_exp : ‖Complex.exp (-z)‖ = Real.exp (-1 / 16) := by
    rw [Complex.norm_exp, Complex.neg_re, hz_re]; norm_num
  have hξ_eq : (‖Complex.exp (-z)‖ : ℂ) = Complex.exp (-z) := by
    rw [hnorm_exp]; dsimp only [z]; rw [Complex.ofReal_exp]; push_cast; congr 1; ring
  have hξ_pos : 0 < ‖xi (Complex.exp (-z))‖ := norm_pos_iff.mpr (xi_ne_zero (by
    rw [hnorm_exp]; exact Real.exp_lt_one_iff.mpr (by norm_num)))
  rw [hξ_eq] at hle
  have h1 : 1 ≤ ((4 : ℝ) ^ 2 * Real.exp (5 * Real.pi / (24 * Real.sqrt (1 + (0 : ℝ) ^ 2)))) *
      Real.exp (-((-(Real.pi ^ 2 / 24) * (1 - 1 / (1 + (0 : ℝ) ^ 2)) +
        5 / (4 * (4 : ℝ))) / z.re)) := by nlinarith
  have hsimp : ((4 : ℝ) ^ 2 * Real.exp (5 * Real.pi / (24 * Real.sqrt (1 + (0 : ℝ) ^ 2)))) *
      Real.exp (-((-(Real.pi ^ 2 / 24) * (1 - 1 / (1 + (0 : ℝ) ^ 2)) +
        5 / (4 * (4 : ℝ))) / z.re)) = 16 * Real.exp (5 * Real.pi / 24 - 5) := by
    rw [hz_re, show 1 + (0 : ℝ) ^ 2 = 1 by norm_num, Real.sqrt_one,
      show (4 : ℝ) ^ 2 = 16 by norm_num, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hsimp] at h1
  have hexp4 : (16 : ℝ) < Real.exp 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ < Real.exp 1 ^ 4 := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide)
      _ = Real.exp ((4 : ℕ) * 1) := (Real.exp_nat_mul 1 4).symm
      _ = Real.exp 4 := by norm_num
  have hlt1 : 16 * Real.exp (5 * Real.pi / 24 - 5) < 1 := by
    have hlt_neg4 : Real.exp (5 * Real.pi / 24 - 5) < Real.exp (-4) :=
      Real.exp_lt_exp.mpr (by linarith [Real.pi_lt_four])
    linarith [show Real.exp (-4) < 1 / 16 by
      rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by norm_num) hexp4]
  linarith

private lemma norm_xi_add_half_pi_I_sq {x : ℝ} (hx : 0 < x) :
    ‖xi (Complex.exp (-((x : ℂ) + (Real.pi / 2 : ℂ) * Complex.I)))‖ ^ 2 =
      ‖xi (Complex.exp (-((2 * x : ℝ) : ℂ)))‖ := by
  set q : ℂ := Complex.exp (-((x : ℂ) + (Real.pi / 2 : ℂ) * Complex.I))
  set q₂ : ℂ := Complex.exp (-((2 * x : ℝ) : ℂ))
  have hq : ‖q‖ < 1 := by
    rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, hx]
  have hq₂ : ‖q₂‖ < 1 := by
    rw [Complex.norm_exp]; simp [Real.exp_lt_one_iff, hx]
  have hfac : ∀ k : ℕ, ‖1 + q ^ (2 * k + 1)‖ ^ 2 = ‖1 + q₂ ^ (2 * k + 1)‖ := by
    intro k
    have hqpow : q ^ (2 * k + 1) =
        ((Real.exp (-((2 * k + 1 : ℕ) : ℝ) * x) * (-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.I := by
      dsimp only [q]
      rw [← Complex.exp_nat_mul, show ((2 * k + 1 : ℕ) : ℂ) *
          (-((x : ℂ) + (Real.pi / 2 : ℂ) * Complex.I)) =
          ((-((2 * k + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) +
            (-((2 * k + 1 : ℕ) : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I)) by push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp]
      have hphase : Complex.exp (-((2 * k + 1 : ℕ) : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I)) =
          (((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.I := by
        rw [show -((2 * k + 1 : ℕ) : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) =
            ((2 * k + 1 : ℕ) : ℂ) * (-(Real.pi / 2 : ℂ) * Complex.I) by ring,
          Complex.exp_nat_mul,
          show -(Real.pi / 2 : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, pow_succ, pow_mul, neg_sq,
          Complex.I_sq]
        push_cast; ring
      rw [hphase]; push_cast; ring
    have hq₂pow : q₂ ^ (2 * k + 1) = ((Real.exp (-((2 * k + 1 : ℕ) : ℝ) * (2 * x)) : ℝ) : ℂ) := by
      dsimp only [q₂]
      rw [← Complex.exp_nat_mul, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hqpow, hq₂pow, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.one_im, Complex.mul_im, zero_add]
    have h1 : (1 + ((Real.exp (-((2 * k + 1 : ℕ) : ℝ) * (2 * x)) : ℝ) : ℂ)) =
        ((1 + Real.exp (-((2 * k + 1 : ℕ) : ℝ) * (2 * x)) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hsq : (Real.exp (-((2 * k + 1 : ℕ) : ℝ) * x) * (-1 : ℝ) ^ (k + 1)) *
        (Real.exp (-((2 * k + 1 : ℕ) : ℝ) * x) * (-1 : ℝ) ^ (k + 1)) =
        Real.exp (-((2 * k + 1 : ℕ) : ℝ) * (2 * x)) := by
      calc (Real.exp (-((2 * k + 1 : ℕ) : ℝ) * x) * (-1 : ℝ) ^ (k + 1)) *
            (Real.exp (-((2 * k + 1 : ℕ) : ℝ) * x) * (-1 : ℝ) ^ (k + 1))
          = (Real.exp (-((2 * k + 1 : ℕ) : ℝ) * x) * Real.exp (-((2 * k + 1 : ℕ) : ℝ) * x)) *
              (((-1 : ℝ) ^ (k + 1)) ^ 2) := by ring
        _ = Real.exp (-((2 * k + 1 : ℕ) : ℝ) * (2 * x)) * 1 := by
            rw [← Real.exp_add, ← pow_mul, mul_comm (k + 1) 2, pow_mul, neg_one_sq, one_pow]
            congr 2; ring
        _ = Real.exp (-((2 * k + 1 : ℕ) : ℝ) * (2 * x)) := mul_one _
    linarith
  have ht1 : Filter.Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, ‖1 + q ^ (2 * k + 1)‖ ^ 2)
      Filter.atTop (𝓝 (‖xi q‖ ^ 2)) := by
    have h := ((TauCeti.multipliable_one_add_pow_odd hq).hasProd.tendsto_prod_nat.norm).pow 2
    rw [← xi_eq_tprod hq] at h
    exact h.congr fun N ↦ by rw [Finset.prod_pow, norm_prod]
  have ht2 : Filter.Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, ‖1 + q₂ ^ (2 * k + 1)‖)
      Filter.atTop (𝓝 ‖xi q₂‖) := by
    have h := (TauCeti.multipliable_one_add_pow_odd hq₂).hasProd.tendsto_prod_nat.norm
    rw [← xi_eq_tprod hq₂] at h
    exact h.congr fun N ↦ by rw [norm_prod]
  refine tendsto_nhds_unique ht1 (ht2.congr fun N ↦ Finset.prod_congr rfl fun k _ ↦ (hfac k).symm)

/-- Companion disproof for the limiting-`ε` claim in Proposition `\label{xiH4}` (`main.tex` L756):
for every `Δ > √3`, `(π^2 / 24) * (1 - 1 / (1 + Δ^2)) > π^2 / 32`, yet for every `ε > π^2 / 32`
and every constant `C : ℝ`, the minor-arc ray `z = x + i π / 2` (`x → 0⁺`) violates
`‖ξ(e^{-z})‖ ≤ C * ‖ξ(|e^{-z}|)‖ * exp(-ε / z.re)`. -/
theorem xiH4_limiting_eps_counterexample {Δ : ℝ} (hΔ : Real.sqrt 3 < Δ) :
    Real.pi ^ 2 / 32 < (Real.pi ^ 2 / 24) * (1 - 1 / (1 + Δ ^ 2)) ∧
      ∀ {ε C : ℝ}, Real.pi ^ 2 / 32 < ε →
        ∃ z : ℂ, 0 < z.re ∧ Δ * z.re ≤ |z.im| ∧ |z.im| ≤ Real.pi ∧
          C * ‖xi (‖Complex.exp (-z)‖ : ℂ)‖ * Real.exp (-ε / z.re) <
            ‖xi (Complex.exp (-z))‖ := by
  have hΔpos : 0 < Δ := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hΔ
  have hΔsq : (3 : ℝ) < Δ ^ 2 := by
    have h := mul_self_lt_mul_self (Real.sqrt_nonneg 3) hΔ
    rwa [Real.mul_self_sqrt (by norm_num), ← sq] at h
  have hlim_gt : Real.pi ^ 2 / 32 < (Real.pi ^ 2 / 24) * (1 - 1 / (1 + Δ ^ 2)) := by
    have hinv : 1 / (1 + Δ ^ 2) < 1 / 4 := by
      rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith
  refine ⟨hlim_gt, fun {ε C} hε ↦ ?_⟩
  have hexp_pi2 : Real.exp (-Real.pi ^ 2) < 1 / 6859 := by
    have he1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he9 : (6859 : ℝ) < Real.exp 9 := by
      calc (6859 : ℝ) < (27 / 10 : ℝ) ^ 9 := by norm_num
        _ < Real.exp 1 ^ 9 := pow_lt_pow_left₀ he1 (by norm_num) (by decide)
        _ = Real.exp ((9 : ℕ) * 1) := (Real.exp_nat_mul 1 9).symm
        _ = Real.exp 9 := by norm_num
    have hpi9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) (he9.trans (Real.exp_lt_exp.mpr hpi9))
  have hxi_bounds : ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      (1 / 2 : ℝ) * Real.exp (Real.pi ^ 2 / (24 * r) - r / 24) ≤
        ‖xi (Complex.exp (-(r : ℂ)))‖ ∧
      ‖xi (Complex.exp (-(r : ℂ)))‖ ≤
        (3 / 2 : ℝ) * Real.exp (Real.pi ^ 2 / (24 * r) - r / 24) := by
    intro r hr0 hr1
    have hrlt : r < 2 * Real.pi ^ 2 / (1 + (1 : ℝ) ^ 2) := by
      have : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      linarith
    have hmaj := xi_major_arc_bound (Δ := 1) (by norm_num) (z := (r : ℂ))
      (by simpa using hr0) (by simpa using hrlt) (by simp [hr0.le])
    rw [← xi_def] at hmaj
    have hpsi : ‖xiPsi (r : ℂ)‖ = Real.exp (Real.pi ^ 2 / (24 * r) - r / 24) := by
      rw [xiPsi_def, show (Real.pi ^ 2 : ℂ) / (24 * (r : ℂ)) - (r : ℂ) / 24 =
          ((Real.pi ^ 2 / (24 * r) - r / 24 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re]
    have hdecay : ‖Complex.exp (-(Real.pi : ℂ) ^ 2 / (r : ℂ))‖ < 1 / 6859 := by
      rw [show -(Real.pi : ℂ) ^ 2 / (r : ℂ) = ((-Real.pi ^ 2 / r : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re]
      refine (Real.exp_le_exp.mpr ?_).trans_lt hexp_pi2
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hr0]
      nlinarith [sq_nonneg Real.pi]
    have herr : ‖xi (Complex.exp (-(r : ℂ))) - xiPsi (r : ℂ)‖ ≤
        (1 / 2 : ℝ) * Real.exp (Real.pi ^ 2 / (24 * r) - r / 24) := by
      rw [norm_mul, hpsi] at hmaj
      have : 214 * (Real.exp (Real.pi ^ 2 / (24 * r) - r / 24) *
          ‖Complex.exp (-(Real.pi : ℂ) ^ 2 / (r : ℂ))‖) ≤
          (1 / 2 : ℝ) * Real.exp (Real.pi ^ 2 / (24 * r) - r / 24) := by
        nlinarith [Real.exp_pos (Real.pi ^ 2 / (24 * r) - r / 24)]
      linarith
    constructor
    · have htri := norm_sub_norm_le (xiPsi (r : ℂ)) (xi (Complex.exp (-(r : ℂ))))
      rw [norm_sub_rev, hpsi] at htri; linarith
    · have htri := norm_add_le (xi (Complex.exp (-(r : ℂ))) - xiPsi (r : ℂ)) (xiPsi (r : ℂ))
      rw [sub_add_cancel, hpsi] at htri; linarith
  set d : ℝ := ε - Real.pi ^ 2 / 32
  have hd : 0 < d := sub_pos.mpr hε
  set M : ℝ := max C 1
  have hM : 1 ≤ M := le_max_right C 1
  set x : ℝ := min (1 / 2) (min (Real.pi / (2 * Δ)) (d / (3 * M ^ 2)))
  have hx_pos : 0 < x := by
    refine lt_min (by norm_num) (lt_min (div_pos Real.pi_pos (by positivity)) ?_)
    have : 0 < 3 * M ^ 2 := by positivity
    exact div_pos hd this
  have hx_le_half : x ≤ 1 / 2 := min_le_left _ _
  have hx_le_ray : x ≤ Real.pi / (2 * Δ) := (min_le_right _ _).trans (min_le_left _ _)
  have hx_le_d : x ≤ d / (3 * M ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨(x : ℂ) + (Real.pi / 2 : ℂ) * Complex.I, by simp [hx_pos], ?_, ?_, ?_⟩
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.div_ofNat_re,
      Complex.I_re, mul_zero, Complex.div_ofNat_im, Complex.ofReal_im, zero_div, Complex.I_im,
      mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add,
      abs_of_pos (half_pos Real.pi_pos)]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Δ)).mp hx_le_ray
    linarith
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.div_ofNat_re,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.div_ofNat_im, zero_div, Complex.I_re,
      mul_zero, add_zero, zero_add, abs_of_pos (half_pos Real.pi_pos)]
    linarith [Real.pi_pos]
  · set z : ℂ := (x : ℂ) + (Real.pi / 2 : ℂ) * Complex.I
    have hz_re : z.re = x := by simp [z]
    have hnorm_ez : (‖Complex.exp (-z)‖ : ℂ) = Complex.exp (-(x : ℂ)) := by
      rw [Complex.norm_exp, Complex.neg_re, hz_re, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [hz_re, hnorm_ez]
    have hlb := (hxi_bounds (r := 2 * x) (by linarith) (by linarith)).1
    have hub := (hxi_bounds (r := x) hx_pos (by linarith)).2
    have hsq_eq : ‖xi (Complex.exp (-z))‖ ^ 2 = ‖xi (Complex.exp (-((2 * x : ℝ) : ℂ)))‖ :=
      norm_xi_add_half_pi_I_sq hx_pos
    have hC_le : C * ‖xi (Complex.exp (-(x : ℂ)))‖ * Real.exp (-ε / x) ≤
        M * ((3 / 2 : ℝ) * Real.exp (Real.pi ^ 2 / (24 * x) - x / 24)) * Real.exp (-ε / x) := by
      have h1 : C ≤ M := le_max_left C 1
      have h2 : 0 ≤ ‖xi (Complex.exp (-(x : ℂ)))‖ := norm_nonneg _
      have h3 : 0 ≤ Real.exp (-ε / x) := (Real.exp_pos _).le
      have h4 : C * ‖xi (Complex.exp (-(x : ℂ)))‖ ≤
          M * ((3 / 2 : ℝ) * Real.exp (Real.pi ^ 2 / (24 * x) - x / 24)) :=
        calc C * ‖xi (Complex.exp (-(x : ℂ)))‖
            ≤ M * ‖xi (Complex.exp (-(x : ℂ)))‖ := mul_le_mul_of_nonneg_right h1 h2
          _ ≤ M * ((3 / 2 : ℝ) * Real.exp (Real.pi ^ 2 / (24 * x) - x / 24)) :=
              mul_le_mul_of_nonneg_left hub (by linarith)
      exact mul_le_mul_of_nonneg_right h4 h3
    suffices hstrict :
        M * ((3 / 2 : ℝ) * Real.exp (Real.pi ^ 2 / (24 * x) - x / 24)) * Real.exp (-ε / x) <
          ‖xi (Complex.exp (-z))‖ from hC_le.trans_lt hstrict
    have hsq_lt :
        (M * ((3 / 2 : ℝ) * Real.exp (Real.pi ^ 2 / (24 * x) - x / 24)) * Real.exp (-ε / x)) ^ 2 <
          ‖xi (Complex.exp (-z))‖ ^ 2 := by
      rw [hsq_eq]
      refine lt_of_lt_of_le ?_ hlb
      have hA : (M * ((3 / 2 : ℝ) * Real.exp (Real.pi ^ 2 / (24 * x) - x / 24)) *
          Real.exp (-ε / x)) ^ 2 =
          (9 / 4 : ℝ) * M ^ 2 *
            Real.exp (Real.pi ^ 2 / (48 * x) - x / 12) * Real.exp (-(2 * d / x)) := by
        rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc,
          mul_assoc, ← Real.exp_add]
        have hexp_arg :
            (2 : ℕ) * (Real.pi ^ 2 / (24 * x) - x / 24) + (2 : ℕ) * (-ε / x) =
              (Real.pi ^ 2 / (48 * x) - x / 12) + -(2 * d / x) := by
          dsimp only [d]; push_cast; field_simp [hx_pos.ne']; ring
        rw [hexp_arg, Real.exp_add]; ring
      rw [hA]
      have h6M : 6 * M ^ 2 ≤ 2 * d / x := by
        rw [le_div_iff₀ hx_pos]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * M ^ 2)).mp hx_le_d
        linarith
      have hexp_gt : (9 / 2 : ℝ) * M ^ 2 < Real.exp (2 * d / x) := by
        have h1 := Real.add_one_lt_exp (ne_of_gt (div_pos (by linarith : (0 : ℝ) < 2 * d) hx_pos))
        nlinarith [sq_pos_of_pos (by linarith : 0 < M)]
      have hfactor : (9 / 4 : ℝ) * M ^ 2 * Real.exp (-(2 * d / x)) < 1 / 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
        linarith
      have hpos_e : 0 < Real.exp (Real.pi ^ 2 / (48 * x) - x / 12) := Real.exp_pos _
      have : (9 / 4 : ℝ) * M ^ 2 * Real.exp (Real.pi ^ 2 / (48 * x) - x / 12) *
          Real.exp (-(2 * d / x)) =
          ((9 / 4 : ℝ) * M ^ 2 * Real.exp (-(2 * d / x))) *
            Real.exp (Real.pi ^ 2 / (48 * x) - x / 12) := by ring
      rw [this]
      have harg2 : Real.pi ^ 2 / (24 * (2 * x)) - (2 * x) / 24 =
          Real.pi ^ 2 / (48 * x) - x / 12 := by ring
      rw [harg2]
      exact mul_lt_mul_of_pos_right hfactor hpos_e
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt

end XiModularErrata

/-! ### Section 6: Exact Evaluation of `β*_t` -/

section BetaEvalErrata

/-- Companion disproof for the `6 ∣ (t - 2r + s)` formulas without `0 ≤ t - 2r + s`: at
`t = 2, r = 4, s = 0` (`2 ≥ 2`, `2 ≡ 0 [ZMOD 2]`, `6 ∣ 2 - 2*4 + 0`), `betaStarSum 4 0 2 = 0`,
whereas the printed `6 ∣ (t - 2r + s)` formulas evaluate to `(1 / 2) * (Real.log 2 - 1 / 2) > 0`. -/
theorem srst_and_almostthetheorem_neg_diff_counterexample :
    2 ≤ (2 : ℕ) ∧ (2 : ℤ) ≡ (0 : ℤ) [ZMOD 2] ∧ (6 : ℤ) ∣ ((2 : ℤ) - 2 * 4 + 0) ∧
      betaStarSum 4 0 2 = 0 ∧
      betaStarQ 4 0 2 + (1 / 2 : ℝ) * betaLogIntegral ((((2 : ℤ) + (4 : ℕ) + 0) / 3 - 1).toNat) =
        (1 / 2 : ℝ) * (Real.log 2 - 1 / 2) ∧
      0 < (1 / 2 : ℝ) * (Real.log 2 - 1 / 2) := by
  have hsum0 : betaStarSum 4 0 2 = 0 := by rw [betaStarSum_def]; norm_num
  have hq0 : betaStarQ 4 0 2 = 0 := by
    rw [betaStarQ_def]; dsimp only
    rw [mod3Sum_of_le_zero _ (by decide), mod3Sum_of_le_zero _ (by decide),
      mod3Sum_of_le_zero _ (by decide)]; ring
  have hlog : betaLogIntegral ((((2 : ℤ) + (4 : ℕ) + 0) / 3 - 1).toNat) = Real.log 2 - 1 / 2 := by
    rw [show (((2 : ℤ) + (4 : ℕ) + 0) / 3 - 1).toNat = 1 by decide,
      betaLogIntegral_def, ← log_two_add_sum_eq_integral 1]
    simp only [Finset.Icc_self, Finset.sum_singleton]; norm_num; ring
  refine ⟨le_rfl, by decide, ⟨-1, by norm_num⟩, hsum0, by rw [hq0, hlog, zero_add], ?_⟩
  linarith [Real.log_two_gt_d9]

/-- Companion disproof for the `Q_{r, s}(t)` decomposition at `r = 3 ≥ 3`: at `t = 5, r = 3, s = 1`
(`5 ≥ 2`, `5 ≡ 1 [ZMOD 2]`, `0 ≤ 5 - 2*3 + 1`, `6 ∣ 5 - 2*3 + 1`),
`betaStarSum 3 1 5 = (1 / 2) * betaLogIntegral 2`, whereas
`betaStarQ 3 1 5 + (1 / 2) * betaLogIntegral 2 = -1 / 48 + (1 / 2) * betaLogIntegral 2`. -/
theorem almostthetheorem_r_ge_three_counterexample :
    2 ≤ (5 : ℕ) ∧ (5 : ℤ) ≡ (1 : ℤ) [ZMOD 2] ∧ 0 ≤ (5 : ℤ) - 2 * 3 + 1 ∧
      (6 : ℤ) ∣ ((5 : ℤ) - 2 * 3 + 1) ∧
      betaStarSum 3 1 5 = (1 / 2 : ℝ) * betaLogIntegral 2 ∧
      betaStarQ 3 1 5 + (1 / 2 : ℝ) * betaLogIntegral ((((5 : ℤ) + (3 : ℕ) + 1) / 3 - 1).toNat) =
        -1 / 48 + (1 / 2 : ℝ) * betaLogIntegral 2 ∧
      betaStarSum 3 1 5 ≠
        betaStarQ 3 1 5 +
          (1 / 2 : ℝ) * betaLogIntegral ((((5 : ℤ) + (3 : ℕ) + 1) / 3 - 1).toNat) := by
  have hidx : (((5 : ℤ) + (3 : ℕ) + 1) / 3 - 1).toNat = 2 := by decide
  have hsum : betaStarSum 3 1 5 = (1 / 2 : ℝ) * betaLogIntegral 2 := by
    rw [betaStarSum_eq_of_dvd (by decide : 1 ≤ 3) (by decide) (by norm_num) ⟨0, by norm_num⟩,
      betaLogIntegral_def, ← log_two_add_sum_eq_integral 2]; norm_num
  have hq : betaStarQ 3 1 5 = -1 / 48 := by
    rw [betaStarQ_def]; dsimp only
    rw [show (((5 : ℕ) : ℤ) + 1) / 2 - ((3 : ℕ) : ℤ) = 0 by decide,
      show (((3 : ℕ) : ℤ) - 1) / 2 = 1 by decide,
      show (((3 : ℕ) : ℤ) - 2) / 2 = 0 by decide]
    have hfilt : (Finset.Icc 1 (0 + 3 * (1 : ℤ)).toNat).filter
        (fun n : ℕ ↦ (n : ℤ) ≡ 0 [ZMOD 3]) = {3} := by decide
    rw [mod3Sum_of_le_zero _ (by decide), mod3Sum_def, hfilt, Finset.sum_singleton,
      mod3Sum_of_le_zero _ (by decide), betaWeight1_def]
    norm_num
  refine ⟨by decide, by decide, by norm_num, ⟨0, by norm_num⟩, hsum, by rw [hq, hidx], ?_⟩
  rw [hsum, hq, hidx]; linarith

/-- Companion disproof for the unparenthesized exponent `(-1)^{n - 1/2}` at `n = 1`
(`1 = 3 * 0 + 1 > 0`): the real binomial sum equals `1`, whereas literal complex exponentiation
`(-1 : ℂ) ^ (1 - 1 / 2)` yields imaginary part `1 / 5 ≠ 0`. -/
theorem oddeq_unparenthesized_exponent_counterexample :
    (∑ i ∈ Finset.range (0 + 1),
        (1 / ((1 : ℝ) - (i : ℝ))) * ((1 : ℕ).choose i : ℝ) * (2 : ℝ) ^ i) = 1 ∧
      ((1 / ((1 : ℂ) + 3 / 2)) *
        ((2 : ℂ) ^ (1 : ℕ) + (1 / 2 : ℂ) * (-1 : ℂ) ^ ((1 : ℂ) - 1 / 2))).im = 1 / 5 := by
  refine ⟨by simp, ?_⟩
  have hcpow : (-1 : ℂ) ^ ((1 : ℂ) - 1 / 2) = Complex.I := by
    rw [show (1 : ℂ) - 1 / 2 = (1 / 2 : ℂ) by norm_num, Complex.cpow_def_of_ne_zero (by norm_num),
      Complex.log_neg_one,
      show (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I]
    simp
  rw [hcpow]
  simp only [pow_one, one_div, Complex.mul_im, Complex.add_im, Complex.inv_im, Complex.add_re,
    Complex.normSq_apply, Complex.I_im, mul_one, Complex.I_re, mul_zero]
  norm_num

end BetaEvalErrata

/-! ### Section 7: Step-6 Recurrences, Upper Bounds, and Numerical Table (`main.tex` L980–1003) -/

section BetaBoundsErrata

/-- Companion disproof for the printed `f_2(n)` indicator in `main.tex` L980: at `n = 1`,
`betaStepF2 1 = -1 / 4`, whereas using `1_{2 ∣ n}` on both terms gives `-1 / 5 ≠ -1 / 4`. -/
theorem betaStepF2_printed_indicator_counterexample :
    betaStepF2 1 = -1 / 4 ∧
      -(1 / (2 * ((1 : ℝ) + 3 / 2))) -
        (if 2 ∣ (1 : ℕ) then (-1 : ℝ) ^ ((1 : ℕ) / 2) /
          (4 * ((1 : ℝ) + 3 / 2) * (2 : ℝ) ^ 1) else 0) +
        (if 2 ∣ (1 : ℕ) then (-1 : ℝ) ^ (((1 : ℕ) - 1) / 2) /
          (4 * ((1 : ℝ) + 3 / 2) * (2 : ℝ) ^ 1) else 0) +
        (if 3 ∣ (1 : ℕ) then 3 / (4 * ((1 : ℝ) + 3 / 2) * (2 : ℝ) ^ (2 * 1 / 3)) else 0) =
          -1 / 5 := by
  refine ⟨?_, by norm_num⟩
  rw [betaStepF2_def, betaWeight2_def]; norm_num

/-- Companion disproof for the printed step-6 recurrences (`main.tex` L985, L987), which omit the
`1 / 2` prefactor and `- f_3(t - 6)` term: counterexamples at `t = 8` (even) and `t = 7` (odd). -/
theorem betaStar_printed_recurrence_counterexample :
    betaStar 8 ≠
        betaStar 2 +
          (betaStepF1 2 + betaStepF1 3 + betaStepF2 2 + betaStepF2 0 + betaStepF3 8) ∧
      betaStar 7 ≠
        betaStar 1 +
          (betaStepF1 3 + betaStepF1 1 + betaStepF2 0 + betaStepF2 1 + betaStepF3 7) := by
  have hf1_2 : betaStepF1 2 = 3 / 8 := by rw [betaStepF1_def, betaWeight1_def]; norm_num
  have hf1_3 : betaStepF1 3 = 7 / 24 := by rw [betaStepF1_def, betaWeight1_def]; norm_num
  have hf1_1 : betaStepF1 1 = 1 / 2 := by rw [betaStepF1_def, betaWeight1_def]; norm_num
  have hf2_2 : betaStepF2 2 = -1 / 8 := by rw [betaStepF2_def, betaWeight2_def]; norm_num
  have hf2_1 : betaStepF2 1 = -1 / 4 := by rw [betaStepF2_def, betaWeight2_def]; norm_num
  have hf3_2 : betaStepF3 2 = Real.log 2 := by
    rw [betaStepF3_of_not_dvd (by decide), betaLogIntegral_def, ← log_two_add_sum_eq_integral 0]
    simp
  have hf3_1 : betaStepF3 1 = Real.log 2 := by
    rw [betaStepF3_of_not_dvd (by decide), betaLogIntegral_def, ← log_two_add_sum_eq_integral 0]
    simp
  have hf3_8 : betaStepF3 8 = Real.log 2 - 5 / 8 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [betaStepF3_of_not_dvd (by decide), betaLogIntegral_def, ← log_two_add_sum_eq_integral 2,
      hIcc, Finset.sum_pair (by decide)]
    norm_num; ring
  have hf3_7 : betaStepF3 7 = Real.log 2 - 5 / 8 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [betaStepF3_of_not_dvd (by decide), betaLogIntegral_def, ← log_two_add_sum_eq_integral 2,
      hIcc, Finset.sum_pair (by decide)]
    norm_num; ring
  refine ⟨fun h8 ↦ ?_, fun h7 ↦ ?_⟩
  · have hrec := betaStar_recurrence_even (by decide : 8 ≤ 8) (by decide : Even 8)
    norm_num at hrec
    rw [hrec, hf1_2, hf1_3, hf2_2, betaStepF2_zero, hf3_8, hf3_2] at h8
    linarith [Real.log_two_gt_d9]
  · have hrec := betaStar_recurrence_odd (by decide : 7 ≤ 7) (by decide : Odd 7)
    norm_num at hrec
    rw [hrec, hf1_3, hf1_1, betaStepF2_zero, hf2_1, hf3_7, hf3_1] at h7
    linarith [Real.log_two_gt_d9]

/-- Companion disproof for the `f_1(n) + f_2(n - 3)` upper bound at `n = 6`:
`betaStepF1 6 + betaStepF2 3 = 5 / 128 > 1 / 128`, exceeding the printed upper bound. -/
theorem bound2_at_six_counterexample :
    betaStepF1 6 + betaStepF2 3 = 5 / 128 ∧
      5 / (4 * ((6 : ℝ) - 3 / 2) * (2 : ℝ) ^ (6 : ℕ)) +
        1 / (4 * ((6 : ℝ) - 3 / 2) * (2 : ℝ) ^ ((6 : ℝ) * 2 / 3)) = 1 / 128 ∧
      ¬ (betaStepF1 6 + betaStepF2 3 ≤
        5 / (4 * ((6 : ℝ) - 3 / 2) * (2 : ℝ) ^ (6 : ℕ)) +
          1 / (4 * ((6 : ℝ) - 3 / 2) * (2 : ℝ) ^ ((6 : ℝ) * 2 / 3))) := by
  have h1 : betaStepF1 6 = 13 / 128 := by rw [betaStepF1_def, betaWeight1_def]; norm_num
  have h2 : betaStepF2 3 = -1 / 16 := by rw [betaStepF2_def, betaWeight2_def]; norm_num
  have hrhs : 5 / (4 * ((6 : ℝ) - 3 / 2) * (2 : ℝ) ^ (6 : ℕ)) +
      1 / (4 * ((6 : ℝ) - 3 / 2) * (2 : ℝ) ^ ((6 : ℝ) * 2 / 3)) = 1 / 128 := by
    rw [show (6 : ℝ) * 2 / 3 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  refine ⟨by rw [h1, h2]; norm_num, hrhs, fun hle ↦ ?_⟩
  rw [h1, h2, hrhs] at hle; norm_num at hle

/-- Companion disproof for the `f_3(t)` integral upper bound at `t = 1`: the printed middle
numerator `(1 / 2)^{t/3} - 1` is strictly negative at `t = 1`, whereas
`betaStepF3 1 = log 2 > 0`. -/
theorem bound3_at_one_counterexample :
    (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) - 1 < 0 ∧ 0 < betaStepF3 1 ∧
      ¬ (betaStepF3 1 ≤ ∫ x in (1 / 2 : ℝ)..1, ((1 / 2 : ℝ) ^ ((1 : ℝ) / 3) - 1) / x) := by
  have hneg : (1 / 2 : ℝ) ^ ((1 : ℝ) / 3) - 1 < 0 := by
    linarith [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 3)]
  have hf3 : betaStepF3 1 = Real.log 2 := by
    rw [betaStepF3_of_not_dvd (by decide), betaLogIntegral_def, ← log_two_add_sum_eq_integral 0]
    simp
  have hpos : 0 < betaStepF3 1 := by rw [hf3]; linarith [Real.log_two_gt_d9]
  refine ⟨hneg, hpos, fun hle ↦ ?_⟩
  have hint_nonneg : 0 ≤ ∫ x in (1 / 2 : ℝ)..1, -(((1 / 2 : ℝ) ^ ((1 : ℝ) / 3) - 1) / x) :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
      neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hneg.le (by linarith [hx.1]))
  rw [intervalIntegral.integral_neg] at hint_nonneg
  linarith

/-- Companion verification for the numerical value `0.30472711...` in `main.tex` L1003:
`betaStar 19 < 30473 / 100000` while `30485 / 100000 < betaStar 21`, showing that `0.30472711...`
is the value of `β*_19` rather than `β*_21`. -/
theorem betaStar_nineteen_and_twentyone_bounds :
    betaStar 19 < 30473 / 100000 ∧ 30485 / 100000 < betaStar 21 := by
  have hc1 : (6 : ℕ).choose 1 = 6 := by decide
  have hc2 : (6 : ℕ).choose 2 = 15 := by decide
  have hc3 : (6 : ℕ).choose 3 = 20 := by decide
  have hc4 : (6 : ℕ).choose 4 = 15 := by decide
  have hc5 : (6 : ℕ).choose 5 = 6 := by decide
  have hc6 : (6 : ℕ).choose 6 = 1 := by decide
  have h19 : betaStar 19 < 30473 / 100000 := by
    rw [betaStar_eq_odd (by decide : Odd 19)]
    have hd1 : (6 : ℤ) ∣ (((19 : ℕ) : ℤ) - 1) := ⟨3, by norm_num⟩
    have hd2 : ¬ (6 : ℤ) ∣ (((19 : ℕ) : ℤ) - 5) := by omega
    rw [ite_eq_left hd1, ite_eq_right hd2,
      mod3Sum_def, mod3Sum_def, mod3Sum_def, mod3Sum_def, mod3Sum_def, mod3Sum_def]
    have hs1 : (Finset.Icc 1 9).filter (fun n : ℕ ↦ (n : ℤ) ≡ 9 [ZMOD 3]) = {3, 6, 9} := by decide
    have hs2 : (Finset.Icc 1 6).filter (fun n : ℕ ↦ (n : ℤ) ≡ 9 [ZMOD 3]) = {3, 6} := by decide
    have hs3 : (Finset.Icc 1 7).filter (fun n : ℕ ↦ (n : ℤ) ≡ 7 [ZMOD 3]) = {1, 4, 7} := by decide
    have hlog : betaLogIntegral 6 =
        Real.log 2 + ∑ i ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
          ((6 : ℕ).choose i : ℝ) * (-1 : ℝ) ^ i / (i : ℝ) * (1 - (1 / 2 : ℝ) ^ i) := by
      rw [betaLogIntegral_def, ← log_two_add_sum_eq_integral 6,
        show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
    rw [show ((((19 : ℕ) : ℤ) - 1) / 2).toNat = 9 by decide,
      show ((((19 : ℕ) : ℤ) - 1) / 2 - 3).toNat = 6 by decide,
      show ((((19 : ℕ) : ℤ) - 5) / 2).toNat = 7 by decide,
      show (((19 : ℕ) : ℤ) - 1) / 2 = 9 by decide,
      show (((19 : ℕ) : ℤ) - 5) / 2 = 7 by decide,
      show (19 + 2) / 3 - 1 = 6 by decide, hs1, hs2, hs3, hlog]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, betaWeight1_def, betaWeight2_def]
    rw [hc1, hc2, hc3, hc4, hc5, hc6]
    norm_num; linarith [Real.log_two_lt_d9]
  have h21 : 30485 / 100000 < betaStar 21 := by
    rw [betaStar_eq_odd (by decide : Odd 21)]
    have hd1 : ¬ (6 : ℤ) ∣ (((21 : ℕ) : ℤ) - 1) := by omega
    have hd2 : ¬ (6 : ℤ) ∣ (((21 : ℕ) : ℤ) - 5) := by omega
    rw [ite_eq_right hd1, ite_eq_right hd2,
      mod3Sum_def, mod3Sum_def, mod3Sum_def, mod3Sum_def, mod3Sum_def, mod3Sum_def]
    have hs1 : (Finset.Icc 1 10).filter (fun n : ℕ ↦ (n : ℤ) ≡ 10 [ZMOD 3]) = {1, 4, 7, 10} := by
      decide
    have hs2 : (Finset.Icc 1 7).filter (fun n : ℕ ↦ (n : ℤ) ≡ 10 [ZMOD 3]) = {1, 4, 7} := by decide
    have hs3 : (Finset.Icc 1 8).filter (fun n : ℕ ↦ (n : ℤ) ≡ 8 [ZMOD 3]) = {2, 5, 8} := by decide
    rw [show ((((21 : ℕ) : ℤ) - 1) / 2).toNat = 10 by decide,
      show ((((21 : ℕ) : ℤ) - 1) / 2 - 3).toNat = 7 by decide,
      show ((((21 : ℕ) : ℤ) - 5) / 2).toNat = 8 by decide,
      show (((21 : ℕ) : ℤ) - 1) / 2 = 10 by decide,
      show (((21 : ℕ) : ℤ) - 5) / 2 = 8 by decide, hs1, hs2, hs3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, betaWeight1_def, betaWeight2_def]
    norm_num
  exact ⟨h19, h21⟩

/-- Companion disproof for the fixed-`t` tail summand printed in `main.tex` L999 and L1006:
summing `(2 * log 2) / 2^(t/3)` over `n : ℕ` with `t` held fixed has a strictly positive constant
term and is therefore not summable, whereas replacing `t` by `n` yields a summable geometric
series. -/
theorem section6_tail_fixed_t_not_summable (t : ℕ) :
    0 < (2 * Real.log 2) / (2 : ℝ) ^ ((t : ℝ) / 3) ∧
      ¬ Summable (fun _ : ℕ ↦ (2 * Real.log 2) / (2 : ℝ) ^ ((t : ℝ) / 3)) ∧
      Summable (fun n : ℕ ↦ (2 * Real.log 2) / (2 : ℝ) ^ ((n : ℝ) / 3)) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < (2 * Real.log 2) / (2 : ℝ) ^ ((t : ℝ) / 3) := by positivity
  refine ⟨hpos, ?_, ?_⟩
  · intro hsum
    have h0 : (2 * Real.log 2) / (2 : ℝ) ^ ((t : ℝ) / 3) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero
    exact hpos.ne' h0
  · set r : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
    have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    refine ((summable_geometric_of_lt_one hr0 hr1).mul_left (2 * Real.log 2)).congr fun n ↦ ?_
    dsimp only [r]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), neg_mul, Real.rpow_neg (by norm_num),
      ← div_eq_mul_inv]
    congr 2; ring

end BetaBoundsErrata

/-! ### Section 8: Section 7 Limit Identities (`main.tex` L1071, L1112) and Section 1
(L205, Figure 2 L228) -/

section BetaLimitErrata

/-- Companion disproof for the sign error in `g_2(2)` (`main.tex` L1071): the series `betaLimitG2 2`
is strictly negative (its `n = 2` term `-1 / 8` dominates the remaining tail), whereas the printed
right-hand side `+(1 / 6) * (log(5/4) - log(√13/4) + √3 * arctan(√3/7))` is strictly positive. -/
theorem betaLimitG2_two_sign_counterexample :
    betaLimitG2 2 < 0 ∧
      0 < (1 / 6 : ℝ) * (Real.log (5 / 4) - Real.log (Real.sqrt 13 / 4) +
            Real.sqrt 3 * Real.arctan (Real.sqrt 3 / 7)) ∧
      betaLimitG2 2 ≠ (1 / 6 : ℝ) * (Real.log (5 / 4) - Real.log (Real.sqrt 13 / 4) +
            Real.sqrt 3 * Real.arctan (Real.sqrt 3 / 7)) := by
  have hg2_neg : betaLimitG2 2 < 0 := by
    let f : ℕ → ℝ := fun n ↦
      if 0 < n ∧ n % 3 = 2 % 3 ∧ 2 ∣ n then (-1 : ℝ) ^ (n / 2) / ((n : ℝ) * (2 : ℝ) ^ n) else 0
    have hsum : Summable f := summable_betaLimitG2 2
    have hsplit : betaLimitG2 2 = (∑ n ∈ Finset.range 5, f n) + ∑' m : ℕ, f (m + 5) := by
      rw [betaLimitG2_def, ← hsum.sum_add_tsum_nat_add 5]
    have hhead : ∑ n ∈ Finset.range 5, f n = -1 / 8 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, f]
      norm_num
    have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 5)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right
        ((1 / 2 : ℝ) ^ 5)).congr fun m ↦ (pow_add _ _ _).symm
    have htail_le : ∑' m : ℕ, f (m + 5) ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 5) := by
      refine Summable.tsum_le_tsum (fun m ↦ ?_) (hsum.comp_injective (add_left_injective 5)) hgeom
      dsimp only [f]
      split_ifs with h
      · have hle1 : (-1 : ℝ) ^ ((m + 5) / 2) ≤ 1 := (le_abs_self _).trans (by simp)
        have hden : (2 : ℝ) ^ (m + 5) ≤ ((m + 5 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 5) :=
          le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ m + 5))
        calc (-1 : ℝ) ^ ((m + 5) / 2) / (((m + 5 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 5))
            ≤ 1 / (((m + 5 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 5)) :=
              div_le_div_of_nonneg_right hle1 (by positivity)
          _ ≤ 1 / (2 : ℝ) ^ (m + 5) := one_div_le_one_div_of_le (by positivity) hden
          _ = (1 / 2 : ℝ) ^ (m + 5) := by rw [one_div_pow]
      · positivity
    have hgeom_val : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 5) = 1 / 16 := by
      have h1 : (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 5)) =
          fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ 5 := funext fun m ↦ pow_add _ _ _
      rw [h1, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hrhs_pos : 0 < (1 / 6 : ℝ) * (Real.log (5 / 4) - Real.log (Real.sqrt 13 / 4) +
      Real.sqrt 3 * Real.arctan (Real.sqrt 3 / 7)) := by
    have hlog : Real.log (Real.sqrt 13 / 4) < Real.log (5 / 4) := by
      refine Real.log_lt_log (by positivity) ?_
      have hsq : Real.sqrt 13 < 5 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have harc : 0 < Real.sqrt 3 * Real.arctan (Real.sqrt 3 / 7) :=
      mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.arctan_pos.mpr (by positivity))
    linarith
  exact ⟨hg2_neg, hrhs_pos, ne_of_lt (hg2_neg.trans hrhs_pos)⟩

/-- Companion disproof for the omitted `-1 / 6` prefactor in `main.tex` L1112:
at `w = 2 + 2 i`, the real part of `(2 i) cot⁻¹(w) + 2 coth⁻¹(w)` equals `+Real.log (13 / 5) > 0`,
whereas `-(1 / 6) * Real.log (13 / 5) < 0`. -/
theorem hypergeom_cot_coth_sign_counterexample :
    let w : ℂ := 2 + 2 * Complex.I
    let expr : ℂ :=
      (2 * Complex.I) * (-(Complex.I / 2) * Complex.log ((w + Complex.I) / (w - Complex.I))) +
        2 * ((1 / 2) * Complex.log ((w + 1) / (w - 1)))
    expr.re = Real.log (13 / 5) ∧ 0 < expr.re ∧ -(1 / 6 : ℝ) * Real.log (13 / 5) < 0 ∧
      expr.re ≠ -(1 / 6 : ℝ) * Real.log (13 / 5) := by
  intro w expr
  have hexpr : expr =
      Complex.log ((w + Complex.I) / (w - Complex.I)) + Complex.log ((w + 1) / (w - 1)) := by
    dsimp only [expr]; ring_nf; rw [Complex.I_sq]; ring
  have hn1 : ‖(w + Complex.I) / (w - Complex.I)‖ ^ 2 = 13 / 5 := by
    rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
      show Complex.normSq (w + Complex.I) = 13 by
        dsimp only [w]; rw [Complex.normSq_apply]; simp; norm_num,
      show Complex.normSq (w - Complex.I) = 5 by
        dsimp only [w]; rw [Complex.normSq_apply]; simp; norm_num]
  have hn2 : ‖(w + 1) / (w - 1)‖ ^ 2 = 13 / 5 := by
    rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
      show Complex.normSq (w + 1) = 13 by
        dsimp only [w]; rw [Complex.normSq_apply]; simp; norm_num,
      show Complex.normSq (w - 1) = 5 by
        dsimp only [w]; rw [Complex.normSq_apply]; simp; norm_num]
  have hp1 : 0 < ‖(w + Complex.I) / (w - Complex.I)‖ := by
    by_contra! hle
    have h0 : ‖(w + Complex.I) / (w - Complex.I)‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hn1; norm_num at hn1
  have hp2 : 0 < ‖(w + 1) / (w - 1)‖ := by
    by_contra! hle
    have h0 : ‖(w + 1) / (w - 1)‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0] at hn2; norm_num at hn2
  have hprod : ‖(w + Complex.I) / (w - Complex.I)‖ * ‖(w + 1) / (w - 1)‖ = 13 / 5 :=
    (sq_eq_sq₀ (mul_nonneg hp1.le hp2.le) (by norm_num)).mp (by rw [mul_pow, hn1, hn2]; ring)
  have hre_eq : expr.re = Real.log (13 / 5) := by
    rw [hexpr, Complex.add_re, Complex.log_re, Complex.log_re,
      ← Real.log_mul hp1.ne' hp2.ne', hprod]
  have hlog_pos : 0 < Real.log (13 / 5) := Real.log_pos (by norm_num)
  refine ⟨hre_eq, by rw [hre_eq]; exact hlog_pos, by linarith, by rw [hre_eq]; linarith⟩

private lemma hasSum_inv_sub_inv_succ {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ ↦ 1 / (a + (k : ℝ)) - 1 / (a + ((k + 1 : ℕ) : ℝ))) (1 / a) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))]
  have hsum : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (1 / (a + (k : ℝ)) - 1 / (a + ((k + 1 : ℕ) : ℝ))) =
        1 / a - 1 / (a + (N : ℝ)) := fun N ↦ by
    simpa using Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (a + (k : ℝ))) N
  simp_rw [hsum]
  have ht : Filter.Tendsto (fun N : ℕ ↦ 1 / (a + (N : ℝ))) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_left Filter.atTop a tendsto_natCast_atTop_atTop)
  simpa using tendsto_const_nhds.sub ht

private lemma pow_two_ge_linear {n : ℕ} (hn : 20 ≤ n) :
    (4000 : ℝ) * ((n : ℝ) + 2) ≤ (2 : ℝ) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ, Nat.cast_succ]
    have hm' : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith

private lemma stepF_add_ge_of_ge_twenty {n : ℕ} (hn : 20 ≤ n) :
    (1499 / 2000 : ℝ) / ((n : ℝ) * ((n : ℝ) + 3 / 2)) ≤ betaStepF1 n + betaStepF2 n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow : (4000 : ℝ) * ((n : ℝ) + 2) ≤ (2 : ℝ) ^ n := pow_two_ge_linear hn
  have hw1 : betaWeight1 n ≤ 1 / 2 + 1 / (2 : ℝ) ^ n := by
    rw [betaWeight1_def]
    have h2 : (if 2 ∣ n then (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0) ≤ 1 / (2 : ℝ) ^ n := by
      split_ifs
      · exact div_le_div_of_nonneg_right ((le_abs_self _).trans (by simp)) (by positivity)
      · positivity
    have h3 : 0 ≤ (if 3 ∣ n then (3 / 2 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0) := by
      split_ifs <;> positivity
    linarith
  have hw2 : betaWeight2 n ≤ 1 / 2 + 1 / (2 : ℝ) ^ n := by
    rw [betaWeight2_def]
    have h2a : (if 2 ∣ n then (1 / 4 : ℝ) * (-1 : ℝ) ^ (n / 2) / (2 : ℝ) ^ n else 0) ≤
        (1 / 4 : ℝ) / (2 : ℝ) ^ n := by
      split_ifs
      · refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : (-1 : ℝ) ^ (n / 2) ≤ 1 := (le_abs_self _).trans (by simp)
        linarith
      · positivity
    have h2b : (if 2 ∣ n - 1 then (1 / 4 : ℝ) * (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ n else 0) ≤
        (1 / 4 : ℝ) / (2 : ℝ) ^ n := by
      split_ifs
      · refine div_le_div_of_nonneg_right ?_ (by positivity)
        have : (-1 : ℝ) ^ ((n - 1) / 2) ≤ 1 := (le_abs_self _).trans (by simp)
        linarith
      · positivity
    have h3 : 0 ≤ (if 3 ∣ n then (3 / 4 : ℝ) / (2 : ℝ) ^ (2 * n / 3) else 0) := by
      split_ifs <;> positivity
    have hq : (1 / 4 : ℝ) / (2 : ℝ) ^ n + (1 / 4 : ℝ) / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ n := by
      have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      field_simp; linarith
    linarith
  have h1 : (1 / 2 - 1 / (2 : ℝ) ^ n) / (n : ℝ) ≤ betaStepF1 n := by
    rw [betaStepF1_def]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
  have h2 : -(1 / 2 + 1 / (2 : ℝ) ^ n) / ((n : ℝ) + 3 / 2) ≤ betaStepF2 n := by
    rw [betaStepF2_def, ite_eq_right (by omega : n ≠ 0), neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right hw2 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 3 / 2))
  have herr : 2 / ((n : ℝ) * (2 : ℝ) ^ n) ≤ (1 / 2000 : ℝ) / ((n : ℝ) * ((n : ℝ) + 3 / 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hdiff : (1 / 2 - 1 / (2 : ℝ) ^ n) / (n : ℝ) +
      -(1 / 2 + 1 / (2 : ℝ) ^ n) / ((n : ℝ) + 3 / 2) ≥
      (3 / 4 : ℝ) / ((n : ℝ) * ((n : ℝ) + 3 / 2)) - 2 / ((n : ℝ) * (2 : ℝ) ^ n) := by
    have hle : 1 / (((n : ℝ) + 3 / 2) * (2 : ℝ) ^ n) ≤ 1 / ((n : ℝ) * (2 : ℝ) ^ n) :=
      one_div_le_one_div_of_le (by positivity)
        (by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n])
    have halg : (1 / 2 - 1 / (2 : ℝ) ^ n) / (n : ℝ) +
        -(1 / 2 + 1 / (2 : ℝ) ^ n) / ((n : ℝ) + 3 / 2) =
        (3 / 4 : ℝ) / ((n : ℝ) * ((n : ℝ) + 3 / 2)) -
          1 / ((n : ℝ) * (2 : ℝ) ^ n) - 1 / (((n : ℝ) + 3 / 2) * (2 : ℝ) ^ n) := by
      have h1' : (n : ℝ) ≠ 0 := hn_pos.ne'
      have h2' : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
      have h3' : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h1', h2', h3']; ring
    have h2eq : 2 / ((n : ℝ) * (2 : ℝ) ^ n) =
        1 / ((n : ℝ) * (2 : ℝ) ^ n) + 1 / ((n : ℝ) * (2 : ℝ) ^ n) := by ring
    linarith
  have hcomb : (1499 / 2000 : ℝ) / ((n : ℝ) * ((n : ℝ) + 3 / 2)) =
      (3 / 4 : ℝ) / ((n : ℝ) * ((n : ℝ) + 3 / 2)) -
        (1 / 2000 : ℝ) / ((n : ℝ) * ((n : ℝ) + 3 / 2)) := by ring
  linarith

private lemma tail_stepF_ge (r N : ℕ) (hN : 20 ≤ N) (hmod : (N + 2) % 3 = r % 3) :
    (1499 / 18000 : ℝ) * (1 / (((N + 2 : ℕ) : ℝ) / 3)) ≤
      ∑' m : ℕ,
        if 0 < m + N ∧ (m + N) % 3 = r % 3 then betaStepF1 (m + N) + betaStepF2 (m + N) else 0 := by
  set a : ℝ := ((N + 2 : ℕ) : ℝ) / 3
  have ha : 0 < a := by dsimp only [a]; positivity
  have hs : HasSum
      (fun k : ℕ ↦ (1499 / 18000 : ℝ) * (1 / (a + (k : ℝ)) - 1 / (a + ((k + 1 : ℕ) : ℝ))))
      ((1499 / 18000 : ℝ) * (1 / a)) :=
    (hasSum_inv_sub_inv_succ ha).mul_left (1499 / 18000 : ℝ)
  have hinj : Function.Injective (fun k : ℕ ↦ 3 * k + 2) := fun x y h ↦ by dsimp at h; omega
  have hsumN : Summable (fun m : ℕ ↦
      if 0 < m + N ∧ (m + N) % 3 = r % 3 then betaStepF1 (m + N) + betaStepF2 (m + N) else 0) :=
    (summable_betaLimitG_stepF r).comp_injective (add_left_injective N)
  have hsumK : Summable (fun k : ℕ ↦
      if 0 < 3 * k + 2 + N ∧ (3 * k + 2 + N) % 3 = r % 3 then
        betaStepF1 (3 * k + 2 + N) + betaStepF2 (3 * k + 2 + N)
      else 0) :=
    hsumN.comp_injective hinj
  have hsub :
      (∑' k : ℕ,
        if 0 < 3 * k + 2 + N ∧ (3 * k + 2 + N) % 3 = r % 3 then
          betaStepF1 (3 * k + 2 + N) + betaStepF2 (3 * k + 2 + N)
        else 0) ≤
      ∑' m : ℕ,
        if 0 < m + N ∧ (m + N) % 3 = r % 3 then betaStepF1 (m + N) + betaStepF2 (m + N) else 0 := by
    refine Summable.tsum_le_tsum_of_inj (fun k ↦ 3 * k + 2) hinj (fun m _ ↦ ?_) (fun _ ↦ le_rfl)
      hsumK hsumN
    split_ifs
    · exact (by positivity : (0 : ℝ) ≤ (1499 / 2000 : ℝ) / (((m + N : ℕ) : ℝ) *
        (((m + N : ℕ) : ℝ) + 3 / 2))).trans (stepF_add_ge_of_ge_twenty (by omega))
    · exact le_rfl
  refine le_trans ?_ hsub
  rw [← hs.tsum_eq]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) hs.summable hsumK
  have hcond : 0 < 3 * k + 2 + N ∧ (3 * k + 2 + N) % 3 = r % 3 := by omega
  rw [ite_eq_left hcond]
  refine le_trans ?_ (stepF_add_ge_of_ge_twenty (by omega))
  have hcast : ((3 * k + 2 + N : ℕ) : ℝ) = 3 * (a + (k : ℝ)) := by
    dsimp only [a]; push_cast; ring
  rw [hcast]
  have h1 : 0 < a + (k : ℝ) := by positivity
  have h2 : 0 < a + ((k + 1 : ℕ) : ℝ) := by positivity
  have h3 : 0 < 3 * (a + (k : ℝ)) + 3 / 2 := by positivity
  rw [show 1 / (a + (k : ℝ)) - 1 / (a + ((k + 1 : ℕ) : ℝ)) =
    1 / ((a + (k : ℝ)) * (a + ((k + 1 : ℕ) : ℝ))) by
      field_simp [h1.ne', h2.ne']; push_cast; ring]
  rw [show (1499 / 18000 : ℝ) * (1 / ((a + (k : ℝ)) * (a + ((k + 1 : ℕ) : ℝ)))) =
    (1499 / 2000 : ℝ) / (9 * (a + (k : ℝ)) * (a + ((k + 1 : ℕ) : ℝ))) by
      field_simp [h1.ne', h2.ne']; ring]
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  push_cast; nlinarith

private lemma betaLogIntegral_333_le : betaLogIntegral 333 ≤ 1 / 10 ^ 9 := by
  rw [betaLogIntegral_def]
  have hle : ∫ x in (1 / 2 : ℝ)..1, (1 - x) ^ (333 : ℕ) / x ≤
      ∫ _ in (1 / 2 : ℝ)..1, (2 : ℝ) * (1 / 2 : ℝ) ^ (333 : ℕ) := by
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const ?_
    · exact (ContinuousOn.div ((continuous_const.sub continuous_id).pow 333).continuousOn
        continuous_id.continuousOn fun x hx ↦ by dsimp; linarith [hx.1]).intervalIntegrable_of_Icc
        (by norm_num)
    · intro x hx
      have h1 : (1 - x) ^ (333 : ℕ) ≤ (1 / 2 : ℝ) ^ (333 : ℕ) :=
        pow_le_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1]) 333
      have h2 : (1 - x) ^ (333 : ℕ) / x ≤ (1 - x) ^ (333 : ℕ) / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (pow_nonneg (by linarith [hx.2]) 333) (by norm_num) hx.1
      have h3 : (1 - x) ^ (333 : ℕ) / (1 / 2 : ℝ) = 2 * (1 - x) ^ (333 : ℕ) := by
        rw [div_eq_mul_inv, one_div, inv_inv, mul_comm]
      exact h2.trans (h3.le.trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  have hcancel : (1 - 1 / 2 : ℝ) * (2 * (1 / 2 : ℝ) ^ (333 : ℕ)) = (1 / 2 : ℝ) ^ (333 : ℕ) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← mul_assoc,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  have hpow : (1 / 2 : ℝ) ^ (333 : ℕ) ≤ (1 / 2 : ℝ) ^ (30 : ℕ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h30 : (1 / 2 : ℝ) ^ (30 : ℕ) < 1 / 10 ^ 9 := by norm_num
  exact hle.trans (hcancel.le.trans (hpow.trans h30.le))

/-- Companion disproof for the `t = 1000` entry in Figure 2 (`main.tex` L228): Figure 2 prints
`γ*_{1000} = 1.6366790000...`, whereas the true value satisfies `γ*_{1000} > 1.6370` (specifically
`γ*_{1000} ≈ 1.6370336619...`). -/
theorem gammaStar_thousand_counterexample :
    (16370 : ℝ) / 10000 < gammaStar 1000 ∧ ¬ (gammaStar 1000 < (16367 : ℝ) / 10000) := by
  have hlog52 : Real.log (5 / 2) < 9163 / 10000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9163 / 10000) 8
    have hpoly : (5 / 2 : ℝ) <
        ∑ i ∈ Finset.range 8, (9163 / 10000 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial]
      norm_num
    exact hpoly.trans_le hexp
  let g : ℕ → ℕ → ℝ := fun k n ↦
    if 0 < n ∧ n % 3 = k % 3 then betaStepF1 n + betaStepF2 n else 0
  have h2beta : 2 * betaStar 1000 =
      (∑ n ∈ Finset.range 499, g 0 n) + (∑ n ∈ Finset.range 500, g 1 n) +
        betaWeight2 499 / ((499 : ℝ) + 3 / 2) + betaLogIntegral 333 := by
    have hev := betaStar_eq_even (by omega : 2 ≤ 1000) ⟨500, rfl⟩
    have hd1 : (6 : ℤ) ∣ (((1000 : ℕ) : ℤ) - 4) := ⟨166, by norm_num⟩
    have hd2 : ¬ (6 : ℤ) ∣ (((1000 : ℕ) : ℤ) - 2) := by omega
    rw [ite_eq_left hd1, ite_eq_right hd2,
      show (((1000 : ℕ) : ℤ) / 2 - 2) = 498 by norm_num,
      show (((1000 : ℕ) : ℤ) / 2 - 1) = 499 by norm_num,
      show (((1000 : ℕ) : ℤ) / 2 - 4) = 496 by norm_num,
      show (1000 + 2) / 3 - 1 = 333 by omega] at hev
    have hsum0 :
        mod3Sum 498 498 (fun n ↦ 1 / (n : ℝ)) -
          mod3Sum 498 498 (fun n ↦ betaWeight1 n / (n : ℝ)) -
          mod3Sum 498 498 (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2)) =
        ∑ n ∈ Finset.range 499, g 0 n := by
      rw [mod3Sum_def, mod3Sum_def, mod3Sum_def, show (498 : ℤ).toNat = 498 by omega,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hset0 : (Finset.Icc 1 498).filter (fun n : ℕ ↦ (n : ℤ) ≡ 498 [ZMOD 3]) =
          (Finset.range 499).filter (fun n : ℕ ↦ 0 < n ∧ n % 3 = 0 % 3) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        have hmod : ((n : ℤ) ≡ (498 : ℤ) [ZMOD 3]) ↔ n % 3 = 0 := by
          change (n : ℤ) % 3 = (498 : ℤ) % 3 ↔ n % 3 = 0; omega
        rw [hmod]; omega
      rw [hset0, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [g]
      split_ifs with hn
      · rw [betaStepF1_def, betaStepF2_def, ite_eq_right (by omega : n ≠ 0)]; ring
      · rfl
    have hsum1 :
        mod3Sum 499 499 (fun n ↦ 1 / (n : ℝ)) -
          mod3Sum 499 499 (fun n ↦ betaWeight1 n / (n : ℝ)) -
          mod3Sum 499 496 (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2)) =
        (∑ n ∈ Finset.range 500, g 1 n) + betaWeight2 499 / ((499 : ℝ) + 3 / 2) := by
      have hset : (Finset.Icc 1 499).filter (fun n : ℕ ↦ (n : ℤ) ≡ 499 [ZMOD 3]) =
          insert 499 ((Finset.Icc 1 496).filter (fun n : ℕ ↦ (n : ℤ) ≡ 499 [ZMOD 3])) := by
        ext n
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
        have hmod : ((n : ℤ) ≡ (499 : ℤ) [ZMOD 3]) ↔ n % 3 = 1 := by
          change (n : ℤ) % 3 = (499 : ℤ) % 3 ↔ n % 3 = 1; omega
        rw [hmod]; omega
      have hnotmem : 499 ∉ (Finset.Icc 1 496).filter (fun n : ℕ ↦ (n : ℤ) ≡ 499 [ZMOD 3]) := by
        simp
      have hw2_split :
          mod3Sum 499 499 (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2)) =
            mod3Sum 499 496 (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2)) +
              betaWeight2 499 / ((499 : ℝ) + 3 / 2) := by
        rw [mod3Sum_def, mod3Sum_def, show (499 : ℤ).toNat = 499 by omega,
          show (496 : ℤ).toNat = 496 by omega, hset, Finset.sum_insert hnotmem, add_comm]
        norm_cast
      have hcomb :
          mod3Sum 499 499 (fun n ↦ 1 / (n : ℝ)) -
            mod3Sum 499 499 (fun n ↦ betaWeight1 n / (n : ℝ)) -
            mod3Sum 499 499 (fun n ↦ betaWeight2 n / ((n : ℝ) + 3 / 2)) =
          ∑ n ∈ Finset.range 500, g 1 n := by
        rw [mod3Sum_def, mod3Sum_def, mod3Sum_def, show (499 : ℤ).toNat = 499 by omega,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        have hset1 : (Finset.Icc 1 499).filter (fun n : ℕ ↦ (n : ℤ) ≡ 499 [ZMOD 3]) =
            (Finset.range 500).filter (fun n : ℕ ↦ 0 < n ∧ n % 3 = 1 % 3) := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
          have hmod : ((n : ℤ) ≡ (499 : ℤ) [ZMOD 3]) ↔ n % 3 = 1 := by
            change (n : ℤ) % 3 = (499 : ℤ) % 3 ↔ n % 3 = 1; omega
          rw [hmod]; omega
        rw [hset1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp only [g]
        split_ifs with hn
        · rw [betaStepF1_def, betaStepF2_def, ite_eq_right (by omega : n ≠ 0)]; ring
        · rfl
      linarith
    linarith
  have hsplit0 : betaLimitG 0 = (∑ n ∈ Finset.range 499, g 0 n) + ∑' m : ℕ, g 0 (m + 499) := by
    rw [betaLimitG_eq_tsum_stepF 0, ← (summable_betaLimitG_stepF 0).sum_add_tsum_nat_add 499]
  have hsplit1 : betaLimitG 1 = (∑ n ∈ Finset.range 500, g 1 n) + ∑' m : ℕ, g 1 (m + 500) := by
    rw [betaLimitG_eq_tsum_stepF 1, ← (summable_betaLimitG_stepF 1).sum_add_tsum_nat_add 500]
  have hGsum : betaLimitG 0 + betaLimitG 1 = (2 / 3 : ℝ) * Real.log (5 / 2) := by
    rw [betaLimitG_eq_third_log 0, betaLimitG_eq_third_log 1]; ring
  have htail0 : (1499 / 18000 : ℝ) * (1 / 167) ≤ ∑' m : ℕ, g 0 (m + 499) :=
    le_trans (by norm_num) (tail_stepF_ge 0 499 (by omega) (by omega))
  have htail1 : (1499 / 18000 : ℝ) * (1 / (502 / 3)) ≤ ∑' m : ℕ, g 1 (m + 500) :=
    le_trans (by norm_num) (tail_stepF_ge 1 500 (by omega) (by omega))
  have hw499 : betaWeight2 499 / ((499 : ℝ) + 3 / 2) ≤ 1 / 1001 := by
    have hw : betaWeight2 499 ≤ 1 / 2 := by
      rw [betaWeight2_def, ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
      have hodd : (-1 : ℝ) ^ (498 / 2) = -1 := by
        rw [show (498 / 2 : ℕ) = 2 * 124 + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow]
        norm_num
      rw [show (499 - 1 : ℕ) = 498 by omega, hodd]
      have hneg : (1 / 4 : ℝ) * (-1) / (2 : ℝ) ^ (499 : ℕ) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (by positivity)
      simp only [add_zero, sub_zero]
      exact add_le_of_nonpos_right hneg.le
    have hden : ((499 : ℝ) + 3 / 2) = 1001 / 2 := by norm_num
    rw [hden]; linarith
  have hint333 : betaLogIntegral 333 ≤ 1 / 10 ^ 9 := betaLogIntegral_333_le
  have h2b_lt : 2 * betaStar 1000 < 10000 / 16370 := by
    linarith
  have hpos : 0 < 2 * betaStar 1000 := by
    linarith [betaStar_pos (by omega : 1 ≤ 1000)]
  have hgt : (16370 : ℝ) / 10000 < gammaStar 1000 := by
    rw [gammaStar_def, lt_div_iff₀ hpos]
    linarith
  exact ⟨hgt, by linarith⟩

/-- Companion verification for the limit-variable typo in `main.tex` L205 (`t → ∞` printed where
`n → ∞` is meant): for every fixed partition size `n : ℕ` and every `t > n`, both hook counts
`selfConjugateHookCount t n` and `oddDistinctHookCount t n` vanish identically, so the ratio
`a*_t(n) / b*_t(n)` cannot approach `1 / (2 β*_t)` as `t → ∞` at fixed `n`. -/
theorem ratio_limit_in_t_counterexample (n : ℕ) :
    ∀ t : ℕ, n < t →
      Nat.Partition.selfConjugateHookCount t n = 0 ∧ oddDistinctHookCount t n = 0 := by
  intro t ht
  have hzero : ∀ p : n.Partition, p.hookCount t = 0 := fun p ↦ by
    rw [Nat.Partition.hookCount_def, YoungDiagram.hookCount_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [YoungDiagram.mem_hookCells] at hc
    have hle := YoungDiagram.hookLength_le_card hc.1
    rw [YoungDiagram.card_ofPartition] at hle
    omega
  constructor
  · rw [Nat.Partition.selfConjugateHookCount_def]
    exact Finset.sum_eq_zero fun p _ ↦ hzero p
  · rw [oddDistinctHookCount_def]
    exact Finset.sum_eq_zero fun p _ ↦ hzero p

end BetaLimitErrata

end Papers.arxiv_2406_18480

end
