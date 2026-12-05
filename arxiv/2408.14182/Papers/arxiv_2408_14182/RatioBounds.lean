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

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Combinatorics.Enumerative.Bell

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2408_14182.AsymptoticForms
import Papers.arxiv_2408_14182.ExplicitBounds
import Papers.arxiv_2408_14182.FiniteBounds
import Papers.arxiv_2408_14182.Preliminaries
import Papers.arxiv_2408_14182.SpecialSequence

/-!
# Explicit Absolute Error Bounds for Ratios of Consecutive Bell Numbers

This module formalizes Section 5 of `arXiv:2408.14182`, proving Theorem 5.2:
for every integer $n \ge 1$,
$$\left|\frac{B_n}{B_{n - 1}} - e^{W_0(n)}\right| \le \frac{8}{7} \frac{1}{W_0(n)},$$
combining the certified initial range $1 \le n \le 742$ from `FiniteBounds` with the three-term
decomposition through $E_n q_n / (E_{n - 1} q_{n - 1})$ and $E_n / E_{n - 1}$ for $n \ge 743$
($W_0(n) \ge 5$).

## Main declarations

* `abs_bell_div_pred_sub_exp_lambertW_le`: Theorem 5.2 explicit consecutive
  Bell ratio bound for all $n \ge 1$.

## Source correspondence

* `Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`):
  - Introduction equation (line 207) and `\label{thm:B/B}` (Theorem 5.2, lines 964–995):
    `abs_bell_div_pred_sub_exp_lambertW_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14182

open Real

private lemma exp_five_gt_ratio : (148.412 : ℝ) < Real.exp 5 := by
  have he_gt : 2.71828 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp5 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul 1 5]
  rw [hexp5]
  exact lt_trans (by norm_num) (pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num))

private lemma self_div_exp_le_five_div_exp_five {w : ℝ} (hw : 5 ≤ w) :
    w / Real.exp w ≤ 5 / Real.exp 5 := by
  rw [div_le_div_iff₀ (Real.exp_pos w) (Real.exp_pos 5)]
  have hexp_split : Real.exp w = Real.exp 5 * Real.exp (w - 5) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : w ≤ 5 * (w - 5 + 1) := by linarith
  have h2 : w - 5 + 1 ≤ Real.exp (w - 5) := Real.add_one_le_exp (w - 5)
  rw [hexp_split]
  nlinarith [Real.exp_pos 5]

/-- Explicit absolute error bound on the ratio of consecutive Bell numbers: for every $n \ge 1$,
$$\left|\frac{B_n}{B_{n - 1}} - e^{W_0(n)}\right| \le \frac{8}{7} \frac{1}{W_0(n)}.$$ -/
theorem abs_bell_div_pred_sub_exp_lambertW_le {n : ℕ} (hn : 1 ≤ n) :
    |(Nat.bell n : ℝ) / (Nat.bell (n - 1) : ℝ) - Real.exp (Real.lambertW (n : ℝ))| ≤
      8 / 7 * (1 / Real.lambertW (n : ℝ)) := by
  by_cases hn_le : n ≤ 742
  · exact abs_bell_div_pred_sub_exp_lambertW_le_finite hn hn_le
  · have hn_ge : 743 ≤ n := by omega
    set m : ℕ := n - 1
    have hm_ge : 742 ≤ m := by omega
    have hmn : m + 1 = n := by omega
    have hm_succ_cast : (m : ℝ) + 1 = (n : ℝ) := by
      rw [← hmn]
      push_cast
      ring
    set w : ℝ := Real.lambertW (n : ℝ)
    set R : ℝ := Real.lambertW ((n : ℝ) + 1)
    have hw5 : 5 ≤ w := by
      have h := (five_le_lambertW_nat_add_one_iff m).mpr hm_ge
      rwa [hm_succ_cast] at h
    have hw_pos : 0 < w := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ge_cast : (743 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hw_le_R : w ≤ R := Real.lambertW_monoOn
      (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1)]))
      (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1)])) (by linarith)
    have hR5 : 5 ≤ R := hw5.trans hw_le_R
    have hexp5_gt : (148.412 : ℝ) < Real.exp 5 := exp_five_gt_ratio
    have hexp_neg_w_le : Real.exp (-w) ≤ (148.412 : ℝ)⁻¹ := by
      have h1 : Real.exp (-w) ≤ Real.exp (-(5 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg 5] at h1
      exact h1.trans (inv_anti₀ (by norm_num) hexp5_gt.le)
    obtain ⟨hEE_lo, hEE_hi⟩ := bellAsympE_div_sub_exp_bounds hn
    have hEE_pos : 0 < bellAsympE n / bellAsympE m :=
      div_pos (bellAsympE_pos n) (bellAsympE_pos m)
    have hEE_le_exp : bellAsympE n / bellAsympE m ≤ Real.exp w := by linarith
    have hterm3 : |bellAsympE n / bellAsympE m - Real.exp w| ≤ 1 / w := by
      change -1 / w ≤ bellAsympE n / bellAsympE m - Real.exp w at hEE_lo
      rw [neg_div] at hEE_lo
      rw [abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    have hqm_ge : 1 - Real.exp (-w) / 12 ≤ bellSeqQ m := by
      have h := one_sub_exp_neg_div_twelve_le_bellSeqQ (n := m) (by rwa [hm_succ_cast])
      rwa [hm_succ_cast] at h
    have hqm_ge_const : 1 - (148.412 : ℝ)⁻¹ / 12 ≤ bellSeqQ m := by linarith
    have hqm_pos : 0 < bellSeqQ m := by linarith
    have hqn_ge : 1 - Real.exp (-R) / 12 ≤ bellSeqQ n :=
      one_sub_exp_neg_div_twelve_le_bellSeqQ hR5
    have hqn_pos : 0 < bellSeqQ n := by
      have hexp_neg_R_le : Real.exp (-R) ≤ (148.412 : ℝ)⁻¹ :=
        (Real.exp_le_exp.mpr (by linarith)).trans hexp_neg_w_le
      linarith
    have hq_diff : |bellSeqQ n - bellSeqQ m| ≤ Real.exp (-w) / (10 * (n : ℝ)) := by
      have h := abs_bellSeqQ_succ_sub_le (n := m) (by rwa [hm_succ_cast])
      rwa [hmn, hm_succ_cast] at h
    have hterm2 :
        |(bellAsympE n * bellSeqQ n) / (bellAsympE m * bellSeqQ m) -
            bellAsympE n / bellAsympE m| ≤ 1 / (9 * (n : ℝ)) := by
      have hrew : (bellAsympE n * bellSeqQ n) / (bellAsympE m * bellSeqQ m) -
            bellAsympE n / bellAsympE m =
          (bellAsympE n / bellAsympE m) * ((bellSeqQ n - bellSeqQ m) / bellSeqQ m) := by
        field_simp [(bellAsympE_pos m).ne', hqm_pos.ne']
      rw [hrew, abs_mul, abs_of_pos hEE_pos, abs_div, abs_of_pos hqm_pos]
      have hq_div : |bellSeqQ n - bellSeqQ m| / bellSeqQ m ≤
          (Real.exp (-w) / (10 * (n : ℝ))) / (1 - (148.412 : ℝ)⁻¹ / 12) :=
        div_le_div₀ (by positivity) hq_diff (by norm_num) hqm_ge_const
      calc
        (bellAsympE n / bellAsympE m) * (|bellSeqQ n - bellSeqQ m| / bellSeqQ m)
            ≤ Real.exp w * ((Real.exp (-w) / (10 * (n : ℝ))) / (1 - (148.412 : ℝ)⁻¹ / 12)) :=
          mul_le_mul hEE_le_exp hq_div (by positivity) (Real.exp_pos w).le
        _ = (Real.exp w * Real.exp (-w)) /
              (10 * (1 - (148.412 : ℝ)⁻¹ / 12) * (n : ℝ)) := by ring
        _ = 1 / (10 * (1 - (148.412 : ℝ)⁻¹ / 12) * (n : ℝ)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ 1 / (9 * (n : ℝ)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith
    set rn : ℝ := (Nat.bell n : ℝ) / bellAsympE n
    set rm : ℝ := (Nat.bell m : ℝ) / bellAsympE m
    have hrm_err : |rm - 1| ≤ Real.exp (-w) / 11 := by
      have h := abs_bell_div_bellAsympE_sub_one_le_exp (n := m) (by omega)
      rwa [hm_succ_cast] at h
    have hrm_ge : 1 - (148.412 : ℝ)⁻¹ / 11 ≤ rm := by
      have h1 := (abs_sub_le_iff.mp hrm_err).2
      linarith
    have hrm_pos : 0 < rm := by linarith
    have hBm_pos : (0 : ℝ) < (Nat.bell m : ℝ) := by
      have hmul := mul_pos hrm_pos (bellAsympE_pos m)
      dsimp only [rm] at hmul
      rwa [div_mul_cancel₀ _ (bellAsympE_pos m).ne'] at hmul
    have hrn_q : |rn - bellSeqQ n| ≤ 1.6 * Real.exp (-2 * w) := by
      refine (abs_bell_div_bellAsympE_sub_bellSeqQ_le hn).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    have hrm_q : |bellSeqQ m - rm| ≤ 1.6 * Real.exp (-2 * w) := by
      rw [abs_sub_comm]
      have h := abs_bell_div_bellAsympE_sub_bellSeqQ_le (n := m) (by omega)
      rwa [hm_succ_cast] at h
    have hqn_div_qm_le : bellSeqQ n / bellSeqQ m ≤ 1 + 1 / 1000 := by
      have h1 : bellSeqQ n / bellSeqQ m = 1 + (bellSeqQ n - bellSeqQ m) / bellSeqQ m := by
        field_simp [hqm_pos.ne']
        ring
      have h2 : (bellSeqQ n - bellSeqQ m) / bellSeqQ m ≤
          |bellSeqQ n - bellSeqQ m| / bellSeqQ m :=
        div_le_div_of_nonneg_right (le_abs_self _) hqm_pos.le
      have h3 : |bellSeqQ n - bellSeqQ m| / bellSeqQ m ≤ 1 / 1000 := by
        calc
          |bellSeqQ n - bellSeqQ m| / bellSeqQ m
              ≤ (Real.exp (-w) / (10 * (n : ℝ))) / (1 - (148.412 : ℝ)⁻¹ / 12) :=
            div_le_div₀ (by positivity) hq_diff (by norm_num) hqm_ge_const
          _ ≤ ((148.412 : ℝ)⁻¹ / (10 * 743)) / (1 - (148.412 : ℝ)⁻¹ / 12) := by
            gcongr
          _ ≤ 1 / 1000 := by norm_num
      linarith
    have hterm1 :
        |(Nat.bell n : ℝ) / (Nat.bell m : ℝ) -
            (bellAsympE n * bellSeqQ n) / (bellAsympE m * bellSeqQ m)| ≤
          4 * Real.exp (-w) := by
      have hrew : (Nat.bell n : ℝ) / (Nat.bell m : ℝ) -
            (bellAsympE n * bellSeqQ n) / (bellAsympE m * bellSeqQ m) =
          ((bellAsympE n / bellAsympE m) / rm) *
            ((rn - bellSeqQ n) + (bellSeqQ n / bellSeqQ m) * (bellSeqQ m - rm)) := by
        dsimp only [rn, rm]
        field_simp [(bellAsympE_pos n).ne', (bellAsympE_pos m).ne', hBm_pos.ne', hqm_pos.ne']
        ring
      rw [hrew, abs_mul, abs_of_pos (div_pos hEE_pos hrm_pos)]
      have hinner : |(rn - bellSeqQ n) + (bellSeqQ n / bellSeqQ m) * (bellSeqQ m - rm)| ≤
          (2 + 1 / 1000) * (1.6 * Real.exp (-2 * w)) := by
        calc
          |(rn - bellSeqQ n) + (bellSeqQ n / bellSeqQ m) * (bellSeqQ m - rm)|
              ≤ |rn - bellSeqQ n| + |(bellSeqQ n / bellSeqQ m) * (bellSeqQ m - rm)| :=
            abs_add_le _ _
          _ = |rn - bellSeqQ n| + (bellSeqQ n / bellSeqQ m) * |bellSeqQ m - rm| := by
            rw [abs_mul, abs_of_pos (div_pos hqn_pos hqm_pos)]
          _ ≤ 1.6 * Real.exp (-2 * w) + (1 + 1 / 1000) * (1.6 * Real.exp (-2 * w)) :=
            add_le_add hrn_q (mul_le_mul hqn_div_qm_le hrm_q (abs_nonneg _) (by norm_num))
          _ = (2 + 1 / 1000) * (1.6 * Real.exp (-2 * w)) := by ring
      have hout : (bellAsympE n / bellAsympE m) / rm ≤
          Real.exp w / (1 - (148.412 : ℝ)⁻¹ / 11) :=
        div_le_div₀ (Real.exp_pos w).le hEE_le_exp (by norm_num) hrm_ge
      have hexp_comb : Real.exp w * Real.exp (-2 * w) = Real.exp (-w) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        ((bellAsympE n / bellAsympE m) / rm) *
            |(rn - bellSeqQ n) + (bellSeqQ n / bellSeqQ m) * (bellSeqQ m - rm)|
            ≤ (Real.exp w / (1 - (148.412 : ℝ)⁻¹ / 11)) *
                ((2 + 1 / 1000) * (1.6 * Real.exp (-2 * w))) :=
          mul_le_mul hout hinner (abs_nonneg _) (by positivity)
        _ = ((2 + 1 / 1000) * 1.6 / (1 - (148.412 : ℝ)⁻¹ / 11)) *
              (Real.exp w * Real.exp (-2 * w)) := by ring
        _ = ((2 + 1 / 1000) * 1.6 / (1 - (148.412 : ℝ)⁻¹ / 11)) * Real.exp (-w) := by
          rw [hexp_comb]
        _ ≤ 4 * Real.exp (-w) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos (-w)).le
    have htri : |(Nat.bell n : ℝ) / (Nat.bell m : ℝ) - Real.exp w| ≤
        |(Nat.bell n : ℝ) / (Nat.bell m : ℝ) -
            (bellAsympE n * bellSeqQ n) / (bellAsympE m * bellSeqQ m)| +
          |(bellAsympE n * bellSeqQ n) / (bellAsympE m * bellSeqQ m) -
              bellAsympE n / bellAsympE m| +
          |bellAsympE n / bellAsympE m - Real.exp w| := by
      have hsplit : (Nat.bell n : ℝ) / (Nat.bell m : ℝ) - Real.exp w =
          ((Nat.bell n : ℝ) / (Nat.bell m : ℝ) -
              (bellAsympE n * bellSeqQ n) / (bellAsympE m * bellSeqQ m)) +
            ((bellAsympE n * bellSeqQ n) / (bellAsympE m * bellSeqQ m) -
                bellAsympE n / bellAsympE m) +
            (bellAsympE n / bellAsympE m - Real.exp w) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hmul_w : w * Real.exp w = (n : ℝ) :=
      Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])
    have hsum_eq : 4 * Real.exp (-w) + 1 / (9 * (n : ℝ)) + 1 / w =
        (4 * (w / Real.exp w) + 1 / (9 * Real.exp w) + 1) * (1 / w) := by
      rw [Real.exp_neg, ← hmul_w]
      field_simp [hw_pos.ne', (Real.exp_pos w).ne']
    have hw_exp_le : w / Real.exp w ≤ 5 / Real.exp 5 := self_div_exp_le_five_div_exp_five hw5
    have hinv_exp_le : 1 / (9 * Real.exp w) ≤ 1 / (9 * Real.exp 5) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw5) (by norm_num))
    have hcoef_le : 4 * (w / Real.exp w) + 1 / (9 * Real.exp w) + 1 ≤ 8 / 7 := by
      have h1 : 5 / Real.exp 5 ≤ 5 / 148.412 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hexp5_gt.le
      have h2 : 1 / (9 * Real.exp 5) ≤ 1 / (9 * 148.412) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    calc
      |(Nat.bell n : ℝ) / (Nat.bell m : ℝ) - Real.exp w|
          ≤ 4 * Real.exp (-w) + 1 / (9 * (n : ℝ)) + 1 / w :=
        htri.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
      _ = (4 * (w / Real.exp w) + 1 / (9 * Real.exp w) + 1) * (1 / w) := hsum_eq
      _ ≤ 8 / 7 * (1 / w) := mul_le_mul_of_nonneg_right hcoef_le (by positivity)

end Papers.arxiv_2408_14182
