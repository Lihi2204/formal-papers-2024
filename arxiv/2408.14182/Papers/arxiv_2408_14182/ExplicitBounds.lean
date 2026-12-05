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

public import Papers.arxiv_2408_14182.AsymptoticForms
public import Papers.arxiv_2408_14182.SpecialSequence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Papers.arxiv_2408_14182.CauchyContour
import Papers.arxiv_2408_14182.FiniteBounds
import Papers.arxiv_2408_14182.SaddlePointJ1
import Papers.arxiv_2408_14182.TailContours

/-!
# Explicit Asymptotic Bounds and Relative-Error Limits for Bell Numbers

This module formalizes the main asymptotic bounds and convergence-rate limits from Section 4 of
`arXiv:2408.14182`:

* The second-order master inequality (`\label{thm:master}`, Theorem 4.1)
  $\left|\frac{B_n}{E_n} - q_n\right| \le 1.6 e^{-2 W_0(n + 1)}$ for all $n \ge 1$, proved both
  in terms of `bellSeqQ` and in expanded rational-exponential form.
* The first-order $E_n$ bounds (`\label{prop:main}`, Proposition 4.3):
  $\left|\frac{B_n}{E_n} - 1\right| \le \frac{e^{-W_0(n + 1)}}{11} \le \frac{1}{11} \frac{\ln n}{n}$
  for all $n \ge 11$, and $B_n \le E_n$ for all $n \ge 311$.
* Optimal relative-error asymptotics (`\label{cor:errorlim}`, Corollary 4.5)
  $\lim_{n \to \infty} \frac{n}{\ln n} \left(\frac{B_n}{E_n} - 1\right) =
   \lim_{n \to \infty} \frac{n}{\ln n} \left(\frac{B_n}{E_n^*} - 1\right) = -\frac{1}{12}$,
  together with the first-order asymptotic equivalences (`\label{eq:lovasz}` and Section 2.1)
  $\lim_{n \to \infty} \frac{B_n}{E_n} = \lim_{n \to \infty} \frac{B_n}{E_n^*} = 1$.
* Sharp two-sided bounds via $E_n^*$ (`\label{prop:main2}`, Theorem 4.6)
  $\left(1 - \frac{1}{5} \frac{\ln n}{n}\right) E_n^* \le B_n \le E_n^*$ for all $n \ge 2$.

## Main declarations

* `abs_bell_div_bellAsympE_sub_bellSeqQ_le`, `abs_bell_div_bellAsympE_sub_le`: Theorem 4.1
  second-order master bound for all $n \ge 1$.
* `bell_le_bellAsympE`, `exp_neg_lambertW_succ_div_eleven_le_log_div`,
  `abs_bell_div_bellAsympE_sub_one_le_exp`, `abs_bell_div_bellAsympE_sub_one_le_log_div`:
  Proposition 4.3 first-order $E_n$ bounds for $n \ge 11$ and $n \ge 311$.
* `tendsto_bell_div_bellAsympE_sub_one_mul_div_log`,
  `tendsto_bell_div_bellAsympEStar_sub_one_mul_div_log`, `tendsto_bell_div_bellAsympE`,
  `tendsto_bell_div_bellAsympEStar`: Corollary 4.5 relative-error limits and asymptotic
  equivalences.
* `bell_bounds_bellAsympEStar`, `bell_div_bellAsympEStar_bounds`: Theorem 4.6 two-sided $E_n^*$
  bounds for all $n \ge 2$.

## Source correspondence

* `Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`):
  - `\label{eq:lovasz}` (line 164) and Section 2.1 (line 265):
    `tendsto_bell_div_bellAsympE`, `tendsto_bell_div_bellAsympEStar`.
  - `\label{thm:master}` (Theorem 4.1, lines 703–738):
    `abs_bell_div_bellAsympE_sub_bellSeqQ_le`, `abs_bell_div_bellAsympE_sub_le`.
  - `\label{prop:main}` (Proposition 4.3, lines 740–754): `bell_le_bellAsympE`,
    `exp_neg_lambertW_succ_div_eleven_le_log_div`, `abs_bell_div_bellAsympE_sub_one_le_exp`,
    `abs_bell_div_bellAsympE_sub_one_le_log_div`.
  - `\label{aux1}` and `\label{cor:errorlim}` (Corollary 4.5, lines 791–797):
    `tendsto_bell_div_bellAsympE_sub_one_mul_div_log`,
    `tendsto_bell_div_bellAsympEStar_sub_one_mul_div_log`.
  - `\label{eq:mainintro}` (line 196) and `\label{prop:main2}` (Theorem 4.6, lines 799–817):
    `bell_bounds_bellAsympEStar`, `bell_div_bellAsympEStar_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14182

open Filter Real Set
open scoped Topology

/-! ### Second-order master bound -/

private lemma exp_five_gt : (148.412 : ℝ) < Real.exp 5 := by
  have he_gt : 2.71828 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp5 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul 1 5]
  rw [hexp5]
  exact lt_trans (by norm_num) (pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num))

/-- Second-order master bound on the Bell numbers via `bellSeqQ`: for every $n \ge 1$,
$$\left|\frac{B_n}{E_n} - q_n\right| \le 1.6 e^{-2 W_0(n + 1)}.$$ -/
theorem abs_bell_div_bellAsympE_sub_bellSeqQ_le {n : ℕ} (hn : 1 ≤ n) :
    |(Nat.bell n : ℝ) / bellAsympE n - bellSeqQ n| ≤
      1.6 * Real.exp (-2 * Real.lambertW ((n : ℝ) + 1)) := by
  by_cases hn_le : n ≤ 741
  · exact abs_bell_div_bellAsympE_sub_bellSeqQ_le_finite hn hn_le
  · have hn_ge : 742 ≤ n := by omega
    set R : ℝ := Real.lambertW ((n : ℝ) + 1)
    have hR : 5 ≤ R := (five_le_lambertW_nat_add_one_iff n).mpr hn_ge
    set ε : ℝ := (3 / 2 : ℝ) * Real.exp (-R / 4)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hε_lt_half : ε < 1 / 2 := three_halves_mul_exp_neg_div_four_lt_one_half hR
    have hε_lt_R : ε < R := by linarith
    have hE_ne : (bellAsympE n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (bellAsympE_pos n).ne'
    have hdeform := bell_eq_add_bellContour (n := n) hε_pos hε_lt_R
    have hsplit : (((Nat.bell n : ℝ) / bellAsympE n - bellSeqQ n : ℝ) : ℂ) =
        (bellContourJ1 n R ε / (bellAsympE n : ℂ) - (bellSeqQ n : ℂ)) +
          (bellContourJ2 n R ε + bellContourJ3 n R ε + bellContourJ4 n R ε) /
            (bellAsympE n : ℂ) := by
      push_cast
      rw [hdeform]
      field_simp [hE_ne]
      ring
    have hnorm_eq : |(Nat.bell n : ℝ) / bellAsympE n - bellSeqQ n| =
        ‖(((Nat.bell n : ℝ) / bellAsympE n - bellSeqQ n : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hsplit]
    have h1 := norm_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le_opt hR
    have h2 := norm_bellContourJ234_div_bellAsympE_le_opt hR
    calc
      ‖(bellContourJ1 n R ε / (bellAsympE n : ℂ) - (bellSeqQ n : ℂ)) +
          (bellContourJ2 n R ε + bellContourJ3 n R ε + bellContourJ4 n R ε) /
            (bellAsympE n : ℂ)‖
          ≤ ‖bellContourJ1 n R ε / (bellAsympE n : ℂ) - (bellSeqQ n : ℂ)‖ +
              ‖(bellContourJ2 n R ε + bellContourJ3 n R ε + bellContourJ4 n R ε) /
                (bellAsympE n : ℂ)‖ := norm_add_le _ _
      _ ≤ 1.55 * Real.exp (-2 * R) + 0.05 * Real.exp (-2 * R) := add_le_add h1 h2
      _ = 1.6 * Real.exp (-2 * R) := by ring

/-- Expanded rational-exponential form of the second-order master bound on the Bell numbers:
for every $n \ge 1$, with $R = W_0(n + 1)$,
$$\left|\frac{B_n}{E_n} - \left(1 - \frac{e^{-R}}{12}
  \frac{1 - \frac{3}{2 R} - \frac{10}{R^2} - \frac{9}{R^3} + \frac{1}{R^4}}
       {\left(1 + \frac{1}{R}\right)^3}\right)\right| \le 1.6 e^{-2 R}.$$ -/
theorem abs_bell_div_bellAsympE_sub_le {n : ℕ} (hn : 1 ≤ n) :
    let R := Real.lambertW ((n : ℝ) + 1)
    |(Nat.bell n : ℝ) / bellAsympE n -
        (1 - Real.exp (-R) / 12 *
          ((1 - 3 / (2 * R) - 10 / R ^ 2 - 9 / R ^ 3 + 1 / R ^ 4) / (1 + 1 / R) ^ 3))| ≤
      1.6 * Real.exp (-2 * R) := by
  dsimp only
  set R := Real.lambertW ((n : ℝ) + 1)
  have h := abs_bell_div_bellAsympE_sub_bellSeqQ_le hn
  have hq : bellSeqQ n = 1 - Real.exp (-R) / 12 *
      ((1 - 3 / (2 * R) - 10 / R ^ 2 - 9 / R ^ 3 + 1 / R ^ 4) / (1 + 1 / R) ^ 3) := by
    rw [bellSeqQ_def, bellAuxQ_def, ← mul_div_assoc, ← div_mul_div_comm]
  rwa [hq] at h

/-! ### First-order bounds via $E_n$ -/

/-- Upper bound $B_n \le E_n$ for every $n \ge 311$. -/
theorem bell_le_bellAsympE {n : ℕ} (hn : 311 ≤ n) :
    (Nat.bell n : ℝ) ≤ bellAsympE n := by
  by_cases hn_le : n ≤ 741
  · exact bell_le_bellAsympE_finite hn hn_le
  · have hn_ge : 742 ≤ n := by omega
    have hR : 5 ≤ Real.lambertW ((n : ℝ) + 1) :=
      (five_le_lambertW_nat_add_one_iff n).mpr hn_ge
    have hE_pos : 0 < bellAsympE n := bellAsympE_pos n
    rw [← div_le_one hE_pos]
    have hmaster := (abs_sub_le_iff.mp
      (abs_bell_div_bellAsympE_sub_bellSeqQ_le (by omega : 1 ≤ n))).1
    have hq1 := bellSeqQ_add_mul_exp_le_one hR
    linarith

private lemma one_sub_bellAuxQ_add_mul_exp_le_div_eleven {R : ℝ} (hR : 5 ≤ R) :
    1 - bellAuxQ R + 1.6 * Real.exp (-2 * R) ≤ Real.exp (-R) / 11 := by
  have hR_pos : 0 < R := by linarith
  have h1R_pos : 0 < R + 1 := by linarith
  have h1_div_R : 1 + 1 / R = (R + 1) / R := by field_simp [hR_pos.ne']
  have h1_sub_Q : 1 - bellAuxQ R ≤ Real.exp (-R) * ((R / (R + 1)) ^ 3 / 12) := by
    rw [bellAuxQ_def, h1_div_R, div_pow]
    have hrat : (1 - 3 / (2 * R) - 10 / R ^ 2 - 9 / R ^ 3 + 1 / R ^ 4) /
          (12 * ((R + 1) ^ 3 / R ^ 3)) =
        (2 * R ^ 4 - 3 * R ^ 3 - 20 * R ^ 2 - 18 * R + 2) / (24 * R * (R + 1) ^ 3) := by
      field_simp [hR_pos.ne', h1R_pos.ne']
      ring
    have hrhs : (R / (R + 1)) ^ 3 / 12 = (2 * R ^ 4) / (24 * R * (R + 1) ^ 3) := by
      rw [div_pow]
      field_simp [hR_pos.ne', h1R_pos.ne']
      ring
    have hle_num : 2 * R ^ 4 - 3 * R ^ 3 - 20 * R ^ 2 - 18 * R + 2 ≤ 2 * R ^ 4 := by
      nlinarith [sq_nonneg R]
    have hle_div : (2 * R ^ 4 - 3 * R ^ 3 - 20 * R ^ 2 - 18 * R + 2) /
          (24 * R * (R + 1) ^ 3) ≤ (2 * R ^ 4) / (24 * R * (R + 1) ^ 3) :=
      div_le_div_of_nonneg_right hle_num (by positivity)
    have hsub_eq : 1 - (1 - Real.exp (-R) *
          ((1 - 3 / (2 * R) - 10 / R ^ 2 - 9 / R ^ 3 + 1 / R ^ 4) /
            (12 * ((R + 1) ^ 3 / R ^ 3)))) =
        Real.exp (-R) * ((2 * R ^ 4 - 3 * R ^ 3 - 20 * R ^ 2 - 18 * R + 2) /
          (24 * R * (R + 1) ^ 3)) := by
      rw [hrat]
      ring
    rw [hsub_eq, hrhs]
    exact mul_le_mul_of_nonneg_left hle_div (Real.exp_pos (-R)).le
  have hexp2 : Real.exp (-2 * R) = Real.exp (-R) * Real.exp (-R) := by
    rw [← Real.exp_add]
    ring_nf
  by_cases hR6 : R ≤ 6
  · have hratio_le : R / (R + 1) ≤ 6 / 7 := by
      rw [div_le_div_iff₀ h1R_pos (by norm_num)]
      linarith
    have hcube_le : (R / (R + 1)) ^ 3 / 12 ≤ (6 / 7 : ℝ) ^ 3 / 12 := by
      gcongr
    have hexp_le : Real.exp (-R) ≤ (148.412 : ℝ)⁻¹ := by
      have h1 : Real.exp (-R) ≤ Real.exp (-(5 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg 5] at h1
      exact h1.trans (inv_anti₀ (by norm_num) exp_five_gt.le)
    have hsum_coef : (6 / 7 : ℝ) ^ 3 / 12 + 1.6 * Real.exp (-R) ≤ 1 / 11 := by
      linarith
    calc
      1 - bellAuxQ R + 1.6 * Real.exp (-2 * R)
          ≤ Real.exp (-R) * ((R / (R + 1)) ^ 3 / 12 + 1.6 * Real.exp (-R)) := by
        rw [hexp2]
        linarith
      _ ≤ Real.exp (-R) * ((6 / 7 : ℝ) ^ 3 / 12 + 1.6 * Real.exp (-R)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos (-R)).le
      _ ≤ Real.exp (-R) * (1 / 11) :=
        mul_le_mul_of_nonneg_left hsum_coef (Real.exp_pos (-R)).le
      _ = Real.exp (-R) / 11 := by ring
  · push Not at hR6
    have hratio_le : R / (R + 1) ≤ 1 := (div_le_one h1R_pos).mpr (by linarith)
    have hcube_le : (R / (R + 1)) ^ 3 / 12 ≤ 1 / 12 := by
      have h1 : (R / (R + 1)) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (by positivity) hratio_le 3
      linarith
    have hexp6_gt : (400 : ℝ) < Real.exp 6 := by
      have he1_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h6 : Real.exp 6 = Real.exp 5 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      rw [h6]
      nlinarith [exp_five_gt]
    have hexp_le : Real.exp (-R) ≤ (400 : ℝ)⁻¹ := by
      have h1 : Real.exp (-R) ≤ Real.exp (-(6 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg 6] at h1
      exact h1.trans (inv_anti₀ (by norm_num) hexp6_gt.le)
    calc
      1 - bellAuxQ R + 1.6 * Real.exp (-2 * R)
          ≤ Real.exp (-R) * ((R / (R + 1)) ^ 3 / 12 + 1.6 * Real.exp (-R)) := by
        rw [hexp2]
        linarith
      _ ≤ Real.exp (-R) * (1 / 12 + 1.6 * (400 : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos (-R)).le
      _ ≤ Real.exp (-R) / 11 := by
        have hnum : (1 / 12 : ℝ) + 1.6 * (400 : ℝ)⁻¹ ≤ 1 / 11 := by norm_num
        linarith [mul_le_mul_of_nonneg_left hnum (Real.exp_pos (-R)).le]

/-- Exponential relative-error bound on $B_n / E_n$: for every $n \ge 11$,
$$\left|\frac{B_n}{E_n} - 1\right| \le \frac{e^{-W_0(n + 1)}}{11}.$$ -/
theorem abs_bell_div_bellAsympE_sub_one_le_exp {n : ℕ} (hn : 11 ≤ n) :
    |(Nat.bell n : ℝ) / bellAsympE n - 1| ≤
      Real.exp (-Real.lambertW ((n : ℝ) + 1)) / 11 := by
  by_cases hn_le : n ≤ 741
  · exact abs_bell_div_bellAsympE_sub_one_le_finite hn hn_le
  · have hn_ge : 742 ≤ n := by omega
    set R : ℝ := Real.lambertW ((n : ℝ) + 1)
    have hR : 5 ≤ R := (five_le_lambertW_nat_add_one_iff n).mpr hn_ge
    rw [abs_sub_le_iff]
    constructor
    · have hle_one : (Nat.bell n : ℝ) / bellAsympE n ≤ 1 :=
        (div_le_one (bellAsympE_pos n)).mpr (bell_le_bellAsympE (by omega))
      linarith [Real.exp_pos (-R)]
    · have hmaster := (abs_sub_le_iff.mp
        (abs_bell_div_bellAsympE_sub_bellSeqQ_le (by omega : 1 ≤ n))).2
      rw [bellSeqQ_def] at hmaster
      have haux := one_sub_bellAuxQ_add_mul_exp_le_div_eleven hR
      linarith

/-- Logarithmic upper bound $\frac{e^{-W_0(n + 1)}}{11} \le \frac{1}{11} \frac{\ln n}{n}$ for
every $n \ge 3$. -/
theorem exp_neg_lambertW_succ_div_eleven_le_log_div {n : ℕ} (hn : 3 ≤ n) :
    Real.exp (-Real.lambertW ((n : ℝ) + 1)) / 11 ≤
      1 / 11 * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hn_cast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hx_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have he1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hx_ge_e : Real.exp 1 ≤ (n : ℝ) + 1 := by linarith
  have hn_ge_e : Real.exp 1 ≤ (n : ℝ) := by linarith
  have hexp_neg : Real.exp (-Real.lambertW ((n : ℝ) + 1)) =
      Real.lambertW ((n : ℝ) + 1) / ((n : ℝ) + 1) := by
    rw [Real.exp_neg, exp_lambertW_eq_div hx_pos, inv_div]
  have hw_le_log : Real.lambertW ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) :=
    Real.lambertW_le_log hx_ge_e
  have hlog_ge_one : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hn_ge_e
  have hlog_step : Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ≤ Real.log (n : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ hx_pos hn_pos]
    have h1 : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      have hdiv_eq : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp [hn_pos.ne']
      rw [← Real.log_div hx_pos.ne' hn_pos.ne', hdiv_eq]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (n : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right h1 hn_pos.le
    rw [div_mul_cancel₀ 1 hn_pos.ne'] at hmul
    nlinarith
  rw [hexp_neg]
  have h1 : Real.lambertW ((n : ℝ) + 1) / ((n : ℝ) + 1) ≤ Real.log (n : ℝ) / (n : ℝ) :=
    (div_le_div_of_nonneg_right hw_le_log hx_pos.le).trans hlog_step
  linarith

/-- Logarithmic relative-error bound on $B_n / E_n$: for every $n \ge 11$,
$$\left|\frac{B_n}{E_n} - 1\right| \le \frac{1}{11} \frac{\ln n}{n}.$$ -/
theorem abs_bell_div_bellAsympE_sub_one_le_log_div {n : ℕ} (hn : 11 ≤ n) :
    |(Nat.bell n : ℝ) / bellAsympE n - 1| ≤
      1 / 11 * (Real.log (n : ℝ) / (n : ℝ)) :=
  (abs_bell_div_bellAsympE_sub_one_le_exp hn).trans
    (exp_neg_lambertW_succ_div_eleven_le_log_div (by omega))

/-! ### Relative-error limits and first-order asymptotic equivalences -/

private lemma tendsto_natCast_add_one_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

private lemma tendsto_lambertW_succ_atTop :
    Tendsto (fun n : ℕ ↦ Real.lambertW ((n : ℝ) + 1)) atTop atTop :=
  Real.tendsto_lambertW_atTop.comp tendsto_natCast_add_one_atTop

private lemma tendsto_log_succ_div_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hinv_log : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hdiff : Tendsto (fun n : ℕ ↦ Real.log (1 + 1 / (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_log ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have h1_le : 1 ≤ 1 + 1 / (n : ℝ) := by
        linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
      exact div_nonneg (Real.log_nonneg h1_le) hlog_pos.le
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hnum_le : Real.log (1 + 1 / (n : ℝ)) ≤ 1 := by
        have h1 : Real.log (1 + 1 / (n : ℝ)) ≤ 1 / (n : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (n : ℝ))]
        exact h1.trans ((div_le_one hn_pos).mpr hn_ge1)
      exact div_le_div_of_nonneg_right hnum_le hlog_pos.le
  have h1 : Tendsto (fun n : ℕ ↦ 1 + Real.log (1 + 1 / (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hdiff
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  have hmul : (n : ℝ) + 1 = (n : ℝ) * (1 + 1 / (n : ℝ)) := by
    field_simp [hn_pos.ne']
  rw [hmul, Real.log_mul hn_pos.ne' (by positivity), add_div, div_self hlog_ne]

private lemma tendsto_div_log_mul_exp_neg_lambertW :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / Real.log (n : ℝ)) *
      Real.exp (-Real.lambertW ((n : ℝ) + 1))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h1
  have h2 : Tendsto (fun n : ℕ ↦ Real.lambertW ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1))
      atTop (𝓝 1) :=
    Real.tendsto_lambertW_div_log_atTop.comp tendsto_natCast_add_one_atTop
  have hprod := (h1.mul tendsto_log_succ_div_log_atTop).mul h2
  simp only [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hx_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  have hlog1_ne : Real.log ((n : ℝ) + 1) ≠ 0 :=
    (Real.log_pos (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)])).ne'
  have hexp_neg : Real.exp (-Real.lambertW ((n : ℝ) + 1)) =
      Real.lambertW ((n : ℝ) + 1) / ((n : ℝ) + 1) := by
    rw [Real.exp_neg, exp_lambertW_eq_div hx_pos, inv_div]
  rw [hexp_neg]
  field_simp [hx_pos.ne', hlog_ne, hlog1_ne]
  ring

private lemma tendsto_exp_mul_bellSeqQ_sub_one :
    Tendsto (fun n : ℕ ↦ Real.exp (Real.lambertW ((n : ℝ) + 1)) * (bellSeqQ n - 1))
      atTop (𝓝 (-1 / 12)) := by
  have hrat : Tendsto (fun x : ℝ ↦
      -((1 - 3 / (2 * x) - 10 / x ^ 2 - 9 / x ^ 3 + 1 / x ^ 4) / (12 * (1 + 1 / x) ^ 3)))
      atTop (𝓝 (-1 / 12)) := by
    have hinv : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hinv2 : Tendsto (fun x : ℝ ↦ 1 / x ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hinv3 : Tendsto (fun x : ℝ ↦ 1 / x ^ 3) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
    have hinv4 : Tendsto (fun x : ℝ ↦ 1 / x ^ 4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 4 ≠ 0))
    have hnum : Tendsto (fun x : ℝ ↦ 1 - 3 / (2 * x) - 10 / x ^ 2 - 9 / x ^ 3 + 1 / x ^ 4) atTop
        (𝓝 (1 - (3 / 2 : ℝ) * 0 - 10 * 0 - 9 * 0 + 0)) := by
      refine (((((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (3 / 2 : ℝ))).sub
        (hinv2.const_mul 10)).sub (hinv3.const_mul 9)).add hinv4).congr (fun x ↦ by ring)
    have hden : Tendsto (fun x : ℝ ↦ 12 * (1 + 1 / x) ^ 3) atTop (𝓝 (12 * (1 + 0) ^ 3)) :=
      ((tendsto_const_nhds.add hinv).pow 3).const_mul 12
    have hquot := (hnum.div hden (by norm_num)).neg
    have hval : -((1 - (3 / 2 : ℝ) * 0 - 10 * 0 - 9 * 0 + 0) / (12 * (1 + 0) ^ 3)) =
        -1 / 12 := by norm_num
    rwa [hval] at hquot
  refine (hrat.comp tendsto_lambertW_succ_atTop).congr (fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [bellSeqQ_def, bellAuxQ_def]
  set R := Real.lambertW ((n : ℝ) + 1)
  have h1 : Real.exp R * (1 - Real.exp (-R) *
      ((1 - 3 / (2 * R) - 10 / R ^ 2 - 9 / R ^ 3 + 1 / R ^ 4) / (12 * (1 + 1 / R) ^ 3)) - 1) =
      -(Real.exp R * Real.exp (-R)) *
        ((1 - 3 / (2 * R) - 10 / R ^ 2 - 9 / R ^ 3 + 1 / R ^ 4) / (12 * (1 + 1 / R) ^ 3)) := by
    ring
  rw [h1, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ring

private lemma tendsto_exp_mul_bell_div_bellAsympE_sub_one :
    Tendsto (fun n : ℕ ↦ Real.exp (Real.lambertW ((n : ℝ) + 1)) *
      ((Nat.bell n : ℝ) / bellAsympE n - 1)) atTop (𝓝 (-1 / 12)) := by
  have herr : Tendsto (fun n : ℕ ↦ Real.exp (Real.lambertW ((n : ℝ) + 1)) *
      ((Nat.bell n : ℝ) / bellAsympE n - bellSeqQ n)) atTop (𝓝 0) := by
    have hdec : Tendsto (fun n : ℕ ↦ 1.6 * Real.exp (-Real.lambertW ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp tendsto_lambertW_succ_atTop)).const_mul 1.6
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdec
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    set R := Real.lambertW ((n : ℝ) + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos R)]
    calc
      Real.exp R * |(Nat.bell n : ℝ) / bellAsympE n - bellSeqQ n|
          ≤ Real.exp R * (1.6 * Real.exp (-2 * R)) :=
        mul_le_mul_of_nonneg_left (abs_bell_div_bellAsympE_sub_bellSeqQ_le hn) (Real.exp_pos R).le
      _ = 1.6 * (Real.exp R * Real.exp (-2 * R)) := by ring
      _ = 1.6 * Real.exp (-R) := by
        rw [← Real.exp_add]
        congr 2
        ring
  have hsum := tendsto_exp_mul_bellSeqQ_sub_one.add herr
  rw [add_zero] at hsum
  exact hsum.congr (fun n ↦ by ring)

/-- Scaled relative-error limit for $E_n$:
$$\lim_{n \to \infty} \frac{n}{\ln n} \left(\frac{B_n}{E_n} - 1\right) = -\frac{1}{12}.$$ -/
theorem tendsto_bell_div_bellAsympE_sub_one_mul_div_log :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / Real.log (n : ℝ)) *
      ((Nat.bell n : ℝ) / bellAsympE n - 1)) atTop (𝓝 (-1 / 12)) := by
  have hprod := tendsto_div_log_mul_exp_neg_lambertW.mul tendsto_exp_mul_bell_div_bellAsympE_sub_one
  rw [one_mul] at hprod
  refine hprod.congr (fun n ↦ ?_)
  set R := Real.lambertW ((n : ℝ) + 1)
  calc
    (((n : ℝ) / Real.log (n : ℝ)) * Real.exp (-R)) *
        (Real.exp R * ((Nat.bell n : ℝ) / bellAsympE n - 1))
        = (Real.exp (-R) * Real.exp R) *
            (((n : ℝ) / Real.log (n : ℝ)) * ((Nat.bell n : ℝ) / bellAsympE n - 1)) := by ring
    _ = ((n : ℝ) / Real.log (n : ℝ)) * ((Nat.bell n : ℝ) / bellAsympE n - 1) := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Scaled relative-error limit for $E_n^*$:
$$\lim_{n \to \infty} \frac{n}{\ln n} \left(\frac{B_n}{E_n^*} - 1\right) = -\frac{1}{12}.$$ -/
theorem tendsto_bell_div_bellAsympEStar_sub_one_mul_div_log :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / Real.log (n : ℝ)) *
      ((Nat.bell n : ℝ) / bellAsympEStar n - 1)) atTop (𝓝 (-1 / 12)) := by
  have hEE_lim : Tendsto (fun n : ℕ ↦ bellAsympE n / bellAsympEStar n) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ ↦ 1 - 1 / (2 * (n : ℝ))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    rw [sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (le_div_iff₀ (bellAsympEStar_pos n)).mpr
        (bellAsympE_bounds_bellAsympEStar hn).1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (div_le_one (bellAsympEStar_pos n)).mpr
        (bellAsympE_bounds_bellAsympEStar hn).2
  have hEE_err : Tendsto (fun n : ℕ ↦ ((n : ℝ) / Real.log (n : ℝ)) *
      (bellAsympE n / bellAsympEStar n - 1)) atTop (𝓝 0) := by
    have hinv_log : Tendsto (fun n : ℕ ↦ 1 / (2 * Real.log (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_log
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    obtain ⟨hEE_lo, hEE_hi⟩ := bellAsympE_bounds_bellAsympEStar hn1
    have hdiv_lo : 1 - 1 / (2 * (n : ℝ)) ≤ bellAsympE n / bellAsympEStar n :=
      (le_div_iff₀ (bellAsympEStar_pos n)).mpr hEE_lo
    have hdiv_hi : bellAsympE n / bellAsympEStar n ≤ 1 :=
      (div_le_one (bellAsympEStar_pos n)).mpr hEE_hi
    have habs : |bellAsympE n / bellAsympEStar n - 1| ≤ 1 / (2 * (n : ℝ)) := by
      rw [abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hn_pos hlog_pos)]
    calc
      ((n : ℝ) / Real.log (n : ℝ)) * |bellAsympE n / bellAsympEStar n - 1|
          ≤ ((n : ℝ) / Real.log (n : ℝ)) * (1 / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
      _ = 1 / (2 * Real.log (n : ℝ)) := by
        field_simp [hn_pos.ne', hlog_pos.ne']
  have hcomb :=
    (tendsto_bell_div_bellAsympE_sub_one_mul_div_log.mul hEE_lim).add hEE_err
  have hval : (-1 / 12 : ℝ) * 1 + 0 = -1 / 12 := by norm_num
  rw [hval] at hcomb
  refine hcomb.congr (fun n ↦ ?_)
  have hE_ne : bellAsympE n ≠ 0 := (bellAsympE_pos n).ne'
  have hES_ne : bellAsympEStar n ≠ 0 := (bellAsympEStar_pos n).ne'
  field_simp [hE_ne, hES_ne]
  ring

private lemma tendsto_log_div_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

/-- First-order asymptotic equivalence $\lim_{n \to \infty} \frac{B_n}{E_n} = 1$. -/
theorem tendsto_bell_div_bellAsympE :
    Tendsto (fun n : ℕ ↦ (Nat.bell n : ℝ) / bellAsympE n) atTop (𝓝 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ (Nat.bell n : ℝ) / bellAsympE n - 1) atTop (𝓝 0) := by
    have hprod := tendsto_bell_div_bellAsympE_sub_one_mul_div_log.mul tendsto_log_div_nat_atTop
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    field_simp [hn_ne, hlog_ne]
  simpa using hsub.add_const (1 : ℝ)

/-- First-order asymptotic equivalence $\lim_{n \to \infty} \frac{B_n}{E_n^*} = 1$. -/
theorem tendsto_bell_div_bellAsympEStar :
    Tendsto (fun n : ℕ ↦ (Nat.bell n : ℝ) / bellAsympEStar n) atTop (𝓝 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ (Nat.bell n : ℝ) / bellAsympEStar n - 1) atTop (𝓝 0) := by
    have hprod := tendsto_bell_div_bellAsympEStar_sub_one_mul_div_log.mul tendsto_log_div_nat_atTop
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    field_simp [hn_ne, hlog_ne]
  simpa using hsub.add_const (1 : ℝ)

/-! ### Sharp two-sided bounds via $E_n^*$ -/

/-- Two-sided asymptotic bounds on the Bell numbers via $E_n^*$: for every $n \ge 2$,
$$\left(1 - \frac{1}{5} \frac{\ln n}{n}\right) E_n^* \le B_n \le E_n^*.$$ -/
theorem bell_bounds_bellAsympEStar {n : ℕ} (hn : 2 ≤ n) :
    (1 - 1 / 5 * (Real.log (n : ℝ) / (n : ℝ))) * bellAsympEStar n ≤ (Nat.bell n : ℝ) ∧
      (Nat.bell n : ℝ) ≤ bellAsympEStar n := by
  by_cases hn_le : n ≤ 310
  · exact bell_bounds_bellAsympEStar_finite hn hn_le
  · have hn_ge : 311 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    obtain ⟨hEE_lo, hEE_hi⟩ := bellAsympE_bounds_bellAsympEStar hn1
    refine ⟨?_, (bell_le_bellAsympE hn_ge).trans hEE_hi⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hE_pos : 0 < bellAsympE n := bellAsympE_pos n
    have hES_pos : 0 < bellAsympEStar n := bellAsympEStar_pos n
    have hlog5 : 5 ≤ Real.log (n : ℝ) := by
      have he5_lt : Real.exp 5 < (n : ℝ) := by
        have he_lt : Real.exp 1 < 2.71829 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hexp5 : Real.exp 5 = Real.exp 1 ^ 5 := by
          rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul 1 5]
        have hpow_lt : Real.exp 1 ^ 5 < (2.71829 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
        have hn_cast : (311 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        linarith
      rw [← Real.log_exp 5]
      exact Real.log_le_log (Real.exp_pos 5) he5_lt.le
    have hBE_lo :
        (1 - 1 / 11 * (Real.log (n : ℝ) / (n : ℝ))) * bellAsympE n ≤ (Nat.bell n : ℝ) := by
      have habs :=
        (abs_sub_le_iff.mp (abs_bell_div_bellAsympE_sub_one_le_log_div (n := n) (by omega))).2
      have hdiv : 1 - 1 / 11 * (Real.log (n : ℝ) / (n : ℝ)) ≤ (Nat.bell n : ℝ) / bellAsympE n := by
        linarith
      exact (le_div_iff₀ hE_pos).mp hdiv
    have h1_sub_11_nonneg : 0 ≤ 1 - 1 / 11 * (Real.log (n : ℝ) / (n : ℝ)) := by
      have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hn_pos]
      have hdiv_le : Real.log (n : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hlog_le
      linarith
    have hprod_ge : (1 - 1 / 5 * (Real.log (n : ℝ) / (n : ℝ))) ≤
        (1 - 1 / 11 * (Real.log (n : ℝ) / (n : ℝ))) * (1 - 1 / (2 * (n : ℝ))) := by
      have ha_nn : 0 ≤ 1 / 11 * (Real.log (n : ℝ) / (n : ℝ)) := by positivity
      have hb_nn : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
      have hhalf_le : 1 / (2 * (n : ℝ)) ≤ (1 / 10 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) := by
        rw [show (1 : ℝ) / (2 * (n : ℝ)) = (5 / 10 : ℝ) / (n : ℝ) by ring,
          show (1 / 10 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) =
            ((1 / 10 : ℝ) * Real.log (n : ℝ)) / (n : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
      nlinarith
    calc
      (1 - 1 / 5 * (Real.log (n : ℝ) / (n : ℝ))) * bellAsympEStar n
          ≤ ((1 - 1 / 11 * (Real.log (n : ℝ) / (n : ℝ))) * (1 - 1 / (2 * (n : ℝ)))) *
              bellAsympEStar n :=
        mul_le_mul_of_nonneg_right hprod_ge hES_pos.le
      _ = (1 - 1 / 11 * (Real.log (n : ℝ) / (n : ℝ))) *
            ((1 - 1 / (2 * (n : ℝ))) * bellAsympEStar n) := by ring
      _ ≤ (1 - 1 / 11 * (Real.log (n : ℝ) / (n : ℝ))) * bellAsympE n :=
        mul_le_mul_of_nonneg_left hEE_lo h1_sub_11_nonneg
      _ ≤ (Nat.bell n : ℝ) := hBE_lo

/-- Normalized ratio form of the two-sided $E_n^*$ bounds on the Bell numbers: for every $n \ge 2$,
$$1 - \frac{1}{5} \frac{\ln n}{n} \le \frac{B_n}{E_n^*} \le 1.$$ -/
theorem bell_div_bellAsympEStar_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 - 1 / 5 * (Real.log (n : ℝ) / (n : ℝ)) ≤ (Nat.bell n : ℝ) / bellAsympEStar n ∧
      (Nat.bell n : ℝ) / bellAsympEStar n ≤ 1 := by
  have hES_pos : 0 < bellAsympEStar n := bellAsympEStar_pos n
  obtain ⟨hlo, hhi⟩ := bell_bounds_bellAsympEStar hn
  exact ⟨(le_div_iff₀ hES_pos).mpr hlo, (div_le_one hES_pos).mpr hhi⟩

end Papers.arxiv_2408_14182
