module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "The
   Jackson-Richmond 4CT Constant is EXACTLY 10/27", arXiv:2402.05938,
   https://arxiv.org/abs/2402.05938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SiegelShidlovsky.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Pi.Irrational
public import Papers.arxiv_2402_05938.AlgebraicEqAndSecondProof
public import Papers.arxiv_2402_05938.Basic
public import Papers.arxiv_2402_05938.ExactRatios
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Disc, Critical Evaluation, and Critique of `[JR]` for `arXiv:2402.05938`

This module analyzes the real-analytic convergence and critical evaluation of the Jackson–Richmond
power series $g(x)$ and formalizes Ekhad and Zeilberger's critique of Section 2.2 of `[JR]`, all
under standard Lean axioms:

1. **Convergence and radius**: $g(x)$ is restricted and absolutely summable on the closed disc
   $|x| \le 27/256$ (defining $g(x) := \text{evalAt } g\, x$), diverges and fails restrictedness
   for $|x| > 27/256$, and hence has exact radius of convergence $27/256$.
2. **Critical evaluation**: transferring the algebraic relation `jrAlgPoly X (jrSeries ℝ) = 0` to
   `jrAlgPoly x (jrEval x) = 0` on $|x| \le 27/256$ and factoring `jrAlgPoly (27/256) y` proves
   $g(27/256) = 5/27$.
3. **Critique of `[JR]`**: defining $B := \frac{16}{27}\sqrt{\frac{3}{2\pi}}$ and
   $c_{\mathrm{JR}} := \frac{27}{2}\sqrt{\frac{3}{2}}\cdot A \cdot B = \frac{20}{9\sqrt{\pi}}$, we
   prove transcendence and irrationality of $B$ and $c_{\mathrm{JR}}$ over $\mathbb{Q}$ from the
   transcendence of $\pi$, compute $1.253754 < c_{\mathrm{JR}} < 1.253755$, and conclude
   $c_{\mathrm{JR}} \neq 10/27$ and $\lim_{n\to\infty} A_2(n) \neq c_{\mathrm{JR}}$ since
   $A_2(n) < 1$ for all $n \ge 1$.

## Main declarations

- `Papers.arxiv_2402_05938.jrEval`: real evaluation `(jrSeries ℝ).evalAt x`.
- `Papers.arxiv_2402_05938.isRestricted_jrSeries_of_abs_le`,
  `Papers.arxiv_2402_05938.summable_norm_jrSeries_of_abs_le`,
  `Papers.arxiv_2402_05938.hasSum_jrEval_of_abs_le`: convergence on $|x| \le 27/256$.
- `Papers.arxiv_2402_05938.not_isRestricted_jrSeries_of_crit_lt_abs`,
  `Papers.arxiv_2402_05938.not_summable_jrSeries_of_crit_lt_abs`,
  `Papers.arxiv_2402_05938.radius_jrSeries`: divergence outside $|x| \le 27/256$ and exact
  radius $27/256$.
- `Papers.arxiv_2402_05938.jrSeries_diverges_at_neg_one`: explicit counterexample $x = -1$
  refuting the unguarded claim $x \le 27/256$ in `main.tex:84`.
- `Papers.arxiv_2402_05938.jrAlgPoly_evalAt_of_abs_le`,
  `Papers.arxiv_2402_05938.jrEval_crit`: algebraic equation for `jrEval` and $g(27/256) = 5/27$.
- `Papers.arxiv_2402_05938.jrJR_B`, `Papers.arxiv_2402_05938.jrJR_c`,
  `Papers.arxiv_2402_05938.jrJR_B_transcendental`,
  `Papers.arxiv_2402_05938.jrJR_c_transcendental`,
  `Papers.arxiv_2402_05938.jrJR_c_bounds`,
  `Papers.arxiv_2402_05938.not_tendsto_jrRatio_two_jrJR_c`: transcendence and $> 1$
  obstructions against `[JR]`'s proposed constant.

## Source correspondence

- `main.tex:83-88`: `jrEval`, `isRestricted_jrSeries_of_abs_le`, `hasSum_jrEval_of_abs_le`,
  `radius_jrSeries`, `jrAlgPoly_evalAt_of_abs_le`.
- `main.tex:96-97`: `jrEval_crit`.
- `main.tex:100-104`: `jrJR_B`, `jrJR_c`, `jrJR_c_eq`, `jrJR_B_transcendental`,
  `jrJR_c_transcendental`, `jrJR_c_ne_jrConst`, `jrJR_c_bounds`, `jrJR_c_gt_one`,
  `jrRatio_two_limit_le_one`, `not_tendsto_jrRatio_two_jrJR_c`.

## Formalization Notes

- `main.tex:84`: the paper describes $g(x)$ as "a convergent power series for $x \le 27/256$",
  omitting the symmetric lower bound $x \ge -27/256$. At $x = -1 \le 27/256$, the power series
  fails to be summable and fails to be restricted (`jrSeries_diverges_at_neg_one`). The exact
  real domain of convergence is $|x| \le 27/256$.
-/

public section

namespace Papers.arxiv_2402_05938

open Filter PowerSeries
open scoped Topology ENNReal

/-! ### Part 1: Evaluation, convergence disc, divergence, and radius -/

/-- Real evaluation $g(x) = \sum_{n=0}^{\infty} a_n x^n$ of the Jackson–Richmond power series. -/
noncomputable def jrEval (x : ℝ) : ℝ :=
  (jrSeries ℝ).evalAt x

/-- Unfolding formula for `jrEval`. -/
theorem jrEval_def (x : ℝ) : jrEval x = (jrSeries ℝ).evalAt x := by rfl

private lemma coeff_jrSeries_real (n : ℕ) : coeff n (jrSeries ℝ) = (jrCoeff n : ℝ) := by
  rw [coeff_jrSeries, eq_ratCast]

private lemma norm_jrSeries_term_eq (x : ℝ) (n : ℕ) :
    ‖coeff n (jrSeries ℝ) • x ^ n‖ = (jrCoeff n : ℝ) * |x| ^ n := by
  rw [coeff_jrSeries_real, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_nonneg (Rat.cast_nonneg.mpr (jrCoeff_nonneg n))]

private lemma jrTerm_abs_le_of_abs_le {x : ℝ} (hx : |x| ≤ 27 / 256) (n : ℕ) :
    (jrCoeff n : ℝ) * |x| ^ n ≤ 27 / (64 * ((n : ℝ) + 1) ^ 2) := by
  have hc : (0 : ℝ) ≤ (jrCoeff n : ℝ) := Rat.cast_nonneg.mpr (jrCoeff_nonneg n)
  have h1 : (jrCoeff n : ℝ) * |x| ^ n ≤ (jrCoeff n : ℝ) * (27 / 256 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx n) hc
  have h2 : (jrCoeff n : ℝ) * (27 / 256 : ℝ) ^ n ≤ 27 / (64 * ((n : ℝ) + 1) ^ 2) := by
    have hq := Rat.cast_le (K := ℝ).mpr (jrCoeff_mul_crit_pow_le n)
    push_cast at hq
    exact hq
  exact h1.trans h2

/-- The Jackson–Richmond power series is restricted at every $x \in \mathbb{R}$ with
$|x| \le 27/256$. -/
theorem isRestricted_jrSeries_of_abs_le {x : ℝ} (hx : |x| ≤ 27 / 256) :
    (jrSeries ℝ).IsRestricted x := by
  rw [← isRestricted_abs_iff, isRestricted_iff']
  have hlim : Tendsto (fun n : ℕ ↦ 27 / (64 * ((n : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun n : ℕ ↦ 64 * ((n : ℝ) + 1) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp h1)
    exact tendsto_const_nhds.div_atTop h2
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hlim
  · rw [coeff_jrSeries_real, Real.norm_eq_abs]
    positivity
  · rw [coeff_jrSeries_real, Real.norm_eq_abs,
      abs_of_nonneg (Rat.cast_nonneg.mpr (jrCoeff_nonneg n))]
    exact jrTerm_abs_le_of_abs_le hx n

/-- Absolute summability of the terms of `jrSeries ℝ` on the closed disc $|x| \le 27/256$. -/
theorem summable_norm_jrSeries_of_abs_le {x : ℝ} (hx : |x| ≤ 27 / 256) :
    Summable fun n ↦ ‖coeff n (jrSeries ℝ) • x ^ n‖ := by
  have hbase : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have hshift : Summable fun n : ℕ ↦ 27 / (64 * ((n : ℝ) + 1) ^ 2) := by
    have h1 := ((summable_nat_add_iff 1).mpr hbase).mul_left (27 / 64 : ℝ)
    refine h1.congr fun n ↦ ?_
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  refine hshift.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_jrSeries_term_eq]
  exact jrTerm_abs_le_of_abs_le hx n

/-- Series summation formula for `jrEval x` whenever $|x| \le 27/256$. -/
theorem hasSum_jrEval_of_abs_le {x : ℝ} (hx : |x| ≤ 27 / 256) :
    HasSum (fun n ↦ (jrCoeff n : ℝ) * x ^ n) (jrEval x) := by
  rw [jrEval_def]
  have h := PowerSeries.hasSum_evalAt_of_summable_norm (summable_norm_jrSeries_of_abs_le hx)
  simpa only [coeff_jrSeries_real, smul_eq_mul] using h

private lemma tendsto_jrRatioStep :
    Tendsto (fun n : ℕ ↦
        (4 * (4 * (n : ℝ) + 2) * (4 * n + 3) * (4 * n + 5)) /
          (3 * (n + 2) * (3 * n + 4) * (3 * n + 5)))
      atTop (𝓝 (256 / 27 : ℝ)) := by
  have h_eq : (fun n : ℕ ↦
        (4 * (4 * (n : ℝ) + 2) * (4 * n + 3) * (4 * n + 5)) /
          (3 * (n + 2) * (3 * n + 4) * (3 * n + 5))) =ᶠ[atTop]
      fun n : ℕ ↦
        (4 * (4 + 2 * (1 / (n : ℝ))) * (4 + 3 * (1 / (n : ℝ))) *
          (4 + 5 * (1 / (n : ℝ)))) /
        (3 * (1 + 2 * (1 / (n : ℝ))) * (3 + 4 * (1 / (n : ℝ))) *
          (3 + 5 * (1 / (n : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
  rw [tendsto_congr' h_eq]
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlin : ∀ (a b : ℝ),
      Tendsto (fun n : ℕ ↦ a + b * (1 / (n : ℝ))) atTop (𝓝 a) := fun a b ↦ by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hnum : Tendsto (fun n : ℕ ↦
      4 * (4 + 2 * (1 / (n : ℝ))) * (4 + 3 * (1 / (n : ℝ))) *
        (4 + 5 * (1 / (n : ℝ)))) atTop (𝓝 256) := by
    have hlim :=
      ((tendsto_const_nhds (x := (4 : ℝ)).mul (hlin 4 2)).mul (hlin 4 3)).mul (hlin 4 5)
    simpa only [show (4 : ℝ) * 4 * 4 * 4 = 256 by norm_num] using hlim
  have hden : Tendsto (fun n : ℕ ↦
      3 * (1 + 2 * (1 / (n : ℝ))) * (3 + 4 * (1 / (n : ℝ))) *
        (3 + 5 * (1 / (n : ℝ)))) atTop (𝓝 27) := by
    have hlim :=
      ((tendsto_const_nhds (x := (3 : ℝ)).mul (hlin 1 2)).mul (hlin 3 4)).mul (hlin 3 5)
    simpa only [show (3 : ℝ) * 1 * 3 * 3 = 27 by norm_num] using hlim
  exact hnum.div hden (by norm_num)

private lemma not_tendsto_abs_jrTerm_zero {x : ℝ} (hx : 27 / 256 < |x|) :
    ¬ Tendsto (fun n : ℕ ↦ (jrCoeff n : ℝ) * |x| ^ n) atTop (𝓝 0) := by
  have hx_pos : 0 < |x| := by linarith
  have hinv_lt : |x|⁻¹ < 256 / 27 := by
    rw [inv_lt_comm₀ hx_pos (by norm_num)]
    linarith
  have hev : ∀ᶠ n : ℕ in atTop,
      |x|⁻¹ < (4 * (4 * (n : ℝ) + 2) * (4 * n + 3) * (4 * n + 5)) /
        (3 * (n + 2) * (3 * n + 4) * (3 * n + 5)) :=
    tendsto_jrRatioStep.eventually_const_lt hinv_lt
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  let N : ℕ := max N0 1
  have hN1 : 1 ≤ N := le_max_right N0 1
  have hstep : ∀ n ≥ N,
      (jrCoeff n : ℝ) * |x| ^ n ≤ (jrCoeff (n + 1) : ℝ) * |x| ^ (n + 1) := by
    intro n hn
    have hn1 : 1 ≤ n := hN1.trans hn
    have hrec : 3 * ((n : ℝ) + 2) * (3 * n + 4) * (3 * n + 5) * (jrCoeff (n + 1) : ℝ) =
        4 * (4 * n + 2) * (4 * n + 3) * (4 * n + 5) * (jrCoeff n : ℝ) := by
      exact_mod_cast jrCoeff_succ_eq hn1
    have hden : 0 < 3 * ((n : ℝ) + 2) * (3 * n + 4) * (3 * n + 5) := by positivity
    have hcoeff : (jrCoeff (n + 1) : ℝ) =
        ((4 * (4 * (n : ℝ) + 2) * (4 * n + 3) * (4 * n + 5)) /
          (3 * (n + 2) * (3 * n + 4) * (3 * n + 5))) * (jrCoeff n : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hden.ne']
      linarith
    have hratio := hN0 n ((le_max_left N0 1).trans hn)
    have hmul : 1 ≤
        ((4 * (4 * (n : ℝ) + 2) * (4 * n + 3) * (4 * n + 5)) /
          (3 * (n + 2) * (3 * n + 4) * (3 * n + 5))) * |x| := by
      calc (1 : ℝ) = |x|⁻¹ * |x| := (inv_mul_cancel₀ hx_pos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hratio.le hx_pos.le
    have hu_nn : 0 ≤ (jrCoeff n : ℝ) * |x| ^ n :=
      mul_nonneg (Rat.cast_nonneg.mpr (jrCoeff_nonneg n)) (pow_nonneg hx_pos.le n)
    calc (jrCoeff n : ℝ) * |x| ^ n
        = 1 * ((jrCoeff n : ℝ) * |x| ^ n) := (one_mul _).symm
      _ ≤ (((4 * (4 * (n : ℝ) + 2) * (4 * n + 3) * (4 * n + 5)) /
            (3 * (n + 2) * (3 * n + 4) * (3 * n + 5))) * |x|) *
            ((jrCoeff n : ℝ) * |x| ^ n) := mul_le_mul_of_nonneg_right hmul hu_nn
      _ = (jrCoeff (n + 1) : ℝ) * |x| ^ (n + 1) := by
          rw [hcoeff, pow_succ]
          ring
  have hmono : ∀ k : ℕ,
      (jrCoeff N : ℝ) * |x| ^ N ≤ (jrCoeff (N + k) : ℝ) * |x| ^ (N + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (hstep (N + k) (Nat.le_add_right N k))
  have hlower : ∀ n ≥ N, (jrCoeff N : ℝ) * |x| ^ N ≤ (jrCoeff n : ℝ) * |x| ^ n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hmono k
  have huN_pos : 0 < (jrCoeff N : ℝ) * |x| ^ N :=
    mul_pos (Rat.cast_pos.mpr (jrCoeff_pos hN1)) (pow_pos hx_pos N)
  intro hlim
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim.eventually_lt_const huN_pos)
  exact (hK (max N K) (le_max_right N K)).not_ge (hlower (max N K) (le_max_left N K))

/-- Outside the closed disc $|x| \le 27/256$, `jrSeries ℝ` fails to be restricted. -/
theorem not_isRestricted_jrSeries_of_crit_lt_abs {x : ℝ} (hx : 27 / 256 < |x|) :
    ¬ (jrSeries ℝ).IsRestricted x := by
  intro hr
  rw [← isRestricted_abs_iff, isRestricted_iff'] at hr
  have hEq : (fun n : ℕ ↦ ‖coeff n (jrSeries ℝ)‖ * |x| ^ n) =
      fun n : ℕ ↦ (jrCoeff n : ℝ) * |x| ^ n := by
    ext n
    rw [coeff_jrSeries_real, Real.norm_eq_abs,
      abs_of_nonneg (Rat.cast_nonneg.mpr (jrCoeff_nonneg n))]
  rw [hEq] at hr
  exact not_tendsto_abs_jrTerm_zero hx hr

/-- Outside the closed disc $|x| \le 27/256$, the power series `∑ a_n x^n` diverges. -/
theorem not_summable_jrSeries_of_crit_lt_abs {x : ℝ} (hx : 27 / 256 < |x|) :
    ¬ Summable fun n ↦ (jrCoeff n : ℝ) * x ^ n := by
  intro hs
  have hlim : Tendsto (fun n : ℕ ↦ |(jrCoeff n : ℝ) * x ^ n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hs.tendsto_atTop_zero.abs
  have hEq : (fun n : ℕ ↦ |(jrCoeff n : ℝ) * x ^ n|) =
      fun n : ℕ ↦ (jrCoeff n : ℝ) * |x| ^ n := by
    ext n
    rw [abs_mul, abs_pow, abs_of_nonneg (Rat.cast_nonneg.mpr (jrCoeff_nonneg n))]
  rw [hEq] at hlim
  exact not_tendsto_abs_jrTerm_zero hx hlim

/-- The radius of convergence of `jrSeries ℝ` is exactly `27 / 256`. -/
theorem radius_jrSeries : (jrSeries ℝ).radius = (‖(27 / 256 : ℝ)‖₊ : ℝ≥0∞) := by
  apply le_antisymm
  · rw [PowerSeries.radius_def]
    refine iSup₂_le fun r hr ↦ ?_
    have hr_le : (r : ℝ) ≤ 27 / 256 := by
      by_contra hgt
      push Not at hgt
      have hcrit : 27 / 256 < |(r : ℝ)| := hgt.trans_le (le_abs_self _)
      exact not_isRestricted_jrSeries_of_crit_lt_abs hcrit hr
    have hnn : r ≤ ‖(27 / 256 : ℝ)‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 256)]
      exact hr_le
    exact ENNReal.coe_le_coe.mpr hnn
  · rw [← eNorm_eq_nnNorm]
    exact PowerSeries.le_radius_of_isRestricted (isRestricted_jrSeries_of_abs_le (by norm_num))

/-- **Erratum witness (`main.tex:84`).** While `main.tex:84` writes $x \le 27/256$ for the
convergence region of $g(x)$, the point $x = -1$ satisfies $-1 \le 27/256$ yet `jrSeries ℝ`
is neither summable nor restricted at $-1$. -/
theorem jrSeries_diverges_at_neg_one :
    (-1 : ℝ) ≤ 27 / 256 ∧ ¬ Summable (fun n ↦ (jrCoeff n : ℝ) * (-1 : ℝ) ^ n) ∧
      ¬ (jrSeries ℝ).IsRestricted (-1) :=
  ⟨by norm_num,
    not_summable_jrSeries_of_crit_lt_abs (by norm_num),
    not_isRestricted_jrSeries_of_crit_lt_abs (by norm_num)⟩

/-! ### Part 2: Algebraic equation for `jrEval` and exact value `g(27/256) = 5/27` -/

private lemma summable_norm_C (c x : ℝ) :
    Summable fun n ↦ ‖coeff n (C c) • x ^ n‖ := by
  have h1 : Summable fun n : ℕ ↦ ‖coeff (n + 1) (C c) • x ^ (n + 1)‖ := by
    simp
  exact (summable_nat_add_iff 1).mp h1

private lemma summable_norm_X (x : ℝ) :
    Summable fun n ↦ ‖coeff n (X : ℝ⟦X⟧) • x ^ n‖ := by
  have h2 : Summable fun n : ℕ ↦ ‖coeff (n + 2) (X : ℝ⟦X⟧) • x ^ (n + 2)‖ := by
    simp [coeff_X]
  exact (summable_nat_add_iff 2).mp h2

private lemma summable_norm_neg {f : ℝ⟦X⟧} {x : ℝ}
    (hf : Summable fun n ↦ ‖coeff n f • x ^ n‖) :
    Summable fun n ↦ ‖coeff n (-f) • x ^ n‖ := by
  refine hf.congr fun n ↦ ?_
  simp [norm_neg]

private lemma summable_norm_add {f g : ℝ⟦X⟧} {x : ℝ}
    (hf : Summable fun n ↦ ‖coeff n f • x ^ n‖)
    (hg : Summable fun n ↦ ‖coeff n g • x ^ n‖) :
    Summable fun n ↦ ‖coeff n (f + g) • x ^ n‖ := by
  refine (hf.add hg).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [map_add, add_smul]
  exact norm_add_le _ _

private lemma summable_norm_sub {f g : ℝ⟦X⟧} {x : ℝ}
    (hf : Summable fun n ↦ ‖coeff n f • x ^ n‖)
    (hg : Summable fun n ↦ ‖coeff n g • x ^ n‖) :
    Summable fun n ↦ ‖coeff n (f - g) • x ^ n‖ := by
  rw [sub_eq_add_neg]
  exact summable_norm_add hf (summable_norm_neg hg)

private lemma summable_norm_mul {f g : ℝ⟦X⟧} {x : ℝ}
    (hf : Summable fun n ↦ ‖coeff n f • x ^ n‖)
    (hg : Summable fun n ↦ ‖coeff n g • x ^ n‖) :
    Summable fun n ↦ ‖coeff n (f * g) • x ^ n‖ := by
  have hprod := summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg
  refine hprod.congr fun n ↦ ?_
  congr 1
  rw [coeff_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add, smul_mul_smul_comm]

private lemma summable_norm_pow {f : ℝ⟦X⟧} {x : ℝ}
    (hf : Summable fun n ↦ ‖coeff n f • x ^ n‖) (k : ℕ) :
    Summable fun n ↦ ‖coeff n (f ^ k) • x ^ n‖ := by
  induction k with
  | zero =>
    rw [pow_zero, ← map_one (C : ℝ →+* ℝ⟦X⟧)]
    exact summable_norm_C 1 x
  | succ k ih =>
    rw [pow_succ]
    exact summable_norm_mul ih hf

private lemma summable_norm_ofNat (k : ℕ) [k.AtLeastTwo] (x : ℝ) :
    Summable fun n ↦ ‖coeff n (OfNat.ofNat k : ℝ⟦X⟧) • x ^ n‖ := by
  rw [← map_ofNat (C : ℝ →+* ℝ⟦X⟧) k]
  exact summable_norm_C _ x

private lemma evalAt_sub_of_summable_norm {f g : ℝ⟦X⟧} {x : ℝ}
    (hf : Summable fun n ↦ ‖coeff n f • x ^ n‖)
    (hg : Summable fun n ↦ ‖coeff n g • x ^ n‖) :
    (f - g).evalAt x = f.evalAt x - g.evalAt x := by
  rw [sub_eq_add_neg, evalAt_add_of_summable_norm hf (summable_norm_neg hg),
    evalAt_neg, sub_eq_add_neg]

private lemma evalAt_pow_of_summable_norm {f : ℝ⟦X⟧} {x : ℝ}
    (hf : Summable fun n ↦ ‖coeff n f • x ^ n‖) (k : ℕ) :
    (f ^ k).evalAt x = (f.evalAt x) ^ k := by
  induction k with
  | zero => simp [evalAt_one]
  | succ k ih =>
    rw [pow_succ, evalAt_mul_of_summable_norm (summable_norm_pow hf k) hf, ih, pow_succ]

private lemma evalAt_ofNat_eq (k : ℕ) [k.AtLeastTwo] (x : ℝ) :
    (OfNat.ofNat k : ℝ⟦X⟧).evalAt x = (OfNat.ofNat k : ℝ) := by
  rw [← map_ofNat (C : ℝ →+* ℝ⟦X⟧) k, evalAt_C, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- On the closed convergence disc $|x| \le 27/256$, the real evaluation $y = g(x)$ satisfies
`jrAlgPoly x y = 0`. -/
theorem jrAlgPoly_evalAt_of_abs_le {x : ℝ} (hx : |x| ≤ 27 / 256) :
    jrAlgPoly x (jrEval x) = 0 := by
  have hX : Summable fun n ↦ ‖coeff n (X : ℝ⟦X⟧) • x ^ n‖ := summable_norm_X x
  have hg : Summable fun n ↦ ‖coeff n (jrSeries ℝ) • x ^ n‖ :=
    summable_norm_jrSeries_of_abs_le hx
  have h1 : Summable fun n ↦ ‖coeff n ((1 : ℝ⟦X⟧)) • x ^ n‖ := by
    rw [← map_one (C : ℝ →+* ℝ⟦X⟧)]
    exact summable_norm_C 1 x
  have hX2 : Summable fun n ↦ ‖coeff n ((X : ℝ⟦X⟧) ^ 2) • x ^ n‖ := summable_norm_pow hX 2
  have hX3 : Summable fun n ↦ ‖coeff n ((X : ℝ⟦X⟧) ^ 3) • x ^ n‖ := summable_norm_pow hX 3
  have hg2 : Summable fun n ↦ ‖coeff n ((jrSeries ℝ) ^ 2) • x ^ n‖ := summable_norm_pow hg 2
  have hg3 : Summable fun n ↦ ‖coeff n ((jrSeries ℝ) ^ 3) • x ^ n‖ := summable_norm_pow hg 3
  have hg4 : Summable fun n ↦ ‖coeff n ((jrSeries ℝ) ^ 4) • x ^ n‖ := summable_norm_pow hg 4
  have hc11X : Summable fun n ↦ ‖coeff n (11 * (X : ℝ⟦X⟧)) • x ^ n‖ :=
    summable_norm_mul (summable_norm_ofNat 11 x) hX
  have hp1 : Summable fun n ↦ ‖coeff n ((X : ℝ⟦X⟧) ^ 2 + 11 * X - 1) • x ^ n‖ :=
    summable_norm_sub (summable_norm_add hX2 hc11X) h1
  have ht1 : Summable fun n ↦ ‖coeff n ((X : ℝ⟦X⟧) * (X ^ 2 + 11 * X - 1)) • x ^ n‖ :=
    summable_norm_mul hX hp1
  have hp2 : Summable fun n ↦
      ‖coeff n (4 * (X : ℝ⟦X⟧) ^ 3 + 25 * X ^ 2 - 14 * X + 1) • x ^ n‖ :=
    summable_norm_add
      (summable_norm_sub
        (summable_norm_add
          (summable_norm_mul (summable_norm_ofNat 4 x) hX3)
          (summable_norm_mul (summable_norm_ofNat 25 x) hX2))
        (summable_norm_mul (summable_norm_ofNat 14 x) hX))
      h1
  have ht2 : Summable fun n ↦
      ‖coeff n ((4 * (X : ℝ⟦X⟧) ^ 3 + 25 * X ^ 2 - 14 * X + 1) * jrSeries ℝ) • x ^ n‖ :=
    summable_norm_mul hp2 hg
  have hp3 : Summable fun n ↦ ‖coeff n (6 * (X : ℝ⟦X⟧) ^ 2 + 17 * X + 3) • x ^ n‖ :=
    summable_norm_add
      (summable_norm_add
        (summable_norm_mul (summable_norm_ofNat 6 x) hX2)
        (summable_norm_mul (summable_norm_ofNat 17 x) hX))
      (summable_norm_ofNat 3 x)
  have ht3 : Summable fun n ↦
      ‖coeff n ((X : ℝ⟦X⟧) * (6 * X ^ 2 + 17 * X + 3) * (jrSeries ℝ) ^ 2) • x ^ n‖ :=
    summable_norm_mul (summable_norm_mul hX hp3) hg2
  have hp4 : Summable fun n ↦ ‖coeff n (4 * (X : ℝ⟦X⟧) + 3) • x ^ n‖ :=
    summable_norm_add (summable_norm_mul (summable_norm_ofNat 4 x) hX)
      (summable_norm_ofNat 3 x)
  have ht4 : Summable fun n ↦
      ‖coeff n ((X : ℝ⟦X⟧) ^ 2 * (4 * X + 3) * (jrSeries ℝ) ^ 3) • x ^ n‖ :=
    summable_norm_mul (summable_norm_mul hX2 hp4) hg3
  have ht5 : Summable fun n ↦ ‖coeff n ((X : ℝ⟦X⟧) ^ 3 * (jrSeries ℝ) ^ 4) • x ^ n‖ :=
    summable_norm_mul hX3 hg4
  have hzero : (jrAlgPoly (X : ℝ⟦X⟧) (jrSeries ℝ)).evalAt x = 0 := by
    rw [jrAlgPoly_jrSeries ℝ, evalAt_zero]
  rw [jrAlgPoly_def] at hzero
  rw [evalAt_add_of_summable_norm
      (summable_norm_add (summable_norm_add (summable_norm_add ht1 ht2) ht3) ht4) ht5,
    evalAt_add_of_summable_norm (summable_norm_add (summable_norm_add ht1 ht2) ht3) ht4,
    evalAt_add_of_summable_norm (summable_norm_add ht1 ht2) ht3,
    evalAt_add_of_summable_norm ht1 ht2,
    evalAt_mul_of_summable_norm hX hp1,
    evalAt_sub_of_summable_norm (summable_norm_add hX2 hc11X) h1,
    evalAt_add_of_summable_norm hX2 hc11X,
    evalAt_mul_of_summable_norm (summable_norm_ofNat 11 x) hX,
    evalAt_mul_of_summable_norm hp2 hg,
    evalAt_add_of_summable_norm
      (summable_norm_sub
        (summable_norm_add
          (summable_norm_mul (summable_norm_ofNat 4 x) hX3)
          (summable_norm_mul (summable_norm_ofNat 25 x) hX2))
        (summable_norm_mul (summable_norm_ofNat 14 x) hX))
      h1,
    evalAt_sub_of_summable_norm
      (summable_norm_add
        (summable_norm_mul (summable_norm_ofNat 4 x) hX3)
        (summable_norm_mul (summable_norm_ofNat 25 x) hX2))
      (summable_norm_mul (summable_norm_ofNat 14 x) hX),
    evalAt_add_of_summable_norm
      (summable_norm_mul (summable_norm_ofNat 4 x) hX3)
      (summable_norm_mul (summable_norm_ofNat 25 x) hX2),
    evalAt_mul_of_summable_norm (summable_norm_ofNat 4 x) hX3,
    evalAt_mul_of_summable_norm (summable_norm_ofNat 25 x) hX2,
    evalAt_mul_of_summable_norm (summable_norm_ofNat 14 x) hX,
    evalAt_mul_of_summable_norm (summable_norm_mul hX hp3) hg2,
    evalAt_mul_of_summable_norm hX hp3,
    evalAt_add_of_summable_norm
      (summable_norm_add
        (summable_norm_mul (summable_norm_ofNat 6 x) hX2)
        (summable_norm_mul (summable_norm_ofNat 17 x) hX))
      (summable_norm_ofNat 3 x),
    evalAt_add_of_summable_norm
      (summable_norm_mul (summable_norm_ofNat 6 x) hX2)
      (summable_norm_mul (summable_norm_ofNat 17 x) hX),
    evalAt_mul_of_summable_norm (summable_norm_ofNat 6 x) hX2,
    evalAt_mul_of_summable_norm (summable_norm_ofNat 17 x) hX,
    evalAt_mul_of_summable_norm (summable_norm_mul hX2 hp4) hg3,
    evalAt_mul_of_summable_norm hX2 hp4,
    evalAt_add_of_summable_norm (summable_norm_mul (summable_norm_ofNat 4 x) hX)
      (summable_norm_ofNat 3 x),
    evalAt_mul_of_summable_norm (summable_norm_ofNat 4 x) hX,
    evalAt_mul_of_summable_norm hX3 hg4,
    evalAt_pow_of_summable_norm hX 2,
    evalAt_pow_of_summable_norm hX 3,
    evalAt_pow_of_summable_norm hg 2,
    evalAt_pow_of_summable_norm hg 3,
    evalAt_pow_of_summable_norm hg 4,
    evalAt_X, evalAt_one,
    evalAt_ofNat_eq 11 x, evalAt_ofNat_eq 4 x, evalAt_ofNat_eq 25 x, evalAt_ofNat_eq 14 x,
    evalAt_ofNat_eq 6 x, evalAt_ofNat_eq 17 x, evalAt_ofNat_eq 3 x] at hzero
  rw [jrAlgPoly_def, jrEval_def]
  exact hzero

/-- Exact evaluation $g(27/256) = 5/27$ (`main.tex:83, 96-97`). -/
theorem jrEval_crit : jrEval (jrCritArg : ℝ) = (jrCritVal : ℝ) := by
  have hcrit : |(jrCritArg : ℝ)| ≤ 27 / 256 := by
    rw [jrCritArg_def]
    norm_num
  have hpoly := jrAlgPoly_evalAt_of_abs_le hcrit
  set y : ℝ := jrEval (jrCritArg : ℝ)
  have hfac :
      jrAlgPoly (jrCritArg : ℝ) y =
        (27 * y - 5) ^ 2 * (27 * y ^ 2 + 886 * y + 12123) / 16777216 := by
    rw [jrAlgPoly_def, jrCritArg_def]
    push_cast
    ring
  have hquad_pos : 0 < 27 * y ^ 2 + 886 * y + 12123 := by
    have hsq :
        27 * y ^ 2 + 886 * y + 12123 = 27 * (y + 443 / 27) ^ 2 + 131072 / 27 := by
      ring
    rw [hsq]
    positivity
  rw [hfac] at hpoly
  have hnum : (27 * y - 5) ^ 2 * (27 * y ^ 2 + 886 * y + 12123) = 0 := by
    linarith
  have hsq0 : (27 * y - 5) ^ 2 = 0 :=
    (mul_eq_zero.mp hnum).resolve_right hquad_pos.ne'
  have hlin : 27 * y - 5 = 0 := sq_eq_zero_iff.mp hsq0
  rw [jrCritVal_def]
  push_cast
  linarith

/-! ### Part 3: Critique of Section 2.2 of `[JR]` -/

/-- Auxiliary constant $B := \frac{16}{27}\sqrt{\frac{3}{2\pi}}$ from Section 2.2 of `[JR]`
(`main.tex:100-101`). -/
noncomputable def jrJR_B : ℝ :=
  (16 / 27 : ℝ) * Real.sqrt (3 / (2 * Real.pi))

/-- Unfolding formula for `jrJR_B`. -/
theorem jrJR_B_def : jrJR_B = (16 / 27 : ℝ) * Real.sqrt (3 / (2 * Real.pi)) := by rfl

/-- Jackson–Richmond's proposed formula for $c$ from Section 2.2 of `[JR]`:
$c_{\mathrm{JR}} := \frac{27}{2}\sqrt{\frac{3}{2}} \cdot A \cdot B$ (`main.tex:100`). -/
noncomputable def jrJR_c : ℝ :=
  (27 / 2 : ℝ) * Real.sqrt (3 / 2) * (jrCritVal : ℝ) * jrJR_B

/-- Unfolding formula for `jrJR_c`. -/
theorem jrJR_c_def :
    jrJR_c = (27 / 2 : ℝ) * Real.sqrt (3 / 2) * (jrCritVal : ℝ) * jrJR_B := by rfl

/-- Simplified closed form $c_{\mathrm{JR}} = \frac{20}{9\sqrt{\pi}}$. -/
theorem jrJR_c_eq : jrJR_c = 20 / (9 * Real.sqrt Real.pi) := by
  rw [jrJR_c_def, jrJR_B_def, jrCritVal_def]
  push_cast
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hmul :
      Real.sqrt (3 / 2) * Real.sqrt (3 / (2 * Real.pi)) = (3 / 2) / Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by norm_num)]
    have harg : (3 / 2 : ℝ) * (3 / (2 * Real.pi)) = (3 / 2 : ℝ) ^ 2 / Real.pi := by ring
    rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  calc
    (27 / 2 : ℝ) * Real.sqrt (3 / 2) * (5 / 27 : ℝ) *
        ((16 / 27 : ℝ) * Real.sqrt (3 / (2 * Real.pi)))
      = ((27 / 2 : ℝ) * (5 / 27 : ℝ) * (16 / 27 : ℝ)) *
          (Real.sqrt (3 / 2) * Real.sqrt (3 / (2 * Real.pi))) := by ring
    _ = (40 / 27 : ℝ) * ((3 / 2 : ℝ) / Real.sqrt Real.pi) := by rw [hmul]; ring
    _ = 20 / (9 * Real.sqrt Real.pi) := by field_simp; ring

/-- **Lindemann (`main.tex:101`).** $B = \frac{16}{27}\sqrt{\frac{3}{2\pi}}$ is transcendental
over $\mathbb{Q}$. -/
theorem jrJR_B_transcendental : Transcendental ℚ jrJR_B := by
  intro hB
  have hB2_eq : jrJR_B ^ 2 = (16 / 27 : ℝ) ^ 2 * (3 / (2 * Real.pi)) := by
    rw [jrJR_B_def, mul_pow, Real.sq_sqrt (by positivity)]
  have hpi_eq : Real.pi = ((128 / 243 : ℚ) : ℝ) * (jrJR_B ^ 2)⁻¹ := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hB2_eq]
    push_cast
    field_simp
    ring
  have hB2_alg : IsAlgebraic ℚ (jrJR_B ^ 2) := hB.pow 2
  have hinv_alg : IsAlgebraic ℚ ((jrJR_B ^ 2)⁻¹) := IsAlgebraic.inv_iff.mpr hB2_alg
  have hpi_alg : IsAlgebraic ℚ Real.pi := by
    rw [hpi_eq]
    exact (isAlgebraic_ratCast ℚ (128 / 243)).mul hinv_alg
  exact Real.transcendental_rat_pi hpi_alg

/-- Irrationality of $B$ over $\mathbb{Q}$. -/
theorem jrJR_B_irrational : Irrational jrJR_B :=
  jrJR_B_transcendental.irrational

/-- Jackson–Richmond's proposed constant $c_{\mathrm{JR}}$ is transcendental over $\mathbb{Q}$. -/
theorem jrJR_c_transcendental : Transcendental ℚ jrJR_c := by
  intro hc
  have hpi_eq : Real.pi = ((400 / 81 : ℚ) : ℝ) * (jrJR_c ^ 2)⁻¹ := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [jrJR_c_eq, div_pow, mul_pow, hsq]
    push_cast
    field_simp
    ring
  have hc2_alg : IsAlgebraic ℚ (jrJR_c ^ 2) := hc.pow 2
  have hinv_alg : IsAlgebraic ℚ ((jrJR_c ^ 2)⁻¹) := IsAlgebraic.inv_iff.mpr hc2_alg
  have hpi_alg : IsAlgebraic ℚ Real.pi := by
    rw [hpi_eq]
    exact (isAlgebraic_ratCast ℚ (400 / 81)).mul hinv_alg
  exact Real.transcendental_rat_pi hpi_alg

/-- Irrationality of $c_{\mathrm{JR}}$ over $\mathbb{Q}$. -/
theorem jrJR_c_irrational : Irrational jrJR_c :=
  jrJR_c_transcendental.irrational

/-- $c_{\mathrm{JR}}$ cannot equal any rational number (`main.tex:101-102`). -/
theorem jrJR_c_ne_rat (q : ℚ) : jrJR_c ≠ (q : ℝ) :=
  fun h ↦ jrJR_c_transcendental (h ▸ isAlgebraic_ratCast ℚ q)

/-- $c_{\mathrm{JR}}$ cannot equal the true constant `jrConst = 10/27`. -/
theorem jrJR_c_ne_jrConst : jrJR_c ≠ (jrConst : ℝ) :=
  jrJR_c_ne_rat jrConst

/-- Numerical bounds $1.253754 < c_{\mathrm{JR}} < 1.253755$ (`main.tex:103`). -/
theorem jrJR_c_bounds : (1.253754 : ℝ) < jrJR_c ∧ jrJR_c < (1.253755 : ℝ) := by
  rw [jrJR_c_eq]
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hden_pos : 0 < 9 * Real.sqrt Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hden_pos]
    have hpi_lt : Real.pi < (20 / (9 * 1.253754 : ℝ)) ^ 2 :=
      Real.pi_lt_d6.trans (by norm_num)
    have hsqrt_lt : Real.sqrt Real.pi < 20 / (9 * 1.253754 : ℝ) :=
      (Real.sqrt_lt' (by positivity)).mpr hpi_lt
    linarith
  · rw [div_lt_iff₀ hden_pos]
    have hpi_gt : (20 / (9 * 1.253755 : ℝ)) ^ 2 < Real.pi :=
      lt_trans (by norm_num) Real.pi_gt_d6
    have hsqrt_gt : 20 / (9 * 1.253755 : ℝ) < Real.sqrt Real.pi :=
      Real.lt_sqrt_of_sq_lt hpi_gt
    linarith

/-- Strict lower bound $1 < c_{\mathrm{JR}}$ (`main.tex:103`). -/
theorem jrJR_c_gt_one : 1 < jrJR_c := by
  linarith [jrJR_c_bounds.1]

/-- Upper bound `jrConst ≤ 1` (`10/27 ≤ 1`). -/
theorem jrConst_le_one : (jrConst : ℝ) ≤ 1 := by
  rw [jrConst_def]
  norm_num

/-- Any limit of `jrRatio 2 n` as $n \to \infty$ satisfies $c \le 1$ (`main.tex:103`). -/
theorem jrRatio_two_limit_le_one {c : ℝ}
    (hc : Tendsto (fun n ↦ (jrRatio 2 n : ℝ)) atTop (𝓝 c)) : c ≤ 1 := by
  have hev : ∀ᶠ n in atTop, (jrRatio 2 n : ℝ) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast (jrRatio_two_lt_one hn).le
  exact le_of_tendsto hc hev

/-- Second obstruction (`main.tex:103`): $A_2(n)$ cannot converge to $c_{\mathrm{JR}}$ because
$A_2(n) < 1$ for all $n \ge 1$ while $c_{\mathrm{JR}} > 1$. -/
theorem not_tendsto_jrRatio_two_jrJR_c :
    ¬ Tendsto (fun n ↦ (jrRatio 2 n : ℝ)) atTop (𝓝 jrJR_c) :=
  fun h ↦ jrJR_c_gt_one.not_ge (jrRatio_two_limit_le_one h)

end Papers.arxiv_2402_05938
