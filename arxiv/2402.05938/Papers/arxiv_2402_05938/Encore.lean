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

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2402_05938.Basic
public import Papers.arxiv_2402_05938.ExactRatios

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Encore Limits and Tabulated Values for `arXiv:2402.05938`

This module establishes the general asymptotic limit formula
$$B_r := \lim_{n \to \infty} A_r(n) = r \left(\frac{5}{27}\right)^{r-1} \qquad (r \ge 1),$$
verifies the exact rational values of $B_r$ for $2 \le r \le 11$, and proves rational rounding
bounds matching the decimal list in the Encore section of the paper. All results are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_05938.jrLagrangeBasePoly_weighted_sum`: polynomial derivative identity
  $\sum_{j=0}^{3r-3} [x^j]\bigl(x^{r-1}(1-3x+x^2)^{r-1}\bigr)\,(r+1+j)\,4^{3r-3-j}$
  $= 2\cdot 5^{r-1}$ for all $r \ge 1$.
- `Papers.arxiv_2402_05938.jrRatio_tendsto`: general limit
  $\lim_{n\to\infty} A_r(n) = r (5/27)^{r-1}$ for all $r \ge 1$.
- `Papers.arxiv_2402_05938.jrEncoreLimit`: rational limit value $B_r = r (5/27)^{r-1}$.
- `Papers.arxiv_2402_05938.jrEncoreLimit_list_two_to_eleven`: exact rational list of $B_r$ for
  $2 \le r \le 11$.
- `Papers.arxiv_2402_05938.jrEncoreDecimalTable`,
  `Papers.arxiv_2402_05938.jrEncoreLimit_decimal_forall₂`: verified decimal approximations of
  $B_r$ for $2 \le r \le 11$.

## Source correspondence

- `main.tex:115-122`: `jrEncoreLimit`, `jrRatio_tendsto`, `jrRatio_tendsto_encoreLimit`.
- `main.tex:128,136,143`: `jrEncoreLimit_two`, `jrEncoreLimit_three`, `jrEncoreLimit_four`.
- `main.tex:149-155`: `jrEncoreLimit_list_two_to_eleven`.
- `main.tex:156-163`: `jrEncoreDecimalTable`, `jrEncoreLimit_decimal_forall₂`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_05938

/-! ### Polynomial derivative identity and general limit $B_r = r (5/27)^{r-1}$ -/

private lemma jrPoly_eval_sum_side {r : ℕ} (hr : 1 ≤ r) :
    (Polynomial.derivative
        (Polynomial.X ^ (r + 1) * jrLagrangeBasePoly r)).eval (1 / 4 : ℚ) *
      (4 : ℚ) ^ (4 * r - 3) =
      ∑ j ∈ Finset.range (3 * r - 2),
        (jrLagrangeBasePoly r).coeff j * ((r : ℚ) + 1 + j) * (4 : ℚ) ^ (3 * r - 3 - j) := by
  have hdeg : (jrLagrangeBasePoly r).natDegree < 3 * r - 2 := by
    have hle := natDegree_jrLagrangeBasePoly_le r
    omega
  have hpoly :
      jrLagrangeBasePoly r =
        ∑ j ∈ Finset.range (3 * r - 2),
          Polynomial.C ((jrLagrangeBasePoly r).coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' (jrLagrangeBasePoly r) hdeg
  have hF :
      Polynomial.X ^ (r + 1) * jrLagrangeBasePoly r =
        ∑ j ∈ Finset.range (3 * r - 2),
          Polynomial.C ((jrLagrangeBasePoly r).coeff j) * Polynomial.X ^ (r + 1 + j) := by
    conv_lhs => rw [hpoly]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm, ← pow_add]
  rw [hF, map_sum, Polynomial.eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < 3 * r - 2 := Finset.mem_range.mp hj
  rw [Polynomial.derivative_C_mul_X_pow]
  have hexp : r + 1 + j - 1 = r + j := by omega
  rw [hexp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have h4exp : 4 * r - 3 = (r + j) + (3 * r - 3 - j) := by omega
  have hpow4 :
      (1 / 4 : ℚ) ^ (r + j) * (4 : ℚ) ^ (4 * r - 3) = (4 : ℚ) ^ (3 * r - 3 - j) := by
    rw [h4exp, pow_add (4 : ℚ) (r + j) (3 * r - 3 - j), ← mul_assoc, ← mul_pow]
    norm_num
  push_cast
  calc
    (jrLagrangeBasePoly r).coeff j * ((r : ℚ) + 1 + j) * (1 / 4 : ℚ) ^ (r + j) *
        (4 : ℚ) ^ (4 * r - 3)
      = (jrLagrangeBasePoly r).coeff j * ((r : ℚ) + 1 + j) *
          ((1 / 4 : ℚ) ^ (r + j) * (4 : ℚ) ^ (4 * r - 3)) := by ring
    _ = (jrLagrangeBasePoly r).coeff j * ((r : ℚ) + 1 + j) * (4 : ℚ) ^ (3 * r - 3 - j) := by
        rw [hpow4]

private lemma jrPoly_eval_prod_side {r : ℕ} (hr : 1 ≤ r) :
    (Polynomial.derivative
        (Polynomial.X ^ (r + 1) * jrLagrangeBasePoly r)).eval (1 / 4 : ℚ) *
      (4 : ℚ) ^ (4 * r - 3) = 2 * (5 : ℚ) ^ (r - 1) := by
  have hF :
      Polynomial.X ^ (r + 1) * jrLagrangeBasePoly r =
        Polynomial.X ^ (2 * r) * (1 - 3 * Polynomial.X + Polynomial.X ^ 2) ^ (r - 1) := by
    rw [jrLagrangeBasePoly_def, ← mul_assoc, ← pow_add]
    have hexp : r + 1 + (r - 1) = 2 * r := by omega
    rw [hexp]
  rw [hF]
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp only [mul_one, Nat.sub_self, pow_zero]
    rw [show 4 * 1 - 3 = 1 by omega, pow_one, Polynomial.derivative_X_pow]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Polynomial.eval_mul,
      Polynomial.eval_X]
    norm_num
  · set Q : Polynomial ℚ := 1 - 3 * Polynomial.X + Polynomial.X ^ 2
    have hQ_eval : Q.eval (1 / 4 : ℚ) = 5 / 16 := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_pow]
      norm_num
    have hdQ_eval : (Polynomial.derivative Q).eval (1 / 4 : ℚ) = -5 / 2 := by
      simp only [Q, Polynomial.derivative_add, Polynomial.derivative_sub,
        Polynomial.derivative_one, zero_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
        Polynomial.derivative_X, mul_one, Polynomial.eval_add, Polynomial.eval_neg,
        Polynomial.eval_ofNat, Polynomial.eval_mul, Polynomial.eval_X, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one]
      norm_num
    have hk : r - 1 = (r - 2) + 1 := by omega
    have h2r : 2 * r = (2 * r - 1) + 1 := by omega
    rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, hk,
      Polynomial.derivative_pow_succ]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, hQ_eval, hdQ_eval]
    have hpow516 : (5 / 16 : ℚ) ^ (r - 2 + 1) = (5 / 16 : ℚ) * (5 / 16 : ℚ) ^ (r - 2) := by
      rw [pow_add, pow_one]
      ring
    have hpow14 : (1 / 4 : ℚ) ^ (2 * r) = (1 / 4 : ℚ) * (1 / 4 : ℚ) ^ (2 * r - 1) := by
      conv_lhs => rw [h2r]
      rw [pow_add, pow_one, mul_comm]
    have hpref :
        ((2 * r : ℕ) : ℚ) * (1 / 4 : ℚ) ^ (2 * r - 1) *
            ((5 / 16 : ℚ) * (5 / 16 : ℚ) ^ (r - 2)) +
          ((1 / 4 : ℚ) * (1 / 4 : ℚ) ^ (2 * r - 1)) *
            ((((r - 2 : ℕ) : ℚ) + 1) * (5 / 16 : ℚ) ^ (r - 2) * (-5 / 2 : ℚ)) =
          (5 / 8 : ℚ) * (1 / 4 : ℚ) ^ (2 * r - 1) * (5 / 16 : ℚ) ^ (r - 2) := by
      have hrcast : ((r - 2 : ℕ) : ℚ) + 1 = (r : ℚ) - 1 := by
        have hr_le : 2 ≤ r := hr2
        rw [Nat.cast_sub hr_le]
        push_cast
        ring
      have h2rcast : ((2 * r : ℕ) : ℚ) = 2 * (r : ℚ) := by push_cast; ring
      rw [hrcast, h2rcast]
      ring
    rw [hpow516, hpow14, hpref]
    have h516 :
        (5 / 16 : ℚ) ^ (r - 2) = (5 : ℚ) ^ (r - 2) * (1 / 4 : ℚ) ^ (2 * (r - 2)) := by
      rw [show (5 / 16 : ℚ) = 5 * (1 / 4 : ℚ) ^ 2 by norm_num, mul_pow, ← pow_mul]
    have h4exp : 4 * r - 3 = ((2 * r - 1) + 2 * (r - 2)) + 2 := by omega
    rw [h516, h4exp, pow_add (4 : ℚ) ((2 * r - 1) + 2 * (r - 2)) 2]
    have hcancel :
        (1 / 4 : ℚ) ^ (2 * r - 1 + 2 * (r - 2)) * (4 : ℚ) ^ (2 * r - 1 + 2 * (r - 2)) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (5 / 8 : ℚ) * (1 / 4 : ℚ) ^ (2 * r - 1) *
          ((5 : ℚ) ^ (r - 2) * (1 / 4 : ℚ) ^ (2 * (r - 2))) *
          ((4 : ℚ) ^ (2 * r - 1 + 2 * (r - 2)) * (4 : ℚ) ^ 2)
        = (5 / 8 : ℚ) * (4 : ℚ) ^ 2 * (5 : ℚ) ^ (r - 2) *
            ((1 / 4 : ℚ) ^ (2 * r - 1) * (1 / 4 : ℚ) ^ (2 * (r - 2)) *
              (4 : ℚ) ^ (2 * r - 1 + 2 * (r - 2))) := by ring
      _ = (5 / 8 : ℚ) * (4 : ℚ) ^ 2 * (5 : ℚ) ^ (r - 2) *
            ((1 / 4 : ℚ) ^ (2 * r - 1 + 2 * (r - 2)) *
              (4 : ℚ) ^ (2 * r - 1 + 2 * (r - 2))) := by
          rw [← pow_add (1 / 4 : ℚ)]
      _ = (5 / 8 : ℚ) * (4 : ℚ) ^ 2 * (5 : ℚ) ^ (r - 2) * 1 := by rw [hcancel]
      _ = 2 * ((5 : ℚ) ^ (r - 2) * 5) := by ring
      _ = 2 * (5 : ℚ) ^ (r - 2 + 1) := by rw [← pow_succ]

/-- Weighted binomial-like coefficient identity obtained by evaluating
$\frac{d}{dx}\bigl(x^{r+1}\cdot \mathrm{jrLagrangeBasePoly}(r)\bigr)$ at $x = 1/4$:
$$\sum_{j=0}^{3r-3} [x^j]\bigl(x^{r-1}(1-3x+x^2)^{r-1}\bigr)\,(r+1+j)\,4^{3r-3-j}
  = 2\cdot 5^{r-1}$$
for all $r \ge 1$. -/
theorem jrLagrangeBasePoly_weighted_sum {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range (3 * r - 2),
      (jrLagrangeBasePoly r).coeff j * ((r : ℚ) + 1 + j) * (4 : ℚ) ^ (3 * r - 3 - j) =
      2 * (5 : ℚ) ^ (r - 1) := by
  rw [← jrPoly_eval_sum_side hr, jrPoly_eval_prod_side hr]

private lemma tendsto_add_div_natCast (a c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ a + c / (n : ℝ)) Filter.atTop (nhds a) := by
  have h : Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [add_zero] using tendsto_const_nhds.add h

private lemma tendsto_sub_div_natCast (a c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ a - c / (n : ℝ)) Filter.atTop (nhds a) := by
  have h : Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [sub_zero] using tendsto_const_nhds.sub h

private lemma tendsto_finset_prod_range {f : ℕ → ℕ → ℝ} {c : ℝ} (m : ℕ)
    (hf : ∀ i ∈ Finset.range m, Filter.Tendsto (f i) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n ↦ ∏ i ∈ Finset.range m, f i n) Filter.atTop (nhds (c ^ m)) := by
  induction m with
  | zero =>
    simp only [Finset.prod_range_zero, pow_zero]
    exact tendsto_const_nhds
  | succ m ih =>
    simp only [Finset.prod_range_succ, pow_succ]
    refine (ih fun i hi ↦ hf i ?_).mul (hf m (Finset.self_mem_range_succ m))
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))

private lemma tendsto_finset_sum_range {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (m : ℕ)
    (hf : ∀ i ∈ Finset.range m, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range m, f i n) Filter.atTop
      (nhds (∑ i ∈ Finset.range m, g i)) := by
  induction m with
  | zero =>
    simp only [Finset.sum_range_zero]
    exact tendsto_const_nhds
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    refine (ih fun i hi ↦ hf i ?_).add (hf m (Finset.self_mem_range_succ m))
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))

private lemma jrRatio_summand_eq_normalized {r n j : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hj : j < 3 * r - 2) :
    ((jrLagrangeBasePoly r).coeff j : ℝ) * (3 * (r : ℝ) * ((r : ℝ) + 1 + j) / 2) *
        ((∏ i ∈ Finset.range (3 * r - 3 - j), (4 * (n : ℝ) + 2 + i)) *
          ((n : ℝ) + 1) * (∏ i ∈ Finset.range j, ((n : ℝ) - 1 - i))) /
        (∏ i ∈ Finset.range (3 * r - 2), (3 * (n : ℝ) + 3 + i)) =
      ((jrLagrangeBasePoly r).coeff j : ℝ) * (3 * (r : ℝ) * ((r : ℝ) + 1 + j) / 2) *
        ((∏ i ∈ Finset.range (3 * r - 3 - j), (4 + (2 + (i : ℝ)) / (n : ℝ))) *
          (1 + 1 / (n : ℝ)) * (∏ i ∈ Finset.range j, (1 - (1 + (i : ℝ)) / (n : ℝ)))) /
        (∏ i ∈ Finset.range (3 * r - 2), (3 + (3 + (i : ℝ)) / (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hnpow0 : (n : ℝ) ^ (3 * r - 2) ≠ 0 := pow_ne_zero _ hn0
  have hsplit : 3 * r - 2 = (3 * r - 3 - j) + 1 + j := by omega
  have hdiv_prod :
      ∀ (m : ℕ) (g : ℕ → ℝ),
        (∏ i ∈ Finset.range m, g i) / (n : ℝ) ^ m =
          ∏ i ∈ Finset.range m, g i / (n : ℝ) := by
    intro m g
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ, mul_div_mul_comm, ih]
  have h1 :
      (∏ i ∈ Finset.range (3 * r - 3 - j), (4 * (n : ℝ) + 2 + i)) /
          (n : ℝ) ^ (3 * r - 3 - j) =
        ∏ i ∈ Finset.range (3 * r - 3 - j), (4 + (2 + (i : ℝ)) / (n : ℝ)) := by
    rw [hdiv_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    field_simp
    ring
  have h2 : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp
  have h3 :
      (∏ i ∈ Finset.range j, ((n : ℝ) - 1 - i)) / (n : ℝ) ^ j =
        ∏ i ∈ Finset.range j, (1 - (1 + (i : ℝ)) / (n : ℝ)) := by
    rw [hdiv_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    field_simp
    ring
  have h4 :
      (∏ i ∈ Finset.range (3 * r - 2), (3 * (n : ℝ) + 3 + i)) / (n : ℝ) ^ (3 * r - 2) =
        ∏ i ∈ Finset.range (3 * r - 2), (3 + (3 + (i : ℝ)) / (n : ℝ)) := by
    rw [hdiv_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    field_simp
    ring
  have hpow :
      (n : ℝ) ^ (3 * r - 2) = (n : ℝ) ^ (3 * r - 3 - j) * (n : ℝ) * (n : ℝ) ^ j := by
    rw [hsplit, pow_add, pow_add, pow_one]
  have hnum_div :
      ((∏ i ∈ Finset.range (3 * r - 3 - j), (4 * (n : ℝ) + 2 + i)) * ((n : ℝ) + 1) *
          (∏ i ∈ Finset.range j, ((n : ℝ) - 1 - i))) /
        (n : ℝ) ^ (3 * r - 2) =
      ((∏ i ∈ Finset.range (3 * r - 3 - j), (4 * (n : ℝ) + 2 + i)) /
          (n : ℝ) ^ (3 * r - 3 - j)) *
        (((n : ℝ) + 1) / (n : ℝ)) *
        ((∏ i ∈ Finset.range j, ((n : ℝ) - 1 - i)) / (n : ℝ) ^ j) := by
    rw [hpow]
    ring
  have hP4 : (∏ i ∈ Finset.range (3 * r - 2), (3 * (n : ℝ) + 3 + i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  have hP4_div :
      (∏ i ∈ Finset.range (3 * r - 2), (3 * (n : ℝ) + 3 + i)) / (n : ℝ) ^ (3 * r - 2) ≠ 0 :=
    div_ne_zero hP4 hnpow0
  rw [← h1, ← h2, ← h3, ← h4, ← hnum_div]
  field_simp

/-- **General Encore Limit (`main.tex:121`).** For every integer $r \ge 1$,
$$\lim_{n \to \infty} A_r(n) = r \left(\frac{5}{27}\right)^{r-1}.$$ -/
theorem jrRatio_tendsto {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun n ↦ (jrRatio r n : ℝ)) Filter.atTop
      (nhds ((r : ℝ) * (5 / 27 : ℝ) ^ (r - 1))) := by
  have h_eq :
      (fun n : ℕ ↦ (jrRatio r n : ℝ)) =ᶠ[Filter.atTop]
        fun n : ℕ ↦
          ∑ j ∈ Finset.range (3 * r - 2),
            ((jrLagrangeBasePoly r).coeff j : ℝ) * (3 * (r : ℝ) * ((r : ℝ) + 1 + j) / 2) *
              ((∏ i ∈ Finset.range (3 * r - 3 - j), (4 + (2 + (i : ℝ)) / (n : ℝ))) *
                (1 + 1 / (n : ℝ)) *
                (∏ i ∈ Finset.range j, (1 - (1 + (i : ℝ)) / (n : ℝ)))) /
              (∏ i ∈ Finset.range (3 * r - 2), (3 + (3 + (i : ℝ)) / (n : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [jrRatio_eq_sum_range hr hn]
    push_cast
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact jrRatio_summand_eq_normalized hr hn (Finset.mem_range.mp hj)
  rw [Filter.tendsto_congr' h_eq]
  have hsum_lim :
      Filter.Tendsto
        (fun n : ℕ ↦
          ∑ j ∈ Finset.range (3 * r - 2),
            ((jrLagrangeBasePoly r).coeff j : ℝ) * (3 * (r : ℝ) * ((r : ℝ) + 1 + j) / 2) *
              ((∏ i ∈ Finset.range (3 * r - 3 - j), (4 + (2 + (i : ℝ)) / (n : ℝ))) *
                (1 + 1 / (n : ℝ)) *
                (∏ i ∈ Finset.range j, (1 - (1 + (i : ℝ)) / (n : ℝ)))) /
              (∏ i ∈ Finset.range (3 * r - 2), (3 + (3 + (i : ℝ)) / (n : ℝ))))
        Filter.atTop
        (nhds
          (∑ j ∈ Finset.range (3 * r - 2),
            ((jrLagrangeBasePoly r).coeff j : ℝ) * (3 * (r : ℝ) * ((r : ℝ) + 1 + j) / 2) *
              (4 : ℝ) ^ (3 * r - 3 - j) / (3 : ℝ) ^ (3 * r - 2))) := by
    refine tendsto_finset_sum_range (3 * r - 2) fun j _ ↦ ?_
    have hp1 :
        Filter.Tendsto
          (fun n : ℕ ↦ ∏ i ∈ Finset.range (3 * r - 3 - j), (4 + (2 + (i : ℝ)) / (n : ℝ)))
          Filter.atTop (nhds ((4 : ℝ) ^ (3 * r - 3 - j))) :=
      tendsto_finset_prod_range _ fun i _ ↦ tendsto_add_div_natCast 4 (2 + (i : ℝ))
    have hp2 :
        Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) Filter.atTop (nhds 1) :=
      tendsto_add_div_natCast 1 1
    have hp3 :
        Filter.Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range j, (1 - (1 + (i : ℝ)) / (n : ℝ)))
          Filter.atTop (nhds ((1 : ℝ) ^ j)) :=
      tendsto_finset_prod_range _ fun i _ ↦ tendsto_sub_div_natCast 1 (1 + (i : ℝ))
    have hden :
        Filter.Tendsto
          (fun n : ℕ ↦ ∏ i ∈ Finset.range (3 * r - 2), (3 + (3 + (i : ℝ)) / (n : ℝ)))
          Filter.atTop (nhds ((3 : ℝ) ^ (3 * r - 2))) :=
      tendsto_finset_prod_range _ fun i _ ↦ tendsto_add_div_natCast 3 (3 + (i : ℝ))
    have hnum :=
      (tendsto_const_nhds
          (x := ((jrLagrangeBasePoly r).coeff j : ℝ) *
            (3 * (r : ℝ) * ((r : ℝ) + 1 + j) / 2))).mul
        ((hp1.mul hp2).mul hp3)
    have hdiv :
        Filter.Tendsto
          (fun n : ℕ ↦
            ((jrLagrangeBasePoly r).coeff j : ℝ) * (3 * (r : ℝ) * ((r : ℝ) + 1 + j) / 2) *
              ((∏ i ∈ Finset.range (3 * r - 3 - j), (4 + (2 + (i : ℝ)) / (n : ℝ))) *
                (1 + 1 / (n : ℝ)) *
                (∏ i ∈ Finset.range j, (1 - (1 + (i : ℝ)) / (n : ℝ)))) /
              (∏ i ∈ Finset.range (3 * r - 2), (3 + (3 + (i : ℝ)) / (n : ℝ))))
          Filter.atTop
          (nhds
            (((jrLagrangeBasePoly r).coeff j : ℝ) *
              (3 * (r : ℝ) * ((r : ℝ) + 1 + j) / 2) *
              ((4 : ℝ) ^ (3 * r - 3 - j) * 1 * (1 : ℝ) ^ j) /
              (3 : ℝ) ^ (3 * r - 2))) :=
      (hnum.div hden (by positivity)).congr fun _ ↦ rfl
    simpa only [one_pow, mul_one] using hdiv
  have hsum_rat :
      (∑ j ∈ Finset.range (3 * r - 2),
        (jrLagrangeBasePoly r).coeff j * (3 * (r : ℚ) * ((r : ℚ) + 1 + j) / 2) *
          (4 : ℚ) ^ (3 * r - 3 - j) / (3 : ℚ) ^ (3 * r - 2)) =
        (r : ℚ) * (5 / 27 : ℚ) ^ (r - 1) := by
    have hfactor :
        (∑ j ∈ Finset.range (3 * r - 2),
          (jrLagrangeBasePoly r).coeff j * (3 * (r : ℚ) * ((r : ℚ) + 1 + j) / 2) *
            (4 : ℚ) ^ (3 * r - 3 - j) / (3 : ℚ) ^ (3 * r - 2)) =
          (3 * (r : ℚ) / (2 * (3 : ℚ) ^ (3 * r - 2))) *
            ∑ j ∈ Finset.range (3 * r - 2),
              (jrLagrangeBasePoly r).coeff j * ((r : ℚ) + 1 + j) *
                (4 : ℚ) ^ (3 * r - 3 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfactor, jrLagrangeBasePoly_weighted_sum hr]
    have h3r : 3 * r - 2 = 3 * (r - 1) + 1 := by omega
    rw [h3r, pow_succ, show (3 : ℚ) ^ (3 * (r - 1)) = (27 : ℚ) ^ (r - 1) by
      rw [pow_mul]; norm_num]
    have h27 : (27 : ℚ) ^ (r - 1) ≠ 0 := by positivity
    rw [div_pow]
    field_simp
  have hsum_real :
      (∑ j ∈ Finset.range (3 * r - 2),
        ((jrLagrangeBasePoly r).coeff j : ℝ) * (3 * (r : ℝ) * ((r : ℝ) + 1 + j) / 2) *
          (4 : ℝ) ^ (3 * r - 3 - j) / (3 : ℝ) ^ (3 * r - 2)) =
        (r : ℝ) * (5 / 27 : ℝ) ^ (r - 1) := by
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hsum_rat
    push_cast at hcast
    exact hcast
  rw [← hsum_real]
  exact hsum_lim

/-! ### Exact rational limits $B_r$ and decimal table for $2 \le r \le 11$ -/

/-- Exact asymptotic limit $B_r := \lim_{n\to\infty} A_r(n) = r (5/27)^{r-1} \in \mathbb{Q}$. -/
def jrEncoreLimit (r : ℕ) : ℚ :=
  (r : ℚ) * (5 / 27 : ℚ) ^ (r - 1)

/-- Unfolding formula for `jrEncoreLimit`. -/
theorem jrEncoreLimit_def (r : ℕ) :
    jrEncoreLimit r = (r : ℚ) * (5 / 27 : ℚ) ^ (r - 1) := by rfl

/-- Strict positivity $0 < B_r$ for all $r \ge 1$. -/
theorem jrEncoreLimit_pos {r : ℕ} (hr : 1 ≤ r) : 0 < jrEncoreLimit r := by
  rw [jrEncoreLimit_def]
  have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  positivity

/-- At $r = 1$, $B_1 = 1$. -/
@[simp]
theorem jrEncoreLimit_one : jrEncoreLimit 1 = 1 := by
  rw [jrEncoreLimit_def]
  norm_num

/-- At $r = 2$, `jrEncoreLimit 2` coincides with `jrConst = 10/27` (`main.tex:128`). -/
theorem jrEncoreLimit_two : jrEncoreLimit 2 = jrConst := by
  rw [jrEncoreLimit_def, jrConst_def]
  norm_num

/-- At $r = 3$, $B_3 = 25/243$ (`main.tex:136`). -/
theorem jrEncoreLimit_three : jrEncoreLimit 3 = 25 / 243 := by
  rw [jrEncoreLimit_def]
  norm_num

/-- At $r = 4$, $B_4 = 500/19683$ (`main.tex:143`). -/
theorem jrEncoreLimit_four : jrEncoreLimit 4 = 500 / 19683 := by
  rw [jrEncoreLimit_def]
  norm_num

/-- Restatement of `jrRatio_tendsto` in terms of `jrEncoreLimit`. -/
theorem jrRatio_tendsto_encoreLimit {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun n ↦ (jrRatio r n : ℝ)) Filter.atTop
      (nhds ((jrEncoreLimit r : ℚ) : ℝ)) := by
  have hcast : ((jrEncoreLimit r : ℚ) : ℝ) = (r : ℝ) * (5 / 27 : ℝ) ^ (r - 1) := by
    rw [jrEncoreLimit_def]
    push_cast
    norm_num
  rw [hcast]
  exact jrRatio_tendsto hr

/-- Exact list of rational limits $[B_2, B_3, \dots, B_{11}]$ (`main.tex:149-155`). -/
theorem jrEncoreLimit_list_two_to_eleven :
    List.map jrEncoreLimit (List.range' 2 10) =
      [ 10 / 27,
        25 / 243,
        500 / 19683,
        3125 / 531441,
        6250 / 4782969,
        109375 / 387420489,
        625000 / 10460353203,
        390625 / 31381059609,
        19531250 / 7625597484987,
        107421875 / 205891132094649 ] := by
  simp only [List.range', List.map_cons, List.map_nil, jrEncoreLimit_def]
  norm_num

/-- Tabulated decimal approximations `(r, dec_r, places_r)` for $2 \le r \le 11$ from
`main.tex:158-163`. -/
def jrEncoreDecimalTable : List (ℕ × ℚ × ℕ) :=
  [ (2, 0.3703703704, 10),
    (3, 0.1028806584, 10),
    (4, 0.02540263171, 11),
    (5, 0.005880238822, 12),
    (6, 0.001306719738, 12),
    (7, 0.0002823159928, 13),
    (8, 0.00005974941647, 14),
    (9, 0.00001244779510, 14),
    (10, 0.000002561274712, 15),
    (11, 0.0000005217411450, 16) ]

/-- Unfolding formula for `jrEncoreDecimalTable`. -/
theorem jrEncoreDecimalTable_def :
    jrEncoreDecimalTable =
      [ (2, 0.3703703704, 10),
        (3, 0.1028806584, 10),
        (4, 0.02540263171, 11),
        (5, 0.005880238822, 12),
        (6, 0.001306719738, 12),
        (7, 0.0002823159928, 13),
        (8, 0.00005974941647, 14),
        (9, 0.00001244779510, 14),
        (10, 0.000002561274712, 15),
        (11, 0.0000005217411450, 16) ] := by rfl

/-- The decimal list `[0.3703703704, ..., 0.0000005217411450]` from `main.tex:158-163`. -/
def jrEncoreDecimals : List ℚ :=
  [ 0.3703703704,
    0.1028806584,
    0.02540263171,
    0.005880238822,
    0.001306719738,
    0.0002823159928,
    0.00005974941647,
    0.00001244779510,
    0.000002561274712,
    0.0000005217411450 ]

/-- Unfolding formula for `jrEncoreDecimals`. -/
theorem jrEncoreDecimals_def :
    jrEncoreDecimals =
      [ 0.3703703704,
        0.1028806584,
        0.02540263171,
        0.005880238822,
        0.001306719738,
        0.0002823159928,
        0.00005974941647,
        0.00001244779510,
        0.000002561274712,
        0.0000005217411450 ] := by rfl

/-- The decimal column of `jrEncoreDecimalTable` equals `jrEncoreDecimals`. -/
theorem jrEncoreDecimalTable_decimals :
    jrEncoreDecimalTable.map (fun e ↦ e.2.1) = jrEncoreDecimals := by
  rw [jrEncoreDecimalTable_def, jrEncoreDecimals_def]
  simp

/-- The index column of `jrEncoreDecimalTable` is `[2, 3, ..., 11]`. -/
theorem jrEncoreDecimalTable_indices :
    jrEncoreDecimalTable.map Prod.fst = List.range' 2 10 := by
  rw [jrEncoreDecimalTable_def]
  simp [List.range']

/-- Every decimal approximation in `main.tex:158-163` agrees with the exact rational limit $B_r$
to within half a unit in the last decimal place. -/
theorem jrEncoreLimit_decimal_forall₂ :
    List.Forall₂
      (fun r (dp : ℚ × ℕ) ↦ |jrEncoreLimit r - dp.1| ≤ (1 / 2 : ℚ) * (10 : ℚ)⁻¹ ^ dp.2)
      (List.range' 2 10)
      (jrEncoreDecimalTable.map Prod.snd) := by
  rw [jrEncoreDecimalTable_def]
  simp only [List.range', List.map_cons, List.map_nil, List.forall₂_cons, jrEncoreLimit_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, List.Forall₂.nil⟩

/-- Membership form of `jrEncoreLimit_decimal_forall₂`: every `(r, dec_r, places_r)` in
`jrEncoreDecimalTable` satisfies
`|jrEncoreLimit r - dec_r| ≤ (1 / 2 : ℚ) * (10 : ℚ)⁻¹ ^ places_r`. -/
theorem jrEncoreDecimalTable_spec :
    ∀ entry ∈ jrEncoreDecimalTable,
      |jrEncoreLimit entry.1 - entry.2.1| ≤ (1 / 2 : ℚ) * (10 : ℚ)⁻¹ ^ entry.2.2 := by
  rw [jrEncoreDecimalTable_def]
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [jrEncoreLimit_def]
      norm_num

end Papers.arxiv_2402_05938
