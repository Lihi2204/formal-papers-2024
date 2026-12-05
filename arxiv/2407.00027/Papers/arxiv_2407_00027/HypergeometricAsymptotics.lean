module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Elizabeth Teodorescu, "A mathematical
   model for droplet separation by surface tension using contact cantilevers -- applications to
   {\it{in situ}} diagnosis and treatment", arXiv:2407.00027 (v1),
   https://arxiv.org/abs/2407.00027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Papers.arxiv_2407_00027.PinchOffHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Hypergeometric Power Series and Near-Wetting Asymptotics (`arXiv:2407.00027v1`)

Formalizes the power series expansion and near-perfect wetting asymptotics `\vartheta \to 0^+`
from Section 3.3.2 (`Cantilever_meniscus.tex:462-498`):

1. Exact power series coefficients of `₃F₂(1/2, 1, 3/2; 5/4, 7/4; x)` at orders `0, 1, 2`,
   refutation of the literal `8 / 77` quadratic term (`Cantilever_meniscus.tex:469`), and a
   uniform `O(|x|^3)` remainder estimate on `|x| \le 1 / 2`;
2. Exact Gamma reflection ratio `-4 \Gamma(5/4)\Gamma(7/4)/\Gamma(1/2)^2 = -3\sqrt{2}/4` and
   refutation of the literal `-3\sqrt{2}` claim (`Cantilever_meniscus.tex:486`);
3. Exact logarithmic asymptotic `\vartheta \to 0^+` of `meniscusIntegral (\cos \vartheta)` and
   `₃F₂(1/2, 1, 3/2; 5/4, 7/4; \cos^2 \vartheta)` (and `1 - \vartheta^2`) proved via dominated
   convergence on `(0, 1]`;
4. Evaluation and refutation of the paper's proposed constant `paperAsympConst` and
   `-3\sqrt{2} \ln \vartheta` asymptotic (`Cantilever_meniscus.tex:485-495`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2407_00027.generalizedCoeff_threeTwo_zero`
* `Papers.arxiv_2407_00027.generalizedCoeff_threeTwo_one`
* `Papers.arxiv_2407_00027.generalizedCoeff_threeTwo_two`
* `Papers.arxiv_2407_00027.literal_series_coeff_two_false`
* `Papers.arxiv_2407_00027.threeTwo_series_expansion_approx`
* `Papers.arxiv_2407_00027.gamma_reflection_ratio_eq`
* `Papers.arxiv_2407_00027.literal_gamma_ratio_false`
* `Papers.arxiv_2407_00027.meniscusIntegralAsympConst`
* `Papers.arxiv_2407_00027.trueThreeTwoAsympConst`
* `Papers.arxiv_2407_00027.tendsto_meniscusIntegral_add_log`
* `Papers.arxiv_2407_00027.tendsto_threeTwo_cos_sq_add_log`
* `Papers.arxiv_2407_00027.tendsto_threeTwo_one_sub_sq_add_log`
* `Papers.arxiv_2407_00027.paperAsympConst`
* `Papers.arxiv_2407_00027.digamma_one_half_add_digamma_one_add_two_euler`
* `Papers.arxiv_2407_00027.one_lt_paperAsympConst`
* `Papers.arxiv_2407_00027.paperAsympConst_ne_trueThreeTwoAsympConst`
* `Papers.arxiv_2407_00027.not_tendsto_threeTwo_paper_formula`
* `Papers.arxiv_2407_00027.not_tendsto_threeTwo_cos_sq_paper_formula`

## Source correspondence

* `Cantilever_meniscus.tex:465-470` (`₃F₂` series):
  `generalizedCoeff_threeTwo_zero`, `generalizedCoeff_threeTwo_one`,
  `generalizedCoeff_threeTwo_two`, `literal_series_coeff_two_false`,
  `threeTwo_series_expansion_approx`.
* `Cantilever_meniscus.tex:485-498` (near-perfect wetting asymptotic):
  `gamma_reflection_ratio_eq`, `literal_gamma_ratio_false`, `meniscusIntegralAsympConst`,
  `trueThreeTwoAsympConst`, `tendsto_meniscusIntegral_add_log`,
  `tendsto_threeTwo_cos_sq_add_log`, `tendsto_threeTwo_one_sub_sq_add_log`.
* `Cantilever_meniscus.tex:485-495` (refutation of literal `-3\sqrt{2}\ln\vartheta + c`):
  `paperAsympConst`, `digamma_one_half_add_digamma_one_add_two_euler`,
  `paperAsympConst_ne_trueThreeTwoAsympConst`, `not_tendsto_threeTwo_paper_formula`,
  `not_tendsto_threeTwo_cos_sq_paper_formula`.

## Formalization Notes

* `Cantilever_meniscus.tex:469`: the quadratic coefficient in `₃F₂(1/2, 1, 3/2; 5/4, 7/4; x)`
  is `16 / 77`, not `8 / 77` (`generalizedCoeff_threeTwo_two`, `literal_series_coeff_two_false`).
* `Cantilever_meniscus.tex:486`: the Gamma reflection ratio
  `-4 \Gamma(5/4)\Gamma(7/4)/\Gamma(1/2)^2` equals `-3\sqrt{2}/4`, not `-3\sqrt{2}`
  (`gamma_reflection_ratio_eq`, `literal_gamma_ratio_false`).
* `Cantilever_meniscus.tex:485-495`: the constant `c` (`paperAsympConst`) differs from
  `trueThreeTwoAsympConst` (`paperAsympConst_ne_trueThreeTwoAsympConst`), and
  `₃F₂(1/2, 1, 3/2; 5/4, 7/4; 1 - \vartheta^2) + 3\sqrt{2}\ln\vartheta` (as well as with
  `\cos^2 \vartheta`) does not converge to `paperAsympConst` (`not_tendsto_threeTwo_paper_formula`,
  `not_tendsto_threeTwo_cos_sq_paper_formula`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2407_00027

/-! ### 1. Power Series Expansion of `₃F₂(1/2, 1, 3/2; 5/4, 7/4; x)` -/

/-- Order-`0` coefficient of `₃F₂(1/2, 1, 3/2; 5/4, 7/4; x)`. -/
theorem generalizedCoeff_threeTwo_zero (x : ℝ) :
    Hypergeometric.generalizedCoeff ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] x 0 = 1 :=
  Hypergeometric.generalizedCoeff_zero _ _ x

/-- Order-`1` coefficient `(12 / 35) * x` of `₃F₂(1/2, 1, 3/2; 5/4, 7/4; x)`
(`Cantilever_meniscus.tex:469`). -/
theorem generalizedCoeff_threeTwo_one (x : ℝ) :
    Hypergeometric.generalizedCoeff ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] x 1 =
      (12 / 35) * x := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ascPochhammer_one, Polynomial.eval_X,
    Nat.factorial_one, Nat.cast_one, pow_one, one_mul]
  ring

/-- Order-`2` coefficient `(16 / 77) * x ^ 2` of `₃F₂(1/2, 1, 3/2; 5/4, 7/4; x)`
(repaired coefficient at `Cantilever_meniscus.tex:469`). -/
theorem generalizedCoeff_threeTwo_two (x : ℝ) :
    Hypergeometric.generalizedCoeff ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] x 2 =
      (16 / 77) * x ^ 2 := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ascPochhammer_succ_eval, ascPochhammer_one,
    Polynomial.eval_X, Nat.factorial_two]
  norm_num
  ring

/-- **Refutation of the literal quadratic coefficient (`Cantilever_meniscus.tex:469`)**:
for every `x ≠ 0`, the quadratic term of `₃F₂(1/2, 1, 3/2; 5/4, 7/4; x)` is not
`(8 / 77) * x ^ 2`. -/
theorem literal_series_coeff_two_false {x : ℝ} (hx : x ≠ 0) :
    Hypergeometric.generalizedCoeff ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] x 2 ≠
      (8 / 77) * x ^ 2 := by
  rw [generalizedCoeff_threeTwo_two]
  intro h
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  linarith

section SeriesApproxHelpers

private noncomputable def threeTwoUnitCoeff (k : ℕ) : ℝ :=
  Hypergeometric.generalizedCoeff ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] 1 k

private lemma threeTwoUnitCoeff_pos (k : ℕ) : 0 < threeTwoUnitCoeff k := by
  rw [threeTwoUnitCoeff, Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  have h1 : 0 < (ascPochhammer ℝ k).eval (1 / 2 : ℝ) := ascPochhammer_pos k _ (by norm_num)
  have h2 : 0 < (ascPochhammer ℝ k).eval (1 : ℝ) := ascPochhammer_pos k _ one_pos
  have h3 : 0 < (ascPochhammer ℝ k).eval (3 / 2 : ℝ) := ascPochhammer_pos k _ (by norm_num)
  have h4 : 0 < (ascPochhammer ℝ k).eval (5 / 4 : ℝ) := ascPochhammer_pos k _ (by norm_num)
  have h5 : 0 < (ascPochhammer ℝ k).eval (7 / 4 : ℝ) := ascPochhammer_pos k _ (by norm_num)
  positivity

private lemma threeTwoUnitCoeff_succ_le (k : ℕ) :
    threeTwoUnitCoeff (k + 1) ≤ threeTwoUnitCoeff k := by
  have hk_fac : (((k + 1).factorial : ℝ) ≠ 0) := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb : ∀ j : Fin 2, (ascPochhammer ℝ (k + 1)).eval (![5 / 4, 7 / 4] j) ≠ 0 := by
    intro j
    fin_cases j <;> exact (ascPochhammer_pos (k + 1) _ (by norm_num)).ne'
  rw [threeTwoUnitCoeff, threeTwoUnitCoeff,
    Hypergeometric.generalizedCoeff_succ _ _ 1 k hk_fac hb, Fin.prod_univ_three,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_one]
  have hratio_le :
      ((1 / 2 + (k : ℝ)) * (1 + k) * (3 / 2 + k)) /
          (((k : ℝ) + 1) * ((5 / 4 + k) * (7 / 4 + k))) ≤ 1 := by
    have hden_pos : 0 < (((k : ℝ) + 1) * ((5 / 4 + k) * (7 / 4 + k))) := by positivity
    rw [div_le_one hden_pos]
    have hk1 : (1 + (k : ℝ)) = (k : ℝ) + 1 := by ring
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact mul_le_of_le_one_left (threeTwoUnitCoeff_pos k).le hratio_le

private lemma threeTwoUnitCoeff_le_one (k : ℕ) : threeTwoUnitCoeff k ≤ 1 := by
  induction k with
  | zero =>
    rw [threeTwoUnitCoeff, Hypergeometric.generalizedCoeff_zero]
  | succ k ih =>
    exact (threeTwoUnitCoeff_succ_le k).trans ih

private lemma generalizedCoeff_threeTwo_eq_mul_pow (x : ℝ) (k : ℕ) :
    Hypergeometric.generalizedCoeff ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] x k =
      threeTwoUnitCoeff k * x ^ k := by
  rw [threeTwoUnitCoeff, Hypergeometric.generalizedCoeff_def,
    Hypergeometric.generalizedCoeff_def, one_pow, mul_one]
  ring

end SeriesApproxHelpers

/-- **Quantitative polynomial approximation (`Cantilever_meniscus.tex:469`)**:
for `|x| ≤ 1 / 2`, the hypergeometric function `₃F₂(1/2, 1, 3/2; 5/4, 7/4; x)` agrees with
`1 + (12 / 35) * x + (16 / 77) * x ^ 2` up to `2 * |x| ^ 3`. -/
theorem threeTwo_series_expansion_approx {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] x -
        (1 + (12 / 35) * x + (16 / 77) * x ^ 2)| ≤ 2 * |x| ^ 3 := by
  let f : ℕ → ℝ := Hypergeometric.generalizedCoeff ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] x
  have hf_bound : ∀ k : ℕ, ‖f k‖ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp only [f]
    rw [generalizedCoeff_threeTwo_eq_mul_pow, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (threeTwoUnitCoeff_pos k)]
    have hpow : |x| ^ k ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg x) hx k
    calc threeTwoUnitCoeff k * |x| ^ k
        ≤ 1 * (1 / 2 : ℝ) ^ k :=
          mul_le_mul (threeTwoUnitCoeff_le_one k) hpow (pow_nonneg (abs_nonneg x) k) zero_le_one
      _ = (1 / 2 : ℝ) ^ k := one_mul _
  have hsum : Summable f := Summable.of_norm_bounded summable_geometric_two hf_bound
  have hsplit := hsum.sum_add_tsum_nat_add 3
  have hhead : ∑ k ∈ Finset.range 3, f k = 1 + (12 / 35) * x + (16 / 77) * x ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only [f]
    rw [generalizedCoeff_threeTwo_zero, generalizedCoeff_threeTwo_one,
      generalizedCoeff_threeTwo_two]
  have htail_eq :
      Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] x -
          (1 + (12 / 35) * x + (16 / 77) * x ^ 2) =
        ∑' m : ℕ, f (m + 3) := by
    rw [Hypergeometric.generalized_def]
    change (∑' k : ℕ, f k) - (1 + (12 / 35) * x + (16 / 77) * x ^ 2) = _
    linarith [hsplit, hhead]
  have htail_sum : Summable fun m : ℕ ↦ ‖f (m + 3)‖ :=
    ((summable_nat_add_iff 3).mpr hsum).norm
  have hgeom_mul : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * |x| ^ 3 :=
    summable_geometric_two.mul_right (|x| ^ 3)
  have hterm_le : ∀ m : ℕ, ‖f (m + 3)‖ ≤ (1 / 2 : ℝ) ^ m * |x| ^ 3 := fun m ↦ by
    dsimp only [f]
    rw [generalizedCoeff_threeTwo_eq_mul_pow, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (threeTwoUnitCoeff_pos _), pow_add]
    have hpow : |x| ^ m ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (abs_nonneg x) hx m
    calc threeTwoUnitCoeff (m + 3) * (|x| ^ m * |x| ^ 3)
        ≤ 1 * ((1 / 2 : ℝ) ^ m * |x| ^ 3) :=
          mul_le_mul (threeTwoUnitCoeff_le_one _)
            (mul_le_mul_of_nonneg_right hpow (pow_nonneg (abs_nonneg x) 3))
            (by positivity) zero_le_one
      _ = (1 / 2 : ℝ) ^ m * |x| ^ 3 := one_mul _
  rw [htail_eq, ← Real.norm_eq_abs]
  calc ‖∑' m : ℕ, f (m + 3)‖
      ≤ ∑' m : ℕ, ‖f (m + 3)‖ := norm_tsum_le_tsum_norm htail_sum
    _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m * |x| ^ 3 := htail_sum.tsum_le_tsum hterm_le hgeom_mul
    _ = (∑' m : ℕ, (1 / 2 : ℝ) ^ m) * |x| ^ 3 := tsum_mul_right
    _ = 2 * |x| ^ 3 := by rw [tsum_geometric_two]

/-! ### 2. Gamma Reflection Ratio (`Cantilever_meniscus.tex:486`) -/

/-- **Exact Gamma reflection ratio (`Cantilever_meniscus.tex:486`)**:
`-4 * (\Gamma(5/4) * \Gamma(7/4) / \Gamma(1/2)^2) = -3\sqrt{2}/4`. -/
theorem gamma_reflection_ratio_eq :
    -4 * (Real.Gamma (5 / 4) * Real.Gamma (7 / 4) / Real.Gamma (1 / 2) ^ 2) =
      -(3 * √2 / 4) := by
  have h54 : Real.Gamma (5 / 4 : ℝ) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h74 : Real.Gamma (7 / 4 : ℝ) = (3 / 4 : ℝ) * Real.Gamma (3 / 4) := by
    rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hrefl : Real.Gamma (1 / 4 : ℝ) * Real.Gamma (3 / 4) = π * √2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show π * (1 / 4 : ℝ) = π / 4 by ring,
      Real.sin_pi_div_four] at h
    rw [h]
    have hs2 : (√2 : ℝ) ≠ 0 := by positivity
    field_simp [hs2]
    rw [Real.sq_sqrt (by norm_num)]
  have hhalf : Real.Gamma (1 / 2 : ℝ) ^ 2 = π := by
    rw [Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  rw [h54, h74, hhalf]
  calc -4 * ((1 / 4 * Real.Gamma (1 / 4)) * (3 / 4 * Real.Gamma (3 / 4)) / π)
      = -4 * ((3 / 16) * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) / π) := by ring
    _ = -4 * ((3 / 16) * (π * √2) / π) := by rw [hrefl]
    _ = -(3 * √2 / 4) := by field_simp [hpi_ne]; ring

/-- **Refutation of the literal Gamma ratio (`Cantilever_meniscus.tex:486`)**:
`-4 * (\Gamma(5/4) * \Gamma(7/4) / \Gamma(1/2)^2)` does not equal `-3\sqrt{2}`. -/
theorem literal_gamma_ratio_false :
    -4 * (Real.Gamma (5 / 4) * Real.Gamma (7 / 4) / Real.Gamma (1 / 2) ^ 2) ≠ -(3 * √2) := by
  rw [gamma_reflection_ratio_eq]
  intro h
  have hs2 : (0 : ℝ) < √2 := by positivity
  linarith

/-! ### 3. Exact `\vartheta \to 0^+` Logarithmic Asymptotic -/

/-- Exact constant term in the near-perfect wetting expansion
`meniscusIntegral (\cos \vartheta) + \sqrt{2} \ln \vartheta \to meniscusIntegralAsympConst`. -/
def meniscusIntegralAsympConst : ℝ :=
  2 - 2 * √2 + √2 * (3 * Real.log 2 - Real.log (1 + √2))

/-- Definitional expansion of `meniscusIntegralAsympConst`. -/
theorem meniscusIntegralAsympConst_def :
    meniscusIntegralAsympConst =
      2 - 2 * √2 + √2 * (3 * Real.log 2 - Real.log (1 + √2)) := by
  rfl

/-- Exact constant term in the near-perfect wetting expansion of
`₃F₂(1/2, 1, 3/2; 5/4, 7/4; \cos^2 \vartheta) + (3\sqrt{2}/4) \ln \vartheta`. -/
def trueThreeTwoAsympConst : ℝ :=
  (3 / 4) * meniscusIntegralAsympConst

/-- Definitional expansion of `trueThreeTwoAsympConst`. -/
theorem trueThreeTwoAsympConst_def :
    trueThreeTwoAsympConst = (3 / 4) * meniscusIntegralAsympConst := by
  rfl

section AsymptoticHelpers

private lemma cos_mem_Ico_of_mem_Ioo_pi_div_three {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 3) :
    1 / 2 < Real.cos ϑ ∧ Real.cos ϑ < 1 := by
  have h1 : 1 / 2 < Real.cos ϑ := by
    have hlt := Real.strictAntiOn_cos ⟨hϑ0.le, by linarith [hϑ1, Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hϑ1
    rwa [Real.cos_pi_div_three] at hlt
  have h2 : Real.cos ϑ < 1 := by
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩
      ⟨hϑ0.le, by linarith [hϑ1, Real.pi_pos]⟩ hϑ0
    rwa [Real.cos_zero] at hlt
  exact ⟨h1, h2⟩

private lemma meniscusIntegral_eq_sub_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    meniscusIntegral a =
      ∫ u in (0 : ℝ)..1,
        √a * (1 - u) / (√(u * (u + (1 - a) / a)) * √(1 + a - a * u)) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun lam ↦ (lam * a) / √((1 - lam) * (1 - lam ^ 2 * a ^ 2))) (1 : ℝ)
    (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [sub_self, sub_zero] at hsub
  rw [meniscusIntegral_apply, ← hsub, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have hu1 : u ≤ 1 := hu.2
  have h1u_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hr_pos : 0 < (1 - a) / a := div_pos (sub_pos.mpr ha1) ha0
  have hur_pos : 0 < u * (u + (1 - a) / a) := mul_pos hu0 (by linarith)
  have h1a_pos : 0 < 1 + a - a * u := by nlinarith
  have hrad_eq :
      (1 - (1 - u)) * (1 - (1 - u) ^ 2 * a ^ 2) =
        a * (u * (u + (1 - a) / a)) * (1 + a - a * u) := by
    field_simp [ha0.ne']
    ring
  rw [hrad_eq, Real.sqrt_mul (mul_nonneg ha0.le hur_pos.le),
    Real.sqrt_mul ha0.le (u * (u + (1 - a) / a))]
  have hsa_ne : √a ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
  have hsur_ne : √(u * (u + (1 - a) / a)) ≠ 0 := (Real.sqrt_pos.mpr hur_pos).ne'
  have hs1a_ne : √(1 + a - a * u) ≠ 0 := (Real.sqrt_pos.mpr h1a_pos).ne'
  have hsqa : √a * √a = a := Real.mul_self_sqrt ha0.le
  calc (1 - u) * a / (√a * √(u * (u + (1 - a) / a)) * √(1 + a - a * u))
      = (1 - u) * (√a * √a) / (√a * √(u * (u + (1 - a) / a)) * √(1 + a - a * u)) := by
        rw [hsqa]
    _ = √a * (1 - u) / (√(u * (u + (1 - a) / a)) * √(1 + a - a * u)) := by
        field_simp [hsa_ne, hsur_ne, hs1a_ne]

private lemma intervalIntegrable_inv_sqrt_mul_add {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (fun u : ℝ ↦ 1 / √(u * (u + r))) volume 0 1 := by
  have hdom : IntervalIntegrable (fun u : ℝ ↦ (1 / √r) * u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2))).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hdom ⊢
  have hcont : ContinuousOn (fun u : ℝ ↦ 1 / √(u * (u + r))) (Set.Ioc 0 1) := by
    intro u hu
    have hpos : 0 < u * (u + r) := mul_pos hu.1 (by linarith [hu.1, hr])
    have hmul : ContinuousAt (fun x : ℝ ↦ x * (x + r)) u :=
      continuousAt_id.mul (continuousAt_id.add continuousAt_const)
    exact (ContinuousAt.div continuousAt_const (Real.continuous_sqrt.continuousAt.comp hmul)
      (Real.sqrt_pos.mpr hpos).ne').continuousWithinAt
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with u hu
  have hu0 : 0 < u := hu.1
  have hle : u * r ≤ u * (u + r) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
  have hsqrt_le : √u * √r ≤ √(u * (u + r)) := by
    rw [← Real.sqrt_mul hu0.le r]
    exact Real.sqrt_le_sqrt hle
  have hpos_l : 0 < √u * √r := mul_pos (Real.sqrt_pos.mpr hu0) (Real.sqrt_pos.mpr hr)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc 1 / √(u * (u + r))
      ≤ 1 / (√u * √r) := one_div_le_one_div_of_le hpos_l hsqrt_le
    _ = (1 / √r) * u ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow]
      ring

private lemma integral_inv_sqrt_mul_add_eq {r : ℝ} (hr : 0 < r) :
    ∫ u in (0 : ℝ)..1, 1 / √(u * (u + r)) =
      2 * Real.log (1 + √(1 + r)) - Real.log r := by
  let f : ℝ → ℝ := fun u ↦ 1 / √(u * (u + r))
  let Φ : ℝ → ℝ := fun u ↦ 2 * Real.log (√u + √(u + r))
  have heq_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∫ u in ε..1, f u = 2 * Real.log (1 + √(1 + r)) - 2 * Real.log (√ε + √(ε + r)) := by
    intro ε hε
    have hint : IntervalIntegrable f volume ε 1 :=
      (intervalIntegrable_inv_sqrt_mul_add hr).mono_set (by
        rw [Set.uIcc_of_le hε.2.le, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc_left hε.1.le)
    have hderiv : ∀ u ∈ Set.uIcc ε 1, HasDerivAt Φ (f u) u := by
      intro u hu
      rw [Set.uIcc_of_le hε.2.le] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hε.1 hu.1
      have hur_pos : 0 < u + r := by linarith
      have hd1 : HasDerivAt (fun x : ℝ ↦ √x) (1 / (2 * √u)) u := by
        simpa [one_div] using (hasDerivAt_id u).sqrt hu_pos.ne'
      have hd2_in : HasDerivAt (fun x : ℝ ↦ x + r) 1 u := (hasDerivAt_id u).add_const r
      have hd2 : HasDerivAt (fun x : ℝ ↦ √(x + r)) (1 / (2 * √(u + r))) u := by
        simpa [one_div] using hd2_in.sqrt hur_pos.ne'
      have hsum_pos : 0 < √u + √(u + r) :=
        add_pos (Real.sqrt_pos.mpr hu_pos) (Real.sqrt_pos.mpr hur_pos)
      have hlog := ((hd1.fun_add hd2).log hsum_pos.ne').const_mul 2
      refine hlog.congr_deriv ?_
      dsimp only [f]
      rw [Real.sqrt_mul hu_pos.le]
      have hsu : √u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
      have hsur : √(u + r) ≠ 0 := (Real.sqrt_pos.mpr hur_pos).ne'
      field_simp [hsu, hsur, hsum_pos.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [Φ]
    simp [Real.sqrt_one]
  have hlhs_tend : Tendsto (fun ε : ℝ ↦ ∫ u in ε..1, f u)
      (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, f u)) := by
    have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ u in ε..1, f u) (Set.uIcc 0 1) := by
      refine (intervalIntegral.continuousOn_primitive_interval'
        (intervalIntegrable_inv_sqrt_mul_add hr) Set.right_mem_uIcc).neg.congr ?_
      intro ε _
      exact intervalIntegral.integral_symm 1 ε
    have hc0 : ContinuousWithinAt (fun ε : ℝ ↦ ∫ u in ε..1, f u) (Set.uIcc 0 1) 0 :=
      hcont 0 Set.left_mem_uIcc
    have hto : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝[Set.uIcc 0 1] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨hε.1.le, hε.2.le⟩
    exact hc0.tendsto.comp hto
  have hrhs_tend : Tendsto
      (fun ε : ℝ ↦ 2 * Real.log (1 + √(1 + r)) - 2 * Real.log (√ε + √(ε + r)))
      (𝓝[>] 0) (𝓝 (2 * Real.log (1 + √(1 + r)) - Real.log r)) := by
    have hsum_ca : ContinuousAt (fun ε : ℝ ↦ √ε + √(ε + r)) 0 :=
      (Real.continuous_sqrt.continuousAt).add (ContinuousAt.sqrt (by fun_prop))
    have hsum_ne : √(0 : ℝ) + √(0 + r) ≠ 0 := by
      simp [Real.sqrt_zero, (Real.sqrt_pos.mpr hr).ne']
    have hlog_tend : Tendsto (fun ε : ℝ ↦ 2 * Real.log (√ε + √(ε + r)))
        (𝓝[>] 0) (𝓝 (Real.log r)) := by
      have hca : ContinuousAt (fun ε : ℝ ↦ 2 * Real.log (√ε + √(ε + r))) 0 :=
        continuousAt_const.mul (hsum_ca.log hsum_ne)
      have h0 : 2 * Real.log (√(0 : ℝ) + √(0 + r)) = Real.log r := by
        rw [Real.sqrt_zero, zero_add, zero_add, Real.log_sqrt hr.le]
        ring
      rw [← h0]
      exact hca.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.sub hlog_tend
  have hev : ∀ᶠ ε in 𝓝[>] 0,
      ∫ u in ε..1, f u = 2 * Real.log (1 + √(1 + r)) - 2 * Real.log (√ε + √(ε + r)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε using heq_eps ε hε
  exact tendsto_nhds_unique (hlhs_tend.congr' hev) hrhs_tend

private lemma tendsto_sin_div_self_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[>] 0) (𝓝 1) := by
  have hlow : ∀ᶠ x in 𝓝[>] (0 : ℝ), 1 - x ^ 2 / 6 ≤ Real.sin x / x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have h := Real.sin_gt_sub_cube hx.1
    rw [le_div_iff₀ hx.1]
    nlinarith
  have hup : ∀ᶠ x in 𝓝[>] (0 : ℝ), Real.sin x / x ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (div_le_one hx).mpr (Real.sin_lt hx).le
  have ht : Tendsto (fun x : ℝ ↦ 1 - x ^ 2 / 6) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ 1 - x ^ 2 / 6) 0 := by fun_prop
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds hlow hup

private lemma tendsto_leading_term_add_log :
    Tendsto (fun ϑ : ℝ ↦
        (√(Real.cos ϑ) / √(1 + Real.cos ϑ)) *
            (2 * Real.log (1 + √(1 + (1 - Real.cos ϑ) / Real.cos ϑ)) -
              Real.log ((1 - Real.cos ϑ) / Real.cos ϑ)) +
          √2 * Real.log ϑ)
      (𝓝[>] 0) (𝓝 (√2 * ((3 / 2 : ℝ) * Real.log 2))) := by
  let r : ℝ → ℝ := fun ϑ ↦ (1 - Real.cos ϑ) / Real.cos ϑ
  let c : ℝ → ℝ := fun ϑ ↦ √(Real.cos ϑ) / √(1 + Real.cos ϑ)
  let R : ℝ → ℝ := fun ϑ ↦
    2 * Real.log (1 + √(1 + r ϑ)) - 2 * Real.log (Real.sin (ϑ / 2) / (ϑ / 2)) +
      Real.log 2 + Real.log (Real.cos ϑ)
  have heq : ∀ᶠ ϑ in 𝓝[>] (0 : ℝ),
      c ϑ * (2 * Real.log (1 + √(1 + r ϑ)) - Real.log (r ϑ)) + √2 * Real.log ϑ =
        (√2 - 2 * c ϑ) * Real.log ϑ + c ϑ * R ϑ := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 3)] with ϑ hϑ
    obtain ⟨hcos_half, hcos_lt⟩ := cos_mem_Ico_of_mem_Ioo_pi_div_three hϑ.1 hϑ.2
    have hcos_pos : 0 < Real.cos ϑ := by linarith
    have hsin_pos : 0 < Real.sin (ϑ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hϑ.1]) (by linarith [hϑ.2, Real.pi_pos])
    have h1cos : 1 - Real.cos ϑ = 2 * Real.sin (ϑ / 2) ^ 2 := by
      have h := Real.cos_two_mul (ϑ / 2)
      rw [show 2 * (ϑ / 2) = ϑ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (ϑ / 2)]
    have hdiv_pos : 0 < Real.sin (ϑ / 2) / (ϑ / 2) := div_pos hsin_pos (by linarith [hϑ.1])
    have hr_fac : r ϑ = (ϑ ^ 2 * (Real.sin (ϑ / 2) / (ϑ / 2)) ^ 2) / (2 * Real.cos ϑ) := by
      dsimp only [r]
      rw [h1cos]
      have hϑ_ne : ϑ ≠ 0 := hϑ.1.ne'
      field_simp [hϑ_ne, hcos_pos.ne']
    have hlog_r : Real.log (r ϑ) =
        2 * Real.log ϑ + 2 * Real.log (Real.sin (ϑ / 2) / (ϑ / 2)) -
          Real.log 2 - Real.log (Real.cos ϑ) := by
      have hnum_ne : ϑ ^ 2 * (Real.sin (ϑ / 2) / (ϑ / 2)) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hϑ.1.ne') (pow_ne_zero 2 hdiv_pos.ne')
      have hden_ne : 2 * Real.cos ϑ ≠ 0 := mul_ne_zero two_ne_zero hcos_pos.ne'
      rw [hr_fac, Real.log_div hnum_ne hden_ne,
        Real.log_mul (pow_ne_zero 2 hϑ.1.ne') (pow_ne_zero 2 hdiv_pos.ne'),
        Real.log_pow, Real.log_pow, Real.log_mul two_ne_zero hcos_pos.ne']
      push_cast
      ring
    dsimp only [R]
    rw [hlog_r]
    ring
  have hzero : Tendsto (fun ϑ : ℝ ↦ (√2 - 2 * c ϑ) * Real.log ϑ) (𝓝[>] 0) (𝓝 0) := by
    have hmullog : Tendsto (fun ϑ : ℝ ↦ ϑ * |ϑ * Real.log ϑ|) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ϑ : ℝ ↦ ϑ * |ϑ * Real.log ϑ|) 0 :=
        continuousAt_id.mul (Real.continuous_mul_log.continuousAt.norm)
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    refine squeeze_zero_norm' ?_ hmullog
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 3)] with ϑ hϑ
    obtain ⟨hcos_half, hcos_lt⟩ := cos_mem_Ico_of_mem_Ioo_pi_div_three hϑ.1 hϑ.2
    have hcos_pos : 0 < Real.cos ϑ := by linarith
    have h1cos : 1 - Real.cos ϑ = 2 * Real.sin (ϑ / 2) ^ 2 := by
      have h := Real.cos_two_mul (ϑ / 2)
      rw [show 2 * (ϑ / 2) = ϑ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (ϑ / 2)]
    have hsum_pos : 0 < √(2 * (1 + Real.cos ϑ)) + 2 * √(Real.cos ϑ) := by positivity
    have hden_ge : 1 ≤ √(1 + Real.cos ϑ) * (√(2 * (1 + Real.cos ϑ)) + 2 * √(Real.cos ϑ)) := by
      have h1 : 1 ≤ √(1 + Real.cos ϑ) := by
        calc (1 : ℝ) = √1 := by norm_num
          _ ≤ √(1 + Real.cos ϑ) := Real.sqrt_le_sqrt (by linarith)
      have h2 : 1 ≤ √(2 * (1 + Real.cos ϑ)) + 2 * √(Real.cos ϑ) := by
        have h2a : 1 ≤ √(2 * (1 + Real.cos ϑ)) := by
          calc (1 : ℝ) = √1 := by norm_num
            _ ≤ √(2 * (1 + Real.cos ϑ)) := Real.sqrt_le_sqrt (by linarith)
        linarith [Real.sqrt_nonneg (Real.cos ϑ)]
      nlinarith
    have hconj :
        √2 - 2 * c ϑ =
          (2 * (1 - Real.cos ϑ)) /
            (√(1 + Real.cos ϑ) * (√(2 * (1 + Real.cos ϑ)) + 2 * √(Real.cos ϑ))) := by
      dsimp only [c]
      have hs1a : √(1 + Real.cos ϑ) ≠ 0 := by positivity
      have hsq :
          (√(2 * (1 + Real.cos ϑ)) - 2 * √(Real.cos ϑ)) *
              (√(2 * (1 + Real.cos ϑ)) + 2 * √(Real.cos ϑ)) =
            2 * (1 - Real.cos ϑ) := by
        calc (√(2 * (1 + Real.cos ϑ)) - 2 * √(Real.cos ϑ)) *
                (√(2 * (1 + Real.cos ϑ)) + 2 * √(Real.cos ϑ))
            = √(2 * (1 + Real.cos ϑ)) ^ 2 - 4 * √(Real.cos ϑ) ^ 2 := by ring
          _ = 2 * (1 + Real.cos ϑ) - 4 * Real.cos ϑ := by
              rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hcos_pos.le]
          _ = 2 * (1 - Real.cos ϑ) := by ring
      have hmul_rt : √(2 * (1 + Real.cos ϑ)) = √2 * √(1 + Real.cos ϑ) :=
        Real.sqrt_mul (by norm_num) (1 + Real.cos ϑ)
      rw [eq_div_iff (mul_ne_zero hs1a hsum_pos.ne')]
      calc (√2 - 2 * (√(Real.cos ϑ) / √(1 + Real.cos ϑ))) *
              (√(1 + Real.cos ϑ) * (√(2 * (1 + Real.cos ϑ)) + 2 * √(Real.cos ϑ)))
          = (√2 * √(1 + Real.cos ϑ) - 2 * √(Real.cos ϑ)) *
              (√(2 * (1 + Real.cos ϑ)) + 2 * √(Real.cos ϑ)) := by
            field_simp [hs1a]
        _ = (√(2 * (1 + Real.cos ϑ)) - 2 * √(Real.cos ϑ)) *
              (√(2 * (1 + Real.cos ϑ)) + 2 * √(Real.cos ϑ)) := by
            rw [hmul_rt]
        _ = 2 * (1 - Real.cos ϑ) := hsq
    have hsin_le : |Real.sin (ϑ / 2)| ≤ ϑ / 2 := by
      have h := Real.abs_sin_le_abs (x := ϑ / 2)
      rwa [abs_of_pos (by linarith [hϑ.1] : 0 < ϑ / 2)] at h
    have hnum_le : 2 * (1 - Real.cos ϑ) ≤ ϑ ^ 2 := by
      rw [h1cos]
      have hsq : Real.sin (ϑ / 2) ^ 2 ≤ (ϑ / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (ϑ / 2))]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      nlinarith
    have hdiff_le : |√2 - 2 * c ϑ| ≤ ϑ ^ 2 := by
      rw [hconj, abs_of_nonneg (div_nonneg (by linarith [hcos_lt]) (by positivity))]
      calc 2 * (1 - Real.cos ϑ) /
            (√(1 + Real.cos ϑ) * (√(2 * (1 + Real.cos ϑ)) + 2 * √(Real.cos ϑ)))
          ≤ 2 * (1 - Real.cos ϑ) / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one hden_ge
        _ ≤ ϑ ^ 2 := by linarith
    rw [Real.norm_eq_abs, abs_mul]
    calc |√2 - 2 * c ϑ| * |Real.log ϑ|
        ≤ ϑ ^ 2 * |Real.log ϑ| := mul_le_mul_of_nonneg_right hdiff_le (abs_nonneg _)
      _ = ϑ * |ϑ * Real.log ϑ| := by
        rw [abs_mul, abs_of_pos hϑ.1]; ring
  have hc_tend : Tendsto c (𝓝[>] 0) (𝓝 (1 / √2)) := by
    have hc : ContinuousAt c 0 := by
      refine ContinuousAt.div
        (Real.continuous_sqrt.continuousAt.comp Real.continuous_cos.continuousAt)
        (Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.add Real.continuous_cos.continuousAt)) ?_
      simp
    have h0 : c 0 = 1 / √2 := by
      dsimp only [c]; rw [Real.cos_zero, Real.sqrt_one]; norm_num
    rw [← h0]
    exact hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hR_tend : Tendsto R (𝓝[>] 0) (𝓝 (3 * Real.log 2)) := by
    have hr_tend : Tendsto r (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt r 0 :=
        ContinuousAt.div (continuousAt_const.sub Real.continuous_cos.continuousAt)
          Real.continuous_cos.continuousAt (by simp)
      have h0 : r 0 = 0 := by dsimp only [r]; simp
      exact (hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mono_right
        (by rw [h0])
    have h1_tend : Tendsto (fun ϑ : ℝ ↦ 2 * Real.log (1 + √(1 + r ϑ)))
        (𝓝[>] 0) (𝓝 (2 * Real.log 2)) := by
      have h_inner : Tendsto (fun ϑ : ℝ ↦ 1 + √(1 + r ϑ)) (𝓝[>] 0) (𝓝 2) := by
        have hca : ContinuousAt (fun x : ℝ ↦ 1 + √(1 + x)) 0 :=
          continuousAt_const.add
            (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id))
        have ht := hca.tendsto
        rw [show (1 : ℝ) + √(1 + 0) = 2 by norm_num] at ht
        exact ht.comp hr_tend
      exact tendsto_const_nhds.mul ((Real.continuousAt_log (by norm_num)).tendsto.comp h_inner)
    have h2_tend : Tendsto (fun ϑ : ℝ ↦ 2 * Real.log (Real.sin (ϑ / 2) / (ϑ / 2)))
        (𝓝[>] 0) (𝓝 0) := by
      have hhalf : Tendsto (fun ϑ : ℝ ↦ ϑ / 2) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun ϑ : ℝ ↦ ϑ / 2) 0 := by fun_prop
          simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
        · filter_upwards [self_mem_nhdsWithin] with ϑ hϑ; exact div_pos hϑ two_pos
      have hsinc := tendsto_sin_div_self_nhdsGT_zero.comp hhalf
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hsinc
      simpa [Real.log_one] using tendsto_const_nhds.mul hlog
    have h3_tend : Tendsto (fun ϑ : ℝ ↦ Real.log (Real.cos ϑ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ϑ : ℝ ↦ Real.log (Real.cos ϑ)) 0 :=
        Real.continuous_cos.continuousAt.log (by simp)
      simpa [Real.cos_zero, Real.log_one] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hsum :=
      ((h1_tend.sub h2_tend).add (tendsto_const_nhds (x := Real.log 2))).add h3_tend
    refine hsum.congr (fun ϑ ↦ rfl) |>.mono_right (le_of_eq ?_)
    ring_nf
  have hprod := (hc_tend.mul hR_tend)
  have hlim_eq : (1 / √2) * (3 * Real.log 2) = √2 * ((3 / 2 : ℝ) * Real.log 2) := by
    have hs2 : (√2 : ℝ) ≠ 0 := by positivity
    calc (1 / √2) * (3 * Real.log 2)
        = (√2 / (√2 * √2)) * (3 * Real.log 2) := by field_simp [hs2]
      _ = (√2 / 2) * (3 * Real.log 2) := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = √2 * ((3 / 2 : ℝ) * Real.log 2) := by ring
  rw [hlim_eq] at hprod
  simpa using (hzero.add hprod).congr' (heq.mono fun _ h ↦ h.symm)

private lemma remainder_bound_uniform {ϑ u : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 3)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    let a := Real.cos ϑ
    let r := (1 - a) / a
    |√a * (1 - u) / (√(u * (u + r)) * √(1 + a - a * u)) -
        (√a / √(1 + a)) / √(u * (u + r))| ≤ (3 / 2 : ℝ) := by
  intro a r
  obtain ⟨hcos_half, hcos_lt⟩ := cos_mem_Ico_of_mem_Ioo_pi_div_three hϑ0 hϑ1
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have ha_le : a ≤ 1 := by dsimp [a]; linarith
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hcos_lt) ha_pos
  have hur_pos : 0 < u * (u + r) := mul_pos hu0 (by linarith)
  have h1a_ge1 : 1 ≤ 1 + a := by linarith
  have h1au_ge1 : 1 ≤ 1 + a - a * u := by nlinarith
  have hs1a_ge1 : 1 ≤ √(1 + a) := by
    calc (1 : ℝ) = √1 := by norm_num
      _ ≤ √(1 + a) := Real.sqrt_le_sqrt h1a_ge1
  have hs1au_ge1 : 1 ≤ √(1 + a - a * u) := by
    calc (1 : ℝ) = √1 := by norm_num
      _ ≤ √(1 + a - a * u) := Real.sqrt_le_sqrt h1au_ge1
  have hs1a_pos : 0 < √(1 + a) := by linarith
  have hs1au_pos : 0 < √(1 + a - a * u) := by linarith
  have hsum_pos : 0 < √(1 + a - a * u) + √(1 + a) := by linarith
  have hconj :
      (1 - u) / √(1 + a - a * u) - 1 / √(1 + a) =
        u * (-1 / √(1 + a - a * u) +
          a / (√(1 + a - a * u) * √(1 + a) * (√(1 + a - a * u) + √(1 + a)))) := by
    have hsq :
        (√(1 + a) - √(1 + a - a * u)) * (√(1 + a - a * u) + √(1 + a)) = a * u := by
      calc (√(1 + a) - √(1 + a - a * u)) * (√(1 + a - a * u) + √(1 + a))
          = √(1 + a) ^ 2 - √(1 + a - a * u) ^ 2 := by ring
        _ = (1 + a) - (1 + a - a * u) := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        _ = a * u := by ring
    have hdiff_sqrt :
        √(1 + a) - √(1 + a - a * u) = a * u / (√(1 + a - a * u) + √(1 + a)) :=
      eq_div_of_mul_eq hsum_pos.ne' hsq
    set s1 : ℝ := √(1 + a)
    set s2 : ℝ := √(1 + a - a * u)
    calc (1 - u) / s2 - 1 / s1
        = ((1 - u) * s1 - s2) / (s2 * s1) := by field_simp [hs1au_pos.ne', hs1a_pos.ne']
      _ = (-u * s1 + (s1 - s2)) / (s2 * s1) := by ring
      _ = -u / s2 + (s1 - s2) / (s2 * s1) := by field_simp [hs1au_pos.ne', hs1a_pos.ne']
      _ = -u / s2 + (a * u / (s2 + s1)) / (s2 * s1) := by rw [hdiff_sqrt]
      _ = u * (-1 / s2 + a / (s2 * s1 * (s2 + s1))) := by
          field_simp [hs1au_pos.ne', hs1a_pos.ne', hsum_pos.ne']
  have hid :
      √a * (1 - u) / (√(u * (u + r)) * √(1 + a - a * u)) -
          (√a / √(1 + a)) / √(u * (u + r)) =
        √a * (√u / √(u + r)) * (-1 / √(1 + a - a * u) +
          a / (√(1 + a - a * u) * √(1 + a) * (√(1 + a - a * u) + √(1 + a)))) := by
    have hsu_ne : √u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
    have hsur_ne : √(u + r) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hmul :
        √a * (1 - u) / (√(u * (u + r)) * √(1 + a - a * u)) -
            (√a / √(1 + a)) / √(u * (u + r)) =
          (√a / √(u * (u + r))) * ((1 - u) / √(1 + a - a * u) - 1 / √(1 + a)) := by
      ring
    rw [hmul, hconj, Real.sqrt_mul hu0.le]
    have hu_sq : √u * √u = u := Real.mul_self_sqrt hu0.le
    calc (√a / (√u * √(u + r))) * (u * (-1 / √(1 + a - a * u) +
            a / (√(1 + a - a * u) * √(1 + a) * (√(1 + a - a * u) + √(1 + a)))))
        = (√a / (√u * √(u + r))) * ((√u * √u) * (-1 / √(1 + a - a * u) +
            a / (√(1 + a - a * u) * √(1 + a) * (√(1 + a - a * u) + √(1 + a))))) := by
          rw [hu_sq]
      _ = √a * (√u / √(u + r)) * (-1 / √(1 + a - a * u) +
            a / (√(1 + a - a * u) * √(1 + a) * (√(1 + a - a * u) + √(1 + a)))) := by
          field_simp [hsu_ne, hsur_ne]
  have hsa_le : √a ≤ 1 := by
    calc √a ≤ √1 := Real.sqrt_le_sqrt ha_le
      _ = 1 := Real.sqrt_one
  have hsu_ratio : √u / √(u + r) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr (by linarith))).mpr (Real.sqrt_le_sqrt (by linarith))
  have hterm1 : |-1 / √(1 + a - a * u)| ≤ 1 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos hs1au_pos]
    exact div_le_one_of_le₀ hs1au_ge1 hs1au_pos.le
  have hterm2 : |a / (√(1 + a - a * u) * √(1 + a) * (√(1 + a - a * u) + √(1 + a)))| ≤
      1 / 2 := by
    have hden_ge2 : 2 ≤ √(1 + a - a * u) * √(1 + a) * (√(1 + a - a * u) + √(1 + a)) := by
      have hprod : 1 ≤ √(1 + a - a * u) * √(1 + a) := by nlinarith
      nlinarith
    rw [abs_of_nonneg (div_nonneg ha_pos.le (by positivity))]
    exact div_le_div₀ zero_le_one ha_le two_pos hden_ge2
  have hbrack :
      |-1 / √(1 + a - a * u) +
          a / (√(1 + a - a * u) * √(1 + a) * (√(1 + a - a * u) + √(1 + a)))| ≤ 3 / 2 := by
    calc |-1 / √(1 + a - a * u) +
            a / (√(1 + a - a * u) * √(1 + a) * (√(1 + a - a * u) + √(1 + a)))|
        ≤ |-1 / √(1 + a - a * u)| +
            |a / (√(1 + a - a * u) * √(1 + a) * (√(1 + a - a * u) + √(1 + a)))| := abs_add_le _ _
      _ ≤ 1 + 1 / 2 := add_le_add hterm1 hterm2
      _ = 3 / 2 := by norm_num
  rw [hid, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hfront : √a * (√u / √(u + r)) ≤ 1 := by
    calc √a * (√u / √(u + r)) ≤ 1 * 1 :=
          mul_le_mul hsa_le hsu_ratio (by positivity) zero_le_one
      _ = 1 := one_mul 1
  calc √a * (√u / √(u + r)) *
        |-1 / √(1 + a - a * u) +
            a / (√(1 + a - a * u) * √(1 + a) * (√(1 + a - a * u) + √(1 + a)))|
      ≤ 1 * (3 / 2 : ℝ) := mul_le_mul hfront hbrack (abs_nonneg _) zero_le_one
    _ = 3 / 2 := one_mul _

private lemma tendsto_remainder_integral :
    Tendsto (fun ϑ : ℝ ↦
        ∫ u in (0 : ℝ)..1,
          (√(Real.cos ϑ) * (1 - u) /
              (√(u * (u + (1 - Real.cos ϑ) / Real.cos ϑ)) *
                √(1 + Real.cos ϑ - Real.cos ϑ * u)) -
            (√(Real.cos ϑ) / √(1 + Real.cos ϑ)) /
              √(u * (u + (1 - Real.cos ϑ) / Real.cos ϑ))))
      (𝓝[>] 0)
      (𝓝 (∫ u in (0 : ℝ)..1, ((1 - u) / √(2 - u) - 1 / √2) / u)) := by
  let g : ℝ → ℝ → ℝ := fun ϑ u ↦
    √(Real.cos ϑ) * (1 - u) /
        (√(u * (u + (1 - Real.cos ϑ) / Real.cos ϑ)) *
          √(1 + Real.cos ϑ - Real.cos ϑ * u)) -
      (√(Real.cos ϑ) / √(1 + Real.cos ϑ)) /
        √(u * (u + (1 - Real.cos ϑ) / Real.cos ϑ))
  let g₀ : ℝ → ℝ := fun u ↦ ((1 - u) / √(2 - u) - 1 / √2) / u
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hF_meas : ∀ᶠ ϑ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (g ϑ) μ := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 3)] with ϑ hϑ
    obtain ⟨hcos_half, hcos_lt⟩ := cos_mem_Ico_of_mem_Ioo_pi_div_three hϑ.1 hϑ.2
    have hcos_pos : 0 < Real.cos ϑ := by linarith
    have hr_pos : 0 < (1 - Real.cos ϑ) / Real.cos ϑ := div_pos (sub_pos.mpr hcos_lt) hcos_pos
    have hcont : ContinuousOn (g ϑ) (Set.Ioc 0 1) := by
      intro u hu
      have hur_pos : 0 < u * (u + (1 - Real.cos ϑ) / Real.cos ϑ) :=
        mul_pos hu.1 (by linarith [hu.1])
      have h1au_pos : 0 < 1 + Real.cos ϑ - Real.cos ϑ * u := by nlinarith [hu.2]
      have h1a_pos : 0 < 1 + Real.cos ϑ := by linarith
      have hd1 : √(u * (u + (1 - Real.cos ϑ) / Real.cos ϑ)) *
          √(1 + Real.cos ϑ - Real.cos ϑ * u) ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.mpr hur_pos).ne' (Real.sqrt_pos.mpr h1au_pos).ne'
      have hd2 : √(1 + Real.cos ϑ) ≠ 0 := (Real.sqrt_pos.mpr h1a_pos).ne'
      have hd3 : √(u * (u + (1 - Real.cos ϑ) / Real.cos ϑ)) ≠ 0 :=
        (Real.sqrt_pos.mpr hur_pos).ne'
      have hca : ContinuousAt (g ϑ) u := by
        dsimp only [g]
        exact (ContinuousAt.div (by fun_prop)
          ((ContinuousAt.sqrt (by fun_prop)).mul (ContinuousAt.sqrt (by fun_prop))) hd1).sub
          (ContinuousAt.div (ContinuousAt.div (by fun_prop) (ContinuousAt.sqrt (by fun_prop)) hd2)
            (ContinuousAt.sqrt (by fun_prop)) hd3)
      exact hca.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hbound_int : Integrable (fun _ : ℝ ↦ (3 / 2 : ℝ)) μ :=
    integrable_const (3 / 2 : ℝ)
  have hbound : ∀ᶠ ϑ in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂μ, ‖g ϑ u‖ ≤ (3 / 2 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 3)] with ϑ hϑ
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with u hu
    rw [Real.norm_eq_abs]
    exact remainder_bound_uniform hϑ.1 hϑ.2 hu.1 hu.2
  have hlim : ∀ᵐ u ∂μ, Tendsto (fun ϑ ↦ g ϑ u) (𝓝[>] 0) (𝓝 (g₀ u)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have hca : ContinuousAt (fun ϑ ↦ g ϑ u) 0 := by
      dsimp only [g]
      have hrad1 : u * (u + (1 - Real.cos 0) / Real.cos 0) = u ^ 2 := by
        rw [Real.cos_zero]; ring
      have hrad2 : 1 + Real.cos 0 - Real.cos 0 * u = 2 - u := by
        rw [Real.cos_zero]; ring
      have hrad3 : 1 + Real.cos 0 = 2 := by
        rw [Real.cos_zero]; ring
      have hne1 : √(u * (u + (1 - Real.cos 0) / Real.cos 0)) *
          √(1 + Real.cos 0 - Real.cos 0 * u) ≠ 0 := by
        rw [hrad1, hrad2, Real.sqrt_sq hu0.le]
        exact mul_ne_zero hu0.ne' (Real.sqrt_pos.mpr (by linarith)).ne'
      have hne2 : √(1 + Real.cos 0) ≠ 0 := by rw [hrad3]; positivity
      have hne3 : √(u * (u + (1 - Real.cos 0) / Real.cos 0)) ≠ 0 := by
        rw [hrad1, Real.sqrt_sq hu0.le]; exact hu0.ne'
      have hcos_ca : ContinuousAt Real.cos 0 := Real.continuous_cos.continuousAt
      have hr_ca : ContinuousAt (fun ϑ ↦ (1 - Real.cos ϑ) / Real.cos ϑ) 0 :=
        (continuousAt_const.sub hcos_ca).div hcos_ca (by simp)
      have hnum_ca : ContinuousAt (fun ϑ ↦ √(Real.cos ϑ) * (1 - u)) 0 :=
        (Real.continuous_sqrt.continuousAt.comp hcos_ca).mul continuousAt_const
      have hden1_ca : ContinuousAt
          (fun ϑ ↦ √(u * (u + (1 - Real.cos ϑ) / Real.cos ϑ)) *
            √(1 + Real.cos ϑ - Real.cos ϑ * u)) 0 :=
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul
          (continuousAt_const.add hr_ca))).mul
          (Real.continuous_sqrt.continuousAt.comp
            ((continuousAt_const.add hcos_ca).sub (hcos_ca.mul continuousAt_const)))
      have hcoeff_ca : ContinuousAt (fun ϑ ↦ √(Real.cos ϑ) / √(1 + Real.cos ϑ)) 0 :=
        (Real.continuous_sqrt.continuousAt.comp hcos_ca).div
          (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add hcos_ca)) hne2
      have hden3_ca : ContinuousAt
          (fun ϑ ↦ √(u * (u + (1 - Real.cos ϑ) / Real.cos ϑ))) 0 :=
        Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.mul (continuousAt_const.add hr_ca))
      exact (hnum_ca.div hden1_ca hne1).sub (hcoeff_ca.div hden3_ca hne3)
    have hg0 : g 0 u = g₀ u := by
      dsimp only [g, g₀]
      rw [Real.cos_zero, Real.sqrt_one, one_mul, sub_self, zero_div, add_zero,
        ← sq, Real.sqrt_sq hu0.le]
      norm_num
      ring
    rw [← hg0]
    exact hca.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ (3 / 2 : ℝ)) hF_meas hbound hbound_int hlim
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact hdct

private lemma integral_g0_eq :
    ∫ u in (0 : ℝ)..1, (((1 - u) / √(2 - u) - 1 / √2) / u) =
      2 - 2 * √2 + √2 * ((3 / 2 : ℝ) * Real.log 2 - Real.log (1 + √2)) := by
  let g₀ : ℝ → ℝ := fun u ↦ ((1 - u) / √(2 - u) - 1 / √2) / u
  let h₀ : ℝ → ℝ := fun u ↦ -1 / √(2 - u) + 1 / (√(2 - u) * √2 * (√2 + √(2 - u)))
  have hs2_sub_one_pos : (0 : ℝ) < √2 - 1 := sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
  have h_cont : ContinuousOn h₀ (Set.Icc 0 1) := by
    intro u hu
    have h2u_pos : 0 < 2 - u := by linarith [hu.2]
    have hd1 : √(2 - u) ≠ 0 := (Real.sqrt_pos.mpr h2u_pos).ne'
    have hd2 : √(2 - u) * √2 * (√2 + √(2 - u)) ≠ 0 := by positivity
    have hca : ContinuousAt h₀ u := by
      dsimp only [h₀]
      exact (ContinuousAt.div continuousAt_const (ContinuousAt.sqrt (by fun_prop)) hd1).add
        (ContinuousAt.div continuousAt_const
          (((ContinuousAt.sqrt (by fun_prop)).mul continuousAt_const).mul
            (continuousAt_const.add (ContinuousAt.sqrt (by fun_prop)))) hd2)
    exact hca.continuousWithinAt
  have hint_h0 : IntervalIntegrable h₀ volume 0 1 := h_cont.intervalIntegrable_of_Icc zero_le_one
  have heq_on : ∀ u ∈ Set.Ioc (0 : ℝ) 1, g₀ u = h₀ u := by
    intro u hu
    have hu_ne : u ≠ 0 := hu.1.ne'
    have h2u_pos : 0 < 2 - u := by linarith [hu.2]
    have hs2u_ne : √(2 - u) ≠ 0 := (Real.sqrt_pos.mpr h2u_pos).ne'
    have hs2_ne : (√2 : ℝ) ≠ 0 := by positivity
    have hsum_ne : √2 + √(2 - u) ≠ 0 := by positivity
    have hsq : (√2 - √(2 - u)) * (√2 + √(2 - u)) = u := by
      calc (√2 - √(2 - u)) * (√2 + √(2 - u))
          = √2 ^ 2 - √(2 - u) ^ 2 := by ring
        _ = 2 - (2 - u) := by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt h2u_pos.le]
        _ = u := by ring
    dsimp only [g₀, h₀]
    field_simp [hu_ne, hs2u_ne, hs2_ne, hsum_ne]
    linear_combination hsq
  have hint_eq : ∫ u in (0 : ℝ)..1, g₀ u = ∫ u in (0 : ℝ)..1, h₀ u := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc heq_on
  have hsub_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) (√2 - 1),
      ∫ u in (2 - (√2 - ε) ^ 2)..1, h₀ u =
        2 - 2 * (√2 - ε) + √2 * (Real.log (2 * √2 - ε) - Real.log (1 + √2)) := by
    intro ε hε
    have h1_lt : 1 < √2 - ε := by linarith [hε.2]
    have hlt_s2 : √2 - ε < √2 := by linarith [hε.1]
    have hsub_pos : 0 < 2 - (√2 - ε) ^ 2 := by
      have hsq : (√2 - ε) ^ 2 < 2 := by
        calc (√2 - ε) ^ 2 < √2 ^ 2 := by nlinarith [h1_lt, hlt_s2]
          _ = 2 := Real.sq_sqrt (by norm_num)
      linarith
    have hsub_lt1 : 2 - (√2 - ε) ^ 2 < 1 := by nlinarith [h1_lt]
    have heq_Ioc : ∫ u in (2 - (√2 - ε) ^ 2)..1, h₀ u =
        ∫ u in (2 - (√2 - ε) ^ 2)..1, g₀ u := by
      rw [intervalIntegral.integral_of_le hsub_lt1.le,
        intervalIntegral.integral_of_le hsub_lt1.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      exact (heq_on u ⟨lt_trans hsub_pos hu.1, hu.2⟩).symm
    let φ : ℝ → ℝ := fun t ↦ 2 - t ^ 2
    let φ' : ℝ → ℝ := fun t ↦ -2 * t
    have hφ_deriv : ∀ t ∈ Set.uIcc 1 (√2 - ε), HasDerivAt φ (φ' t) t := by
      intro t _
      have hp : HasDerivAt (fun s : ℝ ↦ 2 - s ^ 2) (-((2 : ℕ) * t ^ (2 - 1) * 1)) t :=
        ((hasDerivAt_id t).fun_pow 2).const_sub 2
      refine hp.congr_deriv ?_
      dsimp only [φ']; norm_num
    have hφ'_cont : ContinuousOn φ' (Set.uIcc 1 (√2 - ε)) := by dsimp [φ']; fun_prop
    have hg0_cont : ContinuousOn g₀ (φ '' Set.uIcc 1 (√2 - ε)) := by
      rintro u ⟨t, ht, rfl⟩
      rw [Set.uIcc_of_le h1_lt.le] at ht
      have hu_pos : 0 < φ t := by
        dsimp only [φ]
        have hsq : t ^ 2 < 2 := by
          calc t ^ 2 ≤ (√2 - ε) ^ 2 := by nlinarith [ht.1, ht.2]
            _ < √2 ^ 2 := by nlinarith [h1_lt, hlt_s2, ht.2]
            _ = 2 := Real.sq_sqrt (by norm_num)
        linarith
      have h2u_pos : 0 < 2 - φ t := by dsimp only [φ]; nlinarith [ht.1]
      have hca : ContinuousAt g₀ (φ t) := by
        dsimp only [g₀]
        exact ContinuousAt.div
          ((ContinuousAt.div (by fun_prop) (ContinuousAt.sqrt (by fun_prop))
            (Real.sqrt_pos.mpr h2u_pos).ne').sub continuousAt_const)
          continuousAt_id hu_pos.ne'
      exact hca.continuousWithinAt
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hg0_cont
    have hφ1 : φ 1 = 1 := by dsimp [φ]; norm_num
    have hφe : φ (√2 - ε) = 2 - (√2 - ε) ^ 2 := rfl
    rw [hφ1, hφe, intervalIntegral.integral_symm (2 - (√2 - ε) ^ 2) 1] at hcomp
    have hsimp :
        ∫ t in (1 : ℝ)..(√2 - ε), -(g₀ (φ t) * φ' t) =
          ∫ t in (1 : ℝ)..(√2 - ε), (-2 + √2 / (t + √2)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le h1_lt.le] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have ht_lt : t < √2 := lt_of_le_of_lt ht.2 hlt_s2
      have h2t2_ne : 2 - t ^ 2 ≠ 0 := by
        have hsq : t ^ 2 < 2 := by
          calc t ^ 2 < √2 ^ 2 := by nlinarith [ht_pos, ht_lt]
            _ = 2 := Real.sq_sqrt (by norm_num)
        linarith
      have hs2_ne : (√2 : ℝ) ≠ 0 := by positivity
      have hts2_ne : t + √2 ≠ 0 := by positivity
      dsimp only [g₀, φ, φ']
      rw [show 2 - (2 - t ^ 2) = t ^ 2 by ring, Real.sqrt_sq ht_pos.le]
      field_simp [h2t2_ne, ht_pos.ne', hs2_ne, hts2_ne]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    have hint_lin : IntervalIntegrable (fun t : ℝ ↦ -2 + √2 / (t + √2)) volume 1 (√2 - ε) := by
      refine ContinuousOn.intervalIntegrable_of_Icc h1_lt.le fun t ht ↦ ?_
      have hts2_ne : t + √2 ≠ 0 := by linarith [ht.1, show (0 : ℝ) < √2 by positivity]
      exact (continuousAt_const.add (ContinuousAt.div continuousAt_const
        (continuousAt_id.add continuousAt_const) hts2_ne)).continuousWithinAt
    have hderiv_lin : ∀ t ∈ Set.uIcc 1 (√2 - ε),
        HasDerivAt (fun s : ℝ ↦ -2 * s + √2 * Real.log (s + √2))
          (-2 + √2 / (t + √2)) t := by
      intro t ht
      rw [Set.uIcc_of_le h1_lt.le] at ht
      have hts2_ne : t + √2 ≠ 0 := by linarith [ht.1, show (0 : ℝ) < √2 by positivity]
      have hd1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      have hd2 : HasDerivAt (fun s : ℝ ↦ √2 * Real.log (s + √2)) (√2 * (1 / (t + √2))) t :=
        (((hasDerivAt_id t).add_const √2).log hts2_ne).const_mul √2
      refine (hd1.add hd2).congr_deriv ?_
      ring
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_lin hint_lin
    have hcomp_neg :
        ∫ u in (2 - (√2 - ε) ^ 2)..1, g₀ u = ∫ t in (1 : ℝ)..(√2 - ε), -(g₀ (φ t) * φ' t) := by
      rw [intervalIntegral.integral_neg]
      have hcomp' : ∫ x in (1 : ℝ)..(√2 - ε), g₀ (φ x) * φ' x =
          -∫ u in (2 - (√2 - ε) ^ 2)..1, g₀ u := hcomp
      linarith
    rw [heq_Ioc, hcomp_neg, hsimp, heval]
    ring_nf
  have hlhs_tend : Tendsto (fun ε : ℝ ↦ ∫ u in (2 - (√2 - ε) ^ 2)..1, h₀ u)
      (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..1, h₀ u)) := by
    have hcont_prim : ContinuousOn (fun a : ℝ ↦ ∫ u in a..1, h₀ u) (Set.uIcc 0 1) := by
      refine (intervalIntegral.continuousOn_primitive_interval' hint_h0
        Set.right_mem_uIcc).neg.congr ?_
      intro a _
      exact intervalIntegral.integral_symm 1 a
    have hc0 : ContinuousWithinAt (fun a : ℝ ↦ ∫ u in a..1, h₀ u) (Set.uIcc 0 1) 0 :=
      hcont_prim 0 Set.left_mem_uIcc
    have hsub_tend : Tendsto (fun ε : ℝ ↦ 2 - (√2 - ε) ^ 2) (𝓝[>] 0) (𝓝[Set.uIcc 0 1] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hca : ContinuousAt (fun ε : ℝ ↦ 2 - (√2 - ε) ^ 2) 0 := by fun_prop
        have h0 : 2 - (√2 - (0 : ℝ)) ^ 2 = 0 := by
          rw [sub_zero, Real.sq_sqrt (by norm_num), sub_self]
        exact (hca.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mono_right
          (by rw [h0])
      · filter_upwards [Ioo_mem_nhdsGT hs2_sub_one_pos] with ε hε
        rw [Set.uIcc_of_le zero_le_one]
        have h1_lt : 1 < √2 - ε := by linarith [hε.2]
        have hlt_s2 : √2 - ε < √2 := by linarith [hε.1]
        have hsq : (√2 - ε) ^ 2 < 2 := by
          calc (√2 - ε) ^ 2 < √2 ^ 2 := by nlinarith [h1_lt, hlt_s2]
            _ = 2 := Real.sq_sqrt (by norm_num)
        exact ⟨by linarith, by nlinarith [h1_lt]⟩
    exact hc0.tendsto.comp hsub_tend
  have hrhs_tend : Tendsto
      (fun ε : ℝ ↦ 2 - 2 * (√2 - ε) + √2 * (Real.log (2 * √2 - ε) - Real.log (1 + √2)))
      (𝓝[>] 0)
      (𝓝 (2 - 2 * √2 + √2 * ((3 / 2 : ℝ) * Real.log 2 - Real.log (1 + √2)))) := by
    have h2s2_ne : (2 * √2 : ℝ) ≠ 0 := by positivity
    have hca : ContinuousAt
        (fun ε : ℝ ↦ 2 - 2 * (√2 - ε) + √2 * (Real.log (2 * √2 - ε) - Real.log (1 + √2))) 0 :=
      (by fun_prop : ContinuousAt (fun ε : ℝ ↦ 2 - 2 * (√2 - ε)) 0).add
        (continuousAt_const.mul
          (((continuousAt_const.sub continuousAt_id).log (by simp [h2s2_ne])).sub
            continuousAt_const))
    have hlog2s2 : Real.log (2 * √2) = (3 / 2 : ℝ) * Real.log 2 := by
      rw [Real.log_mul two_ne_zero (by positivity), Real.log_sqrt (by norm_num)]
      ring
    have h0 : 2 - 2 * (√2 - (0 : ℝ)) +
          √2 * (Real.log (2 * √2 - 0) - Real.log (1 + √2)) =
        2 - 2 * √2 + √2 * ((3 / 2 : ℝ) * Real.log 2 - Real.log (1 + √2)) := by
      rw [sub_zero, sub_zero, hlog2s2]
    rw [← h0]
    exact hca.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hev : ∀ᶠ ε in 𝓝[>] 0,
      ∫ u in (2 - (√2 - ε) ^ 2)..1, h₀ u =
        2 - 2 * (√2 - ε) + √2 * (Real.log (2 * √2 - ε) - Real.log (1 + √2)) := by
    filter_upwards [Ioo_mem_nhdsGT hs2_sub_one_pos] with ε hε
    exact hsub_eps ε hε
  rw [hint_eq]
  exact tendsto_nhds_unique (hlhs_tend.congr' hev) hrhs_tend

end AsymptoticHelpers

/-- **Exact `ϑ → 0⁺` logarithmic asymptotic of `meniscusIntegral (\cos ϑ)`
(`Cantilever_meniscus.tex:485-498`)**:
`meniscusIntegral (\cos \vartheta) + \sqrt{2} \ln \vartheta \to meniscusIntegralAsympConst`. -/
theorem tendsto_meniscusIntegral_add_log :
    Tendsto (fun ϑ : ℝ ↦ meniscusIntegral (Real.cos ϑ) + √2 * Real.log ϑ)
      (𝓝[>] 0) (𝓝 meniscusIntegralAsympConst) := by
  have heq : ∀ᶠ ϑ in 𝓝[>] (0 : ℝ),
      meniscusIntegral (Real.cos ϑ) + √2 * Real.log ϑ =
        ((√(Real.cos ϑ) / √(1 + Real.cos ϑ)) *
            (2 * Real.log (1 + √(1 + (1 - Real.cos ϑ) / Real.cos ϑ)) -
              Real.log ((1 - Real.cos ϑ) / Real.cos ϑ)) +
          √2 * Real.log ϑ) +
          ∫ u in (0 : ℝ)..1,
            (√(Real.cos ϑ) * (1 - u) /
                (√(u * (u + (1 - Real.cos ϑ) / Real.cos ϑ)) *
                  √(1 + Real.cos ϑ - Real.cos ϑ * u)) -
              (√(Real.cos ϑ) / √(1 + Real.cos ϑ)) /
                √(u * (u + (1 - Real.cos ϑ) / Real.cos ϑ))) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 3)] with ϑ hϑ
    obtain ⟨hcos_half, hcos_lt⟩ := cos_mem_Ico_of_mem_Ioo_pi_div_three hϑ.1 hϑ.2
    have hcos_pos : 0 < Real.cos ϑ := by linarith
    have hr_pos : 0 < (1 - Real.cos ϑ) / Real.cos ϑ := div_pos (sub_pos.mpr hcos_lt) hcos_pos
    have hlead_int : IntervalIntegrable
        (fun u : ℝ ↦ (√(Real.cos ϑ) / √(1 + Real.cos ϑ)) /
          √(u * (u + (1 - Real.cos ϑ) / Real.cos ϑ))) volume 0 1 := by
      simpa only [div_eq_mul_one_div (√(Real.cos ϑ) / √(1 + Real.cos ϑ))] using
        (intervalIntegrable_inv_sqrt_mul_add hr_pos).const_mul (√(Real.cos ϑ) / √(1 + Real.cos ϑ))
    have hfull_int : IntervalIntegrable
        (fun u : ℝ ↦ √(Real.cos ϑ) * (1 - u) /
          (√(u * (u + (1 - Real.cos ϑ) / Real.cos ϑ)) * √(1 + Real.cos ϑ - Real.cos ϑ * u)))
        volume 0 1 := by
      have hbeta : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1 : ℝ) < -(1 / 2))
      have hcont : ContinuousOn
          (fun u : ℝ ↦ √(Real.cos ϑ) * (1 - u) /
            (√(u + (1 - Real.cos ϑ) / Real.cos ϑ) * √(1 + Real.cos ϑ - Real.cos ϑ * u)))
          (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        intro u hu
        have hur_pos : 0 < u + (1 - Real.cos ϑ) / Real.cos ϑ := by linarith [hu.1]
        have h1au_pos : 0 < 1 + Real.cos ϑ - Real.cos ϑ * u := by nlinarith [hu.2]
        have hd : √(u + (1 - Real.cos ϑ) / Real.cos ϑ) *
            √(1 + Real.cos ϑ - Real.cos ϑ * u) ≠ 0 :=
          mul_ne_zero (Real.sqrt_pos.mpr hur_pos).ne' (Real.sqrt_pos.mpr h1au_pos).ne'
        exact (ContinuousAt.div (by fun_prop)
          ((ContinuousAt.sqrt (by fun_prop)).mul
            (ContinuousAt.sqrt (by fun_prop))) hd).continuousWithinAt
      have hmul := hbeta.mul_continuousOn hcont
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hmul ⊢
      refine hmul.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
      have hu0 : 0 < u := hu.1
      dsimp only
      rw [Real.rpow_neg hu0.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul hu0.le]
      ring
    rw [intervalIntegral.integral_sub hfull_int hlead_int]
    have hlead_eq :
        ∫ u in (0 : ℝ)..1, (√(Real.cos ϑ) / √(1 + Real.cos ϑ)) /
            √(u * (u + (1 - Real.cos ϑ) / Real.cos ϑ)) =
          (√(Real.cos ϑ) / √(1 + Real.cos ϑ)) *
            (2 * Real.log (1 + √(1 + (1 - Real.cos ϑ) / Real.cos ϑ)) -
              Real.log ((1 - Real.cos ϑ) / Real.cos ϑ)) := by
      simp_rw [div_eq_mul_one_div (√(Real.cos ϑ) / √(1 + Real.cos ϑ))]
      rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_mul_add_eq hr_pos]
    rw [hlead_eq, ← meniscusIntegral_eq_sub_one hcos_pos hcos_lt]
    ring
  have hrem := tendsto_remainder_integral
  rw [integral_g0_eq] at hrem
  have hsum := tendsto_leading_term_add_log.add hrem
  have hconst :
      √2 * ((3 / 2 : ℝ) * Real.log 2) +
          (2 - 2 * √2 + √2 * ((3 / 2 : ℝ) * Real.log 2 - Real.log (1 + √2))) =
        meniscusIntegralAsympConst := by
    rw [meniscusIntegralAsympConst_def]
    ring
  rw [hconst] at hsum
  exact hsum.congr' (heq.mono fun _ h ↦ h.symm)

/-- **Exact `ϑ → 0⁺` logarithmic asymptotic of `₃F₂(1/2, 1, 3/2; 5/4, 7/4; \cos^2 \vartheta)`
(`Cantilever_meniscus.tex:485-498`)**:
`₃F₂(1/2, 1, 3/2; 5/4, 7/4; \cos^2 \vartheta) + (3\sqrt{2}/4) \ln \vartheta \to`
`trueThreeTwoAsympConst`. -/
theorem tendsto_threeTwo_cos_sq_add_log :
    Tendsto
      (fun ϑ : ℝ ↦
        Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) +
          (3 * √2 / 4) * Real.log ϑ)
      (𝓝[>] 0) (𝓝 trueThreeTwoAsympConst) := by
  have heq : ∀ᶠ ϑ in 𝓝[>] (0 : ℝ),
      Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) +
          (3 * √2 / 4) * Real.log ϑ =
        (3 / (4 * Real.cos ϑ)) * (meniscusIntegral (Real.cos ϑ) + √2 * Real.log ϑ) +
          (3 * √2 / 4) * ((1 - 1 / Real.cos ϑ) * Real.log ϑ) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 3)] with ϑ hϑ
    obtain ⟨hcos_half, hcos_lt⟩ := cos_mem_Ico_of_mem_Ioo_pi_div_three hϑ.1 hϑ.2
    have hcos_pos : 0 < Real.cos ϑ := by linarith
    have ha_abs : |Real.cos ϑ| < 1 := by rw [abs_of_pos hcos_pos]; exact hcos_lt
    have hm := meniscusIntegral_eq_generalized_three_two ha_abs
    have h32 : Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) =
        (3 / (4 * Real.cos ϑ)) * meniscusIntegral (Real.cos ϑ) := by
      field_simp [hcos_pos.ne'] at hm ⊢
      linarith
    rw [h32]
    field_simp [hcos_pos.ne']
    ring
  have hfac : Tendsto (fun ϑ : ℝ ↦ (3 : ℝ) / (4 * Real.cos ϑ)) (𝓝[>] 0) (𝓝 (3 / 4)) := by
    have hc : ContinuousAt (fun ϑ : ℝ ↦ (3 : ℝ) / (4 * Real.cos ϑ)) 0 :=
      ContinuousAt.div continuousAt_const
        (continuousAt_const.mul Real.continuous_cos.continuousAt) (by simp)
    simpa [Real.cos_zero] using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hmain := hfac.mul tendsto_meniscusIntegral_add_log
  have hrem_zero : Tendsto (fun ϑ : ℝ ↦ (1 - 1 / Real.cos ϑ) * Real.log ϑ) (𝓝[>] 0) (𝓝 0) := by
    have hmullog : Tendsto (fun ϑ : ℝ ↦ ϑ * |ϑ * Real.log ϑ|) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun ϑ : ℝ ↦ ϑ * |ϑ * Real.log ϑ|) 0 :=
        continuousAt_id.mul (Real.continuous_mul_log.continuousAt.norm)
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    refine squeeze_zero_norm' ?_ hmullog
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < π / 3)] with ϑ hϑ
    obtain ⟨hcos_half, hcos_lt⟩ := cos_mem_Ico_of_mem_Ioo_pi_div_three hϑ.1 hϑ.2
    have hcos_pos : 0 < Real.cos ϑ := by linarith
    have h1cos : 1 - Real.cos ϑ = 2 * Real.sin (ϑ / 2) ^ 2 := by
      have h := Real.cos_two_mul (ϑ / 2)
      rw [show 2 * (ϑ / 2) = ϑ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (ϑ / 2)]
    have hsin_le : |Real.sin (ϑ / 2)| ≤ ϑ / 2 := by
      have h := Real.abs_sin_le_abs (x := ϑ / 2)
      rwa [abs_of_pos (by linarith [hϑ.1] : 0 < ϑ / 2)] at h
    have hdiff_le : |1 - 1 / Real.cos ϑ| ≤ ϑ ^ 2 := by
      have hid : 1 - 1 / Real.cos ϑ = -(1 - Real.cos ϑ) / Real.cos ϑ := by
        field_simp [hcos_pos.ne']
        ring
      rw [hid, abs_div, abs_neg, abs_of_pos hcos_pos, abs_of_nonneg (by linarith [hcos_lt]), h1cos]
      have hsq : Real.sin (ϑ / 2) ^ 2 ≤ (ϑ / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (ϑ / 2))]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      have hnum : 2 * Real.sin (ϑ / 2) ^ 2 ≤ ϑ ^ 2 / 2 := by nlinarith
      calc (2 * Real.sin (ϑ / 2) ^ 2) / Real.cos ϑ
          ≤ (ϑ ^ 2 / 2) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hcos_half.le
        _ = ϑ ^ 2 := by ring
    rw [Real.norm_eq_abs, abs_mul]
    calc |1 - 1 / Real.cos ϑ| * |Real.log ϑ|
        ≤ ϑ ^ 2 * |Real.log ϑ| := mul_le_mul_of_nonneg_right hdiff_le (abs_nonneg _)
      _ = ϑ * |ϑ * Real.log ϑ| := by rw [abs_mul, abs_of_pos hϑ.1]; ring
  have htot := hmain.add ((tendsto_const_nhds (x := (3 * √2 / 4 : ℝ))).mul hrem_zero)
  rw [mul_zero, add_zero, ← trueThreeTwoAsympConst_def] at htot
  exact htot.congr' (heq.mono fun _ h ↦ h.symm)

/-- **Exact `ϑ → 0⁺` logarithmic asymptotic at `1 - \vartheta^2`
(`Cantilever_meniscus.tex:485-498`)**:
`₃F₂(1/2, 1, 3/2; 5/4, 7/4; 1 - \vartheta^2) + (3\sqrt{2}/4) \ln \vartheta \to`
`trueThreeTwoAsympConst`. -/
theorem tendsto_threeTwo_one_sub_sq_add_log :
    Tendsto
      (fun ϑ : ℝ ↦
        Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (1 - ϑ ^ 2) +
          (3 * √2 / 4) * Real.log ϑ)
      (𝓝[>] 0) (𝓝 trueThreeTwoAsympConst) := by
  have harcsin_tend : Tendsto Real.arcsin (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [Real.arcsin_zero] using
        Real.continuousAt_arcsin.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    · filter_upwards [self_mem_nhdsWithin] with ϑ hϑ
      exact Real.arcsin_pos.mpr hϑ
  have hcomp := tendsto_threeTwo_cos_sq_add_log.comp harcsin_tend
  have hlog_diff : Tendsto (fun ϑ : ℝ ↦ Real.log (Real.arcsin ϑ) - Real.log ϑ) (𝓝[>] 0) (𝓝 0) := by
    have hdiv_tend : Tendsto (fun ϑ : ℝ ↦ Real.arcsin ϑ / ϑ) (𝓝[>] 0) (𝓝 1) := by
      have hinv := (tendsto_sin_div_self_nhdsGT_zero.comp harcsin_tend).inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with ϑ hϑ
      have ha0 : Real.arcsin ϑ ≠ 0 := (Real.arcsin_pos.mpr hϑ.1).ne'
      have hsin : Real.sin (Real.arcsin ϑ) = ϑ := Real.sin_arcsin (by linarith [hϑ.1]) hϑ.2.le
      dsimp only [Function.comp_apply]
      rw [hsin, inv_div]
    have hlog_div := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv_tend
    rw [Real.log_one] at hlog_div
    refine hlog_div.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ϑ hϑ
    exact Real.log_div (Real.arcsin_pos.mpr hϑ.1).ne' hϑ.1.ne'
  have htot := hcomp.sub ((tendsto_const_nhds (x := (3 * √2 / 4 : ℝ))).mul hlog_diff)
  rw [mul_zero, sub_zero] at htot
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ϑ hϑ
  have hcos_sq : Real.cos (Real.arcsin ϑ) ^ 2 = 1 - ϑ ^ 2 := by
    have hsin : Real.sin (Real.arcsin ϑ) = ϑ := Real.sin_arcsin (by linarith [hϑ.1]) hϑ.2.le
    have hsq := Real.sin_sq_add_cos_sq (Real.arcsin ϑ)
    rw [hsin] at hsq
    linarith
  dsimp only [Function.comp_apply]
  rw [hcos_sq]
  ring

/-! ### 4. Refutation of `paperAsympConst` and `-3\sqrt{2} \ln \vartheta` -/

/-- Literal constant `c` from `Cantilever_meniscus.tex:494`. -/
def paperAsympConst : ℝ :=
  -(√3 / 2) * (Real.digamma (1 / 2) + Real.digamma 1 + 2 * Real.eulerMascheroniConstant +
    (1 / 8) * Hypergeometric.generalized ![7 / 8, 9 / 8, 1, 1] ![3 / 2, 2, 2] 1)

/-- Definitional expansion of `paperAsympConst`. -/
theorem paperAsympConst_def :
    paperAsympConst =
      -(√3 / 2) * (Real.digamma (1 / 2) + Real.digamma 1 + 2 * Real.eulerMascheroniConstant +
        (1 / 8) * Hypergeometric.generalized ![7 / 8, 9 / 8, 1, 1] ![3 / 2, 2, 2] 1) := by
  rfl

/-- Exact digamma combination `\psi(1/2) + \psi(1) + 2\gamma = -2 \ln 2` in
`Cantilever_meniscus.tex:494`. -/
theorem digamma_one_half_add_digamma_one_add_two_euler :
    Real.digamma (1 / 2) + Real.digamma 1 + 2 * Real.eulerMascheroniConstant = -2 * Real.log 2 := by
  have h1 : (Real.digamma (1 / 2) : ℂ) = Complex.digamma (1 / 2 : ℂ) := by
    simpa using (Complex.digamma_ofReal (x := (1 / 2 : ℝ))).symm
  have h2 : Complex.digamma (1 / 2 : ℂ) =
      ((-2 * Real.log 2 - Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    rw [Complex.digamma_one_half, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  have hhalf : Real.digamma (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant :=
    Complex.ofReal_injective (h1.trans h2)
  linarith [hhalf, Real.digamma_one]

section PaperConstBounds

private noncomputable def fourThreeRatio (k : ℕ) : ℝ :=
  ((ascPochhammer ℝ k).eval (7 / 8 : ℝ) * (ascPochhammer ℝ k).eval (9 / 8 : ℝ)) /
    ((ascPochhammer ℝ k).eval (3 / 2 : ℝ) * (ascPochhammer ℝ k).eval (1 : ℝ))

private lemma fourThreeRatio_pos (k : ℕ) : 0 < fourThreeRatio k := by
  dsimp only [fourThreeRatio]
  have h1 := ascPochhammer_pos k (7 / 8 : ℝ) (by norm_num)
  have h2 := ascPochhammer_pos k (9 / 8 : ℝ) (by norm_num)
  have h3 := ascPochhammer_pos k (3 / 2 : ℝ) (by norm_num)
  have h4 := ascPochhammer_pos k (1 : ℝ) one_pos
  positivity

private lemma fourThreeRatio_succ_le (k : ℕ) : fourThreeRatio (k + 1) ≤ fourThreeRatio k := by
  dsimp only [fourThreeRatio]
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    ascPochhammer_succ_eval]
  have h3 := (ascPochhammer_pos k (3 / 2 : ℝ) (by norm_num)).ne'
  have h4 := (ascPochhammer_pos k (1 : ℝ) one_pos).ne'
  have hd1 : (3 / 2 + (k : ℝ)) ≠ 0 := by positivity
  have hd2 : (1 + (k : ℝ)) ≠ 0 := by positivity
  have hrew :
      (((ascPochhammer ℝ k).eval (7 / 8 : ℝ) * (7 / 8 + k)) *
          ((ascPochhammer ℝ k).eval (9 / 8 : ℝ) * (9 / 8 + k))) /
          (((ascPochhammer ℝ k).eval (3 / 2 : ℝ) * (3 / 2 + k)) *
            ((ascPochhammer ℝ k).eval (1 : ℝ) * (1 + k))) =
        (((7 / 8 + (k : ℝ)) * (9 / 8 + k)) / ((3 / 2 + k) * (1 + k))) *
          (((ascPochhammer ℝ k).eval (7 / 8 : ℝ) * (ascPochhammer ℝ k).eval (9 / 8 : ℝ)) /
            ((ascPochhammer ℝ k).eval (3 / 2 : ℝ) * (ascPochhammer ℝ k).eval (1 : ℝ))) := by
    field_simp [h3, h4, hd1, hd2]
  rw [hrew]
  have hratio_le : ((7 / 8 + (k : ℝ)) * (9 / 8 + k)) / ((3 / 2 + k) * (1 + k)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos : 0 < ((ascPochhammer ℝ k).eval (7 / 8 : ℝ) * (ascPochhammer ℝ k).eval (9 / 8 : ℝ)) /
      ((ascPochhammer ℝ k).eval (3 / 2 : ℝ) * (ascPochhammer ℝ k).eval (1 : ℝ)) := by
    have h1 := ascPochhammer_pos k (7 / 8 : ℝ) (by norm_num)
    have h2 := ascPochhammer_pos k (9 / 8 : ℝ) (by norm_num)
    have h3p := ascPochhammer_pos k (3 / 2 : ℝ) (by norm_num)
    have h4p := ascPochhammer_pos k (1 : ℝ) one_pos
    positivity
  exact mul_le_of_le_one_left hpos.le hratio_le

private lemma fourThreeRatio_le_one (k : ℕ) : fourThreeRatio k ≤ 1 := by
  induction k with
  | zero => simp [fourThreeRatio]
  | succ k ih => exact (fourThreeRatio_succ_le k).trans ih

private lemma generalizedCoeff_fourThree_eq (k : ℕ) :
    Hypergeometric.generalizedCoeff ![7 / 8, 9 / 8, 1, 1] ![3 / 2, 2, 2] (1 : ℝ) k =
      fourThreeRatio k / ((k : ℝ) + 1) ^ 2 := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  have hfac : (k.factorial : ℝ) = (ascPochhammer ℝ k).eval (1 : ℝ) :=
    (ascPochhammer_eval_one ℝ k).symm
  have htwo : (ascPochhammer ℝ k).eval (2 : ℝ) =
      (1 + (k : ℝ)) * (ascPochhammer ℝ k).eval (1 : ℝ) := by
    have h := ascPochhammer_eval_succ k (1 : ℝ)
    norm_num at h
    simpa [mul_comm] using h
  have h1 : (ascPochhammer ℝ k).eval (1 : ℝ) ≠ 0 :=
    (ascPochhammer_pos k (1 : ℝ) one_pos).ne'
  have h32 : (ascPochhammer ℝ k).eval (3 / 2 : ℝ) ≠ 0 :=
    (ascPochhammer_pos k (3 / 2 : ℝ) (by norm_num)).ne'
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  dsimp only [fourThreeRatio]
  rw [hfac, htwo]
  field_simp [h1, h32, hk1]
  ring

private lemma fourThree_one_bounds :
    (0 : ℝ) ≤ Hypergeometric.generalized ![7 / 8, 9 / 8, 1, 1] ![3 / 2, 2, 2] 1 ∧
      Hypergeometric.generalized ![7 / 8, 9 / 8, 1, 1] ![3 / 2, 2, 2] (1 : ℝ) ≤ π ^ 2 / 6 := by
  have hzeta : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have hs := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    have h0 : ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2 = 0 := by simp
    rw [h0, sub_zero] at hs
    refine hs.congr_fun fun k ↦ ?_
    push_cast
    ring
  have hle : ∀ k : ℕ,
      Hypergeometric.generalizedCoeff ![7 / 8, 9 / 8, 1, 1] ![3 / 2, 2, 2] (1 : ℝ) k ≤
        1 / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
    rw [generalizedCoeff_fourThree_eq]
    exact div_le_div_of_nonneg_right (fourThreeRatio_le_one k) (by positivity)
  have hnn : ∀ k : ℕ,
      (0 : ℝ) ≤ Hypergeometric.generalizedCoeff ![7 / 8, 9 / 8, 1, 1] ![3 / 2, 2, 2] 1 k :=
    fun k ↦ by
      rw [generalizedCoeff_fourThree_eq]
      exact div_nonneg (fourThreeRatio_pos k).le (by positivity)
  have hsum : Summable
      (Hypergeometric.generalizedCoeff ![7 / 8, 9 / 8, 1, 1] ![3 / 2, 2, 2] (1 : ℝ)) :=
    Summable.of_nonneg_of_le hnn hle hzeta.summable
  rw [Hypergeometric.generalized_def]
  refine ⟨tsum_nonneg hnn, ?_⟩
  calc ∑' k : ℕ, Hypergeometric.generalizedCoeff ![7 / 8, 9 / 8, 1, 1] ![3 / 2, 2, 2] (1 : ℝ) k
      ≤ ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 := hsum.tsum_le_tsum hle hzeta.summable
    _ = π ^ 2 / 6 := hzeta.tsum_eq

end PaperConstBounds

/-- Strict lower bound `1 < paperAsympConst` (`Cantilever_meniscus.tex:494`). -/
theorem one_lt_paperAsympConst : 1 < paperAsympConst := by
  have hs3_gt : (1.73 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  obtain ⟨_, hS_le⟩ := fourThree_one_bounds
  have hpi_sq : π ^ 2 / 6 < (1.65 : ℝ) := by
    have hpi : π < (3.142 : ℝ) := lt_trans Real.pi_lt_d4 (by norm_num)
    nlinarith [Real.pi_pos]
  have hS_lt :
      Hypergeometric.generalized ![7 / 8, 9 / 8, 1, 1] ![3 / 2, 2, 2] (1 : ℝ) < (1.65 : ℝ) :=
    lt_of_le_of_lt hS_le hpi_sq
  rw [paperAsympConst_def, digamma_one_half_add_digamma_one_add_two_euler]
  have hbrack :
      -2 * Real.log 2 +
          (1 / 8) * Hypergeometric.generalized ![7 / 8, 9 / 8, 1, 1] ![3 / 2, 2, 2] (1 : ℝ) <
        (-1.17 : ℝ) := by
    linarith
  nlinarith

/-- **Constant separation (`Cantilever_meniscus.tex:485-495`)**:
`paperAsympConst` (exceeding `1`) is strictly distinct from `trueThreeTwoAsympConst`
(below `0.86`). -/
theorem paperAsympConst_ne_trueThreeTwoAsympConst :
    paperAsympConst ≠ trueThreeTwoAsympConst := by
  have hs2_gt : (1.41 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlog2_lt : Real.log 2 < (0.694 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog_s2 : Real.log 2 < Real.log (1 + √2) :=
    Real.log_lt_log (by norm_num) (by linarith)
  have htrue_lt : trueThreeTwoAsympConst < (0.86 : ℝ) := by
    rw [trueThreeTwoAsympConst_def, meniscusIntegralAsympConst_def]
    have h_inner : 2 - 2 * √2 + √2 * (3 * Real.log 2 - Real.log (1 + √2)) <
        2 - 2 * √2 + √2 * (2 * Real.log 2) := by
      have hs2_pos : (0 : ℝ) < √2 := by positivity
      nlinarith
    have h_bound : 2 - 2 * √2 + √2 * (2 * Real.log 2) < (1.14 : ℝ) := by nlinarith
    linarith
  linarith [one_lt_paperAsympConst]

/-- **Refutation of the literal logarithmic asymptotic at `1 - \vartheta^2`
(`Cantilever_meniscus.tex:485-495`)**:
`₃F₂(1/2, 1, 3/2; 5/4, 7/4; 1 - \vartheta^2) + 3\sqrt{2} \ln \vartheta` does not converge to
`paperAsympConst` as `\vartheta \to 0^+`. -/
theorem not_tendsto_threeTwo_paper_formula :
    ¬ Tendsto
        (fun ϑ : ℝ ↦
          Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (1 - ϑ ^ 2) +
            3 * √2 * Real.log ϑ)
        (𝓝[>] 0) (𝓝 paperAsympConst) := by
  intro hlit
  have hdiff := hlit.sub tendsto_threeTwo_one_sub_sq_add_log
  have hlog :
      Tendsto Real.log (𝓝[>] 0)
        (𝓝 ((4 / (9 * √2)) * (paperAsympConst - trueThreeTwoAsympConst))) := by
    have hmul := (tendsto_const_nhds (x := (4 / (9 * √2) : ℝ))).mul hdiff
    refine hmul.congr fun ϑ ↦ ?_
    have hs2 : (√2 : ℝ) ≠ 0 := by positivity
    field_simp [hs2]
    ring
  exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ hlog

/-- **Refutation of the literal logarithmic asymptotic at `\cos^2 \vartheta`
(`Cantilever_meniscus.tex:485-495`)**:
`₃F₂(1/2, 1, 3/2; 5/4, 7/4; \cos^2 \vartheta) + 3\sqrt{2} \ln \vartheta` does not converge to
`paperAsympConst` as `\vartheta \to 0^+`. -/
theorem not_tendsto_threeTwo_cos_sq_paper_formula :
    ¬ Tendsto
        (fun ϑ : ℝ ↦
          Hypergeometric.generalized ![1 / 2, 1, 3 / 2] ![5 / 4, 7 / 4] (Real.cos ϑ ^ 2) +
            3 * √2 * Real.log ϑ)
        (𝓝[>] 0) (𝓝 paperAsympConst) := by
  intro hlit
  have hdiff := hlit.sub tendsto_threeTwo_cos_sq_add_log
  have hlog :
      Tendsto Real.log (𝓝[>] 0)
        (𝓝 ((4 / (9 * √2)) * (paperAsympConst - trueThreeTwoAsympConst))) := by
    have hmul := (tendsto_const_nhds (x := (4 / (9 * √2) : ℝ))).mul hdiff
    refine hmul.congr fun ϑ ↦ ?_
    have hs2 : (√2 : ℝ) ≠ 0 := by positivity
    field_simp [hs2]
    ring
  exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ hlog

end Papers.arxiv_2407_00027
