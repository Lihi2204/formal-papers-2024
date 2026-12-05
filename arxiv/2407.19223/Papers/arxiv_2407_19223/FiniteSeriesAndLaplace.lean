module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iaroslav V. Blagouchine, "On a
   generalization of Watson's trigonometric sum (on Dowker's sum of order one half)",
   arXiv:2407.19223, https://arxiv.org/abs/2407.19223, DOI:
   https://doi.org/10.5281/zenodo.15091086. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_19223.Defs
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.GaussDigamma
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Finite Series Representations, Hyperbolic Laplace Integral, Cesàro Sums, and Digamma Asymptotics

This module formalizes the finite trigonometric series representations of $C_n(\nu)$ (Theorem 2),
the four-digamma hyperbolic cosine Laplace integral (Lemma 1) together with a sharp
non-integrability counterexample for the omitted convergence condition, the Cesàro $(C, 1)$
trigonometric sums and shifted Fourier sine series used in Sections IV–V, and the Laplace integral
representation and asymptotic convergence rate of the digamma-difference coefficients appearing in
Theorem 3 of Blagouchine's paper on generalized Watson trigonometric sums.

## Main declarations

* `genWatsonSum_eq_watsonSum_sub_two_sum_sin_sq`,
  `genWatsonSum_eq_neg_watsonSum_add_two_sum_cos_sq`,
  `genWatsonSum_eq_watsonSum_sub_cot_sum`: finite series formulas relating $C_n(\nu)$ and $S_n$
  (Theorem 2, formulas 2–4; formula 1 is `genWatsonSum_eq_watsonSum_sub_two_sum_cot` in
  `BasicProperties.lean`).
* `integral_exp_neg_mul_cosh_div_cosh_complex`,
  `integral_exp_neg_mul_cosh_div_cosh_real`,
  `lemma1_counterexample_not_integrable`,
  `lemma1_counterexample_tendsto_atTop`: four-digamma evaluation of
  $\int_0^\infty e^{-\alpha x}\cosh(\beta x)/\cosh(b x)\,dx$ under $\Re(b) > 0$ and
  $\Re(\alpha + b \mp \beta) > 0$, together with the counterexample
  $(\alpha, b, \beta) = (0, 1, -2)$ showing divergence to $+\infty$ when
  $\Re(\alpha + b + \beta) \le 0$.
* `sum_cos_mul_eq`, `sum_sin_mul_eq`, `tendsto_cesaro_cos`, `tendsto_cesaro_sin`,
  `tendsto_sum_sin_div_sub_one`, `hasSum_sin_div_sq_sub_one`: closed finite cosine/sine sums,
  Cesàro $(C, 1)$ limits, and the shifted Fourier sine series
  $\sum_{l=2}^\infty \sin(\theta l)/(l - 1)$ and $\sum_{l=2}^\infty \sin(\theta l)/(l^2 - 1)$.
* `digammaDiffTerm`, `digammaDiffTerm_def`, `digammaDiffTerm_eq_integral`,
  `abs_digammaDiffTerm_add_div_sq_sub_one_le`, `digammaDiffTerm_isEquivalent`,
  `summable_abs_digammaDiffTerm_mul_sin`: digamma-difference coefficient
  $\psi((l-1)/(2n)) - \psi((l+1)/(2n)) - \psi((l-1)/n) + \psi((l+1)/n)$, its positive Laplace
  integral representation, explicit error bound against $-n/(l^2 - 1)$, asymptotic equivalence
  $\sim -n/l^2$, and absolute summability against $\sin(\theta l)$.

## Source correspondence

* `article.tex`:
  - Theorem 2: `genWatsonSum_eq_watsonSum_sub_two_sum_sin_sq`,
    `genWatsonSum_eq_neg_watsonSum_add_two_sum_cos_sq`, `genWatsonSum_eq_watsonSum_sub_cot_sum`.
  - Lemma 1: `integral_exp_neg_mul_cosh_div_cosh_complex`,
    `integral_exp_neg_mul_cosh_div_cosh_real`, `lemma1_counterexample_not_integrable`,
    `lemma1_counterexample_tendsto_atTop`.
  - Section IV: `tendsto_sum_sin_div_sub_one`.
  - Section IV (`\label{iuoyh9}`, convergence rate): `digammaDiffTerm`, `digammaDiffTerm_def`,
    `digammaDiffTerm_eq_integral`, `abs_digammaDiffTerm_add_div_sq_sub_one_le`,
    `digammaDiffTerm_isEquivalent`, `summable_abs_digammaDiffTerm_mul_sin`.
  - Section V: `sum_cos_mul_eq`, `sum_sin_mul_eq`, `tendsto_cesaro_cos`,
    `tendsto_cesaro_sin`, `hasSum_sin_div_sq_sub_one`.

## Formalization Notes

* Lemma 1 (`\label{8743ctb23478}`, `article.tex:925-937`) states convergence and the four-digamma
  evaluation of $\int_0^\infty e^{-\alpha x}\cosh(\beta x)/\cosh(b x)\,dx$ under only
  $\Re(\alpha + b - \beta) > 0$, omitting the symmetric condition $\Re(\alpha + b + \beta) > 0$ and
  $\Re(b) > 0$ (needed both for the two applications of Gradshteyn–Ryzhik 3.541.2 with
  $\mu = b \pm \beta$ and for exponential decay of $\cosh(\beta x)/\cosh(b x)$ as $x \to +\infty$).
  At $(\alpha, b, \beta) = (0, 1, -2)$, one has $\alpha + b - \beta = 3 > 0$ and $b = 1 > 0$, yet
  the integrand is not integrable on $(0, \infty)$ (`lemma1_counterexample_not_integrable`) and its
  partial integrals over $[0, R]$ diverge to $+\infty$ (`lemma1_counterexample_tendsto_atTop`).
  The repaired statements (`integral_exp_neg_mul_cosh_div_cosh_complex`,
  `integral_exp_neg_mul_cosh_div_cosh_real`) assume $\Re(b) > 0$, $\Re(\alpha + b - \beta) > 0$,
  and $\Re(\alpha + b + \beta) > 0$.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2407_19223

/-! ### Theorem 2: Finite series representations for `C_n(ν)` -/

/-- **Theorem 2, Formula 2**: for all `n : ℕ` and `ν : ℤ`,
`C_n(ν) = S_n - 2 ∑_{l=1}^{n-1} sin² (π ν l / n) csc (π l / n)`. -/
theorem genWatsonSum_eq_watsonSum_sub_two_sum_sin_sq (n : ℕ) (ν : ℤ) :
    genWatsonSum n ν =
      watsonSum n -
        2 * ∑ l ∈ Finset.Icc 1 (n - 1),
          Real.sin (Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) ^ 2 *
            (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ := by
  rw [genWatsonSum_def, watsonSum_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcos :
      Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) =
        1 - 2 * Real.sin (Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) ^ 2 := by
    rw [show 2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ) =
        2 * (Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) by ring,
      Real.cos_two_mul, Real.cos_sq']
    ring
  rw [hcos]
  ring

/-- **Theorem 2, Formula 3**: for all `n : ℕ` and `ν : ℤ`,
`C_n(ν) = -S_n + 2 ∑_{l=1}^{n-1} cos² (π ν l / n) csc (π l / n)`. -/
theorem genWatsonSum_eq_neg_watsonSum_add_two_sum_cos_sq (n : ℕ) (ν : ℤ) :
    genWatsonSum n ν =
      -watsonSum n +
        2 * ∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cos (Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) ^ 2 *
            (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ := by
  rw [genWatsonSum_def, watsonSum_def, ← Finset.sum_neg_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcos :
      Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) =
        2 * Real.cos (Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) ^ 2 - 1 := by
    rw [show 2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ) =
        2 * (Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) by ring,
      Real.cos_two_mul]
  rw [hcos]
  ring

private lemma cos_two_mul_div_sin_eq_cot_identity {α : ℝ} (hsin : Real.sin α ≠ 0) (ν : ℝ) :
    Real.cos (2 * ν * α) * (Real.sin α)⁻¹ =
      (Real.sin α)⁻¹ - Real.sin α + Real.sin ((2 * ν + 1) * α) -
        2 * Real.cot α * Real.sin (ν * α) * Real.sin ((ν + 1) * α) := by
  have hprod :
      2 * Real.sin (ν * α) * Real.sin ((ν + 1) * α) =
        Real.cos α - Real.cos ((2 * ν + 1) * α) := by
    have h1 := Real.cos_sub ((ν + 1) * α) (ν * α)
    have h2 := Real.cos_add ((ν + 1) * α) (ν * α)
    rw [show (ν + 1) * α - ν * α = α by ring] at h1
    rw [show (ν + 1) * α + ν * α = (2 * ν + 1) * α by ring] at h2
    linarith
  have hdiff :
      Real.cos (2 * ν * α) =
        Real.cos ((2 * ν + 1) * α) * Real.cos α + Real.sin ((2 * ν + 1) * α) * Real.sin α := by
    rw [show 2 * ν * α = (2 * ν + 1) * α - α by ring, Real.cos_sub]
  have hpyth := Real.sin_sq_add_cos_sq α
  rw [Real.cot_eq_cos_div_sin]
  apply mul_right_cancel₀ hsin
  have hlhs : Real.cos (2 * ν * α) * (Real.sin α)⁻¹ * Real.sin α = Real.cos (2 * ν * α) := by
    rw [mul_assoc, inv_mul_cancel₀ hsin, mul_one]
  have hcot_mul :
      2 * (Real.cos α / Real.sin α) * Real.sin (ν * α) * Real.sin ((ν + 1) * α) * Real.sin α =
        Real.cos α * (2 * Real.sin (ν * α) * Real.sin ((ν + 1) * α)) := by
    calc _ = 2 * Real.sin (ν * α) * Real.sin ((ν + 1) * α) *
          ((Real.cos α / Real.sin α) * Real.sin α) := by ring
      _ = 2 * Real.sin (ν * α) * Real.sin ((ν + 1) * α) * Real.cos α := by
          rw [div_mul_cancel₀ _ hsin]
      _ = _ := by ring
  rw [hlhs, sub_mul, add_mul, sub_mul, inv_mul_cancel₀ hsin, hcot_mul]
  linear_combination hdiff + Real.cos α * hprod + hpyth

/-- **Theorem 2, Formula 4**: for `n ≥ 1` and `ν : ℕ`,
`C_n(ν) = S_n - cot (π / (2 n)) + cot (π (2 ν + 1) / (2 n))
  - 2 ∑_{l=1}^{n-1} cot (π l / n) sin (π l ν / n) sin (π l (ν + 1) / n)`. -/
theorem genWatsonSum_eq_watsonSum_sub_cot_sum {n : ℕ} (hn : 1 ≤ n) (ν : ℕ) :
    genWatsonSum n (ν : ℤ) =
      watsonSum n - Real.cot (Real.pi / (2 * (n : ℝ))) +
        Real.cot (Real.pi * (2 * (ν : ℝ) + 1) / (2 * (n : ℝ))) -
        2 * ∑ l ∈ Finset.Icc 1 (n - 1),
          Real.cot (Real.pi * (l : ℝ) / (n : ℝ)) *
            Real.sin (Real.pi * (l : ℝ) * (ν : ℝ) / (n : ℝ)) *
            Real.sin (Real.pi * (l : ℝ) * ((ν : ℝ) + 1) / (n : ℝ)) := by
  have hn0 : 0 < n := by omega
  have hcot1 :
      Real.cot (Real.pi / (2 * (n : ℝ))) =
        ∑ l ∈ Finset.Icc 1 (n - 1), Real.sin (Real.pi * (l : ℝ) / (n : ℝ)) := by
    have h := Real.sum_sin_pi_mul_div_eq hn0 1
    simp only [odd_one, ↓reduceIte, Nat.cast_one, mul_one] at h
    exact h.symm
  have hcot2 :
      Real.cot (Real.pi * (2 * (ν : ℝ) + 1) / (2 * (n : ℝ))) =
        ∑ l ∈ Finset.Icc 1 (n - 1),
          Real.sin (Real.pi * (2 * (ν : ℝ) + 1) * (l : ℝ) / (n : ℝ)) := by
    have hodd : Odd (2 * ν + 1) := ⟨ν, rfl⟩
    have h := Real.sum_sin_pi_mul_div_eq hn0 (2 * ν + 1)
    rw [ite_eq_left hodd] at h
    push_cast at h
    exact h.symm
  rw [genWatsonSum_natCast_apply, watsonSum_def, hcot1, hcot2, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
  have hsin : Real.sin (Real.pi * (l : ℝ) / (n : ℝ)) ≠ 0 := (sin_pi_mul_div_pos hl1 hln).ne'
  have hid := cos_two_mul_div_sin_eq_cot_identity hsin (ν : ℝ)
  have ha1 : 2 * (ν : ℝ) * (Real.pi * (l : ℝ) / (n : ℝ)) =
      2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ) := by ring
  have ha2 : (2 * (ν : ℝ) + 1) * (Real.pi * (l : ℝ) / (n : ℝ)) =
      Real.pi * (2 * (ν : ℝ) + 1) * (l : ℝ) / (n : ℝ) := by ring
  have ha3 : (ν : ℝ) * (Real.pi * (l : ℝ) / (n : ℝ)) =
      Real.pi * (l : ℝ) * (ν : ℝ) / (n : ℝ) := by ring
  have ha4 : ((ν : ℝ) + 1) * (Real.pi * (l : ℝ) / (n : ℝ)) =
      Real.pi * (l : ℝ) * ((ν : ℝ) + 1) / (n : ℝ) := by ring
  rw [ha1, ha2, ha3, ha4] at hid
  linarith

/-! ### Lemma 1: Hyperbolic cosine Laplace integral and sharpness counterexample -/

/-- **Lemma 1 (complex parameter form)**: for `Re b > 0`, `Re (α + b - β) > 0`, and
`Re (α + b + β) > 0`, `∫₀^∞ e^{-α x} (cosh (β x) / cosh (b x)) dx` evaluates to
`(1 / (4 b)) (ψ(3/4 + (α+β)/(4b)) - ψ(1/4 + (α-β)/(4b))
  + ψ(3/4 + (α-β)/(4b)) - ψ(1/4 + (α+β)/(4b)))`. -/
theorem integral_exp_neg_mul_cosh_div_cosh_complex {α b β : ℂ} (hb : 0 < b.re)
    (h1 : 0 < (α + b - β).re) (h2 : 0 < (α + b + β).re) :
    ∫ x in Set.Ioi (0 : ℝ),
        Complex.exp (-α * (x : ℂ)) * (Complex.cosh (β * (x : ℂ)) / Complex.cosh (b * (x : ℂ))) =
      (1 / (4 * b)) *
        (Complex.digamma (3 / 4 + (α + β) / (4 * b)) -
          Complex.digamma (1 / 4 + (α - β) / (4 * b)) +
          Complex.digamma (3 / 4 + (α - β) / (4 * b)) -
          Complex.digamma (1 / 4 + (α + β) / (4 * b))) :=
  Complex.integral_exp_neg_mul_cosh_div_cosh hb h1 h2

/-- **Lemma 1 (real parameter form)**: for `b > 0`, `α + b - β > 0`, and `α + b + β > 0`,
`∫₀^∞ e^{-α x} (cosh (β x) / cosh (b x)) dx` equals the four-digamma combination. -/
theorem integral_exp_neg_mul_cosh_div_cosh_real {α b β : ℝ} (hb : 0 < b)
    (h1 : 0 < α + b - β) (h2 : 0 < α + b + β) :
    ∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-α * x) * (Real.cosh (β * x) / Real.cosh (b * x)) =
      (1 / (4 * b)) *
        (Real.digamma (3 / 4 + (α + β) / (4 * b)) -
          Real.digamma (1 / 4 + (α - β) / (4 * b)) +
          Real.digamma (3 / 4 + (α - β) / (4 * b)) -
          Real.digamma (1 / 4 + (α + β) / (4 * b))) :=
  Real.integral_exp_neg_mul_cosh_div_cosh hb h1 h2

/-- Counterexample showing that the hypothesis `Re (α + b - β) > 0` alone (with `Re b > 0`) is
insufficient in Lemma 1: at `(α, b, β) = (0, 1, -2)`, one has `α + b - β = 3 > 0`, yet the
integrand `e^{-0 x} cosh (-2 x) / cosh (1 x)` is not integrable on `(0, ∞)`. -/
theorem lemma1_counterexample_not_integrable :
    (0 : ℝ) < (0 : ℝ) + 1 - (-2) ∧
      ¬ IntegrableOn
          (fun x : ℝ ↦
            Real.exp (-(0 : ℝ) * x) * (Real.cosh ((-2 : ℝ) * x) / Real.cosh ((1 : ℝ) * x)))
          (Set.Ioi 0) :=
  ⟨by norm_num,
    Real.not_integrableOn_exp_neg_mul_cosh_div_cosh_of_add_le_zero
      (α := 0) (b := 1) (β := -2) (by norm_num) (by norm_num)⟩

/-- At the counterexample parameters `(α, b, β) = (0, 1, -2)`, the partial improper integrals
`∫₀^R e^{-0 x} cosh (-2 x) / cosh (1 x) dx` diverge to `+∞` as `R → +∞`. -/
theorem lemma1_counterexample_tendsto_atTop :
    Filter.Tendsto
      (fun R : ℝ ↦
        ∫ x in (0 : ℝ)..R,
          Real.exp (-(0 : ℝ) * x) * (Real.cosh ((-2 : ℝ) * x) / Real.cosh ((1 : ℝ) * x)))
      Filter.atTop Filter.atTop := by
  have hpoint (x : ℝ) :
      (1 : ℝ) ≤
        Real.exp (-(0 : ℝ) * x) * (Real.cosh ((-2 : ℝ) * x) / Real.cosh ((1 : ℝ) * x)) := by
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul, one_mul,
      show (-2 : ℝ) * x = -(2 * x) by ring, Real.cosh_neg, one_le_div (Real.cosh_pos x)]
    have h2 : Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := by
      have hadd := Real.cosh_add x x
      have hsq := Real.cosh_sq_sub_sinh_sq x
      rw [show x + x = 2 * x by ring] at hadd
      nlinarith
    have hge : 1 ≤ Real.cosh x := by
      nlinarith [Real.cosh_sq_sub_sinh_sq x, Real.cosh_pos x, sq_nonneg (Real.sinh x)]
    nlinarith
  have hcont :
      Continuous
        (fun x : ℝ ↦
          Real.exp (-(0 : ℝ) * x) * (Real.cosh ((-2 : ℝ) * x) / Real.cosh ((1 : ℝ) * x))) :=
    Continuous.mul (by fun_prop)
      (Continuous.div (by fun_prop) (by fun_prop) fun x ↦ (Real.cosh_pos ((1 : ℝ) * x)).ne')
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  have hmono :
      ∫ _ in (0 : ℝ)..R, (1 : ℝ) ≤
        ∫ x in (0 : ℝ)..R,
          Real.exp (-(0 : ℝ) * x) * (Real.cosh ((-2 : ℝ) * x) / Real.cosh ((1 : ℝ) * x)) :=
    intervalIntegral.integral_mono_on hR intervalIntegrable_const (hcont.intervalIntegrable 0 R)
      fun x _ ↦ hpoint x
  simpa using hmono

/-! ### Finite trigonometric sums, Cesàro `(C, 1)` limits, and shifted Fourier sine series -/

/-- Closed form of the finite cosine sum (`n ≥ 1`, `sin (φ / 2) ≠ 0`):
`∑_{l=1}^{n-1} cos (φ l) = sin (n φ - φ / 2) / (2 sin (φ / 2)) - 1 / 2`. -/
theorem sum_cos_mul_eq {n : ℕ} (hn : 1 ≤ n) {φ : ℝ} (hφ : Real.sin (φ / 2) ≠ 0) :
    ∑ l ∈ Finset.Icc 1 (n - 1), Real.cos (φ * (l : ℝ)) =
      Real.sin ((n : ℝ) * φ - φ / 2) / (2 * Real.sin (φ / 2)) - 1 / 2 := by
  have h2s : 2 * Real.sin (φ / 2) ≠ 0 := mul_ne_zero two_ne_zero hφ
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, Nat.cast_one, one_mul, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
      Finset.sum_empty]
    rw [show φ - φ / 2 = φ / 2 by ring]
    apply mul_left_cancel₀ h2s
    rw [mul_zero, mul_sub, mul_div_cancel₀ _ h2s]
    ring
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1 - 1) = insert k (Finset.Icc 1 (k - 1)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk_not_mem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hk_not_mem, ih]
    have htel :
        2 * Real.sin (φ / 2) * Real.cos (φ * (k : ℝ)) =
          Real.sin (((k + 1 : ℕ) : ℝ) * φ - φ / 2) - Real.sin ((k : ℝ) * φ - φ / 2) := by
      have h1 := Real.sin_add (φ * (k : ℝ)) (φ / 2)
      have h2 := Real.sin_sub (φ * (k : ℝ)) (φ / 2)
      rw [show φ * (k : ℝ) + φ / 2 = ((k + 1 : ℕ) : ℝ) * φ - φ / 2 by push_cast; ring] at h1
      rw [show φ * (k : ℝ) - φ / 2 = (k : ℝ) * φ - φ / 2 by ring] at h2
      linarith
    apply mul_left_cancel₀ h2s
    rw [mul_add, mul_sub, mul_div_cancel₀ _ h2s, mul_sub, mul_div_cancel₀ _ h2s]
    linear_combination htel

/-- Closed form of the finite sine sum (`n ≥ 1`, `sin (φ / 2) ≠ 0`):
`∑_{l=1}^{n-1} sin (φ l) = -cos (n φ - φ / 2) / (2 sin (φ / 2)) + cot (φ / 2) / 2`. -/
theorem sum_sin_mul_eq {n : ℕ} (hn : 1 ≤ n) {φ : ℝ} (hφ : Real.sin (φ / 2) ≠ 0) :
    ∑ l ∈ Finset.Icc 1 (n - 1), Real.sin (φ * (l : ℝ)) =
      -Real.cos ((n : ℝ) * φ - φ / 2) / (2 * Real.sin (φ / 2)) + Real.cot (φ / 2) / 2 := by
  have h2s : 2 * Real.sin (φ / 2) ≠ 0 := mul_ne_zero two_ne_zero hφ
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, Nat.cast_one, one_mul, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
      Finset.sum_empty]
    rw [show φ - φ / 2 = φ / 2 by ring, Real.cot_eq_cos_div_sin]
    apply mul_left_cancel₀ h2s
    rw [mul_zero, mul_add, mul_div_cancel₀ _ h2s,
      show 2 * Real.sin (φ / 2) * (Real.cos (φ / 2) / Real.sin (φ / 2) / 2) =
        Real.cos (φ / 2) / Real.sin (φ / 2) * Real.sin (φ / 2) by ring,
      div_mul_cancel₀ _ hφ]
    ring
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1 - 1) = insert k (Finset.Icc 1 (k - 1)) := by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk_not_mem : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hk_not_mem, ih]
    have htel :
        2 * Real.sin (φ / 2) * Real.sin (φ * (k : ℝ)) =
          Real.cos ((k : ℝ) * φ - φ / 2) - Real.cos (((k + 1 : ℕ) : ℝ) * φ - φ / 2) := by
      have h1 := Real.cos_sub (φ * (k : ℝ)) (φ / 2)
      have h2 := Real.cos_add (φ * (k : ℝ)) (φ / 2)
      rw [show φ * (k : ℝ) - φ / 2 = (k : ℝ) * φ - φ / 2 by ring] at h1
      rw [show φ * (k : ℝ) + φ / 2 = ((k + 1 : ℕ) : ℝ) * φ - φ / 2 by push_cast; ring] at h2
      linarith
    apply mul_left_cancel₀ h2s
    rw [mul_add, mul_add, mul_div_cancel₀ _ h2s, mul_add, mul_div_cancel₀ _ h2s]
    linear_combination htel

private lemma sum_Icc_sin_add_half {φ : ℝ} (hφ : Real.sin (φ / 2) ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, Real.sin ((n : ℝ) * φ + φ / 2) =
      (Real.cos φ - Real.cos (((N + 1 : ℕ) : ℝ) * φ)) / (2 * Real.sin (φ / 2)) := by
  have h2s : 2 * Real.sin (φ / 2) ≠ 0 := mul_ne_zero two_ne_zero hφ
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, eq_div_iff h2s]
    have h1 := Real.cos_sub (φ + φ / 2) (φ / 2)
    have h2 := Real.cos_add (φ + φ / 2) (φ / 2)
    rw [show φ + φ / 2 - φ / 2 = φ by ring] at h1
    rw [show φ + φ / 2 + φ / 2 = ((1 + 1 : ℕ) : ℝ) * φ by push_cast; ring] at h2
    linarith
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have htel :
        2 * Real.sin (φ / 2) * Real.sin (((k + 1 : ℕ) : ℝ) * φ + φ / 2) =
          Real.cos (((k + 1 : ℕ) : ℝ) * φ) - Real.cos (((k + 1 + 1 : ℕ) : ℝ) * φ) := by
      have h1 := Real.cos_sub (((k + 1 : ℕ) : ℝ) * φ + φ / 2) (φ / 2)
      have h2 := Real.cos_add (((k + 1 : ℕ) : ℝ) * φ + φ / 2) (φ / 2)
      rw [show ((k + 1 : ℕ) : ℝ) * φ + φ / 2 - φ / 2 = ((k + 1 : ℕ) : ℝ) * φ by ring] at h1
      rw [show ((k + 1 : ℕ) : ℝ) * φ + φ / 2 + φ / 2 = ((k + 1 + 1 : ℕ) : ℝ) * φ by
        push_cast; ring] at h2
      linarith
    apply mul_left_cancel₀ h2s
    rw [mul_add, mul_div_cancel₀ _ h2s, mul_div_cancel₀ _ h2s]
    linear_combination htel

private lemma sum_Icc_cos_add_half {φ : ℝ} (hφ : Real.sin (φ / 2) ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * φ + φ / 2) =
      (Real.sin (((N + 1 : ℕ) : ℝ) * φ) - Real.sin φ) / (2 * Real.sin (φ / 2)) := by
  have h2s : 2 * Real.sin (φ / 2) ≠ 0 := mul_ne_zero two_ne_zero hφ
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, eq_div_iff h2s]
    have h1 := Real.sin_add (φ + φ / 2) (φ / 2)
    have h2 := Real.sin_sub (φ + φ / 2) (φ / 2)
    rw [show φ + φ / 2 + φ / 2 = ((1 + 1 : ℕ) : ℝ) * φ by push_cast; ring] at h1
    rw [show φ + φ / 2 - φ / 2 = φ by ring] at h2
    linarith
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have htel :
        2 * Real.sin (φ / 2) * Real.cos (((k + 1 : ℕ) : ℝ) * φ + φ / 2) =
          Real.sin (((k + 1 + 1 : ℕ) : ℝ) * φ) - Real.sin (((k + 1 : ℕ) : ℝ) * φ) := by
      have h1 := Real.sin_add (((k + 1 : ℕ) : ℝ) * φ + φ / 2) (φ / 2)
      have h2 := Real.sin_sub (((k + 1 : ℕ) : ℝ) * φ + φ / 2) (φ / 2)
      rw [show ((k + 1 : ℕ) : ℝ) * φ + φ / 2 + φ / 2 = ((k + 1 + 1 : ℕ) : ℝ) * φ by
        push_cast; ring] at h1
      rw [show ((k + 1 : ℕ) : ℝ) * φ + φ / 2 - φ / 2 = ((k + 1 : ℕ) : ℝ) * φ by ring] at h2
      linarith
    apply mul_left_cancel₀ h2s
    rw [mul_add, mul_div_cancel₀ _ h2s, mul_div_cancel₀ _ h2s]
    linear_combination htel

/-- **Cesàro `(C, 1)` limit of the cosine series**: for `sin (φ / 2) ≠ 0`,
`N⁻¹ ∑_{n=1}^N ∑_{l=1}^n cos (φ l) → -1 / 2` as `N → ∞`. -/
theorem tendsto_cesaro_cos {φ : ℝ} (hφ : Real.sin (φ / 2) ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 n, Real.cos (φ * (l : ℝ)))
      Filter.atTop (nhds (-1 / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmaj :
      Filter.Tendsto (fun N : ℕ ↦ (2 * Real.sin (φ / 2) ^ 2)⁻¹ * (N : ℝ)⁻¹)
        Filter.atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (2 * Real.sin (φ / 2) ^ 2)⁻¹
    rw [mul_zero] at h
    exact h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner (n : ℕ) :
      ∑ l ∈ Finset.Icc 1 n, Real.cos (φ * (l : ℝ)) =
        Real.sin ((n : ℝ) * φ + φ / 2) / (2 * Real.sin (φ / 2)) - 1 / 2 := by
    have h := sum_cos_mul_eq (n := n + 1) (by omega) hφ
    rw [Nat.add_sub_cancel, show ((n + 1 : ℕ) : ℝ) * φ - φ / 2 = (n : ℝ) * φ + φ / 2 by
      push_cast; ring] at h
    exact h
  have hcard : (Finset.Icc 1 N).card = N := by simp
  have hsum :
      ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 n, Real.cos (φ * (l : ℝ)) -
          (-1 / 2) =
        ((N : ℝ)⁻¹) *
          ((Real.cos φ - Real.cos (((N + 1 : ℕ) : ℝ) * φ)) / (4 * Real.sin (φ / 2) ^ 2)) := by
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_Icc_sin_add_half hφ hN,
      Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp [hNR, hφ]
    ring
  rw [hsum, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
    abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_ne_zero hφ))]
  have hnum : |Real.cos φ - Real.cos (((N + 1 : ℕ) : ℝ) * φ)| ≤ 2 := by
    calc |Real.cos φ - Real.cos (((N + 1 : ℕ) : ℝ) * φ)|
        ≤ |Real.cos φ| + |Real.cos (((N + 1 : ℕ) : ℝ) * φ)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hsq_pos : 0 < Real.sin (φ / 2) ^ 2 := sq_pos_of_ne_zero hφ
  calc (N : ℝ)⁻¹ * (|Real.cos φ - Real.cos (((N + 1 : ℕ) : ℝ) * φ)| / (4 * Real.sin (φ / 2) ^ 2))
      ≤ (N : ℝ)⁻¹ * (2 / (4 * Real.sin (φ / 2) ^ 2)) := by gcongr
    _ = (2 * Real.sin (φ / 2) ^ 2)⁻¹ * (N : ℝ)⁻¹ := by
        field_simp [hsq_pos.ne', hNR]; ring

/-- **Cesàro `(C, 1)` limit of the sine series**: for `sin (φ / 2) ≠ 0`,
`N⁻¹ ∑_{n=1}^N ∑_{l=1}^n sin (φ l) → cot (φ / 2) / 2` as `N → ∞`. -/
theorem tendsto_cesaro_sin {φ : ℝ} (hφ : Real.sin (φ / 2) ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 n, Real.sin (φ * (l : ℝ)))
      Filter.atTop (nhds (Real.cot (φ / 2) / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmaj :
      Filter.Tendsto (fun N : ℕ ↦ (2 * Real.sin (φ / 2) ^ 2)⁻¹ * (N : ℝ)⁻¹)
        Filter.atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (2 * Real.sin (φ / 2) ^ 2)⁻¹
    rw [mul_zero] at h
    exact h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner (n : ℕ) :
      ∑ l ∈ Finset.Icc 1 n, Real.sin (φ * (l : ℝ)) =
        -Real.cos ((n : ℝ) * φ + φ / 2) / (2 * Real.sin (φ / 2)) + Real.cot (φ / 2) / 2 := by
    have h := sum_sin_mul_eq (n := n + 1) (by omega) hφ
    rw [Nat.add_sub_cancel, show ((n + 1 : ℕ) : ℝ) * φ - φ / 2 = (n : ℝ) * φ + φ / 2 by
      push_cast; ring] at h
    exact h
  have hcard : (Finset.Icc 1 N).card = N := by simp
  have hsum :
      ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 n, Real.sin (φ * (l : ℝ)) -
          Real.cot (φ / 2) / 2 =
        -((N : ℝ)⁻¹) *
          ((Real.sin (((N + 1 : ℕ) : ℝ) * φ) - Real.sin φ) / (4 * Real.sin (φ / 2) ^ 2)) := by
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    have hneg :
        ∑ n ∈ Finset.Icc 1 N, -Real.cos ((n : ℝ) * φ + φ / 2) / (2 * Real.sin (φ / 2)) =
          -(∑ n ∈ Finset.Icc 1 N, Real.cos ((n : ℝ) * φ + φ / 2)) / (2 * Real.sin (φ / 2)) := by
      simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
    rw [hneg, sum_Icc_cos_add_half hφ hN]
    field_simp [hNR, hφ]
    ring
  rw [hsum, Real.norm_eq_abs, neg_mul, abs_neg, abs_mul, abs_div,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
    abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_ne_zero hφ))]
  have hnum : |Real.sin (((N + 1 : ℕ) : ℝ) * φ) - Real.sin φ| ≤ 2 := by
    calc |Real.sin (((N + 1 : ℕ) : ℝ) * φ) - Real.sin φ|
        ≤ |Real.sin (((N + 1 : ℕ) : ℝ) * φ)| + |Real.sin φ| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have hsq_pos : 0 < Real.sin (φ / 2) ^ 2 := sq_pos_of_ne_zero hφ
  calc (N : ℝ)⁻¹ * (|Real.sin (((N + 1 : ℕ) : ℝ) * φ) - Real.sin φ| / (4 * Real.sin (φ / 2) ^ 2))
      ≤ (N : ℝ)⁻¹ * (2 / (4 * Real.sin (φ / 2) ^ 2)) := by gcongr
    _ = (2 * Real.sin (φ / 2) ^ 2)⁻¹ * (N : ℝ)⁻¹ := by
        field_simp [hsq_pos.ne', hNR]; ring

/-- **Shifted Fourier sine series**: for `0 < θ < 2 π`,
`∑_{l=2}^{L+1} sin (θ l) / (l - 1) → ((π - θ) / 2) cos θ - sin θ log (2 sin (θ / 2))`
as `L → ∞`. -/
theorem tendsto_sum_sin_div_sub_one {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi) :
    Filter.Tendsto
      (fun L : ℕ ↦ ∑ l ∈ Finset.Icc 2 (L + 1), Real.sin (θ * (l : ℝ)) / ((l : ℝ) - 1))
      Filter.atTop
      (nhds ((Real.pi - θ) / 2 * Real.cos θ - Real.sin θ * Real.log (2 * Real.sin (θ / 2)))) := by
  have hrew (L : ℕ) :
      ∑ l ∈ Finset.Icc 2 (L + 1), Real.sin (θ * (l : ℝ)) / ((l : ℝ) - 1) =
        Real.cos θ *
            (∑ k ∈ Finset.range L, Real.sin (((k : ℝ) + 1) * θ) / ((k : ℝ) + 1)) +
          Real.sin θ *
            (∑ k ∈ Finset.range L, Real.cos (((k : ℝ) + 1) * θ) / ((k : ℝ) + 1)) := by
    have hbij :
        ∑ l ∈ Finset.Icc 2 (L + 1), Real.sin (θ * (l : ℝ)) / ((l : ℝ) - 1) =
          ∑ k ∈ Finset.range L, Real.sin (θ * ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) - 1) := by
      symm
      refine Finset.sum_bij (fun k _ ↦ k + 2)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by simp only [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun l hl ↦ by
          obtain ⟨h2, hL⟩ := Finset.mem_Icc.mp hl
          exact ⟨l - 2, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsin :
        Real.sin (θ * ((k + 2 : ℕ) : ℝ)) =
          Real.sin (((k : ℝ) + 1) * θ) * Real.cos θ +
            Real.cos (((k : ℝ) + 1) * θ) * Real.sin θ := by
      rw [show θ * ((k + 2 : ℕ) : ℝ) = ((k : ℝ) + 1) * θ + θ by push_cast; ring, Real.sin_add]
    rw [hsin, show (((k + 2 : ℕ) : ℝ) - 1) = (k : ℝ) + 1 by push_cast; ring]
    ring
  have hlim :=
    ((Real.tendsto_sum_sin_div_succ hθ0 hθ2).const_mul (Real.cos θ)).add
      ((Real.tendsto_sum_cos_div_succ hθ0 hθ2).const_mul (Real.sin θ))
  convert hlim.congr fun L ↦ (hrew L).symm using 2
  ring

/-- **Quadratic-denominator Fourier sine series**: for `0 < θ < 2 π`,
`∑'_{k=0}^∞ sin (θ (k + 2)) / ((k + 2)² - 1) = (1 / 4 - log (2 sin (θ / 2))) sin θ`. -/
theorem hasSum_sin_div_sq_sub_one {θ : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi) :
    HasSum
      (fun k : ℕ ↦ Real.sin (θ * ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) ^ 2 - 1))
      ((1 / 4 - Real.log (2 * Real.sin (θ / 2))) * Real.sin θ) := by
  let f : ℕ → ℝ := fun k ↦ Real.sin (θ * ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) ^ 2 - 1)
  have hsumm : Summable f := by
    have hmaj : Summable fun k : ℕ ↦ 2 / ((k + 2 : ℕ) : ℝ) ^ 2 := by
      have h2 := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      exact (h2.mul_left 2).congr fun k ↦ by ring
    refine Summable.of_norm_bounded hmaj fun k ↦ ?_
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
    have hden : ((k + 2 : ℕ) : ℝ) ^ 2 / 2 ≤ ((k + 2 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have hden_pos : 0 < ((k + 2 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    calc |Real.sin (θ * ((k + 2 : ℕ) : ℝ))| / (((k + 2 : ℕ) : ℝ) ^ 2 - 1)
        ≤ 1 / (((k + 2 : ℕ) : ℝ) ^ 2 - 1) :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hden_pos.le
      _ ≤ 1 / (((k + 2 : ℕ) : ℝ) ^ 2 / 2) :=
          one_div_le_one_div_of_le (by positivity) hden
      _ = 2 / ((k + 2 : ℕ) : ℝ) ^ 2 := by ring
  let A : ℕ → ℝ := fun L ↦ ∑ l ∈ Finset.Icc 2 (L + 1), Real.sin (θ * (l : ℝ)) / ((l : ℝ) - 1)
  let B : ℕ → ℝ := fun L ↦ ∑ k ∈ Finset.range L, Real.sin (θ * ((k + 2 : ℕ) : ℝ)) / ((k : ℝ) + 3)
  have hsplit (L : ℕ) : ∑ k ∈ Finset.range L, f k = (1 / 2) * (A L - B L) := by
    have hA_eq : A L = ∑ k ∈ Finset.range L, Real.sin (θ * ((k + 2 : ℕ) : ℝ)) / ((k : ℝ) + 1) := by
      dsimp only [A]
      symm
      refine Finset.sum_bij (fun k _ ↦ k + 2)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by simp only [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun l hl ↦ by
          obtain ⟨h2, hL⟩ := Finset.mem_Icc.mp hl
          exact ⟨l - 2, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun k _ ↦ by congr 1; push_cast; ring)
    rw [hA_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
    have hsq : (((k + 2 : ℕ) : ℝ) ^ 2 - 1) = ((k : ℝ) + 1) * ((k : ℝ) + 3) := by push_cast; ring
    rw [hsq]
    field_simp [h1, h3]
    ring
  have hB_rew (L : ℕ) :
      B L =
        Real.cos θ *
            ((∑ j ∈ Finset.range (L + 2), Real.sin (((j : ℝ) + 1) * θ) / ((j : ℝ) + 1)) -
              Real.sin θ - Real.sin (2 * θ) / 2) -
          Real.sin θ *
            ((∑ j ∈ Finset.range (L + 2), Real.cos (((j : ℝ) + 1) * θ) / ((j : ℝ) + 1)) -
              Real.cos θ - Real.cos (2 * θ) / 2) := by
    have hshift (g : ℕ → ℝ) :
        (∑ j ∈ Finset.range (L + 2), g j) - g 0 - g 1 = ∑ k ∈ Finset.range L, g (k + 2) := by
      have h1 : ∑ j ∈ Finset.range (L + 2), g j =
          (∑ j ∈ Finset.range 2, g j) + ∑ k ∈ Finset.range L, g (2 + k) := by
        rw [add_comm L 2, Finset.sum_range_add]
      rw [h1, Finset.sum_range_succ, Finset.sum_range_one]
      simp_rw [Nat.add_comm 2]
      ring
    have hS := hshift (fun j : ℕ ↦ Real.sin (((j : ℝ) + 1) * θ) / ((j : ℝ) + 1))
    have hC := hshift (fun j : ℕ ↦ Real.cos (((j : ℝ) + 1) * θ) / ((j : ℝ) + 1))
    simp only [Nat.cast_zero, zero_add, one_mul, div_one, Nat.cast_one,
      show (1 : ℝ) + 1 = 2 by norm_num] at hS hC
    rw [hS, hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsin :
        Real.sin (θ * ((k + 2 : ℕ) : ℝ)) =
          Real.sin ((((k + 2 : ℕ) : ℝ) + 1) * θ) * Real.cos θ -
            Real.cos ((((k + 2 : ℕ) : ℝ) + 1) * θ) * Real.sin θ := by
      rw [show θ * ((k + 2 : ℕ) : ℝ) = (((k + 2 : ℕ) : ℝ) + 1) * θ - θ by push_cast; ring,
        Real.sin_sub]
    rw [hsin, show (((k + 2 : ℕ) : ℝ) + 1) = (k : ℝ) + 3 by push_cast; ring]
    ring
  have hB_tend :
      Filter.Tendsto B Filter.atTop
        (nhds
          (Real.cos θ * ((Real.pi - θ) / 2 - Real.sin θ - Real.sin (2 * θ) / 2) -
            Real.sin θ *
              (-Real.log (2 * Real.sin (θ / 2)) - Real.cos θ - Real.cos (2 * θ) / 2))) := by
    have hadd2 : Filter.Tendsto (fun L : ℕ ↦ L + 2) Filter.atTop Filter.atTop :=
      tendsto_add_atTop_nat 2
    have h1 := (((Real.tendsto_sum_sin_div_succ hθ0 hθ2).comp hadd2).sub_const
      (Real.sin θ)).sub_const (Real.sin (2 * θ) / 2)
    have h2 := (((Real.tendsto_sum_cos_div_succ hθ0 hθ2).comp hadd2).sub_const
      (Real.cos θ)).sub_const (Real.cos (2 * θ) / 2)
    exact ((h1.const_mul (Real.cos θ)).sub (h2.const_mul (Real.sin θ))).congr fun L ↦
      (hB_rew L).symm
  have hcomb :=
    (((tendsto_sum_sin_div_sub_one hθ0 hθ2).sub hB_tend).const_mul (1 / 2 : ℝ)).congr fun L ↦
      (hsplit L).symm
  have hlim_eq :
      (1 / 2 : ℝ) *
          (((Real.pi - θ) / 2 * Real.cos θ - Real.sin θ * Real.log (2 * Real.sin (θ / 2))) -
            (Real.cos θ * ((Real.pi - θ) / 2 - Real.sin θ - Real.sin (2 * θ) / 2) -
              Real.sin θ *
                (-Real.log (2 * Real.sin (θ / 2)) - Real.cos θ - Real.cos (2 * θ) / 2))) =
        (1 / 4 - Real.log (2 * Real.sin (θ / 2))) * Real.sin θ := by
    rw [Real.sin_two_mul θ, Real.cos_two_mul θ]
    ring
  rw [hlim_eq] at hcomb
  have hs := hsumm.hasSum
  rw [tendsto_nhds_unique hs.tendsto_sum_nat hcomb] at hs
  exact hs

/-! ### Digamma-difference term, Laplace integral, and convergence rate for Theorem 3 -/

/-- Digamma-difference coefficient in the infinite series representation (Theorem 3):
`digammaDiffTerm n l = ψ((l - 1)/(2 n)) - ψ((l + 1)/(2 n)) - ψ((l - 1)/n) + ψ((l + 1)/n)`. -/
noncomputable def digammaDiffTerm (n l : ℕ) : ℝ :=
  Real.digamma (((l - 1 : ℕ) : ℝ) / (2 * (n : ℝ))) -
    Real.digamma (((l + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) -
    Real.digamma (((l - 1 : ℕ) : ℝ) / (n : ℝ)) +
    Real.digamma (((l + 1 : ℕ) : ℝ) / (n : ℝ))

/-- Definitional unfolding of `digammaDiffTerm`. -/
theorem digammaDiffTerm_def (n l : ℕ) :
    digammaDiffTerm n l =
      Real.digamma (((l - 1 : ℕ) : ℝ) / (2 * (n : ℝ))) -
        Real.digamma (((l + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) -
        Real.digamma (((l - 1 : ℕ) : ℝ) / (n : ℝ)) +
        Real.digamma (((l + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  rfl

private lemma sinh_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.sinh u := by
  rw [Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr (show -u ≤ u by linarith)]

private lemma exp_neg_mul_sinh_eq (r u : ℝ) :
    Real.exp (-r * u) * Real.sinh u =
      (1 / 2 : ℝ) * (Real.exp (-((r - 1) * u)) - Real.exp (-((r + 1) * u))) := by
  rw [Real.sinh_eq]
  have hA : Real.exp (-((r - 1) * u)) = Real.exp (-r * u) * Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  have hB : Real.exp (-((r + 1) * u)) = Real.exp (-r * u) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hA, hB]; ring

/-- Laplace integral representation of `digammaDiffTerm n l` for `n ≥ 1` and `l ≥ 2`:
`digammaDiffTerm n l = -2 n ∫₀^∞ e^{-l u} sinh u / (1 + e^{-n u}) du`. -/
theorem digammaDiffTerm_eq_integral {n l : ℕ} (hn : 1 ≤ n) (hl : 2 ≤ l) :
    digammaDiffTerm n l =
      -2 * (n : ℝ) *
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(l : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hl1_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl2_pos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < ((l - 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := div_pos hl1_pos h2n_pos
  have hb_pos : 0 < ((l + 1 : ℕ) : ℝ) / (2 * (n : ℝ)) := div_pos hl2_pos h2n_pos
  have hc_pos : 0 < ((l - 1 : ℕ) : ℝ) / (n : ℝ) := div_pos hl1_pos hn_pos
  have hd_pos : 0 < ((l + 1 : ℕ) : ℝ) / (n : ℝ) := div_pos hl2_pos hn_pos
  let g1 : ℝ → ℝ := fun t ↦
    (Real.exp (-(((l - 1 : ℕ) : ℝ) / (2 * (n : ℝ))) * t) -
      Real.exp (-(((l + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) * t)) / (1 - Real.exp (-t))
  let g2 : ℝ → ℝ := fun t ↦
    (Real.exp (-(((l - 1 : ℕ) : ℝ) / (n : ℝ)) * t) -
      Real.exp (-(((l + 1 : ℕ) : ℝ) / (n : ℝ)) * t)) / (1 - Real.exp (-t))
  have h1 : Real.digamma (((l + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) -
      Real.digamma (((l - 1 : ℕ) : ℝ) / (2 * (n : ℝ))) = (2 * (n : ℝ)) *
        ∫ u in Set.Ioi (0 : ℝ), g1 (2 * (n : ℝ) * u) := by
    rw [Real.digamma_sub_digamma_eq_integral ha_pos hb_pos]
    simpa [g1, mul_zero, smul_eq_mul] using (integral_comp_mul_left_Ioi' g1 0 h2n_pos).symm
  have h2 : Real.digamma (((l + 1 : ℕ) : ℝ) / (n : ℝ)) -
      Real.digamma (((l - 1 : ℕ) : ℝ) / (n : ℝ)) = (n : ℝ) *
        ∫ u in Set.Ioi (0 : ℝ), g2 ((n : ℝ) * u) := by
    rw [Real.digamma_sub_digamma_eq_integral hc_pos hd_pos]
    simpa [g2, mul_zero, smul_eq_mul] using (integral_comp_mul_left_Ioi' g2 0 hn_pos).symm
  have hint1 : IntegrableOn (fun u : ℝ ↦ g1 (2 * (n : ℝ) * u)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff g1 0 h2n_pos).mpr <| by
      rw [mul_zero]; exact Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi ha_pos hb_pos
  have hint2 : IntegrableOn (fun u : ℝ ↦ g2 ((n : ℝ) * u)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff g2 0 hn_pos).mpr <| by
      rw [mul_zero]; exact Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi hc_pos hd_pos
  have hcomb :
      digammaDiffTerm n l =
        (n : ℝ) * ∫ u in Set.Ioi (0 : ℝ), (g2 ((n : ℝ) * u) - 2 * g1 (2 * (n : ℝ) * u)) := by
    rw [integral_sub hint2 (hint1.const_mul 2), integral_const_mul, digammaDiffTerm_def]
    linarith [h1, h2]
  rw [hcomb, show -2 * (n : ℝ) *
      ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-(l : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u)) =
      (n : ℝ) * ∫ u in Set.Ioi (0 : ℝ),
        -2 * (Real.exp (-(l : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u))) by
      rw [integral_const_mul]; ring]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  dsimp only [g1, g2]
  have hl_sub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  have hl_add : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
  have he1 : -(((l - 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) * u) = -(((l : ℝ) - 1) * u) := by
    rw [hl_sub]; field_simp [hn_pos.ne']
  have he2 : -(((l + 1 : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ) * u) = -(((l : ℝ) + 1) * u) := by
    rw [hl_add]; field_simp [hn_pos.ne']
  have he3 :
      -(((l - 1 : ℕ) : ℝ) / (2 * (n : ℝ))) * (2 * (n : ℝ) * u) = -(((l : ℝ) - 1) * u) := by
    rw [hl_sub]; field_simp [h2n_pos.ne']
  have he4 :
      -(((l + 1 : ℕ) : ℝ) / (2 * (n : ℝ))) * (2 * (n : ℝ) * u) = -(((l : ℝ) + 1) * u) := by
    rw [hl_add]; field_simp [h2n_pos.ne']
  have hsinh :
      Real.exp (-(((l : ℝ) - 1) * u)) - Real.exp (-(((l : ℝ) + 1) * u)) =
        2 * (Real.exp (-(l : ℝ) * u) * Real.sinh u) := by
    linarith [exp_neg_mul_sinh_eq (l : ℝ) u]
  set q : ℝ := Real.exp (-(n : ℝ) * u)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hq_sq : Real.exp (-(2 * (n : ℝ) * u)) = q ^ 2 := by
    dsimp only [q]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hq_arg : Real.exp (-((n : ℝ) * u)) = q := by dsimp only [q]; congr 1; ring
  have h1mq : 1 - q ≠ 0 := by linarith
  have h1pq : 1 + q ≠ 0 := by linarith
  have h1mq2 : 1 - q ^ 2 ≠ 0 := by
    rw [show 1 - q ^ 2 = (1 - q) * (1 + q) by ring]
    exact mul_ne_zero h1mq h1pq
  rw [he1, he2, he3, he4, hsinh, hq_arg, hq_sq]
  field_simp [h1mq, h1pq, h1mq2]
  ring

private lemma integrableOn_and_integral_exp_neg_mul_sinh {l : ℕ} (hl : 2 ≤ l) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(l : ℝ) * u) * Real.sinh u) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(l : ℝ) * u) * Real.sinh u = 1 / ((l : ℝ) ^ 2 - 1) := by
  have hm : (0 : ℝ) < (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hp : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hi1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(((l : ℝ) - 1) * u))) (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hm).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hi2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(((l : ℝ) + 1) * u))) (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hp).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  refine ⟨IntegrableOn.congr_fun ((hi1.sub hi2).const_mul (1 / 2 : ℝ))
      (fun u _ ↦ (exp_neg_mul_sinh_eq (l : ℝ) u).symm) measurableSet_Ioi, ?_⟩
  have hv1 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(((l : ℝ) - 1) * u)) = 1 / ((l : ℝ) - 1) := by
    simpa [Real.Gamma_one] using Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hm
  have hv2 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(((l : ℝ) + 1) * u)) = 1 / ((l : ℝ) + 1) := by
    simpa [Real.Gamma_one] using Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hp
  rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ exp_neg_mul_sinh_eq (l : ℝ) u,
    integral_const_mul, integral_sub hi1 hi2, hv1, hv2,
    show (l : ℝ) ^ 2 - 1 = ((l : ℝ) - 1) * ((l : ℝ) + 1) by ring]
  field_simp [hm.ne', hp.ne']
  ring

private lemma integrableOn_and_integral_mul_exp_neg_mul_sinh {l : ℕ} (hl : 2 ≤ l) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-(l : ℝ) * u) * Real.sinh u) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(l : ℝ) * u) * Real.sinh u =
        2 * (l : ℝ) / ((l : ℝ) ^ 2 - 1) ^ 2 := by
  have hm : (0 : ℝ) < (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hp : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hi1 : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-(((l : ℝ) - 1) * u))) (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) zero_lt_two hm).congr_fun
      (fun u _ ↦ by norm_num) measurableSet_Ioi
  have hi2 : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-(((l : ℝ) + 1) * u))) (Set.Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) zero_lt_two hp).congr_fun
      (fun u _ ↦ by norm_num) measurableSet_Ioi
  have hpt (u : ℝ) :
      (1 / 2 : ℝ) *
          (u * Real.exp (-(((l : ℝ) - 1) * u)) - u * Real.exp (-(((l : ℝ) + 1) * u))) =
        u * Real.exp (-(l : ℝ) * u) * Real.sinh u := by
    have h := congrArg (u * ·) (exp_neg_mul_sinh_eq (l : ℝ) u)
    linarith
  refine ⟨IntegrableOn.congr_fun ((hi1.sub hi2).const_mul (1 / 2 : ℝ))
      (fun u _ ↦ hpt u) measurableSet_Ioi, ?_⟩
  have hval (r : ℝ) (hr : 0 < r) :
      ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(r * u)) = 1 / r ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) zero_lt_two hr
    have hG2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have hr2 : (1 / r) ^ (2 : ℝ) = 1 / r ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div_pow]
    rw [hG2, mul_one, hr2] at h
    convert h using 1
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by norm_num
  rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (hpt u).symm,
    integral_const_mul, integral_sub hi1 hi2, hval _ hm, hval _ hp,
    show (l : ℝ) ^ 2 - 1 = ((l : ℝ) - 1) * ((l : ℝ) + 1) by ring]
  field_simp [hm.ne', hp.ne']
  ring

private lemma integrableOn_exp_neg_mul_sinh_div_one_add_exp {n l : ℕ} (hl : 2 ≤ l) :
    IntegrableOn
      (fun u : ℝ ↦ Real.exp (-(l : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u)))
      (Set.Ioi 0) := by
  refine (integrableOn_and_integral_exp_neg_mul_sinh hl).1.mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hsinh : 0 ≤ Real.sinh u := sinh_nonneg_of_nonneg hu.le
  have hden : 1 ≤ 1 + Real.exp (-(n : ℝ) * u) := by linarith [Real.exp_pos (-(n : ℝ) * u)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_self (by positivity) hden

/-- Quantitative error bound comparing `digammaDiffTerm n l` against its leading term
`-n / (l² - 1)` for `n ≥ 1` and `l ≥ 2`:
`|digammaDiffTerm n l + n / (l² - 1)| ≤ 2 n² l / (l² - 1)²`. -/
theorem abs_digammaDiffTerm_add_div_sq_sub_one_le {n l : ℕ} (hn : 1 ≤ n) (hl : 2 ≤ l) :
    |digammaDiffTerm n l + (n : ℝ) / ((l : ℝ) ^ 2 - 1)| ≤
      2 * (n : ℝ) ^ 2 * (l : ℝ) / ((l : ℝ) ^ 2 - 1) ^ 2 := by
  have hint_main := integrableOn_exp_neg_mul_sinh_div_one_add_exp (n := n) hl
  have h0 := integrableOn_and_integral_exp_neg_mul_sinh hl
  have h1 := integrableOn_and_integral_mul_exp_neg_mul_sinh hl
  have hint_half :
      IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (-(l : ℝ) * u) * Real.sinh u))
        (Set.Ioi 0) :=
    h0.1.const_mul (1 / 2 : ℝ)
  have hdiff_eq :
      digammaDiffTerm n l + (n : ℝ) / ((l : ℝ) ^ 2 - 1) =
        -2 * (n : ℝ) *
          ∫ u in Set.Ioi (0 : ℝ),
            (Real.exp (-(l : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u)) -
              (1 / 2 : ℝ) * (Real.exp (-(l : ℝ) * u) * Real.sinh u)) := by
    rw [digammaDiffTerm_eq_integral hn hl, integral_sub hint_main hint_half,
      integral_const_mul, h0.2]
    ring
  have hnn :
      0 ≤
        ∫ u in Set.Ioi (0 : ℝ),
          (Real.exp (-(l : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u)) -
            (1 / 2 : ℝ) * (Real.exp (-(l : ℝ) * u) * Real.sinh u)) := by
    refine setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hsinh : 0 ≤ Real.sinh u := sinh_nonneg_of_nonneg hu.le
    have hq_le : Real.exp (-(n : ℝ) * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hden : 0 < 1 + Real.exp (-(n : ℝ) * u) := by positivity
    have hfac : (1 / 2 : ℝ) ≤ (1 + Real.exp (-(n : ℝ) * u))⁻¹ := by
      rw [one_div, inv_le_inv₀ zero_lt_two hden]
      linarith
    rw [div_eq_mul_inv, mul_comm (1 / 2 : ℝ), ← mul_sub]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hfac)
  have hbound_int :
      ∫ u in Set.Ioi (0 : ℝ),
          (Real.exp (-(l : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u)) -
            (1 / 2 : ℝ) * (Real.exp (-(l : ℝ) * u) * Real.sinh u)) ≤
        ∫ u in Set.Ioi (0 : ℝ),
          ((n : ℝ) / 2) * (u * Real.exp (-(l : ℝ) * u) * Real.sinh u) := by
    refine setIntegral_mono_on (hint_main.sub hint_half)
      (h1.1.const_mul ((n : ℝ) / 2)) measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hsinh : 0 ≤ Real.sinh u := sinh_nonneg_of_nonneg hu.le
    have hden_ge : 1 ≤ 1 + Real.exp (-(n : ℝ) * u) := by linarith [Real.exp_pos (-(n : ℝ) * u)]
    have hden_pos : 0 < 1 + Real.exp (-(n : ℝ) * u) := by linarith
    have hexp_le : 1 - Real.exp (-(n : ℝ) * u) ≤ (n : ℝ) * u := by
      linarith [Real.add_one_le_exp (-(n : ℝ) * u)]
    have hfrac :
        (1 + Real.exp (-(n : ℝ) * u))⁻¹ - 1 / 2 ≤ (n : ℝ) * u / 2 := by
      have hrew :
          (1 + Real.exp (-(n : ℝ) * u))⁻¹ - 1 / 2 =
            (1 - Real.exp (-(n : ℝ) * u)) / (2 * (1 + Real.exp (-(n : ℝ) * u))) := by
        field_simp [hden_pos.ne']
        ring
      rw [hrew]
      have hnum_nn : 0 ≤ 1 - Real.exp (-(n : ℝ) * u) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
      calc (1 - Real.exp (-(n : ℝ) * u)) / (2 * (1 + Real.exp (-(n : ℝ) * u)))
          ≤ (1 - Real.exp (-(n : ℝ) * u)) / 2 :=
            div_le_div_of_nonneg_left hnum_nn zero_lt_two (by linarith)
        _ ≤ (n : ℝ) * u / 2 := div_le_div_of_nonneg_right hexp_le zero_le_two
    have hmul :=
      mul_le_mul_of_nonneg_left hfrac (mul_nonneg (Real.exp_nonneg (-(l : ℝ) * u)) hsinh)
    calc Real.exp (-(l : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u)) -
            (1 / 2 : ℝ) * (Real.exp (-(l : ℝ) * u) * Real.sinh u)
        = Real.exp (-(l : ℝ) * u) * Real.sinh u * ((1 + Real.exp (-(n : ℝ) * u))⁻¹ - 1 / 2) := by
          ring
      _ ≤ Real.exp (-(l : ℝ) * u) * Real.sinh u * ((n : ℝ) * u / 2) := hmul
      _ = ((n : ℝ) / 2) * (u * Real.exp (-(l : ℝ) * u) * Real.sinh u) := by ring
  rw [hdiff_eq, show -2 * (n : ℝ) *
      ∫ u in Set.Ioi (0 : ℝ),
        (Real.exp (-(l : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u)) -
          (1 / 2 : ℝ) * (Real.exp (-(l : ℝ) * u) * Real.sinh u)) =
      -(2 * (n : ℝ) *
        ∫ u in Set.Ioi (0 : ℝ),
          (Real.exp (-(l : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u)) -
            (1 / 2 : ℝ) * (Real.exp (-(l : ℝ) * u) * Real.sinh u))) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
  rw [integral_const_mul, h1.2] at hbound_int
  calc 2 * (n : ℝ) *
        ∫ u in Set.Ioi (0 : ℝ),
          (Real.exp (-(l : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u)) -
            (1 / 2 : ℝ) * (Real.exp (-(l : ℝ) * u) * Real.sinh u))
      ≤ 2 * (n : ℝ) * (((n : ℝ) / 2) * (2 * (l : ℝ) / ((l : ℝ) ^ 2 - 1) ^ 2)) := by
        gcongr
    _ = 2 * (n : ℝ) ^ 2 * (l : ℝ) / ((l : ℝ) ^ 2 - 1) ^ 2 := by ring

/-- **Asymptotic equivalence of the digamma-difference term**: for every `n ≥ 1`,
`digammaDiffTerm n l ~ -n / l²` as `l → ∞`. -/
theorem digammaDiffTerm_isEquivalent {n : ℕ} (hn : 1 ≤ n) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun l : ℕ ↦ digammaDiffTerm n l)
      (fun l : ℕ ↦ -(n : ℝ) / (l : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hmaj :
        Filter.Tendsto (fun l : ℕ ↦ (8 * (n : ℝ) + 2) * (l : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := 8 * (n : ℝ) + 2)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [eventually_ge_atTop 2] with l hl
    have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have hl_pos : (0 : ℝ) < l := by linarith
    have hden_ge : (l : ℝ) ^ 2 / 2 ≤ (l : ℝ) ^ 2 - 1 := by nlinarith
    have hden_pos : 0 < (l : ℝ) ^ 2 - 1 := by nlinarith
    have hrew :
        digammaDiffTerm n l / (-(n : ℝ) / (l : ℝ) ^ 2) - 1 =
          -((l : ℝ) ^ 2 / (n : ℝ)) *
            ((digammaDiffTerm n l + (n : ℝ) / ((l : ℝ) ^ 2 - 1)) -
              (n : ℝ) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - 1))) := by
      field_simp [hn_pos.ne', hl_pos.ne', hden_pos.ne']
      ring
    simp only [Pi.div_apply]
    rw [hrew, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity)]
    have htri :
        |(digammaDiffTerm n l + (n : ℝ) / ((l : ℝ) ^ 2 - 1)) -
            (n : ℝ) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - 1))| ≤
          2 * (n : ℝ) ^ 2 * (l : ℝ) / ((l : ℝ) ^ 2 - 1) ^ 2 +
            (n : ℝ) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - 1)) := by
      refine (abs_sub _ _).trans ?_
      have habs2 : |(n : ℝ) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - 1))| =
          (n : ℝ) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - 1)) := abs_of_pos (by positivity)
      rw [habs2]
      exact add_le_add (abs_digammaDiffTerm_add_div_sq_sub_one_le hn hl) le_rfl
    have h1 :
        (l : ℝ) ^ 2 / (n : ℝ) * (2 * (n : ℝ) ^ 2 * (l : ℝ) / ((l : ℝ) ^ 2 - 1) ^ 2) ≤
          8 * (n : ℝ) * (l : ℝ)⁻¹ := by
      have hsq : ((l : ℝ) ^ 2 / 2) ^ 2 ≤ ((l : ℝ) ^ 2 - 1) ^ 2 := by gcongr
      calc (l : ℝ) ^ 2 / (n : ℝ) * (2 * (n : ℝ) ^ 2 * (l : ℝ) / ((l : ℝ) ^ 2 - 1) ^ 2)
          ≤ (l : ℝ) ^ 2 / (n : ℝ) * (2 * (n : ℝ) ^ 2 * (l : ℝ) / ((l : ℝ) ^ 2 / 2) ^ 2) := by
            gcongr
        _ = 8 * (n : ℝ) * (l : ℝ)⁻¹ := by
            field_simp [hn_pos.ne', hl_pos.ne']; ring
    have h2 :
        (l : ℝ) ^ 2 / (n : ℝ) * ((n : ℝ) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - 1))) ≤
          2 * (l : ℝ)⁻¹ := by
      have hstep :
          (l : ℝ) ^ 2 / (n : ℝ) * ((n : ℝ) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - 1))) =
            1 / ((l : ℝ) ^ 2 - 1) := by
        field_simp [hn_pos.ne', hl_pos.ne', hden_pos.ne']
      rw [hstep]
      calc 1 / ((l : ℝ) ^ 2 - 1)
          ≤ 1 / ((l : ℝ) ^ 2 / 2) := one_div_le_one_div_of_le (by positivity) hden_ge
        _ = 2 / (l : ℝ) ^ 2 := by ring
        _ ≤ 2 / (l : ℝ) := by gcongr; nlinarith
        _ = 2 * (l : ℝ)⁻¹ := by rw [div_eq_mul_inv]
    calc (l : ℝ) ^ 2 / (n : ℝ) *
            |(digammaDiffTerm n l + (n : ℝ) / ((l : ℝ) ^ 2 - 1)) -
              (n : ℝ) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - 1))|
        ≤ (l : ℝ) ^ 2 / (n : ℝ) *
            (2 * (n : ℝ) ^ 2 * (l : ℝ) / ((l : ℝ) ^ 2 - 1) ^ 2 +
              (n : ℝ) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - 1))) := by gcongr
      _ = (l : ℝ) ^ 2 / (n : ℝ) * (2 * (n : ℝ) ^ 2 * (l : ℝ) / ((l : ℝ) ^ 2 - 1) ^ 2) +
            (l : ℝ) ^ 2 / (n : ℝ) * ((n : ℝ) / ((l : ℝ) ^ 2 * ((l : ℝ) ^ 2 - 1))) := by ring
      _ ≤ 8 * (n : ℝ) * (l : ℝ)⁻¹ + 2 * (l : ℝ)⁻¹ := add_le_add h1 h2
      _ = (8 * (n : ℝ) + 2) * (l : ℝ)⁻¹ := by ring
  · filter_upwards [eventually_ge_atTop 1] with l hl
    have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
    exact div_ne_zero (neg_ne_zero.mpr hn_pos.ne') (pow_ne_zero 2 hl_pos.ne')

/-- Absolute summability of `digammaDiffTerm n (k + 2) * sin (θ (k + 2))` for `n ≥ 1` and
every `θ : ℝ`. -/
theorem summable_abs_digammaDiffTerm_mul_sin {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    Summable (fun k : ℕ ↦ |digammaDiffTerm n (k + 2) * Real.sin (θ * ((k + 2 : ℕ) : ℝ))|) := by
  have hmaj : Summable fun k : ℕ ↦ 4 * (n : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
    have h2 := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact (h2.mul_left (4 * (n : ℝ))).congr fun k ↦ by ring
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hmaj
  have hl : 2 ≤ k + 2 := by omega
  have hl2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hl
  have hden_ge : ((k + 2 : ℕ) : ℝ) ^ 2 / 2 ≤ ((k + 2 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
  have hden_pos : 0 < ((k + 2 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
  have h0 := integrableOn_and_integral_exp_neg_mul_sinh hl
  have hint_nn :
      0 ≤
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-((k + 2 : ℕ) : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u)) := by
    refine setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hsinh : 0 ≤ Real.sinh u := sinh_nonneg_of_nonneg hu.le
    positivity
  have hint_le :
      ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-((k + 2 : ℕ) : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u)) ≤
        1 / (((k + 2 : ℕ) : ℝ) ^ 2 - 1) := by
    rw [← h0.2]
    refine setIntegral_mono_on (integrableOn_exp_neg_mul_sinh_div_one_add_exp (n := n) hl)
      h0.1 measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hsinh : 0 ≤ Real.sinh u := sinh_nonneg_of_nonneg hu.le
    exact div_le_self (by positivity) (by linarith [Real.exp_pos (-(n : ℝ) * u)])
  have habs_term :
      |digammaDiffTerm n (k + 2)| ≤ 4 * (n : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by
    rw [digammaDiffTerm_eq_integral hn hl, show -2 * (n : ℝ) *
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-((k + 2 : ℕ) : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u)) =
        -(2 * (n : ℝ) *
          ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-((k + 2 : ℕ) : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u))) by
        ring,
      abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hint_nn)]
    calc 2 * (n : ℝ) *
          ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-((k + 2 : ℕ) : ℝ) * u) * Real.sinh u / (1 + Real.exp (-(n : ℝ) * u))
        ≤ 2 * (n : ℝ) * (1 / (((k + 2 : ℕ) : ℝ) ^ 2 - 1)) := by gcongr
      _ ≤ 2 * (n : ℝ) * (1 / (((k + 2 : ℕ) : ℝ) ^ 2 / 2)) := by gcongr
      _ = 4 * (n : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 := by ring
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans habs_term

end Papers.arxiv_2407_19223
