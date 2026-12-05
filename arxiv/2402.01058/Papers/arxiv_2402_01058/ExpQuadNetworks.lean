module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shakil Rafi, Joshua Lee Padgett, Ukash
   Nakarmi, "Towards an Algebraic Framework For Approximating Functions Using Neural Network
   Polynomials", arXiv:2402.01058 (v1), https://arxiv.org/abs/2402.01058. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01058.PowerPoly
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exponential and Exponential-Quadrature Neural Networks

Formalizes Sections 2.8 and 2.10 and Appendix A.4 (lines 588–596, 653–661, 1864–1924, and
2067–2203) of Rafi, Padgett, and Nakarmi (`arXiv:2402.01058v1`,
`main.tex`) under standard Lean axioms:

1. **Exponential Taylor polynomial and Lagrange remainder (`expTaylor`)**: Maclaurin coefficients
   `expCoeffs`, evaluation `expTaylor`, identification with Mathlib's `taylorWithinEval Real.exp`
   (`expTaylor_eq_taylorWithinEval`), and uniform Lagrange remainder bound on `[0, b]`
   (`abs_exp_sub_expTaylor_le`).
2. **Exponential network `xpnNet` (`\mathsf{Xpn}_n^{q,\varepsilon}`)**: all six
   items of Lemma `\label{xpn_properties}`, the `O(\varepsilon)` convergence rate
   (`isBigO_xpnNet_sub_expTaylor`), a counterexample at `q = 3, n = 2, x = 1/3` refuting the
   claimed `O(\varepsilon^{2q(n-1)})` polynomial rate (`not_isBigO_xpnNet_two_sub_expTaylor`),
   and the exponential accuracy lemma (`abs_exp_sub_evalScalar_xpnNet_le`,
   `abs_exp_sub_evalScalar_xpnNet_le_of_le_one`, `not_isBigO_xpnNet_sub_exp`).
3. **Exponential quadrature network `expQuadNet` (`\mathsf{E}_n^{N,h,q,\varepsilon}`)**:
composition `xpnNet q ε n • etrNet N h`, bridge to
   `intervalIntegral.compositeTrapezoidal` (`realizeAt_expQuadNet_trapezoidal`), all five items of
   Lemma `\label{mathsfE}`, and counterexamples witnessing the regularity gap (`f''` a.e. vs
   everywhere), omitted Taylor remainder, and `< 1` step-size factor in Lemma `\label{mathsfE}`
   item (4).

## Main declarations

- `Papers.arxiv_2402_01058.expCoeffs`, `Papers.arxiv_2402_01058.expTaylor`,
  `Papers.arxiv_2402_01058.expTaylor_eq_taylorWithinEval`,
  `Papers.arxiv_2402_01058.abs_exp_sub_expTaylor_le`.
- `Papers.arxiv_2402_01058.xpnNet`, `Papers.arxiv_2402_01058.evalScalar_xpnNet`,
  `Papers.arxiv_2402_01058.continuous_evalScalar_xpnNet`,
  `Papers.arxiv_2402_01058.length_xpnNet`, `Papers.arxiv_2402_01058.length_xpnNet_le_max`,
  `Papers.arxiv_2402_01058.length_xpnNet_le`,
  `Papers.arxiv_2402_01058.paramCount_xpnNet_zero`,
  `Papers.arxiv_2402_01058.paramCount_xpnNet_le_max`,
  `Papers.arxiv_2402_01058.paramCount_xpnNet_le`,
  `Papers.arxiv_2402_01058.abs_expTaylor_sub_evalScalar_xpnNet_le`,
  `Papers.arxiv_2402_01058.abs_expTaylor_sub_evalScalar_xpnNet_le_of_le_one`,
  `Papers.arxiv_2402_01058.isBigO_xpnNet_sub_expTaylor`,
  `Papers.arxiv_2402_01058.not_isBigO_xpnNet_two_sub_expTaylor`,
  `Papers.arxiv_2402_01058.dimAt_xpnNet_one`,
  `Papers.arxiv_2402_01058.dimAt_xpnNet_one_zero_ne_claim`,
  `Papers.arxiv_2402_01058.dimAt_xpnNet_hiddenLength`,
  `Papers.arxiv_2402_01058.dimAt_xpnNet_hiddenLength_le`,
  `Papers.arxiv_2402_01058.abs_exp_sub_evalScalar_xpnNet_le`,
  `Papers.arxiv_2402_01058.abs_exp_sub_evalScalar_xpnNet_le_of_le_one`,
  `Papers.arxiv_2402_01058.not_isBigO_xpnNet_sub_exp`.
- `Papers.arxiv_2402_01058.expQuadNet`, `Papers.arxiv_2402_01058.realizeAt_expQuadNet`,
  `Papers.arxiv_2402_01058.realizeAt_expQuadNet_trapezoidal`,
  `Papers.arxiv_2402_01058.continuous_realizeAt_expQuadNet`,
  `Papers.arxiv_2402_01058.length_expQuadNet`,
  `Papers.arxiv_2402_01058.length_expQuadNet_le_max`,
  `Papers.arxiv_2402_01058.length_expQuadNet_le`,
  `Papers.arxiv_2402_01058.paramCount_expQuadNet_zero`,
  `Papers.arxiv_2402_01058.paramCount_expQuadNet_le_max`,
  `Papers.arxiv_2402_01058.paramCount_expQuadNet_le`,
  `Papers.arxiv_2402_01058.abs_exp_integral_sub_realizeAt_expQuadNet_le`,
  `Papers.arxiv_2402_01058.abs_exp_integral_sub_realizeAt_expQuadNet_le_of_le_one`,
  `Papers.arxiv_2402_01058.expQuadNet_missing_remainder_counterexample`,
  `Papers.arxiv_2402_01058.expQuadNet_lt_one_step_counterexample`,
  `Papers.arxiv_2402_01058.expQuadNet_ae_twice_diff_counterexample`,
  `Papers.arxiv_2402_01058.dimAt_expQuadNet_hiddenLength`,
  `Papers.arxiv_2402_01058.expQuadNet_hiddenWidth_one_ne_claim`.

## Source correspondence

From `main.tex` (`arXiv:2402.01058v1`):
- Section 2.8, Definition `\label{def:xpn}` (lines 588–596) & Appendix A.4, Lemma
  `\label{xpn_properties}` (lines 1868–1896): `expCoeffs`, `expTaylor`, `xpnNet`,
  `continuous_evalScalar_xpnNet`, `length_xpnNet_le`, `paramCount_xpnNet_zero`,
  `paramCount_xpnNet_le`, `abs_expTaylor_sub_evalScalar_xpnNet_le`, `dimAt_xpnNet_one`,
  `dimAt_xpnNet_hiddenLength`.
- Appendix A.4, exponential accuracy lemma (lines 1897–1923): `abs_exp_sub_expTaylor_le`,
  `abs_exp_sub_evalScalar_xpnNet_le`, `abs_exp_sub_evalScalar_xpnNet_le_of_le_one`,
  `not_isBigO_xpnNet_sub_exp`.
- Section 2.10, Definition `\label{def:E}` (lines 655–661) & Appendix A.4, Lemma `\label{mathsfE}`
  (lines 2069–2202): `expQuadNet`, `realizeAt_expQuadNet_trapezoidal`,
  `continuous_realizeAt_expQuadNet`, `length_expQuadNet_le`, `paramCount_expQuadNet_zero`,
  `paramCount_expQuadNet_le`, `abs_exp_integral_sub_realizeAt_expQuadNet_le`,
  `dimAt_expQuadNet_hiddenLength`.

## Formalization Notes

- Lemma `\label{xpn_properties}` inherits the `pnmNet` discrepancies from Section 2.7: items (2)
  and (3) (lines 1872–1879) omit `max 0` on `log_2(ε⁻¹)` when `ε > 1`; item (4) (line 1880)
  omits the factor `ε` multiplying `1 + |x|^q + \mathfrak{p}_{i-1}^q` and claims
  `O(ε^{2q(n-1)})` (line 1888) whereas the true rate is `O(ε)` (`isBigO_xpnNet_sub_expTaylor`,
  refuted at `q = 3, n = 2, x = 1/3` in `not_isBigO_xpnNet_two_sub_expTaylor`); item (5)
  (line 1890) writes `W_1(Xpn_n^{q,ε}) = 2 + 23n + n^2` without separating `n = 0`, where
  `W_1 = 1 ≠ 2` (`dimAt_xpnNet_one_zero_ne_claim`).
- The exponential accuracy lemma (lines 1897–1923) sums from `i = 0` to `n` instead of `i = 1`
  to `n`, writes `n - 1` instead of `i - 1` inside the sum, omits `ε`, and claims at line 1921
  that `|e^x - \real_\rect(\xpn_n^{q,\varepsilon})(x)| \in O(\varepsilon^{2q(n-1)})` for fixed
  `n`, ignoring the nonzero Taylor truncation remainder `e^x - \sum_{i=0}^n x^i / i! > 0`
  (`not_isBigO_xpnNet_sub_exp` at `x = 1, q = 3, n = 2`).
- Definition `\label{def:E}` (line 656) and Lemma `\label{mathsfE}` (lines 2069–2202): the source
  assumes only continuous `f` with second derivatives almost everywhere on `[a, b]`, which is
  insufficient for the trapezoidal bound (`main.tex:2132`) and item (4) (`f(x) = |x - 1/2|` on
  `[0, 1]` has `f'' = 0` a.e. yet fails both in `expQuadNet_ae_twice_diff_counterexample`); item (1)
  (line 2076) writes `C(\R^N, \R)` instead of `C(\R^{N+1}, \R)`; item (4) (lines 2088–2089) omits
  the Taylor remainder term in the lemma statement (present in the proof at line 2193; refuted at
  `f = 10, N = 1, n = 1, q = 3, ε = 1` in `expQuadNet_missing_remainder_counterexample`) and omits
  `max 1 (|\Xi| + \mathrm{trapErr})` when bounding `(|\Xi| + \mathrm{trapErr})^{i-1}` for
  `1 \le i \le n` when `|\Xi| + \mathrm{trapErr} < 1` (line 2179, refuted at
  `f(x) = x^2 / 10, N = 1, n = 2` in `expQuadNet_lt_one_step_counterexample`); item (5)
  (line 2091) states penultimate hidden width `1 + 4n` instead of `N + 1` (`n = 0`) and `24 + 2n`
  (`n ≥ 1`, `dimAt_expQuadNet_hiddenLength`, `expQuadNet_hiddenWidth_one_ne_claim`).
-/

public section

namespace Papers.arxiv_2402_01058

open NeuralNetwork NeuralNetwork.ANN Set Filter MeasureTheory

/-! ### Exponential Taylor Polynomial and Lagrange Remainder -/

/-- Maclaurin coefficients `c_i = (i !)⁻¹` for `Real.exp`. -/
noncomputable def expCoeffs (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i ↦ (i.val.factorial : ℝ)⁻¹

lemma expCoeffs_def (n : ℕ) :
    expCoeffs n = fun i : Fin (n + 1) ↦ (i.val.factorial : ℝ)⁻¹ := by rfl

@[simp, grind =] lemma expCoeffs_apply (n : ℕ) (i : Fin (n + 1)) :
    expCoeffs n i = (i.val.factorial : ℝ)⁻¹ := by rfl

/-- Degree-`n` Maclaurin polynomial `∑_{i=0}^n x^i / i!` for `Real.exp`. -/
noncomputable def expTaylor (n : ℕ) (x : ℝ) : ℝ :=
  polyEvalFin (expCoeffs n) x

lemma expTaylor_def (n : ℕ) (x : ℝ) :
    expTaylor n x = polyEvalFin (expCoeffs n) x := by rfl

lemma expTaylor_apply (n : ℕ) (x : ℝ) :
    expTaylor n x = ∑ i : Fin (n + 1), (i.val.factorial : ℝ)⁻¹ * x ^ i.val := by
  rw [expTaylor_def, polyEvalFin_def]
  simp only [expCoeffs_apply]

@[simp, grind =] lemma expTaylor_zero_eval (n : ℕ) : expTaylor n 0 = 1 := by
  rw [expTaylor_apply, Fin.sum_univ_succ]
  simp

@[simp, grind =] lemma expTaylor_zero_deg (x : ℝ) : expTaylor 0 x = 1 := by
  rw [expTaylor_apply, Fin.sum_univ_one]
  simp

/-- Continuity of `expTaylor n` on `ℝ`. -/
theorem continuous_expTaylor (n : ℕ) : Continuous (fun x ↦ expTaylor n x) := by
  simpa only [expTaylor_def] using continuous_polyEvalFin (expCoeffs n)

private lemma iteratedDeriv_exp_eq (k : ℕ) : iteratedDeriv k Real.exp = Real.exp := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]

/-- `expTaylor n x` coincides with Mathlib's `taylorWithinEval Real.exp n (uIcc 0 x) 0 x`. -/
theorem expTaylor_eq_taylorWithinEval (n : ℕ) (x : ℝ) :
    expTaylor n x = taylorWithinEval Real.exp n (uIcc 0 x) 0 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [expTaylor_zero_eval, taylorWithinEval_self, Real.exp_zero]
  · have h0x : (0 : ℝ) ≠ x := Ne.symm hx
    rw [taylor_within_apply, expTaylor_apply,
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * x ^ k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc h0x)
        Real.contDiff_exp.contDiffAt left_mem_uIcc,
      iteratedDeriv_exp_eq k, Real.exp_zero, sub_zero, smul_eq_mul, mul_one]

/-- Lagrange remainder bound for `expTaylor n x` on `[0, b]`:
`|Real.exp x - expTaylor n x| ≤ Real.exp b * b ^ (n + 1) / ((n + 1).factorial : ℝ)`. -/
theorem abs_exp_sub_expTaylor_le {n : ℕ} {x b : ℝ} (hx0 : 0 ≤ x) (hxb : x ≤ b) :
    |Real.exp x - expTaylor n x| ≤ Real.exp b * b ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [Real.exp_zero, expTaylor_zero_eval, sub_self, abs_zero]
    have hb0 : 0 ≤ b := hx0.trans hxb
    positivity
  · have h0x : (0 : ℝ) ≠ x := hxpos.ne
    have hcont : ContDiffOn ℝ (n + 1) Real.exp (uIcc 0 x) := Real.contDiff_exp.contDiffOn
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv h0x hcont
    rw [uIoo_of_lt hxpos] at hξ
    rw [expTaylor_eq_taylorWithinEval n x, hrem, iteratedDeriv_exp_eq (n + 1), sub_zero]
    have hnn : 0 ≤ Real.exp ξ * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by positivity
    rw [abs_of_nonneg hnn]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact mul_le_mul (Real.exp_le_exp.mpr (hξ.2.le.trans hxb))
      (pow_le_pow_left₀ hxpos.le hxb (n + 1)) (by positivity) (Real.exp_nonneg b)

/-! ### Exponential Network `xpnNet` and `\label{xpn_properties}` -/

private lemma evalScalar_congr {Φ₁ Φ₂ : ANN} (h : Φ₁ = Φ₂) (a : ℝ → ℝ)
    (hin₁ : Φ₁.inDim = 1) (hout₁ : Φ₁.outDim = 1)
    (hin₂ : Φ₂.inDim = 1) (hout₂ : Φ₂.outDim = 1) (x : ℝ) :
    evalScalar Φ₁ a hin₁ hout₁ x = evalScalar Φ₂ a hin₂ hout₂ x := by
  subst h; rfl

/-- Exponential neural network `\mathsf{Xpn}_n^{q,\varepsilon}` approximating `x ↦ exp x`. -/
noncomputable def xpnNet (q ε : ℝ) (n : ℕ) : ANN :=
  pnmNet q ε n (expCoeffs n)

lemma xpnNet_def (q ε : ℝ) (n : ℕ) :
    xpnNet q ε n = pnmNet q ε n (expCoeffs n) := by rfl

@[simp, grind =] lemma inDim_xpnNet (q ε : ℝ) (n : ℕ) : (xpnNet q ε n).inDim = 1 :=
  inDim_pnmNet q ε n (expCoeffs n)

@[simp, grind =] lemma outDim_xpnNet (q ε : ℝ) (n : ℕ) : (xpnNet q ε n).outDim = 1 :=
  outDim_pnmNet q ε n (expCoeffs n)

/-- Exact depth of `xpnNet q ε n`: equals `(pwrNet q ε n).length`. -/
@[simp, grind =] theorem length_xpnNet (q ε : ℝ) (n : ℕ) :
    (xpnNet q ε n).length = (pwrNet q ε n).length :=
  length_pnmNet q ε n (expCoeffs n)

/-- Exact scalar ReLU evaluation of `xpnNet q ε n`. -/
@[simp, grind =] theorem evalScalar_xpnNet (q ε : ℝ) (n : ℕ) (x : ℝ) :
    evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) x =
      ∑ i : Fin (n + 1), (i.val.factorial : ℝ)⁻¹ *
        evalScalar (pwrNet q ε i.val) relu
          (inDim_pwrNet q ε i.val) (outDim_pwrNet q ε i.val) x := by
  rw [evalScalar_congr (xpnNet_def q ε n) relu _ _
      (inDim_pnmNet q ε n (expCoeffs n)) (outDim_pnmNet q ε n (expCoeffs n)) x,
    evalScalar_pnmNet]
  simp only [expCoeffs_apply]

/-- Item (1) of `\label{xpn_properties}`: continuity of `evalScalar (xpnNet q ε n) relu` on `ℝ`. -/
theorem continuous_evalScalar_xpnNet (q ε : ℝ) (n : ℕ) :
    Continuous (evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n)) :=
  continuous_evalScalar (xpnNet q ε n) continuous_relu
    (inDim_xpnNet q ε n) (outDim_xpnNet q ε n)

/-- Item (2) of `\label{xpn_properties}` (all `0 < ε`): depth upper bound for `xpnNet q ε n`. -/
theorem length_xpnNet_le_max {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) (n : ℕ) :
    ((xpnNet q ε n).length : ℝ) ≤
      if n = 0 then 1
      else (n : ℝ) * ((q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q) - 1) + 1 :=
  length_pnmNet_le_max hε hq n (expCoeffs n)

/-- Item (2) of `\label{xpn_properties}` (`0 < ε ≤ 1`): depth upper bound for `xpnNet q ε n`. -/
theorem length_xpnNet_le {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 < q) (n : ℕ) :
    ((xpnNet q ε n).length : ℝ) ≤
      if n = 0 then 1
      else (n : ℝ) * ((q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q) - 1) + 1 :=
  length_pnmNet_le hε hε1 hq n (expCoeffs n)

/-- Item (3) of `\label{xpn_properties}` (`n = 0`): exact parameter count of `xpnNet q ε 0`
is `2`. -/
@[simp, grind =] theorem paramCount_xpnNet_zero (q ε : ℝ) :
    (xpnNet q ε 0).paramCount = 2 :=
  paramCount_pnmNet_zero q ε (expCoeffs 0)

/-- Item (3) of `\label{xpn_properties}` (all `0 < ε`, `1 ≤ n`): parameter count upper bound. -/
theorem paramCount_xpnNet_le_max {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q) {n : ℕ} (hn : 1 ≤ n) :
    ((xpnNet q ε n).paramCount : ℝ) ≤
      ((n : ℝ) + 1) *
        ((4 : ℝ) ^ ((n : ℝ) + 3 / 2) +
          (((4 : ℝ) ^ (n + 1) - 1) / 3) *
            ((360 * q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q + 1) + 372)) :=
  paramCount_pnmNet_le_max hε hq hn (expCoeffs n)

/-- Item (3) of `\label{xpn_properties}` (`0 < ε ≤ 1`, `1 ≤ n`): parameter count upper bound. -/
theorem paramCount_xpnNet_le {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 < q)
    {n : ℕ} (hn : 1 ≤ n) :
    ((xpnNet q ε n).paramCount : ℝ) ≤
      ((n : ℝ) + 1) *
        ((4 : ℝ) ^ ((n : ℝ) + 3 / 2) +
          (((4 : ℝ) ^ (n + 1) - 1) / 3) *
            ((360 * q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q + 1) + 372)) :=
  paramCount_pnmNet_le hε hε1 hq hn (expCoeffs n)

/-- Item (5) of `\label{xpn_properties}` for `n ≥ 1`: first hidden-layer width
`(xpnNet q ε n).dimAt 1 = n ^ 2 + 23 * n + 2`. -/
theorem dimAt_xpnNet_one_of_pos (q ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (xpnNet q ε n).dimAt 1 = n ^ 2 + 23 * n + 2 :=
  dimAt_pnmNet_one_of_pos q ε hn (expCoeffs n)

/-- Piecewise formula for `(xpnNet q ε n).dimAt 1`. -/
theorem dimAt_xpnNet_one (q ε : ℝ) (n : ℕ) :
    (xpnNet q ε n).dimAt 1 = if n = 0 then 1 else n ^ 2 + 23 * n + 2 :=
  dimAt_pnmNet_one q ε n (expCoeffs n)

/-- Counterexample showing `(xpnNet q ε 0).dimAt 1 = 1 ≠ 2 + 23 * 0 + 0 ^ 2`. -/
theorem dimAt_xpnNet_one_zero_ne_claim (q ε : ℝ) :
    (xpnNet q ε 0).dimAt 1 = 1 ∧ (xpnNet q ε 0).dimAt 1 ≠ 2 + 23 * 0 + 0 ^ 2 :=
  dimAt_pnmNet_one_zero_ne_claim q ε (expCoeffs 0)

/-- Item (6) of `\label{xpn_properties}`: exact penultimate hidden-layer width of `xpnNet q ε n`
(`1` for `n = 0`, `24 + 2 * n` for `n ≥ 1`). -/
theorem dimAt_xpnNet_hiddenLength (q ε : ℝ) (n : ℕ) :
    (xpnNet q ε n).dimAt (xpnNet q ε n).hiddenLength =
      if n = 0 then 1 else 24 + 2 * n :=
  dimAt_pnmNet_hiddenLength q ε n (expCoeffs n)

/-- Item (6) of `\label{xpn_properties}`: penultimate hidden-layer width upper bound
`(xpnNet q ε n).dimAt (xpnNet q ε n).hiddenLength ≤ 24 + 2 * n` for all `n : ℕ`. -/
theorem dimAt_xpnNet_hiddenLength_le (q ε : ℝ) (n : ℕ) :
    (xpnNet q ε n).dimAt (xpnNet q ε n).hiddenLength ≤ 24 + 2 * n := by
  rw [dimAt_xpnNet_hiddenLength]
  split_ifs <;> omega

/-- Maximum hidden width of `xpnNet q ε n` is at most `n ^ 2 + 23 * n + 2`. -/
theorem maxHiddenWidth_xpnNet_le (q ε : ℝ) (n : ℕ) :
    (xpnNet q ε n).maxHiddenWidth ≤ n ^ 2 + 23 * n + 2 :=
  maxHiddenWidth_pnmNet_le q ε n (expCoeffs n)

/-- Repaired Item (4) of `\label{xpn_properties}` (`0 < ε`, `2 < q`): polynomial approximation
error of `xpnNet q ε n` relative to `expTaylor n x`. -/
theorem abs_expTaylor_sub_evalScalar_xpnNet_le {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q)
    (n : ℕ) (x : ℝ) :
    |expTaylor n x -
        evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) x| ≤
      ∑ i ∈ Finset.Icc 1 n,
        (i.factorial : ℝ)⁻¹ *
          (|x * (x ^ (i - 1) -
            evalScalar (pwrNet q ε (i - 1)) relu
              (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) x)| +
            ε * (1 + |x| ^ q + (pwrBoundSeq ε x (i - 1)) ^ q)) := by
  have h := abs_polyEvalFin_sub_evalScalar_pnmNet_le hε hq n (expCoeffs n) x
  refine h.trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [Finset.mem_Icc] at hi
  rw [dite_eq_left_of_eq_true (eq_true hi.2), expCoeffs_apply,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]

/-- Repaired Item (4) of `\label{xpn_properties}` for `0 < ε ≤ 1`. -/
theorem abs_expTaylor_sub_evalScalar_xpnNet_le_of_le_one {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 2 < q) (n : ℕ) (x : ℝ) :
    |expTaylor n x -
        evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) x| ≤
      ∑ i ∈ Finset.Icc 1 n,
        (i.factorial : ℝ)⁻¹ *
          (|x * (x ^ (i - 1) -
            evalScalar (pwrNet q ε (i - 1)) relu
              (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) x)| +
            ε + |x| ^ q + (pwrBoundSeq ε x (i - 1)) ^ q) := by
  have h := abs_polyEvalFin_sub_evalScalar_pnmNet_le_of_le_one hε hε1 hq n (expCoeffs n) x
  refine h.trans_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [Finset.mem_Icc] at hi
  rw [dite_eq_left_of_eq_true (eq_true hi.2), expCoeffs_apply,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]

/-- For fixed `q > 2`, `n`, and `x`, `|expTaylor n x - evalScalar (xpnNet q ε n) relu _ _ x|` is
`O(ε)` as `ε → 0⁺`. -/
theorem isBigO_xpnNet_sub_expTaylor {q : ℝ} (hq : 2 < q) (n : ℕ) (x : ℝ) :
    (fun ε ↦ |expTaylor n x -
      evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) x|) =O[
        nhdsWithin 0 (Ioi 0)] id :=
  isBigO_pnmNet_sub_polyEvalFin hq n (expCoeffs n) x

/-- Counterexample refuting `O(ε ^ (2 * q * (n - 1)))` in `\label{xpn_properties}` item (4) at
`q = 3`, `n = 2`, and `x = 1 / 3` (where the error is `(1 / 45) * ε` for `ε = 10 * 4⁻¹ ^ m`). -/
theorem not_isBigO_xpnNet_two_sub_expTaylor :
    ¬ ((fun ε ↦ |expTaylor 2 (1 / 3) -
          evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) (1 / 3)|) =O[
            nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ (2 * (3 : ℝ) * ((2 : ℝ) - 1)))) := by
  refine not_isBigO_rpow_of_linear_seq (c := 1 / 45) (by norm_num) (by norm_num) fun m hm ↦ ?_
  have heq : expTaylor 2 (1 / 3) -
      evalScalar (xpnNet 3 (10 * (4⁻¹ : ℝ) ^ m) 2) relu
        (inDim_xpnNet 3 _ 2) (outDim_xpnNet 3 _ 2) (1 / 3) =
      (1 / 45 : ℝ) * (10 * (4⁻¹ : ℝ) ^ m) := by
    rw [expTaylor_apply, evalScalar_xpnNet, ← Finset.sum_sub_distrib, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
      evalScalar_pwrNet_zero, evalScalar_pwrNet_one_one_third hm,
      evalScalar_pwrNet_two_one_third hm]
    ring
  rw [abs_abs, heq, abs_of_nonneg (by positivity)]

/-- Repaired exponential accuracy lemma (lines 1897–1923, `0 < ε`, `2 < q`, `0 ≤ x ≤ b`). -/
theorem abs_exp_sub_evalScalar_xpnNet_le {q ε x b : ℝ} (hε : 0 < ε) (hq : 2 < q)
    (hx0 : 0 ≤ x) (hxb : x ≤ b) (n : ℕ) :
    |Real.exp x -
        evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) x| ≤
      ∑ i ∈ Finset.Icc 1 n,
        (i.factorial : ℝ)⁻¹ *
          (|x * (x ^ (i - 1) -
            evalScalar (pwrNet q ε (i - 1)) relu
              (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) x)| +
            ε * (1 + |x| ^ q + (pwrBoundSeq ε x (i - 1)) ^ q)) +
        Real.exp b * b ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  calc |Real.exp x -
          evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) x|
      = |(Real.exp x - expTaylor n x) +
          (expTaylor n x -
            evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) x)| := by
        ring_nf
    _ ≤ |Real.exp x - expTaylor n x| +
          |expTaylor n x -
            evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) x| :=
        abs_add_le _ _
    _ ≤ Real.exp b * b ^ (n + 1) / ((n + 1).factorial : ℝ) +
          ∑ i ∈ Finset.Icc 1 n,
            (i.factorial : ℝ)⁻¹ *
              (|x * (x ^ (i - 1) -
                evalScalar (pwrNet q ε (i - 1)) relu
                  (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) x)| +
                ε * (1 + |x| ^ q + (pwrBoundSeq ε x (i - 1)) ^ q)) :=
        add_le_add (abs_exp_sub_expTaylor_le hx0 hxb)
          (abs_expTaylor_sub_evalScalar_xpnNet_le hε hq n x)
    _ = _ := add_comm _ _

/-- Repaired exponential accuracy lemma for `0 < ε ≤ 1` (`2 < q`, `0 ≤ x ≤ b`). -/
theorem abs_exp_sub_evalScalar_xpnNet_le_of_le_one {q ε x b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 2 < q) (hx0 : 0 ≤ x) (hxb : x ≤ b) (n : ℕ) :
    |Real.exp x -
        evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) x| ≤
      ∑ i ∈ Finset.Icc 1 n,
        (i.factorial : ℝ)⁻¹ *
          (|x * (x ^ (i - 1) -
            evalScalar (pwrNet q ε (i - 1)) relu
              (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) x)| +
            ε + |x| ^ q + (pwrBoundSeq ε x (i - 1)) ^ q) +
        Real.exp b * b ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  calc |Real.exp x -
          evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) x|
      = |(Real.exp x - expTaylor n x) +
          (expTaylor n x -
            evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) x)| := by
        ring_nf
    _ ≤ |Real.exp x - expTaylor n x| +
          |expTaylor n x -
            evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) x| :=
        abs_add_le _ _
    _ ≤ Real.exp b * b ^ (n + 1) / ((n + 1).factorial : ℝ) +
          ∑ i ∈ Finset.Icc 1 n,
            (i.factorial : ℝ)⁻¹ *
              (|x * (x ^ (i - 1) -
                evalScalar (pwrNet q ε (i - 1)) relu
                  (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) x)| +
                ε + |x| ^ q + (pwrBoundSeq ε x (i - 1)) ^ q) :=
        add_le_add (abs_exp_sub_expTaylor_le hx0 hxb)
          (abs_expTaylor_sub_evalScalar_xpnNet_le_of_le_one hε hε1 hq n x)
    _ = _ := add_comm _ _

/-- Counterexample refuting line 1921 (`|exp 1 - evalScalar (xpnNet 3 ε 2) ... 1| =O(ε ^ 6)`):
since `exp 1 > 5 / 2 = expTaylor 2 1` while `evalScalar (xpnNet 3 ε 2) ... 1 → expTaylor 2 1`,
the error stays bounded below by `(exp 1 - 5 / 2) / 2 > 0` for small `ε > 0`. -/
theorem not_isBigO_xpnNet_sub_exp :
    ¬ ((fun ε ↦ |Real.exp 1 -
          evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) 1|) =O[
            nhdsWithin 0 (Ioi 0)] (fun ε ↦ ε ^ (2 * (3 : ℝ) * ((2 : ℝ) - 1)))) := by
  intro hO
  have htay : expTaylor 2 1 = 5 / 2 := by
    rw [expTaylor_apply, Fin.sum_univ_three]
    norm_num
  have hc : 0 < Real.exp 1 - expTaylor 2 1 := by
    rw [htay]
    linarith [Real.exp_one_gt_d9]
  obtain ⟨B, hB0, hB⟩ :=
    exists_const_abs_polyEvalFin_sub_evalScalar_pnmNet_le (by norm_num : (2 : ℝ) < 3) 2
      (expCoeffs 2) 1
  obtain ⟨C, hC⟩ := hO.bound
  change {ε | ‖|_ - _|‖ ≤ C * ‖ε ^ (2 * (3 : ℝ) * ((2 : ℝ) - 1))‖} ∈
    nhdsWithin 0 (Ioi 0) at hC
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hC
  let c : ℝ := Real.exp 1 - expTaylor 2 1
  let C' : ℝ := max C 0
  let K : ℝ := B + C' + 1
  have hK : 0 < K := by dsimp only [K, C']; linarith [le_max_right C 0]
  let ε : ℝ := min (min (1 / 2) (δ / 2)) (c / (2 * K))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact lt_min (lt_min (by norm_num) (half_pos hδ)) (div_pos hc (by linarith))
  have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num))
  have hε_ltδ : ε < δ :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))
  have h1 : |expTaylor 2 1 -
      evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) 1| ≤ B * ε :=
    hB ε ⟨hε_pos, hε_le1⟩
  have h2 := hsub ⟨by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hε_pos]
    exact hε_ltδ, hε_pos⟩
  rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hε_pos _)] at h2
  have hrpow : ε ^ (2 * (3 : ℝ) * ((2 : ℝ) - 1)) ≤ ε := by
    have heq : (2 : ℝ) * (3 : ℝ) * ((2 : ℝ) - 1) = ((6 : ℕ) : ℝ) := by norm_num
    rw [heq, Real.rpow_natCast]
    simpa only [pow_one] using pow_le_pow_of_le_one hε_pos.le hε_le1 (by decide : 1 ≤ 6)
  have h2' : |Real.exp 1 -
      evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) 1| ≤ C' * ε := by
    have hC1 : C * ε ^ (2 * (3 : ℝ) * ((2 : ℝ) - 1)) ≤
        C' * ε ^ (2 * (3 : ℝ) * ((2 : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hε_pos.le _)
    have hC2 : C' * ε ^ (2 * (3 : ℝ) * ((2 : ℝ) - 1)) ≤ C' * ε :=
      mul_le_mul_of_nonneg_left hrpow (le_max_right C 0)
    exact h2.trans (hC1.trans hC2)
  have htri : c ≤ (B + C') * ε := by
    have hsub_eq : c =
        (Real.exp 1 -
          evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) 1) +
        (evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) 1 -
          expTaylor 2 1) := by
      dsimp only [c]; ring
    have habs_le : c ≤
        |Real.exp 1 -
          evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) 1| +
        |expTaylor 2 1 -
          evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) 1| := by
      calc c ≤ |c| := le_abs_self c
        _ = |(Real.exp 1 -
                evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) 1) +
              (evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) 1 -
                expTaylor 2 1)| := by rw [← hsub_eq]
        _ ≤ |Real.exp 1 -
                evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) 1| +
              |evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) 1 -
                expTaylor 2 1| := abs_add_le _ _
        _ = |Real.exp 1 -
                evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) 1| +
              |expTaylor 2 1 -
                evalScalar (xpnNet 3 ε 2) relu (inDim_xpnNet 3 ε 2) (outDim_xpnNet 3 ε 2) 1| := by
          congr 1; rw [abs_sub_comm]
    linarith
  have hKε : (B + C') * ε ≤ c / 2 := by
    have hBC : (B + C') * ε ≤ K * ε :=
      mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hε_pos.le
    have hεc : K * ε ≤ K * (c / (2 * K)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
    have hcancel : K * (c / (2 * K)) = c / 2 := by
      have hK0 : K ≠ 0 := hK.ne'
      field_simp
    linarith
  change 0 < c at hc
  linarith

/-! ### Exponential Quadrature Network `expQuadNet` -/

/-- Exponential quadrature neural network `\mathsf{E}_n^{N,h,q,\varepsilon} =
\mathsf{Xpn}_n^{q,\varepsilon} \bullet \mathsf{Etr}^{N,h}`. -/
noncomputable def expQuadNet (N : ℕ) (h q ε : ℝ) (n : ℕ) : ANN :=
  (xpnNet q ε n).comp (etrNet N h) (by rw [inDim_xpnNet, outDim_etrNet])

lemma expQuadNet_def (N : ℕ) (h q ε : ℝ) (n : ℕ) :
    expQuadNet N h q ε n =
      (xpnNet q ε n).comp (etrNet N h) (by rw [inDim_xpnNet, outDim_etrNet]) := by rfl

@[simp, grind =] lemma inDim_expQuadNet (N : ℕ) (h q ε : ℝ) (n : ℕ) :
    (expQuadNet N h q ε n).inDim = N + 1 := by
  rw [expQuadNet_def, inDim_comp, inDim_etrNet]

@[simp, grind =] lemma outDim_expQuadNet (N : ℕ) (h q ε : ℝ) (n : ℕ) :
    (expQuadNet N h q ε n).outDim = 1 := by
  rw [expQuadNet_def, outDim_comp, outDim_xpnNet]

/-- Exact depth of `expQuadNet N h q ε n`: equals `(xpnNet q ε n).length`. -/
@[simp, grind =] theorem length_expQuadNet (N : ℕ) (h q ε : ℝ) (n : ℕ) :
    (expQuadNet N h q ε n).length = (xpnNet q ε n).length := by
  rw [expQuadNet_def, length_comp, length_xpnNet, length_etrNet]
  have := (pwrNet q ε n).one_le_length
  omega

/-- Exact realization of `expQuadNet N h q ε n` under any activation `a : ℝ → ℝ`. -/
theorem realizeAt_expQuadNet (N : ℕ) (h q ε : ℝ) (n : ℕ)
    (a : ℝ → ℝ) (x : Fin (N + 1) → ℝ) :
    (expQuadNet N h q ε n).realizeAt a
        (inDim_expQuadNet N h q ε n) (outDim_expQuadNet N h q ε n) x 0 =
      evalScalar (xpnNet q ε n) a (inDim_xpnNet q ε n) (outDim_xpnNet q ε n)
        ((etrNet N h).realizeAt a (inDim_etrNet N h) (outDim_etrNet N h) x 0) := by
  rw [evalScalar_apply]
  change ((xpnNet q ε n).comp (etrNet N h) _).realizeAt a
      (by rw [inDim_comp, inDim_etrNet]) (by rw [outDim_comp, outDim_xpnNet]) x 0 = _
  rw [realizeAt_comp (xpnNet q ε n) (etrNet N h) _ a
    (inDim_etrNet N h) (outDim_etrNet N h) (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) x]
  congr 2
  ext i
  fin_cases i
  rfl

/-- Bridge evaluating `expQuadNet N (trapezoidalStep a b N) q ε n` on uniform grid samples of `f`
in terms of `intervalIntegral.compositeTrapezoidal f a b N`. -/
theorem realizeAt_expQuadNet_trapezoidal (f : ℝ → ℝ) (a b : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (q ε : ℝ) (n : ℕ) (act : ℝ → ℝ) :
    (expQuadNet N (intervalIntegral.trapezoidalStep a b N) q ε n).realizeAt act
        (inDim_expQuadNet N _ q ε n) (outDim_expQuadNet N _ q ε n)
        (fun j : Fin (N + 1) ↦ f (intervalIntegral.trapezoidalNode a b N j.val)) 0 =
      evalScalar (xpnNet q ε n) act (inDim_xpnNet q ε n) (outDim_xpnNet q ε n)
        (intervalIntegral.compositeTrapezoidal f a b N) := by
  rw [realizeAt_expQuadNet, eval_etrNet_eq_compositeTrapezoidal f a b hN act]

/-- Item (1) of `\label{mathsfE}`: continuity of `(expQuadNet N h q ε n).realizeAt relu` on
`Fin (N + 1) → ℝ`. -/
theorem continuous_realizeAt_expQuadNet (N : ℕ) (h q ε : ℝ) (n : ℕ) :
    Continuous ((expQuadNet N h q ε n).realizeAt relu
      (inDim_expQuadNet N h q ε n) (outDim_expQuadNet N h q ε n)) :=
  (expQuadNet N h q ε n).continuous_realizeAt continuous_relu _ _

/-- Item (2) of `\label{mathsfE}` (all `0 < ε`): depth upper bound for `expQuadNet N h q ε n`. -/
theorem length_expQuadNet_le_max (N : ℕ) (h : ℝ) {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q)
    (n : ℕ) :
    ((expQuadNet N h q ε n).length : ℝ) ≤
      if n = 0 then 1
      else (n : ℝ) * ((q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q) - 1) + 1 := by
  rw [length_expQuadNet]
  exact length_xpnNet_le_max hε hq n

/-- Item (2) of `\label{mathsfE}` (`0 < ε ≤ 1`): depth upper bound for `expQuadNet N h q ε n`. -/
theorem length_expQuadNet_le (N : ℕ) (h : ℝ) {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 2 < q) (n : ℕ) :
    ((expQuadNet N h q ε n).length : ℝ) ≤
      if n = 0 then 1
      else (n : ℝ) * ((q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q) - 1) + 1 := by
  rw [length_expQuadNet]
  exact length_xpnNet_le hε hε1 hq n

/-- Item (3) of `\label{mathsfE}` (`n = 0`): exact parameter count of `expQuadNet N h q ε 0` is
`N + 2`. -/
@[simp, grind =] theorem paramCount_expQuadNet_zero (N : ℕ) (h q ε : ℝ) :
    (expQuadNet N h q ε 0).paramCount = N + 2 := by
  have hlen : (expQuadNet N h q ε 0).length = 1 := by
    rw [length_expQuadNet, length_xpnNet, length_pwrNet_zero]
  have hdim1 : (expQuadNet N h q ε 0).dimAt 1 = 1 := by
    calc (expQuadNet N h q ε 0).dimAt 1
        = (expQuadNet N h q ε 0).dimAt (expQuadNet N h q ε 0).length := by rw [hlen]
      _ = (expQuadNet N h q ε 0).outDim := dimAt_length _
      _ = 1 := outDim_expQuadNet _ _ _ _ _
  rw [paramCount_eq_sum_dimAt, hlen, Finset.sum_range_one, dimAt_zero,
    inDim_expQuadNet, hdim1]
  ring

/-- Item (3) of `\label{mathsfE}` (all `0 < ε`, `1 ≤ n`): parameter count upper bound. -/
theorem paramCount_expQuadNet_le_max (N : ℕ) (h : ℝ) {q ε : ℝ} (hε : 0 < ε) (hq : 2 < q)
    {n : ℕ} (hn : 1 ≤ n) :
    ((expQuadNet N h q ε n).paramCount : ℝ) ≤
      ((1 / 2 : ℝ) * (N : ℝ) + 1) * ((n : ℝ) + 1) *
        ((4 : ℝ) ^ ((n : ℝ) + 3 / 2) +
          (((4 : ℝ) ^ (n + 1) - 1) / 3) *
            ((360 * q / (q - 2)) * (max 0 (Real.logb 2 (ε⁻¹)) + q + 1) + 372)) := by
  have h1 := paramCount_comp_matrixANN_one_le (xpnNet q ε n) (inDim_xpnNet q ε n)
    (Nat.succ_pos N) (etrWeight N h)
  have h2 := paramCount_xpnNet_le_max hε hq hn
  have hcoeff : (((N + 1 : ℕ) : ℝ) + 1) / 2 = (1 / 2 : ℝ) * (N : ℝ) + 1 := by
    push_cast
    ring
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) + 1 := by positivity
  change (((xpnNet q ε n).comp (matrixANN (etrWeight N h)) _).paramCount : ℝ) ≤ _
  rw [hcoeff] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hnn).trans_eq (by ring))

/-- Item (3) of `\label{mathsfE}` (`0 < ε ≤ 1`, `1 ≤ n`): parameter count upper bound. -/
theorem paramCount_expQuadNet_le (N : ℕ) (h : ℝ) {q ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : 2 < q) {n : ℕ} (hn : 1 ≤ n) :
    ((expQuadNet N h q ε n).paramCount : ℝ) ≤
      ((1 / 2 : ℝ) * (N : ℝ) + 1) * ((n : ℝ) + 1) *
        ((4 : ℝ) ^ ((n : ℝ) + 3 / 2) +
          (((4 : ℝ) ^ (n + 1) - 1) / 3) *
            ((360 * q / (q - 2)) * (Real.logb 2 (ε⁻¹) + q + 1) + 372)) := by
  have h0 := paramCount_expQuadNet_le_max N h hε hq hn
  rwa [max_eq_right (Real.logb_nonneg (by norm_num) ((one_le_inv₀ hε).mpr hε1))] at h0

/-- Item (5) of `\label{mathsfE}`: exact penultimate hidden-layer width of `expQuadNet N h q ε n`
(`N + 1` for `n = 0`, `24 + 2 * n` for `n ≥ 1`). -/
theorem dimAt_expQuadNet_hiddenLength (N : ℕ) (h q ε : ℝ) (n : ℕ) :
    (expQuadNet N h q ε n).dimAt (expQuadNet N h q ε n).hiddenLength =
      if n = 0 then N + 1 else 24 + 2 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ite_eq_left rfl, hiddenLength_def, length_expQuadNet, length_xpnNet,
      length_pwrNet_zero, Nat.sub_self, dimAt_zero, inDim_expQuadNet]
  · have h2L : 2 ≤ (xpnNet q ε n).length := by
      rw [length_xpnNet]
      exact two_le_length_pwrNet hn
    have hhid : (expQuadNet N h q ε n).hiddenLength = (xpnNet q ε n).hiddenLength := by
      rw [expQuadNet_def, hiddenLength_comp, hiddenLength_def (etrNet N h), length_etrNet,
        Nat.sub_self, add_zero]
    have hle : (etrNet N h).length ≤ (xpnNet q ε n).hiddenLength := by
      rw [length_etrNet, hiddenLength_def]
      omega
    rw [ite_eq_right (by omega), hhid, expQuadNet_def,
      dimAt_comp_of_le (xpnNet q ε n) (etrNet N h) _ hle, length_etrNet,
      show (xpnNet q ε n).hiddenLength + 1 - 1 = (xpnNet q ε n).hiddenLength by omega]
    have hx := dimAt_xpnNet_hiddenLength q ε n
    rwa [ite_eq_right (by omega)] at hx

/-- Counterexample showing `(expQuadNet N h q ε 1).dimAt (expQuadNet N h q ε 1).hiddenLength =
26 ≠ 1 + 4 * 1`. -/
theorem expQuadNet_hiddenWidth_one_ne_claim (N : ℕ) (h q ε : ℝ) :
    (expQuadNet N h q ε 1).dimAt (expQuadNet N h q ε 1).hiddenLength = 26 ∧
      (expQuadNet N h q ε 1).dimAt (expQuadNet N h q ε 1).hiddenLength ≠ 1 + 4 * 1 := by
  rw [dimAt_expQuadNet_hiddenLength]
  simp

private lemma abs_pow_sub_pow_le {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    ∀ k : ℕ, |x ^ k - y ^ k| ≤ |x - y| * (k : ℝ) * R ^ (k - 1)
  | 0 => by simp
  | m + 1 => by
    have hR : 0 ≤ R := (abs_nonneg x).trans hx
    have hsplit : x ^ (m + 1) - y ^ (m + 1) =
        (x - y) * x ^ m + y * (x ^ m - y ^ m) := by ring
    have h1 : |x - y| * |x| ^ m ≤ |x - y| * R ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx m) (abs_nonneg _)
    have h2 : |y| * |x ^ m - y ^ m| ≤ |x - y| * (m : ℝ) * R ^ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have ih := abs_pow_sub_pow_le hx hy m
        have hm1 : R * R ^ (m - 1) = R ^ m := by
          conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        calc |y| * |x ^ m - y ^ m|
            ≤ R * (|x - y| * (m : ℝ) * R ^ (m - 1)) :=
              mul_le_mul hy ih (abs_nonneg _) hR
          _ = |x - y| * (m : ℝ) * (R * R ^ (m - 1)) := by ring
          _ = |x - y| * (m : ℝ) * R ^ m := by rw [hm1]
    calc |x ^ (m + 1) - y ^ (m + 1)|
        = |(x - y) * x ^ m + y * (x ^ m - y ^ m)| := by rw [hsplit]
      _ ≤ |(x - y) * x ^ m| + |y * (x ^ m - y ^ m)| := abs_add_le _ _
      _ = |x - y| * |x| ^ m + |y| * |x ^ m - y ^ m| := by rw [abs_mul, abs_mul, abs_pow]
      _ ≤ |x - y| * R ^ m + |x - y| * (m : ℝ) * R ^ m := add_le_add h1 h2
      _ = |x - y| * ((m + 1 : ℕ) : ℝ) * R ^ ((m + 1) - 1) := by
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring

private lemma abs_expTaylor_sub_expTaylor_le {I Ξ E : ℝ} (hE : 0 ≤ E) (hIΞ : |I - Ξ| ≤ E)
    (n : ℕ) :
    |expTaylor n I - expTaylor n Ξ| ≤
      E * (n : ℝ) ^ 2 * (max 1 (|Ξ| + E)) ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · set R := max 1 (|Ξ| + E)
    have hR1 : 1 ≤ R := le_max_left 1 (|Ξ| + E)
    have hΞR : |Ξ| ≤ R := (le_add_of_nonneg_right hE).trans (le_max_right 1 (|Ξ| + E))
    have hIR : |I| ≤ R := by
      have htri : |I| ≤ |I - Ξ| + |Ξ| := by
        simpa [sub_add_cancel] using abs_add_le (I - Ξ) Ξ
      linarith [le_max_right 1 (|Ξ| + E)]
    have hsum_eq : expTaylor n I - expTaylor n Ξ =
        ∑ i : Fin n,
          ((i.val + 1).factorial : ℝ)⁻¹ * (I ^ (i.val + 1) - Ξ ^ (i.val + 1)) := by
      rw [expTaylor_apply, expTaylor_apply, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul,
        sub_self, zero_add, Fin.val_succ, mul_sub]
    rw [hsum_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        |((i.val + 1).factorial : ℝ)⁻¹ * (I ^ (i.val + 1) - Ξ ^ (i.val + 1))| ≤
          E * (n : ℝ) * R ^ (n - 1) := by
      intro i _
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have hinv : ((i.val + 1).factorial : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.factorial_pos _))
      have hpow := abs_pow_sub_pow_le hIR hΞR (i.val + 1)
      rw [Nat.add_sub_cancel] at hpow
      have hcast : ((i.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      have hRpow : R ^ i.val ≤ R ^ (n - 1) := pow_le_pow_right₀ hR1 (by omega)
      have h1 : |I ^ (i.val + 1) - Ξ ^ (i.val + 1)| ≤ E * (n : ℝ) * R ^ (n - 1) := by
        calc |I ^ (i.val + 1) - Ξ ^ (i.val + 1)|
            ≤ |I - Ξ| * ((i.val + 1 : ℕ) : ℝ) * R ^ i.val := hpow
          _ ≤ E * (n : ℝ) * R ^ i.val :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hIΞ hcast (Nat.cast_nonneg _) hE) (pow_nonneg (zero_le_one.trans hR1) _)
          _ ≤ E * (n : ℝ) * R ^ (n - 1) :=
              mul_le_mul_of_nonneg_left hRpow (mul_nonneg hE (Nat.cast_nonneg n))
      calc ((i.val + 1).factorial : ℝ)⁻¹ * |I ^ (i.val + 1) - Ξ ^ (i.val + 1)|
          ≤ 1 * (E * (n : ℝ) * R ^ (n - 1)) :=
            mul_le_mul hinv h1 (abs_nonneg _) zero_le_one
        _ = E * (n : ℝ) * R ^ (n - 1) := one_mul _
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf
    exact le_rfl

/-- Repaired Item (4) of `\label{mathsfE}` (`0 < ε`, `2 < q`): everywhere twice-differentiable
approximation error bound for `expQuadNet` applied to `∫ x in a..b, f x`. -/
theorem abs_exp_integral_sub_realizeAt_expQuadNet_le
    {f f' f'' : ℝ → ℝ} {a b M q ε : ℝ} {N : ℕ} (n : ℕ)
    (hab : a ≤ b) (hN : 1 ≤ N)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b)
    (hM : ∀ x ∈ Icc a b, |f'' x| ≤ M)
    (hInt0 : 0 ≤ ∫ x in a..b, f x)
    (hε : 0 < ε) (hq : 2 < q) :
    let I := ∫ x in a..b, f x
    let Ξ := intervalIntegral.compositeTrapezoidal f a b N
    let trapErr := (b - a) ^ 3 / (12 * (N : ℝ) ^ 2) * M
    |Real.exp I -
        (expQuadNet N (intervalIntegral.trapezoidalStep a b N) q ε n).realizeAt relu
          (inDim_expQuadNet N _ q ε n) (outDim_expQuadNet N _ q ε n)
          (fun j : Fin (N + 1) ↦ f (intervalIntegral.trapezoidalNode a b N j.val)) 0| ≤
      trapErr * (n : ℝ) ^ 2 * (max 1 (|Ξ| + trapErr)) ^ (n - 1) +
        ∑ i ∈ Finset.Icc 1 n,
          (i.factorial : ℝ)⁻¹ *
            (|Ξ * (Ξ ^ (i - 1) -
              evalScalar (pwrNet q ε (i - 1)) relu
                (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) Ξ)| +
              ε * (1 + |Ξ| ^ q + (pwrBoundSeq ε Ξ (i - 1)) ^ q)) +
        Real.exp I * I ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  intro I Ξ trapErr
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM a (left_mem_Icc.mpr hab))
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have htrap0 : 0 ≤ trapErr := by dsimp only [trapErr]; positivity
  have htrap : |I - Ξ| ≤ trapErr := by
    have h0 := intervalIntegral.abs_integral_sub_compositeTrapezoidal_le hab
      hN hf hf' hf'' hM
    refine h0.trans_eq ?_
    dsimp only [trapErr]
    ring
  rw [realizeAt_expQuadNet_trapezoidal f a b hN q ε n relu]
  have h1 := abs_exp_sub_expTaylor_le (n := n) (b := I) hInt0 le_rfl
  have h2 := abs_expTaylor_sub_expTaylor_le htrap0 htrap n
  have h3 := abs_expTaylor_sub_evalScalar_xpnNet_le hε hq n Ξ
  have htri : |Real.exp I -
      evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) Ξ| ≤
      |Real.exp I - expTaylor n I| + |expTaylor n I - expTaylor n Ξ| +
      |expTaylor n Ξ -
        evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) Ξ| := by
    have hsplit : Real.exp I -
        evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) Ξ =
        (Real.exp I - expTaylor n I) + (expTaylor n I - expTaylor n Ξ) +
        (expTaylor n Ξ -
          evalScalar (xpnNet q ε n) relu (inDim_xpnNet q ε n) (outDim_xpnNet q ε n) Ξ) := by
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Repaired Item (4) of `\label{mathsfE}` for `0 < ε ≤ 1`. -/
theorem abs_exp_integral_sub_realizeAt_expQuadNet_le_of_le_one
    {f f' f'' : ℝ → ℝ} {a b M q ε : ℝ} {N : ℕ} (n : ℕ)
    (hab : a ≤ b) (hN : 1 ≤ N)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : IntervalIntegrable f'' volume a b)
    (hM : ∀ x ∈ Icc a b, |f'' x| ≤ M)
    (hInt0 : 0 ≤ ∫ x in a..b, f x)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 2 < q) :
    let I := ∫ x in a..b, f x
    let Ξ := intervalIntegral.compositeTrapezoidal f a b N
    let trapErr := (b - a) ^ 3 / (12 * (N : ℝ) ^ 2) * M
    |Real.exp I -
        (expQuadNet N (intervalIntegral.trapezoidalStep a b N) q ε n).realizeAt relu
          (inDim_expQuadNet N _ q ε n) (outDim_expQuadNet N _ q ε n)
          (fun j : Fin (N + 1) ↦ f (intervalIntegral.trapezoidalNode a b N j.val)) 0| ≤
      trapErr * (n : ℝ) ^ 2 * (max 1 (|Ξ| + trapErr)) ^ (n - 1) +
        ∑ i ∈ Finset.Icc 1 n,
          (i.factorial : ℝ)⁻¹ *
            (|Ξ * (Ξ ^ (i - 1) -
              evalScalar (pwrNet q ε (i - 1)) relu
                (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) Ξ)| +
              ε + |Ξ| ^ q + (pwrBoundSeq ε Ξ (i - 1)) ^ q) +
        Real.exp I * I ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  intro I Ξ trapErr
  have hbase := abs_exp_integral_sub_realizeAt_expQuadNet_le n hab hN hf hf' hf'' hM hInt0 hε hq
  dsimp only [I, Ξ, trapErr] at hbase ⊢
  refine hbase.trans (add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)) le_rfl)
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have := Real.rpow_nonneg (abs_nonneg Ξ) q
  have := Real.rpow_nonneg (pwrBoundSeq_nonneg hε.le Ξ (i - 1)) q
  nlinarith

/-- Counterexample refuting Lemma `\label{mathsfE}` item (4) as stated at lines 2088–2089 (which
omits the Taylor remainder term): for `f = 10`, `a = 0`, `b = 1`, `N = 1`, `n = 1`, `q = 3`,
`ε = 1`, `|exp 10 - evalScalar (xpnNet 3 1 1) relu _ _ 10| > 21796` whereas the stated RHS is
`1002`. -/
theorem expQuadNet_missing_remainder_counterexample :
    let f : ℝ → ℝ := fun _ ↦ 10
    let Ξ := intervalIntegral.compositeTrapezoidal f 0 1 1
    ¬ (|Real.exp (∫ x in (0 : ℝ)..1, f x) -
          (expQuadNet 1 (intervalIntegral.trapezoidalStep 0 1 1) 3 1 1).realizeAt relu
            (inDim_expQuadNet 1 _ 3 1 1) (outDim_expQuadNet 1 _ 3 1 1)
            (fun j : Fin 2 ↦ f (intervalIntegral.trapezoidalNode 0 1 1 j.val)) 0| ≤
        ((1 - 0 : ℝ) ^ 3 / (12 * (1 : ℝ) ^ 2)) * (0 : ℝ) * (1 : ℝ) ^ 2 *
          (Ξ + ((1 - 0 : ℝ) ^ 3 / (12 * (1 : ℝ) ^ 2)) * (0 : ℝ)) ^ (1 - 1 : ℕ) +
        ∑ i ∈ Finset.Icc 1 1, (i.factorial : ℝ)⁻¹ * (|Ξ * (Ξ ^ (i - 1) -
            evalScalar (pwrNet 3 1 (i - 1)) relu
              (inDim_pwrNet _ _ _) (outDim_pwrNet _ _ _) Ξ)| +
          1 + |Ξ| ^ (3 : ℝ) + (pwrBoundSeq 1 Ξ (i - 1)) ^ (3 : ℝ))) := by
  intro f Ξ hle
  have hInt : ∫ x in (0 : ℝ)..1, f x = 10 := by simp [f]
  have hΞ : Ξ = 10 := by
    dsimp only [Ξ, f]
    rw [intervalIntegral.compositeTrapezoidal_const (10 : ℝ) 0 1 one_ne_zero]
    norm_num
  have hreal : (expQuadNet 1 (intervalIntegral.trapezoidalStep 0 1 1) 3 1 1).realizeAt relu
      (inDim_expQuadNet 1 _ 3 1 1) (outDim_expQuadNet 1 _ 3 1 1)
      (fun j : Fin 2 ↦ f (intervalIntegral.trapezoidalNode 0 1 1 j.val)) 0 =
      evalScalar (xpnNet 3 1 1) relu (inDim_xpnNet 3 1 1) (outDim_xpnNet 3 1 1) 10 := by
    rw [realizeAt_expQuadNet_trapezoidal f 0 1 le_rfl 3 1 1 relu]
    exact congrArg _ hΞ
  have hpwr : |evalScalar (pwrNet 3 1 1) relu (inDim_pwrNet 3 1 1) (outDim_pwrNet 3 1 1) 10| ≤
      203 := by
    have h := abs_evalScalar_pwrNet_le (by norm_num : (0 : ℝ) < 1) (by norm_num : (2 : ℝ) < 3) 1 10
    have h203 : pwrBoundSeq 1 10 1 = 203 := by rw [pwrBoundSeq_one]; norm_num
    exact h.trans_eq h203
  have hxpn : |evalScalar (xpnNet 3 1 1) relu (inDim_xpnNet 3 1 1) (outDim_xpnNet 3 1 1) 10| ≤
      204 := by
    have heq : evalScalar (xpnNet 3 1 1) relu (inDim_xpnNet 3 1 1) (outDim_xpnNet 3 1 1) 10 =
        1 + evalScalar (pwrNet 3 1 1) relu (inDim_pwrNet 3 1 1) (outDim_pwrNet 3 1 1) 10 := by
      rw [evalScalar_xpnNet, Fin.sum_univ_two]
      simp [evalScalar_pwrNet_zero]
    rw [heq]
    calc |1 + evalScalar (pwrNet 3 1 1) relu (inDim_pwrNet 3 1 1) (outDim_pwrNet 3 1 1) 10|
        ≤ |(1 : ℝ)| +
            |evalScalar (pwrNet 3 1 1) relu (inDim_pwrNet 3 1 1) (outDim_pwrNet 3 1 1) 10| :=
          abs_add_le _ _
      _ ≤ 1 + 203 := add_le_add (by norm_num) hpwr
      _ = 204 := by norm_num
  have hexp10 : (22000 : ℝ) < Real.exp 10 := by
    have h1 : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : (2.71828 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by decide)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h2
    linarith [show (22000 : ℝ) < (2.71828 : ℝ) ^ 10 by norm_num]
  have hlhs : (21796 : ℝ) <
      |Real.exp 10 -
        evalScalar (xpnNet 3 1 1) relu (inDim_xpnNet 3 1 1) (outDim_xpnNet 3 1 1) 10| := by
    have hdiff : Real.exp 10 -
        evalScalar (xpnNet 3 1 1) relu (inDim_xpnNet 3 1 1) (outDim_xpnNet 3 1 1) 10 ≤
        |Real.exp 10 -
          evalScalar (xpnNet 3 1 1) relu (inDim_xpnNet 3 1 1) (outDim_xpnNet 3 1 1) 10| :=
      le_abs_self _
    have habs := abs_le.mp hxpn
    linarith
  rw [hInt, hreal, hΞ, Finset.Icc_self, Finset.sum_singleton] at hle
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, Nat.sub_self, pow_zero,
    evalScalar_pwrNet_zero, pwrBoundSeq_zero] at hle
  have hrhs : ((1 - 0 : ℝ) ^ 3 / (12 * (1 : ℝ) ^ 2)) * (0 : ℝ) * (1 : ℝ) ^ 2 * 1 +
      (1 : ℝ) * (|10 * (1 - 1)| + 1 + |(10 : ℝ)| ^ (3 : ℝ) + (1 : ℝ) ^ (3 : ℝ)) = 1002 := by
    norm_num
  rw [hrhs] at hle
  linarith

/-- Counterexample refuting line 2179 (`|expTaylor n I - expTaylor n Ξ| ≤ trapErr * n ^ 2 *
(|Ξ| + trapErr) ^ (n - 1)`) when `|Ξ| + trapErr < 1`: for `f(x) = x ^ 2 / 10` on `[0, 1]` with
`N = 1`, `n = 2`, the LHS is `125 / 7200` while the RHS is `1 / 225`. -/
theorem expQuadNet_lt_one_step_counterexample :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 10
    let a : ℝ := 0
    let b : ℝ := 1
    let N : ℕ := 1
    let n : ℕ := 2
    let M : ℝ := 1 / 5
    let I := ∫ x in a..b, f x
    let Ξ := intervalIntegral.compositeTrapezoidal f a b N
    let trapErr := (b - a) ^ 3 / (12 * (N : ℝ) ^ 2) * M
    (∀ x ∈ Icc a b, HasDerivAt f (x / 5) x) ∧
    (∀ x ∈ Icc a b, HasDerivAt (fun t ↦ t / 5) M x) ∧
    (∀ x ∈ Icc a b, |(fun _ : ℝ ↦ M) x| ≤ M) ∧
    ¬ (|expTaylor n I - expTaylor n Ξ| ≤
        trapErr * (n : ℝ) ^ 2 * (|Ξ| + trapErr) ^ (n - 1)) := by
  refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_, fun _ _ ↦ by norm_num, ?_⟩
  · convert (hasDerivAt_pow 2 x).div_const 10 using 1
    ring
  · convert (hasDerivAt_id x).div_const 5 using 1
    norm_num
  · dsimp only
    have hI : (∫ x in (0 : ℝ)..1, (x ^ 2 / 10)) = 1 / 30 := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ t ^ 3 / 30) (x ^ 2 / 10) x := by
        intro x _
        convert (hasDerivAt_pow 3 x).div_const 30 using 1
        ring
      have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ 2 / 10) volume 0 1 :=
        ((continuous_pow 2).div_const 10).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      norm_num
    have hΞ : intervalIntegral.compositeTrapezoidal (fun x : ℝ ↦ x ^ 2 / 10) 0 1 1 = 1 / 20 := by
      rw [intervalIntegral.compositeTrapezoidal_one, intervalIntegral.trapezoidalRule_def]
      norm_num
    rw [hI, hΞ, expTaylor_apply, expTaylor_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num

/-- Counterexample showing that the "continuous and twice differentiable almost everywhere"
regularity assumption of `\label{def:E}` (line 656) and `\label{mathsfE}` (line 2070) is
insufficient for both the composite trapezoidal bound (proof line 2132) and Lemma `\label{mathsfE}`
item (4) (even after restoring the Taylor remainder): `f(x) = |x - 1 / 2|` on `[0, 1]` is
continuous, smooth with `f'' = 0` everywhere on `ℝ \ {1 / 2}` (hence a.e. on `[0, 1]` with
`M = 0`), and satisfies `0 ≤ ∫ x in 0..1, f x = 1 / 4`, yet for `N = 1, n = 1, q = 3, ε = 1 / 100`
both bounds fail (`trapErr = 0`). -/
theorem expQuadNet_ae_twice_diff_counterexample :
    let f : ℝ → ℝ := fun x ↦ |x - 1 / 2|
    let f' : ℝ → ℝ := fun x ↦ if x < 1 / 2 then -1 else 1
    let a : ℝ := 0
    let b : ℝ := 1
    let N : ℕ := 1
    let n : ℕ := 1
    let q : ℝ := 3
    let ε : ℝ := 1 / 100
    let M : ℝ := 0
    let I := ∫ x in a..b, f x
    let Ξ := intervalIntegral.compositeTrapezoidal f a b N
    let trapErr := (b - a) ^ 3 / (12 * (N : ℝ) ^ 2) * M
    let net := expQuadNet N (intervalIntegral.trapezoidalStep a b N) q ε n
    Continuous f ∧
    (∀ x : ℝ, x ≠ 1 / 2 → HasDerivAt f (f' x) x ∧ HasDerivAt f' 0 x) ∧
    (∀ᵐ x ∂volume, x ∈ Icc a b → HasDerivAt f (f' x) x ∧ HasDerivAt f' 0 x ∧ |(0 : ℝ)| ≤ M) ∧
    0 ≤ I ∧
    ¬ (|I - Ξ| ≤ trapErr) ∧
    ¬ (|Real.exp I - net.realizeAt relu (inDim_expQuadNet N _ q ε n)
          (outDim_expQuadNet N _ q ε n)
          (fun j : Fin (N + 1) ↦ f (intervalIntegral.trapezoidalNode a b N j.val)) 0| ≤
        trapErr * (n : ℝ) ^ 2 * (max 1 (|Ξ| + trapErr)) ^ (n - 1) +
          ∑ i ∈ Finset.Icc 1 n, (i.factorial : ℝ)⁻¹ *
            (|Ξ * (Ξ ^ (i - 1) - evalScalar (pwrNet q ε (i - 1)) relu
                (inDim_pwrNet q ε (i - 1)) (outDim_pwrNet q ε (i - 1)) Ξ)| +
              ε * (1 + |Ξ| ^ q + (pwrBoundSeq ε Ξ (i - 1)) ^ q)) +
          Real.exp I * I ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  intro f f' a b N n q ε M I Ξ trapErr net
  have hcont : Continuous f := continuous_abs.comp (continuous_id.sub continuous_const)
  have hdiff : ∀ x : ℝ, x ≠ 1 / 2 → HasDerivAt f (f' x) x ∧ HasDerivAt f' 0 x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hxlt | hxgt
    · have hf_ev : f =ᶠ[nhds x] fun t : ℝ ↦ 1 / 2 - t := by
        filter_upwards [Iio_mem_nhds hxlt] with t ht
        dsimp only [f]
        rw [abs_of_neg (sub_neg.mpr ht), neg_sub]
      have hf'_ev : f' =ᶠ[nhds x] fun _ : ℝ ↦ (-1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hxlt] with t ht
        exact ite_eq_left ht
      have hfd := ((hasDerivAt_const x (1 / 2 : ℝ)).sub (hasDerivAt_id x)).congr_of_eventuallyEq
        hf_ev
      rw [zero_sub, show (-1 : ℝ) = f' x by exact (ite_eq_left hxlt).symm] at hfd
      exact ⟨hfd, (hasDerivAt_const x (-1 : ℝ)).congr_of_eventuallyEq hf'_ev⟩
    · have hf_ev : f =ᶠ[nhds x] fun t : ℝ ↦ t - 1 / 2 := by
        filter_upwards [Ioi_mem_nhds hxgt] with t ht
        dsimp only [f]
        rw [abs_of_pos (sub_pos.mpr ht)]
      have hf'_ev : f' =ᶠ[nhds x] fun _ : ℝ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hxgt] with t ht
        exact ite_eq_right (not_lt.mpr ht.le)
      have hfd := ((hasDerivAt_id x).sub (hasDerivAt_const x (1 / 2 : ℝ))).congr_of_eventuallyEq
        hf_ev
      rw [sub_zero, show (1 : ℝ) = f' x by exact (ite_eq_right (not_lt.mpr hxgt.le)).symm] at hfd
      exact ⟨hfd, (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hf'_ev⟩
  have hae :
      ∀ᵐ x ∂volume, x ∈ Icc a b → HasDerivAt f (f' x) x ∧ HasDerivAt f' 0 x ∧ |(0 : ℝ)| ≤ M := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (1 / 2 : ℝ))
    by_contra hne
    have h := hdiff x hne
    exact hx (fun _ ↦ ⟨h.1, h.2, by simp [M]⟩)
  have hI : I = 1 / 4 := by
    dsimp only [I, a, b]
    have h1 : IntervalIntegrable f volume 0 (1 / 2) := hcont.intervalIntegrable 0 (1 / 2)
    have h2 : IntervalIntegrable f volume (1 / 2) 1 := hcont.intervalIntegrable (1 / 2) 1
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hl : (∫ x in (0 : ℝ)..(1 / 2), f x) = 1 / 8 := by
      have heq : ∫ x in (0 : ℝ)..(1 / 2), f x = ∫ x in (0 : ℝ)..(1 / 2), (1 / 2 - x) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        exact (abs_of_nonpos (sub_nonpos.mpr hx.2)).trans (neg_sub _ _)
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ ↦ t / 2 - t ^ 2 / 2) (1 / 2 - x) x := by
        intro x _
        have hd := ((hasDerivAt_id x).div_const 2).sub ((hasDerivAt_pow 2 x).div_const 2)
        convert hd using 1
        · ext t; simp
        · simp
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.sub continuous_id).intervalIntegrable 0 (1 / 2))]
      norm_num
    have hr : (∫ x in (1 / 2 : ℝ)..1, f x) = 1 / 8 := by
      have heq : ∫ x in (1 / 2 : ℝ)..1, f x = ∫ x in (1 / 2 : ℝ)..1, (x - 1 / 2) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at hx
        exact abs_of_nonneg (sub_nonneg.mpr hx.1)
      have hderiv : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t / 2) (x - 1 / 2) x := by
        intro x _
        have hd := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_id x).div_const 2)
        convert hd using 1
        · ext t; simp
        · simp
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.sub continuous_const).intervalIntegrable (1 / 2) 1)]
      norm_num
    rw [hl, hr]
    norm_num
  have hΞ : Ξ = 1 / 2 := by
    dsimp only [Ξ, a, b, N, f]
    rw [intervalIntegral.compositeTrapezoidal_one, intervalIntegral.trapezoidalRule_def]
    norm_num
  have htrap : trapErr = 0 := by dsimp only [trapErr, M]; ring
  refine ⟨hcont, hdiff, hae, by rw [hI]; norm_num, ?_, ?_⟩
  · rw [hI, hΞ, htrap]
    norm_num
  · intro hle
    dsimp only [net] at hle
    rw [realizeAt_expQuadNet_trapezoidal f a b le_rfl q ε n relu] at hle
    change _ ≤ _ at hle
    dsimp only [n, q, ε] at hle
    have hΞ1 : intervalIntegral.compositeTrapezoidal f a b 1 = 1 / 2 := hΞ
    rw [hI, hΞ, hΞ1, htrap, Finset.Icc_self, Finset.sum_singleton] at hle
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, Nat.sub_self, pow_zero, mul_one,
      zero_mul, zero_add, one_mul, evalScalar_pwrNet_zero, pwrBoundSeq_zero] at hle
    have hxpn : evalScalar (xpnNet 3 (1 / 100) 1) relu
        (inDim_xpnNet 3 (1 / 100) 1) (outDim_xpnNet 3 (1 / 100) 1) (1 / 2) =
        1 + evalScalar (pwrNet 3 (1 / 100) 1) relu
          (inDim_pwrNet 3 (1 / 100) 1) (outDim_pwrNet 3 (1 / 100) 1) (1 / 2) := by
      rw [evalScalar_xpnNet, Fin.sum_univ_two]
      simp [evalScalar_pwrNet_zero]
    have hpwr : |(1 / 2 : ℝ) - evalScalar (pwrNet 3 (1 / 100) 1) relu
        (inDim_pwrNet 3 (1 / 100) 1) (outDim_pwrNet 3 (1 / 100) 1) (1 / 2)| ≤ 17 / 800 := by
      have h := abs_pow_sub_evalScalar_pwrNet_le (by norm_num : (0 : ℝ) < 1 / 100)
        (by norm_num : (2 : ℝ) < 3) (le_rfl : 1 ≤ 1) (1 / 2)
      simp only [Nat.sub_self, pow_zero, pow_one, evalScalar_pwrNet_zero, pwrBoundSeq_zero] at h
      exact h.trans_eq (by norm_num)
    have hexp : Real.exp (1 / 4 : ℝ) < 129 / 100 := by
      have hpow : Real.exp (1 / 4 : ℝ) ^ (4 : ℕ) < (129 / 100 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide)).mp hpow
    have hxpn_ge : (1183 / 800 : ℝ) ≤ evalScalar (xpnNet 3 (1 / 100) 1) relu
        (inDim_xpnNet 3 (1 / 100) 1) (outDim_xpnNet 3 (1 / 100) 1) (1 / 2) := by
      rw [hxpn]
      linarith [(abs_le.mp hpwr).2]
    have hlhs : evalScalar (xpnNet 3 (1 / 100) 1) relu
        (inDim_xpnNet 3 (1 / 100) 1) (outDim_xpnNet 3 (1 / 100) 1) (1 / 2) -
        Real.exp (1 / 4 : ℝ) ≤
        |Real.exp (1 / 4 : ℝ) - evalScalar (xpnNet 3 (1 / 100) 1) relu
          (inDim_xpnNet 3 (1 / 100) 1) (outDim_xpnNet 3 (1 / 100) 1) (1 / 2)| := by
      rw [← abs_neg, neg_sub]
      exact le_abs_self _
    have hcoeff : |(1 / 2 : ℝ) * (1 - 1)| +
        (1 / 100 : ℝ) * (1 + |(1 / 2 : ℝ)| ^ (3 : ℝ) + (1 : ℝ) ^ (3 : ℝ)) = 17 / 800 := by
      norm_num
    have hfact2 : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hcoeff, hfact2] at hle
    linarith

end Papers.arxiv_2402_01058
