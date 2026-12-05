module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Piotr Godlewski, "Some
   remarks on the Gram-Schmidt walk algorithm and consequences for Komlos conjecture",
   arXiv:2404.03534, https://arxiv.org/abs/2404.03534. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Moments.SubGaussian

/-!
# Laplace Transform and Sub-Gaussian Proxy Inequalities

This module formalizes the exponential moment, hyperbolic cosine, and abstract random-variance
sub-Gaussian discrepancy inequalities from Section 2 and Section 5 of Bednorz and Godlewski,
*Some remarks on the Gram-Schmidt walk algorithm and consequences for Komlos conjecture*
(`arXiv:2404.03534v1`), proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_03534.tiltedMgf`, `Papers.arxiv_2404_03534.tiltedMgf_le_exp_sq_div_two`:
  two-point centered Rademacher moment-generating function and its Hoeffding bound.
* `Papers.arxiv_2404_03534.not_forall_tiltedMgf_add_le_unscaled`,
  `Papers.arxiv_2404_03534.cosh_sub_one_le_half_abs_mul_abs_sinh`,
  `Papers.arxiv_2404_03534.tiltedMgf_add_div_le`, `Papers.arxiv_2404_03534.tiltedMgf_add_le`:
  counterexample to the unscaled typo, hyperbolic drift bound, and sharp two-step ratio and
  multiplicative increment bounds.
* `Papers.arxiv_2404_03534.exp_sub_one_sub_gt_sq_mul_exp_half`,
  `Papers.arxiv_2404_03534.two_mul_cosh_sub_one_gt_sq_mul_exp_half`: strict exponential tail
  growth bounds for $C \ge 2$ and $\lambda > 0$.
* `Papers.arxiv_2404_03534.integral_cosh_mul_exp_le`,
  `Papers.arxiv_2404_03534.integral_cosh_sub_one_mul_exp_le`,
  `Papers.arxiv_2404_03534.integral_cosh_sub_one_mul_exp_le_half_sq`,
  `Papers.arxiv_2404_03534.integral_sq_le_two_mul_integral_proxy`: random-variance sub-Gaussian
  hyperbolic cosine and second-moment bounds.
* `Papers.arxiv_2404_03534.maxCoordProxy`,
  `Papers.arxiv_2404_03534.exists_norm_le_of_subgaussian_proxy`: maximum coordinate variance
  proxy and the abstract random-variance discrepancy existence theorem.

## Source correspondence

* Two-point conditional endpoint law and Hoeffding bound (`eq2.3`, `eq2.4`, lines 342–347 and
  399–413): `tiltedMgf`, `tilted_probs_nonneg`, `tilted_probs_add_eq_one`, `tilted_mean_eq_zero`,
  `tiltedMgf_le_exp_sq_div_two`.
* Lemma 1 (`\label{lemi1}`, lines 349–396): `not_forall_tiltedMgf_add_le_unscaled`,
  `cosh_sub_one_le_half_abs_mul_abs_sinh`, `tiltedMgf_add_div_le`, `tiltedMgf_add_le`.
* Random-variance Laplace inequalities (`eq2.7` and lines 449–512, 540):
  `cosh_sub_one_ge_sq_div_two`, `integral_cosh_mul_exp_le`, `integral_cosh_sub_one_mul_exp_le`,
  `integral_cosh_sub_one_mul_exp_le_half_sq`, `integral_sq_le_integral_proxy`,
  `integral_sq_le_two_mul_integral_proxy`, `exp_sub_one_sub_gt_sq_mul_exp_half`,
  `two_mul_cosh_sub_one_gt_sq_mul_exp_half`, `exists_norm_le_of_subgaussian_proxy`.

## Formalization Notes

* In `arXiv:2404.03534v1`, the displayed statement of Lemma 1 (`\label{lemi1}`, line 352) omits the
  factor $\mathrm{tiltedMgf}(x, a)$ on the right-hand side (evaluating at $x = 0, a = 1, b = 0$
  gives $\cosh 1 > 1$, recorded in `not_forall_tiltedMgf_add_le_unscaled`). The authors' proof on
  lines 356–395 defines the ratio $L = \mathrm{tiltedMgf}(x, a + b) / \mathrm{tiltedMgf}(x, a)$ and
  establishes $L \le \exp(|a||b| + \frac{1}{2}|b|^2)$, which is the exact inequality needed for the
  backward Bellman induction in `eq2.1`–`eq2.2` and is formalized in `tiltedMgf_add_div_le` and
  `tiltedMgf_add_le`.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2404_03534

private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ s, HasDerivAt f (f' s) s) (hf' : ∀ s, 0 ≤ s → 0 ≤ f' s)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hf0.symm.le
  · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope f f' ht_pos
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt) (fun s _ ↦ hderiv s)
    have hslope : 0 ≤ (f t - f 0) / (t - 0) := hc ▸ hf' c hc_mem.1.le
    rw [div_nonneg_iff] at hslope
    rcases hslope with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

private theorem pos_of_deriv_pos {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ s, HasDerivAt f (f' s) s) (hf' : ∀ s, 0 < s → 0 < f' s)
    {t : ℝ} (ht : 0 < t) : 0 < f t := by
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope f f' ht
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt) (fun s _ ↦ hderiv s)
  have hslope : 0 < (f t - f 0) / (t - 0) := hc ▸ hf' c hc_mem.1
  rw [div_pos_iff] at hslope
  rcases hslope with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-! ### Tilted two-point Rademacher moment-generating function -/

/-- Moment-generating function of the two-point mean-zero random variable taking values `-(1 + x)`
with probability `(1 - x) / 2` and `1 - x` with probability `(1 + x) / 2`. -/
noncomputable def tiltedMgf (x c : ℝ) : ℝ :=
  (1 - x) / 2 * Real.exp (-(1 + x) * c) + (1 + x) / 2 * Real.exp ((1 - x) * c)

/-- Explicit formula for `tiltedMgf`. -/
theorem tiltedMgf_def (x c : ℝ) :
    tiltedMgf x c =
      (1 - x) / 2 * Real.exp (-(1 + x) * c) + (1 + x) / 2 * Real.exp ((1 - x) * c) := rfl

/-- Evaluating `tiltedMgf` at parameter `0` yields `1`. -/
@[simp, grind =]
theorem tiltedMgf_zero_right (x : ℝ) : tiltedMgf x 0 = 1 := by simp [tiltedMgf]; ring

/-- Evaluating `tiltedMgf` at left endpoint `x = -1` yields `1`. -/
@[simp, grind =]
theorem tiltedMgf_neg_one_left (c : ℝ) : tiltedMgf (-1) c = 1 := by simp [tiltedMgf]

/-- Evaluating `tiltedMgf` at right endpoint `x = 1` yields `1`. -/
@[simp, grind =]
theorem tiltedMgf_one_left (c : ℝ) : tiltedMgf 1 c = 1 := by simp [tiltedMgf]

/-- For `x ∈ [-1, 1]`, both two-point weights `(1 - x) / 2` and `(1 + x) / 2` are nonnegative. -/
theorem tilted_probs_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    0 ≤ (1 - x) / 2 ∧ 0 ≤ (1 + x) / 2 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The two-point weights `(1 - x) / 2` and `(1 + x) / 2` sum to `1`. -/
theorem tilted_probs_add_eq_one (x : ℝ) : (1 - x) / 2 + (1 + x) / 2 = 1 := by ring

/-- The two-point distribution supported on `-(1 + x)` and `1 - x` with weights `(1 - x) / 2` and
`(1 + x) / 2` has expectation zero. -/
theorem tilted_mean_eq_zero (x : ℝ) :
    (1 - x) / 2 * (-(1 + x)) + (1 + x) / 2 * (1 - x) = 0 := by ring

/-- For `x ∈ [-1, 1]` and every `c : ℝ`, `tiltedMgf x c` is strictly positive. -/
theorem tiltedMgf_pos {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) (c : ℝ) : 0 < tiltedMgf x c := by
  obtain ⟨hp, hq⟩ := tilted_probs_nonneg hx
  rw [tiltedMgf]
  rcases le_or_gt x 0 with hx0 | hx0
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (Real.exp_pos _))
      (mul_nonneg hq (Real.exp_pos _).le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hp (Real.exp_pos _).le)
      (mul_pos (by linarith) (Real.exp_pos _))

/-- Hoeffding upper bound on the two-point centered moment-generating function: for `x ∈ [-1, 1]`
and `c : ℝ`, `tiltedMgf x c ≤ exp (c ^ 2 / 2)`. -/
theorem tiltedMgf_le_exp_sq_div_two {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) (c : ℝ) :
    tiltedMgf x c ≤ Real.exp (c ^ 2 / 2) := by
  obtain ⟨hp, hq⟩ := tilted_probs_nonneg hx
  let μ : Measure Bool :=
    ENNReal.ofReal ((1 - x) / 2) • Measure.dirac false +
      ENNReal.ofReal ((1 + x) / 2) • Measure.dirac true
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp hq, tilted_probs_add_eq_one, ENNReal.ofReal_one]
  let X : Bool → ℝ := fun b ↦ if b then 1 - x else -(1 + x)
  have hint_eq : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = (1 - x) / 2 * f false + (1 + x) / 2 * f true := by
    intro f
    have h1 : Integrable f (ENNReal.ofReal ((1 - x) / 2) • Measure.dirac false) :=
      (integrable_dirac (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable f (ENNReal.ofReal ((1 + x) / 2) • Measure.dirac true) :=
      (integrable_dirac (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq,
      smul_eq_mul, smul_eq_mul]
  have hX_meas : AEMeasurable X μ := Measurable.of_discrete.aemeasurable
  have hX_mem : ∀ᵐ b ∂μ, X b ∈ Set.Icc (-(1 + x)) (1 - x) := by
    refine Filter.Eventually.of_forall fun b ↦ ?_
    cases b <;> simp [X] <;> linarith
  have hX_mean : ∫ b, X b ∂μ = 0 := by
    rw [hint_eq]
    simpa [X] using tilted_mean_eq_zero x
  have hsub :=
    ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX_meas hX_mem hX_mean
  have hle := hsub.mgf_le c
  rw [ProbabilityTheory.mgf, hint_eq] at hle
  have hspan : (‖(1 - x) - -(1 + x)‖₊ / 2 : ℝ≥0) ^ 2 = 1 := by
    have htwo : (1 - x) - -(1 + x) = 2 := by ring
    rw [htwo]
    ext
    norm_num
  rw [hspan, NNReal.coe_one, one_mul] at hle
  convert hle using 1
  simp only [tiltedMgf, X, Bool.false_eq_true, ↓reduceIte]
  ring_nf

/-! ### Counterexample and sharp repaired increment bound -/

/-- For every real `y`, `y ^ 2 / 2 ≤ cosh y - 1`. -/
theorem cosh_sub_one_ge_sq_div_two (y : ℝ) : y ^ 2 / 2 ≤ Real.cosh y - 1 := by
  have hcosh_ge_one : ∀ u : ℝ, 0 ≤ Real.cosh u - 1 := fun u ↦ by
    rw [Real.cosh_eq]
    have hsq : 0 ≤ (Real.exp u - 1) ^ 2 / (2 * Real.exp u) := by positivity
    have hid : (Real.exp u + Real.exp (-u)) / 2 - 1 =
        (Real.exp u - 1) ^ 2 / (2 * Real.exp u) := by
      rw [Real.exp_neg]
      field_simp
      ring
    linarith
  have hsinh_ge : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.sinh u - u := fun u hu ↦
    nonneg_of_deriv_nonneg (f := fun s ↦ Real.sinh s - s) (f' := fun s ↦ Real.cosh s - 1)
      (by simp) (fun s ↦ (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s))
      (fun s _ ↦ hcosh_ge_one s) hu
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cosh t - 1 - t ^ 2 / 2 := fun t ht ↦
    nonneg_of_deriv_nonneg (f := fun s ↦ Real.cosh s - 1 - s ^ 2 / 2)
      (f' := fun s ↦ Real.sinh s - s) (by simp)
      (fun s ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ Real.cosh r - 1) (Real.sinh s) s :=
          (Real.hasDerivAt_cosh s).sub_const 1
        have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := by
          convert (hasDerivAt_pow 2 s).div_const (2 : ℝ) using 1
          ring
        exact h1.sub h2)
      hsinh_ge ht
  have h := hnonneg |y| (abs_nonneg y)
  rw [sq_abs, Real.cosh_abs] at h
  linarith

/-- The unscaled bound `tiltedMgf x (a + b) ≤ exp (|a| * |b| + |b| ^ 2 / 2)` is false: at
`x = 0`, `a = 1`, `b = 0`, the left-hand side equals `cosh 1 ≥ 3 / 2` while the right-hand side
equals `1`. -/
theorem not_forall_tiltedMgf_add_le_unscaled :
    ¬ (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ a b : ℝ,
      tiltedMgf x (a + b) ≤ Real.exp (|a| * |b| + |b| ^ 2 / 2)) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := h 0 h0 1 0
  have hlhs : tiltedMgf 0 (1 + 0) = Real.cosh 1 := by
    rw [add_zero, tiltedMgf, Real.cosh_eq]
    norm_num
    ring
  have hrhs : Real.exp (|(1 : ℝ)| * |(0 : ℝ)| + |(0 : ℝ)| ^ 2 / 2) = 1 := by simp
  have hge : (1 : ℝ) ^ 2 / 2 ≤ Real.cosh 1 - 1 := cosh_sub_one_ge_sq_div_two 1
  rw [hlhs, hrhs] at h1
  linarith

/-- Hyperbolic cosine increment bound: for every `a : ℝ`,
`cosh a - 1 ≤ |a| * |sinh a| / 2`. -/
theorem cosh_sub_one_le_half_abs_mul_abs_sinh (a : ℝ) :
    Real.cosh a - 1 ≤ |a| * |Real.sinh a| / 2 := by
  have hsinh_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sinh t := by
    intro t ht
    rw [Real.sinh_eq]
    have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hmul_cosh : ∀ u : ℝ, 0 ≤ u → 0 ≤ u * Real.cosh u - Real.sinh u := fun u hu ↦
    nonneg_of_deriv_nonneg (f := fun s ↦ s * Real.cosh s - Real.sinh s)
      (f' := fun s ↦ s * Real.sinh s) (by simp)
      (fun s ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ r * Real.cosh r)
            (1 * Real.cosh s + s * Real.sinh s) s :=
          (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
        convert h1.sub (Real.hasDerivAt_sinh s) using 1
        ring)
      (fun s hs ↦ mul_nonneg hs (hsinh_nonneg s hs)) hu
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ t * Real.sinh t / 2 - (Real.cosh t - 1) := fun t ht ↦
    nonneg_of_deriv_nonneg (f := fun s ↦ s * Real.sinh s / 2 - (Real.cosh s - 1))
      (f' := fun s ↦ (s * Real.cosh s - Real.sinh s) / 2) (by simp)
      (fun s ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ r * Real.sinh r / 2)
            ((1 * Real.sinh s + s * Real.cosh s) / 2) s :=
          ((hasDerivAt_id s).mul (Real.hasDerivAt_sinh s)).div_const 2
        have h2 : HasDerivAt (fun r : ℝ ↦ Real.cosh r - 1) (Real.sinh s) s :=
          (Real.hasDerivAt_cosh s).sub_const 1
        convert h1.sub h2 using 1
        ring)
      (fun s hs ↦ by linarith [hmul_cosh s hs]) ht
  have h := hnonneg |a| (abs_nonneg a)
  have habs_sinh : Real.sinh |a| = |Real.sinh a| := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha, abs_of_nonneg (hsinh_nonneg a ha)]
    · rw [abs_of_nonpos ha, Real.sinh_neg,
        abs_of_nonpos (by linarith [hsinh_nonneg (-a) (by linarith), Real.sinh_neg a])]
  rw [Real.cosh_abs, habs_sinh] at h
  linarith

/-- Private helper bounding the hyperbolic drift ratio
`|(1 - x ^ 2) * sinh a / (cosh a + x * sinh a)|` by `|a|` for all `x ∈ [-1, 1]` and `a : ℝ`. -/
private theorem abs_one_sub_sq_mul_sinh_div_le {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) (a : ℝ) :
    |(1 - x ^ 2) * Real.sinh a / (Real.cosh a + x * Real.sinh a)| ≤ |a| := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  have hx_sq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hc_pos : 0 < Real.cosh a := Real.cosh_pos a
  have hcs_sq : Real.cosh a ^ 2 - |Real.sinh a| ^ 2 = 1 := by
    rw [sq_abs]
    exact Real.cosh_sq_sub_sinh_sq a
  have hs_lt_c : |Real.sinh a| < Real.cosh a := by
    nlinarith [abs_nonneg (Real.sinh a)]
  have hden_lb : 0 < Real.cosh a - |x| * |Real.sinh a| := by
    have : |x| * |Real.sinh a| ≤ 1 * |Real.sinh a| :=
      mul_le_mul_of_nonneg_right hx_abs (abs_nonneg _)
    linarith
  have hden_le : Real.cosh a - |x| * |Real.sinh a| ≤ Real.cosh a + x * Real.sinh a := by
    have : -(|x| * |Real.sinh a|) ≤ x * Real.sinh a := by
      rw [← abs_mul]
      exact neg_abs_le _
    linarith
  have hden_pos : 0 < Real.cosh a + x * Real.sinh a := hden_lb.trans_le hden_le
  rw [abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx_sq), abs_of_pos hden_pos,
    div_le_iff₀ hden_pos]
  have hquad : (1 - x ^ 2) * |Real.sinh a| ^ 2 ≤
      2 * (Real.cosh a - 1) * (Real.cosh a - |x| * |Real.sinh a|) := by
    have hsq_id :
        2 * (Real.cosh a - 1) * (Real.cosh a - |x| * |Real.sinh a|) -
          (1 - x ^ 2) * |Real.sinh a| ^ 2 =
        ((Real.cosh a - 1) - |x| * |Real.sinh a|) ^ 2 := by
      have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
      linear_combination hcs_sq - |Real.sinh a| ^ 2 * hx2
    nlinarith [sq_nonneg ((Real.cosh a - 1) - |x| * |Real.sinh a|)]
  have hcosh_le : 2 * (Real.cosh a - 1) ≤ |a| * |Real.sinh a| := by
    linarith [cosh_sub_one_le_half_abs_mul_abs_sinh a]
  rcases eq_or_lt_of_le (abs_nonneg (Real.sinh a)) with hs0 | hs_pos
  · rw [← hs0, mul_zero]
    positivity
  · have hmul : (1 - x ^ 2) * |Real.sinh a| ^ 2 ≤
        |a| * |Real.sinh a| * (Real.cosh a - |x| * |Real.sinh a|) :=
      hquad.trans (mul_le_mul_of_nonneg_right hcosh_le hden_lb.le)
    have hstep : (1 - x ^ 2) * |Real.sinh a| ≤ |a| * (Real.cosh a - |x| * |Real.sinh a|) := by
      refine le_of_mul_le_mul_right ?_ hs_pos
      calc
        (1 - x ^ 2) * |Real.sinh a| * |Real.sinh a|
          = (1 - x ^ 2) * |Real.sinh a| ^ 2 := by ring
        _ ≤ |a| * |Real.sinh a| * (Real.cosh a - |x| * |Real.sinh a|) := hmul
        _ = |a| * (Real.cosh a - |x| * |Real.sinh a|) * |Real.sinh a| := by ring
    exact hstep.trans (mul_le_mul_of_nonneg_left hden_le (abs_nonneg a))

/-- Sharp ratio form of the tilted two-point moment-generating function increment inequality:
for `x ∈ [-1, 1]` and `a, b : ℝ`,
`tiltedMgf x (a + b) / tiltedMgf x a ≤ exp (|a| * |b| + |b| ^ 2 / 2)`. -/
theorem tiltedMgf_add_div_le {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) (a b : ℝ) :
    tiltedMgf x (a + b) / tiltedMgf x a ≤ Real.exp (|a| * |b| + |b| ^ 2 / 2) := by
  obtain ⟨hp0, hq0⟩ := tilted_probs_nonneg hx
  let D : ℝ := (1 - x) * Real.exp (-a) + (1 + x) * Real.exp a
  have hD_eq : D = 2 * (Real.cosh a + x * Real.sinh a) := by
    dsimp [D]; rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hD_pos : 0 < D := by
    dsimp [D]
    rcases le_or_gt x 0 with hx0 | hx0
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (Real.exp_pos _))
        (mul_nonneg (by linarith) (Real.exp_pos _).le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (Real.exp_pos _).le)
        (mul_pos (by linarith) (Real.exp_pos _))
  let p : ℝ := (1 - x) * Real.exp (-a) / D
  let q : ℝ := (1 + x) * Real.exp a / D
  have hp_nonneg : 0 ≤ p := div_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) hD_pos.le
  have hq_nonneg : 0 ≤ q := div_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) hD_pos.le
  have hpq_sum : p + q = 1 := by dsimp [p, q, D]; rw [← add_div, div_self hD_pos.ne']
  let y : ℝ := q - p
  have hy_mem : y ∈ Set.Icc (-1) 1 := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  let S : ℝ := (y - x) * b
  have hratio : tiltedMgf x (a + b) / tiltedMgf x a = Real.exp S * tiltedMgf y b := by
    have hden : tiltedMgf x a = Real.exp (-x * a) * (D / 2) := by
      dsimp [tiltedMgf, D]
      have h1 : -(1 + x) * a = -x * a + -a := by ring
      have h2 : (1 - x) * a = -x * a + a := by ring
      rw [h1, h2, Real.exp_add, Real.exp_add]; ring
    have hnum : tiltedMgf x (a + b) = Real.exp (-x * a) * (D / 2) *
        (p * Real.exp (-(1 + x) * b) + q * Real.exp ((1 - x) * b)) := by
      dsimp [tiltedMgf, p, q]
      have h1 : -(1 + x) * (a + b) = -x * a + -a + -(1 + x) * b := by ring
      have h2 : (1 - x) * (a + b) = -x * a + a + (1 - x) * b := by ring
      rw [h1, h2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
      field_simp [hD_pos.ne']
    rw [hnum, hden, mul_div_cancel_left₀ _ (mul_ne_zero (Real.exp_ne_zero _) (by positivity))]
    have hp_y : p = (1 - y) / 2 := by dsimp [y]; linarith
    have hq_y : q = (1 + y) / 2 := by dsimp [y]; linarith
    rw [tiltedMgf, hp_y, hq_y, mul_add]
    have he1 : -(1 + x) * b = S + -(1 + y) * b := by dsimp [S]; ring
    have he2 : (1 - x) * b = S + (1 - y) * b := by dsimp [S]; ring
    rw [he1, he2, Real.exp_add, Real.exp_add]; ring
  have hy_sub_x : y - x = (1 - x ^ 2) * Real.sinh a / (Real.cosh a + x * Real.sinh a) := by
    have hc_ne : Real.cosh a + x * Real.sinh a ≠ 0 := by linarith
    dsimp [y, p, q]; rw [hD_eq]; field_simp [hc_ne]; rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hS_le : S ≤ |a| * |b| := by
    refine (le_abs_self S).trans ?_
    rw [abs_mul (y - x) b, hy_sub_x]
    exact mul_le_mul_of_nonneg_right (abs_one_sub_sq_mul_sinh_div_le hx a) (abs_nonneg b)
  calc
    tiltedMgf x (a + b) / tiltedMgf x a
      = Real.exp S * tiltedMgf y b := hratio
    _ ≤ Real.exp S * Real.exp (b ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (tiltedMgf_le_exp_sq_div_two hy_mem b) (Real.exp_pos S).le
    _ = Real.exp (S + b ^ 2 / 2) := (Real.exp_add S (b ^ 2 / 2)).symm
    _ ≤ Real.exp (|a| * |b| + |b| ^ 2 / 2) := by
      rw [sq_abs]; exact Real.exp_le_exp.mpr (by linarith)

/-- Sharp multiplicative form of the tilted two-point moment-generating function increment
inequality: for `x ∈ [-1, 1]` and `a, b : ℝ`,
`tiltedMgf x (a + b) ≤ tiltedMgf x a * exp (|a| * |b| + |b| ^ 2 / 2)`. -/
theorem tiltedMgf_add_le {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) (a b : ℝ) :
    tiltedMgf x (a + b) ≤ tiltedMgf x a * Real.exp (|a| * |b| + |b| ^ 2 / 2) := by
  have h := (div_le_iff₀ (tiltedMgf_pos hx a)).mp (tiltedMgf_add_div_le hx a b)
  rwa [mul_comm] at h

/-! ### Sub-Gaussian random-variance proxy moment and tail inequalities -/

/-- Strict exponential remainder lower bound: for `2 ≤ C` and `0 < lam`,
`lam ^ 2 * exp (C * lam / 2) < exp (C * lam) - 1 - C * lam`. -/
theorem exp_sub_one_sub_gt_sq_mul_exp_half {C lam : ℝ} (hC : 2 ≤ C) (hlam : 0 < lam) :
    lam ^ 2 * Real.exp (C * lam / 2) < Real.exp (C * lam) - 1 - C * lam := by
  let t : ℝ := C * lam / 2
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hlam_sq_le : lam ^ 2 ≤ t ^ 2 := by
    have : lam ≤ t := by dsimp [t]; nlinarith
    nlinarith
  let ψ₁ : ℝ → ℝ := fun s ↦ Real.exp s + (2 * s - 1) * Real.exp (-s) - 2 * s
  let ψ₂ : ℝ → ℝ := fun s ↦ Real.exp s + (3 - 2 * s) * Real.exp (-s) - 2
  have hψ₂_pos : ∀ s : ℝ, 0 ≤ s → 0 < ψ₂ s := by
    intro s hs
    have hexp_ge : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
    have hpoly_pos : 0 < (Real.exp s - 1) ^ 2 + 2 - 2 * s := by
      have : s ^ 2 ≤ (Real.exp s - 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (s - 1)]
    have hmul : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hid : ψ₂ s = Real.exp (-s) * ((Real.exp s - 1) ^ 2 + 2 - 2 * s) := by
      dsimp [ψ₂]
      linear_combination (2 - Real.exp s) * hmul
    rw [hid]
    exact mul_pos (Real.exp_pos (-s)) hpoly_pos
  have hψ₁_deriv : ∀ s : ℝ, HasDerivAt ψ₁ (ψ₂ s) s := fun s ↦ by
    have hneg : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    have hlin : HasDerivAt (fun r : ℝ ↦ 2 * r - 1) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).sub_const 1
    have h2s : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    convert ((Real.hasDerivAt_exp s).add (hlin.mul hneg)).sub h2s using 1
    dsimp [ψ₂]; ring
  have hψ₁_pos : ∀ s : ℝ, 0 < s → 0 < ψ₁ s := fun s hs ↦
    pos_of_deriv_pos (by simp [ψ₁]) hψ₁_deriv (fun r hr ↦ hψ₂_pos r hr.le) hs
  let ψ : ℝ → ℝ := fun s ↦ Real.exp s - (1 + 2 * s) * Real.exp (-s) - s ^ 2
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ₁ s) s := fun s ↦ by
    have hneg : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    have hlin : HasDerivAt (fun r : ℝ ↦ 1 + 2 * r) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_add 1
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    convert ((Real.hasDerivAt_exp s).sub (hlin.mul hneg)).sub hsq using 1
    dsimp [ψ₁]; ring
  have hmul_pos : 0 < Real.exp t * ψ t :=
    mul_pos (Real.exp_pos t) (pos_of_deriv_pos (by simp [ψ]) hψ_deriv hψ₁_pos ht_pos)
  have hcancel : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp2t : Real.exp t * Real.exp t = Real.exp (C * lam) := by
    rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  have hexp_prod : Real.exp t * ψ t = Real.exp (C * lam) - 1 - C * lam - t ^ 2 * Real.exp t := by
    have h2t : 2 * t = C * lam := by dsimp [t]; ring
    dsimp [ψ]
    linear_combination hexp2t - (1 + 2 * t) * hcancel - h2t
  have ht_lt : t ^ 2 * Real.exp t < Real.exp (C * lam) - 1 - C * lam := by linarith
  exact (mul_le_mul_of_nonneg_right hlam_sq_le (Real.exp_pos t).le).trans_lt ht_lt

/-- Hyperbolic cosine growth bound: for `2 ≤ C` and `0 < lam`,
`lam ^ 2 * exp (C * lam / 2) < 2 * (cosh (C * lam) - 1)`. -/
theorem two_mul_cosh_sub_one_gt_sq_mul_exp_half {C lam : ℝ} (hC : 2 ≤ C) (hlam : 0 < lam) :
    lam ^ 2 * Real.exp (C * lam / 2) < 2 * (Real.cosh (C * lam) - 1) := by
  have h1 := exp_sub_one_sub_gt_sq_mul_exp_half hC hlam
  have h2 := Real.add_one_le_exp (-(C * lam))
  rw [Real.cosh_eq]; linarith

private theorem cosh_mul_exp_eq {Ω : Type*} (Y Z : Ω → ℝ) (lam : ℝ) :
    (fun ω ↦ Real.cosh (lam * Y ω) * Real.exp (-(lam ^ 2 * Z ω / 2))) =
      fun ω ↦ (Real.exp (lam * Y ω - lam ^ 2 * Z ω / 2) +
        Real.exp ((-lam) * Y ω - (-lam) ^ 2 * Z ω / 2)) / 2 := by
  ext ω; rw [Real.cosh_eq]
  have h1 : lam * Y ω - lam ^ 2 * Z ω / 2 = lam * Y ω + -(lam ^ 2 * Z ω / 2) := by ring
  have h2 : (-lam) * Y ω - (-lam) ^ 2 * Z ω / 2 = -(lam * Y ω) + -(lam ^ 2 * Z ω / 2) := by ring
  rw [h1, h2, Real.exp_add, Real.exp_add]; ring

private theorem integrable_cosh_mul_exp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Y Z : Ω → ℝ}
    (hmgf : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω - t ^ 2 * Z ω / 2)) μ ∧
      ∫ ω, Real.exp (t * Y ω - t ^ 2 * Z ω / 2) ∂μ ≤ 1)
    (lam : ℝ) :
    Integrable (fun ω ↦ Real.cosh (lam * Y ω) * Real.exp (-(lam ^ 2 * Z ω / 2))) μ := by
  rw [cosh_mul_exp_eq]
  exact ((hmgf lam).1.add (hmgf (-lam)).1).div_const 2

private theorem integrable_exp_neg_sq_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) (hZint : Integrable Z μ)
    (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (-(lam ^ 2 * Z ω / 2))) μ := by
  have hcont : Continuous (fun z : ℝ ↦ Real.exp (-(lam ^ 2 * z / 2))) := by fun_prop
  refine (integrable_const (1 : ℝ)).mono'
    (hcont.comp_aestronglyMeasurable hZint.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith [hZ0 ω, sq_nonneg lam])

/-- Symmetrized hyperbolic cosine Laplace bound: if
`E[exp (t * Y - t ^ 2 * Z / 2)] ≤ 1` for all `t : ℝ`, then
`E[cosh (lam * Y) * exp (-(lam ^ 2 * Z / 2))] ≤ 1`. -/
theorem integral_cosh_mul_exp_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Y Z : Ω → ℝ}
    (hmgf : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω - t ^ 2 * Z ω / 2)) μ ∧
      ∫ ω, Real.exp (t * Y ω - t ^ 2 * Z ω / 2) ∂μ ≤ 1)
    (lam : ℝ) :
    ∫ ω, Real.cosh (lam * Y ω) * Real.exp (-(lam ^ 2 * Z ω / 2)) ∂μ ≤ 1 := by
  rw [cosh_mul_exp_eq, integral_div, integral_add (hmgf lam).1 (hmgf (-lam)).1]
  linarith [(hmgf lam).2, (hmgf (-lam)).2]

/-- Jensen lower-tail Laplace bound for `(cosh (lam * Y) - 1) * exp (-(lam ^ 2 * Z / 2))` on a
probability space: the expectation is at most `1 - exp (-(lam ^ 2 * E[Z] / 2))`. -/
theorem integral_cosh_sub_one_mul_exp_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) (hZint : Integrable Z μ)
    (hmgf : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω - t ^ 2 * Z ω / 2)) μ ∧
      ∫ ω, Real.exp (t * Y ω - t ^ 2 * Z ω / 2) ∂μ ≤ 1)
    (lam : ℝ) :
    ∫ ω, (Real.cosh (lam * Y ω) - 1) * Real.exp (-(lam ^ 2 * Z ω / 2)) ∂μ ≤
      1 - Real.exp (-(lam ^ 2 * (∫ ω, Z ω ∂μ) / 2)) := by
  have hint1 := integrable_cosh_mul_exp μ hmgf lam
  have hint2 := integrable_exp_neg_sq_mul μ hZ0 hZint lam
  have hsub_eq :
      (fun ω ↦ (Real.cosh (lam * Y ω) - 1) * Real.exp (-(lam ^ 2 * Z ω / 2))) =
        fun ω ↦ Real.cosh (lam * Y ω) * Real.exp (-(lam ^ 2 * Z ω / 2)) -
          Real.exp (-(lam ^ 2 * Z ω / 2)) := by
    ext ω; ring
  rw [hsub_eq, integral_sub hint1 hint2]
  have hcosh := integral_cosh_mul_exp_le μ hmgf lam
  let f : Ω → ℝ := fun ω ↦ -(lam ^ 2 * Z ω / 2)
  have hf_int : Integrable f μ :=
    (hZint.const_mul (-(lam ^ 2 / 2))).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp [f]; ring)
  have hjensen : Real.exp (∫ ω, f ω ∂μ) ≤ ∫ ω, Real.exp (f ω) ∂μ :=
    convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hf_int hint2
  have hint_f : ∫ ω, f ω ∂μ = -(lam ^ 2 * (∫ ω, Z ω ∂μ) / 2) := by
    have : f = fun ω ↦ -(lam ^ 2 / 2) * Z ω := by ext ω; dsimp [f]; ring
    rw [this, integral_const_mul]
    ring
  rw [hint_f] at hjensen
  dsimp [f] at hjensen
  linarith

/-- Linearized quadratic Laplace bound: on a probability space with `0 ≤ Z` integrable,
`E[(cosh (lam * Y) - 1) * exp (-(lam ^ 2 * Z / 2))] ≤ lam ^ 2 * E[Z] / 2`. -/
theorem integral_cosh_sub_one_mul_exp_le_half_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) (hZint : Integrable Z μ)
    (hmgf : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω - t ^ 2 * Z ω / 2)) μ ∧
      ∫ ω, Real.exp (t * Y ω - t ^ 2 * Z ω / 2) ∂μ ≤ 1)
    (lam : ℝ) :
    ∫ ω, (Real.cosh (lam * Y ω) - 1) * Real.exp (-(lam ^ 2 * Z ω / 2)) ∂μ ≤
      lam ^ 2 * (∫ ω, Z ω ∂μ) / 2 := by
  have h1 := integral_cosh_sub_one_mul_exp_le μ hZ0 hZint hmgf lam
  have h2 := Real.add_one_le_exp (-(lam ^ 2 * (∫ ω, Z ω ∂μ) / 2))
  linarith

/-- Sharp second-moment bound under a bounded random variance proxy: if
`E[exp (t * Y - t ^ 2 * Z / 2)] ≤ 1` for all `t : ℝ`, `Y ^ 2` is integrable, and `Z` is uniformly
bounded above, then `E[Y ^ 2] ≤ E[Z]`. -/
theorem integral_sq_le_integral_proxy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) (hZint : Integrable Z μ)
    (hmgf : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω - t ^ 2 * Z ω / 2)) μ ∧
      ∫ ω, Real.exp (t * Y ω - t ^ 2 * Z ω / 2) ∂μ ≤ 1)
    (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ) (hZbnd : ∃ K : ℝ, ∀ ω, Z ω ≤ K) :
    ∫ ω, (Y ω) ^ 2 ∂μ ≤ ∫ ω, Z ω ∂μ := by
  obtain ⟨K, hK⟩ := hZbnd
  have hbound : ∀ lam : ℝ, 0 < lam →
      Real.exp (-(lam ^ 2 * K / 2)) * ∫ ω, (Y ω) ^ 2 ∂μ ≤ ∫ ω, Z ω ∂μ := by
    intro lam hlam
    have hint_rhs : Integrable
        (fun ω ↦ (Real.cosh (lam * Y ω) - 1) * Real.exp (-(lam ^ 2 * Z ω / 2))) μ := by
      have h1 := integrable_cosh_mul_exp μ hmgf lam
      have h2 := integrable_exp_neg_sq_mul μ hZ0 hZint lam
      exact (h1.sub h2).congr (Filter.Eventually.of_forall fun ω ↦ by
        simp only [Pi.sub_apply]
        ring)
    have hint_lhs : Integrable
        (fun ω ↦ (lam ^ 2 / 2 * Real.exp (-(lam ^ 2 * K / 2))) * (Y ω) ^ 2) μ :=
      hY2.const_mul _
    have hpwise : ∀ ω,
        (lam ^ 2 / 2 * Real.exp (-(lam ^ 2 * K / 2))) * (Y ω) ^ 2 ≤
          (Real.cosh (lam * Y ω) - 1) * Real.exp (-(lam ^ 2 * Z ω / 2)) := by
      intro ω
      have hc : (lam * Y ω) ^ 2 / 2 ≤ Real.cosh (lam * Y ω) - 1 :=
        cosh_sub_one_ge_sq_div_two (lam * Y ω)
      have he : Real.exp (-(lam ^ 2 * K / 2)) ≤ Real.exp (-(lam ^ 2 * Z ω / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [hK ω, sq_nonneg lam])
      calc
        (lam ^ 2 / 2 * Real.exp (-(lam ^ 2 * K / 2))) * (Y ω) ^ 2
          = (lam * Y ω) ^ 2 / 2 * Real.exp (-(lam ^ 2 * K / 2)) := by ring
        _ ≤ (Real.cosh (lam * Y ω) - 1) * Real.exp (-(lam ^ 2 * Z ω / 2)) :=
          mul_le_mul hc he (Real.exp_pos _).le (le_trans (by positivity) hc)
    have hint_le :
        (lam ^ 2 / 2 * Real.exp (-(lam ^ 2 * K / 2))) * ∫ ω, (Y ω) ^ 2 ∂μ ≤
          lam ^ 2 * (∫ ω, Z ω ∂μ) / 2 := by
      rw [← integral_const_mul]
      exact (integral_mono hint_lhs hint_rhs hpwise).trans
        (integral_cosh_sub_one_mul_exp_le_half_sq μ hZ0 hZint hmgf lam)
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < lam ^ 2 / 2)
    linarith
  have hcont : Continuous (fun lam : ℝ ↦ Real.exp (-(lam ^ 2 * K / 2)) * ∫ ω, (Y ω) ^ 2 ∂μ) := by
    fun_prop
  have htend : Filter.Tendsto (fun lam : ℝ ↦ Real.exp (-(lam ^ 2 * K / 2)) * ∫ ω, (Y ω) ^ 2 ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ω, (Y ω) ^ 2 ∂μ)) := by
    have h0 : Real.exp (-((0 : ℝ) ^ 2 * K / 2)) * ∫ ω, (Y ω) ^ 2 ∂μ = ∫ ω, (Y ω) ^ 2 ∂μ := by
      simp
    simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (eventually_nhdsWithin_iff.mpr
    (Filter.Eventually.of_forall fun lam (hlam : 0 < lam) ↦ hbound lam hlam))

/-- Second-moment upper bound with factor `2`: on a probability space with `0 ≤ Z` integrable,
uniformly bounded above, and `E[exp (t * Y - t ^ 2 * Z / 2)] ≤ 1` for all `t : ℝ`,
`E[Y ^ 2] ≤ 2 * E[Z]`. -/
theorem integral_sq_le_two_mul_integral_proxy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y Z : Ω → ℝ} (hZ0 : ∀ ω, 0 ≤ Z ω) (hZint : Integrable Z μ)
    (hmgf : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Y ω - t ^ 2 * Z ω / 2)) μ ∧
      ∫ ω, Real.exp (t * Y ω - t ^ 2 * Z ω / 2) ∂μ ≤ 1)
    (hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) μ) (hZbnd : ∃ K : ℝ, ∀ ω, Z ω ≤ K) :
    ∫ ω, (Y ω) ^ 2 ∂μ ≤ 2 * ∫ ω, Z ω ∂μ := by
  have h1 := integral_sq_le_integral_proxy μ hZ0 hZint hmgf hY2 hZbnd
  have h2 : 0 ≤ ∫ ω, Z ω ∂μ := integral_nonneg hZ0
  linarith

/-! ### Maximum coordinate variance proxy and discrepancy existence theorem -/

/-- Maximum coordinate variance proxy `max_{i} z_i` with base value `0` (so `maxCoordProxy z = 0`
when `d = 0` and equals `max_{i} z_i` whenever `d > 0` and `z_i ≥ 0`). -/
def maxCoordProxy {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  Finset.univ.fold max 0 z

/-- Explicit fold definition of `maxCoordProxy`. -/
theorem maxCoordProxy_def {d : ℕ} (z : Fin d → ℝ) :
    maxCoordProxy z = Finset.univ.fold max 0 z :=
  rfl

/-- `maxCoordProxy z` is always nonnegative. -/
theorem maxCoordProxy_nonneg {d : ℕ} (z : Fin d → ℝ) : 0 ≤ maxCoordProxy z := by
  rw [maxCoordProxy, Finset.le_fold_max]
  exact Or.inl le_rfl

/-- When `0 < d` and all coordinates of `z` are nonnegative, `maxCoordProxy z` agrees with
`Finset.univ.sup' _ z`. -/
theorem maxCoordProxy_eq_sup' {d : ℕ} (hd : 0 < d) {z : Fin d → ℝ} (hz : ∀ i, 0 ≤ z i) :
    maxCoordProxy z =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)) z := by
  apply le_antisymm
  · rw [maxCoordProxy, Finset.fold_max_le]
    refine ⟨?_, fun i hi ↦ Finset.le_sup' z hi⟩
    exact (hz ⟨0, hd⟩).trans (Finset.le_sup' z (Finset.mem_univ ⟨0, hd⟩))
  · rw [Finset.sup'_le_iff]
    intro i hi
    rw [maxCoordProxy, Finset.le_fold_max]
    exact Or.inr ⟨i, hi, le_rfl⟩

/-- Every nonnegative coordinate `z i` is bounded above by `maxCoordProxy z`. -/
theorem le_maxCoordProxy {d : ℕ} {z : Fin d → ℝ} (hz : ∀ i, 0 ≤ z i) (i : Fin d) :
    z i ≤ maxCoordProxy z := by
  rw [maxCoordProxy_eq_sup' (Fin.pos i) hz]
  exact Finset.le_sup' z (Finset.mem_univ i)

/-- If every coordinate of `z` is at most `1`, then `maxCoordProxy z ≤ 1`. -/
theorem maxCoordProxy_le_one {d : ℕ} {z : Fin d → ℝ} (hz : ∀ i, z i ≤ 1) :
    maxCoordProxy z ≤ 1 := by
  rw [maxCoordProxy, Finset.fold_max_le]
  exact ⟨zero_le_one, fun i _ ↦ hz i⟩

private theorem measurable_maxCoordProxy {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {Z : Ω → Fin d → ℝ} (hZ : ∀ i, Measurable (fun ω ↦ Z ω i)) :
    Measurable (fun ω ↦ maxCoordProxy (Z ω)) := by
  suffices ∀ s : Finset (Fin d), Measurable (fun ω ↦ s.fold max 0 (Z ω)) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.fold_insert hi]
    exact (hZ i).max ih

private theorem cosh_strictMonoOn_nonneg : StrictMonoOn Real.cosh (Set.Ici 0) := by
  intro x hx y _ hxy
  have hsinh_pos : ∀ c : ℝ, 0 < c → 0 < Real.sinh c := by
    intro c hc
    rw [Real.sinh_eq]
    have : Real.exp (-c) < Real.exp c := Real.exp_lt_exp.mpr (by linarith)
    linarith
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope Real.cosh Real.sinh hxy
    Real.continuous_cosh.continuousOn (fun c _ ↦ Real.hasDerivAt_cosh c)
  have hc_pos : 0 < Real.sinh c := hsinh_pos c (lt_of_le_of_lt hx hc_mem.1)
  have hslope : 0 < (Real.cosh y - Real.cosh x) / (y - x) := hc ▸ hc_pos
  rw [div_pos_iff] at hslope
  rcases hslope with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Abstract random-variance sub-Gaussian discrepancy existence principle: if `W` is a `d`-vector
random variable whose coordinates satisfy `E[exp (lam * W_i - lam ^ 2 * Z_i / 2)] ≤ 1` for
nonnegative variance proxies `Z_i ∈ [0, 1]` with `∑_i Z_i ≤ That`, then there exists a sample point
`ω : Ω` such that
`‖W ω‖ ≤ 2 * max 1 (√(2 * E[maxCoordProxy Z]) * √(log E[That]))`. -/
theorem exists_norm_le_of_subgaussian_proxy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} (W Z : Ω → Fin d → ℝ) (That : Ω → ℝ)
    (hW : ∀ i, Measurable (fun ω ↦ W ω i)) (hZ : ∀ i, Measurable (fun ω ↦ Z ω i))
    (hZ0 : ∀ ω i, 0 ≤ Z ω i) (hZ1 : ∀ ω i, Z ω i ≤ 1) (hT0 : ∀ ω, 0 ≤ That ω)
    (hTint : Integrable That μ) (hsum : ∀ ω, ∑ i : Fin d, Z ω i ≤ That ω)
    (hmgf : ∀ (i : Fin d) (lam : ℝ),
      Integrable (fun ω ↦ Real.exp (lam * W ω i - lam ^ 2 * Z ω i / 2)) μ ∧
        ∫ ω, Real.exp (lam * W ω i - lam ^ 2 * Z ω i / 2) ∂μ ≤ 1) :
    ∃ ω : Ω, ‖W ω‖ ≤
      2 * max 1 (√(2 * ∫ ω, maxCoordProxy (Z ω) ∂μ) * √(Real.log (∫ ω, That ω ∂μ))) := by
  let M : ℝ := ∫ ω, maxCoordProxy (Z ω) ∂μ
  let EThat : ℝ := ∫ ω, That ω ∂μ
  let C : ℝ := 2 * max 1 (√(2 * M) * √(Real.log EThat))
  have hC_ge_two : 2 ≤ C := by
    dsimp [C]; linarith [le_max_left (1 : ℝ) (√(2 * M) * √(Real.log EThat))]
  have hC_pos : 0 < C := by linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨ω₀⟩ : Nonempty Ω := by
      by_contra h_empty; rw [not_nonempty_iff] at h_empty
      have h1 : μ Set.univ = 1 := measure_univ
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty] at h1
      exact zero_ne_one h1
    exact ⟨ω₀, (pi_norm_le_iff_of_nonneg hC_pos.le).mpr fun i ↦ Fin.elim0 i⟩
  have hZi_int : ∀ i : Fin d, Integrable (fun ω ↦ Z ω i) μ := fun i ↦
    (integrable_const (1 : ℝ)).mono' (hZ i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hZ0 ω i)]; exact hZ1 ω i)
  have hmax_int : Integrable (fun ω ↦ maxCoordProxy (Z ω)) μ :=
    (integrable_const (1 : ℝ)).mono' (measurable_maxCoordProxy hZ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (maxCoordProxy_nonneg (Z ω))]; exact maxCoordProxy_le_one (hZ1 ω))
  have hM_nonneg : 0 ≤ M := integral_nonneg fun ω ↦ maxCoordProxy_nonneg (Z ω)
  have hEThat_nonneg : 0 ≤ EThat := integral_nonneg hT0
  by_contra! h_contra
  let A : Fin d → Set Ω := fun i ↦ {ω | C < |W ω i| ∧ ∀ j : Fin d, j < i → |W ω j| ≤ C}
  have hA_meas : ∀ i : Fin d, MeasurableSet (A i) := fun i ↦ by
    have h1 : MeasurableSet {ω | C < |W ω i|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hW i))
    have h2 : {ω | ∀ j : Fin d, j < i → |W ω j| ≤ C} =
        ⋂ j : Fin d, ⋂ (_ : j < i), {ω | |W ω j| ≤ C} := by ext ω; simp
    refine h1.inter (h2 ▸ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_)
    exact measurableSet_le (continuous_abs.measurable.comp (hW j)) measurable_const
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d))) A := by
    intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro ω hωi hωj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (hωj.2 i hlt) (not_le.mpr hωi.1)
    · exact hij rfl
    · exact absurd (hωi.2 j hgt) (not_le.mpr hωj.1)
  have hA_union : (⋃ i ∈ (Finset.univ : Finset (Fin d)), A i) = Set.univ := by
    ext ω; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
    have hgt : ¬ ‖W ω‖ ≤ C := not_le.mpr (h_contra ω)
    rw [pi_norm_le_iff_of_nonneg hC_pos.le] at hgt; push Not at hgt
    obtain ⟨i₀, hi₀⟩ := hgt
    have hex : ∃ k : ℕ, ∃ hk : k < d, C < |W ω ⟨k, hk⟩| :=
      ⟨i₀.1, i₀.2, by simpa [Real.norm_eq_abs] using hi₀⟩
    classical
    obtain ⟨hk₀, hk₀_gt⟩ := Nat.find_spec hex
    refine ⟨⟨Nat.find hex, hk₀⟩, hk₀_gt, fun j hj ↦ ?_⟩
    by_contra! hj_gt; exact Nat.find_min hex hj ⟨j.2, hj_gt⟩
  have hsum_prob : ∑ i : Fin d, μ.real (A i) = 1 := by
    have hu := measureReal_biUnion_finset hA_disj (fun i _ ↦ hA_meas i) (μ := μ)
    rw [hA_union, probReal_univ] at hu; exact hu.symm
  have hmain_lam : ∀ lam : ℝ, 0 < lam →
      Real.exp (-(lam ^ 2 * M / 2)) ≤ lam ^ 2 * EThat / (2 * (Real.cosh (C * lam) - 1)) := by
    intro lam hlam
    have hClam_pos : 0 < C * lam := mul_pos hC_pos hlam
    have hcosh_sub_pos : 0 < Real.cosh (C * lam) - 1 := by
      have := cosh_strictMonoOn_nonneg (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hClam_pos.le hClam_pos
      simpa using this
    let f : Fin d → Ω → ℝ := fun i ω ↦ -(lam ^ 2 * Z ω i / 2)
    have hf_int : ∀ i : Fin d, Integrable (f i) μ := fun i ↦
      ((hZi_int i).const_mul (-(lam ^ 2 / 2))).congr
        (Filter.Eventually.of_forall fun ω ↦ by dsimp [f]; ring)
    have hexp_f_int : ∀ i : Fin d, Integrable (fun ω ↦ Real.exp (f i ω)) μ :=
      fun i ↦ integrable_exp_neg_sq_mul μ (fun ω ↦ hZ0 ω i) (hZi_int i) lam
    let p : Fin d → ℝ := fun i ↦ ⨍ ω in A i, f i ω ∂μ
    have hset_jensen : ∀ i : Fin d,
        μ.real (A i) * Real.exp (p i) ≤ ∫ ω in A i, Real.exp (f i ω) ∂μ := fun i ↦ by
      by_cases hμ0 : μ (A i) = 0
      · simp [measureReal_def, hμ0, Measure.restrict_eq_zero.mpr hμ0]
      · have hne_top : μ (A i) ≠ ∞ := measure_ne_top μ (A i)
        have hjen := convexOn_exp.map_set_average_le continuous_exp.continuousOn isClosed_univ
          hμ0 hne_top (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
          (hf_int i).integrableOn (hexp_f_int i).integrableOn
        have hsmul := measure_smul_setAverage (fun ω ↦ Real.exp (f i ω)) hne_top
        rw [smul_eq_mul] at hsmul
        exact (mul_le_mul_of_nonneg_left hjen measureReal_nonneg).trans_eq hsmul
    have hdisc_jensen : Real.exp (∑ i : Fin d, μ.real (A i) * p i) ≤
        ∑ i : Fin d, μ.real (A i) * Real.exp (p i) := by
      simpa [smul_eq_mul] using convexOn_exp.map_sum_le (t := Finset.univ)
        (w := fun i ↦ μ.real (A i)) (p := p) (fun i _ ↦ measureReal_nonneg) hsum_prob
        (fun i _ ↦ Set.mem_univ _)
    have hsum_wp : ∑ i : Fin d, μ.real (A i) * p i =
        -(lam ^ 2 / 2) * ∑ i : Fin d, ∫ ω in A i, Z ω i ∂μ := by
      calc
        ∑ i : Fin d, μ.real (A i) * p i = ∑ i : Fin d, ∫ ω in A i, f i ω ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ by
            simpa [smul_eq_mul] using measure_smul_setAverage (f i) (measure_ne_top μ (A i))
        _ = ∑ i : Fin d, -(lam ^ 2 / 2) * ∫ ω in A i, Z ω i ∂μ :=
          Finset.sum_congr rfl fun i _ ↦ by
            have : f i = fun ω ↦ -(lam ^ 2 / 2) * Z ω i := by ext ω; dsimp [f]; ring
            rw [this, integral_const_mul]
        _ = -(lam ^ 2 / 2) * ∑ i : Fin d, ∫ ω in A i, Z ω i ∂μ := (Finset.mul_sum ..).symm
    have hsum_Z_le_M : ∑ i : Fin d, ∫ ω in A i, Z ω i ∂μ ≤ M := by
      calc
        ∑ i : Fin d, ∫ ω in A i, Z ω i ∂μ ≤ ∑ i : Fin d, ∫ ω in A i, maxCoordProxy (Z ω) ∂μ :=
          Finset.sum_le_sum fun i _ ↦ integral_mono (hZi_int i).integrableOn hmax_int.integrableOn
            (fun ω ↦ le_maxCoordProxy (hZ0 ω) i)
        _ = ∫ ω in ⋃ i ∈ (Finset.univ : Finset (Fin d)), A i, maxCoordProxy (Z ω) ∂μ :=
          (integral_biUnion_finset (Finset.univ : Finset (Fin d)) (fun i _ ↦ hA_meas i) hA_disj
            (fun i _ ↦ hmax_int.integrableOn)).symm
        _ = M := by rw [hA_union, Measure.restrict_univ]
    have hexp_M_le : Real.exp (-(lam ^ 2 * M / 2)) ≤
        Real.exp (∑ i : Fin d, μ.real (A i) * p i) := by
      rw [hsum_wp]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam])
    have hupper_i : ∀ i : Fin d, ∫ ω in A i, Real.exp (f i ω) ∂μ ≤
        (lam ^ 2 * (∫ ω, Z ω i ∂μ) / 2) / (Real.cosh (C * lam) - 1) := fun i ↦ by
      have hg_int : Integrable (fun ω ↦ (Real.cosh (lam * W ω i) - 1) * Real.exp (f i ω)) μ :=
        ((integrable_cosh_mul_exp μ (hmgf i) lam).sub (hexp_f_int i)).congr
          (Filter.Eventually.of_forall fun ω ↦ by simp only [Pi.sub_apply, f]; ring)
      have hg_nonneg : ∀ ω, 0 ≤ (Real.cosh (lam * W ω i) - 1) * Real.exp (f i ω) := fun ω ↦
        mul_nonneg (le_trans (by positivity) (cosh_sub_one_ge_sq_div_two (lam * W ω i)))
          (Real.exp_pos _).le
      have hset_le : (Real.cosh (C * lam) - 1) * ∫ ω in A i, Real.exp (f i ω) ∂μ ≤
          ∫ ω in A i, (Real.cosh (lam * W ω i) - 1) * Real.exp (f i ω) ∂μ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on ((hexp_f_int i).integrableOn.const_mul _) hg_int.integrableOn
          (hA_meas i) (fun ω hω ↦ ?_)
        have hlt_abs : C * lam < |lam * W ω i| := by
          rw [abs_mul, abs_of_pos hlam]; nlinarith [hω.1]
        have hcosh_lt : Real.cosh (C * lam) < Real.cosh (lam * W ω i) := by
          simpa [Real.cosh_abs] using cosh_strictMonoOn_nonneg hClam_pos.le (abs_nonneg _) hlt_abs
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      rw [le_div_iff₀ hcosh_sub_pos, mul_comm]
      exact hset_le.trans ((setIntegral_le_integral hg_int
        (Filter.Eventually.of_forall hg_nonneg)).trans
        (integral_cosh_sub_one_mul_exp_le_half_sq μ (fun ω ↦ hZ0 ω i) (hZi_int i) (hmgf i) lam))
    have hsum_EZ : ∑ i : Fin d, ∫ ω, Z ω i ∂μ ≤ EThat := by
      rw [← integral_finsetSum Finset.univ (fun i _ ↦ hZi_int i)]
      exact integral_mono (integrable_finsetSum Finset.univ (fun i _ ↦ hZi_int i)) hTint hsum
    calc
      Real.exp (-(lam ^ 2 * M / 2)) ≤ Real.exp (∑ i : Fin d, μ.real (A i) * p i) := hexp_M_le
      _ ≤ ∑ i : Fin d, μ.real (A i) * Real.exp (p i) := hdisc_jensen
      _ ≤ ∑ i : Fin d, ∫ ω in A i, Real.exp (f i ω) ∂μ := Finset.sum_le_sum fun i _ ↦ hset_jensen i
      _ ≤ ∑ i : Fin d, (lam ^ 2 * (∫ ω, Z ω i ∂μ) / 2) / (Real.cosh (C * lam) - 1) :=
          Finset.sum_le_sum fun i _ ↦ hupper_i i
      _ = (lam ^ 2 / (2 * (Real.cosh (C * lam) - 1))) * ∑ i : Fin d, ∫ ω, Z ω i ∂μ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [div_div]; ring
      _ ≤ (lam ^ 2 / (2 * (Real.cosh (C * lam) - 1))) * EThat :=
          mul_le_mul_of_nonneg_left hsum_EZ (by positivity)
      _ = lam ^ 2 * EThat / (2 * (Real.cosh (C * lam) - 1)) := by ring
  rcases eq_or_lt_of_le hEThat_nonneg with hE0 | hE_pos
  · have h1 := hmain_lam 1 one_pos
    rw [← hE0, mul_zero, zero_div] at h1; linarith [Real.exp_pos (-(1 ^ 2 * M / 2))]
  · have hstrict_lam : ∀ lam : ℝ, 0 < lam →
        Real.exp (C * lam / 2 - lam ^ 2 * M / 2) < EThat := fun lam hlam ↦ by
      have hdiv_lt := div_lt_div_of_pos_left (by positivity : 0 < lam ^ 2 * EThat) (by positivity)
        (two_mul_cosh_sub_one_gt_sq_mul_exp_half hC_ge_two hlam)
      have hsimp := mul_div_mul_left EThat (Real.exp (C * lam / 2)) (pow_ne_zero 2 hlam.ne')
      have hlt := (hmain_lam lam hlam).trans_lt (hdiv_lt.trans_eq hsimp)
      rw [lt_div_iff₀ (Real.exp_pos _), ← Real.exp_add] at hlt
      convert hlt using 2; ring
    rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
    · let lam₀ : ℝ := 2 * (EThat + 1) / C
      have hbad := hstrict_lam lam₀ (by dsimp [lam₀]; positivity)
      have hexp_arg : C * lam₀ / 2 - lam₀ ^ 2 * M / 2 = EThat + 1 := by
        rw [← hM0]; dsimp [lam₀]; field_simp [hC_pos.ne']; ring
      rw [hexp_arg] at hbad; linarith [Real.add_one_le_exp (EThat + 1)]
    · let lam₀ : ℝ := C / (2 * M)
      have hbad := hstrict_lam lam₀ (by dsimp [lam₀]; positivity)
      have hexp_arg : C * lam₀ / 2 - lam₀ ^ 2 * M / 2 = C ^ 2 / (8 * M) := by
        dsimp [lam₀]; field_simp [hM_pos.ne']; ring
      rw [hexp_arg] at hbad
      rcases le_or_gt EThat 1 with hE_le_one | hE_gt_one
      · linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < C ^ 2 / (8 * M))]
      · have hlog_pos : 0 < Real.log EThat := Real.log_pos hE_gt_one
        have hlog_lt : C ^ 2 / (8 * M) < Real.log EThat :=
          Real.log_exp (C ^ 2 / (8 * M)) ▸ Real.log_lt_log (Real.exp_pos _) hbad
        have hC_sq_lt : C ^ 2 < 8 * M * Real.log EThat :=
          by linarith [(div_lt_iff₀ (by positivity : 0 < 8 * M)).mp hlog_lt]
        have hC_ge_sqrt : 2 * (√(2 * M) * √(Real.log EThat)) ≤ C := by
          dsimp [C]; exact mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity)
        have hsqrt_nonneg : 0 ≤ 2 * (√(2 * M) * √(Real.log EThat)) := by positivity
        have hC_sq_ge : 8 * M * Real.log EThat ≤ C ^ 2 := by
          calc
            8 * M * Real.log EThat = (2 * (√(2 * M) * √(Real.log EThat))) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlog_pos.le]; ring
            _ ≤ C ^ 2 := sq_le_sq' (by linarith) hC_ge_sqrt
        linarith

end Papers.arxiv_2404_03534
