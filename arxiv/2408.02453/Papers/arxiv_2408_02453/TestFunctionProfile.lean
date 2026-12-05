module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Melentijević, "Best constants in
   reverse Riesz-type inequalities for analytic and co-analytic projections", arXiv:2408.02453,
   https://arxiv.org/abs/2408.02453, DOI: https://doi.org/10.1016/j.jmaa.2025.129336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Test-Function Ratio and Radial Profile Analysis for Reverse Riesz Constants

This module formalizes under standard Lean axioms the two-variable algebraic test-function ratio
$T(\alpha, \beta)$ and one-variable radial profile $G_c(t)$ governing the sharp lower bounds for
reverse Riesz-type projection inequalities, together with the mid-angle boundary inequalities used
in the polar reduction:

1. **Two-variable test-function ratio $T(\alpha, \beta)$**:
   `rieszTestRatio`, boundary evaluations at $(0, 1)$, $(1, 0)$, and $(1, 1)$, explicit
   parametrizations at $((1 \mp t)/2, (1 \pm t)/2)$ for $t \in [0, 1]$, and reduction of the
   nonzero range of $T(\alpha, \beta)$ to the union of the two radial branches over $t \in [0, 1]$
   (`rieszTestRatio_mem_union_Icc`).
2. **Radial profile $G_c(t)$ and derivative numerator $\Psi_c(t)$**:
   `rieszRadialProfile`, `rieszRadialAux`, power-root relation to the test-function branches, and
   exact derivative formula (`hasDerivAt_rieszRadialProfile`) for $|c| < 1$ and $t > 0$.
3. **Trigonometric threshold inequalities**:
   `inv_sin_sq_le_self` ($\sin^{-2}(\pi / (2 p)) \le p$ for $1 < p \le 2$) and its dual
   `inv_cos_sq_le_div_sub_one` ($\cos^{-2}(\pi / (2 p)) \le p / (p - 1)$ for $p \ge 2$).
4. **Complete four-regime radial minimization, literal threshold counterexample, dual $p > 2$
   regime, and mid-angle inequalities**:
   * $1 < p \le 2$ and $s \ge \sin^{-2}(\pi / (2 p))$: global minimum of $G_{\cos(\pi/p)}$ on
     $[0, 1]$ at $t = 1$ (`rieszRadialProfile_one_le_small`), ratio optimality at $(0, 1)$
     (`rieszTestRatio_zero_one_le`), and the small-exponent mid-angle inequality
     (`rieszMidangleSmall_le_zero`).
   * $1 < p < 2$ and $1 < s < \sin^{-2}(\pi / (2 p))$: unique interior root $t_0 \in (0, 1)$ of
     $\Psi_{\cos(\pi/p)}$ (`existsUnique_rieszRadialAux_eq_zero_small`) and global minimization of
     $G_{\cos(\pi/p)}$ on $[0, 1]$ at $t_0$ (`rieszRadialProfile_min_of_root_small`), together with
     the formal disproof `not_forall_section2_case3_literal` of the literal printed threshold
     $\cos^{-2}(\pi / (2 p))$.
   * $1 < p$ and $0 < s \le 1$: monotonicity of $G_c$ and lower bound $1 \le G_{\cos(\pi/p)}(t)$ on
     $[0, 1]$ (`rieszRadialProfile_one_le_of_mem_Ioc`).
   * Dual $p > 2$ regime via $p' = p / (p - 1) \in (1, 2)$: `rieszRadialProfile_one_le_large`,
     `rieszTestRatio_one_zero_le`, `rieszMidangleLarge_le_zero`,
     `existsUnique_rieszRadialAux_eq_zero_large`, and `rieszRadialProfile_min_of_root_large`.

## Main declarations

* `rieszTestRatio`, `rieszTestRatio_def`, `rieszTestRatio_zero_one`, `rieszTestRatio_one_zero`,
  `rieszTestRatio_one_one`, `rieszTestRatio_sub_div_two`, `rieszTestRatio_add_div_two`,
  `exists_rieszTestRatio_eq_sub`, `exists_rieszTestRatio_eq_add`, `rieszTestRatio_mem_union_Icc`,
  `sqrt_add_cos_le_sqrt_sub_cos`.
* `rieszRadialProfile`, `rieszRadialProfile_def`, `rieszRadialAux`, `rieszRadialAux_def`,
  `rieszRadialProfile_zero`, `rieszRadialProfile_rpow_inv_two_mul`,
  `hasDerivAt_rieszRadialProfile`.
* `inv_sin_sq_le_self`, `inv_cos_sq_le_div_sub_one`.
* `rieszRadialProfile_one_le_small`, `rieszTestRatio_zero_one_le`, `rieszMidangleSmall_le_zero`,
  `existsUnique_rieszRadialAux_eq_zero_small`, `rieszRadialProfile_min_of_root_small`,
  `not_forall_section2_case3_literal`, `rieszRadialProfile_one_le_of_mem_Ioc`.
* `rieszRadialProfile_one_le_large`, `rieszTestRatio_one_zero_le`, `rieszMidangleLarge_le_zero`,
  `existsUnique_rieszRadialAux_eq_zero_large`, `rieszRadialProfile_min_of_root_large`.

## Source correspondence

In `main.tex` (`arXiv:2408.02453v1`):

* Section 2, lines 154–182: two-variable ratio $T(\alpha, \beta)$, reduction to $t \in [0, 1]$,
  and comparison of the $\pm 2 t \cos(\pi / p)$ branches — `rieszTestRatio`,
  `rieszTestRatio_zero_one`, `rieszTestRatio_one_zero`, `rieszTestRatio_one_one`,
  `exists_rieszTestRatio_eq_sub`, `exists_rieszTestRatio_eq_add`,
  `rieszTestRatio_mem_union_Icc`, `sqrt_add_cos_le_sqrt_sub_cos`.
* Section 2, lines 186–190: radial profile $G(t)$, derivative formula $G'(t)$, and numerator
  $\Psi(t)$ — `rieszRadialProfile`, `rieszRadialAux`, `hasDerivAt_rieszRadialProfile`.
* Section 2, cases 1)–2) (lines 191–198) and Section 4, $t = \pi - \pi / p$ boundary (line 342):
  `inv_sin_sq_le_self`, `rieszRadialProfile_one_le_small`, `rieszTestRatio_zero_one_le`,
  `rieszMidangleSmall_le_zero`.
* Section 2, case 3) (lines 199–202): `existsUnique_rieszRadialAux_eq_zero_small`,
  `rieszRadialProfile_min_of_root_small`.
* Section 2, case 4) (lines 204–205): `rieszRadialProfile_one_le_of_mem_Ioc`.
* Section 2, dual $p > 2$ reduction (lines 209–210) and Section 4, $t = \pi / p$ boundary
  (line 402): `inv_cos_sq_le_div_sub_one`, `rieszRadialProfile_one_le_large`,
  `rieszTestRatio_one_zero_le`, `rieszMidangleLarge_le_zero`,
  `existsUnique_rieszRadialAux_eq_zero_large`, `rieszRadialProfile_min_of_root_large`.

## Formalization Notes

In `main.tex`, Section 2, lines 191 and 199, the transition
threshold in cases 1) and 3) is printed as $1 / \cos^2(\pi / (2 p))$ instead of
$1 / \sin^2(\pi / (2 p))$; as shown immediately on lines 191 and 199, the sign condition on
$\Psi'(1) = s - 2 - s \cos(\pi / p) = s (1 - \cos(\pi / p)) - 2 = 2 s \sin^2(\pi / (2 p)) - 2$
switches at $s = 1 / \sin^2(\pi / (2 p)) \in (1, 2]$ rather than $1 / \cos^2(\pi / (2 p)) \ge 2$.
The theorem `not_forall_section2_case3_literal` disproves the literal printed root-existence claim
at $p = 3 / 2$, $s = 3 / 2$, while `rieszRadialProfile_one_le_small`,
`existsUnique_rieszRadialAux_eq_zero_small`, and `rieszRadialProfile_min_of_root_small` establish
the sharp repaired statements at threshold $\sin^{-2}(\pi / (2 p))$.
-/

public section

namespace Papers.arxiv_2408_02453

open Real Set

/-! ### 1. Calculus, Trigonometric, and Quadratic Preliminaries -/

private lemma monotoneOn_Icc_of_hasDerivAt {f : ℝ → ℝ} (f' : ℝ → ℝ) {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (hfc.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz ↦ hfd z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩)
    have hnonneg : 0 ≤ (f y - f x) / (y - x) :=
      hslope ▸ hf' c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
    rw [le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hnonneg
    linarith

private lemma antitoneOn_Icc_of_hasDerivAt {f : ℝ → ℝ} (f' : ℝ → ℝ) {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, f' x ≤ 0) : AntitoneOn f (Icc a b) := by
  have hmono := monotoneOn_Icc_of_hasDerivAt (f := fun x ↦ -f x) (fun x ↦ -f' x)
    hfc.neg (fun x hx ↦ (hfd x hx).neg) (fun x hx ↦ neg_nonneg.mpr (hf' x hx))
  exact fun x hx y hy hxy ↦ neg_le_neg_iff.mp (hmono hx hy hxy)

private lemma strictMonoOn_Icc_of_hasDerivAt_pos {f : ℝ → ℝ} (f' : ℝ → ℝ) {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, 0 < f' x) : StrictMonoOn f (Icc a b) := by
  intro x hx y hy hlt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (hfc.mono (Icc_subset_Icc hx.1 hy.2))
    (fun z hz ↦ hfd z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩)
  have hpos : 0 < (f y - f x) / (y - x) :=
    hslope ▸ hf' c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  rw [lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hpos
  linarith

private lemma strictAntiOn_Icc_of_hasDerivAt_neg {f : ℝ → ℝ} (f' : ℝ → ℝ) {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, f' x < 0) : StrictAntiOn f (Icc a b) := by
  intro x hx y hy hlt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (hfc.mono (Icc_subset_Icc hx.1 hy.2))
    (fun z hz ↦ hfd z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩)
  have hneg : (f y - f x) / (y - x) < 0 :=
    hslope ▸ hf' c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  rw [div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hneg
  linarith

private lemma convexOn_Icc_of_hasDerivAt2_nonneg {f : ℝ → ℝ} (f' f'' : ℝ → ℝ) {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 ≤ f'' x) : ConvexOn ℝ (Icc a b) f := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') (convex_Icc a b) hfc
    ?_ ?_ ?_
  · rw [interior_Icc]; exact fun x hx ↦ (hf' x hx).hasDerivWithinAt
  · rw [interior_Icc]; exact fun x hx ↦ (hf'' x hx).hasDerivWithinAt
  · rw [interior_Icc]; exact hpos

private lemma convexOn_le_secant_Icc {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hab : a < b) (hx : x ∈ Icc a b) :
    f x ≤ (b - x) / (b - a) * f a + (x - a) / (b - a) * f b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hw1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hba.le
  have hw2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have hw : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
  have hpt : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by
    field_simp; ring
  have h := hf.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hw1 hw2 hw
  simpa only [smul_eq_mul, hpt] using h

private lemma quad_pos {c : ℝ} (hc : |c| < 1) (t : ℝ) : 0 < 1 + t ^ 2 - 2 * t * c := by
  obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
  nlinarith [sq_nonneg (t - c)]

private lemma sin_pi_div_two_mul_pos {p : ℝ} (hp : 1 < p) :
    0 < Real.sin (Real.pi / (2 * p)) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have hp0 : 0 < 2 * p := by positivity
    rw [div_lt_iff₀ hp0]
    nlinarith [Real.pi_pos]

private lemma cos_pi_div_two_mul_pos {p : ℝ} (hp : 1 < p) :
    0 < Real.cos (Real.pi / (2 * p)) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < 2 * p)]
  · rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]

private lemma one_sub_cos_pi_div_eq {p : ℝ} (hp : p ≠ 0) :
    1 - Real.cos (Real.pi / p) = 2 * Real.sin (Real.pi / (2 * p)) ^ 2 := by
  have h2 : Real.pi / p = 2 * (Real.pi / (2 * p)) := by field_simp
  rw [h2, Real.cos_two_mul, Real.sin_sq]
  ring

private lemma one_add_cos_pi_div_eq {p : ℝ} (hp : p ≠ 0) :
    1 + Real.cos (Real.pi / p) = 2 * Real.cos (Real.pi / (2 * p)) ^ 2 := by
  have h2 : Real.pi / p = 2 * (Real.pi / (2 * p)) := by field_simp
  rw [h2, Real.cos_two_mul]
  ring

private lemma abs_cos_pi_div_lt_one {p : ℝ} (hp : 1 < p) :
    |Real.cos (Real.pi / p)| < 1 := by
  have hp0 : p ≠ 0 := by linarith
  have hsin : 0 < Real.sin (Real.pi / (2 * p)) ^ 2 := sq_pos_of_pos (sin_pi_div_two_mul_pos hp)
  have hcos : 0 < Real.cos (Real.pi / (2 * p)) ^ 2 := sq_pos_of_pos (cos_pi_div_two_mul_pos hp)
  rw [abs_lt]
  constructor
  · linarith [one_add_cos_pi_div_eq hp0]
  · linarith [one_sub_cos_pi_div_eq hp0]

private lemma cos_pi_div_nonpos {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    Real.cos (Real.pi / p) ≤ 0 := by
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hp2
  · have hle : Real.pi / p ≤ Real.pi := div_le_self Real.pi_pos.le hp1.le
    linarith [Real.pi_pos]

private lemma cos_pi_div_neg {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    Real.cos (Real.pi / p) < 0 := by
  apply Real.cos_neg_of_pi_div_two_lt_of_lt
  · rw [div_lt_div_iff₀ two_pos (by positivity)]
    nlinarith [Real.pi_pos]
  · have hlt : Real.pi / p < Real.pi := div_lt_self Real.pi_pos hp1
    linarith [Real.pi_pos]

private lemma cos_pi_div_pos {p : ℝ} (hp : 2 < p) :
    0 < Real.cos (Real.pi / p) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < p)]
  · rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]

/-! ### 2. Two-Variable Test-Function Ratio $T(\alpha, \beta)$ -/

/-- Two-variable ratio
$$T_{p,s}(\alpha, \beta) =
  \frac{(|\alpha + \beta|^s + |\alpha - \beta|^s)^{1/s}}
       {2 (\alpha^2 \cos^2(\pi / (2 p)) + \beta^2 \sin^2(\pi / (2 p)))^{1/2}}$$
describing the asymptotic projection-to-norm ratio of the boundary Hardy test family. -/
noncomputable def rieszTestRatio (p s α β : ℝ) : ℝ :=
  (|α + β| ^ s + |α - β| ^ s) ^ (1 / s) /
    (2 * (α ^ 2 * Real.cos (Real.pi / (2 * p)) ^ 2 +
      β ^ 2 * Real.sin (Real.pi / (2 * p)) ^ 2) ^ (1 / 2 : ℝ))

/-- Definitional formula for `rieszTestRatio`. -/
theorem rieszTestRatio_def (p s α β : ℝ) :
    rieszTestRatio p s α β =
      (|α + β| ^ s + |α - β| ^ s) ^ (1 / s) /
        (2 * (α ^ 2 * Real.cos (Real.pi / (2 * p)) ^ 2 +
          β ^ 2 * Real.sin (Real.pi / (2 * p)) ^ 2) ^ (1 / 2 : ℝ)) := by rfl

private lemma rieszTestRatio_denom_eq {p : ℝ} (hp : p ≠ 0) (α β : ℝ) :
    2 * (α ^ 2 * Real.cos (Real.pi / (2 * p)) ^ 2 +
      β ^ 2 * Real.sin (Real.pi / (2 * p)) ^ 2) ^ (1 / 2 : ℝ) =
      Real.sqrt ((α + β) ^ 2 + (α - β) ^ 2 +
        2 * (α + β) * (α - β) * Real.cos (Real.pi / p)) := by
  have hlhs : 2 * (α ^ 2 * Real.cos (Real.pi / (2 * p)) ^ 2 +
      β ^ 2 * Real.sin (Real.pi / (2 * p)) ^ 2) ^ (1 / 2 : ℝ) =
      Real.sqrt (4 * (α ^ 2 * Real.cos (Real.pi / (2 * p)) ^ 2 +
        β ^ 2 * Real.sin (Real.pi / (2 * p)) ^ 2)) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [hlhs]
  congr 1
  have hpi : Real.pi / p = 2 * (Real.pi / (2 * p)) := by field_simp
  rw [hpi, Real.cos_two_mul, Real.sin_sq]
  ring

/-- Reciprocal of `rieszTestRatio p s 0 1` for `1 < p`:
`(rieszTestRatio p s 0 1)⁻¹ = 2 ^ (1 - 1 / s) * sin (π / (2 * p))`. -/
theorem rieszTestRatio_zero_one {p s : ℝ} (hp : 1 < p) :
    (rieszTestRatio p s 0 1)⁻¹ = (2 : ℝ) ^ (1 - 1 / s) * Real.sin (Real.pi / (2 * p)) := by
  have hsin : 0 < Real.sin (Real.pi / (2 * p)) := sin_pi_div_two_mul_pos hp
  rw [rieszTestRatio_def]
  simp only [zero_add, zero_sub, abs_one, abs_neg, Real.one_rpow, sq, zero_mul, one_mul,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul_self hsin.le, one_add_one_eq_two, inv_div]
  rw [Real.rpow_sub two_pos, Real.rpow_one]
  ring

/-- Reciprocal of `rieszTestRatio p s 1 0` for `1 < p`:
`(rieszTestRatio p s 1 0)⁻¹ = 2 ^ (1 - 1 / s) * cos (π / (2 * p))`. -/
theorem rieszTestRatio_one_zero {p s : ℝ} (hp : 1 < p) :
    (rieszTestRatio p s 1 0)⁻¹ = (2 : ℝ) ^ (1 - 1 / s) * Real.cos (Real.pi / (2 * p)) := by
  have hcos : 0 < Real.cos (Real.pi / (2 * p)) := cos_pi_div_two_mul_pos hp
  rw [rieszTestRatio_def]
  simp only [add_zero, sub_zero, abs_one, Real.one_rpow, sq, zero_mul, one_mul,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul_self hcos.le, one_add_one_eq_two, inv_div]
  rw [Real.rpow_sub two_pos, Real.rpow_one]
  ring

/-- Evaluation `rieszTestRatio p s 1 1 = 1` for `0 < s`. -/
theorem rieszTestRatio_one_one {p s : ℝ} (hs : 0 < s) :
    rieszTestRatio p s 1 1 = 1 := by
  rw [rieszTestRatio_def]
  have h2 : |(1 : ℝ) + 1| ^ s + |(1 : ℝ) - 1| ^ s = (2 : ℝ) ^ s := by
    rw [one_add_one_eq_two, sub_self, abs_of_pos two_pos, abs_zero, Real.zero_rpow hs.ne',
      add_zero]
  have hsc : (1 : ℝ) ^ 2 * Real.cos (Real.pi / (2 * p)) ^ 2 +
      1 ^ 2 * Real.sin (Real.pi / (2 * p)) ^ 2 = 1 := by
    linear_combination Real.sin_sq_add_cos_sq (Real.pi / (2 * p))
  rw [h2, hsc, Real.one_rpow, mul_one, ← Real.rpow_mul zero_le_two,
    mul_one_div_cancel hs.ne', Real.rpow_one, div_self two_ne_zero]

/-- Explicit evaluation of `rieszTestRatio` along `((1 - t) / 2, (1 + t) / 2)` for `1 < p` and
`0 ≤ t`. -/
theorem rieszTestRatio_sub_div_two {p s t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    rieszTestRatio p s ((1 - t) / 2) ((1 + t) / 2) =
      (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p)) := by
  have hp0 : p ≠ 0 := by linarith
  rw [rieszTestRatio_def, rieszTestRatio_denom_eq hp0]
  have hsum : (1 - t) / 2 + (1 + t) / 2 = 1 := by ring
  have hdiff : (1 - t) / 2 - (1 + t) / 2 = -t := by ring
  rw [hsum, hdiff, abs_one, Real.one_rpow, abs_neg, abs_of_nonneg ht]
  congr 2
  ring

/-- Explicit evaluation of `rieszTestRatio` along `((1 + t) / 2, (1 - t) / 2)` for `1 < p` and
`0 ≤ t`. -/
theorem rieszTestRatio_add_div_two {p s t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    rieszTestRatio p s ((1 + t) / 2) ((1 - t) / 2) =
      (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p)) := by
  have hp0 : p ≠ 0 := by linarith
  rw [rieszTestRatio_def, rieszTestRatio_denom_eq hp0]
  have hsum : (1 + t) / 2 + (1 - t) / 2 = 1 := by ring
  have hdiff : (1 + t) / 2 - (1 - t) / 2 = t := by ring
  rw [hsum, hdiff, abs_one, Real.one_rpow, abs_of_nonneg ht]
  congr 2
  ring

/-- Realization of the `- 2 t cos (π / p)` branch of the test-function ratio at a nonzero pair
`(α, β)` with positive ratio for `1 < p` and `t ∈ [0, 1]`. -/
theorem exists_rieszTestRatio_eq_sub {p s t : ℝ} (hp : 1 < p) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ 0 < rieszTestRatio p s α β ∧
      rieszTestRatio p s α β =
        (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p)) := by
  refine ⟨(1 - t) / 2, (1 + t) / 2, Or.inr (by linarith [ht.1]), ?_,
    rieszTestRatio_sub_div_two hp ht.1⟩
  rw [rieszTestRatio_sub_div_two hp ht.1]
  have hnum : 0 < (1 + t ^ s) ^ (1 / s) :=
    Real.rpow_pos_of_pos (by linarith [Real.rpow_nonneg ht.1 s]) _
  have hden : 0 < Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p)) :=
    Real.sqrt_pos.mpr (quad_pos (abs_cos_pi_div_lt_one hp) t)
  exact div_pos hnum hden

/-- Realization of the `+ 2 t cos (π / p)` branch of the test-function ratio at a nonzero pair
`(α, β)` with positive ratio for `1 < p` and `t ∈ [0, 1]`. -/
theorem exists_rieszTestRatio_eq_add {p s t : ℝ} (hp : 1 < p) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ 0 < rieszTestRatio p s α β ∧
      rieszTestRatio p s α β =
        (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p)) := by
  refine ⟨(1 + t) / 2, (1 - t) / 2, Or.inl (by linarith [ht.1]), ?_,
    rieszTestRatio_add_div_two hp ht.1⟩
  rw [rieszTestRatio_add_div_two hp ht.1]
  have hnum : 0 < (1 + t ^ s) ^ (1 / s) :=
    Real.rpow_pos_of_pos (by linarith [Real.rpow_nonneg ht.1 s]) _
  have hq : 1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p) =
      1 + t ^ 2 - 2 * t * (-Real.cos (Real.pi / p)) := by ring
  have hden : 0 < Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p)) := by
    rw [hq]
    exact Real.sqrt_pos.mpr (quad_pos (by simpa using abs_cos_pi_div_lt_one hp) t)
  exact div_pos hnum hden

private lemma homogeneous_branch_reduction {c s u v : ℝ} (hs : 0 < s) (hu : u ≠ 0)
    (huv : |v| ≤ |u|) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (|u| ^ s + |v| ^ s) ^ (1 / s) / Real.sqrt (u ^ 2 + v ^ 2 + 2 * u * v * c) =
        (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 + 2 * t * c) ∨
      (|u| ^ s + |v| ^ s) ^ (1 / s) / Real.sqrt (u ^ 2 + v ^ 2 + 2 * u * v * c) =
        (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 - 2 * t * c) := by
  have hau : 0 < |u| := abs_pos.mpr hu
  let r := v / u
  have hv : v = u * r := (mul_div_cancel₀ v hu).symm
  have hr_le : |r| ≤ 1 := by
    rw [abs_div]
    exact (div_le_one hau).mpr huv
  refine ⟨|r|, ⟨abs_nonneg r, hr_le⟩, ?_⟩
  have hnum : (|u| ^ s + |v| ^ s) ^ (1 / s) = |u| * (1 + |r| ^ s) ^ (1 / s) := by
    rw [hv, abs_mul, Real.mul_rpow hau.le (abs_nonneg r),
      show |u| ^ s + |u| ^ s * |r| ^ s = |u| ^ s * (1 + |r| ^ s) by ring,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hau.le, mul_one_div_cancel hs.ne', Real.rpow_one]
  have hden : Real.sqrt (u ^ 2 + v ^ 2 + 2 * u * v * c) =
      |u| * Real.sqrt (1 + r ^ 2 + 2 * r * c) := by
    rw [hv, show u ^ 2 + (u * r) ^ 2 + 2 * u * (u * r) * c =
        u ^ 2 * (1 + r ^ 2 + 2 * r * c) by ring,
      Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq_eq_abs]
  rw [hnum, hden, mul_div_mul_left _ _ hau.ne']
  rcases le_or_gt 0 r with hr0 | hr0
  · left
    rw [abs_of_nonneg hr0]
  · right
    rw [abs_of_neg hr0]
    congr 2
    ring

/-- Every value of `rieszTestRatio p s α β` at a nonzero pair `(α, β)` (`1 < p`, `0 < s`) lies in
the union of the two radial branches `(1 + t ^ s) ^ (1 / s) / √(1 + t ^ 2 ± 2 t cos (π / p))` over
`t ∈ [0, 1]`. -/
theorem rieszTestRatio_mem_union_Icc {p s α β : ℝ} (hp : 1 < p) (hs : 0 < s)
    (h : α ≠ 0 ∨ β ≠ 0) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      rieszTestRatio p s α β =
        (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p)) ∨
      rieszTestRatio p s α β =
        (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p)) := by
  have hp0 : p ≠ 0 := by linarith
  rw [rieszTestRatio_def, rieszTestRatio_denom_eq hp0]
  have huv_ne : α + β ≠ 0 ∨ α - β ≠ 0 := by
    rcases h with hα | hβ <;> by_contra! hh <;> [exact hα (by linarith); exact hβ (by linarith)]
  rcases le_total |α - β| |α + β| with hle | hle
  · have hu : α + β ≠ 0 := by
      rcases huv_ne with hu | hv
      · exact hu
      · exact fun hu0 ↦ hv (abs_eq_zero.mp (le_antisymm (by simpa [hu0] using hle) (abs_nonneg _)))
    exact homogeneous_branch_reduction hs hu hle
  · have hv : α - β ≠ 0 := by
      rcases huv_ne with hu | hv
      · exact fun hv0 ↦ hu (abs_eq_zero.mp (le_antisymm (by simpa [hv0] using hle) (abs_nonneg _)))
      · exact hv
    have hswap : (|α + β| ^ s + |α - β| ^ s) ^ (1 / s) /
        Real.sqrt ((α + β) ^ 2 + (α - β) ^ 2 + 2 * (α + β) * (α - β) * Real.cos (Real.pi / p)) =
        (|α - β| ^ s + |α + β| ^ s) ^ (1 / s) /
        Real.sqrt ((α - β) ^ 2 + (α + β) ^ 2 + 2 * (α - β) * (α + β) * Real.cos (Real.pi / p)) := by
      congr 1
      · rw [add_comm]
      · congr 1; ring
    rw [hswap]
    exact homogeneous_branch_reduction hs hv hle

/-- Branch comparison for `1 < p ≤ 2` and `0 ≤ t`: since `cos (π / p) ≤ 0`,
`√(1 + t ^ 2 + 2 t cos (π / p)) ≤ √(1 + t ^ 2 - 2 t cos (π / p))`. -/
theorem sqrt_add_cos_le_sqrt_sub_cos {p t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (ht : 0 ≤ t) :
    Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p)) ≤
      Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p)) := by
  apply Real.sqrt_le_sqrt
  nlinarith [cos_pi_div_nonpos hp1 hp2]

/-! ### 3. Radial Profile $G_c(t)$ and Derivative Numerator $\Psi_c(t)$ -/

/-- One-variable radial profile
$$G_c(t) = \frac{(1 + t^s)^2}{(1 + t^2 - 2 t c)^s}$$
equal to the $2 s$-th power of $(1 + t^s)^{1/s} / \sqrt{1 + t^2 - 2 t c}$. -/
noncomputable def rieszRadialProfile (c s t : ℝ) : ℝ :=
  (1 + t ^ s) ^ 2 / (1 + t ^ 2 - 2 * t * c) ^ s

/-- Definitional formula for `rieszRadialProfile`. -/
theorem rieszRadialProfile_def (c s t : ℝ) :
    rieszRadialProfile c s t = (1 + t ^ s) ^ 2 / (1 + t ^ 2 - 2 * t * c) ^ s := by rfl

/-- Auxiliary derivative numerator
$$\Psi_c(t) = t^{s - 1} - t + c (1 - t^s)$$
controlling the sign of $\frac{d}{dt} G_c(t)$ on $(0, 1)$. -/
noncomputable def rieszRadialAux (c s t : ℝ) : ℝ :=
  t ^ (s - 1) - t + c * (1 - t ^ s)

/-- Definitional formula for `rieszRadialAux`. -/
theorem rieszRadialAux_def (c s t : ℝ) :
    rieszRadialAux c s t = t ^ (s - 1) - t + c * (1 - t ^ s) := by rfl

/-- At `t = 0` with `0 < s`, `rieszRadialProfile c s 0 = 1`. -/
@[simp]
theorem rieszRadialProfile_zero (c : ℝ) {s : ℝ} (hs : 0 < s) :
    rieszRadialProfile c s 0 = 1 := by
  simp [rieszRadialProfile, Real.zero_rpow hs.ne']

/-- For `|c| < 1`, `0 < s`, and `0 ≤ t`, raising `rieszRadialProfile c s t` to `1 / (2 * s)`
recovers the radial test-function branch `(1 + t ^ s) ^ (1 / s) / √(1 + t ^ 2 - 2 * t * c)`. -/
theorem rieszRadialProfile_rpow_inv_two_mul {c s t : ℝ} (hc : |c| < 1) (hs : 0 < s)
    (ht : 0 ≤ t) :
    rieszRadialProfile c s t ^ (1 / (2 * s)) =
      (1 + t ^ s) ^ (1 / s) / Real.sqrt (1 + t ^ 2 - 2 * t * c) := by
  have hq : 0 < 1 + t ^ 2 - 2 * t * c := quad_pos hc t
  have h1t : 0 < 1 + t ^ s := by linarith [Real.rpow_nonneg ht s]
  rw [rieszRadialProfile_def, Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (1 + t ^ s) 2, ← Real.rpow_mul h1t.le,
    ← Real.rpow_mul hq.le, Real.sqrt_eq_rpow]
  congr 2 <;> · push_cast; field_simp [hs.ne']

/-- Exact derivative formula for `rieszRadialProfile c s` on `(0, ∞)` when `|c| < 1`:
`G_c'(t) = 2 * s * (1 + t ^ s) / (1 + t ^ 2 - 2 * t * c) ^ (s + 1) * rieszRadialAux c s t`. -/
theorem hasDerivAt_rieszRadialProfile {c s t : ℝ} (hc : |c| < 1) (ht : 0 < t) :
    HasDerivAt (rieszRadialProfile c s)
      (2 * s * (1 + t ^ s) / (1 + t ^ 2 - 2 * t * c) ^ (s + 1) * rieszRadialAux c s t) t := by
  set q := 1 + t ^ 2 - 2 * t * c
  have hq : 0 < q := quad_pos hc t
  have h_ts : HasDerivAt (fun x : ℝ ↦ 1 + x ^ s) (s * t ^ (s - 1)) t :=
    (Real.hasDerivAt_rpow_const (x := t) (p := s) (Or.inl ht.ne')).const_add 1
  have hu : HasDerivAt (fun x : ℝ ↦ (1 + x ^ s) ^ 2) (2 * (1 + t ^ s) * (s * t ^ (s - 1))) t := by
    convert (h_ts.fun_mul h_ts) using 1
    · ext x; ring
    · ring
  have h_quad : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2 - 2 * x * c) (2 * t - 2 * c) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
      convert ((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).const_add 1 using 1
      · ext x; simp [sq]
      · simp only [id]; ring
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x * c) (2 * c) t := by
      convert (hasDerivAt_id t).const_mul (2 * c) using 1
      · ext x; simp; ring
      · ring
    exact h1.sub h2
  have hv : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2 - 2 * x * c) ^ s)
      (q ^ (s - 1) * (s * (2 * t - 2 * c))) t := by
    have hr := h_quad.rpow_const (p := s) (Or.inl hq.ne')
    convert hr using 1
    ring
  have hdiv := hu.div hv (Real.rpow_pos_of_pos hq s).ne'
  refine hdiv.congr_deriv ?_
  have ht_pow : t ^ s = t ^ (s - 1) * t := by
    conv_lhs => rw [show s = s - 1 + 1 by ring, Real.rpow_add_one ht.ne']
  have hq_s : q ^ s = q ^ (s - 1) * q := by
    conv_lhs => rw [show s = s - 1 + 1 by ring, Real.rpow_add_one hq.ne']
  have hq_sq : (q ^ s) ^ 2 = q ^ (s - 1) * q ^ (s + 1) := by
    rw [← Real.rpow_natCast (q ^ s) 2, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
    congr 1
    push_cast
    ring
  have hq_sp1 : q ^ (s + 1) ≠ 0 := (Real.rpow_pos_of_pos hq (s + 1)).ne'
  have hq_sm1 : q ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hq (s - 1)).ne'
  rw [rieszRadialAux_def, hq_sq]
  conv_lhs => rw [hq_s]
  rw [ht_pow]
  field_simp [hq_sp1, hq_sm1]
  ring

private lemma continuousOn_rieszRadialProfile {c s : ℝ} (hc : |c| < 1) (hs : 0 < s) :
    ContinuousOn (rieszRadialProfile c s) (Icc 0 1) := by
  have hnum : ContinuousOn (fun t : ℝ ↦ (1 + t ^ s) ^ 2) (Icc 0 1) :=
    ((continuous_const.add (Real.continuous_rpow_const hs.le)).pow 2).continuousOn
  have hq_cont : Continuous fun t : ℝ ↦ 1 + t ^ 2 - 2 * t * c := by continuity
  have hden : ContinuousOn (fun t : ℝ ↦ (1 + t ^ 2 - 2 * t * c) ^ s) (Icc 0 1) :=
    (hq_cont.rpow_const fun t ↦ Or.inl (quad_pos hc t).ne').continuousOn
  exact hnum.div hden fun t _ ↦ (Real.rpow_pos_of_pos (quad_pos hc t) s).ne'

/-! ### 4. Trigonometric Threshold Inequalities -/

/-- For `1 < p ≤ 2`, `(sin (π / (2 * p)) ^ 2)⁻¹ ≤ p`. -/
theorem inv_sin_sq_le_self {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hsin : 0 < Real.sin (Real.pi / (2 * p)) ^ 2 := sq_pos_of_pos (sin_pi_div_two_mul_pos hp1)
  rw [inv_le_comm₀ hsin hp0]
  set x := 1 / p
  have hx1 : 1 / 2 ≤ x := one_div_le_one_div_of_le hp0 hp2
  have hx2 : x ≤ 1 := div_le_one_of_le₀ hp1.le hp0.le
  have hx_mem : x ∈ Icc (1 / 2 : ℝ) 1 := ⟨hx1, hx2⟩
  have hangle : Real.pi / (2 * p) = Real.pi * x / 2 := by
    simp only [x]
    ring
  rw [hangle]
  let g : ℝ → ℝ := fun u ↦ u - (1 - Real.cos (Real.pi * u)) / 2
  let g' : ℝ → ℝ := fun u ↦ 1 - Real.pi / 2 * Real.sin (Real.pi * u)
  let g'' : ℝ → ℝ := fun u ↦ -(Real.pi ^ 2 / 2 * Real.cos (Real.pi * u))
  have hg_cont : ContinuousOn g (Icc (1 / 2 : ℝ) 1) := by fun_prop
  have hg' : ∀ u ∈ Ioo (1 / 2 : ℝ) 1, HasDerivAt g (g' u) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi u := by
      convert (hasDerivAt_id u).const_mul Real.pi using 1
      · ext y; simp
      · ring
    have hsub : HasDerivAt (fun y : ℝ ↦ (1 - Real.cos (Real.pi * y)) / 2)
        (Real.pi / 2 * Real.sin (Real.pi * u)) u := by
      convert (hlin.cos.const_sub 1).div_const 2 using 1
      ring
    exact (hasDerivAt_id u).sub hsub
  have hg'' : ∀ u ∈ Ioo (1 / 2 : ℝ) 1, HasDerivAt g' (g'' u) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi u := by
      convert (hasDerivAt_id u).const_mul Real.pi using 1
      · ext y; simp
      · ring
    have hmul : HasDerivAt (fun y : ℝ ↦ Real.pi / 2 * Real.sin (Real.pi * y))
        (Real.pi ^ 2 / 2 * Real.cos (Real.pi * u)) u := by
      convert hlin.sin.const_mul (Real.pi / 2) using 1
      ring
    exact hmul.const_sub 1
  have hg''_nonneg : ∀ u ∈ Ioo (1 / 2 : ℝ) 1, 0 ≤ g'' u := fun u hu ↦ by
    have hcos_np : Real.cos (Real.pi * u) ≤ 0 := by
      apply Real.cos_nonpos_of_pi_div_two_le_of_le
      · nlinarith [Real.pi_pos, hu.1]
      · nlinarith [Real.pi_pos, hu.2]
    have hsq : 0 ≤ Real.pi ^ 2 / 2 := by positivity
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hsq hcos_np)
  have hconv := convexOn_Icc_of_hasDerivAt2_nonneg g' g'' hg_cont hg' hg'' hg''_nonneg
  have hsec := convexOn_le_secant_Icc hconv (by norm_num : (1 / 2 : ℝ) < 1) hx_mem
  have hg_half : g (1 / 2) = 0 := by
    simp only [g, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    norm_num
  have hg_one : g 1 = 0 := by
    simp [g, Real.cos_pi]
  rw [hg_half, hg_one, mul_zero, mul_zero, add_zero] at hsec
  have hsin_sq : Real.sin (Real.pi * x / 2) ^ 2 = (1 - Real.cos (Real.pi * x)) / 2 := by
    have h2 : Real.pi * x = 2 * (Real.pi * x / 2) := by ring
    rw [Real.sin_sq]
    conv_rhs => rw [h2, Real.cos_two_mul]
    ring
  rw [hsin_sq]
  have hgx : g x = 1 / p - (1 - Real.cos (Real.pi * x)) / 2 := rfl
  rw [one_div] at hgx
  linarith

/-- Dual threshold inequality: for `2 ≤ p`, `(cos (π / (2 * p)) ^ 2)⁻¹ ≤ p / (p - 1)`. -/
theorem inv_cos_sq_le_div_sub_one {p : ℝ} (hp : 2 ≤ p) :
    (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ p / (p - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  set q := p / (p - 1)
  have hq1 : 1 < q := (one_lt_div hp1).mpr (by linarith)
  have hq2 : q ≤ 2 := (div_le_iff₀ hp1).mpr (by linarith)
  have hangle : Real.pi / (2 * q) = Real.pi / 2 - Real.pi / (2 * p) := by
    simp only [q]
    field_simp [hp1.ne', (by linarith : p ≠ 0)]
  have hsc : Real.sin (Real.pi / (2 * q)) = Real.cos (Real.pi / (2 * p)) := by
    rw [hangle, Real.sin_pi_div_two_sub]
  simpa only [hsc] using inv_sin_sq_le_self hq1 hq2

/-! ### 5. Four-Regime Analysis of $\Psi_c(t)$ and $G_c(t)$ -/

private noncomputable def rieszRadialAuxDeriv1 (c s t : ℝ) : ℝ :=
  (s - 1) * t ^ (s - 2) - 1 - c * s * t ^ (s - 1)

private noncomputable def rieszRadialAuxDeriv2 (c s t : ℝ) : ℝ :=
  (s - 1) * t ^ (s - 3) * (s - 2 - c * s * t)

private lemma hasDerivAt_rieszRadialAux {c s t : ℝ} (ht : 0 < t) :
    HasDerivAt (rieszRadialAux c s) (rieszRadialAuxDeriv1 c s t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (s - 1)) ((s - 1) * t ^ (s - 2)) t :=
    (Real.hasDerivAt_rpow_const (x := t) (p := s - 1) (Or.inl ht.ne')).congr_deriv
      (by rw [show s - 1 - 1 = s - 2 by ring])
  have h2 : HasDerivAt (fun x : ℝ ↦ c * (1 - x ^ s)) (-c * s * t ^ (s - 1)) t := by
    have hr := Real.hasDerivAt_rpow_const (x := t) (p := s) (Or.inl ht.ne')
    exact ((hr.const_sub 1).const_mul c).congr_deriv (by ring)
  exact ((h1.sub (hasDerivAt_id t)).add h2).congr_deriv (by rw [rieszRadialAuxDeriv1]; ring)

private lemma hasDerivAt_rieszRadialAuxDeriv1 {c s t : ℝ} (ht : 0 < t) :
    HasDerivAt (rieszRadialAuxDeriv1 c s) (rieszRadialAuxDeriv2 c s t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (s - 1) * x ^ (s - 2))
      ((s - 1) * ((s - 2) * t ^ (s - 3))) t :=
    ((Real.hasDerivAt_rpow_const (x := t) (p := s - 2) (Or.inl ht.ne')).const_mul
      (s - 1)).congr_deriv (by rw [show s - 2 - 1 = s - 3 by ring])
  have h2 : HasDerivAt (fun x : ℝ ↦ c * s * x ^ (s - 1))
      (c * s * ((s - 1) * t ^ (s - 2))) t :=
    ((Real.hasDerivAt_rpow_const (x := t) (p := s - 1) (Or.inl ht.ne')).const_mul
      (c * s)).congr_deriv (by rw [show s - 1 - 1 = s - 2 by ring])
  have hpow : t ^ (s - 2) = t ^ (s - 3) * t := by
    conv_lhs => rw [show s - 2 = s - 3 + 1 by ring, Real.rpow_add_one ht.ne']
  exact ((h1.sub_const 1).sub h2).congr_deriv (by rw [rieszRadialAuxDeriv2, hpow]; ring)

private lemma continuousOn_rieszRadialAux_of_one_lt {c s : ℝ} (hs : 1 < s) :
    ContinuousOn (rieszRadialAux c s) (Icc 0 1) := by
  have hs1 : 0 ≤ s - 1 := by linarith
  have hs0 : 0 ≤ s := by linarith
  exact (((Real.continuous_rpow_const hs1).sub continuous_id).add
    (continuous_const.mul (continuous_const.sub (Real.continuous_rpow_const hs0)))).continuousOn

private lemma continuousOn_rieszRadialAuxDeriv1 {c s a b : ℝ} (ha : 0 < a) :
    ContinuousOn (rieszRadialAuxDeriv1 c s) (Icc a b) := by
  have hne : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx ↦ (lt_of_lt_of_le ha hx.1).ne'
  have hc1 : ContinuousOn (fun x : ℝ ↦ (s - 1) * x ^ (s - 2)) (Icc a b) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hne x hx))
  have hc2 : ContinuousOn (fun x : ℝ ↦ c * s * x ^ (s - 1)) (Icc a b) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hne x hx))
  exact (hc1.sub continuousOn_const).sub hc2

private lemma rieszRadialAux_zero_of_one_lt {c s : ℝ} (hs : 1 < s) :
    rieszRadialAux c s 0 = c := by
  have hs1 : s - 1 ≠ 0 := by linarith
  have hs0 : s ≠ 0 := by linarith
  simp [rieszRadialAux, Real.zero_rpow hs1, Real.zero_rpow hs0]

private lemma rieszRadialAux_one (c s : ℝ) :
    rieszRadialAux c s 1 = 0 := by
  simp [rieszRadialAux]

private lemma rieszRadialAux_nonpos_of_threshold {c s t : ℝ} (hc1 : -1 < c) (hc0 : c ≤ 0)
    (hs : 2 / (1 - c) ≤ s) (ht : t ∈ Ioo (0 : ℝ) 1) :
    rieszRadialAux c s t ≤ 0 := by
  have h1mc : 0 < 1 - c := by linarith
  have hs_gt1 : 1 < s := by
    have hgt : 1 < 2 / (1 - c) := (one_lt_div h1mc).mpr (by linarith)
    exact hgt.trans_le hs
  have hthresh : 2 ≤ s * (1 - c) := (div_le_iff₀ h1mc).mp hs
  rcases le_or_gt 2 s with hs2 | hs2
  · have hconv : ConvexOn ℝ (Icc 0 1) (rieszRadialAux c s) := by
      refine convexOn_Icc_of_hasDerivAt2_nonneg (rieszRadialAuxDeriv1 c s)
        (rieszRadialAuxDeriv2 c s) (continuousOn_rieszRadialAux_of_one_lt hs_gt1)
        (fun x hx ↦ hasDerivAt_rieszRadialAux hx.1)
        (fun x hx ↦ hasDerivAt_rieszRadialAuxDeriv1 hx.1) (fun x hx ↦ ?_)
      have h1 : 0 ≤ s - 1 := by linarith
      have h2 : 0 ≤ x ^ (s - 3) := Real.rpow_nonneg hx.1.le _
      have h3 : 0 ≤ s - 2 - c * s * x := by
        have hcsx : c * s * x ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc0 (by linarith)) hx.1.le
        linarith
      exact mul_nonneg (mul_nonneg h1 h2) h3
    have hsec := convexOn_le_secant_Icc hconv zero_lt_one ⟨ht.1.le, ht.2.le⟩
    rw [rieszRadialAux_zero_of_one_lt hs_gt1, rieszRadialAux_one] at hsec
    have h1mt : 0 ≤ 1 - t := by linarith [ht.2]
    have hprod : (1 - t) / (1 - 0) * c + (t - 0) / (1 - 0) * 0 ≤ 0 := by
      simpa using mul_nonpos_of_nonneg_of_nonpos h1mt hc0
    exact hsec.trans hprod
  · have hc_neg : c < 0 := by
      rcases hc0.eq_or_lt with rfl | hlt
      · linarith
      · exact hlt
    have hsc_neg : s * c < 0 := mul_neg_of_pos_of_neg (zero_lt_one.trans hs_gt1) hc_neg
    set t₀ := (s - 2) / (s * c)
    have ht₀_pos : 0 < t₀ := div_pos_of_neg_of_neg (by linarith) hsc_neg
    have ht₀_le1 : t₀ ≤ 1 := by
      rw [div_le_iff_of_neg hsc_neg]
      linarith
    have hψ₁_t₀ : 0 ≤ rieszRadialAuxDeriv1 c s t₀ := by
      have hpow : t₀ ^ (s - 1) = t₀ ^ (s - 2) * t₀ := by
        conv_lhs => rw [show s - 1 = s - 2 + 1 by ring, Real.rpow_add_one ht₀_pos.ne']
      have hmul : c * s * t₀ = s - 2 := by
        simp only [t₀]
        field_simp [hc_neg.ne, (zero_lt_one.trans hs_gt1).ne']
      have hval : rieszRadialAuxDeriv1 c s t₀ = t₀ ^ (s - 2) - 1 := by
        rw [rieszRadialAuxDeriv1, hpow, show c * s * (t₀ ^ (s - 2) * t₀) =
          (c * s * t₀) * t₀ ^ (s - 2) by ring, hmul]
        ring
      rw [hval, sub_nonneg, show s - 2 = -(2 - s) by ring, Real.rpow_neg ht₀_pos.le]
      exact one_le_inv₀ (Real.rpow_pos_of_pos ht₀_pos _) |>.mpr
        (Real.rpow_le_one ht₀_pos.le ht₀_le1 (by linarith))
    have hψ₁_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ rieszRadialAuxDeriv1 c s x := fun x hx ↦ by
      rcases le_or_gt x t₀ with hxt₀ | hxt₀
      · have hanti : AntitoneOn (rieszRadialAuxDeriv1 c s) (Icc x t₀) := by
          refine antitoneOn_Icc_of_hasDerivAt (rieszRadialAuxDeriv2 c s)
            (continuousOn_rieszRadialAuxDeriv1 hx.1)
            (fun z hz ↦ hasDerivAt_rieszRadialAuxDeriv1 (lt_trans hx.1 hz.1))
            (fun z hz ↦ ?_)
          have hz_pos : 0 < z := lt_trans hx.1 hz.1
          have hlin : s - 2 - c * s * z < 0 := by
            have hlt : (s * c) * t₀ < (s * c) * z := mul_lt_mul_of_neg_left hz.2 hsc_neg
            have heq : (s * c) * t₀ = s - 2 := mul_div_cancel₀ (s - 2) hsc_neg.ne
            linarith
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (by linarith) (Real.rpow_nonneg hz_pos.le _)) hlin.le
        exact hψ₁_t₀.trans (hanti (left_mem_Icc.mpr hxt₀) (right_mem_Icc.mpr hxt₀) hxt₀)
      · have hmono : MonotoneOn (rieszRadialAuxDeriv1 c s) (Icc t₀ x) := by
          refine monotoneOn_Icc_of_hasDerivAt (rieszRadialAuxDeriv2 c s)
            (continuousOn_rieszRadialAuxDeriv1 ht₀_pos)
            (fun z hz ↦ hasDerivAt_rieszRadialAuxDeriv1 (lt_trans ht₀_pos hz.1))
            (fun z hz ↦ ?_)
          have hz_pos : 0 < z := lt_trans ht₀_pos hz.1
          have hlin : 0 < s - 2 - c * s * z := by
            have hlt : (s * c) * z < (s * c) * t₀ := mul_lt_mul_of_neg_left hz.1 hsc_neg
            have heq : (s * c) * t₀ = s - 2 := mul_div_cancel₀ (s - 2) hsc_neg.ne
            linarith
          exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hz_pos.le _)) hlin.le
        exact hψ₁_t₀.trans (hmono (left_mem_Icc.mpr hxt₀.le) (right_mem_Icc.mpr hxt₀.le) hxt₀.le)
    have hmono_aux := monotoneOn_Icc_of_hasDerivAt (rieszRadialAuxDeriv1 c s)
      (continuousOn_rieszRadialAux_of_one_lt hs_gt1)
      (fun x hx ↦ hasDerivAt_rieszRadialAux hx.1) hψ₁_nonneg
    simpa [rieszRadialAux_one] using hmono_aux ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2.le

private lemma rieszRadialProfile_one_le_of_threshold {c s t : ℝ} (hc1 : -1 < c) (hc0 : c ≤ 0)
    (hs : 2 / (1 - c) ≤ s) (ht : t ∈ Icc (0 : ℝ) 1) :
    rieszRadialProfile c s 1 ≤ rieszRadialProfile c s t := by
  have hc_abs : |c| < 1 := abs_lt.mpr ⟨hc1, by linarith⟩
  have h1mc : 0 < 1 - c := by linarith
  have hs_pos : 0 < s := by
    have : 0 < 2 / (1 - c) := by positivity
    linarith
  have hanti : AntitoneOn (rieszRadialProfile c s) (Icc 0 1) := by
    refine antitoneOn_Icc_of_hasDerivAt
      (fun x ↦ 2 * s * (1 + x ^ s) / (1 + x ^ 2 - 2 * x * c) ^ (s + 1) * rieszRadialAux c s x)
      (continuousOn_rieszRadialProfile hc_abs hs_pos)
      (fun x hx ↦ hasDerivAt_rieszRadialProfile hc_abs hx.1) (fun x hx ↦ ?_)
    have hfac : 0 ≤ 2 * s * (1 + x ^ s) / (1 + x ^ 2 - 2 * x * c) ^ (s + 1) := by
      have h1x : 0 ≤ 1 + x ^ s := by linarith [Real.rpow_nonneg hx.1.le s]
      have hqx : 0 < (1 + x ^ 2 - 2 * x * c) ^ (s + 1) :=
        Real.rpow_pos_of_pos (quad_pos hc_abs x) (s + 1)
      positivity
    exact mul_nonpos_of_nonneg_of_nonpos hfac (rieszRadialAux_nonpos_of_threshold hc1 hc0 hs hx)
  exact hanti ht ⟨zero_le_one, le_rfl⟩ ht.2

private lemma exists_root_and_min_of_lt_threshold {c s : ℝ} (hc1 : -1 < c) (hc0 : c < 0)
    (hs1 : 1 < s) (hs2 : s < 2 / (1 - c)) :
    ∃ t₀ ∈ Ioo (0 : ℝ) 1,
      rieszRadialAux c s t₀ = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) t₀, rieszRadialAux c s t < 0) ∧
      (∀ t ∈ Ioo t₀ 1, 0 < rieszRadialAux c s t) := by
  have h1mc : 0 < 1 - c := by linarith
  have hthresh : s * (1 - c) < 2 := (lt_div_iff₀ h1mc).mp hs2
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hs_lt2 : s < 2 := by nlinarith
  let u := (s - 1) / 2
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by simp only [u]; linarith
  let a := u ^ (1 / (2 - s))
  have ha0 : 0 < a := Real.rpow_pos_of_pos hu0 _
  have ha1 : a < 1 := Real.rpow_lt_one hu0.le hu1 (by positivity)
  have hψ₁_a : 0 < rieszRadialAuxDeriv1 c s a := by
    have hapow : a ^ (s - 2) = 2 / (s - 1) := by
      simp only [a, ← Real.rpow_mul hu0.le]
      have hexp : 1 / (2 - s) * (s - 2) = -1 := by field_simp [show 2 - s ≠ 0 by linarith]; ring
      rw [hexp, Real.rpow_neg_one]
      simp only [u]
      field_simp [show s - 1 ≠ 0 by linarith]
    have hterm1 : (s - 1) * a ^ (s - 2) = 2 := by
      rw [hapow]
      field_simp [show s - 1 ≠ 0 by linarith]
    have hterm2 : 0 < -c * s * a ^ (s - 1) := by
      have hnegc : 0 < -c := neg_pos.mpr hc0
      have hap : 0 < a ^ (s - 1) := Real.rpow_pos_of_pos ha0 _
      positivity
    rw [rieszRadialAuxDeriv1, hterm1]
    linarith
  have hψ₁_one : rieszRadialAuxDeriv1 c s 1 < 0 := by
    simp only [rieszRadialAuxDeriv1, Real.one_rpow, mul_one]
    linarith
  have h_ivt1 : (0 : ℝ) ∈ Icc (rieszRadialAuxDeriv1 c s 1) (rieszRadialAuxDeriv1 c s a) :=
    ⟨hψ₁_one.le, hψ₁_a.le⟩
  obtain ⟨t_peak, ht_peak_mem, ht_peak_zero⟩ :=
    intermediate_value_Icc' ha1.le (continuousOn_rieszRadialAuxDeriv1 ha0) h_ivt1
  have ht_peak_pos : 0 < t_peak := lt_of_lt_of_le ha0 ht_peak_mem.1
  have ht_peak_lt1 : t_peak < 1 := by
    rcases ht_peak_mem.2.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  have hψ₂_neg : ∀ x ∈ Ioo (0 : ℝ) 1, rieszRadialAuxDeriv2 c s x < 0 := fun x hx ↦ by
    have h1 : 0 < (s - 1) * x ^ (s - 3) :=
      mul_pos (by linarith) (Real.rpow_pos_of_pos hx.1 _)
    have h2 : s - 2 - c * s * x < 0 := by
      have hcs : -c * s * x ≤ -c * s * 1 := by
        apply mul_le_mul_of_nonneg_left hx.2.le
        nlinarith
      linarith
    exact mul_neg_of_pos_of_neg h1 h2
  have hψ₁_anti : ∀ {x y : ℝ}, 0 < x → x < y → y ≤ 1 →
      rieszRadialAuxDeriv1 c s y < rieszRadialAuxDeriv1 c s x := fun {x y} hx0 hxy hy1 ↦ by
    have hanti := strictAntiOn_Icc_of_hasDerivAt_neg (rieszRadialAuxDeriv2 c s)
      (continuousOn_rieszRadialAuxDeriv1 hx0)
      (fun z hz ↦ hasDerivAt_rieszRadialAuxDeriv1 (lt_trans hx0 hz.1))
      (fun z hz ↦ hψ₂_neg z ⟨lt_trans hx0 hz.1, lt_of_lt_of_le hz.2 hy1⟩)
    exact hanti (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
  have h_inc : StrictMonoOn (rieszRadialAux c s) (Icc 0 t_peak) := by
    refine strictMonoOn_Icc_of_hasDerivAt_pos (rieszRadialAuxDeriv1 c s)
      ((continuousOn_rieszRadialAux_of_one_lt hs1).mono (Icc_subset_Icc_right ht_peak_lt1.le))
      (fun x hx ↦ hasDerivAt_rieszRadialAux hx.1) (fun x hx ↦ ?_)
    have hlt := hψ₁_anti hx.1 hx.2 ht_peak_lt1.le
    linarith
  have h_dec : StrictAntiOn (rieszRadialAux c s) (Icc t_peak 1) := by
    refine strictAntiOn_Icc_of_hasDerivAt_neg (rieszRadialAuxDeriv1 c s)
      ((continuousOn_rieszRadialAux_of_one_lt hs1).mono (Icc_subset_Icc_left ht_peak_pos.le))
      (fun x hx ↦ hasDerivAt_rieszRadialAux (lt_trans ht_peak_pos hx.1)) (fun x hx ↦ ?_)
    have hlt := hψ₁_anti ht_peak_pos hx.1 hx.2.le
    linarith
  have haux_peak_pos : 0 < rieszRadialAux c s t_peak := by
    have := h_dec (left_mem_Icc.mpr ht_peak_lt1.le) (right_mem_Icc.mpr ht_peak_lt1.le) ht_peak_lt1
    simpa [rieszRadialAux_one] using this
  have haux_zero_neg : rieszRadialAux c s 0 < 0 := by
    simpa [rieszRadialAux_zero_of_one_lt hs1] using hc0
  obtain ⟨t₀, ht₀_mem, ht₀_root⟩ := intermediate_value_Icc ht_peak_pos.le
    ((continuousOn_rieszRadialAux_of_one_lt hs1).mono (Icc_subset_Icc_right ht_peak_lt1.le))
    ⟨haux_zero_neg.le, haux_peak_pos.le⟩
  have ht₀_pos : 0 < t₀ := by
    rcases ht₀_mem.1.eq_or_lt with h0 | hlt
    · exfalso; rw [← h0] at ht₀_root; linarith
    · exact hlt
  have ht₀_lt_peak : t₀ < t_peak := by
    rcases ht₀_mem.2.eq_or_lt with hpk | hlt
    · exfalso; rw [hpk] at ht₀_root; linarith
    · exact hlt
  refine ⟨t₀, ⟨ht₀_pos, ht₀_lt_peak.trans ht_peak_lt1⟩, ht₀_root, ?_, ?_⟩
  · intro t ht
    have := h_inc ⟨ht.1.le, ht.2.le.trans ht₀_lt_peak.le⟩ ht₀_mem ht.2
    linarith
  · intro t ht
    rcases le_or_gt t t_peak with htpk | htpk
    · have := h_inc ht₀_mem ⟨ht₀_pos.le.trans ht.1.le, htpk⟩ ht.1
      linarith
    · have := h_dec ⟨htpk.le, ht.2.le⟩ ⟨ht_peak_lt1.le, le_rfl⟩ ht.2
      simpa [rieszRadialAux_one] using this

private lemma existsUnique_rieszRadialAux_eq_zero_core {c s : ℝ} (hc1 : -1 < c) (hc0 : c < 0)
    (hs1 : 1 < s) (hs2 : s < 2 / (1 - c)) :
    ∃! t₀ : ℝ, t₀ ∈ Ioo (0 : ℝ) 1 ∧ rieszRadialAux c s t₀ = 0 := by
  obtain ⟨t₀, ht₀, hroot, hneg, hpos⟩ := exists_root_and_min_of_lt_threshold hc1 hc0 hs1 hs2
  refine ⟨t₀, ⟨ht₀, hroot⟩, fun y ⟨hy, hy_root⟩ ↦ ?_⟩
  rcases lt_trichotomy y t₀ with hlt | rfl | hgt
  · exfalso; linarith [hneg y ⟨hy.1, hlt⟩]
  · rfl
  · exfalso; linarith [hpos y ⟨hgt, hy.2⟩]

private lemma rieszRadialProfile_min_of_root_core {c s t₀ t : ℝ} (hc1 : -1 < c) (hc0 : c < 0)
    (hs1 : 1 < s) (hs2 : s < 2 / (1 - c)) (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (hroot : rieszRadialAux c s t₀ = 0) (ht : t ∈ Icc (0 : ℝ) 1) :
    rieszRadialProfile c s t₀ ≤ rieszRadialProfile c s t := by
  obtain ⟨t₁, ht₁, hroot₁, hneg, hpos⟩ := exists_root_and_min_of_lt_threshold hc1 hc0 hs1 hs2
  have heq : t₀ = t₁ := by
    rcases lt_trichotomy t₀ t₁ with hlt | rfl | hgt
    · exfalso; linarith [hneg t₀ ⟨ht₀.1, hlt⟩]
    · rfl
    · exfalso; linarith [hpos t₀ ⟨hgt, ht₀.2⟩]
  subst heq
  have hc_abs : |c| < 1 := abs_lt.mpr ⟨hc1, by linarith⟩
  have hs_pos : 0 < s := zero_lt_one.trans hs1
  have hcont := continuousOn_rieszRadialProfile hc_abs hs_pos
  rcases le_total t t₀ with htt₀ | htt₀
  · have hanti : AntitoneOn (rieszRadialProfile c s) (Icc 0 t₀) := by
      refine antitoneOn_Icc_of_hasDerivAt
        (fun x ↦ 2 * s * (1 + x ^ s) / (1 + x ^ 2 - 2 * x * c) ^ (s + 1) * rieszRadialAux c s x)
        (hcont.mono (Icc_subset_Icc_right ht₀.2.le))
        (fun x hx ↦ hasDerivAt_rieszRadialProfile hc_abs hx.1) (fun x hx ↦ ?_)
      have hfac : 0 ≤ 2 * s * (1 + x ^ s) / (1 + x ^ 2 - 2 * x * c) ^ (s + 1) := by
        have h1x : 0 ≤ 1 + x ^ s := by linarith [Real.rpow_nonneg hx.1.le s]
        have hqx : 0 < (1 + x ^ 2 - 2 * x * c) ^ (s + 1) :=
          Real.rpow_pos_of_pos (quad_pos hc_abs x) (s + 1)
        positivity
      exact mul_nonpos_of_nonneg_of_nonpos hfac (hneg x hx).le
    exact hanti ⟨ht.1, htt₀⟩ ⟨ht₀.1.le, le_rfl⟩ htt₀
  · have hmono : MonotoneOn (rieszRadialProfile c s) (Icc t₀ 1) := by
      refine monotoneOn_Icc_of_hasDerivAt
        (fun x ↦ 2 * s * (1 + x ^ s) / (1 + x ^ 2 - 2 * x * c) ^ (s + 1) * rieszRadialAux c s x)
        (hcont.mono (Icc_subset_Icc_left ht₀.1.le))
        (fun x hx ↦ hasDerivAt_rieszRadialProfile hc_abs (lt_trans ht₀.1 hx.1)) (fun x hx ↦ ?_)
      have hx_pos : 0 < x := lt_trans ht₀.1 hx.1
      have hfac : 0 ≤ 2 * s * (1 + x ^ s) / (1 + x ^ 2 - 2 * x * c) ^ (s + 1) := by
        have h1x : 0 ≤ 1 + x ^ s := by linarith [Real.rpow_nonneg hx_pos.le s]
        have hqx : 0 < (1 + x ^ 2 - 2 * x * c) ^ (s + 1) :=
          Real.rpow_pos_of_pos (quad_pos hc_abs x) (s + 1)
        positivity
      exact mul_nonneg hfac (hpos x hx).le
    exact hmono ⟨le_rfl, ht₀.2.le⟩ ⟨htt₀, ht.2⟩ htt₀

private lemma rieszRadialProfile_nonneg {c : ℝ} (hc : |c| < 1) (s t : ℝ) :
    0 ≤ rieszRadialProfile c s t := by
  rw [rieszRadialProfile_def]
  exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (quad_pos hc t).le s)

private lemma one_le_rieszRadialProfile_of_mem_Ioc {c s t : ℝ} (hc : |c| < 1)
    (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    1 ≤ rieszRadialProfile c s t := by
  obtain ⟨hc1, hc2⟩ := abs_lt.mp hc
  have haux_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ rieszRadialAux c s x := fun x hx ↦ by
    have hψ₁_neg : ∀ z ∈ Ioo (0 : ℝ) 1, rieszRadialAuxDeriv1 c s z ≤ 0 := fun z hz ↦ by
      have hmono_ψ₁ : MonotoneOn (rieszRadialAuxDeriv1 c s) (Icc z 1) := by
        refine monotoneOn_Icc_of_hasDerivAt (rieszRadialAuxDeriv2 c s)
          (continuousOn_rieszRadialAuxDeriv1 hz.1)
          (fun w hw ↦ hasDerivAt_rieszRadialAuxDeriv1 (lt_trans hz.1 hw.1)) (fun w hw ↦ ?_)
        have hw_pos : 0 < w := lt_trans hz.1 hw.1
        have h1 : (s - 1) * w ^ (s - 3) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) (Real.rpow_nonneg hw_pos.le _)
        have h2 : s - 2 - c * s * w ≤ 0 := by
          have h1mcw : 0 < 1 - c * w := by
            nlinarith [hw.2, mul_pos hw_pos (by linarith : 0 < 1 - c)]
          have h1pcw : 0 < 1 + c * w := by
            nlinarith [hw.2, mul_pos hw_pos (by linarith : 0 < 1 + c)]
          have hle : s * (1 - c * w) ≤ 1 * (1 - c * w) :=
            mul_le_mul_of_nonneg_right hs.2 h1mcw.le
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
      have hψ₁_one : rieszRadialAuxDeriv1 c s 1 ≤ 0 := by
        simp only [rieszRadialAuxDeriv1, Real.one_rpow, mul_one]
        have h1mc : 0 < 1 - c := by linarith
        have hle : s * (1 - c) ≤ 1 * (1 - c) := mul_le_mul_of_nonneg_right hs.2 h1mc.le
        linarith
      exact (hmono_ψ₁ (left_mem_Icc.mpr hz.2.le) (right_mem_Icc.mpr hz.2.le) hz.2.le).trans hψ₁_one
    have hcont_aux : ContinuousOn (rieszRadialAux c s) (Icc x 1) := by
      have hne : ∀ z ∈ Icc x 1, z ≠ 0 := fun z hz ↦ (lt_of_lt_of_le hx.1 hz.1).ne'
      have hc_s1 : ContinuousOn (fun z : ℝ ↦ z ^ (s - 1)) (Icc x 1) :=
        continuousOn_id.rpow_const fun z hz ↦ Or.inl (hne z hz)
      have hc_s : ContinuousOn (fun z : ℝ ↦ z ^ s) (Icc x 1) :=
        continuousOn_id.rpow_const fun z hz ↦ Or.inl (hne z hz)
      exact ((hc_s1.sub continuousOn_id).add
        (continuousOn_const.mul (continuousOn_const.sub hc_s)))
    have hanti_aux := antitoneOn_Icc_of_hasDerivAt (rieszRadialAuxDeriv1 c s) hcont_aux
      (fun z hz ↦ hasDerivAt_rieszRadialAux (lt_trans hx.1 hz.1))
      (fun z hz ↦ hψ₁_neg z ⟨lt_trans hx.1 hz.1, hz.2⟩)
    simpa [rieszRadialAux_one] using
      hanti_aux (left_mem_Icc.mpr hx.2.le) (right_mem_Icc.mpr hx.2.le) hx.2.le
  have hmono_G : MonotoneOn (rieszRadialProfile c s) (Icc 0 1) := by
    refine monotoneOn_Icc_of_hasDerivAt
      (fun x ↦ 2 * s * (1 + x ^ s) / (1 + x ^ 2 - 2 * x * c) ^ (s + 1) * rieszRadialAux c s x)
      (continuousOn_rieszRadialProfile hc hs.1)
      (fun x hx ↦ hasDerivAt_rieszRadialProfile hc hx.1) (fun x hx ↦ ?_)
    have hfac : 0 ≤ 2 * s * (1 + x ^ s) / (1 + x ^ 2 - 2 * x * c) ^ (s + 1) := by
      have hs0 : 0 < s := hs.1
      have h1x : 0 ≤ 1 + x ^ s := by linarith [Real.rpow_nonneg hx.1.le s]
      have hqx : 0 < (1 + x ^ 2 - 2 * x * c) ^ (s + 1) :=
        Real.rpow_pos_of_pos (quad_pos hc x) (s + 1)
      positivity
    exact mul_nonneg hfac (haux_nonneg x hx)
  simpa [rieszRadialProfile_zero c hs.1] using hmono_G ⟨le_rfl, zero_le_one⟩ ht ht.1

/-! ### 6. Small-Exponent ($1 < p \le 2$) Theorems, Threshold Counterexample, and Mid-Angle Bound -/

/-- For `1 < p ≤ 2` and `(sin (π / (2 * p)) ^ 2)⁻¹ ≤ s`, `rieszRadialProfile (cos (π / p)) s`
attains its minimum on `[0, 1]` at `t = 1`. -/
theorem rieszRadialProfile_one_le_small {p s t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hs : (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ s) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    rieszRadialProfile (Real.cos (Real.pi / p)) s 1 ≤
      rieszRadialProfile (Real.cos (Real.pi / p)) s t := by
  have hp0 : p ≠ 0 := by linarith
  have hc1 : -1 < Real.cos (Real.pi / p) := (abs_lt.mp (abs_cos_pi_div_lt_one hp1)).1
  have hc0 : Real.cos (Real.pi / p) ≤ 0 := cos_pi_div_nonpos hp1 hp2
  have hthresh : 2 / (1 - Real.cos (Real.pi / p)) = (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹ := by
    rw [one_sub_cos_pi_div_eq hp0]
    field_simp [(sin_pi_div_two_mul_pos hp1).ne']
  exact rieszRadialProfile_one_le_of_threshold hc1 hc0 (hthresh.trans_le hs) ht

/-- Global optimality of `(0, 1)` for `rieszTestRatio p s` when `1 < p ≤ 2` and
`(sin (π / (2 * p)) ^ 2)⁻¹ ≤ s`: `rieszTestRatio p s 0 1 ≤ rieszTestRatio p s α β` for every
nonzero pair `(α, β)`. -/
theorem rieszTestRatio_zero_one_le {p s α β : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hs : (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ s) (h : α ≠ 0 ∨ β ≠ 0) :
    rieszTestRatio p s 0 1 ≤ rieszTestRatio p s α β := by
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * p)) := sin_pi_div_two_mul_pos hp1
  have hs_pos : 0 < s := lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos hsin_pos)) hs
  have hc : |Real.cos (Real.pi / p)| < 1 := abs_cos_pi_div_lt_one hp1
  obtain ⟨t, ht, hbranch | hbranch⟩ := rieszTestRatio_mem_union_Icc hp1 hs_pos h
  · have hpt : rieszRadialProfile (Real.cos (Real.pi / p)) s 1 ^ (1 / (2 * s)) ≤
        rieszRadialProfile (Real.cos (Real.pi / p)) s t ^ (1 / (2 * s)) :=
      Real.rpow_le_rpow (rieszRadialProfile_nonneg hc s 1)
        (rieszRadialProfile_one_le_small hp1 hp2 hs ht) (by positivity)
    rw [rieszRadialProfile_rpow_inv_two_mul hc hs_pos zero_le_one,
      rieszRadialProfile_rpow_inv_two_mul hc hs_pos ht.1,
      ← rieszTestRatio_sub_div_two hp1 zero_le_one] at hpt
    have h01 : rieszTestRatio p s ((1 - 1) / 2) ((1 + 1) / 2) = rieszTestRatio p s 0 1 := by
      congr 1 <;> norm_num
    rw [h01] at hpt
    refine hpt.trans ?_
    rw [hbranch]
    have h1ts : 0 ≤ (1 + t ^ s) ^ (1 / s) :=
      Real.rpow_nonneg (by linarith [Real.rpow_nonneg ht.1 s]) _
    have hq_pos : 0 < Real.sqrt (1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p)) := by
      have hq : 1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p) =
          1 + t ^ 2 - 2 * t * (-Real.cos (Real.pi / p)) := by ring
      rw [hq]
      exact Real.sqrt_pos.mpr (quad_pos (by simpa using hc) t)
    exact div_le_div_of_nonneg_left h1ts hq_pos (sqrt_add_cos_le_sqrt_sub_cos hp1 hp2 ht.1)
  · have hpt : rieszRadialProfile (Real.cos (Real.pi / p)) s 1 ^ (1 / (2 * s)) ≤
        rieszRadialProfile (Real.cos (Real.pi / p)) s t ^ (1 / (2 * s)) :=
      Real.rpow_le_rpow (rieszRadialProfile_nonneg hc s 1)
        (rieszRadialProfile_one_le_small hp1 hp2 hs ht) (by positivity)
    rw [rieszRadialProfile_rpow_inv_two_mul hc hs_pos zero_le_one,
      rieszRadialProfile_rpow_inv_two_mul hc hs_pos ht.1,
      ← rieszTestRatio_sub_div_two hp1 zero_le_one, ← hbranch] at hpt
    have h01 : rieszTestRatio p s ((1 - 1) / 2) ((1 + 1) / 2) = rieszTestRatio p s 0 1 := by
      congr 1 <;> norm_num
    rwa [h01] at hpt

/-- Small-exponent mid-angle inequality (`1 < p ≤ 2`, `p ≤ s`, `0 ≤ r ≤ 1`):
`(1 + r ^ 2 - 2 * r * cos (π / p)) ^ (p / 2) / (2 ^ p * sin (π / (2 * p)) ^ p) -
  ((1 + r ^ s) / 2) ^ (p / s) ≤ 0`. -/
theorem rieszMidangleSmall_le_zero {p s r : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hs : p ≤ s)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + r ^ 2 - 2 * r * Real.cos (Real.pi / p)) ^ (p / 2) /
      ((2 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ p) - ((1 + r ^ s) / 2) ^ (p / s) ≤ 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hs_pos : 0 < s := hp_pos.trans_le hs
  have hs_thresh : (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ s :=
    (inv_sin_sq_le_self hp1 hp2).trans hs
  have hc : |Real.cos (Real.pi / p)| < 1 := abs_cos_pi_div_lt_one hp1
  have hmin := rieszRadialProfile_one_le_small hp1 hp2 hs_thresh ⟨hr0, hr1⟩
  have hsin : 0 < Real.sin (Real.pi / (2 * p)) := sin_pi_div_two_mul_pos hp1
  have hq : 0 < 1 + r ^ 2 - 2 * r * Real.cos (Real.pi / p) := quad_pos hc r
  have h1r : 0 < 1 + r ^ s := by linarith [Real.rpow_nonneg hr0 s]
  have hG1 : rieszRadialProfile (Real.cos (Real.pi / p)) s 1 =
      4 / (2 * Real.sin (Real.pi / (2 * p))) ^ (2 * s) := by
    rw [rieszRadialProfile_def]
    have hq1 : 1 + 1 ^ 2 - 2 * 1 * Real.cos (Real.pi / p) =
        (2 * Real.sin (Real.pi / (2 * p))) ^ 2 := by
      linear_combination 2 * one_sub_cos_pi_div_eq hp_pos.ne'
    rw [hq1, Real.one_rpow, ← Real.rpow_natCast (2 * Real.sin (Real.pi / (2 * p))) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hG1, rieszRadialProfile_def] at hmin
  have hden1 : 0 < (2 * Real.sin (Real.pi / (2 * p))) ^ (2 * s) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hden2 : 0 < (1 + r ^ 2 - 2 * r * Real.cos (Real.pi / p)) ^ s := Real.rpow_pos_of_pos hq s
  have hcross : 4 * (1 + r ^ 2 - 2 * r * Real.cos (Real.pi / p)) ^ s ≤
      (1 + r ^ s) ^ 2 * (2 * Real.sin (Real.pi / (2 * p))) ^ (2 * s) := by
    rwa [div_le_div_iff₀ hden1 hden2] at hmin
  have hdiv : (1 + r ^ 2 - 2 * r * Real.cos (Real.pi / p)) ^ s /
      (2 * Real.sin (Real.pi / (2 * p))) ^ (2 * s) ≤ ((1 + r ^ s) / 2) ^ 2 := by
    rw [div_le_iff₀ hden1]
    linarith [show ((1 + r ^ s) / 2) ^ 2 * (2 * Real.sin (Real.pi / (2 * p))) ^ (2 * s) =
      (1 + r ^ s) ^ 2 * (2 * Real.sin (Real.pi / (2 * p))) ^ (2 * s) / 4 by ring]
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ p / (2 * s))
  have hlhs : ((1 + r ^ 2 - 2 * r * Real.cos (Real.pi / p)) ^ s /
      (2 * Real.sin (Real.pi / (2 * p))) ^ (2 * s)) ^ (p / (2 * s)) =
      (1 + r ^ 2 - 2 * r * Real.cos (Real.pi / p)) ^ (p / 2) /
      ((2 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ p) := by
    rw [Real.div_rpow hden2.le hden1.le, ← Real.rpow_mul hq.le, ← Real.rpow_mul (by positivity),
      show s * (p / (2 * s)) = p / 2 by field_simp [hs_pos.ne'],
      show 2 * s * (p / (2 * s)) = p by field_simp [hs_pos.ne'],
      Real.mul_rpow zero_le_two hsin.le]
  have hrhs : (((1 + r ^ s) / 2) ^ 2) ^ (p / (2 * s)) = ((1 + r ^ s) / 2) ^ (p / s) := by
    rw [← Real.rpow_natCast ((1 + r ^ s) / 2) 2, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    field_simp [hs_pos.ne']
  rw [hlhs, hrhs] at hrpow
  linarith

/-- For `1 < p < 2` and `1 < s < (sin (π / (2 * p)) ^ 2)⁻¹`, `rieszRadialAux (cos (π / p)) s`
admits a unique root `t₀ ∈ (0, 1)`. -/
theorem existsUnique_rieszRadialAux_eq_zero_small {p s : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hs1 : 1 < s) (hs2 : s < (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹) :
    ∃! t₀ : ℝ, t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ rieszRadialAux (Real.cos (Real.pi / p)) s t₀ = 0 := by
  have hp0 : p ≠ 0 := by linarith
  have hc1 : -1 < Real.cos (Real.pi / p) := (abs_lt.mp (abs_cos_pi_div_lt_one hp1)).1
  have hc0 : Real.cos (Real.pi / p) < 0 := cos_pi_div_neg hp1 hp2
  have hthresh : (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹ = 2 / (1 - Real.cos (Real.pi / p)) := by
    rw [one_sub_cos_pi_div_eq hp0]
    field_simp [(sin_pi_div_two_mul_pos hp1).ne']
  exact existsUnique_rieszRadialAux_eq_zero_core hc1 hc0 hs1 (hs2.trans_eq hthresh)

/-- For `1 < p < 2` and `1 < s < (sin (π / (2 * p)) ^ 2)⁻¹`, any root `t₀ ∈ (0, 1)` of
`rieszRadialAux (cos (π / p)) s` minimizes `rieszRadialProfile (cos (π / p)) s` on `[0, 1]`. -/
theorem rieszRadialProfile_min_of_root_small {p s t₀ t : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hs1 : 1 < s) (hs2 : s < (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹)
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hroot : rieszRadialAux (Real.cos (Real.pi / p)) s t₀ = 0)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    rieszRadialProfile (Real.cos (Real.pi / p)) s t₀ ≤
      rieszRadialProfile (Real.cos (Real.pi / p)) s t := by
  have hp0 : p ≠ 0 := by linarith
  have hc1 : -1 < Real.cos (Real.pi / p) := (abs_lt.mp (abs_cos_pi_div_lt_one hp1)).1
  have hc0 : Real.cos (Real.pi / p) < 0 := cos_pi_div_neg hp1 hp2
  have hthresh : (Real.sin (Real.pi / (2 * p)) ^ 2)⁻¹ = 2 / (1 - Real.cos (Real.pi / p)) := by
    rw [one_sub_cos_pi_div_eq hp0]
    field_simp [(sin_pi_div_two_mul_pos hp1).ne']
  exact rieszRadialProfile_min_of_root_core hc1 hc0 hs1 (hs2.trans_eq hthresh) ht₀ hroot ht

/-- Disproof of the literal printed threshold `(cos (π / (2 * p)) ^ 2)⁻¹` for interior root
existence of `rieszRadialAux (cos (π / p)) s`: at `p = 3 / 2` and `s = 3 / 2`,
`s < (cos (π / 3) ^ 2)⁻¹ = 4`, yet `rieszRadialAux (cos (2 * π / 3)) (3 / 2) t < 0` for all
`t ∈ (0, 1)`. -/
theorem not_forall_section2_case3_literal :
    ¬ ∀ p s : ℝ, 1 < p → p < 2 → 1 < s →
      s < (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹ →
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, rieszRadialAux (Real.cos (Real.pi / p)) s t = 0 := by
  intro h
  have hcos_third : Real.cos (Real.pi / (2 * (3 / 2 : ℝ))) = 1 / 2 := by
    rw [show Real.pi / (2 * (3 / 2 : ℝ)) = Real.pi / 3 by ring, Real.cos_pi_div_three]
  have hthresh : (3 / 2 : ℝ) < (Real.cos (Real.pi / (2 * (3 / 2 : ℝ))) ^ 2)⁻¹ := by
    rw [hcos_third]
    norm_num
  obtain ⟨t, ht, hroot⟩ := h (3 / 2) (3 / 2) (by norm_num) (by norm_num) (by norm_num) hthresh
  have hcos_two_thirds : Real.cos (Real.pi / (3 / 2 : ℝ)) = -1 / 2 := by
    rw [show Real.pi / (3 / 2 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  set u := Real.sqrt t
  have hu0 : 0 < u := Real.sqrt_pos.mpr ht.1
  have hu1 : u < 1 := by simpa using Real.sqrt_lt_sqrt ht.1.le ht.2
  have hu_sq : t = u ^ 2 := (Real.sq_sqrt ht.1.le).symm
  have ht_half : t ^ ((3 / 2 : ℝ) - 1) = u := by
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have ht_three_halves : t ^ (3 / 2 : ℝ) = u ^ 3 := by
    rw [show (3 / 2 : ℝ) = (3 / 2 - 1) + 1 by norm_num, Real.rpow_add_one ht.1.ne', ht_half, hu_sq]
    ring
  rw [rieszRadialAux_def, hcos_two_thirds, ht_half, ht_three_halves, hu_sq] at hroot
  have hneg : u - u ^ 2 + (-1 / 2) * (1 - u ^ 3) < 0 := by
    have hfac : u - u ^ 2 + (-1 / 2) * (1 - u ^ 3) =
        (u - 1) * ((u - 1 / 2) ^ 2 + 3 / 4) / 2 := by ring
    rw [hfac]
    have hq : 0 < (u - 1 / 2) ^ 2 + 3 / 4 := by positivity
    nlinarith
  linarith

/-- For `1 < p`, `s ∈ (0, 1]`, and `t ∈ [0, 1]`, `1 ≤ rieszRadialProfile (cos (π / p)) s t`. -/
theorem rieszRadialProfile_one_le_of_mem_Ioc {p s t : ℝ} (hp : 1 < p)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ rieszRadialProfile (Real.cos (Real.pi / p)) s t :=
  one_le_rieszRadialProfile_of_mem_Ioc (abs_cos_pi_div_lt_one hp) hs ht

/-! ### 7. Dual Large-Exponent ($p > 2$) Theorems and Mid-Angle Bound -/

/-- For `2 < p` and `(cos (π / (2 * p)) ^ 2)⁻¹ ≤ s`, `rieszRadialProfile (-cos (π / p)) s` attains
its minimum on `[0, 1]` at `t = 1`. -/
theorem rieszRadialProfile_one_le_large {p s t : ℝ} (hp : 2 < p)
    (hs : (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ s) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    rieszRadialProfile (-Real.cos (Real.pi / p)) s 1 ≤
      rieszRadialProfile (-Real.cos (Real.pi / p)) s t := by
  have hp1 : 1 < p := by linarith
  have hp0 : p ≠ 0 := by linarith
  have hc1 : -1 < -Real.cos (Real.pi / p) := by
    linarith [(abs_lt.mp (abs_cos_pi_div_lt_one hp1)).2]
  have hc0 : -Real.cos (Real.pi / p) ≤ 0 := by linarith [cos_pi_div_pos hp]
  have hthresh : 2 / (1 - (-Real.cos (Real.pi / p))) = (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹ := by
    rw [sub_neg_eq_add, one_add_cos_pi_div_eq hp0]
    field_simp [(cos_pi_div_two_mul_pos hp1).ne']
  exact rieszRadialProfile_one_le_of_threshold hc1 hc0 (hthresh.trans_le hs) ht

/-- Global optimality of `(1, 0)` for `rieszTestRatio p s` when `2 < p` and
`(cos (π / (2 * p)) ^ 2)⁻¹ ≤ s`: `rieszTestRatio p s 1 0 ≤ rieszTestRatio p s α β` for every
nonzero pair `(α, β)`. -/
theorem rieszTestRatio_one_zero_le {p s α β : ℝ} (hp : 2 < p)
    (hs : (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ s) (h : α ≠ 0 ∨ β ≠ 0) :
    rieszTestRatio p s 1 0 ≤ rieszTestRatio p s α β := by
  have hp1 : 1 < p := by linarith
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * p)) := cos_pi_div_two_mul_pos hp1
  have hs_pos : 0 < s := lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos hcos_pos)) hs
  have hc : |-Real.cos (Real.pi / p)| < 1 := by simpa using abs_cos_pi_div_lt_one hp1
  obtain ⟨t, ht, hbranch | hbranch⟩ := rieszTestRatio_mem_union_Icc hp1 hs_pos h
  · have hpt : rieszRadialProfile (-Real.cos (Real.pi / p)) s 1 ^ (1 / (2 * s)) ≤
        rieszRadialProfile (-Real.cos (Real.pi / p)) s t ^ (1 / (2 * s)) :=
      Real.rpow_le_rpow (rieszRadialProfile_nonneg hc s 1)
        (rieszRadialProfile_one_le_large hp hs ht) (by positivity)
    rw [rieszRadialProfile_rpow_inv_two_mul hc hs_pos zero_le_one,
      rieszRadialProfile_rpow_inv_two_mul hc hs_pos ht.1] at hpt
    have hrew1 : 1 + (1 : ℝ) ^ 2 - 2 * 1 * (-Real.cos (Real.pi / p)) =
        1 + 1 ^ 2 + 2 * 1 * Real.cos (Real.pi / p) := by ring
    have hrewt : 1 + t ^ 2 - 2 * t * (-Real.cos (Real.pi / p)) =
        1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p) := by ring
    rw [hrew1, hrewt, ← rieszTestRatio_add_div_two hp1 zero_le_one, ← hbranch] at hpt
    have h10 : rieszTestRatio p s ((1 + 1) / 2) ((1 - 1) / 2) = rieszTestRatio p s 1 0 := by
      congr 1 <;> norm_num
    rwa [h10] at hpt
  · have hpt : rieszRadialProfile (-Real.cos (Real.pi / p)) s 1 ^ (1 / (2 * s)) ≤
        rieszRadialProfile (-Real.cos (Real.pi / p)) s t ^ (1 / (2 * s)) :=
      Real.rpow_le_rpow (rieszRadialProfile_nonneg hc s 1)
        (rieszRadialProfile_one_le_large hp hs ht) (by positivity)
    rw [rieszRadialProfile_rpow_inv_two_mul hc hs_pos zero_le_one,
      rieszRadialProfile_rpow_inv_two_mul hc hs_pos ht.1] at hpt
    have hrew1 : 1 + (1 : ℝ) ^ 2 - 2 * 1 * (-Real.cos (Real.pi / p)) =
        1 + 1 ^ 2 + 2 * 1 * Real.cos (Real.pi / p) := by ring
    have hrewt : 1 + t ^ 2 - 2 * t * (-Real.cos (Real.pi / p)) =
        1 + t ^ 2 + 2 * t * Real.cos (Real.pi / p) := by ring
    rw [hrew1, hrewt, ← rieszTestRatio_add_div_two hp1 zero_le_one] at hpt
    have h10 : rieszTestRatio p s ((1 + 1) / 2) ((1 - 1) / 2) = rieszTestRatio p s 1 0 := by
      congr 1 <;> norm_num
    rw [h10] at hpt
    refine hpt.trans ?_
    rw [hbranch]
    have h1ts : 0 ≤ (1 + t ^ s) ^ (1 / s) :=
      Real.rpow_nonneg (by linarith [Real.rpow_nonneg ht.1 s]) _
    have hq_pos : 0 < Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos (Real.pi / p)) :=
      Real.sqrt_pos.mpr (quad_pos (abs_cos_pi_div_lt_one hp1) t)
    apply div_le_div_of_nonneg_left h1ts hq_pos
    apply Real.sqrt_le_sqrt
    nlinarith [cos_pi_div_pos hp, ht.1]

/-- Large-exponent mid-angle inequality (`2 < p`, `p / (p - 1) ≤ s`, `0 ≤ r ≤ 1`):
`(1 + r ^ 2 + 2 * r * cos (π / p)) ^ (p / 2) / (2 ^ p * cos (π / (2 * p)) ^ p) -
  ((1 + r ^ s) / 2) ^ (p / s) ≤ 0`. -/
theorem rieszMidangleLarge_le_zero {p s r : ℝ} (hp : 2 < p) (hs : p / (p - 1) ≤ s)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) ^ (p / 2) /
      ((2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p) - ((1 + r ^ s) / 2) ^ (p / s) ≤ 0 := by
  have hp1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  have hs_pos : 0 < s := lt_of_lt_of_le (div_pos hp_pos (by linarith)) hs
  have hs_thresh : (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹ ≤ s :=
    (inv_cos_sq_le_div_sub_one hp.le).trans hs
  have hc : |-Real.cos (Real.pi / p)| < 1 := by simpa using abs_cos_pi_div_lt_one hp1
  have hmin := rieszRadialProfile_one_le_large hp hs_thresh ⟨hr0, hr1⟩
  have hcos : 0 < Real.cos (Real.pi / (2 * p)) := cos_pi_div_two_mul_pos hp1
  have hq : 0 < 1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p) := by
    have heq : 1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p) =
        1 + r ^ 2 - 2 * r * (-Real.cos (Real.pi / p)) := by ring
    rw [heq]
    exact quad_pos hc r
  have hG1 : rieszRadialProfile (-Real.cos (Real.pi / p)) s 1 =
      4 / (2 * Real.cos (Real.pi / (2 * p))) ^ (2 * s) := by
    rw [rieszRadialProfile_def]
    have hq1 : 1 + 1 ^ 2 - 2 * 1 * (-Real.cos (Real.pi / p)) =
        (2 * Real.cos (Real.pi / (2 * p))) ^ 2 := by
      linear_combination 2 * one_add_cos_pi_div_eq hp_pos.ne'
    rw [hq1, Real.one_rpow, ← Real.rpow_natCast (2 * Real.cos (Real.pi / (2 * p))) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hGr : rieszRadialProfile (-Real.cos (Real.pi / p)) s r =
      (1 + r ^ s) ^ 2 / (1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) ^ s := by
    rw [rieszRadialProfile_def]
    congr 2
    ring
  rw [hG1, hGr] at hmin
  have hden1 : 0 < (2 * Real.cos (Real.pi / (2 * p))) ^ (2 * s) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hden2 : 0 < (1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) ^ s := Real.rpow_pos_of_pos hq s
  have hcross : 4 * (1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) ^ s ≤
      (1 + r ^ s) ^ 2 * (2 * Real.cos (Real.pi / (2 * p))) ^ (2 * s) := by
    rwa [div_le_div_iff₀ hden1 hden2] at hmin
  have hdiv : (1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) ^ s /
      (2 * Real.cos (Real.pi / (2 * p))) ^ (2 * s) ≤ ((1 + r ^ s) / 2) ^ 2 := by
    rw [div_le_iff₀ hden1]
    linarith [show ((1 + r ^ s) / 2) ^ 2 * (2 * Real.cos (Real.pi / (2 * p))) ^ (2 * s) =
      (1 + r ^ s) ^ 2 * (2 * Real.cos (Real.pi / (2 * p))) ^ (2 * s) / 4 by ring]
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ p / (2 * s))
  have hlhs : ((1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) ^ s /
      (2 * Real.cos (Real.pi / (2 * p))) ^ (2 * s)) ^ (p / (2 * s)) =
      (1 + r ^ 2 + 2 * r * Real.cos (Real.pi / p)) ^ (p / 2) /
      ((2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p) := by
    rw [Real.div_rpow hden2.le hden1.le, ← Real.rpow_mul hq.le, ← Real.rpow_mul (by positivity),
      show s * (p / (2 * s)) = p / 2 by field_simp [hs_pos.ne'],
      show 2 * s * (p / (2 * s)) = p by field_simp [hs_pos.ne'],
      Real.mul_rpow zero_le_two hcos.le]
  have hrhs : (((1 + r ^ s) / 2) ^ 2) ^ (p / (2 * s)) = ((1 + r ^ s) / 2) ^ (p / s) := by
    rw [← Real.rpow_natCast ((1 + r ^ s) / 2) 2, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    field_simp [hs_pos.ne']
  rw [hlhs, hrhs] at hrpow
  linarith

/-- For `2 < p` and `1 < s < (cos (π / (2 * p)) ^ 2)⁻¹`, `rieszRadialAux (-cos (π / p)) s` admits a
unique root `t₀ ∈ (0, 1)`. -/
theorem existsUnique_rieszRadialAux_eq_zero_large {p s : ℝ} (hp : 2 < p)
    (hs1 : 1 < s) (hs2 : s < (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹) :
    ∃! t₀ : ℝ, t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ rieszRadialAux (-Real.cos (Real.pi / p)) s t₀ = 0 := by
  have hp1 : 1 < p := by linarith
  have hp0 : p ≠ 0 := by linarith
  have hc1 : -1 < -Real.cos (Real.pi / p) := by
    linarith [(abs_lt.mp (abs_cos_pi_div_lt_one hp1)).2]
  have hc0 : -Real.cos (Real.pi / p) < 0 := neg_lt_zero.mpr (cos_pi_div_pos hp)
  have hthresh : (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹ = 2 / (1 - (-Real.cos (Real.pi / p))) := by
    rw [sub_neg_eq_add, one_add_cos_pi_div_eq hp0]
    field_simp [(cos_pi_div_two_mul_pos hp1).ne']
  exact existsUnique_rieszRadialAux_eq_zero_core hc1 hc0 hs1 (hs2.trans_eq hthresh)

/-- For `2 < p` and `1 < s < (cos (π / (2 * p)) ^ 2)⁻¹`, any root `t₀ ∈ (0, 1)` of
`rieszRadialAux (-cos (π / p)) s` minimizes `rieszRadialProfile (-cos (π / p)) s` on `[0, 1]`. -/
theorem rieszRadialProfile_min_of_root_large {p s t₀ t : ℝ} (hp : 2 < p)
    (hs1 : 1 < s) (hs2 : s < (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹)
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hroot : rieszRadialAux (-Real.cos (Real.pi / p)) s t₀ = 0)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    rieszRadialProfile (-Real.cos (Real.pi / p)) s t₀ ≤
      rieszRadialProfile (-Real.cos (Real.pi / p)) s t := by
  have hp1 : 1 < p := by linarith
  have hp0 : p ≠ 0 := by linarith
  have hc1 : -1 < -Real.cos (Real.pi / p) := by
    linarith [(abs_lt.mp (abs_cos_pi_div_lt_one hp1)).2]
  have hc0 : -Real.cos (Real.pi / p) < 0 := neg_lt_zero.mpr (cos_pi_div_pos hp)
  have hthresh : (Real.cos (Real.pi / (2 * p)) ^ 2)⁻¹ = 2 / (1 - (-Real.cos (Real.pi / p))) := by
    rw [sub_neg_eq_add, one_add_cos_pi_div_eq hp0]
    field_simp [(cos_pi_div_two_mul_pos hp1).ne']
  exact rieszRadialProfile_min_of_root_core hc1 hc0 hs1 (hs2.trans_eq hthresh) ht₀ hroot ht

end Papers.arxiv_2408_02453
