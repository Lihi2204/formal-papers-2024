module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh J. Bagul, Bharti O. Fande,
   "Classical exponential bounds for p-generalized circular and hyperbolic functions",
   arXiv:2403.09649 (v1), https://arxiv.org/abs/2403.09649v1, DOI:
   https://doi.org/10.5831/hmj.2025.47.1.34. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09649.CircularBounds
public import Papers.arxiv_2403_09649.HyperbolicBounds

/-!
# Comparison of Generalized Circular and Hyperbolic Tangent Quotients

This module formalizes the strict comparison inequality
$\frac{x}{\tan_p x} < \frac{\tanh_p x}{x}$ deduced from the common optimal exponential bound
$e^{-x^p / (p + 1)}$ separating $\frac{x}{\tan_p x}$ and $\frac{\tanh_p x}{x}$ for $p \ge 2$, both
on subintervals $(0, b)$ with $b < \pi_p / 2$ and across the full generalized first quadrant
$(0, \pi_p / 2)$, together with the classical $p = 2$ specialization and a concrete non-integer
exponent ($p = 5 / 2$) joint verification of all main inequalities from Yogesh J. Bagul and Bharti
O. Fande, *Classical exponential bounds for $p$-generalized circular and hyperbolic functions*
(`arXiv:2403.09649v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_09649.divTanPUpperConst_eq_tanhPDivSelfLowerConst`: equality
  $\beta_2 = \lambda_2 = -\frac{1}{p + 1}$ between the optimal upper exponential constant for
  $\frac{x}{\tan_p x}$ and the optimal lower exponential constant for $\frac{\tanh_p x}{x}$.
* `Papers.arxiv_2403_09649.div_tanP_lt_tanhP_div_self_of_lt`: for $p \ge 2$, $b < \pi_p / 2$,
  and $x \in (0, b)$, $\frac{x}{\tan_p x} < \frac{\tanh_p x}{x}$.
* `Papers.arxiv_2403_09649.div_tanP_lt_exp_lt_tanhP_div_self`: explicit separating exponential
  chain $\frac{x}{\tan_p x} < e^{-x^p / (p + 1)} < \frac{\tanh_p x}{x}$ on $(0, \pi_p / 2)$ for
  $p \ge 2$.
* `Papers.arxiv_2403_09649.div_tanP_lt_tanhP_div_self`: full-interval strict comparison
  $\frac{x}{\tan_p x} < \frac{\tanh_p x}{x}$ on $(0, \pi_p / 2)$ for $p \ge 2$.
* `Papers.arxiv_2403_09649.div_tan_lt_tanh_div_self`: classical $p = 2$ specialization
  $\frac{x}{\tan x} < \frac{\tanh x}{x}$ on $(0, \pi / 2)$.
* `Papers.arxiv_2403_09649.nonvacuous_nonclassical_joint_bounds`: simultaneous verification of
  all six strict two-sided exponential inequalities and the tangent-hyperbolic-tangent comparison
  at the non-integer exponent $p = 5 / 2$ with $a = b = c = d = m = 3 / 4$ and $x = 1 / 2$.

## Source correspondence

* Section 3, Corollary 3.7 (`\label{cor3.7}`, lines 290–296):
  `divTanPUpperConst_eq_tanhPDivSelfLowerConst`, `div_tanP_lt_tanhP_div_self_of_lt`,
  `div_tanP_lt_exp_lt_tanhP_div_self`.
* Section 3, full-interval remark following Corollary 3.7 (line 297):
  `div_tanP_lt_tanhP_div_self`, `div_tan_lt_tanh_div_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09649

/-! ### Comparison between `x / tan_p x` and `(tanh_p x) / x` -/

/-- The optimal upper exponential constant $-\frac{1}{p + 1}$ for $\frac{x}{\tan_p x}$ coincides
with the optimal lower exponential constant $-\frac{1}{p + 1}$ for $\frac{\tanh_p x}{x}$. -/
theorem divTanPUpperConst_eq_tanhPDivSelfLowerConst (p : ℝ) :
    divTanPUpperConst p = tanhPDivSelfLowerConst p := by
  rw [divTanPUpperConst_def, tanhPDivSelfLowerConst_def]

/-- For $p \ge 2$, $b < \frac{\pi_p}{2}$, and $x \in (0, b)$,
$\frac{x}{\tan_p x} < \frac{\tanh_p x}{x}$. -/
theorem div_tanP_lt_tanhP_div_self_of_lt {p b x : ℝ} (hp : 2 ≤ p)
    (hb : b < Real.piP p / 2) (hx : x ∈ Set.Ioo 0 b) :
    x / tanP p x < tanhP p x / x := by
  have htan : x / tanP p x < Real.exp (divTanPUpperConst p * x ^ p) :=
    (div_tanP_exp_bounds hp hb hx).2
  have htanh : Real.exp (tanhPDivSelfLowerConst p * x ^ p) < tanhP p x / x :=
    (tanhP_div_self_exp_bounds hp (by linarith [hx.1] : 0 < x + 1) ⟨hx.1, lt_add_one x⟩).1
  rw [divTanPUpperConst_eq_tanhPDivSelfLowerConst] at htan
  exact htan.trans htanh

/-- Explicit separating exponential chain on $(0, \pi_p / 2)$: for $p \ge 2$ and
$x \in (0, \pi_p / 2)$, $\frac{x}{\tan_p x} < e^{-x^p / (p + 1)} < \frac{\tanh_p x}{x}$. -/
theorem div_tanP_lt_exp_lt_tanhP_div_self {p x : ℝ} (hp : 2 ≤ p)
    (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    x / tanP p x < Real.exp (-(x ^ p / (p + 1))) ∧
      Real.exp (-(x ^ p / (p + 1))) < tanhP p x / x := by
  set b : ℝ := (x + Real.piP p / 2) / 2
  have hb : b < Real.piP p / 2 := by
    change (x + Real.piP p / 2) / 2 < Real.piP p / 2
    linarith [hx.2]
  have hxb : x ∈ Set.Ioo 0 b := ⟨hx.1, by
    change x < (x + Real.piP p / 2) / 2
    linarith [hx.2]⟩
  have htan := (div_tanP_exp_bounds hp hb hxb).2
  have htanh :=
    (tanhP_div_self_exp_bounds hp (by linarith [hx.1] : 0 < x + 1) ⟨hx.1, lt_add_one x⟩).1
  rw [divTanPUpperConst_def, show -(1 / (p + 1)) * x ^ p = -(x ^ p / (p + 1)) by ring] at htan
  rw [tanhPDivSelfLowerConst_def, show -(1 / (p + 1)) * x ^ p = -(x ^ p / (p + 1)) by ring] at htanh
  exact ⟨htan, htanh⟩

/-- Full-interval comparison on $(0, \pi_p / 2)$: for $p \ge 2$ and $x \in (0, \pi_p / 2)$,
$\frac{x}{\tan_p x} < \frac{\tanh_p x}{x}$. -/
theorem div_tanP_lt_tanhP_div_self {p x : ℝ} (hp : 2 ≤ p)
    (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    x / tanP p x < tanhP p x / x := by
  set b : ℝ := (x + Real.piP p / 2) / 2
  have hb : b < Real.piP p / 2 := by
    change (x + Real.piP p / 2) / 2 < Real.piP p / 2
    linarith [hx.2]
  have hxb : x ∈ Set.Ioo 0 b := ⟨hx.1, by
    change x < (x + Real.piP p / 2) / 2
    linarith [hx.2]⟩
  exact div_tanP_lt_tanhP_div_self_of_lt hp hb hxb

/-- Classical $p = 2$ comparison on $(0, \pi / 2)$: for $x \in (0, \pi / 2)$,
$\frac{x}{\tan x} < \frac{\tanh x}{x}$. -/
theorem div_tan_lt_tanh_div_self {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    x / Real.tan x < Real.tanh x / x := by
  have hx' : x ∈ Set.Ioo 0 (Real.piP 2 / 2) := by simpa only [Real.piP_two] using hx
  simpa only [tanP_two, tanhP_two] using div_tanP_lt_tanhP_div_self (le_refl (2 : ℝ)) hx'

/-! ### Non-classical joint verification of all main bounds -/

/-- Joint intended-domain verification at the non-integer exponent $p = 5 / 2$ with endpoint
parameter $3 / 4 < \pi_{5/2} / 2$ and evaluation point $x = 1 / 2 \in (0, 3 / 4)$: all six strict
two-sided exponential bounds for $\sin_p x / x$, $\cos_p x$, $x / \tan_p x$, $x / \sinh_p x$,
$\cosh_p x$, and $\tanh_p x / x$, together with $\frac{x}{\tan_p x} < \frac{\tanh_p x}{x}$, hold
simultaneously. -/
theorem nonvacuous_nonclassical_joint_bounds :
    (3 / 4 : ℝ) < Real.piP (5 / 2) / 2 ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) (Real.piP (5 / 2) / 2) ∧
      (Real.exp (sinPLowerConst (5 / 2) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ)) <
          Real.sinP (5 / 2) (1 / 2) / (1 / 2) ∧
        Real.sinP (5 / 2) (1 / 2) / (1 / 2) <
          Real.exp (sinPUpperConst (5 / 2) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ))) ∧
      (Real.exp (cosPLowerConst (5 / 2) (3 / 4) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ)) <
          Real.cosP (5 / 2) (1 / 2) ∧
        Real.cosP (5 / 2) (1 / 2) <
          Real.exp (cosPUpperConst (5 / 2) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ))) ∧
      (Real.exp (divTanPLowerConst (5 / 2) (3 / 4) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ)) <
          (1 / 2 : ℝ) / tanP (5 / 2) (1 / 2) ∧
        (1 / 2 : ℝ) / tanP (5 / 2) (1 / 2) <
          Real.exp (divTanPUpperConst (5 / 2) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ))) ∧
      (Real.exp (divSinhPLowerConst (5 / 2) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ)) <
          (1 / 2 : ℝ) / sinhP (5 / 2) (1 / 2) ∧
        (1 / 2 : ℝ) / sinhP (5 / 2) (1 / 2) <
          Real.exp (divSinhPUpperConst (5 / 2) (3 / 4) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ))) ∧
      (Real.exp (coshPLowerConst (5 / 2) (3 / 4) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ)) <
          coshP (5 / 2) (1 / 2) ∧
        coshP (5 / 2) (1 / 2) <
          Real.exp (coshPUpperConst (5 / 2) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ))) ∧
      (Real.exp (tanhPDivSelfLowerConst (5 / 2) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ)) <
          tanhP (5 / 2) (1 / 2) / (1 / 2) ∧
        tanhP (5 / 2) (1 / 2) / (1 / 2) <
          Real.exp (tanhPDivSelfUpperConst (5 / 2) (3 / 4) * (1 / 2 : ℝ) ^ (5 / 2 : ℝ))) ∧
      (1 / 2 : ℝ) / tanP (5 / 2) (1 / 2) < tanhP (5 / 2) (1 / 2) / (1 / 2) := by
  have hp1 : (1 : ℝ) < 5 / 2 := by norm_num
  have hp2 : (2 : ℝ) ≤ 5 / 2 := by norm_num
  have hpi : 2 < Real.piP (5 / 2) := two_lt_piP hp1
  have hr_pos : (0 : ℝ) < 3 / 4 := by norm_num
  have hr_lt : (3 / 4 : ℝ) < Real.piP (5 / 2) / 2 := by linarith
  have hx_sub : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
  have hx_full : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) (Real.piP (5 / 2) / 2) :=
    ⟨hx_sub.1, hx_sub.2.trans hr_lt⟩
  exact ⟨hr_lt, hx_full,
    sinP_div_self_exp_bounds hp2 hx_full,
    cosP_exp_bounds hp1 hr_lt hx_sub,
    div_tanP_exp_bounds hp2 hr_lt hx_sub,
    div_sinhP_exp_bounds hp2 hr_pos hx_sub,
    coshP_exp_bounds hp1 hr_pos hx_sub,
    tanhP_div_self_exp_bounds hp2 hr_pos hx_sub,
    div_tanP_lt_tanhP_div_self_of_lt hp2 hr_lt hx_sub⟩

end Papers.arxiv_2403_09649

end
