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

public import Papers.arxiv_2403_09649.Preliminaries

import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharp Exponential Bounds for Generalized Circular Functions

This module formalizes the sharp exponential bounds and best-possible-constant optimality results
for the one-parameter $p$-generalized circular functions $\sin_p x / x$, $\cos_p x$, and
$x / \tan_p x$, together with the $p = 1$ limiting boundary analysis for $\cos_p$ and the classical
$p = 2$ trigonometric specializations, from Yogesh J. Bagul and Bharti O. Fande, *Classical
exponential bounds for $p$-generalized circular and hyperbolic functions* (`arXiv:2403.09649v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_09649.sinPLowerConst`, `Papers.arxiv_2403_09649.sinPUpperConst`,
  `Papers.arxiv_2403_09649.strictAntiOn_log_sinP_div_self`,
  `Papers.arxiv_2403_09649.tendsto_log_sinP_div_self_nhdsGT_zero`,
  `Papers.arxiv_2403_09649.tendsto_log_sinP_div_self_nhdsLT_piP_div_two`,
  `Papers.arxiv_2403_09649.sinP_div_self_exp_bounds`,
  `Papers.arxiv_2403_09649.sinP_div_self_best_exp_bounds`: sharp two-sided exponential bounds
  $e^{\alpha x^p} < \frac{\sin_p x}{x} < e^{\beta x^p}$ on $(0, \pi_p / 2)$ for $p \ge 2$ with
  optimal constants $\alpha = \frac{2^p \ln(2 / \pi_p)}{\pi_p^p}$ and
  $\beta = -\frac{1}{p(p + 1)}$.
* `Papers.arxiv_2403_09649.cosPLowerConst`, `Papers.arxiv_2403_09649.cosPUpperConst`,
  `Papers.arxiv_2403_09649.strictAntiOn_log_cosP`,
  `Papers.arxiv_2403_09649.tendsto_log_cosP_nhdsGT_zero`,
  `Papers.arxiv_2403_09649.tendsto_log_cosP_nhdsLT`,
  `Papers.arxiv_2403_09649.cosP_exp_bounds`,
  `Papers.arxiv_2403_09649.cosP_best_exp_bounds`: sharp two-sided exponential bounds
  $e^{\alpha_1 x^p} < \cos_p x < e^{\beta_1 x^p}$ on $(0, a)$ ($0 < a < \pi_p / 2$) for $p > 1$
  with optimal constants $\alpha_1 = \frac{\ln(\cos_p a)}{a^p}$ and $\beta_1 = -\frac{1}{p}$.
* `Papers.arxiv_2403_09649.tendsto_piP_div_two_nhdsGT_one`,
  `Papers.arxiv_2403_09649.cosOne_limiting_exp_bounds_eq`: divergence $\pi_p / 2 \to +\infty$ as
  $p \to 1^+$ and collapse of the strict $\cos_p$ exponential inequalities to identities at the
  limiting $p = 1$ exponential profile $\cos_1(x) = e^{-x}$.
* `Papers.arxiv_2403_09649.divTanPLowerConst`, `Papers.arxiv_2403_09649.divTanPUpperConst`,
  `Papers.arxiv_2403_09649.strictAntiOn_log_div_tanP`,
  `Papers.arxiv_2403_09649.tendsto_log_div_tanP_nhdsGT_zero`,
  `Papers.arxiv_2403_09649.tendsto_log_div_tanP_nhdsLT`,
  `Papers.arxiv_2403_09649.div_tanP_exp_bounds`,
  `Papers.arxiv_2403_09649.div_tanP_best_exp_bounds`: sharp two-sided exponential bounds
  $e^{\alpha_2 x^p} < \frac{x}{\tan_p x} < e^{\beta_2 x^p}$ on $(0, b)$ ($0 < b < \pi_p / 2$) for
  $p \ge 2$ with optimal constants $\alpha_2 = \frac{\ln(b / \tan_p b)}{b^p}$ and
  $\beta_2 = -\frac{1}{p + 1}$.
* `Papers.arxiv_2403_09649.sin_div_self_exp_bounds`,
  `Papers.arxiv_2403_09649.cos_exp_bounds`,
  `Papers.arxiv_2403_09649.div_tan_exp_bounds`: classical $p = 2$ exponential bounds for
  $\frac{\sin x}{x}$, $\cos x$, and $\frac{x}{\tan x}$.

## Source correspondence

* Section 3, Theorem 3.1 (`\label{thm3.1}`, lines 160–180):
  `sinPLowerConst`, `sinPLowerConst_def`, `sinPUpperConst`, `sinPUpperConst_def`,
  `strictAntiOn_log_sinP_div_self`, `tendsto_log_sinP_div_self_nhdsGT_zero`,
  `tendsto_log_sinP_div_self_nhdsLT_piP_div_two`, `sinP_div_self_exp_bounds`,
  `sinP_div_self_best_exp_bounds`.
* Section 3, Theorem 3.2 (`\label{thm3.2}`, lines 182–198):
  `cosPLowerConst`, `cosPLowerConst_def`, `cosPUpperConst`, `cosPUpperConst_def`,
  `strictAntiOn_log_cosP`, `tendsto_log_cosP_nhdsGT_zero`, `tendsto_log_cosP_nhdsLT`,
  `cosP_exp_bounds`, `cosP_best_exp_bounds`, `tendsto_piP_div_two_nhdsGT_one`,
  `cosOne_limiting_exp_bounds_eq`.
* Section 3, Theorem 3.3 (`\label{thm3.3}`, lines 200–217):
  `divTanPLowerConst`, `divTanPLowerConst_def`, `divTanPUpperConst`, `divTanPUpperConst_def`,
  `strictAntiOn_log_div_tanP`, `tendsto_log_div_tanP_nhdsGT_zero`,
  `tendsto_log_div_tanP_nhdsLT`, `div_tanP_exp_bounds`, `div_tanP_best_exp_bounds`.
* Section 3, Equations (3.4)–(3.6) (`\label{eqn3.4}`,
  lines 219–230): `sin_div_self_exp_bounds`, `cos_exp_bounds`, `div_tan_exp_bounds`.

## Formalization Notes

* Section 3, Theorem 3.2 (`\label{thm3.2}`, line 183 of `arXiv:2403.09649v1`) writes $p \ge 1$ and
  $a \in (0, a)$ where $a < \pi_p / 2$. Here $a \in (0, a)$ is a typographical slip for
  $x \in (0, a)$ (matching line 190 of the proof and Equation (3.5)), and the strict inequalities
  require $p > 1$: the preliminary definitions of $\pi_p$, $\sin_p$, and $\cos_p$ (lines 79, 85)
  and Lemma 2.2 (`\label{lemm2.2}`, line 133) assume $p > 1$, while as $p \to 1^+$ one has
  $\pi_p / 2 \to +\infty$ (`tendsto_piP_div_two_nhdsGT_one`) and the limiting $p = 1$ integral
  inverse $\sin_1(x) = 1 - e^{-x}$ has derivative $\cos_1(x) = e^{-x}$, for which
  $\alpha_1 = \ln(e^{-a}) / a = -1 = \beta_1$ so both strict inequalities degenerate to equalities
  (`cosOne_limiting_exp_bounds_eq`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2403_09649

/-! ### Private analytic helpers for right-continuous extensions at zero -/

/-- Extending `f` by `0` at `0` produces a function continuous on `[0, r]` whenever `f` tends to
`0` along `𝓝[>] 0` and is continuous at every point of `(0, r]`. -/
private lemma continuousOn_if_zero_Icc {f : ℝ → ℝ} {r : ℝ}
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hc : ∀ x ∈ Set.Ioc 0 r, ContinuousAt f x) :
    ContinuousOn (fun x ↦ if x = 0 then 0 else f x) (Set.Icc 0 r) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp h0 ε hε
    refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
    simp only [ ↓reduceIte]
    split_ifs with hy0
    · simpa using hε
    · exact h (lt_of_le_of_ne hy.1 (Ne.symm hy0)) hyd
  · have hev : f =ᶠ[𝓝 x] fun y ↦ if y = 0 then 0 else f y := by
      filter_upwards [lt_mem_nhds hx_pos] with y hy
      split_ifs with hy0
      · exact absurd hy0 hy.ne'
      · rfl
    exact ((hc x ⟨hx_pos, hx.2⟩).congr hev).continuousWithinAt

/-- Away from `0`, extending `f` by `0` at `0` preserves derivatives. -/
private lemma hasDerivAt_if_zero_of_pos {f : ℝ → ℝ} {x d : ℝ} (hx : 0 < x)
    (hd : HasDerivAt f d x) :
    HasDerivAt (fun t ↦ if t = 0 then 0 else f t) d x := by
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  split_ifs with hy0
  · exact absurd hy0 hy.ne'
  · rfl

/-! ### Exponential bounds for `sin_p x / x` -/

/-- Optimal lower exponential constant $\alpha = \frac{2^p \ln(2 / \pi_p)}{\pi_p^p}$ for
$\frac{\sin_p x}{x}$ on $(0, \pi_p / 2)$. -/
def sinPLowerConst (p : ℝ) : ℝ :=
  2 ^ p * Real.log (2 / Real.piP p) / Real.piP p ^ p

/-- Definitional unfolding of `sinPLowerConst`. -/
theorem sinPLowerConst_def (p : ℝ) :
    sinPLowerConst p = 2 ^ p * Real.log (2 / Real.piP p) / Real.piP p ^ p := by
  rw [sinPLowerConst]

/-- Optimal upper exponential constant $\beta = -\frac{1}{p(p + 1)}$ for $\frac{\sin_p x}{x}$ on
$(0, \pi_p / 2)$. -/
def sinPUpperConst (p : ℝ) : ℝ :=
  -(1 / (p * (p + 1)))

/-- Definitional unfolding of `sinPUpperConst`. -/
theorem sinPUpperConst_def (p : ℝ) :
    sinPUpperConst p = -(1 / (p * (p + 1))) := by
  rw [sinPUpperConst]

/-- Derivative of $x \mapsto \ln(\sin_p x / x)$ on $(0, \pi_p / 2)$ for $p > 1$. -/
private lemma hasDerivAt_log_sinP_div_self {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    HasDerivAt (fun t ↦ Real.log (Real.sinP p t / t))
      ((x * Real.cosP p x - Real.sinP p x) / (x * Real.sinP p x)) x := by
  have hsx : 0 < Real.sinP p x := Real.sinP_pos_of_mem_Ioo hp ⟨hx.1, by linarith [hx.1, hx.2]⟩
  have hquot : HasDerivAt (fun t ↦ Real.sinP p t / t)
      ((Real.cosP p x * x - Real.sinP p x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_sinP hp x).div (hasDerivAt_id' x) hx.1.ne'
  refine (hquot.log (div_pos hsx hx.1).ne').congr_deriv ?_
  field_simp [hx.1.ne', hsx.ne']

/-- Derivative of $f_3(x) = x \cos_p x - \sin_p x$ on $(0, \pi_p / 2)$ for $p > 1$. -/
private lemma hasDerivAt_mul_cosP_sub_sinP {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    HasDerivAt (fun t ↦ t * Real.cosP p t - Real.sinP p t)
      (-(x * Real.cosP p x ^ (2 - p) * Real.sinP p x ^ (p - 1))) x := by
  have hd := ((hasDerivAt_id' x).mul (hasDerivAt_cosP_of_mem_Ico hp ⟨hx.1.le, hx.2⟩)).sub
    (Real.hasDerivAt_sinP hp x)
  exact hd.congr_deriv (by ring)

/-- Derivative of $f_4(x) = p x^p \sin_p x$ on $(0, \pi_p / 2)$ for $p > 1$. -/
private lemma hasDerivAt_mul_rpow_mul_sinP {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    HasDerivAt (fun t ↦ p * t ^ p * Real.sinP p t)
      (p * (x ^ p * Real.cosP p x + p * x ^ (p - 1) * Real.sinP p x)) x := by
  have hd : HasDerivAt (fun t ↦ p * (t ^ p * Real.sinP p t))
      (p * (p * x ^ (p - 1) * Real.sinP p x + x ^ p * Real.cosP p x)) x :=
    ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).mul (Real.hasDerivAt_sinP hp x)).const_mul p
  have hfun : (fun t ↦ p * (t ^ p * Real.sinP p t)) = fun t ↦ p * t ^ p * Real.sinP p t := by
    ext t; ring
  rw [hfun] at hd
  exact hd.congr_deriv (by ring)

/-- Algebraic reduction of $f_3'(x) / f_4'(x)$ to a rational function of $x / \tan_p x$ on
$(0, \pi_p / 2)$ for $p > 1$. -/
private lemma sinP_second_deriv_ratio_eq {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    (-(x * Real.cosP p x ^ (2 - p) * Real.sinP p x ^ (p - 1))) /
        (p * (x ^ p * Real.cosP p x + p * x ^ (p - 1) * Real.sinP p x)) =
      -(1 / (p * ((x / tanP p x) ^ (p - 1) + p * (x / tanP p x) ^ (p - 2)))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsx : 0 < Real.sinP p x := Real.sinP_pos_of_mem_Ioo hp ⟨hx.1, by linarith [hx.1, hx.2]⟩
  have hcx : 0 < Real.cosP p x := Real.cosP_pos_of_mem_Ioo hp ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hux : 0 < x / tanP p x := div_tanP_pos hp hx
  have hden1_pos : 0 < x ^ p * Real.cosP p x + p * x ^ (p - 1) * Real.sinP p x :=
    add_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _) hcx)
      (mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 _)) hsx)
  have hden2_pos : 0 < (x / tanP p x) ^ (p - 1) + p * (x / tanP p x) ^ (p - 2) :=
    add_pos (Real.rpow_pos_of_pos hux _) (mul_pos hp0 (Real.rpow_pos_of_pos hux _))
  have hkey : ((x / tanP p x) ^ (p - 1) + p * (x / tanP p x) ^ (p - 2)) *
      (x * Real.cosP p x ^ (2 - p) * Real.sinP p x ^ (p - 1)) =
      x ^ p * Real.cosP p x + p * x ^ (p - 1) * Real.sinP p x := by
    have hxtan : x / tanP p x = x * Real.cosP p x / Real.sinP p x := by
      rw [tanP_def, div_div_eq_mul_div]
    have ht1 : (x / tanP p x) ^ (p - 1) *
        (x * Real.cosP p x ^ (2 - p) * Real.sinP p x ^ (p - 1)) = x ^ p * Real.cosP p x := by
      rw [hxtan, Real.div_rpow (mul_nonneg hx.1.le hcx.le) hsx.le,
        Real.mul_rpow hx.1.le hcx.le]
      have hs_ne : Real.sinP p x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hsx _).ne'
      have hmid : x ^ (p - 1) * Real.cosP p x ^ (p - 1) / Real.sinP p x ^ (p - 1) *
          (x * Real.cosP p x ^ (2 - p) * Real.sinP p x ^ (p - 1)) =
          (x ^ (p - 1) * x) * (Real.cosP p x ^ (p - 1) * Real.cosP p x ^ (2 - p)) := by
        field_simp [hs_ne]
      rw [hmid, ← Real.rpow_add_one hx.1.ne', sub_add_cancel, ← Real.rpow_add hcx,
        show p - 1 + (2 - p) = (1 : ℝ) by ring, Real.rpow_one]
    have ht2 : p * (x / tanP p x) ^ (p - 2) *
        (x * Real.cosP p x ^ (2 - p) * Real.sinP p x ^ (p - 1)) =
        p * x ^ (p - 1) * Real.sinP p x := by
      rw [hxtan, Real.div_rpow (mul_nonneg hx.1.le hcx.le) hsx.le,
        Real.mul_rpow hx.1.le hcx.le]
      have hs_ne : Real.sinP p x ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hsx _).ne'
      have hs_div : Real.sinP p x ^ (p - 1) / Real.sinP p x ^ (p - 2) = Real.sinP p x := by
        rw [← Real.rpow_sub hsx, show p - 1 - (p - 2) = (1 : ℝ) by ring, Real.rpow_one]
      have hc_mul : Real.cosP p x ^ (p - 2) * Real.cosP p x ^ (2 - p) = 1 := by
        rw [← Real.rpow_add hcx, show p - 2 + (2 - p) = (0 : ℝ) by ring, Real.rpow_zero]
      have hx_mul : x ^ (p - 2) * x = x ^ (p - 1) := by
        rw [← Real.rpow_add_one hx.1.ne', show p - 2 + 1 = p - 1 by ring]
      calc p * (x ^ (p - 2) * Real.cosP p x ^ (p - 2) / Real.sinP p x ^ (p - 2)) *
              (x * Real.cosP p x ^ (2 - p) * Real.sinP p x ^ (p - 1))
          = p * (x ^ (p - 2) * x) * (Real.cosP p x ^ (p - 2) * Real.cosP p x ^ (2 - p)) *
              (Real.sinP p x ^ (p - 1) / Real.sinP p x ^ (p - 2)) := by
            field_simp [hs_ne]
        _ = p * x ^ (p - 1) * Real.sinP p x := by rw [hx_mul, hc_mul, hs_div, mul_one]
    linarith
  rw [neg_div, neg_inj]
  rw [div_eq_div_iff (mul_pos hp0 hden1_pos).ne' (mul_pos hp0 hden2_pos).ne']
  linear_combination p * hkey

/-- For $p \ge 2$, the function $x \mapsto \frac{\ln(\sin_p x / x)}{x^p}$ is strictly decreasing on
$(0, \pi_p / 2)$. -/
theorem strictAntiOn_log_sinP_div_self {p : ℝ} (hp : 2 ≤ p) :
    StrictAntiOn (fun x ↦ Real.log (Real.sinP p x / x) / x ^ p)
      (Set.Ioo 0 (Real.piP p / 2)) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  intro x hx y hy hxy
  set r : ℝ := (y + Real.piP p / 2) / 2
  have hy_lt_r : y < r := by change y < (y + Real.piP p / 2) / 2; linarith [hy.2]
  have hr_lt : r < Real.piP p / 2 := by
    change (y + Real.piP p / 2) / 2 < Real.piP p / 2; linarith [hy.2]
  let f₁ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else Real.log (Real.sinP p t / t)
  let f₂ : ℝ → ℝ := fun t ↦ t ^ p
  let f₃ : ℝ → ℝ := fun t ↦ t * Real.cosP p t - Real.sinP p t
  let f₄ : ℝ → ℝ := fun t ↦ p * t ^ p * Real.sinP p t
  have hf₃_anti : StrictAntiOn (fun t ↦ f₃ t / f₄ t) (Set.Ioo 0 r) := by
    refine PaperLib.Real.strictAntiOn_div_of_deriv_div
      ((continuous_id.mul (Real.continuous_cosP hp1)).sub (Real.continuous_sinP hp1)).continuousOn
      (((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le)).mul
        (Real.continuous_sinP hp1)).continuousOn)
      (fun t ht ↦ (hasDerivAt_mul_cosP_sub_sinP hp1
        ⟨ht.1, ht.2.trans hr_lt⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hasDerivAt_mul_rpow_mul_sinP hp1
        ⟨ht.1, ht.2.trans hr_lt⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_) (by simp [f₃, Real.sinP_zero hp1]) (by simp [f₄, Real.sinP_zero hp1])
      (fun u hu v hv huv ↦ ?_)
    · rw [(hasDerivAt_mul_rpow_mul_sinP hp1 ⟨ht.1, ht.2.trans hr_lt⟩).deriv]
      have hst : 0 < Real.sinP p t :=
        Real.sinP_pos_of_mem_Ioo hp1 ⟨ht.1, by linarith [ht.1, ht.2, hr_lt]⟩
      have hct : 0 < Real.cosP p t :=
        Real.cosP_pos_of_mem_Ioo hp1 ⟨by linarith [ht.1, ht.2, hr_lt], ht.2.trans hr_lt⟩
      exact ne_of_gt (mul_pos hp0 (add_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _) hct)
        (mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos ht.1 _)) hst)))
    · have hu' : u ∈ Set.Ioo 0 (Real.piP p / 2) := ⟨hu.1, hu.2.trans hr_lt⟩
      have hv' : v ∈ Set.Ioo 0 (Real.piP p / 2) := ⟨hv.1, hv.2.trans hr_lt⟩
      change deriv f₃ v / deriv f₄ v < deriv f₃ u / deriv f₄ u
      rw [(hasDerivAt_mul_cosP_sub_sinP hp1 hv').deriv,
        (hasDerivAt_mul_rpow_mul_sinP hp1 hv').deriv,
        (hasDerivAt_mul_cosP_sub_sinP hp1 hu').deriv,
        (hasDerivAt_mul_rpow_mul_sinP hp1 hu').deriv,
        sinP_second_deriv_ratio_eq hp1 hv', sinP_second_deriv_ratio_eq hp1 hu']
      have hvu : v / tanP p v < u / tanP p u := strictAntiOn_div_tanP hp1 hu' hv' huv
      have hv_pos : 0 < v / tanP p v := div_tanP_pos hp1 hv'
      have hpow1 : (v / tanP p v) ^ (p - 1) < (u / tanP p u) ^ (p - 1) :=
        Real.rpow_lt_rpow hv_pos.le hvu (by linarith)
      have hpow2 : (v / tanP p v) ^ (p - 2) ≤ (u / tanP p u) ^ (p - 2) :=
        Real.rpow_le_rpow hv_pos.le hvu.le (sub_nonneg.mpr hp)
      have hden_pos : 0 < p * ((v / tanP p v) ^ (p - 1) + p * (v / tanP p v) ^ (p - 2)) :=
        mul_pos hp0 (add_pos (Real.rpow_pos_of_pos hv_pos _)
          (mul_pos hp0 (Real.rpow_pos_of_pos hv_pos _)))
      have hden_lt : p * ((v / tanP p v) ^ (p - 1) + p * (v / tanP p v) ^ (p - 2)) <
          p * ((u / tanP p u) ^ (p - 1) + p * (u / tanP p u) ^ (p - 2)) :=
        mul_lt_mul_of_pos_left
          (add_lt_add_of_lt_of_le hpow1 (mul_le_mul_of_nonneg_left hpow2 hp0.le)) hp0
      exact neg_lt_neg (one_div_lt_one_div_of_lt hden_pos hden_lt)
  have hf₁_cont : ContinuousOn f₁ (Set.Icc 0 r) := by
    refine continuousOn_if_zero_Icc ?_ fun t ht ↦ ?_
    · have hlog := (tendsto_sinP_div_self_nhdsGT_zero hp1).log one_ne_zero
      rwa [Real.log_one] at hlog
    · have hst : 0 < Real.sinP p t :=
        Real.sinP_pos_of_mem_Ioo hp1 ⟨ht.1, by linarith [ht.1, ht.2.trans_lt hr_lt]⟩
      exact (((Real.continuous_sinP hp1).continuousAt.div continuousAt_id ht.1.ne').log
        (div_pos hst ht.1).ne')
  have hf₁_anti : StrictAntiOn (fun t ↦ f₁ t / f₂ t) (Set.Ioo 0 r) := by
    refine PaperLib.Real.strictAntiOn_div_of_deriv_div hf₁_cont
      (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn
      (fun t ht ↦
        (hasDerivAt_if_zero_of_pos ht.1
          (hasDerivAt_log_sinP_div_self hp1
            ⟨ht.1, ht.2.trans hr_lt⟩)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (Real.hasDerivAt_rpow_const
        (Or.inl ht.1.ne')).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_) (by simp [f₁]) (Real.zero_rpow hp0.ne') (fun u hu v hv huv ↦ ?_)
    · rw [(Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.1.ne')).deriv]
      exact (mul_pos hp0 (Real.rpow_pos_of_pos ht.1 _)).ne'
    · have hquot_eq : ∀ t ∈ Set.Ioo 0 r, deriv f₁ t / deriv f₂ t = f₃ t / f₄ t := by
        intro t ht
        have ht' : t ∈ Set.Ioo 0 (Real.piP p / 2) := ⟨ht.1, ht.2.trans hr_lt⟩
        rw [(hasDerivAt_if_zero_of_pos ht.1 (hasDerivAt_log_sinP_div_self hp1 ht')).deriv,
          (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.1.ne')).deriv]
        change (t * Real.cosP p t - Real.sinP p t) / (t * Real.sinP p t) / (p * t ^ (p - 1)) =
          (t * Real.cosP p t - Real.sinP p t) / (p * t ^ p * Real.sinP p t)
        have hpow : t ^ (p - 1) * t = t ^ p := by
          rw [← Real.rpow_add_one ht.1.ne', sub_add_cancel]
        rw [div_div]
        congr 1
        linear_combination p * Real.sinP p t * hpow
      change deriv f₁ v / deriv f₂ v < deriv f₁ u / deriv f₂ u
      rw [hquot_eq v hv, hquot_eq u hu]
      exact hf₃_anti hu hv huv
  have hstep := hf₁_anti ⟨hx.1, hxy.trans hy_lt_r⟩ ⟨hy.1, hy_lt_r⟩ hxy
  have hfx : f₁ x = Real.log (Real.sinP p x / x) := by
    change (if x = 0 then 0 else Real.log (Real.sinP p x / x)) = _
    split_ifs with hx0
    · exact absurd hx0 hx.1.ne'
    · rfl
  have hfy : f₁ y = Real.log (Real.sinP p y / y) := by
    change (if y = 0 then 0 else Real.log (Real.sinP p y / y)) = _
    split_ifs with hy0
    · exact absurd hy0 hy.1.ne'
    · rfl
  simpa only [hfx, hfy, f₂] using hstep

/-- Right-hand limit $\lim_{x \to 0^+} \frac{\ln(\sin_p x / x)}{x^p} = -\frac{1}{p(p + 1)}$ for
$p \ge 2$. -/
theorem tendsto_log_sinP_div_self_nhdsGT_zero {p : ℝ} (hp : 2 ≤ p) :
    Tendsto (fun x ↦ Real.log (Real.sinP p x / x) / x ^ p) (𝓝[>] 0)
      (𝓝 (sinPUpperConst p)) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hhalf : 0 < Real.piP p / 2 := half_pos (Real.piP_pos hp1)
  let f₃ : ℝ → ℝ := fun t ↦ t * Real.cosP p t - Real.sinP p t
  let f₄ : ℝ → ℝ := fun t ↦ p * t ^ p * Real.sinP p t
  have hlim_inner : Tendsto (fun x ↦ f₃ x / f₄ x) (𝓝[>] 0) (𝓝 (sinPUpperConst p)) := by
    refine HasDerivAt.lhopital_zero_right_on_Ioo hhalf
      (fun x hx ↦ hasDerivAt_mul_cosP_sub_sinP hp1 hx)
      (fun x hx ↦ hasDerivAt_mul_rpow_mul_sinP hp1 hx)
      (fun x hx ↦ ?_) ?_ ?_ ?_
    · have hsx : 0 < Real.sinP p x :=
        Real.sinP_pos_of_mem_Ioo hp1 ⟨hx.1, by linarith [hx.1, hx.2]⟩
      have hcx : 0 < Real.cosP p x :=
        Real.cosP_pos_of_mem_Ioo hp1 ⟨by linarith [hx.1, hx.2], hx.2⟩
      exact ne_of_gt (mul_pos hp0 (add_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _) hcx)
        (mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 _)) hsx)))
    · have hc : Continuous f₃ :=
        (continuous_id.mul (Real.continuous_cosP hp1)).sub (Real.continuous_sinP hp1)
      simpa [f₃, Real.sinP_zero hp1] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · have hc : Continuous f₄ :=
        (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le)).mul
          (Real.continuous_sinP hp1)
      simpa [f₄, Real.sinP_zero hp1] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · have ht1 : Tendsto (fun x ↦ (x / tanP p x) ^ (p - 1)) (𝓝[>] 0) (𝓝 1) := by
        simpa only [Real.one_rpow] using
          (tendsto_div_tanP_nhdsGT_zero hp1).rpow_const (Or.inl one_ne_zero)
      have ht2 : Tendsto (fun x ↦ (x / tanP p x) ^ (p - 2)) (𝓝[>] 0) (𝓝 1) := by
        simpa only [Real.one_rpow] using
          (tendsto_div_tanP_nhdsGT_zero hp1).rpow_const (Or.inl one_ne_zero)
      have hden : Tendsto
          (fun x ↦ p * ((x / tanP p x) ^ (p - 1) + p * (x / tanP p x) ^ (p - 2)))
          (𝓝[>] 0) (𝓝 (p * (p + 1))) := by
        have h := (ht1.add (ht2.const_mul p)).const_mul p
        rwa [show p * (1 + p * 1) = p * (p + 1) by ring] at h
      have hrat : Tendsto
          (fun x ↦ -(1 / (p * ((x / tanP p x) ^ (p - 1) + p * (x / tanP p x) ^ (p - 2)))))
          (𝓝[>] 0) (𝓝 (sinPUpperConst p)) := by
        rw [sinPUpperConst_def]
        exact (tendsto_const_nhds.div hden (by positivity)).neg
      refine hrat.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hhalf] with x hx
      exact (sinP_second_deriv_ratio_eq hp1 hx).symm
  refine HasDerivAt.lhopital_zero_right_on_Ioo hhalf
    (fun x hx ↦ hasDerivAt_log_sinP_div_self hp1 hx)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl hx.1.ne'))
    (fun x hx ↦ (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 _)).ne')
    ?_ ?_ ?_
  · have hlog := (tendsto_sinP_div_self_nhdsGT_zero hp1).log one_ne_zero
    rwa [Real.log_one] at hlog
  · have hc : Continuous (fun x : ℝ ↦ x ^ p) := continuous_id.rpow_const fun _ ↦ Or.inr hp0.le
    simpa [Real.zero_rpow hp0.ne'] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · refine hlim_inner.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hhalf] with x hx
    have hpow : x ^ (p - 1) * x = x ^ p := by
      rw [← Real.rpow_add_one hx.1.ne', sub_add_cancel]
    rw [div_div]
    congr 1
    change p * x ^ p * Real.sinP p x = x * Real.sinP p x * (p * x ^ (p - 1))
    linear_combination -p * Real.sinP p x * hpow

/-- Left-hand limit
$\lim_{x \to (\pi_p / 2)^-} \frac{\ln(\sin_p x / x)}{x^p} = \frac{2^p \ln(2 / \pi_p)}{\pi_p^p}$
for $p > 1$. -/
theorem tendsto_log_sinP_div_self_nhdsLT_piP_div_two {p : ℝ} (hp : 1 < p) :
    Tendsto (fun x ↦ Real.log (Real.sinP p x / x) / x ^ p) (𝓝[<] (Real.piP p / 2))
      (𝓝 (sinPLowerConst p)) := by
  have hpi : 0 < Real.piP p := Real.piP_pos hp
  have hhalf : 0 < Real.piP p / 2 := half_pos hpi
  have hquot_cont : ContinuousAt (fun x ↦ Real.sinP p x / x) (Real.piP p / 2) :=
    (Real.continuous_sinP hp).continuousAt.div continuousAt_id hhalf.ne'
  have hquot_val : Real.sinP p (Real.piP p / 2) / (Real.piP p / 2) = 2 / Real.piP p := by
    rw [Real.sinP_piP_div_two hp]
    ring
  have hlog_cont : ContinuousAt (fun x ↦ Real.log (Real.sinP p x / x)) (Real.piP p / 2) :=
    hquot_cont.log (by rw [hquot_val]; exact (div_pos zero_lt_two hpi).ne')
  have hpow_cont : ContinuousAt (fun x : ℝ ↦ x ^ p) (Real.piP p / 2) :=
    continuousAt_id.rpow_const (Or.inl hhalf.ne')
  have hfull_cont : ContinuousAt (fun x ↦ Real.log (Real.sinP p x / x) / x ^ p)
      (Real.piP p / 2) :=
    hlog_cont.div hpow_cont (Real.rpow_pos_of_pos hhalf p).ne'
  have hval : Real.log (Real.sinP p (Real.piP p / 2) / (Real.piP p / 2)) /
      (Real.piP p / 2) ^ p = sinPLowerConst p := by
    rw [hquot_val, Real.div_rpow hpi.le zero_le_two, sinPLowerConst_def, div_div_eq_mul_div,
      mul_comm]
  rw [← hval]
  exact hfull_cont.tendsto.mono_left nhdsWithin_le_nhds

/-- Sharp exponential bounds and best-possible-constant optimality for $\frac{\sin_p x}{x}$ on
$(0, \pi_p / 2)$ when $p \ge 2$. -/
theorem sinP_div_self_best_exp_bounds {p : ℝ} (hp : 2 ≤ p) :
    (∀ x ∈ Set.Ioo 0 (Real.piP p / 2),
        Real.exp (sinPLowerConst p * x ^ p) < Real.sinP p x / x ∧
          Real.sinP p x / x < Real.exp (sinPUpperConst p * x ^ p)) ∧
      IsGreatest {c : ℝ | ∀ x ∈ Set.Ioo 0 (Real.piP p / 2),
        Real.exp (c * x ^ p) < Real.sinP p x / x} (sinPLowerConst p) ∧
      IsLeast {c : ℝ | ∀ x ∈ Set.Ioo 0 (Real.piP p / 2),
        Real.sinP p x / x < Real.exp (c * x ^ p)} (sinPUpperConst p) ∧
      IsGreatest {c : ℝ | ∀ x ∈ Set.Ioo 0 (Real.piP p / 2),
        Real.exp (c * x ^ p) ≤ Real.sinP p x / x} (sinPLowerConst p) ∧
      IsLeast {c : ℝ | ∀ x ∈ Set.Ioo 0 (Real.piP p / 2),
        Real.sinP p x / x ≤ Real.exp (c * x ^ p)} (sinPUpperConst p) := by
  have hp1 : 1 < p := by linarith
  exact exp_bounds_and_best_of_strictAntiOn_log_div (half_pos (Real.piP_pos hp1))
    (fun x hx ↦ div_pos (Real.sinP_pos_of_mem_Ioo hp1 ⟨hx.1, by linarith [hx.1, hx.2]⟩) hx.1)
    (strictAntiOn_log_sinP_div_self hp)
    (tendsto_log_sinP_div_self_nhdsGT_zero hp)
    (tendsto_log_sinP_div_self_nhdsLT_piP_div_two hp1)

/-- Pointwise strict exponential bounds
$e^{\alpha x^p} < \frac{\sin_p x}{x} < e^{\beta x^p}$ for $p \ge 2$ and $x \in (0, \pi_p / 2)$. -/
theorem sinP_div_self_exp_bounds {p x : ℝ} (hp : 2 ≤ p)
    (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    Real.exp (sinPLowerConst p * x ^ p) < Real.sinP p x / x ∧
      Real.sinP p x / x < Real.exp (sinPUpperConst p * x ^ p) :=
  (sinP_div_self_best_exp_bounds hp).1 x hx

/-! ### Exponential bounds for `cos_p x` and `p = 1` boundary analysis -/

/-- Optimal lower exponential constant $\alpha_1 = \frac{\ln(\cos_p a)}{a^p}$ for $\cos_p x$ on
$(0, a)$. -/
def cosPLowerConst (p a : ℝ) : ℝ :=
  Real.log (Real.cosP p a) / a ^ p

/-- Definitional unfolding of `cosPLowerConst`. -/
theorem cosPLowerConst_def (p a : ℝ) :
    cosPLowerConst p a = Real.log (Real.cosP p a) / a ^ p := by
  rw [cosPLowerConst]

/-- Optimal upper exponential constant $\beta_1 = -\frac{1}{p}$ for $\cos_p x$ on $(0, a)$. -/
def cosPUpperConst (p : ℝ) : ℝ :=
  -(1 / p)

/-- Definitional unfolding of `cosPUpperConst`. -/
theorem cosPUpperConst_def (p : ℝ) :
    cosPUpperConst p = -(1 / p) := by
  rw [cosPUpperConst]

/-- Derivative of $x \mapsto \ln(\cos_p x)$ on $(0, \pi_p / 2)$ for $p > 1$, expressed via
$\tan_p x$. -/
private lemma hasDerivAt_log_cosP {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    HasDerivAt (fun t ↦ Real.log (Real.cosP p t)) (-(tanP p x ^ (p - 1))) x := by
  have hsx : 0 < Real.sinP p x := Real.sinP_pos_of_mem_Ioo hp ⟨hx.1, by linarith [hx.1, hx.2]⟩
  have hcx : 0 < Real.cosP p x := Real.cosP_pos_of_mem_Ioo hp ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hd := (hasDerivAt_cosP_of_mem_Ico hp ⟨hx.1.le, hx.2⟩).log hcx.ne'
  refine hd.congr_deriv ?_
  rw [tanP_def, Real.div_rpow hsx.le hcx.le, neg_div, neg_inj]
  have hc_pow : Real.cosP p x ^ (2 - p) / Real.cosP p x = (Real.cosP p x ^ (p - 1))⁻¹ := by
    rw [← Real.rpow_sub_one hcx.ne', show 2 - p - 1 = -(p - 1) by ring, Real.rpow_neg hcx.le]
  calc Real.cosP p x ^ (2 - p) * Real.sinP p x ^ (p - 1) / Real.cosP p x
      = (Real.cosP p x ^ (2 - p) / Real.cosP p x) * Real.sinP p x ^ (p - 1) := by ring
    _ = (Real.cosP p x ^ (p - 1))⁻¹ * Real.sinP p x ^ (p - 1) := by rw [hc_pow]
    _ = Real.sinP p x ^ (p - 1) / Real.cosP p x ^ (p - 1) := inv_mul_eq_div _ _

/-- For $p > 1$ and $a < \pi_p / 2$, the function $x \mapsto \frac{\ln(\cos_p x)}{x^p}$ is
strictly decreasing on $(0, a)$. -/
theorem strictAntiOn_log_cosP {p a : ℝ} (hp : 1 < p) (ha : a < Real.piP p / 2) :
    StrictAntiOn (fun x ↦ Real.log (Real.cosP p x) / x ^ p) (Set.Ioo 0 a) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hg₁_cont : ContinuousOn (fun x ↦ Real.log (Real.cosP p x)) (Set.Icc 0 a) := by
    refine ContinuousOn.log (Real.continuous_cosP hp).continuousOn fun x hx ↦ ?_
    exact (Real.cosP_pos_of_mem_Ioo hp
      ⟨by linarith [Real.piP_pos hp, hx.1], hx.2.trans_lt ha⟩).ne'
  have hlh := (monotone_lhopital_strictAntiOn (f₂ := fun x : ℝ ↦ x ^ p) hg₁_cont
    (continuous_id'.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn
    (fun x hx ↦
      (hasDerivAt_log_cosP hp ⟨hx.1, hx.2.trans ha⟩).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (Real.hasDerivAt_rpow_const
      (Or.inl hx.1.ne')).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ ?_)
    (fun u hu v hv huv ↦ ?_)).1
  · simpa only [Real.cosP_zero hp, Real.log_one, Real.zero_rpow hp0.ne', sub_zero] using hlh
  · rw [(Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.1.ne')).deriv]
    exact (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 _)).ne'
  · have hu' : u ∈ Set.Ioo 0 (Real.piP p / 2) := ⟨hu.1, hu.2.trans ha⟩
    have hv' : v ∈ Set.Ioo 0 (Real.piP p / 2) := ⟨hv.1, hv.2.trans ha⟩
    have hratio : ∀ t (ht : t ∈ Set.Ioo 0 (Real.piP p / 2)),
        -(tanP p t ^ (p - 1)) / (p * t ^ (p - 1)) =
          -(1 / (p * (t / tanP p t) ^ (p - 1))) := by
      intro t ht
      have htt : 0 < tanP p t := tanP_pos_of_mem_Ioo hp ht
      have htp_ne : tanP p t ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos htt _).ne'
      rw [Real.div_rpow ht.1.le htt.le, neg_div, neg_inj]
      field_simp [hp0.ne', htp_ne, (Real.rpow_pos_of_pos ht.1 (p - 1)).ne']
    change deriv (fun x ↦ Real.log (Real.cosP p x)) v / deriv (fun x : ℝ ↦ x ^ p) v <
      deriv (fun x ↦ Real.log (Real.cosP p x)) u / deriv (fun x : ℝ ↦ x ^ p) u
    rw [(hasDerivAt_log_cosP hp hv').deriv,
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl hv.1.ne')).deriv,
      (hasDerivAt_log_cosP hp hu').deriv,
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.1.ne')).deriv,
      hratio v hv', hratio u hu']
    have hvu : v / tanP p v < u / tanP p u := strictAntiOn_div_tanP hp hu' hv' huv
    have hv_pos : 0 < v / tanP p v := div_tanP_pos hp hv'
    have hpow : (v / tanP p v) ^ (p - 1) < (u / tanP p u) ^ (p - 1) :=
      Real.rpow_lt_rpow hv_pos.le hvu (sub_pos.mpr hp)
    exact neg_lt_neg (one_div_lt_one_div_of_lt
      (mul_pos hp0 (Real.rpow_pos_of_pos hv_pos _))
      (mul_lt_mul_of_pos_left hpow hp0))

/-- Right-hand limit $\lim_{x \to 0^+} \frac{\ln(\cos_p x)}{x^p} = -\frac{1}{p}$ for $p > 1$. -/
theorem tendsto_log_cosP_nhdsGT_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (fun x ↦ Real.log (Real.cosP p x) / x ^ p) (𝓝[>] 0)
      (𝓝 (cosPUpperConst p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hhalf : 0 < Real.piP p / 2 := half_pos (Real.piP_pos hp)
  refine HasDerivAt.lhopital_zero_right_on_Ioo hhalf
    (fun x hx ↦ hasDerivAt_log_cosP hp hx)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl hx.1.ne'))
    (fun x hx ↦ (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 _)).ne')
    ?_ ?_ ?_
  · have hc : ContinuousAt (fun x ↦ Real.log (Real.cosP p x)) 0 :=
      (Real.continuous_cosP hp).continuousAt.log (by rw [Real.cosP_zero hp]; exact one_ne_zero)
    simpa [Real.cosP_zero hp] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have hc : Continuous (fun x : ℝ ↦ x ^ p) := continuous_id.rpow_const fun _ ↦ Or.inr hp0.le
    simpa [Real.zero_rpow hp0.ne'] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · have ht : Tendsto (fun x ↦ (tanP p x / x) ^ (p - 1)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [Real.one_rpow] using
        (tendsto_tanP_div_self_nhdsGT_zero hp).rpow_const (Or.inl one_ne_zero)
    have hlim : Tendsto (fun x ↦ cosPUpperConst p * (tanP p x / x) ^ (p - 1)) (𝓝[>] 0)
        (𝓝 (cosPUpperConst p)) := by
      simpa only [mul_one] using ht.const_mul (cosPUpperConst p)
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hhalf] with x hx
    have htx : 0 < tanP p x := tanP_pos_of_mem_Ioo hp hx
    rw [cosPUpperConst_def, Real.div_rpow htx.le hx.1.le]
    ring

/-- Left-hand limit $\lim_{x \to a^-} \frac{\ln(\cos_p x)}{x^p} = \frac{\ln(\cos_p a)}{a^p}$ for
$p > 1$ and $0 < a < \pi_p / 2$. -/
theorem tendsto_log_cosP_nhdsLT {p a : ℝ} (hp : 1 < p) (ha₀ : 0 < a)
    (ha : a < Real.piP p / 2) :
    Tendsto (fun x ↦ Real.log (Real.cosP p x) / x ^ p) (𝓝[<] a)
      (𝓝 (cosPLowerConst p a)) := by
  have hca : 0 < Real.cosP p a :=
    Real.cosP_pos_of_mem_Ioo hp ⟨by linarith [Real.piP_pos hp, ha₀], ha⟩
  have hcont : ContinuousAt (fun x ↦ Real.log (Real.cosP p x) / x ^ p) a :=
    ((Real.continuous_cosP hp).continuousAt.log hca.ne').div
      (continuousAt_id.rpow_const (Or.inl ha₀.ne')) (Real.rpow_pos_of_pos ha₀ p).ne'
  rw [cosPLowerConst_def]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Sharp exponential bounds and best-possible-constant optimality for $\cos_p x$ on $(0, a)$ when
$p > 1$ and $0 < a < \pi_p / 2$. -/
theorem cosP_best_exp_bounds {p a : ℝ} (hp : 1 < p) (ha₀ : 0 < a)
    (ha : a < Real.piP p / 2) :
    (∀ x ∈ Set.Ioo 0 a,
        Real.exp (cosPLowerConst p a * x ^ p) < Real.cosP p x ∧
          Real.cosP p x < Real.exp (cosPUpperConst p * x ^ p)) ∧
      IsGreatest {c : ℝ | ∀ x ∈ Set.Ioo 0 a,
        Real.exp (c * x ^ p) < Real.cosP p x} (cosPLowerConst p a) ∧
      IsLeast {c : ℝ | ∀ x ∈ Set.Ioo 0 a,
        Real.cosP p x < Real.exp (c * x ^ p)} (cosPUpperConst p) ∧
      IsGreatest {c : ℝ | ∀ x ∈ Set.Ioo 0 a,
        Real.exp (c * x ^ p) ≤ Real.cosP p x} (cosPLowerConst p a) ∧
      IsLeast {c : ℝ | ∀ x ∈ Set.Ioo 0 a,
        Real.cosP p x ≤ Real.exp (c * x ^ p)} (cosPUpperConst p) :=
  exp_bounds_and_best_of_strictAntiOn_log_div ha₀
    (fun _ hx ↦ Real.cosP_pos_of_mem_Ioo hp ⟨by linarith [Real.piP_pos hp, hx.1], hx.2.trans ha⟩)
    (strictAntiOn_log_cosP hp ha)
    (tendsto_log_cosP_nhdsGT_zero hp)
    (tendsto_log_cosP_nhdsLT hp ha₀ ha)

/-- Pointwise strict exponential bounds
$e^{\alpha_1 x^p} < \cos_p x < e^{\beta_1 x^p}$ for $p > 1$, $a < \pi_p / 2$, and
$x \in (0, a)$. -/
theorem cosP_exp_bounds {p a x : ℝ} (hp : 1 < p) (ha : a < Real.piP p / 2)
    (hx : x ∈ Set.Ioo 0 a) :
    Real.exp (cosPLowerConst p a * x ^ p) < Real.cosP p x ∧
      Real.cosP p x < Real.exp (cosPUpperConst p * x ^ p) :=
  (cosP_best_exp_bounds hp (hx.1.trans hx.2) ha).1 x hx

/-- As $p \to 1^+$, the generalized quarter-period $\pi_p / 2 = \frac{\pi}{p \sin(\pi / p)}$
diverges to $+\infty$. -/
theorem tendsto_piP_div_two_nhdsGT_one :
    Tendsto (fun p ↦ Real.piP p / 2) (𝓝[>] 1) Filter.atTop := by
  have hden_cont : ContinuousAt (fun p : ℝ ↦ p * Real.sin (Real.pi / p)) 1 :=
    continuousAt_id.mul (Real.continuous_sin.continuousAt.comp
      (continuousAt_const.div continuousAt_id one_ne_zero))
  have hden_zero : Tendsto (fun p : ℝ ↦ p * Real.sin (Real.pi / p)) (𝓝[>] 1) (𝓝 0) := by
    have hval : (1 : ℝ) * Real.sin (Real.pi / 1) = 0 := by simp [Real.sin_pi]
    rw [← hval]
    exact hden_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hden_pos : Tendsto (fun p : ℝ ↦ p * Real.sin (Real.pi / p)) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_zero ?_
    filter_upwards [Ioo_mem_nhdsGT one_lt_two] with p hp
    have hp0 : 0 < p := zero_lt_one.trans hp.1
    have hsin : 0 < Real.sin (Real.pi / p) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hp0)
        ((div_lt_iff₀ hp0).mpr (by nlinarith [Real.pi_pos, hp.1]))
    exact mul_pos hp0 hsin
  have hinv : Tendsto (fun p : ℝ ↦ (p * Real.sin (Real.pi / p))⁻¹) (𝓝[>] 1) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_pos
  have hmul : Tendsto (fun p : ℝ ↦ Real.pi * (p * Real.sin (Real.pi / p))⁻¹)
      (𝓝[>] 1) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop Real.pi_pos hinv
  refine hmul.congr fun p ↦ ?_
  rw [Real.piP_def]
  ring

/-- At the limiting exponent $p = 1$, the improper-integral inverse $\sin_1(x) = 1 - e^{-x}$
satisfies $\int_0^{1 - e^{-x}} (1 - t)^{-1}\,dt = x$ with derivative $\cos_1(x) = e^{-x}$, and for
every $a > 0$ and $x \in (0, a)$ the constants $\alpha_1 = \ln(e^{-a}) / a^1 = -1$ and
$\beta_1 = -1 / 1 = -1$ coincide so both strict exponential bounds collapse to equalities. -/
theorem cosOne_limiting_exp_bounds_eq {a x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Ioo 0 a) :
    let α₁ := Real.log (Real.exp (-a)) / a ^ (1 : ℝ)
    let β₁ := -(1 / (1 : ℝ))
    (∫ t in (0 : ℝ)..(1 - Real.exp (-x)), (1 - t)⁻¹) = x ∧
      HasDerivAt (fun t ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x ∧
      Real.exp (α₁ * x ^ (1 : ℝ)) = Real.exp (-x) ∧
      Real.exp (-x) = Real.exp (β₁ * x ^ (1 : ℝ)) ∧
      ¬ (Real.exp (α₁ * x ^ (1 : ℝ)) < Real.exp (-x) ∧
        Real.exp (-x) < Real.exp (β₁ * x ^ (1 : ℝ))) := by
  intro α₁ β₁
  have hexp_lt : Real.exp (-x) < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hx.1)
  have hb_nonneg : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr hexp_lt.le
  have hsub_pos : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - Real.exp (-x)), 0 < 1 - t := by
    intro t ht
    rw [Set.uIcc_of_le hb_nonneg] at ht
    linarith [Real.exp_pos (-x), ht.2]
  have hint : (∫ t in (0 : ℝ)..(1 - Real.exp (-x)), (1 - t)⁻¹) = x := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - Real.exp (-x)),
        HasDerivAt (fun s ↦ -Real.log (1 - s)) ((1 - t)⁻¹) t := by
      intro t ht
      have hne : 1 - t ≠ 0 := (hsub_pos t ht).ne'
      have hd1 : HasDerivAt (fun s ↦ 1 - s) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      exact (hd1.log hne).neg.congr_deriv (by ring)
    have hinteg : IntervalIntegrable (fun t : ℝ ↦ (1 - t)⁻¹) volume 0 (1 - Real.exp (-x)) :=
      (ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id)
        fun t ht ↦ (hsub_pos t ht).ne').intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinteg]
    simp [Real.log_exp]
  have hderiv_sin1 : HasDerivAt (fun t ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
    have hd := (hasDerivAt_const x (1 : ℝ)).sub
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg)
    exact hd.congr_deriv (by ring)
  have hα : α₁ = -1 := by
    change Real.log (Real.exp (-a)) / a ^ (1 : ℝ) = -1
    rw [Real.log_exp, Real.rpow_one, neg_div, div_self ha.ne']
  have hβ : β₁ = -1 := by
    change -(1 / (1 : ℝ)) = -1
    norm_num
  have heq1 : Real.exp (α₁ * x ^ (1 : ℝ)) = Real.exp (-x) := by
    rw [hα, Real.rpow_one, neg_one_mul]
  have heq2 : Real.exp (-x) = Real.exp (β₁ * x ^ (1 : ℝ)) := by
    rw [hβ, Real.rpow_one, neg_one_mul]
  refine ⟨hint, hderiv_sin1, heq1, heq2, ?_⟩
  rintro ⟨hlt, _⟩
  exact lt_irrefl _ (heq1 ▸ hlt)

/-! ### Exponential bounds for `x / tan_p x` -/

/-- Optimal lower exponential constant $\alpha_2 = \frac{\ln(b / \tan_p b)}{b^p}$ for
$\frac{x}{\tan_p x}$ on $(0, b)$. -/
def divTanPLowerConst (p b : ℝ) : ℝ :=
  Real.log (b / tanP p b) / b ^ p

/-- Definitional unfolding of `divTanPLowerConst`. -/
theorem divTanPLowerConst_def (p b : ℝ) :
    divTanPLowerConst p b = Real.log (b / tanP p b) / b ^ p := by
  rw [divTanPLowerConst]

/-- Optimal upper exponential constant $\beta_2 = -\frac{1}{p + 1}$ for $\frac{x}{\tan_p x}$ on
$(0, b)$. -/
def divTanPUpperConst (p : ℝ) : ℝ :=
  -(1 / (p + 1))

/-- Definitional unfolding of `divTanPUpperConst`. -/
theorem divTanPUpperConst_def (p : ℝ) :
    divTanPUpperConst p = -(1 / (p + 1)) := by
  rw [divTanPUpperConst]

/-- Derivative of $x \mapsto \ln(x / \tan_p x)$ on $(0, \pi_p / 2)$ for $p > 1$. -/
private lemma hasDerivAt_log_div_tanP {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    HasDerivAt (fun t ↦ Real.log (t / tanP p t))
      ((tanP p x - x * secP p x ^ p) / (x * tanP p x)) x := by
  have htx : 0 < tanP p x := tanP_pos_of_mem_Ioo hp hx
  have hdtan : HasDerivAt (tanP p) (secP p x ^ p) x := by
    rw [secP_rpow_eq_one_add_tanP_rpow hp ⟨hx.1.le, hx.2⟩]
    exact hasDerivAt_tanP_of_mem_Ico hp ⟨hx.1.le, hx.2⟩
  have hquot : HasDerivAt (fun t ↦ t / tanP p t)
      ((1 * tanP p x - x * secP p x ^ p) / tanP p x ^ 2) x :=
    (hasDerivAt_id' x).div hdtan htx.ne'
  refine (hquot.log (div_tanP_pos hp hx).ne').congr_deriv ?_
  field_simp [hx.1.ne', htx.ne']

/-- Derivative of $h_3(x) = \tan_p x - x \sec_p^p x$ on $(0, \pi_p / 2)$ for $p > 1$. -/
private lemma hasDerivAt_tanP_sub_mul_secP_rpow {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    HasDerivAt (fun t ↦ tanP p t - t * secP p t ^ p)
      (-(p * x * secP p x ^ p * tanP p x ^ (p - 1))) x := by
  have hsx : 0 < secP p x := secP_pos_of_mem_Ioo hp ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hdtan : HasDerivAt (tanP p) (secP p x ^ p) x := by
    rw [secP_rpow_eq_one_add_tanP_rpow hp ⟨hx.1.le, hx.2⟩]
    exact hasDerivAt_tanP_of_mem_Ico hp ⟨hx.1.le, hx.2⟩
  have hdsec_pow : HasDerivAt (fun t ↦ secP p t ^ p)
      (p * secP p x ^ p * tanP p x ^ (p - 1)) x := by
    have hcomp := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hsx.ne')).comp x
      (hasDerivAt_secP_of_mem_Ico hp ⟨hx.1.le, hx.2⟩)
    refine hcomp.congr_deriv ?_
    have hpow : secP p x ^ (p - 1) * secP p x = secP p x ^ p := by
      rw [← Real.rpow_add_one hsx.ne', sub_add_cancel]
    calc p * secP p x ^ (p - 1) * (secP p x * tanP p x ^ (p - 1))
        = p * (secP p x ^ (p - 1) * secP p x) * tanP p x ^ (p - 1) := by ring
      _ = p * secP p x ^ p * tanP p x ^ (p - 1) := by rw [hpow]
  exact (hdtan.sub ((hasDerivAt_id' x).mul hdsec_pow)).congr_deriv (by ring)

/-- Derivative of $h_4(x) = p x^p \tan_p x$ on $(0, \pi_p / 2)$ for $p > 1$. -/
private lemma hasDerivAt_mul_rpow_mul_tanP {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    HasDerivAt (fun t ↦ p * t ^ p * tanP p t)
      (p * (x ^ p * secP p x ^ p + p * x ^ (p - 1) * tanP p x)) x := by
  have hdtan : HasDerivAt (tanP p) (secP p x ^ p) x := by
    rw [secP_rpow_eq_one_add_tanP_rpow hp ⟨hx.1.le, hx.2⟩]
    exact hasDerivAt_tanP_of_mem_Ico hp ⟨hx.1.le, hx.2⟩
  have hd : HasDerivAt (fun t ↦ p * (t ^ p * tanP p t))
      (p * (p * x ^ (p - 1) * tanP p x + x ^ p * secP p x ^ p)) x :=
    ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).mul hdtan).const_mul p
  have hfun : (fun t ↦ p * (t ^ p * tanP p t)) = fun t ↦ p * t ^ p * tanP p t := by
    ext t; ring
  rw [hfun] at hd
  exact hd.congr_deriv (by ring)

/-- Algebraic reduction of $h_3'(x) / h_4'(x)$ to a rational function of $x / \tan_p x$ and
$\cos_p^p x$ on $(0, \pi_p / 2)$ for $p > 1$. -/
private lemma div_tanP_second_deriv_ratio_eq {p x : ℝ} (hp : 1 < p)
    (hx : x ∈ Set.Ioo 0 (Real.piP p / 2)) :
    (-(p * x * secP p x ^ p * tanP p x ^ (p - 1))) /
        (p * (x ^ p * secP p x ^ p + p * x ^ (p - 1) * tanP p x)) =
      -(1 / ((x / tanP p x) ^ (p - 1) +
        p * (x / tanP p x) ^ (p - 2) * Real.cosP p x ^ p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcx : 0 < Real.cosP p x := Real.cosP_pos_of_mem_Ioo hp ⟨by linarith [hx.1, hx.2], hx.2⟩
  have hsx : 0 < secP p x := secP_pos_of_mem_Ioo hp ⟨by linarith [hx.1, hx.2], hx.2⟩
  have htx : 0 < tanP p x := tanP_pos_of_mem_Ioo hp hx
  have hux : 0 < x / tanP p x := div_tanP_pos hp hx
  have hden1_pos : 0 < x ^ p * secP p x ^ p + p * x ^ (p - 1) * tanP p x :=
    add_pos (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos hsx _))
      (mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 _)) htx)
  have hden2_pos : 0 < (x / tanP p x) ^ (p - 1) +
      p * (x / tanP p x) ^ (p - 2) * Real.cosP p x ^ p :=
    add_pos (Real.rpow_pos_of_pos hux _)
      (mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos hux _)) (Real.rpow_pos_of_pos hcx _))
  have hkey : ((x / tanP p x) ^ (p - 1) +
        p * (x / tanP p x) ^ (p - 2) * Real.cosP p x ^ p) *
      (x * secP p x ^ p * tanP p x ^ (p - 1)) =
      x ^ p * secP p x ^ p + p * x ^ (p - 1) * tanP p x := by
    have ht1 : (x / tanP p x) ^ (p - 1) * (x * secP p x ^ p * tanP p x ^ (p - 1)) =
        x ^ p * secP p x ^ p := by
      rw [Real.div_rpow hx.1.le htx.le]
      have ht_ne : tanP p x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos htx _).ne'
      have hmid : x ^ (p - 1) / tanP p x ^ (p - 1) *
          (x * secP p x ^ p * tanP p x ^ (p - 1)) = (x ^ (p - 1) * x) * secP p x ^ p := by
        field_simp [ht_ne]
      rw [hmid, ← Real.rpow_add_one hx.1.ne', sub_add_cancel]
    have ht2 : p * (x / tanP p x) ^ (p - 2) * Real.cosP p x ^ p *
        (x * secP p x ^ p * tanP p x ^ (p - 1)) = p * x ^ (p - 1) * tanP p x := by
      rw [Real.div_rpow hx.1.le htx.le]
      have ht_ne : tanP p x ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos htx _).ne'
      have ht_div : tanP p x ^ (p - 1) / tanP p x ^ (p - 2) = tanP p x := by
        rw [← Real.rpow_sub htx, show p - 1 - (p - 2) = (1 : ℝ) by ring, Real.rpow_one]
      have hcsec : Real.cosP p x ^ p * secP p x ^ p = 1 := by
        rw [secP_def, ← Real.mul_rpow hcx.le (one_div_nonneg.mpr hcx.le),
          mul_one_div_cancel hcx.ne', Real.one_rpow]
      have hx_mul : x ^ (p - 2) * x = x ^ (p - 1) := by
        rw [← Real.rpow_add_one hx.1.ne', show p - 2 + 1 = p - 1 by ring]
      calc p * (x ^ (p - 2) / tanP p x ^ (p - 2)) * Real.cosP p x ^ p *
              (x * secP p x ^ p * tanP p x ^ (p - 1))
          = p * (x ^ (p - 2) * x) * (Real.cosP p x ^ p * secP p x ^ p) *
              (tanP p x ^ (p - 1) / tanP p x ^ (p - 2)) := by
            field_simp [ht_ne]
        _ = p * x ^ (p - 1) * tanP p x := by rw [hx_mul, hcsec, ht_div, mul_one]
    linarith
  rw [neg_div, neg_inj]
  rw [div_eq_div_iff (mul_pos hp0 hden1_pos).ne' hden2_pos.ne']
  linear_combination p * hkey

/-- For $p \ge 2$ and $b < \pi_p / 2$, the function $x \mapsto \frac{\ln(x / \tan_p x)}{x^p}$
is strictly decreasing on $(0, b)$. -/
theorem strictAntiOn_log_div_tanP {p b : ℝ} (hp : 2 ≤ p) (hb : b < Real.piP p / 2) :
    StrictAntiOn (fun x ↦ Real.log (x / tanP p x) / x ^ p) (Set.Ioo 0 b) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  let h₁ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else Real.log (t / tanP p t)
  let h₂ : ℝ → ℝ := fun t ↦ t ^ p
  let h₃ : ℝ → ℝ := fun t ↦ tanP p t - t * secP p t ^ p
  let h₄ : ℝ → ℝ := fun t ↦ p * t ^ p * tanP p t
  have hsub_oo : Set.Icc 0 b ⊆ Set.Ioo (-(Real.piP p / 2)) (Real.piP p / 2) := fun t ht ↦
    ⟨by linarith [Real.piP_pos hp1, ht.1], ht.2.trans_lt hb⟩
  have htan_cont : ContinuousOn (tanP p) (Set.Icc 0 b) :=
    (continuousOn_tanP hp1).mono hsub_oo
  have hsec_cont : ContinuousOn (fun t ↦ secP p t ^ p) (Set.Icc 0 b) := by
    have hsc : ContinuousOn (secP p) (Set.Icc 0 b) := by
      have hfun : secP p = fun t ↦ 1 / Real.cosP p t := funext (secP_def p)
      rw [hfun]
      exact continuousOn_const.div (Real.continuous_cosP hp1).continuousOn
        fun t ht ↦ (Real.cosP_pos_of_mem_Ioo hp1 (hsub_oo ht)).ne'
    exact hsc.rpow_const fun _ _ ↦ Or.inr hp0.le
  have hh₃_anti : StrictAntiOn (fun t ↦ h₃ t / h₄ t) (Set.Ioo 0 b) := by
    refine PaperLib.Real.strictAntiOn_div_of_deriv_div
      (htan_cont.sub (continuousOn_id.mul hsec_cont))
      (((continuousOn_const.mul
        (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn)).mul htan_cont)
      (fun t ht ↦ (hasDerivAt_tanP_sub_mul_secP_rpow hp1
        ⟨ht.1, ht.2.trans hb⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hasDerivAt_mul_rpow_mul_tanP hp1
        ⟨ht.1, ht.2.trans hb⟩).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_) (by simp [h₃, tanP_zero hp1]) (by simp [h₄, tanP_zero hp1])
      (fun u hu v hv huv ↦ ?_)
    · rw [(hasDerivAt_mul_rpow_mul_tanP hp1 ⟨ht.1, ht.2.trans hb⟩).deriv]
      have htt : 0 < tanP p t := tanP_pos_of_mem_Ioo hp1 ⟨ht.1, ht.2.trans hb⟩
      have hst : 0 < secP p t :=
        secP_pos_of_mem_Ioo hp1 ⟨by linarith [ht.1, ht.2, hb], ht.2.trans hb⟩
      exact ne_of_gt (mul_pos hp0 (add_pos
        (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos hst _))
        (mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos ht.1 _)) htt)))
    · have hu' : u ∈ Set.Ioo 0 (Real.piP p / 2) := ⟨hu.1, hu.2.trans hb⟩
      have hv' : v ∈ Set.Ioo 0 (Real.piP p / 2) := ⟨hv.1, hv.2.trans hb⟩
      change deriv h₃ v / deriv h₄ v < deriv h₃ u / deriv h₄ u
      rw [(hasDerivAt_tanP_sub_mul_secP_rpow hp1 hv').deriv,
        (hasDerivAt_mul_rpow_mul_tanP hp1 hv').deriv,
        (hasDerivAt_tanP_sub_mul_secP_rpow hp1 hu').deriv,
        (hasDerivAt_mul_rpow_mul_tanP hp1 hu').deriv,
        div_tanP_second_deriv_ratio_eq hp1 hv', div_tanP_second_deriv_ratio_eq hp1 hu']
      have hvu : v / tanP p v < u / tanP p u := strictAntiOn_div_tanP hp1 hu' hv' huv
      have hv_pos : 0 < v / tanP p v := div_tanP_pos hp1 hv'
      have hu_pos : 0 < u / tanP p u := div_tanP_pos hp1 hu'
      have hcv_pos : 0 < Real.cosP p v :=
        Real.cosP_pos_of_mem_Ioo hp1 ⟨by linarith [hv'.1, hv'.2], hv'.2⟩
      have hcos_lt : Real.cosP p v < Real.cosP p u :=
        strictAntiOn_cosP_Icc hp1 ⟨hu'.1.le, hu'.2.le⟩ ⟨hv'.1.le, hv'.2.le⟩ huv
      have hpow1 : (v / tanP p v) ^ (p - 1) < (u / tanP p u) ^ (p - 1) :=
        Real.rpow_lt_rpow hv_pos.le hvu (by linarith)
      have hpow2 : (v / tanP p v) ^ (p - 2) ≤ (u / tanP p u) ^ (p - 2) :=
        Real.rpow_le_rpow hv_pos.le hvu.le (sub_nonneg.mpr hp)
      have hcos_pow : Real.cosP p v ^ p ≤ Real.cosP p u ^ p :=
        Real.rpow_le_rpow hcv_pos.le hcos_lt.le hp0.le
      have hterm2 : p * (v / tanP p v) ^ (p - 2) * Real.cosP p v ^ p ≤
          p * (u / tanP p u) ^ (p - 2) * Real.cosP p u ^ p :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow2 hp0.le) hcos_pow
          (Real.rpow_nonneg hcv_pos.le p) (mul_nonneg hp0.le (Real.rpow_nonneg hu_pos.le _))
      have hden_pos : 0 < (v / tanP p v) ^ (p - 1) +
          p * (v / tanP p v) ^ (p - 2) * Real.cosP p v ^ p :=
        add_pos (Real.rpow_pos_of_pos hv_pos _)
          (mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos hv_pos _)) (Real.rpow_pos_of_pos hcv_pos _))
      exact neg_lt_neg
        (one_div_lt_one_div_of_lt hden_pos (add_lt_add_of_lt_of_le hpow1 hterm2))
  have hh₁_cont : ContinuousOn h₁ (Set.Icc 0 b) := by
    refine continuousOn_if_zero_Icc ?_ fun t ht ↦ ?_
    · have hlog := (tendsto_div_tanP_nhdsGT_zero hp1).log one_ne_zero
      rwa [Real.log_one] at hlog
    · have ht' : t ∈ Set.Ioo 0 (Real.piP p / 2) := ⟨ht.1, ht.2.trans_lt hb⟩
      have htan_at : ContinuousAt (tanP p) t :=
        (continuousOn_tanP hp1).continuousAt
          (isOpen_Ioo.mem_nhds ⟨by linarith [ht'.1, ht'.2], ht'.2⟩)
      exact (continuousAt_id.div htan_at (tanP_pos_of_mem_Ioo hp1 ht').ne').log
        (div_tanP_pos hp1 ht').ne'
  have hh₁_anti : StrictAntiOn (fun t ↦ h₁ t / h₂ t) (Set.Ioo 0 b) := by
    have hlh := (monotone_lhopital_strictAntiOn (f₁ := h₁) (f₂ := h₂) hh₁_cont
      (continuous_id'.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn
      (fun t ht ↦
        (hasDerivAt_if_zero_of_pos ht.1
          (hasDerivAt_log_div_tanP hp1
            ⟨ht.1, ht.2.trans hb⟩)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (Real.hasDerivAt_rpow_const
        (Or.inl ht.1.ne')).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_) (fun u hu v hv huv ↦ ?_)).1
    · simpa only [h₁, h₂, ↓reduceIte, Real.zero_rpow hp0.ne', sub_zero] using hlh
    · rw [(Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.1.ne')).deriv]
      exact (mul_pos hp0 (Real.rpow_pos_of_pos ht.1 _)).ne'
    · have hquot_eq : ∀ t ∈ Set.Ioo 0 b, deriv h₁ t / deriv h₂ t = h₃ t / h₄ t := by
        intro t ht
        have ht' : t ∈ Set.Ioo 0 (Real.piP p / 2) := ⟨ht.1, ht.2.trans hb⟩
        rw [(hasDerivAt_if_zero_of_pos ht.1 (hasDerivAt_log_div_tanP hp1 ht')).deriv,
          (Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.1.ne')).deriv]
        change (tanP p t - t * secP p t ^ p) / (t * tanP p t) / (p * t ^ (p - 1)) =
          (tanP p t - t * secP p t ^ p) / (p * t ^ p * tanP p t)
        have hpow : t ^ (p - 1) * t = t ^ p := by
          rw [← Real.rpow_add_one ht.1.ne', sub_add_cancel]
        rw [div_div]
        congr 1
        linear_combination p * tanP p t * hpow
      change deriv h₁ v / deriv h₂ v < deriv h₁ u / deriv h₂ u
      rw [hquot_eq v hv, hquot_eq u hu]
      exact hh₃_anti hu hv huv
  intro x hx y hy hxy
  have hstep := hh₁_anti hx hy hxy
  have hhx : h₁ x = Real.log (x / tanP p x) := by
    change (if x = 0 then 0 else Real.log (x / tanP p x)) = _
    split_ifs with hx0
    · exact absurd hx0 hx.1.ne'
    · rfl
  have hhy : h₁ y = Real.log (y / tanP p y) := by
    change (if y = 0 then 0 else Real.log (y / tanP p y)) = _
    split_ifs with hy0
    · exact absurd hy0 hy.1.ne'
    · rfl
  simpa only [hhx, hhy, h₂] using hstep

/-- Right-hand limit $\lim_{x \to 0^+} \frac{\ln(x / \tan_p x)}{x^p} = -\frac{1}{p + 1}$ for
$p \ge 2$. -/
theorem tendsto_log_div_tanP_nhdsGT_zero {p : ℝ} (hp : 2 ≤ p) :
    Tendsto (fun x ↦ Real.log (x / tanP p x) / x ^ p) (𝓝[>] 0)
      (𝓝 (divTanPUpperConst p)) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hhalf : 0 < Real.piP p / 2 := half_pos (Real.piP_pos hp1)
  let h₃ : ℝ → ℝ := fun t ↦ tanP p t - t * secP p t ^ p
  let h₄ : ℝ → ℝ := fun t ↦ p * t ^ p * tanP p t
  have htan_at0 : ContinuousAt (tanP p) 0 :=
    (continuousOn_tanP hp1).continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hhalf⟩)
  have hsec_at0 : ContinuousAt (fun t ↦ secP p t ^ p) 0 := by
    have hsc : ContinuousAt (secP p) 0 := by
      have hfun : (fun t ↦ 1 / Real.cosP p t) = secP p := funext fun t ↦ (secP_def p t).symm
      rw [← hfun]
      exact continuousAt_const.div (Real.continuous_cosP hp1).continuousAt
        (by rw [Real.cosP_zero hp1]; exact one_ne_zero)
    exact hsc.rpow_const (Or.inr hp0.le)
  have hlim_inner : Tendsto (fun x ↦ h₃ x / h₄ x) (𝓝[>] 0) (𝓝 (divTanPUpperConst p)) := by
    refine HasDerivAt.lhopital_zero_right_on_Ioo hhalf
      (fun x hx ↦ hasDerivAt_tanP_sub_mul_secP_rpow hp1 hx)
      (fun x hx ↦ hasDerivAt_mul_rpow_mul_tanP hp1 hx)
      (fun x hx ↦ ?_) ?_ ?_ ?_
    · have htx : 0 < tanP p x := tanP_pos_of_mem_Ioo hp1 hx
      have hsx : 0 < secP p x := secP_pos_of_mem_Ioo hp1 ⟨by linarith [hx.1, hx.2], hx.2⟩
      exact ne_of_gt (mul_pos hp0 (add_pos
        (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos hsx _))
        (mul_pos (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 _)) htx)))
    · have hc : ContinuousAt h₃ 0 := htan_at0.sub (continuousAt_id.mul hsec_at0)
      simpa [h₃, tanP_zero hp1] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · have hc : ContinuousAt h₄ 0 :=
        (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hp0.le))).mul htan_at0
      simpa [h₄, tanP_zero hp1] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · have ht1 : Tendsto (fun x ↦ (x / tanP p x) ^ (p - 1)) (𝓝[>] 0) (𝓝 1) := by
        simpa only [Real.one_rpow] using
          (tendsto_div_tanP_nhdsGT_zero hp1).rpow_const (Or.inl one_ne_zero)
      have ht2 : Tendsto (fun x ↦ (x / tanP p x) ^ (p - 2)) (𝓝[>] 0) (𝓝 1) := by
        simpa only [Real.one_rpow] using
          (tendsto_div_tanP_nhdsGT_zero hp1).rpow_const (Or.inl one_ne_zero)
      have hcos : Tendsto (fun x ↦ Real.cosP p x ^ p) (𝓝[>] 0) (𝓝 1) := by
        have hc : ContinuousAt (fun x ↦ Real.cosP p x ^ p) 0 :=
          (Real.continuous_cosP hp1).continuousAt.rpow_const (Or.inr hp0.le)
        simpa [Real.cosP_zero hp1] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hden : Tendsto
          (fun x ↦ (x / tanP p x) ^ (p - 1) +
            p * (x / tanP p x) ^ (p - 2) * Real.cosP p x ^ p)
          (𝓝[>] 0) (𝓝 (p + 1)) := by
        have h := ht1.add ((ht2.const_mul p).mul hcos)
        rwa [show (1 : ℝ) + p * 1 * 1 = p + 1 by ring] at h
      have hrat : Tendsto
          (fun x ↦ -(1 / ((x / tanP p x) ^ (p - 1) +
            p * (x / tanP p x) ^ (p - 2) * Real.cosP p x ^ p)))
          (𝓝[>] 0) (𝓝 (divTanPUpperConst p)) := by
        rw [divTanPUpperConst_def]
        exact (tendsto_const_nhds.div hden (by positivity)).neg
      refine hrat.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hhalf] with x hx
      exact (div_tanP_second_deriv_ratio_eq hp1 hx).symm
  refine HasDerivAt.lhopital_zero_right_on_Ioo hhalf
    (fun x hx ↦ hasDerivAt_log_div_tanP hp1 hx)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl hx.1.ne'))
    (fun x hx ↦ (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 _)).ne')
    ?_ ?_ ?_
  · have hlog := (tendsto_div_tanP_nhdsGT_zero hp1).log one_ne_zero
    rwa [Real.log_one] at hlog
  · have hc : Continuous (fun x : ℝ ↦ x ^ p) := continuous_id.rpow_const fun _ ↦ Or.inr hp0.le
    simpa [Real.zero_rpow hp0.ne'] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · refine hlim_inner.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hhalf] with x hx
    have hpow : x ^ (p - 1) * x = x ^ p := by
      rw [← Real.rpow_add_one hx.1.ne', sub_add_cancel]
    rw [div_div]
    congr 1
    change p * x ^ p * tanP p x = x * tanP p x * (p * x ^ (p - 1))
    linear_combination -p * tanP p x * hpow

/-- Left-hand limit
$\lim_{x \to b^-} \frac{\ln(x / \tan_p x)}{x^p} = \frac{\ln(b / \tan_p b)}{b^p}$ for $p > 1$ and
$0 < b < \pi_p / 2$. -/
theorem tendsto_log_div_tanP_nhdsLT {p b : ℝ} (hp : 1 < p) (hb₀ : 0 < b)
    (hb : b < Real.piP p / 2) :
    Tendsto (fun x ↦ Real.log (x / tanP p x) / x ^ p) (𝓝[<] b)
      (𝓝 (divTanPLowerConst p b)) := by
  have hb_mem : b ∈ Set.Ioo 0 (Real.piP p / 2) := ⟨hb₀, hb⟩
  have htan_at : ContinuousAt (tanP p) b :=
    (continuousOn_tanP hp).continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith [hb₀, hb], hb⟩)
  have hcont : ContinuousAt (fun x ↦ Real.log (x / tanP p x) / x ^ p) b :=
    ((continuousAt_id.div htan_at (tanP_pos_of_mem_Ioo hp hb_mem).ne').log
      (div_tanP_pos hp hb_mem).ne').div
      (continuousAt_id.rpow_const (Or.inl hb₀.ne')) (Real.rpow_pos_of_pos hb₀ p).ne'
  rw [divTanPLowerConst_def]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Sharp exponential bounds and best-possible-constant optimality for $\frac{x}{\tan_p x}$ on
$(0, b)$ when $p \ge 2$ and $0 < b < \pi_p / 2$. -/
theorem div_tanP_best_exp_bounds {p b : ℝ} (hp : 2 ≤ p) (hb₀ : 0 < b)
    (hb : b < Real.piP p / 2) :
    (∀ x ∈ Set.Ioo 0 b,
        Real.exp (divTanPLowerConst p b * x ^ p) < x / tanP p x ∧
          x / tanP p x < Real.exp (divTanPUpperConst p * x ^ p)) ∧
      IsGreatest {c : ℝ | ∀ x ∈ Set.Ioo 0 b,
        Real.exp (c * x ^ p) < x / tanP p x} (divTanPLowerConst p b) ∧
      IsLeast {c : ℝ | ∀ x ∈ Set.Ioo 0 b,
        x / tanP p x < Real.exp (c * x ^ p)} (divTanPUpperConst p) ∧
      IsGreatest {c : ℝ | ∀ x ∈ Set.Ioo 0 b,
        Real.exp (c * x ^ p) ≤ x / tanP p x} (divTanPLowerConst p b) ∧
      IsLeast {c : ℝ | ∀ x ∈ Set.Ioo 0 b,
        x / tanP p x ≤ Real.exp (c * x ^ p)} (divTanPUpperConst p) := by
  have hp1 : 1 < p := by linarith
  exact exp_bounds_and_best_of_strictAntiOn_log_div hb₀
    (fun _ hx ↦ div_tanP_pos hp1 ⟨hx.1, hx.2.trans hb⟩)
    (strictAntiOn_log_div_tanP hp hb)
    (tendsto_log_div_tanP_nhdsGT_zero hp)
    (tendsto_log_div_tanP_nhdsLT hp1 hb₀ hb)

/-- Pointwise strict exponential bounds
$e^{\alpha_2 x^p} < \frac{x}{\tan_p x} < e^{\beta_2 x^p}$ for $p \ge 2$, $b < \pi_p / 2$, and
$x \in (0, b)$. -/
theorem div_tanP_exp_bounds {p b x : ℝ} (hp : 2 ≤ p) (hb : b < Real.piP p / 2)
    (hx : x ∈ Set.Ioo 0 b) :
    Real.exp (divTanPLowerConst p b * x ^ p) < x / tanP p x ∧
      x / tanP p x < Real.exp (divTanPUpperConst p * x ^ p) :=
  (div_tanP_best_exp_bounds hp (hx.1.trans hx.2) hb).1 x hx

/-! ### Classical `p = 2` trigonometric specializations -/

/-- Classical exponential bounds for $\frac{\sin x}{x}$ on $(0, \pi / 2)$:
$e^{\frac{4 \ln(2 / \pi)}{\pi^2} x^2} < \frac{\sin x}{x} < e^{-x^2 / 6}$. -/
theorem sin_div_self_exp_bounds {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.exp ((4 * Real.log (2 / Real.pi) / Real.pi ^ 2) * x ^ 2) < Real.sin x / x ∧
      Real.sin x / x < Real.exp (-(x ^ 2 / 6)) := by
  have hx' : x ∈ Set.Ioo 0 (Real.piP 2 / 2) := by simpa only [Real.piP_two] using hx
  have h := sinP_div_self_exp_bounds (le_refl 2) hx'
  rw [sinPLowerConst_def, sinPUpperConst_def, Real.piP_two, Real.sinP_two] at h
  repeat rw [Real.rpow_two] at h
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num,
    show -(1 / ((2 : ℝ) * (2 + 1))) * x ^ 2 = -(x ^ 2 / 6) by ring] at h
  exact h

/-- Classical exponential bounds for $\cos x$ on $(0, a)$ ($a < \pi / 2$):
$e^{\frac{\ln(\cos a)}{a^2} x^2} < \cos x < e^{-x^2 / 2}$. -/
theorem cos_exp_bounds {a x : ℝ} (ha : a < Real.pi / 2) (hx : x ∈ Set.Ioo 0 a) :
    Real.exp ((Real.log (Real.cos a) / a ^ 2) * x ^ 2) < Real.cos x ∧
      Real.cos x < Real.exp (-(x ^ 2 / 2)) := by
  have ha' : a < Real.piP 2 / 2 := by simpa only [Real.piP_two] using ha
  have h := cosP_exp_bounds one_lt_two ha' hx
  rw [cosPLowerConst_def, cosPUpperConst_def, Real.cosP_two, Real.cosP_two] at h
  repeat rw [Real.rpow_two] at h
  rw [show -(1 / (2 : ℝ)) * x ^ 2 = -(x ^ 2 / 2) by ring] at h
  exact h

/-- Classical exponential bounds for $\frac{x}{\tan x}$ on $(0, b)$ ($b < \pi / 2$):
$e^{\frac{\ln(b / \tan b)}{b^2} x^2} < \frac{x}{\tan x} < e^{-x^2 / 3}$. -/
theorem div_tan_exp_bounds {b x : ℝ} (hb : b < Real.pi / 2) (hx : x ∈ Set.Ioo 0 b) :
    Real.exp ((Real.log (b / Real.tan b) / b ^ 2) * x ^ 2) < x / Real.tan x ∧
      x / Real.tan x < Real.exp (-(x ^ 2 / 3)) := by
  have hb' : b < Real.piP 2 / 2 := by simpa only [Real.piP_two] using hb
  have h := div_tanP_exp_bounds (le_refl 2) hb' hx
  rw [divTanPLowerConst_def, divTanPUpperConst_def, tanP_two, tanP_two] at h
  repeat rw [Real.rpow_two] at h
  rw [show -(1 / ((2 : ℝ) + 1)) * x ^ 2 = -(x ^ 2 / 3) by ring] at h
  exact h

end Papers.arxiv_2403_09649

end
