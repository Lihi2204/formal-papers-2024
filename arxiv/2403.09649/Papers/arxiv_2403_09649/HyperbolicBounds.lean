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

/-!
# Exponential Bounds for Generalized Hyperbolic Functions

This module formalizes the sharp classical exponential bounds for the one-parameter
$p$-generalized hyperbolic functions $x / \sinh_p x$, $\cosh_p x$, and $\tanh_p x / x$, together
with their classical $p = 2$ specializations, from Section 3 of Yogesh J. Bagul and Bharti O.
Fande, *Classical exponential bounds for $p$-generalized circular and hyperbolic functions*
(`arXiv:2403.09649v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_09649.divSinhPLowerConst`,
  `Papers.arxiv_2403_09649.divSinhPUpperConst`,
  `Papers.arxiv_2403_09649.strictMonoOn_log_div_sinhP`,
  `Papers.arxiv_2403_09649.div_sinhP_exp_bounds`,
  `Papers.arxiv_2403_09649.div_sinhP_best_exp_bounds`: strict monotonicity of
  $x \mapsto \ln(x / \sinh_p x) / x^p$ on $(0, c)$ for $p \ge 2$ and $c > 0$, endpoint limits, and
  sharp exponential bounds with best-possible-constant optimality.
* `Papers.arxiv_2403_09649.coshPLowerConst`,
  `Papers.arxiv_2403_09649.coshPUpperConst`,
  `Papers.arxiv_2403_09649.strictAntiOn_log_coshP`,
  `Papers.arxiv_2403_09649.coshP_exp_bounds`,
  `Papers.arxiv_2403_09649.coshP_best_exp_bounds`,
  `Papers.arxiv_2403_09649.coshP_one_exp_bounds_eq`,
  `Papers.arxiv_2403_09649.coshP_exp_bounds_counterexample_p_eq_one`,
  `Papers.arxiv_2403_09649.coshP_exp_bounds_le`: strict antitonicity of
  $x \mapsto \ln(\cosh_p x) / x^p$ on $(0, d)$ for $p > 1$ and $d > 0$, sharp strict exponential
  bounds for $p > 1$, exact identity at $p = 1$, and sharp non-strict bounds for $p \ge 1$.
* `Papers.arxiv_2403_09649.tanhPDivSelfLowerConst`,
  `Papers.arxiv_2403_09649.tanhPDivSelfUpperConst`,
  `Papers.arxiv_2403_09649.strictMonoOn_log_tanhP_div_self`,
  `Papers.arxiv_2403_09649.tanhP_div_self_exp_bounds`,
  `Papers.arxiv_2403_09649.tanhP_div_self_best_exp_bounds`: strict monotonicity of
  $x \mapsto \ln((\tanh_p x) / x) / x^p$ on $(0, m)$ for $p \ge 2$ and $m > 0$, endpoint limits,
  and sharp exponential bounds with best-possible-constant optimality.
* `Papers.arxiv_2403_09649.div_sinh_exp_bounds`,
  `Papers.arxiv_2403_09649.cosh_exp_bounds`,
  `Papers.arxiv_2403_09649.tanh_div_self_exp_bounds`: classical $p = 2$ exponential bounds for
  $x / \sinh x$, $\cosh x$, and $\tanh x / x$.

## Source correspondence

* Theorem 3.4 (`\label{thm3.4}`, lines 234–251): `divSinhPLowerConst`,
  `divSinhPLowerConst_def`, `divSinhPUpperConst`, `divSinhPUpperConst_def`,
  `strictMonoOn_log_div_sinhP`, `tendsto_log_div_sinhP_nhdsGT_zero`,
  `tendsto_log_div_sinhP_nhdsLT`, `div_sinhP_exp_bounds`, `div_sinhP_best_exp_bounds`.
* Theorem 3.5 (`\label{thm3.5}`, lines 253–269): `coshPLowerConst`,
  `coshPLowerConst_def`, `coshPUpperConst`, `coshPUpperConst_def`, `strictAntiOn_log_coshP`,
  `tendsto_log_coshP_nhdsGT_zero`, `tendsto_log_coshP_nhdsLT`, `coshP_exp_bounds`,
  `coshP_best_exp_bounds`, `coshP_one_exp_bounds_eq`,
  `coshP_exp_bounds_counterexample_p_eq_one`, `coshP_exp_bounds_le`.
* Theorem 3.6 (`\label{thm3.6}`, lines 270–289): `tanhPDivSelfLowerConst`,
  `tanhPDivSelfLowerConst_def`, `tanhPDivSelfUpperConst`, `tanhPDivSelfUpperConst_def`,
  `strictMonoOn_log_tanhP_div_self`, `tendsto_log_tanhP_div_self_nhdsGT_zero`,
  `tendsto_log_tanhP_div_self_nhdsLT`, `tanhP_div_self_exp_bounds`,
  `tanhP_div_self_best_exp_bounds`.
* Equations (3.11), (3.12), (3.13) (`\label{eqn3.11}`–`\label{eqn3.13}`, lines 299–311):
  `div_sinh_exp_bounds`, `cosh_exp_bounds`, `tanh_div_self_exp_bounds`.

## Formalization Notes

* Theorem 3.5 (`\label{thm3.5}`, lines 253–269 of `arXiv:2403.09649v1`) states the strict double
  inequality $e^{\lambda_1 x^p} < \cosh_p x < e^{\eta_1 x^p}$ on $(0, d)$ ($d > 0$) for $p \ge 1$.
  At the boundary value $p = 1$, $\cosh_1 x = e^x$ for all $x \ge 0$ (`coshP_one_of_nonneg`), so
  $\lambda_1 = \ln(\cosh_1 d) / d = 1 = \eta_1$ and both exponential bounds coincide identically
  with $\cosh_1 x$ on $(0, d)$ (`coshP_one_exp_bounds_eq`,
  `coshP_exp_bounds_counterexample_p_eq_one`); in the proof (line 266), the derivative ratio
  $\frac{1}{p}(\tanh_p x / x)^{p-1}$ reduces at $p = 1$ to the constant $1$ rather than a strictly
  decreasing function. The strict inequality and best-constant optimality hold for all $p > 1$
  (`coshP_exp_bounds`, `coshP_best_exp_bounds`), while the corresponding non-strict inequality holds
  for all $p \ge 1$ (`coshP_exp_bounds_le`).
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2403_09649

/-! ### Private l'Hôpital and calculus helpers on `[0, b]` -/

/-- Continuous extension of a function `f` on `(0, b]` with right limit `0` at `0⁺` to `[0, b]` by
setting the value at `0` to `0`, packaged for `Real.strictMonoOn_div_of_deriv_div`. -/
private lemma strictMonoOn_div_of_hasDerivAt_zero_right {f f' g g' : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b)
    (hfc : ContinuousOn f (Set.Ioc 0 b)) (hgc : ContinuousOn g (Set.Icc 0 b))
    (hfd : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Set.Ioo 0 b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.Ioo 0 b, g' x ≠ 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 0)) (hg0 : g 0 = 0)
    (hmono : StrictMonoOn (fun x ↦ f' x / g' x) (Set.Ioo 0 b)) :
    StrictMonoOn (fun x ↦ f x / g x) (Set.Ioo 0 b) := by
  let f₀ : ℝ → ℝ := fun x ↦ if x = 0 then 0 else f x
  have hf₀_zero : f₀ 0 = 0 := by simp [f₀]
  have hf₀_eq : ∀ {x : ℝ}, x ≠ 0 → f₀ x = f x := fun hx ↦ by simp [f₀, hx]
  have hf₀c : ContinuousOn f₀ (Set.Icc 0 b) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · have hicc : Set.Icc 0 b = insert (0 : ℝ) (Set.Ioc 0 b) := by
        rw [Set.insert_eq, Set.union_comm, Set.Ioc_union_left hb.le]
      rw [ContinuousWithinAt, hf₀_zero, hicc, nhdsWithin_insert, nhdsWithin_Ioc_eq_nhdsGT hb,
        tendsto_sup]
      refine ⟨by simpa only [hf₀_zero] using tendsto_pure_nhds f₀ 0, ?_⟩
      refine hf0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (hf₀_eq ht.ne').symm
    · have hx_oc : x ∈ Set.Ioc 0 b := ⟨hx_pos, hx.2⟩
      have hnhds : 𝓝[Set.Ioc 0 b] x = 𝓝[Set.Icc 0 b] x := by
        have hinter : Set.Ioc 0 b = Set.Ioi 0 ∩ Set.Icc 0 b := by
          ext t
          exact ⟨fun ht ↦ ⟨ht.1, ht.1.le, ht.2⟩, fun ht ↦ ⟨ht.1, ht.2.2⟩⟩
        rw [hinter]
        exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx_pos))
      have hc_icc : ContinuousWithinAt f (Set.Icc 0 b) x := by
        simpa only [ContinuousWithinAt, hnhds] using hfc x hx_oc
      refine hc_icc.congr_of_eventuallyEq ?_ (hf₀_eq hx_pos.ne')
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx_pos)] with t (ht : 0 < t)
      exact hf₀_eq ht.ne'
  have hf₀_hd : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f₀ (f' x) x := by
    intro x hx
    refine (hfd x hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx.1] with t (ht : 0 < t)
    exact hf₀_eq ht.ne'
  have hmono₀ : StrictMonoOn (fun x ↦ f₀ x / g x) (Set.Ioo 0 b) := by
    refine PaperLib.Real.strictMonoOn_div_of_deriv_div hf₀c hgc
      (fun x hx ↦ (hf₀_hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hgd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hgd x hx).deriv]; exact hg' x hx)
      hf₀_zero hg0 ?_
    refine hmono.congr fun x hx ↦ ?_
    rw [(hf₀_hd x hx).deriv, (hgd x hx).deriv]
  exact hmono₀.congr fun x hx ↦ by dsimp only; rw [hf₀_eq hx.1.ne']

/-- Strictly decreasing counterpart of `strictMonoOn_div_of_hasDerivAt_zero_right` via
`Real.strictAntiOn_div_of_deriv_div` on `[0, b]`. -/
private lemma strictAntiOn_div_of_hasDerivAt_zero_right {f f' g g' : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b)
    (hfc : ContinuousOn f (Set.Ioc 0 b)) (hgc : ContinuousOn g (Set.Icc 0 b))
    (hfd : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f (f' x) x)
    (hgd : ∀ x ∈ Set.Ioo 0 b, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ Set.Ioo 0 b, g' x ≠ 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 0)) (hg0 : g 0 = 0)
    (hanti : StrictAntiOn (fun x ↦ f' x / g' x) (Set.Ioo 0 b)) :
    StrictAntiOn (fun x ↦ f x / g x) (Set.Ioo 0 b) := by
  have hmono : StrictMonoOn (fun x ↦ -f x / g x) (Set.Ioo 0 b) :=
    strictMonoOn_div_of_hasDerivAt_zero_right hb hfc.neg hgc
      (fun x hx ↦ (hfd x hx).neg) hgd hg' (by simpa using hf0.neg) hg0
      (fun u hu v hv huv ↦ by
        dsimp only
        rw [neg_div, neg_div]
        exact neg_lt_neg (hanti hu hv huv))
  intro x hx y hy hxy
  exact neg_lt_neg_iff.mp (by simpa only [neg_div] using hmono hx hy hxy)

/-- Right-hand limit at `0⁺` of a function continuous on `[0, b]` (`0 < b`) that vanishes at `0`. -/
private lemma tendsto_nhdsGT_zero_of_continuousOn_Icc {g : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hgc : ContinuousOn g (Set.Icc 0 b)) (hg0 : g 0 = 0) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  rw [← nhdsWithin_Ioo_eq_nhdsGT hb]
  simpa only [hg0] using ((hgc 0 (Set.left_mem_Icc.mpr hb.le)).mono Set.Ioo_subset_Icc_self).tendsto

/-! ### Exponential bounds for `x / sinh_p x` -/

/-- Best possible lower exponent constant $\lambda = -\frac{1}{p(p+1)}$ for $x / \sinh_p x$ on
$(0, c)$. -/
noncomputable def divSinhPLowerConst (p : ℝ) : ℝ := -(1 / (p * (p + 1)))

/-- Definitional unfolding of `divSinhPLowerConst`. -/
theorem divSinhPLowerConst_def (p : ℝ) : divSinhPLowerConst p = -(1 / (p * (p + 1))) := by
  rw [divSinhPLowerConst]

/-- Best possible upper exponent constant $\eta = \frac{\ln(c / \sinh_p c)}{c^p}$ for
$x / \sinh_p x$ on $(0, c)$. -/
noncomputable def divSinhPUpperConst (p c : ℝ) : ℝ := Real.log (c / sinhP p c) / c ^ p

/-- Definitional unfolding of `divSinhPUpperConst`. -/
theorem divSinhPUpperConst_def (p c : ℝ) :
    divSinhPUpperConst p c = Real.log (c / sinhP p c) / c ^ p := by
  rw [divSinhPUpperConst]

/-- Derivative of $x \mapsto \ln(x / \sinh_p x)$ on $(0, \infty)$ for $p > 0$. -/
private lemma hasDerivAt_log_div_sinhP {p x : ℝ} (hp0 : 0 < p) (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (t / sinhP p t))
      ((sinhP p x - x * coshP p x) / (x * sinhP p x)) x := by
  have hsx : 0 < sinhP p x := sinhP_pos_of_pos hp0 hx
  have hev : (fun t ↦ Real.log t - Real.log (sinhP p t)) =ᶠ[𝓝 x]
      fun t ↦ Real.log (t / sinhP p t) := by
    filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
    exact (Real.log_div ht.ne' (sinhP_pos_of_pos hp0 ht).ne').symm
  have hd := (Real.hasDerivAt_log hx.ne').sub ((hasDerivAt_sinhP hp0 x).log hsx.ne')
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  field_simp [hx.ne', hsx.ne']

/-- First derivative quotient identity for $\ln(x / \sinh_p x) / x^p$ on $(0, \infty)$. -/
private lemma div_sinhP_step1_ratio {p x : ℝ} (hx : 0 < x) :
    ((sinhP p x - x * coshP p x) / (x * sinhP p x)) / (p * x ^ (p - 1)) =
      (sinhP p x - x * coshP p x) / (p * x ^ p * sinhP p x) := by
  have hxp : x ^ (p - 1) * x = x ^ p := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  calc ((sinhP p x - x * coshP p x) / (x * sinhP p x)) / (p * x ^ (p - 1))
      = (sinhP p x - x * coshP p x) / (p * (x ^ (p - 1) * x) * sinhP p x) := by ring
    _ = (sinhP p x - x * coshP p x) / (p * x ^ p * sinhP p x) := by rw [hxp]

/-- Second derivative quotient identity for $\ln(x / \sinh_p x) / x^p$ on $(0, \infty)$. -/
private lemma div_sinhP_step2_ratio {p x : ℝ} (hp0 : 0 < p) (hx : 0 < x) :
    (-(x * coshP p x ^ (2 - p) * sinhP p x ^ (p - 1))) /
        (p * (x ^ p * coshP p x + p * x ^ (p - 1) * sinhP p x)) =
      -1 / (p * ((x / tanhP p x) ^ (p - 1) + p * (x / tanhP p x) ^ (p - 2))) := by
  have hsx : 0 < sinhP p x := sinhP_pos_of_pos hp0 hx
  have hcx : 0 < coshP p x := coshP_pos hp0 x
  have htx : 0 < x / tanhP p x := div_pos hx (tanhP_pos_of_pos hp0 hx)
  have hd₁ : 0 < p * (x ^ p * coshP p x + p * x ^ (p - 1) * sinhP p x) := by
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
    have hxp1 : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos hx (p - 1)
    positivity
  have hd₂ : 0 < p * ((x / tanhP p x) ^ (p - 1) + p * (x / tanhP p x) ^ (p - 2)) := by
    have ht1 : 0 < (x / tanhP p x) ^ (p - 1) := Real.rpow_pos_of_pos htx (p - 1)
    have ht2 : 0 < (x / tanhP p x) ^ (p - 2) := Real.rpow_pos_of_pos htx (p - 2)
    positivity
  have hqt : x / tanhP p x = x * coshP p x / sinhP p x := by
    rw [tanhP_def, div_div_eq_mul_div]
  have hterm₁ : (x / tanhP p x) ^ (p - 1) *
      (x * coshP p x ^ (2 - p) * sinhP p x ^ (p - 1)) = x ^ p * coshP p x := by
    rw [hqt, Real.div_rpow (mul_pos hx hcx).le hsx.le, Real.mul_rpow hx.le hcx.le]
    have hs_ne : sinhP p x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hsx (p - 1)).ne'
    have hmul_x : x ^ (p - 1) * x = x ^ p := by
      rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    have hmul_c : coshP p x ^ (p - 1) * coshP p x ^ (2 - p) = coshP p x := by
      rw [← Real.rpow_add hcx, show p - 1 + (2 - p) = 1 by ring, Real.rpow_one]
    calc (x ^ (p - 1) * coshP p x ^ (p - 1) / sinhP p x ^ (p - 1)) *
            (x * coshP p x ^ (2 - p) * sinhP p x ^ (p - 1))
        = (x ^ (p - 1) * x) * (coshP p x ^ (p - 1) * coshP p x ^ (2 - p)) *
            (sinhP p x ^ (p - 1) / sinhP p x ^ (p - 1)) := by ring
      _ = x ^ p * coshP p x := by rw [hmul_x, hmul_c, div_self hs_ne, mul_one]
  have hterm₂ : (x / tanhP p x) ^ (p - 2) *
      (x * coshP p x ^ (2 - p) * sinhP p x ^ (p - 1)) = x ^ (p - 1) * sinhP p x := by
    rw [hqt, Real.div_rpow (mul_pos hx hcx).le hsx.le, Real.mul_rpow hx.le hcx.le]
    have hmul_x : x ^ (p - 2) * x = x ^ (p - 1) := by
      rw [← Real.rpow_add_one hx.ne']
      congr 1; ring
    have hmul_c : coshP p x ^ (p - 2) * coshP p x ^ (2 - p) = 1 := by
      rw [← Real.rpow_add hcx, show p - 2 + (2 - p) = 0 by ring, Real.rpow_zero]
    have hdiv_s : sinhP p x ^ (p - 1) / sinhP p x ^ (p - 2) = sinhP p x := by
      rw [← Real.rpow_sub hsx, show p - 1 - (p - 2) = 1 by ring, Real.rpow_one]
    calc (x ^ (p - 2) * coshP p x ^ (p - 2) / sinhP p x ^ (p - 2)) *
            (x * coshP p x ^ (2 - p) * sinhP p x ^ (p - 1))
        = (x ^ (p - 2) * x) * (coshP p x ^ (p - 2) * coshP p x ^ (2 - p)) *
            (sinhP p x ^ (p - 1) / sinhP p x ^ (p - 2)) := by ring
      _ = x ^ (p - 1) * sinhP p x := by rw [hmul_x, hmul_c, hdiv_s, mul_one]
  rw [div_eq_div_iff hd₁.ne' hd₂.ne']
  calc -(x * coshP p x ^ (2 - p) * sinhP p x ^ (p - 1)) *
          (p * ((x / tanhP p x) ^ (p - 1) + p * (x / tanhP p x) ^ (p - 2)))
      = -p * ((x / tanhP p x) ^ (p - 1) * (x * coshP p x ^ (2 - p) * sinhP p x ^ (p - 1)) +
          p * ((x / tanhP p x) ^ (p - 2) * (x * coshP p x ^ (2 - p) * sinhP p x ^ (p - 1)))) := by
        ring
    _ = -1 * (p * (x ^ p * coshP p x + p * x ^ (p - 1) * sinhP p x)) := by
        rw [hterm₁, hterm₂]; ring

/-- Common derivatives for the inner quotient $(\sinh_p x - x \cosh_p x) / (p x^p \sinh_p x)$ on
$(0, \infty)$ for $p > 1$. -/
private lemma hasDerivAt_div_sinhP_inner {p x : ℝ} (hp1 : 1 < p) (hx : 0 < x) :
    HasDerivAt (fun t ↦ sinhP p t - t * coshP p t)
        (-(x * coshP p x ^ (2 - p) * sinhP p x ^ (p - 1))) x ∧
      HasDerivAt (fun t ↦ p * t ^ p * sinhP p t)
        (p * (x ^ p * coshP p x + p * x ^ (p - 1) * sinhP p x)) x ∧
      0 < p * (x ^ p * coshP p x + p * x ^ (p - 1) * sinhP p x) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hd₃ : HasDerivAt (fun t ↦ sinhP p t - t * coshP p t)
      (-(x * coshP p x ^ (2 - p) * sinhP p x ^ (p - 1))) x := by
    have hm := (hasDerivAt_id' x).mul (hasDerivAt_coshP_of_nonneg hp1 hx.le)
    refine ((hasDerivAt_sinhP hp0 x).sub hm).congr_deriv ?_
    ring
  have hd₄ : HasDerivAt (fun t ↦ p * t ^ p * sinhP p t)
      (p * (x ^ p * coshP p x + p * x ^ (p - 1) * sinhP p x)) x := by
    have hp_pow := (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')).const_mul p
    refine (hp_pow.mul (hasDerivAt_sinhP hp0 x)).congr_deriv ?_
    ring
  have hd₄_pos : 0 < p * (x ^ p * coshP p x + p * x ^ (p - 1) * sinhP p x) := by
    have hsx : 0 < sinhP p x := sinhP_pos_of_pos hp0 hx
    have hcx : 0 < coshP p x := coshP_pos hp0 x
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
    have hxp1 : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos hx (p - 1)
    positivity
  exact ⟨hd₃, hd₄, hd₄_pos⟩

/-- For $p \ge 2$ and $c > 0$, the function $x \mapsto \frac{\ln(x / \sinh_p x)}{x^p}$ is strictly
increasing on $(0, c)$. -/
theorem strictMonoOn_log_div_sinhP {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) :
    StrictMonoOn (fun x ↦ Real.log (x / sinhP p x) / x ^ p) (Set.Ioo 0 c) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let F₁ : ℝ → ℝ := fun x ↦ Real.log (x / sinhP p x)
  let F₂ : ℝ → ℝ := fun x ↦ x ^ p
  let F₃ : ℝ → ℝ := fun x ↦ sinhP p x - x * coshP p x
  let F₄ : ℝ → ℝ := fun x ↦ p * x ^ p * sinhP p x
  have hF₁_lim : Tendsto F₁ (𝓝[>] 0) (𝓝 0) := by
    simpa only [F₁, Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_div_sinhP_nhdsGT_zero hp0)
  have hF₁_cont : ContinuousOn F₁ (Set.Ioc 0 c) := by
    have hq : ContinuousOn (fun x ↦ x / sinhP p x) (Set.Ioc 0 c) :=
      continuousOn_id.div (continuous_sinhP hp0).continuousOn fun x hx ↦
        (sinhP_pos_of_pos hp0 hx.1).ne'
    exact hq.log fun x hx ↦ (div_pos hx.1 (sinhP_pos_of_pos hp0 hx.1)).ne'
  have hF₂_cont : ContinuousOn F₂ (Set.Icc 0 c) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le
  have hF₃_cont : Continuous F₃ :=
    (continuous_sinhP hp0).sub (continuous_id.mul (continuous_coshP hp0))
  have hF₄_cont : ContinuousOn F₄ (Set.Icc 0 c) :=
    (continuousOn_const.mul hF₂_cont).mul (continuous_sinhP hp0).continuousOn
  have hF₃_zero : F₃ 0 = 0 := by simp [F₃, sinhP_zero hp0]
  have hF₄_zero : F₄ 0 = 0 := by simp [F₄, Real.zero_rpow hp0.ne', sinhP_zero hp0]
  have hF₃_lim : Tendsto F₃ (𝓝[>] 0) (𝓝 0) := by
    simpa only [hF₃_zero] using
      (hF₃_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hmono₂ : StrictMonoOn
      (fun x ↦ (-(x * coshP p x ^ (2 - p) * sinhP p x ^ (p - 1))) /
        (p * (x ^ p * coshP p x + p * x ^ (p - 1) * sinhP p x)))
      (Set.Ioo 0 c) := by
    intro u hu v hv huv
    dsimp only
    rw [div_sinhP_step2_ratio hp0 hu.1, div_sinhP_step2_ratio hp0 hv.1]
    have htu_pos : 0 < u / tanhP p u := div_pos hu.1 (tanhP_pos_of_pos hp0 hu.1)
    have ht_lt : u / tanhP p u < v / tanhP p v := strictMonoOn_div_tanhP hp1 hu.1 hv.1 huv
    have hlt1 : (u / tanhP p u) ^ (p - 1) < (v / tanhP p v) ^ (p - 1) :=
      Real.rpow_lt_rpow htu_pos.le ht_lt (sub_pos.mpr hp1)
    have hle2 : p * (u / tanhP p u) ^ (p - 2) ≤ p * (v / tanhP p v) ^ (p - 2) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow htu_pos.le ht_lt.le (sub_nonneg.mpr hp)) hp0.le
    have hden_pos : 0 < p * ((u / tanhP p u) ^ (p - 1) + p * (u / tanhP p u) ^ (p - 2)) := by
      have h1 : 0 < (u / tanhP p u) ^ (p - 1) := Real.rpow_pos_of_pos htu_pos (p - 1)
      have h2 : 0 < (u / tanhP p u) ^ (p - 2) := Real.rpow_pos_of_pos htu_pos (p - 2)
      positivity
    have hden_lt : p * ((u / tanhP p u) ^ (p - 1) + p * (u / tanhP p u) ^ (p - 2)) <
        p * ((v / tanhP p v) ^ (p - 1) + p * (v / tanhP p v) ^ (p - 2)) :=
      mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hlt1 hle2) hp0
    simpa only [neg_div] using neg_lt_neg (one_div_lt_one_div_of_lt hden_pos hden_lt)
  have hmono₁ : StrictMonoOn (fun x ↦ F₃ x / F₄ x) (Set.Ioo 0 c) :=
    strictMonoOn_div_of_hasDerivAt_zero_right hc
      hF₃_cont.continuousOn hF₄_cont
      (fun x hx ↦ (hasDerivAt_div_sinhP_inner hp1 hx.1).1)
      (fun x hx ↦ (hasDerivAt_div_sinhP_inner hp1 hx.1).2.1)
      (fun x hx ↦ (hasDerivAt_div_sinhP_inner hp1 hx.1).2.2.ne')
      hF₃_lim hF₄_zero hmono₂
  refine strictMonoOn_div_of_hasDerivAt_zero_right hc hF₁_cont hF₂_cont
    (fun x hx ↦ hasDerivAt_log_div_sinhP hp0 hx.1)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl hx.1.ne'))
    (fun x hx ↦ (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 (p - 1))).ne')
    hF₁_lim (Real.zero_rpow hp0.ne') ?_
  refine hmono₁.congr fun x hx ↦ ?_
  exact (div_sinhP_step1_ratio hx.1).symm

/-- Right-hand limit $\lim_{x \to 0^+} \frac{\ln(x / \sinh_p x)}{x^p} = -\frac{1}{p(p+1)}$ for
$p > 1$. -/
theorem tendsto_log_div_sinhP_nhdsGT_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (fun x ↦ Real.log (x / sinhP p x) / x ^ p) (𝓝[>] 0)
      (𝓝 (divSinhPLowerConst p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  let F₃ : ℝ → ℝ := fun x ↦ sinhP p x - x * coshP p x
  let F₄ : ℝ → ℝ := fun x ↦ p * x ^ p * sinhP p x
  have hF₁_lim : Tendsto (fun x ↦ Real.log (x / sinhP p x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_div_sinhP_nhdsGT_zero hp0)
  have hF₂_cont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le
  have hF₂_lim : Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsGT_zero_of_continuousOn_Icc h1 hF₂_cont (Real.zero_rpow hp0.ne')
  have hF₃_cont : Continuous F₃ :=
    (continuous_sinhP hp0).sub (continuous_id.mul (continuous_coshP hp0))
  have hF₃_zero : F₃ 0 = 0 := by simp [F₃, sinhP_zero hp0]
  have hF₃_lim : Tendsto F₃ (𝓝[>] 0) (𝓝 0) := by
    simpa only [hF₃_zero] using
      (hF₃_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hF₄_cont : ContinuousOn F₄ (Set.Icc 0 1) :=
    (continuousOn_const.mul hF₂_cont).mul (continuous_sinhP hp0).continuousOn
  have hF₄_lim : Tendsto F₄ (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsGT_zero_of_continuousOn_Icc h1 hF₄_cont
      (by simp [F₄, Real.zero_rpow hp0.ne', sinhP_zero hp0])
  have ht_lim : Tendsto (fun x ↦ x / tanhP p x) (𝓝[>] 0) (𝓝 1) :=
    tendsto_div_tanhP_nhdsGT_zero hp0
  have hstep2_lim : Tendsto
      (fun x ↦ (-(x * coshP p x ^ (2 - p) * sinhP p x ^ (p - 1))) /
        (p * (x ^ p * coshP p x + p * x ^ (p - 1) * sinhP p x)))
      (𝓝[>] 0) (𝓝 (divSinhPLowerConst p)) := by
    have hden_lim : Tendsto
        (fun x ↦ p * ((x / tanhP p x) ^ (p - 1) + p * (x / tanhP p x) ^ (p - 2)))
        (𝓝[>] 0) (𝓝 (p * (p + 1))) := by
      have hr1 := (ht_lim.rpow_const (Or.inl one_ne_zero) (p := p - 1))
      have hr2 := (ht_lim.rpow_const (Or.inl one_ne_zero) (p := p - 2))
      simpa only [Real.one_rpow, mul_one, add_comm 1 p] using
        (tendsto_const_nhds (x := p)).mul (hr1.add ((tendsto_const_nhds (x := p)).mul hr2))
    have hlim : Tendsto
        (fun x ↦ -1 / (p * ((x / tanhP p x) ^ (p - 1) + p * (x / tanhP p x) ^ (p - 2))))
        (𝓝[>] 0) (𝓝 (divSinhPLowerConst p)) := by
      rw [divSinhPLowerConst_def, neg_div' (p * (p + 1)) 1]
      exact tendsto_const_nhds.div hden_lim (by positivity)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (div_sinhP_step2_ratio hp0 hx).symm
  have hstep1_lim : Tendsto (fun x ↦ F₃ x / F₄ x) (𝓝[>] 0) (𝓝 (divSinhPLowerConst p)) :=
    HasDerivAt.lhopital_zero_right_on_Ioo h1
      (fun x hx ↦ (hasDerivAt_div_sinhP_inner hp hx.1).1)
      (fun x hx ↦ (hasDerivAt_div_sinhP_inner hp hx.1).2.1)
      (fun x hx ↦ (hasDerivAt_div_sinhP_inner hp hx.1).2.2.ne')
      hF₃_lim hF₄_lim hstep2_lim
  refine HasDerivAt.lhopital_zero_right_on_Ioo h1
    (fun x hx ↦ hasDerivAt_log_div_sinhP hp0 hx.1)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl hx.1.ne'))
    (fun x hx ↦ (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 (p - 1))).ne')
    hF₁_lim hF₂_lim ?_
  refine hstep1_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (div_sinhP_step1_ratio hx).symm

/-- Left-hand limit $\lim_{x \to c^-} \frac{\ln(x / \sinh_p x)}{x^p} =
\frac{\ln(c / \sinh_p c)}{c^p}$ for $p > 0$ and $c > 0$. -/
theorem tendsto_log_div_sinhP_nhdsLT {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    Tendsto (fun x ↦ Real.log (x / sinhP p x) / x ^ p) (𝓝[<] c)
      (𝓝 (divSinhPUpperConst p c)) := by
  have hsc : 0 < sinhP p c := sinhP_pos_of_pos hp hc
  have hcont : ContinuousAt (fun x ↦ Real.log (x / sinhP p x) / x ^ p) c := by
    refine ContinuousAt.div ?_ (continuousAt_id.rpow_const (Or.inl hc.ne'))
      (Real.rpow_pos_of_pos hc p).ne'
    exact (continuousAt_id.div (continuous_sinhP hp).continuousAt hsc.ne').log
      (div_pos hc hsc).ne'
  rw [divSinhPUpperConst_def]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Sharp exponential bounds and best-possible-constant optimality for $x / \sinh_p x$ on $(0, c)$
when $p \ge 2$ and $c > 0$. -/
theorem div_sinhP_best_exp_bounds {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) :
    (∀ x ∈ Set.Ioo 0 c,
        Real.exp (divSinhPLowerConst p * x ^ p) < x / sinhP p x ∧
          x / sinhP p x < Real.exp (divSinhPUpperConst p c * x ^ p)) ∧
      IsGreatest {k : ℝ | ∀ x ∈ Set.Ioo 0 c, Real.exp (k * x ^ p) < x / sinhP p x}
        (divSinhPLowerConst p) ∧
      IsLeast {k : ℝ | ∀ x ∈ Set.Ioo 0 c, x / sinhP p x < Real.exp (k * x ^ p)}
        (divSinhPUpperConst p c) ∧
      IsGreatest {k : ℝ | ∀ x ∈ Set.Ioo 0 c, Real.exp (k * x ^ p) ≤ x / sinhP p x}
        (divSinhPLowerConst p) ∧
      IsLeast {k : ℝ | ∀ x ∈ Set.Ioo 0 c, x / sinhP p x ≤ Real.exp (k * x ^ p)}
        (divSinhPUpperConst p c) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  exact exp_bounds_and_best_of_strictMonoOn_log_div hc
    (fun x hx ↦ div_pos hx.1 (sinhP_pos_of_pos hp0 hx.1))
    (strictMonoOn_log_div_sinhP hp hc)
    (tendsto_log_div_sinhP_nhdsGT_zero hp1)
    (tendsto_log_div_sinhP_nhdsLT hp0 hc)

/-- For $p \ge 2$, $c > 0$, and $x \in (0, c)$,
$\exp\left(-\frac{x^p}{p(p+1)}\right) < \frac{x}{\sinh_p x} <
\exp\left(\frac{\ln(c / \sinh_p c)}{c^p} x^p\right)$. -/
theorem div_sinhP_exp_bounds {p c x : ℝ} (hp : 2 ≤ p) (hc : 0 < c) (hx : x ∈ Set.Ioo 0 c) :
    Real.exp (divSinhPLowerConst p * x ^ p) < x / sinhP p x ∧
      x / sinhP p x < Real.exp (divSinhPUpperConst p c * x ^ p) :=
  (div_sinhP_best_exp_bounds hp hc).1 x hx

/-! ### Exponential bounds for `cosh_p x` and `p = 1` boundary analysis -/

/-- Best possible lower exponent constant $\lambda_1 = \frac{\ln(\cosh_p d)}{d^p}$ for $\cosh_p x$
on $(0, d)$. -/
noncomputable def coshPLowerConst (p d : ℝ) : ℝ := Real.log (coshP p d) / d ^ p

/-- Definitional unfolding of `coshPLowerConst`. -/
theorem coshPLowerConst_def (p d : ℝ) :
    coshPLowerConst p d = Real.log (coshP p d) / d ^ p := by
  rw [coshPLowerConst]

/-- Best possible upper exponent constant $\eta_1 = \frac{1}{p}$ for $\cosh_p x$ on $(0, d)$. -/
noncomputable def coshPUpperConst (p : ℝ) : ℝ := 1 / p

/-- Definitional unfolding of `coshPUpperConst`. -/
theorem coshPUpperConst_def (p : ℝ) : coshPUpperConst p = 1 / p := by
  rw [coshPUpperConst]

/-- Derivative quotient identity for $\ln(\cosh_p x) / x^p$ on $(0, \infty)$ for $p > 0$. -/
private lemma log_coshP_deriv_ratio {p x : ℝ} (hp0 : 0 < p) (hx : 0 < x) :
    (coshP p x ^ (2 - p) * sinhP p x ^ (p - 1) / coshP p x) / (p * x ^ (p - 1)) =
      1 / (p * (x / tanhP p x) ^ (p - 1)) := by
  have hsx : 0 < sinhP p x := sinhP_pos_of_pos hp0 hx
  have hcx : 0 < coshP p x := coshP_pos hp0 x
  have htx : 0 < x / tanhP p x := div_pos hx (tanhP_pos_of_pos hp0 hx)
  have hd₁ : 0 < p * x ^ (p - 1) := mul_pos hp0 (Real.rpow_pos_of_pos hx (p - 1))
  have hd₂ : 0 < p * (x / tanhP p x) ^ (p - 1) := mul_pos hp0 (Real.rpow_pos_of_pos htx (p - 1))
  have hqt : x / tanhP p x = x * coshP p x / sinhP p x := by
    rw [tanhP_def, div_div_eq_mul_div]
  rw [div_eq_div_iff hd₁.ne' hd₂.ne', one_mul, hqt,
    Real.div_rpow (mul_pos hx hcx).le hsx.le, Real.mul_rpow hx.le hcx.le]
  have hs_ne : sinhP p x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hsx (p - 1)).ne'
  have hmul_c : coshP p x ^ (2 - p) * coshP p x ^ (p - 1) = coshP p x := by
    rw [← Real.rpow_add hcx, show 2 - p + (p - 1) = 1 by ring, Real.rpow_one]
  calc (coshP p x ^ (2 - p) * sinhP p x ^ (p - 1) / coshP p x) *
          (p * (x ^ (p - 1) * coshP p x ^ (p - 1) / sinhP p x ^ (p - 1)))
      = p * x ^ (p - 1) * ((coshP p x ^ (2 - p) * coshP p x ^ (p - 1)) / coshP p x) *
          (sinhP p x ^ (p - 1) / sinhP p x ^ (p - 1)) := by ring
    _ = p * x ^ (p - 1) := by rw [hmul_c, div_self hcx.ne', div_self hs_ne, mul_one, mul_one]

/-- For $p > 1$ and $d > 0$, the function $x \mapsto \frac{\ln(\cosh_p x)}{x^p}$ is strictly
decreasing on $(0, d)$. -/
theorem strictAntiOn_log_coshP {p d : ℝ} (hp : 1 < p) (hd : 0 < d) :
    StrictAntiOn (fun x ↦ Real.log (coshP p x) / x ^ p) (Set.Ioo 0 d) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let G₁ : ℝ → ℝ := fun x ↦ Real.log (coshP p x)
  let G₂ : ℝ → ℝ := fun x ↦ x ^ p
  have hG₁_cont : Continuous G₁ :=
    (continuous_coshP hp0).log fun x ↦ (coshP_pos hp0 x).ne'
  have hG₁_zero : G₁ 0 = 0 := by simp [G₁, coshP_zero hp0]
  have hG₁_lim : Tendsto G₁ (𝓝[>] 0) (𝓝 0) := by
    simpa only [hG₁_zero] using
      (hG₁_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hG₂_cont : ContinuousOn G₂ (Set.Icc 0 d) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le
  refine strictAntiOn_div_of_hasDerivAt_zero_right hd
    hG₁_cont.continuousOn hG₂_cont
    (fun x hx ↦ (hasDerivAt_coshP_of_nonneg hp hx.1.le).log (coshP_pos hp0 x).ne')
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl hx.1.ne'))
    (fun x hx ↦ (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 (p - 1))).ne')
    hG₁_lim (Real.zero_rpow hp0.ne') ?_
  intro u hu v hv huv
  dsimp only
  rw [log_coshP_deriv_ratio hp0 hu.1, log_coshP_deriv_ratio hp0 hv.1]
  have htu_pos : 0 < u / tanhP p u := div_pos hu.1 (tanhP_pos_of_pos hp0 hu.1)
  have ht_lt : u / tanhP p u < v / tanhP p v := strictMonoOn_div_tanhP hp hu.1 hv.1 huv
  have hrpow_lt : (u / tanhP p u) ^ (p - 1) < (v / tanhP p v) ^ (p - 1) :=
    Real.rpow_lt_rpow htu_pos.le ht_lt (sub_pos.mpr hp)
  exact one_div_lt_one_div_of_lt
    (mul_pos hp0 (Real.rpow_pos_of_pos htu_pos (p - 1)))
    (mul_lt_mul_of_pos_left hrpow_lt hp0)

/-- Right-hand limit $\lim_{x \to 0^+} \frac{\ln(\cosh_p x)}{x^p} = \frac{1}{p}$ for $p > 1$. -/
theorem tendsto_log_coshP_nhdsGT_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (fun x ↦ Real.log (coshP p x) / x ^ p) (𝓝[>] 0) (𝓝 (coshPUpperConst p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  let G₁ : ℝ → ℝ := fun x ↦ Real.log (coshP p x)
  have hG₁_cont : Continuous G₁ :=
    (continuous_coshP hp0).log fun x ↦ (coshP_pos hp0 x).ne'
  have hG₁_zero : G₁ 0 = 0 := by simp [G₁, coshP_zero hp0]
  have hG₁_lim : Tendsto G₁ (𝓝[>] 0) (𝓝 0) := by
    simpa only [hG₁_zero] using
      (hG₁_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hG₂_cont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le
  have hG₂_lim : Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsGT_zero_of_continuousOn_Icc h1 hG₂_cont (Real.zero_rpow hp0.ne')
  have hratio_lim : Tendsto
      (fun x ↦ (coshP p x ^ (2 - p) * sinhP p x ^ (p - 1) / coshP p x) / (p * x ^ (p - 1)))
      (𝓝[>] 0) (𝓝 (coshPUpperConst p)) := by
    have ht : Tendsto (fun x ↦ (x / tanhP p x) ^ (p - 1)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [Real.one_rpow] using
        (tendsto_div_tanhP_nhdsGT_zero hp0).rpow_const (Or.inl one_ne_zero) (p := p - 1)
    have hden : Tendsto (fun x ↦ p * (x / tanhP p x) ^ (p - 1)) (𝓝[>] 0) (𝓝 p) := by
      simpa only [mul_one] using (tendsto_const_nhds (x := p)).mul ht
    have hlim : Tendsto (fun x ↦ 1 / (p * (x / tanhP p x) ^ (p - 1)))
        (𝓝[>] 0) (𝓝 (coshPUpperConst p)) := by
      rw [coshPUpperConst_def]
      exact tendsto_const_nhds.div hden hp0.ne'
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (log_coshP_deriv_ratio hp0 hx).symm
  exact HasDerivAt.lhopital_zero_right_on_Ioo h1
    (fun x hx ↦ (hasDerivAt_coshP_of_nonneg hp hx.1.le).log (coshP_pos hp0 x).ne')
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl hx.1.ne'))
    (fun x hx ↦ (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 (p - 1))).ne')
    hG₁_lim hG₂_lim hratio_lim

/-- Left-hand limit $\lim_{x \to d^-} \frac{\ln(\cosh_p x)}{x^p} =
\frac{\ln(\cosh_p d)}{d^p}$ for $p > 0$ and $d > 0$. -/
theorem tendsto_log_coshP_nhdsLT {p d : ℝ} (hp : 0 < p) (hd : 0 < d) :
    Tendsto (fun x ↦ Real.log (coshP p x) / x ^ p) (𝓝[<] d) (𝓝 (coshPLowerConst p d)) := by
  have hcont : ContinuousAt (fun x ↦ Real.log (coshP p x) / x ^ p) d :=
    (((continuous_coshP hp).continuousAt).log (coshP_pos hp d).ne').div
      (continuousAt_id.rpow_const (Or.inl hd.ne')) (Real.rpow_pos_of_pos hd p).ne'
  rw [coshPLowerConst_def]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Sharp exponential bounds and best-possible-constant optimality for $\cosh_p x$ on $(0, d)$ when
$p > 1$ and $d > 0$. -/
theorem coshP_best_exp_bounds {p d : ℝ} (hp : 1 < p) (hd : 0 < d) :
    (∀ x ∈ Set.Ioo 0 d,
        Real.exp (coshPLowerConst p d * x ^ p) < coshP p x ∧
          coshP p x < Real.exp (coshPUpperConst p * x ^ p)) ∧
      IsGreatest {k : ℝ | ∀ x ∈ Set.Ioo 0 d, Real.exp (k * x ^ p) < coshP p x}
        (coshPLowerConst p d) ∧
      IsLeast {k : ℝ | ∀ x ∈ Set.Ioo 0 d, coshP p x < Real.exp (k * x ^ p)}
        (coshPUpperConst p) ∧
      IsGreatest {k : ℝ | ∀ x ∈ Set.Ioo 0 d, Real.exp (k * x ^ p) ≤ coshP p x}
        (coshPLowerConst p d) ∧
      IsLeast {k : ℝ | ∀ x ∈ Set.Ioo 0 d, coshP p x ≤ Real.exp (k * x ^ p)}
        (coshPUpperConst p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  exact exp_bounds_and_best_of_strictAntiOn_log_div hd
    (fun x _ ↦ coshP_pos hp0 x)
    (strictAntiOn_log_coshP hp hd)
    (tendsto_log_coshP_nhdsGT_zero hp)
    (tendsto_log_coshP_nhdsLT hp0 hd)

/-- For $p > 1$, $d > 0$, and $x \in (0, d)$,
$\exp\left(\frac{\ln(\cosh_p d)}{d^p} x^p\right) < \cosh_p x < \exp\left(\frac{x^p}{p}\right)$. -/
theorem coshP_exp_bounds {p d x : ℝ} (hp : 1 < p) (hd : 0 < d) (hx : x ∈ Set.Ioo 0 d) :
    Real.exp (coshPLowerConst p d * x ^ p) < coshP p x ∧
      coshP p x < Real.exp (coshPUpperConst p * x ^ p) :=
  (coshP_best_exp_bounds hp hd).1 x hx

/-- At the boundary exponent $p = 1$, for any $d > 0$ and $x \in (0, d)$, both exponent constants
equal $1$ and both exponential bounds coincide identically with $\cosh_1 x = e^x$. -/
theorem coshP_one_exp_bounds_eq {d x : ℝ} (hd : 0 < d) (hx : x ∈ Set.Ioo 0 d) :
    coshPLowerConst 1 d = 1 ∧ coshPUpperConst 1 = 1 ∧
      Real.exp (coshPLowerConst 1 d * x ^ (1 : ℝ)) = coshP 1 x ∧
      coshP 1 x = Real.exp (coshPUpperConst 1 * x ^ (1 : ℝ)) := by
  have hlo : coshPLowerConst 1 d = 1 := by
    rw [coshPLowerConst_def, coshP_one_of_nonneg hd.le, Real.log_exp, Real.rpow_one,
      div_self hd.ne']
  have hhi : coshPUpperConst 1 = 1 := by
    rw [coshPUpperConst_def, div_one]
  refine ⟨hlo, hhi, ?_, ?_⟩
  · rw [hlo, one_mul, Real.rpow_one, coshP_one_of_nonneg hx.1.le]
  · rw [hhi, one_mul, Real.rpow_one, coshP_one_of_nonneg hx.1.le]

/-- Explicit counterexample at $p = 1$, $d = 2$, $x = 1 \in (0, 2)$ showing that the strict double
inequality for $\cosh_p x$ does not hold when $p = 1$. -/
theorem coshP_exp_bounds_counterexample_p_eq_one :
    (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 2 ∧ (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 ∧
      ¬ (Real.exp (coshPLowerConst 1 2 * (1 : ℝ) ^ (1 : ℝ)) < coshP 1 1 ∧
        coshP 1 1 < Real.exp (coshPUpperConst 1 * (1 : ℝ) ^ (1 : ℝ))) := by
  have hd : (0 : ℝ) < 2 := by norm_num
  have hx : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, hlo_eq, _⟩ := coshP_one_exp_bounds_eq hd hx
  refine ⟨le_rfl, hd, hx, ?_⟩
  rintro ⟨hlt, _⟩
  exact hlt.ne hlo_eq

/-- Sharp non-strict exponential bounds for $\cosh_p x$ valid across the full range $p \ge 1$ on
$(0, d)$ ($d > 0$). -/
theorem coshP_exp_bounds_le {p d x : ℝ} (hp : 1 ≤ p) (hd : 0 < d) (hx : x ∈ Set.Ioo 0 d) :
    Real.exp (coshPLowerConst p d * x ^ p) ≤ coshP p x ∧
      coshP p x ≤ Real.exp (coshPUpperConst p * x ^ p) := by
  rcases eq_or_lt_of_le hp with rfl | hlt
  · obtain ⟨_, _, hlo, hhi⟩ := coshP_one_exp_bounds_eq hd hx
    exact ⟨hlo.le, hhi.le⟩
  · obtain ⟨hlo, hhi⟩ := coshP_exp_bounds hlt hd hx
    exact ⟨hlo.le, hhi.le⟩

/-! ### Exponential bounds for `(tanh_p x) / x` -/

/-- Best possible lower exponent constant $\lambda_2 = -\frac{1}{p+1}$ for $(\tanh_p x) / x$ on
$(0, m)$. -/
noncomputable def tanhPDivSelfLowerConst (p : ℝ) : ℝ := -(1 / (p + 1))

/-- Definitional unfolding of `tanhPDivSelfLowerConst`. -/
theorem tanhPDivSelfLowerConst_def (p : ℝ) : tanhPDivSelfLowerConst p = -(1 / (p + 1)) := by
  rw [tanhPDivSelfLowerConst]

/-- Best possible upper exponent constant $\eta_2 = \frac{\ln((\tanh_p m) / m)}{m^p}$ for
$(\tanh_p x) / x$ on $(0, m)$. -/
noncomputable def tanhPDivSelfUpperConst (p m : ℝ) : ℝ := Real.log (tanhP p m / m) / m ^ p

/-- Definitional unfolding of `tanhPDivSelfUpperConst`. -/
theorem tanhPDivSelfUpperConst_def (p m : ℝ) :
    tanhPDivSelfUpperConst p m = Real.log (tanhP p m / m) / m ^ p := by
  rw [tanhPDivSelfUpperConst]

/-- Derivative of $x \mapsto \ln((\tanh_p x) / x)$ on $(0, \infty)$ for $p > 1$. -/
private lemma hasDerivAt_log_tanhP_div_self {p x : ℝ} (hp1 : 1 < p) (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.log (tanhP p t / t))
      ((x * sechP p x ^ p - tanhP p x) / (x * tanhP p x)) x := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have htx : 0 < tanhP p x := tanhP_pos_of_pos hp0 hx
  have hev : (fun t ↦ Real.log (tanhP p t) - Real.log t) =ᶠ[𝓝 x]
      fun t ↦ Real.log (tanhP p t / t) := by
    filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
    exact (Real.log_div (tanhP_pos_of_pos hp0 ht).ne' ht.ne').symm
  have hd := ((hasDerivAt_tanhP_eq_sechP_rpow hp1 x).log htx.ne').sub (Real.hasDerivAt_log hx.ne')
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  field_simp [hx.ne', htx.ne']

/-- First derivative quotient identity for $\ln((\tanh_p x) / x) / x^p$ on $(0, \infty)$. -/
private lemma tanhP_div_self_step1_ratio {p x : ℝ} (hx : 0 < x) :
    ((x * sechP p x ^ p - tanhP p x) / (x * tanhP p x)) / (p * x ^ (p - 1)) =
      (x * sechP p x ^ p - tanhP p x) / (p * x ^ p * tanhP p x) := by
  have hxp : x ^ (p - 1) * x = x ^ p := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  calc ((x * sechP p x ^ p - tanhP p x) / (x * tanhP p x)) / (p * x ^ (p - 1))
      = (x * sechP p x ^ p - tanhP p x) / (p * (x ^ (p - 1) * x) * tanhP p x) := by ring
    _ = (x * sechP p x ^ p - tanhP p x) / (p * x ^ p * tanhP p x) := by rw [hxp]

/-- Second derivative quotient identity for $\ln((\tanh_p x) / x) / x^p$ on $(0, \infty)$. -/
private lemma tanhP_div_self_step2_ratio {p x : ℝ} (hp0 : 0 < p) (hx : 0 < x) :
    (-(p * x * sechP p x ^ p * tanhP p x ^ (p - 1))) /
        (p * (p * x ^ (p - 1) * tanhP p x + x ^ p * sechP p x ^ p)) =
      -1 / (p * coshP p x ^ p * (x / tanhP p x) ^ (p - 2) + (x / tanhP p x) ^ (p - 1)) := by
  have htx : 0 < tanhP p x := tanhP_pos_of_pos hp0 hx
  have hcx : 0 < coshP p x := coshP_pos hp0 x
  have hsx : 0 < sechP p x := sechP_pos hp0 x
  have hqx : 0 < x / tanhP p x := div_pos hx htx
  have hd₁ : 0 < p * (p * x ^ (p - 1) * tanhP p x + x ^ p * sechP p x ^ p) := by
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
    have hxp1 : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos hx (p - 1)
    have hsp : 0 < sechP p x ^ p := Real.rpow_pos_of_pos hsx p
    positivity
  have hd₂ : 0 < p * coshP p x ^ p * (x / tanhP p x) ^ (p - 2) + (x / tanhP p x) ^ (p - 1) := by
    have hcp : 0 < coshP p x ^ p := Real.rpow_pos_of_pos hcx p
    have hq1 : 0 < (x / tanhP p x) ^ (p - 1) := Real.rpow_pos_of_pos hqx (p - 1)
    have hq2 : 0 < (x / tanhP p x) ^ (p - 2) := Real.rpow_pos_of_pos hqx (p - 2)
    positivity
  have hcs_mul : coshP p x ^ p * sechP p x ^ p = 1 := by
    rw [sechP_def, Real.div_rpow zero_le_one hcx.le, Real.one_rpow,
      mul_one_div_cancel (Real.rpow_pos_of_pos hcx p).ne']
  have hterm₁ : coshP p x ^ p * (x / tanhP p x) ^ (p - 2) *
      (x * sechP p x ^ p * tanhP p x ^ (p - 1)) = x ^ (p - 1) * tanhP p x := by
    rw [Real.div_rpow hx.le htx.le]
    have hmul_x : x ^ (p - 2) * x = x ^ (p - 1) := by
      rw [← Real.rpow_add_one hx.ne']
      congr 1; ring
    have hdiv_t : tanhP p x ^ (p - 1) / tanhP p x ^ (p - 2) = tanhP p x := by
      rw [← Real.rpow_sub htx, show p - 1 - (p - 2) = 1 by ring, Real.rpow_one]
    calc coshP p x ^ p * (x ^ (p - 2) / tanhP p x ^ (p - 2)) *
            (x * sechP p x ^ p * tanhP p x ^ (p - 1))
        = (coshP p x ^ p * sechP p x ^ p) * (x ^ (p - 2) * x) *
            (tanhP p x ^ (p - 1) / tanhP p x ^ (p - 2)) := by ring
      _ = x ^ (p - 1) * tanhP p x := by rw [hcs_mul, one_mul, hmul_x, hdiv_t]
  have hterm₂ : (x / tanhP p x) ^ (p - 1) *
      (x * sechP p x ^ p * tanhP p x ^ (p - 1)) = x ^ p * sechP p x ^ p := by
    rw [Real.div_rpow hx.le htx.le]
    have ht_ne : tanhP p x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos htx (p - 1)).ne'
    have hmul_x : x ^ (p - 1) * x = x ^ p := by
      rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
    calc (x ^ (p - 1) / tanhP p x ^ (p - 1)) * (x * sechP p x ^ p * tanhP p x ^ (p - 1))
        = (x ^ (p - 1) * x) * sechP p x ^ p *
            (tanhP p x ^ (p - 1) / tanhP p x ^ (p - 1)) := by ring
      _ = x ^ p * sechP p x ^ p := by rw [hmul_x, div_self ht_ne, mul_one]
  rw [div_eq_div_iff hd₁.ne' hd₂.ne']
  calc -(p * x * sechP p x ^ p * tanhP p x ^ (p - 1)) *
          (p * coshP p x ^ p * (x / tanhP p x) ^ (p - 2) + (x / tanhP p x) ^ (p - 1))
      = -p * (p * (coshP p x ^ p * (x / tanhP p x) ^ (p - 2) *
            (x * sechP p x ^ p * tanhP p x ^ (p - 1))) +
          (x / tanhP p x) ^ (p - 1) * (x * sechP p x ^ p * tanhP p x ^ (p - 1))) := by ring
    _ = -1 * (p * (p * x ^ (p - 1) * tanhP p x + x ^ p * sechP p x ^ p)) := by
        rw [hterm₁, hterm₂]; ring

/-- Common derivatives for the inner quotient $(x \mathrm{sech}_p^p x - \tanh_p x) /
(p x^p \tanh_p x)$ on $(0, \infty)$ for $p > 1$. -/
private lemma hasDerivAt_tanhP_div_self_inner {p x : ℝ} (hp1 : 1 < p) (hx : 0 < x) :
    HasDerivAt (fun t ↦ t * sechP p t ^ p - tanhP p t)
        (-(p * x * sechP p x ^ p * tanhP p x ^ (p - 1))) x ∧
      HasDerivAt (fun t ↦ p * t ^ p * tanhP p t)
        (p * (p * x ^ (p - 1) * tanhP p x + x ^ p * sechP p x ^ p)) x ∧
      0 < p * (p * x ^ (p - 1) * tanhP p x + x ^ p * sechP p x ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hsx : 0 < sechP p x := sechP_pos hp0 x
  have hd_sech_pow : HasDerivAt (fun t ↦ sechP p t ^ p)
      (-(p * sechP p x ^ p * tanhP p x ^ (p - 1))) x := by
    have hcomp := (Real.hasDerivAt_rpow_const (x := sechP p x) (p := p)
      (Or.inl hsx.ne')).comp x (hasDerivAt_sechP_of_nonneg hp1 hx.le)
    refine hcomp.congr_deriv ?_
    have hmul_s : sechP p x ^ (p - 1) * sechP p x = sechP p x ^ p := by
      rw [← Real.rpow_add_one hsx.ne', sub_add_cancel]
    calc p * sechP p x ^ (p - 1) * -(sechP p x * tanhP p x ^ (p - 1))
        = -(p * (sechP p x ^ (p - 1) * sechP p x) * tanhP p x ^ (p - 1)) := by ring
      _ = -(p * sechP p x ^ p * tanhP p x ^ (p - 1)) := by rw [hmul_s]
  have hd₃ : HasDerivAt (fun t ↦ t * sechP p t ^ p - tanhP p t)
      (-(p * x * sechP p x ^ p * tanhP p x ^ (p - 1))) x := by
    refine (((hasDerivAt_id' x).mul hd_sech_pow).sub
      (hasDerivAt_tanhP_eq_sechP_rpow hp1 x)).congr_deriv ?_
    ring
  have hd₄ : HasDerivAt (fun t ↦ p * t ^ p * tanhP p t)
      (p * (p * x ^ (p - 1) * tanhP p x + x ^ p * sechP p x ^ p)) x := by
    have hp_pow := (Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')).const_mul p
    refine (hp_pow.mul (hasDerivAt_tanhP_eq_sechP_rpow hp1 x)).congr_deriv ?_
    ring
  have hd₄_pos : 0 < p * (p * x ^ (p - 1) * tanhP p x + x ^ p * sechP p x ^ p) := by
    have htx : 0 < tanhP p x := tanhP_pos_of_pos hp0 hx
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
    have hxp1 : 0 < x ^ (p - 1) := Real.rpow_pos_of_pos hx (p - 1)
    have hsp : 0 < sechP p x ^ p := Real.rpow_pos_of_pos hsx p
    positivity
  exact ⟨hd₃, hd₄, hd₄_pos⟩

/-- For $p \ge 2$ and $m > 0$, the function $x \mapsto \frac{\ln((\tanh_p x) / x)}{x^p}$ is
strictly increasing on $(0, m)$. -/
theorem strictMonoOn_log_tanhP_div_self {p m : ℝ} (hp : 2 ≤ p) (hm : 0 < m) :
    StrictMonoOn (fun x ↦ Real.log (tanhP p x / x) / x ^ p) (Set.Ioo 0 m) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let H₁ : ℝ → ℝ := fun x ↦ Real.log (tanhP p x / x)
  let H₂ : ℝ → ℝ := fun x ↦ x ^ p
  let H₃ : ℝ → ℝ := fun x ↦ x * sechP p x ^ p - tanhP p x
  let H₄ : ℝ → ℝ := fun x ↦ p * x ^ p * tanhP p x
  have hH₁_lim : Tendsto H₁ (𝓝[>] 0) (𝓝 0) := by
    simpa only [H₁, Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_tanhP_div_self_nhdsGT_zero hp0)
  have hH₁_cont : ContinuousOn H₁ (Set.Ioc 0 m) := by
    have hq : ContinuousOn (fun x ↦ tanhP p x / x) (Set.Ioc 0 m) :=
      (continuous_tanhP hp0).continuousOn.div continuousOn_id fun x hx ↦ hx.1.ne'
    exact hq.log fun x hx ↦ (div_pos (tanhP_pos_of_pos hp0 hx.1) hx.1).ne'
  have hH₂_cont : ContinuousOn H₂ (Set.Icc 0 m) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le
  have hH₃_cont : Continuous H₃ :=
    (continuous_id.mul ((continuous_sechP hp0).rpow_const fun _ ↦ Or.inr hp0.le)).sub
      (continuous_tanhP hp0)
  have hH₄_cont : ContinuousOn H₄ (Set.Icc 0 m) :=
    (continuousOn_const.mul hH₂_cont).mul (continuous_tanhP hp0).continuousOn
  have hH₃_zero : H₃ 0 = 0 := by simp [H₃, tanhP_zero hp0]
  have hH₄_zero : H₄ 0 = 0 := by simp [H₄, Real.zero_rpow hp0.ne', tanhP_zero hp0]
  have hH₃_lim : Tendsto H₃ (𝓝[>] 0) (𝓝 0) := by
    simpa only [hH₃_zero] using
      (hH₃_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hmono₂ : StrictMonoOn
      (fun x ↦ (-(p * x * sechP p x ^ p * tanhP p x ^ (p - 1))) /
        (p * (p * x ^ (p - 1) * tanhP p x + x ^ p * sechP p x ^ p)))
      (Set.Ioo 0 m) := by
    intro u hu v hv huv
    dsimp only
    rw [tanhP_div_self_step2_ratio hp0 hu.1, tanhP_div_self_step2_ratio hp0 hv.1]
    have hcu_pos : 0 < coshP p u := coshP_pos hp0 u
    have hc_lt : coshP p u < coshP p v := strictMonoOn_coshP_Ici hp1 hu.1.le hv.1.le huv
    have hcp_le : coshP p u ^ p ≤ coshP p v ^ p :=
      (Real.rpow_lt_rpow hcu_pos.le hc_lt hp0).le
    have hqu_pos : 0 < u / tanhP p u := div_pos hu.1 (tanhP_pos_of_pos hp0 hu.1)
    have hq_lt : u / tanhP p u < v / tanhP p v := strictMonoOn_div_tanhP hp1 hu.1 hv.1 huv
    have hqp2_le : (u / tanhP p u) ^ (p - 2) ≤ (v / tanhP p v) ^ (p - 2) :=
      Real.rpow_le_rpow hqu_pos.le hq_lt.le (sub_nonneg.mpr hp)
    have hterm₁_le : p * coshP p u ^ p * (u / tanhP p u) ^ (p - 2) ≤
        p * coshP p v ^ p * (v / tanhP p v) ^ (p - 2) := by
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hp0.le
      exact mul_le_mul hcp_le hqp2_le
        (Real.rpow_nonneg hqu_pos.le (p - 2))
        (Real.rpow_nonneg (coshP_pos hp0 v).le p)
    have hterm₂_lt : (u / tanhP p u) ^ (p - 1) < (v / tanhP p v) ^ (p - 1) :=
      Real.rpow_lt_rpow hqu_pos.le hq_lt (sub_pos.mpr hp1)
    have hden_pos : 0 < p * coshP p u ^ p * (u / tanhP p u) ^ (p - 2) +
        (u / tanhP p u) ^ (p - 1) := by
      have hcp : 0 < coshP p u ^ p := Real.rpow_pos_of_pos hcu_pos p
      have h1 : 0 < (u / tanhP p u) ^ (p - 1) := Real.rpow_pos_of_pos hqu_pos (p - 1)
      have h2 : 0 < (u / tanhP p u) ^ (p - 2) := Real.rpow_pos_of_pos hqu_pos (p - 2)
      positivity
    have hden_lt : p * coshP p u ^ p * (u / tanhP p u) ^ (p - 2) + (u / tanhP p u) ^ (p - 1) <
        p * coshP p v ^ p * (v / tanhP p v) ^ (p - 2) + (v / tanhP p v) ^ (p - 1) :=
      add_lt_add_of_le_of_lt hterm₁_le hterm₂_lt
    simpa only [neg_div] using neg_lt_neg (one_div_lt_one_div_of_lt hden_pos hden_lt)
  have hmono₁ : StrictMonoOn (fun x ↦ H₃ x / H₄ x) (Set.Ioo 0 m) :=
    strictMonoOn_div_of_hasDerivAt_zero_right hm
      hH₃_cont.continuousOn hH₄_cont
      (fun x hx ↦ (hasDerivAt_tanhP_div_self_inner hp1 hx.1).1)
      (fun x hx ↦ (hasDerivAt_tanhP_div_self_inner hp1 hx.1).2.1)
      (fun x hx ↦ (hasDerivAt_tanhP_div_self_inner hp1 hx.1).2.2.ne')
      hH₃_lim hH₄_zero hmono₂
  refine strictMonoOn_div_of_hasDerivAt_zero_right hm hH₁_cont hH₂_cont
    (fun x hx ↦ hasDerivAt_log_tanhP_div_self hp1 hx.1)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl hx.1.ne'))
    (fun x hx ↦ (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 (p - 1))).ne')
    hH₁_lim (Real.zero_rpow hp0.ne') ?_
  refine hmono₁.congr fun x hx ↦ ?_
  exact (tanhP_div_self_step1_ratio hx.1).symm

/-- Right-hand limit $\lim_{x \to 0^+} \frac{\ln((\tanh_p x) / x)}{x^p} = -\frac{1}{p+1}$ for
$p > 1$. -/
theorem tendsto_log_tanhP_div_self_nhdsGT_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (fun x ↦ Real.log (tanhP p x / x) / x ^ p) (𝓝[>] 0)
      (𝓝 (tanhPDivSelfLowerConst p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  let H₃ : ℝ → ℝ := fun x ↦ x * sechP p x ^ p - tanhP p x
  let H₄ : ℝ → ℝ := fun x ↦ p * x ^ p * tanhP p x
  have hH₁_lim : Tendsto (fun x ↦ Real.log (tanhP p x / x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_tanhP_div_self_nhdsGT_zero hp0)
  have hH₂_cont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Icc 0 1) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le
  have hH₂_lim : Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsGT_zero_of_continuousOn_Icc h1 hH₂_cont (Real.zero_rpow hp0.ne')
  have hH₃_cont : Continuous H₃ :=
    (continuous_id.mul ((continuous_sechP hp0).rpow_const fun _ ↦ Or.inr hp0.le)).sub
      (continuous_tanhP hp0)
  have hH₃_zero : H₃ 0 = 0 := by simp [H₃, tanhP_zero hp0]
  have hH₃_lim : Tendsto H₃ (𝓝[>] 0) (𝓝 0) := by
    simpa only [hH₃_zero] using
      (hH₃_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hH₄_cont : ContinuousOn H₄ (Set.Icc 0 1) :=
    (continuousOn_const.mul hH₂_cont).mul (continuous_tanhP hp0).continuousOn
  have hH₄_lim : Tendsto H₄ (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsGT_zero_of_continuousOn_Icc h1 hH₄_cont
      (by simp [H₄, Real.zero_rpow hp0.ne', tanhP_zero hp0])
  have hc_lim : Tendsto (coshP p) (𝓝[>] 0) (𝓝 1) := by
    simpa only [coshP_zero hp0] using
      ((continuous_coshP hp0).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have ht_lim : Tendsto (fun x ↦ x / tanhP p x) (𝓝[>] 0) (𝓝 1) :=
    tendsto_div_tanhP_nhdsGT_zero hp0
  have hstep2_lim : Tendsto
      (fun x ↦ (-(p * x * sechP p x ^ p * tanhP p x ^ (p - 1))) /
        (p * (p * x ^ (p - 1) * tanhP p x + x ^ p * sechP p x ^ p)))
      (𝓝[>] 0) (𝓝 (tanhPDivSelfLowerConst p)) := by
    have hden_lim : Tendsto
        (fun x ↦ p * coshP p x ^ p * (x / tanhP p x) ^ (p - 2) + (x / tanhP p x) ^ (p - 1))
        (𝓝[>] 0) (𝓝 (p + 1)) := by
      have hcp := hc_lim.rpow_const (Or.inl one_ne_zero) (p := p)
      have hr2 := ht_lim.rpow_const (Or.inl one_ne_zero) (p := p - 2)
      have hr1 := ht_lim.rpow_const (Or.inl one_ne_zero) (p := p - 1)
      simpa only [Real.one_rpow, mul_one] using
        (((tendsto_const_nhds (x := p)).mul hcp).mul hr2).add hr1
    have hlim : Tendsto
        (fun x ↦ -1 / (p * coshP p x ^ p * (x / tanhP p x) ^ (p - 2) +
          (x / tanhP p x) ^ (p - 1)))
        (𝓝[>] 0) (𝓝 (tanhPDivSelfLowerConst p)) := by
      rw [tanhPDivSelfLowerConst_def, neg_div' (p + 1) 1]
      exact tendsto_const_nhds.div hden_lim (by positivity)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (tanhP_div_self_step2_ratio hp0 hx).symm
  have hstep1_lim : Tendsto (fun x ↦ H₃ x / H₄ x) (𝓝[>] 0) (𝓝 (tanhPDivSelfLowerConst p)) :=
    HasDerivAt.lhopital_zero_right_on_Ioo h1
      (fun x hx ↦ (hasDerivAt_tanhP_div_self_inner hp hx.1).1)
      (fun x hx ↦ (hasDerivAt_tanhP_div_self_inner hp hx.1).2.1)
      (fun x hx ↦ (hasDerivAt_tanhP_div_self_inner hp hx.1).2.2.ne')
      hH₃_lim hH₄_lim hstep2_lim
  refine HasDerivAt.lhopital_zero_right_on_Ioo h1
    (fun x hx ↦ hasDerivAt_log_tanhP_div_self hp hx.1)
    (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl hx.1.ne'))
    (fun x hx ↦ (mul_pos hp0 (Real.rpow_pos_of_pos hx.1 (p - 1))).ne')
    hH₁_lim hH₂_lim ?_
  refine hstep1_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  exact (tanhP_div_self_step1_ratio hx).symm

/-- Left-hand limit $\lim_{x \to m^-} \frac{\ln((\tanh_p x) / x)}{x^p} =
\frac{\ln((\tanh_p m) / m)}{m^p}$ for $p > 0$ and $m > 0$. -/
theorem tendsto_log_tanhP_div_self_nhdsLT {p m : ℝ} (hp : 0 < p) (hm : 0 < m) :
    Tendsto (fun x ↦ Real.log (tanhP p x / x) / x ^ p) (𝓝[<] m)
      (𝓝 (tanhPDivSelfUpperConst p m)) := by
  have htm : 0 < tanhP p m := tanhP_pos_of_pos hp hm
  have hcont : ContinuousAt (fun x ↦ Real.log (tanhP p x / x) / x ^ p) m := by
    refine ContinuousAt.div ?_ (continuousAt_id.rpow_const (Or.inl hm.ne'))
      (Real.rpow_pos_of_pos hm p).ne'
    exact (((continuous_tanhP hp).continuousAt).div continuousAt_id hm.ne').log
      (div_pos htm hm).ne'
  rw [tanhPDivSelfUpperConst_def]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Sharp exponential bounds and best-possible-constant optimality for $(\tanh_p x) / x$ on
$(0, m)$ when $p \ge 2$ and $m > 0$. -/
theorem tanhP_div_self_best_exp_bounds {p m : ℝ} (hp : 2 ≤ p) (hm : 0 < m) :
    (∀ x ∈ Set.Ioo 0 m,
        Real.exp (tanhPDivSelfLowerConst p * x ^ p) < tanhP p x / x ∧
          tanhP p x / x < Real.exp (tanhPDivSelfUpperConst p m * x ^ p)) ∧
      IsGreatest {k : ℝ | ∀ x ∈ Set.Ioo 0 m, Real.exp (k * x ^ p) < tanhP p x / x}
        (tanhPDivSelfLowerConst p) ∧
      IsLeast {k : ℝ | ∀ x ∈ Set.Ioo 0 m, tanhP p x / x < Real.exp (k * x ^ p)}
        (tanhPDivSelfUpperConst p m) ∧
      IsGreatest {k : ℝ | ∀ x ∈ Set.Ioo 0 m, Real.exp (k * x ^ p) ≤ tanhP p x / x}
        (tanhPDivSelfLowerConst p) ∧
      IsLeast {k : ℝ | ∀ x ∈ Set.Ioo 0 m, tanhP p x / x ≤ Real.exp (k * x ^ p)}
        (tanhPDivSelfUpperConst p m) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1
  exact exp_bounds_and_best_of_strictMonoOn_log_div hm
    (fun x hx ↦ div_pos (tanhP_pos_of_pos hp0 hx.1) hx.1)
    (strictMonoOn_log_tanhP_div_self hp hm)
    (tendsto_log_tanhP_div_self_nhdsGT_zero hp1)
    (tendsto_log_tanhP_div_self_nhdsLT hp0 hm)

/-- For $p \ge 2$, $m > 0$, and $x \in (0, m)$,
$\exp\left(-\frac{x^p}{p+1}\right) < \frac{\tanh_p x}{x} <
\exp\left(\frac{\ln((\tanh_p m) / m)}{m^p} x^p\right)$. -/
theorem tanhP_div_self_exp_bounds {p m x : ℝ} (hp : 2 ≤ p) (hm : 0 < m) (hx : x ∈ Set.Ioo 0 m) :
    Real.exp (tanhPDivSelfLowerConst p * x ^ p) < tanhP p x / x ∧
      tanhP p x / x < Real.exp (tanhPDivSelfUpperConst p m * x ^ p) :=
  (tanhP_div_self_best_exp_bounds hp hm).1 x hx

/-! ### Classical `p = 2` exponential bounds -/

/-- Classical exponential bounds for $x / \sinh x$: for $c > 0$ and $x \in (0, c)$,
$e^{-x^2 / 6} < \frac{x}{\sinh x} < e^{\frac{\ln(c / \sinh c)}{c^2} x^2}$. -/
theorem div_sinh_exp_bounds {c x : ℝ} (hc : 0 < c) (hx : x ∈ Set.Ioo 0 c) :
    Real.exp (-(x ^ 2 / 6)) < x / Real.sinh x ∧
      x / Real.sinh x < Real.exp ((Real.log (c / Real.sinh c) / c ^ 2) * x ^ 2) := by
  have h := div_sinhP_exp_bounds (le_refl (2 : ℝ)) hc hx
  rw [divSinhPLowerConst_def, divSinhPUpperConst_def, sinhP_two, sinhP_two, Real.rpow_two,
    Real.rpow_two] at h
  rwa [show -(1 / ((2 : ℝ) * (2 + 1))) * x ^ 2 = -(x ^ 2 / 6) by ring] at h

/-- Classical exponential bounds for $\cosh x$: for $d > 0$ and $x \in (0, d)$,
$e^{\frac{\ln(\cosh d)}{d^2} x^2} < \cosh x < e^{x^2 / 2}$. -/
theorem cosh_exp_bounds {d x : ℝ} (hd : 0 < d) (hx : x ∈ Set.Ioo 0 d) :
    Real.exp ((Real.log (Real.cosh d) / d ^ 2) * x ^ 2) < Real.cosh x ∧
      Real.cosh x < Real.exp (x ^ 2 / 2) := by
  have h := coshP_exp_bounds one_lt_two hd hx
  rw [coshPLowerConst_def, coshPUpperConst_def, coshP_two, coshP_two, Real.rpow_two,
    Real.rpow_two] at h
  rwa [show 1 / (2 : ℝ) * x ^ 2 = x ^ 2 / 2 by ring] at h

/-- Classical exponential bounds for $(\tanh x) / x$: for $m > 0$ and $x \in (0, m)$,
$e^{-x^2 / 3} < \frac{\tanh x}{x} < e^{\frac{\ln((\tanh m) / m)}{m^2} x^2}$. -/
theorem tanh_div_self_exp_bounds {m x : ℝ} (hm : 0 < m) (hx : x ∈ Set.Ioo 0 m) :
    Real.exp (-(x ^ 2 / 3)) < Real.tanh x / x ∧
      Real.tanh x / x < Real.exp ((Real.log (Real.tanh m / m) / m ^ 2) * x ^ 2) := by
  have h := tanhP_div_self_exp_bounds (le_refl (2 : ℝ)) hm hx
  rw [tanhPDivSelfLowerConst_def, tanhPDivSelfUpperConst_def, tanhP_two, tanhP_two,
    Real.rpow_two, Real.rpow_two] at h
  rwa [show -(1 / ((2 : ℝ) + 1)) * x ^ 2 = -(x ^ 2 / 3) by ring] at h

end Papers.arxiv_2403_09649

end
