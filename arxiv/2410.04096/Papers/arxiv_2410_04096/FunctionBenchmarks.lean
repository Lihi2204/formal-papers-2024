module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tianchi Yu, Jingwei Qiu, Jiang Yang, Ivan Oseledets, "Sinc Kolmogorov-Arnold network and its
application for solving PDEs with singularities", arXiv:2410.04096 (v1),
https://arxiv.org/abs/2410.04096, DOI: https://doi.org/10.1016/j.neunet.2026.109033. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_04096/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Univariate Function Approximation Benchmarks (`arXiv:2410.04096v1`, Appendix A)

This module formalizes all 8 univariate function approximation benchmarks in Appendix A of Tianchi
Yu, Jingwei Qiu, Jiang Yang, and Ivan Oseledets, *Sinc Kolmogorov-Arnold network and its
application for solving PDEs with singularities* (`arXiv:2410.04096v1`):

1. **Four smooth analytic benchmarks**: `sinLow` ($\sin(4\pi x)$ on $[-1, 1]$), `sinHigh`
   ($\sin(400\pi x)$ on $[-1, 1]$), `boundaryLayerFunc` ($\mathrm{e}^{-100 x}$ on $[0, 1]$), and
   `doubleExpFunc` ($x(1 - x)\mathrm{e}^{-x} / ((1/2)^2 + (x - 1/2)^2)$ on $[0, 1]$), with global
   `ContDiff ℝ ⊤` smoothness proofs and endpoint vanishing of `doubleExpFunc`.
2. **Four singular / discontinuous benchmarks**: `sqrtFunc` ($\sqrt{x}$ on $[0, 1]$),
   `multiSqrtFunc` ($x^{1/2}(1 - x)^{3/4}$ on $[0, 1]$), `piecewiseFunc` on $[0, 2]$, and
   `spectralBiasFunc` on $[-1, 1]$, with proofs of endpoint non-differentiability (`sqrtFunc` at
   $x = 0$, `multiSqrtFunc` at $x = 0, 1$) and interior jump discontinuities (`piecewiseFunc` at
   $x = 1/2, 3/2$ and `spectralBiasFunc` at $x = 0$).

## Main declarations

* `Papers.arxiv_2410_04096.sinLow`, `sinHigh`, `boundaryLayerFunc`, `sqrtFunc`,
  `doubleExpFunc`, `multiSqrtFunc`, `piecewiseFunc`, `spectralBiasFunc`.
* `Papers.arxiv_2410_04096.contDiff_sinLow`, `contDiff_sinHigh`,
  `contDiff_boundaryLayerFunc`, `contDiff_doubleExpFunc`, `doubleExpFunc_boundary_and_nonneg`.
* `Papers.arxiv_2410_04096.not_differentiableAt_sqrtFunc_zero`,
  `not_differentiableAt_multiSqrtFunc_zero`, `not_differentiableAt_multiSqrtFunc_one`,
  `not_continuousAt_piecewiseFunc_half`, `not_continuousAt_piecewiseFunc_three_halves`,
  `not_continuousAt_spectralBiasFunc_zero`.

## Source correspondence

`main/experiments.tex` (Table 1) and `main/appendix.tex` (Appendix A):
* Items 1–8 of Appendix A: `sinLow`, `sinHigh`, `boundaryLayerFunc`, `sqrtFunc`,
  `doubleExpFunc`, `multiSqrtFunc`, `piecewiseFunc`, `spectralBiasFunc`.
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace Papers.arxiv_2410_04096

/-- Low-frequency sinusoid `sin(4 π x)` on `[-1, 1]` (`sin-low`, Appendix A). -/
noncomputable def sinLow (x : ℝ) : ℝ :=
  Real.sin (4 * Real.pi * x)

/-- Defining formula for `sinLow`. -/
theorem sinLow_def (x : ℝ) : sinLow x = Real.sin (4 * Real.pi * x) := rfl

/-- High-frequency sinusoid `sin(400 π x)` on `[-1, 1]` (`sin-high`, Appendix A). -/
noncomputable def sinHigh (x : ℝ) : ℝ :=
  Real.sin (400 * Real.pi * x)

/-- Defining formula for `sinHigh`. -/
theorem sinHigh_def (x : ℝ) : sinHigh x = Real.sin (400 * Real.pi * x) := rfl

/-- Boundary-layer test function `exp(-100 x)` on `[0, 1]` (`bl`, Appendix A). -/
noncomputable def boundaryLayerFunc (x : ℝ) : ℝ :=
  Real.exp (-100 * x)

/-- Defining formula for `boundaryLayerFunc`. -/
theorem boundaryLayerFunc_def (x : ℝ) : boundaryLayerFunc x = Real.exp (-100 * x) := rfl

/-- Square-root endpoint-singularity test function `√x` on `[0, 1]` (`sqrt`, Appendix A). -/
noncomputable def sqrtFunc (x : ℝ) : ℝ :=
  Real.sqrt x

/-- Defining formula for `sqrtFunc`. -/
theorem sqrtFunc_def (x : ℝ) : sqrtFunc x = Real.sqrt x := rfl

/-- Rational-exponential test function `x(1 - x) exp(-x) / ((1/2)^2 + (x - 1/2)^2)` on `[0, 1]`
(`double-exponential`, Appendix A). -/
noncomputable def doubleExpFunc (x : ℝ) : ℝ :=
  x * (1 - x) * Real.exp (-x) / ((1 / 2 : ℝ) ^ 2 + (x - 1 / 2) ^ 2)

/-- Defining formula for `doubleExpFunc`. -/
theorem doubleExpFunc_def (x : ℝ) :
    doubleExpFunc x = x * (1 - x) * Real.exp (-x) / ((1 / 2 : ℝ) ^ 2 + (x - 1 / 2) ^ 2) := rfl

/-- Fractional-power multi-singularity function `x^(1/2) (1 - x)^(3/4)` on `[0, 1]`
(`multi-sqrt`, Appendix A). -/
noncomputable def multiSqrtFunc (x : ℝ) : ℝ :=
  x ^ (1 / 2 : ℝ) * (1 - x) ^ (3 / 4 : ℝ)

/-- Defining formula for `multiSqrtFunc`. -/
theorem multiSqrtFunc_def (x : ℝ) :
    multiSqrtFunc x = x ^ (1 / 2 : ℝ) * (1 - x) ^ (3 / 4 : ℝ) := rfl

/-- Three-branch piecewise discontinuous function on `[0, 2]` (`piece-wise`, Appendix A). -/
noncomputable def piecewiseFunc (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then Real.sin (20 * Real.pi * x) + x ^ 2
  else if x ≤ 3 / 2 then (1 / 2 : ℝ) * x * Real.exp (-x) + |Real.sin (5 * Real.pi * x)|
  else Real.log (x - 1) / Real.log 2 - Real.cos (2 * Real.pi * x)

/-- Defining formula for `piecewiseFunc`. -/
theorem piecewiseFunc_def (x : ℝ) :
    piecewiseFunc x =
      if x ≤ 1 / 2 then Real.sin (20 * Real.pi * x) + x ^ 2
      else if x ≤ 3 / 2 then (1 / 2 : ℝ) * x * Real.exp (-x) + |Real.sin (5 * Real.pi * x)|
      else Real.log (x - 1) / Real.log 2 - Real.cos (2 * Real.pi * x) := rfl

/-- Two-branch discontinuous spectral-bias benchmark function on `[-1, 1]` (`spectral-bias`,
Appendix A). -/
noncomputable def spectralBiasFunc (x : ℝ) : ℝ :=
  if x ≤ 0 then (∑ k ∈ Finset.Icc (1 : ℕ) 4, Real.sin ((k : ℝ) * x)) + 5
  else Real.cos (10 * x)

/-- Defining formula for `spectralBiasFunc`. -/
theorem spectralBiasFunc_def (x : ℝ) :
    spectralBiasFunc x =
      if x ≤ 0 then (∑ k ∈ Finset.Icc (1 : ℕ) 4, Real.sin ((k : ℝ) * x)) + 5
      else Real.cos (10 * x) := rfl

/-- Global `ContDiff ℝ ⊤` smoothness of `sinLow`. -/
theorem contDiff_sinLow : ContDiff ℝ ⊤ sinLow := by
  have hfun : sinLow = fun x : ℝ ↦ Real.sin (4 * Real.pi * x) := rfl
  rw [hfun]
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- Global `ContDiff ℝ ⊤` smoothness of `sinHigh`. -/
theorem contDiff_sinHigh : ContDiff ℝ ⊤ sinHigh := by
  have hfun : sinHigh = fun x : ℝ ↦ Real.sin (400 * Real.pi * x) := rfl
  rw [hfun]
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- Global `ContDiff ℝ ⊤` smoothness of `boundaryLayerFunc`. -/
theorem contDiff_boundaryLayerFunc : ContDiff ℝ ⊤ boundaryLayerFunc := by
  have hfun : boundaryLayerFunc = fun x : ℝ ↦ Real.exp (-100 * x) := rfl
  rw [hfun]
  exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

/-- Global `ContDiff ℝ ⊤` smoothness of `doubleExpFunc`. -/
theorem contDiff_doubleExpFunc : ContDiff ℝ ⊤ doubleExpFunc := by
  have hfun : doubleExpFunc =
      fun x : ℝ ↦ x * (1 - x) * Real.exp (-x) / ((1 / 2 : ℝ) ^ 2 + (x - 1 / 2) ^ 2) := rfl
  rw [hfun]
  refine ((contDiff_id.mul (contDiff_const.sub contDiff_id)).mul
    (Real.contDiff_exp.comp contDiff_neg)).div
    (contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)) fun x ↦ ?_
  positivity

/-- Endpoint vanishing `doubleExpFunc 0 = 0` and `doubleExpFunc 1 = 0`, and nonnegativity on
`[0, 1]`. -/
theorem doubleExpFunc_boundary_and_nonneg :
    doubleExpFunc 0 = 0 ∧ doubleExpFunc 1 = 0 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ doubleExpFunc x := by
  refine ⟨?_, ?_, fun x hx ↦ ?_⟩
  · rw [doubleExpFunc_def]; norm_num
  · rw [doubleExpFunc_def]; norm_num
  · rw [doubleExpFunc_def]
    have hx0 : 0 ≤ x := hx.1
    have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    positivity

private lemma not_differentiableAt_of_unbounded_slope {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ δ > 0, ∀ M : ℝ, ∃ x ≠ a, |x - a| < δ ∧ M ≤ |(f x - f a) / (x - a)|) :
    ¬ DifferentiableAt ℝ f a := by
  intro hd
  have htend : Tendsto (slope f a) (𝓝[≠] a) (𝓝 (deriv f a)) :=
    hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend 1 zero_lt_one
  obtain ⟨x, hxa, hdist, hM⟩ := h δ hδ_pos (|deriv f a| + 2)
  have hmem : x ∈ ({a} : Set ℝ)ᶜ := hxa
  have hlt := hδ hmem (by simpa [Real.dist_eq] using hdist)
  rw [slope_def_field, Real.dist_eq] at hlt
  have htri : |(f x - f a) / (x - a)| ≤ |(f x - f a) / (x - a) - deriv f a| + |deriv f a| := by
    have heq : (f x - f a) / (x - a) = ((f x - f a) / (x - a) - deriv f a) + deriv f a := by
      ring
    nth_rw 1 [heq]
    exact abs_add_le _ _
  linarith

/-- Non-differentiability of `sqrtFunc` at the endpoint `x = 0`. -/
theorem not_differentiableAt_sqrtFunc_zero : ¬ DifferentiableAt ℝ sqrtFunc 0 := by
  refine not_differentiableAt_of_unbounded_slope fun δ hδ M ↦ ?_
  obtain ⟨k, hk_pos, hk_inv, hk_M⟩ : ∃ k : ℝ, 0 < k ∧ (1 / k) ^ 2 < δ ∧ M ≤ k := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max M (1 / Real.sqrt δ))
    have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (le_max_of_le_right (by positivity)) hn
    refine ⟨n, hn_pos, ?_, (le_max_left M _).trans hn.le⟩
    have hsqrt_lt : 1 / (n : ℝ) < Real.sqrt δ := by
      rw [div_lt_iff₀ hn_pos]
      have h1 : 1 / Real.sqrt δ < n := (le_max_right M _).trans_lt hn
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hδ)] at h1
      linarith
    have hsq : (1 / (n : ℝ)) ^ 2 < (Real.sqrt δ) ^ 2 :=
      (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg δ)).mpr hsqrt_lt
    rwa [Real.sq_sqrt hδ.le] at hsq
  set x : ℝ := (1 / k) ^ 2
  have hx_pos : 0 < x := by positivity
  refine ⟨x, hx_pos.ne', ?_, ?_⟩
  · simpa [x, abs_of_pos hx_pos] using hk_inv
  · rw [sqrtFunc_def, sqrtFunc_def, Real.sqrt_zero, sub_zero, sub_zero,
      Real.sqrt_sq (by positivity)]
    have hval : (1 / k) / x = k := by
      dsimp only [x]
      field_simp [hk_pos.ne']
    rw [hval, abs_of_pos hk_pos]
    exact hk_M

/-- Non-differentiability of `multiSqrtFunc` at `x = 0`. -/
theorem not_differentiableAt_multiSqrtFunc_zero : ¬ DifferentiableAt ℝ multiSqrtFunc 0 := by
  refine not_differentiableAt_of_unbounded_slope fun δ hδ M ↦ ?_
  set c : ℝ := (1 / 2 : ℝ) ^ (3 / 4 : ℝ)
  have hc_pos : 0 < c := by positivity
  set δ' : ℝ := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (M / c) (1 / Real.sqrt δ'))
  have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (le_max_of_le_right (by positivity)) hn
  set k : ℝ := (n : ℝ)
  have hk_pos : 0 < k := hn_pos
  set x : ℝ := (1 / k) ^ 2
  have hx_pos : 0 < x := by positivity
  have hx_lt_δ' : x < δ' := by
    have hsqrt_lt : 1 / k < Real.sqrt δ' := by
      rw [div_lt_iff₀ hk_pos]
      have h1 : 1 / Real.sqrt δ' < k := (le_max_right (M / c) _).trans_lt hn
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr hδ')] at h1
      linarith
    have hsq : (1 / k) ^ 2 < (Real.sqrt δ') ^ 2 :=
      (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg δ')).mpr hsqrt_lt
    rwa [Real.sq_sqrt hδ'.le] at hsq
  have hx_lt_δ : x < δ := hx_lt_δ'.trans_le (min_le_left δ _)
  have hx_le_half : x ≤ 1 / 2 := (hx_lt_δ'.trans_le (min_le_right δ _)).le
  refine ⟨x, hx_pos.ne', by simpa [abs_of_pos hx_pos] using hx_lt_δ, ?_⟩
  have hf0 : multiSqrtFunc 0 = 0 := by
    rw [multiSqrtFunc_def]
    simp
  rw [hf0, sub_zero, sub_zero, multiSqrtFunc_def]
  have hx_half : x ^ (1 / 2 : ℝ) = 1 / k := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_sq (by positivity)
  have h1mx_ge : c ≤ (1 - x) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hval : (x ^ (1 / 2 : ℝ) * (1 - x) ^ (3 / 4 : ℝ)) / x =
      k * (1 - x) ^ (3 / 4 : ℝ) := by
    rw [hx_half]
    dsimp only [x]
    field_simp [hk_pos.ne']
  rw [hval, abs_of_nonneg (mul_nonneg hk_pos.le (Real.rpow_nonneg (by linarith) _))]
  have hk_ge : M / c ≤ k := (le_max_left (M / c) _).trans hn.le
  calc M = (M / c) * c := by field_simp [hc_pos.ne']
    _ ≤ k * c := mul_le_mul_of_nonneg_right hk_ge hc_pos.le
    _ ≤ k * (1 - x) ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left h1mx_ge hk_pos.le

/-- Non-differentiability of `multiSqrtFunc` at `x = 1`. -/
theorem not_differentiableAt_multiSqrtFunc_one : ¬ DifferentiableAt ℝ multiSqrtFunc 1 := by
  refine not_differentiableAt_of_unbounded_slope fun δ hδ M ↦ ?_
  set c : ℝ := (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
  have hc_pos : 0 < c := by positivity
  set δ' : ℝ := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (M / c) (1 / δ' ^ (1 / 4 : ℝ)))
  have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (le_max_of_le_right (by positivity)) hn
  set k : ℝ := (n : ℝ)
  have hk_pos : 0 < k := hn_pos
  set t : ℝ := (1 / k) ^ (4 : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_lt_δ' : t < δ' := by
    have hk_gt : 1 / δ' ^ (1 / 4 : ℝ) < k := (le_max_right (M / c) _).trans_lt hn
    have h1k_lt : 1 / k < δ' ^ (1 / 4 : ℝ) := by
      rw [div_lt_iff₀ hk_pos]
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hδ' _)] at hk_gt
      linarith
    have hrpow : (1 / k) ^ (4 : ℝ) < (δ' ^ (1 / 4 : ℝ)) ^ (4 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) h1k_lt (by norm_num)
    have hδ'_eq : (δ' ^ (1 / 4 : ℝ)) ^ (4 : ℝ) = δ' := by
      rw [← Real.rpow_mul hδ'.le]
      norm_num
    rwa [hδ'_eq] at hrpow
  have ht_lt_δ : t < δ := ht_lt_δ'.trans_le (min_le_left δ _)
  have ht_le_half : t ≤ 1 / 2 := (ht_lt_δ'.trans_le (min_le_right δ _)).le
  set x : ℝ := 1 - t
  have hxa : x ≠ 1 := by dsimp only [x]; linarith
  have hdist : |x - 1| < δ := by
    rw [show x - 1 = -t by dsimp only [x]; ring, abs_neg, abs_of_pos ht_pos]
    exact ht_lt_δ
  refine ⟨x, hxa, hdist, ?_⟩
  have hf1 : multiSqrtFunc 1 = 0 := by
    rw [multiSqrtFunc_def]
    simp
  rw [hf1, sub_zero, multiSqrtFunc_def]
  have h1mx : 1 - x = t := by dsimp only [x]; ring
  have hxm1 : x - 1 = -t := by dsimp only [x]; ring
  rw [h1mx, hxm1]
  have ht34 : t ^ (3 / 4 : ℝ) = (1 / k) ^ (3 : ℝ) := by
    dsimp only [t]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have ht_rpow4 : (1 / k) ^ (4 : ℝ) = (1 / k) ^ (4 : ℕ) := Real.rpow_natCast _ 4
  have hrpow3 : (1 / k) ^ (3 : ℝ) = (1 / k) ^ (3 : ℕ) := Real.rpow_natCast _ 3
  have hx_half : c ≤ x ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) (by dsimp only [x]; linarith) (by norm_num)
  have habs_val : |(x ^ (1 / 2 : ℝ) * t ^ (3 / 4 : ℝ)) / (-t)| = k * x ^ (1 / 2 : ℝ) := by
    rw [ht34, hrpow3]
    dsimp only [t]
    rw [ht_rpow4]
    have hsimp : (x ^ (1 / 2 : ℝ) * (1 / k) ^ 3) / -((1 / k) ^ 4) = -(k * x ^ (1 / 2 : ℝ)) := by
      field_simp [hk_pos.ne']
    rw [hsimp, abs_neg, abs_of_nonneg (mul_nonneg hk_pos.le (Real.rpow_nonneg (by linarith) _))]
  rw [habs_val]
  have hk_ge : M / c ≤ k := (le_max_left (M / c) _).trans hn.le
  calc M = (M / c) * c := by field_simp [hc_pos.ne']
    _ ≤ k * c := mul_le_mul_of_nonneg_right hk_ge hc_pos.le
    _ ≤ k * x ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hx_half hk_pos.le

private lemma not_continuousAt_of_right_jump {f : ℝ → ℝ} {a L : ℝ}
    (hne : f a ≠ L) (hlim : Tendsto f (𝓝[>] a) (𝓝 L)) :
    ¬ ContinuousAt f a := by
  intro hc
  have h1 : Tendsto f (𝓝[>] a) (𝓝 (f a)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  exact hne (tendsto_nhds_unique h1 hlim)

/-- Jump discontinuity of `piecewiseFunc` at `x = 1 / 2`. -/
theorem not_continuousAt_piecewiseFunc_half : ¬ ContinuousAt piecewiseFunc (1 / 2) := by
  have hf_half : piecewiseFunc (1 / 2) = 1 / 4 := by
    rw [piecewiseFunc_def]
    simp only [le_refl, ↓reduceIte]
    have hsin : Real.sin (20 * Real.pi * (1 / 2)) = 0 := by
      rw [show (20 : ℝ) * Real.pi * (1 / 2) = (10 : ℕ) * Real.pi by ring]
      exact Real.sin_nat_mul_pi 10
    rw [hsin]
    norm_num
  set L : ℝ := (1 / 4 : ℝ) * Real.exp (-(1 / 2)) + 1
  have hne : piecewiseFunc (1 / 2) ≠ L := by
    rw [hf_half]
    have hexp : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
    dsimp only [L]
    linarith
  have hlim : Tendsto piecewiseFunc (𝓝[>] (1 / 2)) (𝓝 L) := by
    have hev : piecewiseFunc =ᶠ[𝓝[>] (1 / 2)]
        fun x : ℝ ↦ (1 / 2 : ℝ) * x * Real.exp (-x) + |Real.sin (5 * Real.pi * x)| := by
      have hlt : Set.Ioo (1 / 2 : ℝ) (3 / 2) ∈ 𝓝[>] (1 / 2) :=
        Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 3 / 2)
      refine Filter.eventually_of_mem hlt fun x hx ↦ ?_
      rw [piecewiseFunc_def]
      split_ifs with h1 h2
      · linarith [hx.1]
      · rfl
      · exact False.elim (h2 hx.2.le)
    refine Tendsto.congr' hev.symm ?_
    have hcont : Continuous fun x : ℝ ↦
        (1 / 2 : ℝ) * x * Real.exp (-x) + |Real.sin (5 * Real.pi * x)| := by
      fun_prop
    refine ((hcont.tendsto (1 / 2)).mono_left nhdsWithin_le_nhds).trans_eq ?_
    have hsin : |Real.sin (5 * Real.pi * (1 / 2))| = 1 := by
      have hper := Real.sin_add_nat_mul_two_pi (Real.pi / 2) 1
      rw [show Real.pi / 2 + (1 : ℕ) * (2 * Real.pi) = 5 * Real.pi * (1 / 2) by
        push_cast; ring] at hper
      rw [hper, Real.sin_pi_div_two, abs_one]
    rw [hsin]
    dsimp only [L]
    ring_nf
  exact not_continuousAt_of_right_jump hne hlim

/-- Jump discontinuity of `piecewiseFunc` at `x = 3 / 2`. -/
theorem not_continuousAt_piecewiseFunc_three_halves :
    ¬ ContinuousAt piecewiseFunc (3 / 2) := by
  have hf_val : piecewiseFunc (3 / 2) = (3 / 4 : ℝ) * Real.exp (-(3 / 2)) + 1 := by
    rw [piecewiseFunc_def]
    simp only [show ¬ ((3 / 2 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte, le_refl]
    have hsin : |Real.sin (5 * Real.pi * (3 / 2))| = 1 := by
      have hper := Real.sin_add_nat_mul_two_pi (3 * Real.pi / 2) 3
      have harg : 3 * Real.pi / 2 + (3 : ℕ) * (2 * Real.pi) = 5 * Real.pi * (3 / 2) := by
        push_cast
        ring
      have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_two]
      rw [harg] at hper
      rw [hper, hsin3, abs_neg, abs_one]
    rw [hsin]
    ring
  have hne : piecewiseFunc (3 / 2) ≠ 0 := by
    rw [hf_val]
    have hexp : 0 < Real.exp (-(3 / 2 : ℝ)) := Real.exp_pos _
    linarith
  have hlim : Tendsto piecewiseFunc (𝓝[>] (3 / 2)) (𝓝 0) := by
    have hev : piecewiseFunc =ᶠ[𝓝[>] (3 / 2)]
        fun x : ℝ ↦ Real.log (x - 1) / Real.log 2 - Real.cos (2 * Real.pi * x) := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 3 / 2 < x) ↦ ?_
      rw [piecewiseFunc_def]
      split_ifs with h1 h2
      · linarith
      · linarith
      · rfl
    refine Tendsto.congr' hev.symm ?_
    have hcontAt : ContinuousAt
        (fun x : ℝ ↦ Real.log (x - 1) / Real.log 2 - Real.cos (2 * Real.pi * x)) (3 / 2) := by
      refine ContinuousAt.sub ?_ (by fun_prop)
      exact ((Real.continuousAt_log (by norm_num)).comp (by fun_prop)).div_const _
    refine (hcontAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq ?_
    have hlog : Real.log ((3 / 2 : ℝ) - 1) / Real.log 2 = -1 := by
      rw [show (3 / 2 : ℝ) - 1 = 2⁻¹ by norm_num, Real.log_inv]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlog2]
    have hcos : Real.cos (2 * Real.pi * (3 / 2)) = -1 := by
      rw [show (2 : ℝ) * Real.pi * (3 / 2) = Real.pi + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_pi]
    rw [hlog, hcos]
    norm_num
  exact not_continuousAt_of_right_jump hne hlim

/-- Jump discontinuity of `spectralBiasFunc` at `x = 0`. -/
theorem not_continuousAt_spectralBiasFunc_zero : ¬ ContinuousAt spectralBiasFunc 0 := by
  have hf0 : spectralBiasFunc 0 = 5 := by
    rw [spectralBiasFunc_def]
    simp
  have hlim : Tendsto spectralBiasFunc (𝓝[>] 0) (𝓝 1) := by
    have hev : spectralBiasFunc =ᶠ[𝓝[>] 0] fun x : ℝ ↦ Real.cos (10 * x) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦ by
        have h1 : ¬ x ≤ 0 := not_le.mpr hx
        simp [spectralBiasFunc_def, h1]
    refine Tendsto.congr' hev.symm ?_
    have hcont : Continuous fun x : ℝ ↦ Real.cos (10 * x) := by fun_prop
    refine ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq ?_
    simp
  exact not_continuousAt_of_right_jump (by rw [hf0]; norm_num) hlim

end Papers.arxiv_2410_04096

end
