module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sommariva, M. Vianello, "Random sampling
   and polynomial-free interpolation by Generalized MultiQuadrics", arXiv:2404.10117,
   https://arxiv.org/abs/2404.10117. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Complex Branch Point and 1D Ray Analytic-Order Contradiction for GMQs

Complex branch-point analysis along the real ray $y \mapsto y \cdot z_\ast(k, \varepsilon)$
as $y \to 1^-$ for generalized multiquadrics $\phi(r) = (1 + (\varepsilon r)^{2k})^\beta$.
At the branch point $z_\ast(k, \varepsilon) = \varepsilon^{-1} e^{i\pi/(2k)}$, the polynomial
$1 + (\varepsilon z)^{2k}$ has a simple zero and evaluates to $1 - y^{2k}$ along the ray.
Comparing leading $(1 - y)^r$ asymptotics as $y \to 1^-$ rules out both linear and quadratic
relations among $(1 + (\varepsilon z)^{2k})^\beta$ and functions analytic at
$z_\ast(k, \varepsilon)$ for all $\beta \notin \mathbb{N}$ with $\beta > 0$ (covering rational
half-integers, general non-integer rationals, and irrationals uniformly).

## Main declarations

* `Papers.arxiv_2404_10117.gmqBranchPoint`, `Papers.arxiv_2404_10117.gmqBranchPoint_def`,
  `Papers.arxiv_2404_10117.gmqBranchPoint_ne_zero`,
  `Papers.arxiv_2404_10117.norm_gmqBranchPoint`, `Papers.arxiv_2404_10117.gmqBranchPoint_pow`,
  `Papers.arxiv_2404_10117.gmqBranchPoint_ray_pow`: the branch point $z_\ast(k, \varepsilon)$,
  its norm, nonvanishing, root identity, and evaluation along the ray
  $y \cdot z_\ast(k, \varepsilon)$.
* `Papers.arxiv_2404_10117.analyticAt_eq_top_of_eventually_ray_zero`: an analytic function
  vanishing along a ray $y \cdot z_0$ ($z_0 \ne 0$) as $y \to 1^-$ has infinite analytic order
  at $z_0$.
* `Papers.arxiv_2404_10117.tendsto_analyticAt_div_one_sub_pow`: an analytic function of finite
  order $s \in \mathbb{N}$ at $z_0 \ne 0$ satisfies $f(y z_0) / (1 - y)^s \to c \ne 0$ as
  $y \to 1^-$.
* `Papers.arxiv_2404_10117.tendsto_one_sub_pow_cpow_div`:
  $(1 - y^{2k})^r / (1 - y)^r \to (2k)^r$ as $y \to 1^-$.
* `Papers.arxiv_2404_10117.false_of_two_terms_rpow_asymp`,
  `Papers.arxiv_2404_10117.false_of_three_terms_rpow_asymp`: two-term and three-term asymptotic
  contradiction lemmas along $y \to 1^-$ for distinct real exponents.
* `Papers.arxiv_2404_10117.false_of_analytic_gmqBranchPoint_ray`,
  `Papers.arxiv_2404_10117.false_of_analytic_gmqBranchPoint_ray_sq`,
  `Papers.arxiv_2404_10117.false_of_analytic_linear_gmqBranchPoint_ray`,
  `Papers.arxiv_2404_10117.not_analyticAt_gmqComplexRay_branchPoint`: quadratic and linear ray
  impossibility theorems at $z_\ast(k, \varepsilon)$ and non-analyticity of
  $z \mapsto (1 + (\varepsilon z)^{2k})^\beta$ at $z_\ast(k, \varepsilon)$.

## Source correspondence

`main.tex`, Section 2 (`lines 151–214`):
* Branch point $z_\ast(\varepsilon) = \varepsilon^{-1} e^{i\pi/(2k)}$ (`lines 151–155`):
  `Papers.arxiv_2404_10117.gmqBranchPoint`, `Papers.arxiv_2404_10117.gmqBranchPoint_def`,
  `Papers.arxiv_2404_10117.gmqBranchPoint_ne_zero`,
  `Papers.arxiv_2404_10117.norm_gmqBranchPoint`, `Papers.arxiv_2404_10117.gmqBranchPoint_pow`,
  `Papers.arxiv_2404_10117.gmqBranchPoint_ray_pow`,
  `Papers.arxiv_2404_10117.not_analyticAt_gmqComplexRay_branchPoint`.
* Ray order contradiction for rational and irrational $\beta$ (`lines 194–214`):
  `Papers.arxiv_2404_10117.analyticAt_eq_top_of_eventually_ray_zero`,
  `Papers.arxiv_2404_10117.tendsto_analyticAt_div_one_sub_pow`,
  `Papers.arxiv_2404_10117.tendsto_one_sub_pow_cpow_div`,
  `Papers.arxiv_2404_10117.false_of_two_terms_rpow_asymp`,
  `Papers.arxiv_2404_10117.false_of_three_terms_rpow_asymp`,
  `Papers.arxiv_2404_10117.false_of_analytic_gmqBranchPoint_ray`,
  `Papers.arxiv_2404_10117.false_of_analytic_gmqBranchPoint_ray_sq`,
  `Papers.arxiv_2404_10117.false_of_analytic_linear_gmqBranchPoint_ray`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2404_10117

/-! ### Complex branch point for generalized multiquadrics -/

/-- The complex branch point $z_\ast(k, \varepsilon) = \varepsilon^{-1} e^{i\pi/(2k)}$
for the generalized multiquadric symbol $1 + (\varepsilon z)^{2k}$. -/
noncomputable def gmqBranchPoint (k : ℕ) (ε : ℝ) : ℂ :=
  ((ε⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * Real.pi / (2 * (k : ℂ)))

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqBranchPoint`. -/
theorem gmqBranchPoint_def (k : ℕ) (ε : ℝ) :
    gmqBranchPoint k ε =
      ((ε⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * Real.pi / (2 * (k : ℂ))) :=
  rfl

/-- For any $k \in \mathbb{N}$ and $\varepsilon > 0$, `Papers.arxiv_2404_10117.gmqBranchPoint k ε`
is nonzero. -/
theorem gmqBranchPoint_ne_zero (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    gmqBranchPoint k ε ≠ 0 := by
  rw [gmqBranchPoint_def]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hε.ne')) (Complex.exp_ne_zero _)

/-- For any $k \in \mathbb{N}$ and $\varepsilon > 0$, the norm of
`Papers.arxiv_2404_10117.gmqBranchPoint k ε` is $\varepsilon^{-1}$. -/
theorem norm_gmqBranchPoint (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ‖gmqBranchPoint k ε‖ = ε⁻¹ := by
  have hre : (Complex.I * (Real.pi : ℂ) / (2 * (k : ℂ))).re = 0 := by
    have hmul :
        Complex.I * (Real.pi : ℂ) / (2 * (k : ℂ)) =
          ((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [gmqBranchPoint_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hε), Complex.norm_exp, hre, Real.exp_zero, mul_one]

/-- For $1 \le k$ and $\varepsilon > 0$, `Papers.arxiv_2404_10117.gmqBranchPoint k ε` is a root of
$1 + (\varepsilon z)^{2k} = 0$. -/
theorem gmqBranchPoint_pow {k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hε : 0 < ε) :
    1 + ((ε : ℂ) * gmqBranchPoint k ε) ^ (2 * k) = 0 := by
  have hk_ne : (2 * (k : ℂ)) ≠ 0 := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hk_pos.ne')
  have hscale : (ε : ℂ) * gmqBranchPoint k ε =
      Complex.exp (Complex.I * Real.pi / (2 * (k : ℂ))) := by
    rw [gmqBranchPoint_def, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hε.ne',
      Complex.ofReal_one, one_mul]
  rw [hscale, ← Complex.exp_nat_mul]
  have harg : ((2 * k : ℕ) : ℂ) * (Complex.I * Real.pi / (2 * (k : ℂ))) = Real.pi * Complex.I := by
    push_cast
    rw [mul_div_cancel₀ _ hk_ne, mul_comm]
  rw [harg, Complex.exp_pi_mul_I]
  ring

/-- Along the real ray $y \mapsto y \cdot z_\ast(k, \varepsilon)$ for $1 \le k$ and
$\varepsilon > 0$, the polynomial $1 + (\varepsilon z)^{2k}$ evaluates to $1 - y^{2k}$. -/
theorem gmqBranchPoint_ray_pow {k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hε : 0 < ε) (y : ℝ) :
    1 + ((ε : ℂ) * ((y : ℂ) * gmqBranchPoint k ε)) ^ (2 * k) =
      ((1 - y ^ (2 * k) : ℝ) : ℂ) := by
  have hroot : ((ε : ℂ) * gmqBranchPoint k ε) ^ (2 * k) = -1 :=
    eq_neg_of_add_eq_zero_right (gmqBranchPoint_pow hk hε)
  have hmul :
      ((ε : ℂ) * ((y : ℂ) * gmqBranchPoint k ε)) ^ (2 * k) =
        (y : ℂ) ^ (2 * k) * ((ε : ℂ) * gmqBranchPoint k ε) ^ (2 * k) := by
    rw [mul_left_comm, mul_pow]
  rw [hmul, hroot]
  push_cast
  ring

/-! ### Ray analytic-order extraction and asymptotic contradiction along `𝓝[<] 1` -/

private lemma Ioo_zero_one_mem_nhdsLT : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
  Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin

private lemma one_sub_pow_pos_of_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {y : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) : 0 < 1 - y ^ (2 * k) :=
  sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))

private lemma tendsto_ray_nhdsNE {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    Filter.Tendsto (fun y : ℝ ↦ (y : ℂ) * z₀) (𝓝[<] (1 : ℝ)) (𝓝[≠] z₀) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous fun y : ℝ ↦ (y : ℂ) * z₀ :=
      Complex.continuous_ofReal.mul continuous_const
    simpa using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    change (y : ℂ) * z₀ ≠ z₀
    intro heq
    have hy1 : (y : ℂ) = 1 := by
      have : ((y : ℂ) - 1) * z₀ = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hz₀)
    have : y = 1 := Complex.ofReal_injective hy1
    exact hy.ne this

/-- If `f` is analytic at `z₀ ≠ 0` and vanishes along the ray `y ↦ (y : ℂ) * z₀` as
$y \to 1^-$, then `analyticOrderAt f z₀ = ⊤`. -/
theorem analyticAt_eq_top_of_eventually_ray_zero {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hz₀ : z₀ ≠ 0)
    (hray : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), f ((y : ℂ) * z₀) = 0) :
    analyticOrderAt f z₀ = ⊤ := by
  rw [analyticOrderAt_eq_top, ← hf.frequently_zero_iff_eventually_zero]
  exact (tendsto_ray_nhdsNE hz₀).frequently hray.frequently

/-- If `f` is analytic at `z₀ ≠ 0` with finite vanishing order `s : ℕ`, then
`f ((y : ℂ) * z₀) / ((1 - y : ℝ) ^ s : ℂ)` tends to a nonzero complex limit as $y \to 1^-$. -/
theorem tendsto_analyticAt_div_one_sub_pow {f : ℂ → ℂ} {z₀ : ℂ} {s : ℕ}
    (hf : AnalyticAt ℂ f z₀) (hz₀ : z₀ ≠ 0) (hs : analyticOrderAt f z₀ = s) :
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto (fun y : ℝ ↦ f ((y : ℂ) * z₀) / (((1 - y : ℝ) ^ s : ℝ) : ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 c) := by
  obtain ⟨g, hg, hg₀, hfg⟩ := hf.analyticOrderAt_eq_natCast.mp hs
  refine ⟨(-z₀) ^ s * g z₀, mul_ne_zero (pow_ne_zero s (neg_ne_zero.mpr hz₀)) hg₀, ?_⟩
  have hcont_ray : Filter.Tendsto (fun y : ℝ ↦ (y : ℂ) * z₀) (𝓝[<] (1 : ℝ)) (𝓝 z₀) :=
    (tendsto_ray_nhdsNE hz₀).mono_right nhdsWithin_le_nhds
  have hev : (fun y : ℝ ↦ f ((y : ℂ) * z₀) / (((1 - y : ℝ) ^ s : ℝ) : ℂ)) =ᶠ[𝓝[<] (1 : ℝ)]
      fun y : ℝ ↦ (-z₀) ^ s * g ((y : ℂ) * z₀) := by
    filter_upwards [hcont_ray.eventually hfg, self_mem_nhdsWithin] with y hy hylt
    have hsub_ne : (((1 - y : ℝ) ^ s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero s (sub_pos.mpr hylt).ne')
    have hfactor : ((y : ℂ) * z₀ - z₀) ^ s = (-z₀) ^ s * (((1 - y : ℝ) ^ s : ℝ) : ℂ) := by
      have hlin : (y : ℂ) * z₀ - z₀ = (-z₀) * ((1 - y : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hlin, mul_pow, Complex.ofReal_pow]
    rw [hy, smul_eq_mul, hfactor, mul_assoc, mul_comm (((1 - y : ℝ) ^ s : ℝ) : ℂ) (g _),
      ← mul_assoc, mul_div_cancel_right₀ _ hsub_ne]
  have hlim : Filter.Tendsto (fun y : ℝ ↦ (-z₀) ^ s * g ((y : ℂ) * z₀))
      (𝓝[<] (1 : ℝ)) (𝓝 ((-z₀) ^ s * g z₀)) :=
    (tendsto_const_nhds.mul (hg.continuousAt.tendsto.comp hcont_ray))
  exact hlim.congr' hev.symm

/-- For $1 \le k$ and any real exponent $r$, the ratio $(1 - y^{2k})^r / (1 - y)^r$ tends to
$(2k)^r$ as $y \to 1^-$. -/
theorem tendsto_one_sub_pow_cpow_div {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    Filter.Tendsto
      (fun y : ℝ ↦ (((1 - y ^ (2 * k) : ℝ) ^ r : ℝ) : ℂ) / (((1 - y : ℝ) ^ r : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (((2 * (k : ℝ)) ^ r : ℝ) : ℂ)) := by
  let S : ℝ → ℝ := fun y ↦ ∑ i ∈ Finset.range (2 * k), y ^ i
  have hev : (fun y : ℝ ↦ (((1 - y ^ (2 * k) : ℝ) ^ r : ℝ) : ℂ) / (((1 - y : ℝ) ^ r : ℝ) : ℂ))
      =ᶠ[𝓝[<] (1 : ℝ)] fun y : ℝ ↦ (((S y) ^ r : ℝ) : ℂ) := by
    filter_upwards [Ioo_zero_one_mem_nhdsLT] with y hy
    have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    have hgeom : 1 - y ^ (2 * k) = (1 - y) * S y := (mul_neg_geom_sum y (2 * k)).symm
    have hSpos : 0 < S y := by
      have hprod : 0 < (1 - y) * S y := hgeom ▸ one_sub_pow_pos_of_mem_Ioo hk hy
      exact pos_of_mul_pos_right hprod h1y.le
    have h1yr_ne : (((1 - y : ℝ) ^ r : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h1y r).ne'
    rw [hgeom, Real.mul_rpow h1y.le hSpos.le, Complex.ofReal_mul,
      mul_div_cancel_left₀ _ h1yr_ne]
  have hS_cont : Continuous S := by fun_prop
  have hS_one : S 1 = 2 * (k : ℝ) := by
    simp [S, two_mul]
  have hk_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
  have hrpow_cont : ContinuousAt (fun x : ℝ ↦ x ^ r) (S 1) :=
    Real.continuousAt_rpow_const (S 1) r (.inl (hS_one ▸ hk_ne))
  have hlim : Filter.Tendsto (fun y : ℝ ↦ (((S y) ^ r : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (((2 * (k : ℝ)) ^ r : ℝ) : ℂ)) := by
    have hcomp : Filter.Tendsto (fun y : ℝ ↦ (((S y) ^ r : ℝ) : ℂ))
        (𝓝 (1 : ℝ)) (𝓝 (((2 * (k : ℝ)) ^ r : ℝ) : ℂ)) := by
      simpa only [Function.comp_def, hS_one] using
        (Complex.continuous_ofReal.continuousAt.comp
          (hrpow_cont.comp hS_cont.continuousAt)).tendsto
    exact hcomp.mono_left nhdsWithin_le_nhds
  exact hlim.congr' hev.symm

private lemma tendsto_one_sub_rpow_zero {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun y : ℝ ↦ (((1 - y : ℝ) ^ δ : ℝ) : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hsub : Filter.Tendsto (fun y : ℝ ↦ (1 : ℝ) - y) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous fun y : ℝ ↦ (1 : ℝ) - y := continuous_const.sub continuous_id
    simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  exact (Complex.continuous_ofReal.tendsto 0).comp (hsub.rpow_const_nhds_zero hδ)

private lemma tendsto_div_one_sub_rpow_zero_of_lt {T : ℝ → ℂ} {r₀ r : ℝ} {c : ℂ}
    (hT : Filter.Tendsto (fun y : ℝ ↦ T y / (((1 - y : ℝ) ^ r : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 c))
    (hlt : r₀ < r) :
    Filter.Tendsto (fun y : ℝ ↦ T y / (((1 - y : ℝ) ^ r₀ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hev : (fun y : ℝ ↦ T y / (((1 - y : ℝ) ^ r₀ : ℝ) : ℂ)) =ᶠ[𝓝[<] (1 : ℝ)]
      fun y : ℝ ↦ (T y / (((1 - y : ℝ) ^ r : ℝ) : ℂ)) * (((1 - y : ℝ) ^ (r - r₀) : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hpos : 0 < 1 - y := sub_pos.mpr hy
    have hr_ne : (((1 - y : ℝ) ^ r : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos r).ne'
    have hadd : (((1 - y : ℝ) ^ r : ℝ) : ℂ) =
        (((1 - y : ℝ) ^ r₀ : ℝ) : ℂ) * (((1 - y : ℝ) ^ (r - r₀) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hpos, add_sub_cancel]
    calc
      T y / (((1 - y : ℝ) ^ r₀ : ℝ) : ℂ)
          = (T y / (((1 - y : ℝ) ^ r : ℝ) : ℂ)) *
              ((((1 - y : ℝ) ^ r : ℝ) : ℂ) / (((1 - y : ℝ) ^ r₀ : ℝ) : ℂ)) := by
            rw [div_mul_div_cancel₀ hr_ne]
      _ = (T y / (((1 - y : ℝ) ^ r : ℝ) : ℂ)) * (((1 - y : ℝ) ^ (r - r₀) : ℝ) : ℂ) := by
            rw [hadd, mul_div_cancel_left₀ _
              (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos r₀).ne')]
  have hlim : Filter.Tendsto
      (fun y : ℝ ↦ (T y / (((1 - y : ℝ) ^ r : ℝ) : ℂ)) * (((1 - y : ℝ) ^ (r - r₀) : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (c * 0)) :=
    hT.mul (tendsto_one_sub_rpow_zero (sub_pos.mpr hlt))
  simpa only [mul_zero] using hlim.congr' hev.symm

private lemma false_of_two_terms_rpow_asymp_lt {T₁ T₂ : ℝ → ℂ} {r₁ r₂ : ℝ} {c₁ c₂ : ℂ}
    (hsum : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), T₁ y + T₂ y = 0)
    (h₁ : Filter.Tendsto (fun y : ℝ ↦ T₁ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 c₁))
    (h₂ : Filter.Tendsto (fun y : ℝ ↦ T₂ y / (((1 - y : ℝ) ^ r₂ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 c₂))
    (hc₁ : c₁ ≠ 0) (hlt : r₁ < r₂) : False := by
  have h₂_zero := tendsto_div_one_sub_rpow_zero_of_lt h₂ hlt
  have hsum_lim : Filter.Tendsto
      (fun y : ℝ ↦
        T₁ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ) + T₂ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (c₁ + 0)) := h₁.add h₂_zero
  have hzero_lim : Filter.Tendsto
      (fun y : ℝ ↦
        T₁ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ) + T₂ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsum] with y hy
    rw [← add_div, hy, zero_div]
  have hc₁_zero : c₁ + 0 = 0 := tendsto_nhds_unique hsum_lim hzero_lim
  exact hc₁ (by simpa using hc₁_zero)

/-- Two-term asymptotic contradiction along $y \to 1^-$: if $T_1(y) + T_2(y) = 0$ near $1^-$,
each $T_i(y) / (1 - y)^{r_i}$ has a nonzero limit, and $r_1 \ne r_2$, we obtain a contradiction. -/
theorem false_of_two_terms_rpow_asymp {T₁ T₂ : ℝ → ℂ} {r₁ r₂ : ℝ} {c₁ c₂ : ℂ}
    (hsum : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), T₁ y + T₂ y = 0)
    (h₁ : Filter.Tendsto (fun y : ℝ ↦ T₁ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 c₁))
    (h₂ : Filter.Tendsto (fun y : ℝ ↦ T₂ y / (((1 - y : ℝ) ^ r₂ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 c₂))
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hr : r₁ ≠ r₂) : False := by
  rcases hr.lt_or_gt with hlt | hgt
  · exact false_of_two_terms_rpow_asymp_lt hsum h₁ h₂ hc₁ hlt
  · exact false_of_two_terms_rpow_asymp_lt
      (hsum.mono fun y hy ↦ by rw [add_comm]; exact hy) h₂ h₁ hc₂ hgt

private lemma false_of_three_terms_rpow_asymp_fst {T₁ T₂ T₃ : ℝ → ℂ} {r₁ r₂ r₃ : ℝ} {c₁ c₂ c₃ : ℂ}
    (hsum : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), T₁ y + T₂ y + T₃ y = 0)
    (h₁ : Filter.Tendsto (fun y : ℝ ↦ T₁ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 c₁))
    (h₂ : Filter.Tendsto (fun y : ℝ ↦ T₂ y / (((1 - y : ℝ) ^ r₂ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 c₂))
    (h₃ : Filter.Tendsto (fun y : ℝ ↦ T₃ y / (((1 - y : ℝ) ^ r₃ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 c₃))
    (hc₁ : c₁ ≠ 0) (h12 : r₁ < r₂) (h13 : r₁ < r₃) : False := by
  have h₂_zero := tendsto_div_one_sub_rpow_zero_of_lt h₂ h12
  have h₃_zero := tendsto_div_one_sub_rpow_zero_of_lt h₃ h13
  have hsum_lim : Filter.Tendsto
      (fun y : ℝ ↦
        T₁ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ) + T₂ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ) +
          T₃ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (c₁ + 0 + 0)) := (h₁.add h₂_zero).add h₃_zero
  have hzero_lim : Filter.Tendsto
      (fun y : ℝ ↦
        T₁ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ) + T₂ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ) +
          T₃ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsum] with y hy
    rw [← add_div, ← add_div, hy, zero_div]
  have hc₁_zero : c₁ + 0 + 0 = 0 := tendsto_nhds_unique hsum_lim hzero_lim
  exact hc₁ (by simpa using hc₁_zero)

/-- Three-term asymptotic contradiction along $y \to 1^-$: if $T_1(y) + T_2(y) + T_3(y) = 0$
near $1^-$, each $T_i(y) / (1 - y)^{r_i}$ has a nonzero limit, and $r_1, r_2, r_3$ are pairwise
distinct, we obtain a contradiction. -/
theorem false_of_three_terms_rpow_asymp {T₁ T₂ T₃ : ℝ → ℂ} {r₁ r₂ r₃ : ℝ} {c₁ c₂ c₃ : ℂ}
    (hsum : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), T₁ y + T₂ y + T₃ y = 0)
    (h₁ : Filter.Tendsto (fun y : ℝ ↦ T₁ y / (((1 - y : ℝ) ^ r₁ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 c₁))
    (h₂ : Filter.Tendsto (fun y : ℝ ↦ T₂ y / (((1 - y : ℝ) ^ r₂ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 c₂))
    (h₃ : Filter.Tendsto (fun y : ℝ ↦ T₃ y / (((1 - y : ℝ) ^ r₃ : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 c₃))
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃) (hr₂₃ : r₂ ≠ r₃) : False := by
  rcases hr₁₂.lt_or_gt with h12 | h21
  · rcases hr₁₃.lt_or_gt with h13 | h31
    · exact false_of_three_terms_rpow_asymp_fst hsum h₁ h₂ h₃ hc₁ h12 h13
    · exact false_of_three_terms_rpow_asymp_fst
        (hsum.mono fun y hy ↦ by linear_combination hy) h₃ h₁ h₂ hc₃ h31 (h31.trans h12)
  · rcases hr₂₃.lt_or_gt with h23 | h32
    · exact false_of_three_terms_rpow_asymp_fst
        (hsum.mono fun y hy ↦ by linear_combination hy) h₂ h₁ h₃ hc₂ h21 h23
    · exact false_of_three_terms_rpow_asymp_fst
        (hsum.mono fun y hy ↦ by linear_combination hy) h₃ h₁ h₂ hc₃ (h32.trans h21) h32

/-! ### Branch-point ray impossibility and non-analyticity -/

private lemma ne_nat_add_of_pos_of_ne_nat {β : ℝ} (hβ_pos : 0 < β)
    (hβ_notNat : ∀ m : ℕ, β ≠ (m : ℝ)) (s n : ℕ) : (s : ℝ) + β ≠ (n : ℝ) := by
  intro heq
  have hlt : (s : ℝ) < (n : ℝ) := by linarith
  have hnat : s < n := Nat.cast_lt.mp hlt
  have hβ : β = ((n - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hnat.le]
    linarith
  exact hβ_notNat (n - s) hβ

private lemma tendsto_mul_one_sub_pow_cpow_div {k : ℕ} {a : ℂ → ℂ} {z₀ : ℂ} {s : ℕ}
    {cₐ : ℂ} (hk : 1 ≤ k) (β : ℝ)
    (ha_lim : Filter.Tendsto (fun y : ℝ ↦ a ((y : ℂ) * z₀) / (((1 - y : ℝ) ^ s : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 cₐ)) :
    Filter.Tendsto
      (fun y : ℝ ↦
        (a ((y : ℂ) * z₀) * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ)) /
          (((1 - y : ℝ) ^ ((s : ℝ) + β) : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (cₐ * (((2 * (k : ℝ)) ^ β : ℝ) : ℂ))) := by
  have hev :
      (fun y : ℝ ↦
        (a ((y : ℂ) * z₀) * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ)) /
          (((1 - y : ℝ) ^ ((s : ℝ) + β) : ℝ) : ℂ)) =ᶠ[𝓝[<] (1 : ℝ)]
      fun y : ℝ ↦
        (a ((y : ℂ) * z₀) / (((1 - y : ℝ) ^ s : ℝ) : ℂ)) *
          ((((1 - y ^ (2 * k) : ℝ) ^ β : ℝ) : ℂ) / (((1 - y : ℝ) ^ β : ℝ) : ℂ)) := by
    filter_upwards [Ioo_zero_one_mem_nhdsLT] with y hy
    have h1y : 0 < 1 - y := sub_pos.mpr hy.2
    have h1yk : 0 < 1 - y ^ (2 * k) := one_sub_pow_pos_of_mem_Ioo hk hy
    rw [← Complex.ofReal_cpow h1yk.le β, Real.rpow_add h1y, Real.rpow_natCast,
      Complex.ofReal_mul, div_mul_div_comm]
  exact (ha_lim.mul (tendsto_one_sub_pow_cpow_div hk β)).congr' hev.symm

private lemma tendsto_const_mul_one_sub_pow_cpow_div {k : ℕ} (hk : 1 ≤ k) (c : ℂ) (r : ℝ) :
    Filter.Tendsto
      (fun y : ℝ ↦ (c * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (r : ℂ)) / (((1 - y : ℝ) ^ r : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (c * (((2 * (k : ℝ)) ^ r : ℝ) : ℂ))) := by
  have hev :
      (fun y : ℝ ↦ (c * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (r : ℂ)) / (((1 - y : ℝ) ^ r : ℝ) : ℂ))
      =ᶠ[𝓝[<] (1 : ℝ)]
      fun y : ℝ ↦
        c * ((((1 - y ^ (2 * k) : ℝ) ^ r : ℝ) : ℂ) / (((1 - y : ℝ) ^ r : ℝ) : ℂ)) := by
    filter_upwards [Ioo_zero_one_mem_nhdsLT] with y hy
    have h1yk := one_sub_pow_pos_of_mem_Ioo hk hy
    rw [← Complex.ofReal_cpow h1yk.le r, mul_div_assoc]
  exact (tendsto_const_nhds.mul (tendsto_one_sub_pow_cpow_div hk r)).congr' hev.symm

/-- Quadratic branch-point ray impossibility: for $1 \le k$, $\varepsilon > 0$, $\beta > 0$
with $\beta \notin \mathbb{N}$, $d \ne 0$, and $a, b$ analytic at $z_\ast(k, \varepsilon)$
with $a$ not identically vanishing near $z_\ast(k, \varepsilon)$, the relation
$d (1 - y^{2k})^{2\beta} = a(y z_\ast)(1 - y^{2k})^\beta + b(y z_\ast)$ cannot hold as
$y \to 1^-$. -/
theorem false_of_analytic_gmqBranchPoint_ray {k : ℕ} {ε β : ℝ} {d : ℂ} {a b : ℂ → ℂ}
    (hk : 1 ≤ k) (hε : 0 < ε) (hβ_pos : 0 < β) (hβ_notNat : ∀ m : ℕ, β ≠ (m : ℝ))
    (hd : d ≠ 0) (ha : AnalyticAt ℂ a (gmqBranchPoint k ε))
    (hb : AnalyticAt ℂ b (gmqBranchPoint k ε))
    (ha_ne : analyticOrderAt a (gmqBranchPoint k ε) ≠ ⊤)
    (heq : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ),
      d * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ ((2 * β : ℝ) : ℂ) =
        a ((y : ℂ) * gmqBranchPoint k ε) * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ) +
          b ((y : ℂ) * gmqBranchPoint k ε)) :
    False := by
  let z₀ := gmqBranchPoint k ε
  have hz₀ : z₀ ≠ 0 := gmqBranchPoint_ne_zero k hε
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp ha_ne
  obtain ⟨cₐ, hcₐ, ha_lim⟩ := tendsto_analyticAt_div_one_sub_pow ha hz₀ hs.symm
  let T_mid : ℝ → ℂ :=
    fun y ↦ a ((y : ℂ) * z₀) * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ)
  have hmid_lim := tendsto_mul_one_sub_pow_cpow_div hk β ha_lim
  have hc_mid : cₐ * (((2 * (k : ℝ)) ^ β : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero hcₐ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) β).ne')
  by_cases h2β : ∃ p : ℕ, 2 * β = (p : ℝ)
  · obtain ⟨p, hp⟩ := h2β
    let H : ℂ → ℂ := fun z ↦ d * (1 + ((ε : ℂ) * z) ^ (2 * k)) ^ p - b z
    have hH : AnalyticAt ℂ H z₀ :=
      (analyticAt_const.mul
        ((analyticAt_const.add (analyticAt_const.mul analyticAt_id |>.pow (2 * k))).pow p)).sub hb
    have hH_ray : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), H ((y : ℂ) * z₀) = T_mid y := by
      filter_upwards [heq, Ioo_zero_one_mem_nhdsLT] with y hy _
      have hpow_eq : (1 + ((ε : ℂ) * ((y : ℂ) * z₀)) ^ (2 * k)) ^ p =
          ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ ((2 * β : ℝ) : ℂ) := by
        rw [gmqBranchPoint_ray_pow hk hε y, hp, Complex.ofReal_natCast, Complex.cpow_natCast]
      dsimp only [H, T_mid]
      rw [hpow_eq, hy]
      ring
    by_cases hH_top : analyticOrderAt H z₀ = ⊤
    · have hH_zero : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), H ((y : ℂ) * z₀) = 0 :=
        ((tendsto_ray_nhdsNE hz₀).mono_right nhdsWithin_le_nhds).eventually
          (analyticOrderAt_eq_top.mp hH_top)
      have ha_zero : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), a ((y : ℂ) * z₀) = 0 := by
        filter_upwards [hH_zero, hH_ray, Ioo_zero_one_mem_nhdsLT] with y hy0 hyr hy
        have h1yk_ne : ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ) ≠ 0 :=
          (Complex.cpow_ne_zero_iff.mpr
            (.inl (Complex.ofReal_ne_zero.mpr (one_sub_pow_pos_of_mem_Ioo hk hy).ne')))
        have hmul0 : a ((y : ℂ) * z₀) * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ) = 0 :=
          hyr.symm.trans hy0
        exact (mul_eq_zero.mp hmul0).resolve_right h1yk_ne
      exact ha_ne (analyticAt_eq_top_of_eventually_ray_zero ha hz₀ ha_zero)
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hH_top
      obtain ⟨cH, hcH, hH_lim⟩ := tendsto_analyticAt_div_one_sub_pow hH hz₀ hm.symm
      have hH_neg_lim : Filter.Tendsto
          (fun y : ℝ ↦ (-H ((y : ℂ) * z₀)) / (((1 - y : ℝ) ^ (m : ℝ) : ℝ) : ℂ))
          (𝓝[<] (1 : ℝ)) (𝓝 (-cH)) := by
        simpa only [neg_div, Real.rpow_natCast] using hH_lim.neg
      exact false_of_two_terms_rpow_asymp
        (hH_ray.mono fun y hy ↦ by dsimp only [T_mid] at hy ⊢; rw [hy, add_neg_cancel])
        hmid_lim hH_neg_lim hc_mid (neg_ne_zero.mpr hcH)
        (ne_nat_add_of_pos_of_ne_nat hβ_pos hβ_notNat s m)
  · push Not at h2β
    let T₁ : ℝ → ℂ := fun y ↦ -(d * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ ((2 * β : ℝ) : ℂ))
    have hT₁_lim : Filter.Tendsto
        (fun y : ℝ ↦ T₁ y / (((1 - y : ℝ) ^ (2 * β) : ℝ) : ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 ((-d) * (((2 * (k : ℝ)) ^ (2 * β) : ℝ) : ℂ))) := by
      simpa only [T₁, neg_mul] using tendsto_const_mul_one_sub_pow_cpow_div hk (-d) (2 * β)
    have hc₁ : (-d) * (((2 * (k : ℝ)) ^ (2 * β) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hd)
        (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) (2 * β)).ne')
    by_cases hb_top : analyticOrderAt b z₀ = ⊤
    · have hb_zero : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), b ((y : ℂ) * z₀) = 0 :=
        ((tendsto_ray_nhdsNE hz₀).mono_right nhdsWithin_le_nhds).eventually
          (analyticOrderAt_eq_top.mp hb_top)
      have hsum : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), T₁ y + T_mid y = 0 := by
        filter_upwards [heq, hb_zero] with y hy hby
        dsimp only [T₁, T_mid]
        rw [hy, hby, add_zero, neg_add_cancel]
      have hne : 2 * β ≠ (s : ℝ) + β := fun heq_exp ↦ hβ_notNat s (by linarith)
      exact false_of_two_terms_rpow_asymp hsum hT₁_lim hmid_lim hc₁ hc_mid hne
    · obtain ⟨ν, hν⟩ := ENat.ne_top_iff_exists.mp hb_top
      obtain ⟨cb, hcb, hb_lim⟩ := tendsto_analyticAt_div_one_sub_pow hb hz₀ hν.symm
      have hb_rpow_lim : Filter.Tendsto
          (fun y : ℝ ↦ b ((y : ℂ) * z₀) / (((1 - y : ℝ) ^ (ν : ℝ) : ℝ) : ℂ))
          (𝓝[<] (1 : ℝ)) (𝓝 cb) := by
        simpa only [Real.rpow_natCast] using hb_lim
      have hsum : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), T₁ y + T_mid y + b ((y : ℂ) * z₀) = 0 := by
        filter_upwards [heq] with y hy
        dsimp only [T₁, T_mid]
        linear_combination -hy
      exact false_of_three_terms_rpow_asymp hsum hT₁_lim hmid_lim hb_rpow_lim hc₁ hc_mid hcb
        (fun heq_exp ↦ hβ_notNat s (by linarith))
        (h2β ν)
        (ne_nat_add_of_pos_of_ne_nat hβ_pos hβ_notNat s ν)

/-- Squared-power variant of `Papers.arxiv_2404_10117.false_of_analytic_gmqBranchPoint_ray`,
matching `(((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ)) ^ 2`. -/
theorem false_of_analytic_gmqBranchPoint_ray_sq {k : ℕ} {ε β : ℝ} {d : ℂ} {a b : ℂ → ℂ}
    (hk : 1 ≤ k) (hε : 0 < ε) (hβ_pos : 0 < β) (hβ_notNat : ∀ m : ℕ, β ≠ (m : ℝ))
    (hd : d ≠ 0) (ha : AnalyticAt ℂ a (gmqBranchPoint k ε))
    (hb : AnalyticAt ℂ b (gmqBranchPoint k ε))
    (ha_ne : analyticOrderAt a (gmqBranchPoint k ε) ≠ ⊤)
    (heq : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ),
      d * (((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ)) ^ 2 =
        a ((y : ℂ) * gmqBranchPoint k ε) * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ) +
          b ((y : ℂ) * gmqBranchPoint k ε)) :
    False := by
  refine false_of_analytic_gmqBranchPoint_ray hk hε hβ_pos hβ_notNat hd ha hb ha_ne ?_
  filter_upwards [heq] with y hy
  have hsq : ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ ((2 * β : ℝ) : ℂ) =
      (((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ)) ^ 2 := by
    push_cast
    exact Complex.cpow_nat_mul _ 2 (β : ℂ)
  rw [hsq, hy]

/-- Linear branch-point ray impossibility: for $1 \le k$, $\varepsilon > 0$,
$\beta \notin \mathbb{N}$, $c \ne 0$, and $g$ analytic at $z_\ast(k, \varepsilon)$, the relation
$c (1 - y^{2k})^\beta + g(y z_\ast) = 0$ cannot hold as $y \to 1^-$. -/
theorem false_of_analytic_linear_gmqBranchPoint_ray {k : ℕ} {ε β : ℝ} {c : ℂ} {g : ℂ → ℂ}
    (hk : 1 ≤ k) (hε : 0 < ε) (hβ_notNat : ∀ m : ℕ, β ≠ (m : ℝ))
    (hc : c ≠ 0) (hg : AnalyticAt ℂ g (gmqBranchPoint k ε))
    (heq : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ),
      c * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ) + g ((y : ℂ) * gmqBranchPoint k ε) = 0) :
    False := by
  let z₀ := gmqBranchPoint k ε
  have hz₀ : z₀ ≠ 0 := gmqBranchPoint_ne_zero k hε
  by_cases hg_top : analyticOrderAt g z₀ = ⊤
  · have hg_zero : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), g ((y : ℂ) * z₀) = 0 :=
      ((tendsto_ray_nhdsNE hz₀).mono_right nhdsWithin_le_nhds).eventually
        (analyticOrderAt_eq_top.mp hg_top)
    have hbot : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), False := by
      filter_upwards [heq, hg_zero, Ioo_zero_one_mem_nhdsLT] with y hy hgy hyIoo
      have hpow_ne : ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr
          (.inl (Complex.ofReal_ne_zero.mpr (one_sub_pow_pos_of_mem_Ioo hk hyIoo).ne'))
      have hmul0 : c * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ) = 0 := by
        rwa [hgy, add_zero] at hy
      exact hc ((mul_eq_zero.mp hmul0).resolve_right hpow_ne)
    exact hbot.exists.elim fun _ ↦ id
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hg_top
    obtain ⟨cg, hcg, hg_lim⟩ := tendsto_analyticAt_div_one_sub_pow hg hz₀ hm.symm
    have hg_rpow_lim : Filter.Tendsto
        (fun y : ℝ ↦ g ((y : ℂ) * z₀) / (((1 - y : ℝ) ^ (m : ℝ) : ℝ) : ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 cg) := by
      simpa only [Real.rpow_natCast] using hg_lim
    let T₁ : ℝ → ℂ := fun y ↦ c * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ)
    have hT₁_lim : Filter.Tendsto
        (fun y : ℝ ↦ T₁ y / (((1 - y : ℝ) ^ β : ℝ) : ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 (c * (((2 * (k : ℝ)) ^ β : ℝ) : ℂ))) :=
      tendsto_const_mul_one_sub_pow_cpow_div hk c β
    have hc₁ : c * (((2 * (k : ℝ)) ^ β : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero hc (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) β).ne')
    exact false_of_two_terms_rpow_asymp heq hT₁_lim hg_rpow_lim hc₁ hcg (hβ_notNat m)

/-- For $1 \le k$, $\varepsilon > 0$, and $\beta \notin \mathbb{N}$, the complex extension
$z \mapsto (1 + (\varepsilon z)^{2k})^\beta$ is not analytic at
`Papers.arxiv_2404_10117.gmqBranchPoint k ε`. -/
theorem not_analyticAt_gmqComplexRay_branchPoint {k : ℕ} {ε β : ℝ}
    (hk : 1 ≤ k) (hε : 0 < ε) (hβ_notNat : ∀ m : ℕ, β ≠ (m : ℝ)) :
    ¬ AnalyticAt ℂ (fun z : ℂ ↦ (1 + ((ε : ℂ) * z) ^ (2 * k)) ^ (β : ℂ))
        (gmqBranchPoint k ε) := by
  intro han
  refine false_of_analytic_linear_gmqBranchPoint_ray hk hε hβ_notNat one_ne_zero han.neg ?_
  filter_upwards with y
  simp only [Pi.neg_apply, one_mul, gmqBranchPoint_ray_pow hk hε y]
  ring

end Papers.arxiv_2404_10117
