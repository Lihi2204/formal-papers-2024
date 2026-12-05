module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yong Long, "Boundary behavior of
   alppha-harmonic functions and their Riesz-Fejer inequalities", arXiv:2410.12137,
   https://arxiv.org/abs/2410.12137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12137.Defs
public import Papers.arxiv_2410_12137.Preliminaries
public import Papers.arxiv_2410_12137.KernelProperties
public import Papers.arxiv_2410_12137.SeriesModes
public import Papers.arxiv_2410_12137.SeriesExpansion
public import Papers.arxiv_2410_12137.BoundaryBehavior
public import Papers.arxiv_2410_12137.DirichletUniqueness

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Riesz–Fejér Inequalities for $\alpha$-Harmonic Hardy Spaces (Theorem 1.5 and Theorem B)

This module formalizes Section 1.4 and the corresponding proofs in Section 3 of Bo-Yong Long's
paper *Boundary behavior of $\alpha$-harmonic functions and their Riesz-Fejér inequalities*
(`arXiv:2410.12137`):

1. **Theorem 1.5**: For $p > 1$, $-1 < \alpha \le 0$ with
   $\alpha + 2/p > 0$, and $u \in h_\alpha^p(\mathbb{D})$,
   $$\int_{-1}^1 |u(r e^{is})|^p \, dr \le C(\alpha, p)
     \int_0^{2\pi} |u(e^{i\theta})|^p \, d\theta$$
   for every $s \in [0, 2\pi]$, where
   $$C(\alpha, p) = \frac{2^{\alpha - 1} c_\alpha}{\pi}
     B\left(\frac{1}{2}\left(1 + \alpha + \frac{1}{p}\right),
       \frac{1}{2}\left(1 - \frac{1}{p}\right)\right) \sec^{p - 1}\left(\frac{\pi}{2p}\right).$$
2. **Theorem B (`\label{1.9}`, Melentijević–Božin)** and **asymptotic sharpness**: at
   $\alpha = 0$, $C(0, p) = \frac{1}{2}\sec^p(\pi/(2p))$ is sharp on $h^p(\mathbb{D})$, and
   $\lim_{\alpha \to 0^-} C(\alpha, p) = \frac{1}{2}\sec^p(\pi/(2p))$.

## Main declarations

* `Papers.arxiv_2410_12137.continuousAt_rieszFejerAlphaConst`,
  `Papers.arxiv_2410_12137.tendsto_rieszFejerAlphaConst_zero`: continuity of $C(\alpha, p)$ on
  $(-1, \infty)$ and convergence to $\frac{1}{2}\sec^p(\pi/(2p))$ as $\alpha \to 0^-$.
* `Papers.arxiv_2410_12137.rieszFejerTestFn`,
  `Papers.arxiv_2410_12137.rieszFejerTestFnComplex`: the Schur test function
  $h(e^{it}) = \mathrm{Re}((1 - e^{2it})^{-1/p})$ and its trigonometric formula.
* `Papers.arxiv_2410_12137.alphaPoissonIntegralReal_rieszFejerTestFn_le`: the radial Schur
  upper bound $0 \le P_\alpha^{\mathbb{R}}[h](r) \le (1 - r^2)^{-1/p}$ for $r \in (-1, 1)$
  (continued in `Papers.arxiv_2410_12137.RieszFejerBoundary` for Theorem 1.5 and Theorem B).

## Source correspondence

Source: `main.tex` (`arXiv:2410.12137`):
* Section 1.4 and Section 3 (`Proof of Theorem 1.5`, equation preceding
  `\label{3.14}`): `tendsto_rieszFejerAlphaConst_zero`, `rieszFejerTestFn`,
  `alphaPoissonIntegralReal_rieszFejerTestFn_le`.

## Formalization Notes

None for Theorem 1.5 or Theorem B.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2410_12137

open Complex Filter InnerProductSpace Metric MeasureTheory Real Set
open scoped ENNReal Nat Real Topology

/-! ### Continuity of $C(\alpha, p)$ and limit as $\alpha \to 0^-$ -/

/-- For every $p > 1$ and $\alpha > -1$, the Riesz–Fejér constant $a \mapsto C(a, p)$ is
continuous at $\alpha$. -/
theorem continuousAt_rieszFejerAlphaConst {p α : ℝ} (hp : 1 < p) (hα : -1 < α) :
    ContinuousAt (fun a : ℝ ↦ rieszFejerAlphaConst a p) α := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p_lt : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have hc_cont : ContinuousAt alphaNormConst α := by
    rw [show alphaNormConst = fun a : ℝ ↦ Real.Gamma (a / 2 + 1) ^ 2 / Real.Gamma (1 + a) from
      funext alphaNormConst_def]
    have h1 : ContinuousAt (fun a : ℝ ↦ Real.Gamma (a / 2 + 1)) α :=
      (Real.differentiableAt_Gamma (fun m ↦ by
        have : 0 < α / 2 + 1 := by linarith
        linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt.comp
        ((continuous_id.div_const 2).add continuous_const).continuousAt
    have h2 : ContinuousAt (fun a : ℝ ↦ Real.Gamma (1 + a)) α :=
      (Real.differentiableAt_Gamma (fun m ↦ by
        have : 0 < 1 + α := by linarith
        linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt.comp
        (continuous_const.add continuous_id).continuousAt
    have h2_ne : Real.Gamma (1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    exact (h1.pow 2).div h2 h2_ne
  have hbeta_cont : ContinuousAt
      (fun a : ℝ ↦ (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + a + 1 / p) : ℝ) : ℂ)
        (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re) α := by
    have hp_pos : 0 < 1 / p := by positivity
    have h_eq : ∀ᶠ a : ℝ in 𝓝 α,
        (Complex.betaIntegral (((1 / 2 : ℝ) * (1 + a + 1 / p) : ℝ) : ℂ)
          (((1 / 2 : ℝ) * (1 - 1 / p) : ℝ) : ℂ)).re =
        Real.Gamma ((1 / 2 : ℝ) * (1 + a + 1 / p)) * Real.Gamma ((1 / 2 : ℝ) * (1 - 1 / p)) /
          Real.Gamma ((1 / 2 : ℝ) * (1 + a + 1 / p) + (1 / 2 : ℝ) * (1 - 1 / p)) := by
      filter_upwards [Ioi_mem_nhds hα] with a ha
      have ha_gt : -1 < a := ha
      have ha1 : 0 < (1 / 2 : ℝ) * (1 + a + 1 / p) := by linarith
      have hb1 : 0 < (1 / 2 : ℝ) * (1 - 1 / p) := by linarith
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha1) (by simpa using hb1),
        ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [continuousAt_congr h_eq]
    have hg1 : ContinuousAt (fun a : ℝ ↦ Real.Gamma ((1 / 2 : ℝ) * (1 + a + 1 / p))) α :=
      (Real.differentiableAt_Gamma (fun m ↦ by
        have : 0 < (1 / 2 : ℝ) * (1 + α + 1 / p) := by linarith
        linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt.comp
        (continuous_const.mul
          ((continuous_const.add continuous_id).add continuous_const)).continuousAt
    have hg_den : ContinuousAt
        (fun a : ℝ ↦ Real.Gamma ((1 / 2 : ℝ) * (1 + a + 1 / p) + (1 / 2 : ℝ) * (1 - 1 / p))) α :=
      (Real.differentiableAt_Gamma (fun m ↦ by
        have : 0 < (1 / 2 : ℝ) * (1 + α + 1 / p) + (1 / 2 : ℝ) * (1 - 1 / p) := by linarith
        linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt.comp
        ((continuous_const.mul ((continuous_const.add continuous_id).add continuous_const)).add
          continuous_const).continuousAt
    have hg_den_ne :
        Real.Gamma ((1 / 2 : ℝ) * (1 + α + 1 / p) + (1 / 2 : ℝ) * (1 - 1 / p)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    exact (hg1.mul continuousAt_const).div hg_den hg_den_ne
  simp only [rieszFejerAlphaConst_def]
  have hpow2 : ContinuousAt (fun a : ℝ ↦ (2 : ℝ) ^ (a - 1)) α :=
    (Real.continuousAt_const_rpow two_ne_zero).comp
      (continuous_id.sub continuous_const).continuousAt
  exact (((hpow2.mul hc_cont).div_const π).mul hbeta_cont).mul continuousAt_const

/-- **Asymptotic convergence of $C(\alpha, p)$ as $\alpha \to 0^-$**: for every $p > 1$,
$$\lim_{\alpha \to 0^-} C(\alpha, p) = \frac{1}{2}\sec^p\left(\frac{\pi}{2p}\right).$$ -/
theorem tendsto_rieszFejerAlphaConst_zero {p : ℝ} (hp : 1 < p) :
    Tendsto (fun α : ℝ ↦ rieszFejerAlphaConst α p) (𝓝[<] 0)
      (𝓝 ((1 / 2 : ℝ) * (Real.cos (π / (2 * p))) ^ (-p))) := by
  have h1 : Tendsto (fun a : ℝ ↦ rieszFejerAlphaConst a p) (𝓝[<] 0)
      (𝓝 (rieszFejerAlphaConst 0 p)) :=
    (continuousAt_rieszFejerAlphaConst hp (by norm_num : (-1 : ℝ) < 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 0))
  rwa [rieszFejerAlphaConst_zero hp] at h1

/-! ### The Schur test function $h(z) = \mathrm{Re}((1 - z^2)^{-1/p})$ -/

/-- The complex-domain Schur test weight $h(z) = \mathrm{Re}((1 - z^2)^{-1/p})$
(Section 3, eq. following `\label{3.14}`). -/
def rieszFejerTestFnComplex (p : ℝ) (z : ℂ) : ℝ :=
  ((1 - z ^ 2) ^ (-(1 / p : ℂ))).re

/-- Unfolding lemma for `rieszFejerTestFnComplex`. -/
theorem rieszFejerTestFnComplex_def (p : ℝ) (z : ℂ) :
    rieszFejerTestFnComplex p z = ((1 - z ^ 2) ^ (-(1 / p : ℂ))).re :=
  rfl

/-- The Schur test weight function on $\mathbb{T}$ in angular coordinates:
$h(e^{it}) = \mathrm{Re}((1 - e^{2it})^{-1/p})$. -/
def rieszFejerTestFn (p t : ℝ) : ℝ :=
  ((1 - Complex.exp (2 * (t : ℂ) * Complex.I)) ^ (-(1 / p : ℂ))).re

/-- Unfolding lemma for `rieszFejerTestFn`. -/
theorem rieszFejerTestFn_def (p t : ℝ) :
    rieszFejerTestFn p t = ((1 - Complex.exp (2 * (t : ℂ) * Complex.I)) ^ (-(1 / p : ℂ))).re :=
  rfl

/-- Compatibility between `rieszFejerTestFn` and `rieszFejerTestFnComplex` on $\mathbb{T}$. -/
theorem rieszFejerTestFn_eq_complex (p t : ℝ) :
    rieszFejerTestFn p t = rieszFejerTestFnComplex p (circleMap 0 1 t) := by
  simp only [rieszFejerTestFn_def, rieszFejerTestFnComplex_def, circleMap, zero_add,
    Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
  congr 4
  ring

/-- On the real interval $(-1, 1)$, $h(r) = (1 - r^2)^{-1/p}$. -/
theorem rieszFejerTestFnComplex_ofReal {p r : ℝ} (hr : r ^ 2 < 1) :
    rieszFejerTestFnComplex p (r : ℂ) = (1 - r ^ 2) ^ (-(1 / p)) := by
  have h1r2 : 0 ≤ 1 - r ^ 2 := by linarith
  rw [rieszFejerTestFnComplex_def]
  have hcast : 1 - ((r : ℂ)) ^ 2 = ((1 - r ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hexp : -(1 / (p : ℂ)) = ((-(1 / p) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, hexp, ← Complex.ofReal_cpow h1r2, Complex.ofReal_re]

/-- Periodicity of `rieszFejerTestFn p` with period $\pi$. -/
theorem rieszFejerTestFn_add_pi (p t : ℝ) :
    rieszFejerTestFn p (t + π) = rieszFejerTestFn p t := by
  simp only [rieszFejerTestFn_def, Complex.ofReal_add]
  congr 3
  have harg : 2 * ((t : ℂ) + (π : ℂ)) * Complex.I =
      2 * (t : ℂ) * Complex.I + 2 * (π : ℂ) * Complex.I := by ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Explicit trigonometric formula for `rieszFejerTestFn p t` on $(0, \pi)$ (Section 3, eq.
following `\label{3.14}`): for $p > 1$ and $t \in (0, \pi)$,
$$h(e^{it}) = 2^{-1/p} (\sin t)^{-1/p} \cos\left(\frac{\pi}{2p} - \frac{t}{p}\right) > 0.$$ -/
theorem rieszFejerTestFn_eq_sin_cos {p t : ℝ} (hp : 1 < p) (ht0 : 0 < t) (htπ : t < π) :
    rieszFejerTestFn p t =
      (2 : ℝ) ^ (-(1 / p)) * (Real.sin t) ^ (-(1 / p)) * Real.cos (π / (2 * p) - t / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have h2sin_pos : 0 < 2 * Real.sin t := by positivity
  have hfac : 1 - Complex.exp (2 * (t : ℂ) * Complex.I) =
      ((2 * Real.sin t : ℝ) : ℂ) * Complex.exp (((t - π / 2 : ℝ) : ℂ) * Complex.I) := by
    have h2t : 2 * (t : ℂ) * Complex.I = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h2t, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    have hcos2 : Real.cos (2 * t) = 1 - 2 * (Real.sin t) ^ 2 := by
      rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq t]
    have hsin2 : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
    apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.one_im,
        Complex.add_im, Complex.mul_im, hcos2, hsin2] <;> ring
  have hmul_cpow :
      (((2 * Real.sin t : ℝ) : ℂ) * Complex.exp (((t - π / 2 : ℝ) : ℂ) * Complex.I)) ^
        (-(1 / (p : ℂ))) =
      ((2 * Real.sin t : ℝ) : ℂ) ^ (-(1 / (p : ℂ))) *
        (Complex.exp (((t - π / 2 : ℝ) : ℂ) * Complex.I)) ^ (-(1 / (p : ℂ))) := by
    have hne1 : ((2 * Real.sin t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2sin_pos.ne'
    have hne2 : Complex.exp (((t - π / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hne1 hne2),
      Complex.cpow_def_of_ne_zero hne1, Complex.cpow_def_of_ne_zero hne2,
      Complex.log_ofReal_mul h2sin_pos hne2, Complex.ofReal_log h2sin_pos.le,
      add_mul, Complex.exp_add]
  have hexp_cpow :
      (Complex.exp (((t - π / 2 : ℝ) : ℂ) * Complex.I)) ^ (-(1 / (p : ℂ))) =
        Complex.exp (((t - π / 2 : ℝ) : ℂ) * Complex.I * -(1 / (p : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp; linarith) (by simp; linarith)]
  rw [rieszFejerTestFn_def, hfac, hmul_cpow, hexp_cpow]
  have hexp_re :
      (Complex.exp (((t - π / 2 : ℝ) : ℂ) * Complex.I * -(1 / (p : ℂ)))).re =
        Real.cos (π / (2 * p) - t / p) := by
    have harg : ((t - π / 2 : ℝ) : ℂ) * Complex.I * -(1 / (p : ℂ)) =
        ((π / (2 * p) - t / p : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hp0.ne']; ring
    rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  have hcpow_real : (((2 * Real.sin t : ℝ) : ℂ) ^ (-(1 / (p : ℂ)))) =
      (((2 * Real.sin t) ^ (-(1 / p)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow h2sin_pos.le]
  rw [hcpow_real, Complex.re_ofReal_mul, hexp_re, Real.mul_rpow two_pos.le hsin_pos.le]

/-- Positivity and lower bound for `rieszFejerTestFn p t` on $(0, \pi)$:
$h(e^{it}) \ge 2^{-1/p} (\sin t)^{-1/p} \cos(\pi / (2p)) > 0$. -/
theorem rieszFejerTestFn_ge_of_mem_Ioo {p t : ℝ} (hp : 1 < p) (ht0 : 0 < t) (htπ : t < π) :
    (2 : ℝ) ^ (-(1 / p)) * (Real.sin t) ^ (-(1 / p)) * Real.cos (π / (2 * p)) ≤
      rieszFejerTestFn p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  rw [rieszFejerTestFn_eq_sin_cos hp ht0 htπ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total (t / p) (π / (2 * p)) with hle | hge
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hle)
      (by
        have : π / (2 * p) < π / 2 :=
          div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
        linarith [div_nonneg ht0.le hp0.le])
      (sub_le_self _ (div_nonneg ht0.le hp0.le))
  · have hcos_symm : Real.cos (π / (2 * p) - t / p) = Real.cos (t / p - π / (2 * p)) := by
      rw [← Real.cos_neg]; congr 1; ring
    rw [hcos_symm]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr hge) ?_ ?_
    · have : t / p < π / p := div_lt_div_of_pos_right htπ hp0
      have : π / p < π := div_lt_self Real.pi_pos hp
      linarith [div_pos Real.pi_pos (mul_pos two_pos hp0)]
    · have : t / p < π / p := div_lt_div_of_pos_right htπ hp0
      have : π / p = 2 * (π / (2 * p)) := by ring
      linarith

/-- Strict positivity of `rieszFejerTestFn p t` for $t \in (0, \pi)$ and $p > 1$. -/
theorem rieszFejerTestFn_pos_of_mem_Ioo {p t : ℝ} (hp : 1 < p) (ht0 : 0 < t) (htπ : t < π) :
    0 < rieszFejerTestFn p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hcos_pos : 0 < Real.cos (π / (2 * p)) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨?_, ?_⟩
    · have : 0 < π / (2 * p) := div_pos Real.pi_pos (mul_pos two_pos hp0)
      have : 0 < π / 2 := half_pos Real.pi_pos
      linarith
    · rw [div_lt_div_iff₀ (mul_pos two_pos hp0) two_pos]
      nlinarith [Real.pi_pos]
  exact lt_of_lt_of_le (by positivity) (rieszFejerTestFn_ge_of_mem_Ioo hp ht0 htπ)

/-- Upper bound for `rieszFejerTestFn p t` on $(0, \pi)$:
$h(e^{it}) \le 2^{-1/p} (\sin t)^{-1/p}$. -/
theorem rieszFejerTestFn_le_sin_rpow {p t : ℝ} (hp : 1 < p) (ht0 : 0 < t) (htπ : t < π) :
    rieszFejerTestFn p t ≤ (2 : ℝ) ^ (-(1 / p)) * (Real.sin t) ^ (-(1 / p)) := by
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  rw [rieszFejerTestFn_eq_sin_cos hp ht0 htπ]
  exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)

/-- Interval integrability of `rieszFejerTestFn p` on $[0, 2\pi]$ for every $p > 1$. -/
theorem intervalIntegrable_rieszFejerTestFn {p : ℝ} (hp : 1 < p) :
    IntervalIntegrable (rieszFejerTestFn p) volume 0 (2 * π) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p_lt : 1 / p < 1 := (div_lt_one hp0).mpr hp
  have hexp_gt : -1 < -(1 / p) := by linarith
  have hmeas : Measurable (rieszFejerTestFn p) := by
    unfold rieszFejerTestFn
    fun_prop
  have hint_half : IntervalIntegrable (rieszFejerTestFn p) volume 0 (π / 2) := by
    have hrpow : IntervalIntegrable (fun t : ℝ ↦
        (2 : ℝ) ^ (-(1 / p)) * ((2 / π) ^ (-(1 / p)) * t ^ (-(1 / p)))) volume 0 (π / 2) :=
      ((intervalIntegral.intervalIntegrable_rpow' hexp_gt).const_mul _).const_mul _
    refine hrpow.mono_fun' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le (half_pos Real.pi_pos).le] at ht
    have ht0 : 0 < t := ht.1
    have htπ2 : t ≤ π / 2 := ht.2
    have htπ : t < π := lt_of_le_of_lt htπ2 (half_lt_self Real.pi_pos)
    dsimp only
    rw [Real.norm_of_nonneg (rieszFejerTestFn_pos_of_mem_Ioo hp ht0 htπ).le]
    refine (rieszFejerTestFn_le_sin_rpow hp ht0 htπ).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hjordan : 2 / π * t ≤ Real.sin t := Real.mul_le_sin ht0.le htπ2
    have h2pit_pos : 0 < 2 / π * t := by positivity
    have hexp_nonpos : -(1 / p) ≤ 0 := by
      have : 0 ≤ 1 / p := by positivity
      linarith
    calc (Real.sin t) ^ (-(1 / p))
        ≤ (2 / π * t) ^ (-(1 / p)) :=
          Real.rpow_le_rpow_of_nonpos h2pit_pos hjordan hexp_nonpos
      _ = (2 / π) ^ (-(1 / p)) * t ^ (-(1 / p)) :=
          Real.mul_rpow (by positivity) ht0.le
  have hint_pi : IntervalIntegrable (rieszFejerTestFn p) volume 0 π := by
    refine hint_half.trans ?_
    have hpi_sub : π - π / 2 = π / 2 := by ring
    have hcomp : IntervalIntegrable (fun t : ℝ ↦ rieszFejerTestFn p (π - t)) volume (π / 2) π := by
      have h := (hint_half.comp_sub_left π).symm
      simpa [hpi_sub] using h
    have hcongr : ∀ t ∈ Ioc (π / 2) π, rieszFejerTestFn p (π - t) = rieszFejerTestFn p t := by
      intro t ht
      by_cases ht_eq_pi : t = π
      · subst ht_eq_pi
        simp [rieszFejerTestFn_def]
      · have ht0 : 0 < t := lt_of_lt_of_le (half_pos Real.pi_pos) ht.1.le
        have htπ : t < π := lt_of_le_of_ne ht.2 ht_eq_pi
        have hs0 : 0 < π - t := sub_pos.mpr htπ
        have hsπ : π - t < π := by linarith
        rw [rieszFejerTestFn_eq_sin_cos hp hs0 hsπ, rieszFejerTestFn_eq_sin_cos hp ht0 htπ,
          Real.sin_pi_sub]
        congr 1
        have hcos_arg : π / (2 * p) - (π - t) / p = -(π / (2 * p) - t / p) := by
          field_simp [hp0.ne']; ring
        rw [hcos_arg, Real.cos_neg]
    exact ⟨hcomp.1.congr_fun hcongr measurableSet_Ioc,
      hcomp.2.congr_fun (fun t ht ↦ by
        exfalso; linarith [ht.1, ht.2, Real.pi_pos]) measurableSet_Ioc⟩
  have hint_2pi : IntervalIntegrable (rieszFejerTestFn p) volume π (2 * π) := by
    have hadd : IntervalIntegrable (fun t : ℝ ↦ rieszFejerTestFn p (t - π)) volume π (2 * π) := by
      simpa [← two_mul] using hint_pi.comp_sub_right π
    have hcongr : ∀ t : ℝ, rieszFejerTestFn p (t - π) = rieszFejerTestFn p t := by
      intro t
      have heq : t = (t - π) + π := by ring
      conv_rhs => rw [heq, rieszFejerTestFn_add_pi]
    exact ⟨hadd.1.congr_fun (fun t _ ↦ hcongr t) measurableSet_Ioc,
      hadd.2.congr_fun (fun t _ ↦ hcongr t) measurableSet_Ioc⟩
  exact hint_pi.trans hint_2pi

/-- Circle integrability of the complexified Schur test function on $\mathbb{T}$. -/
theorem circleIntegrable_rieszFejerTestFnComplex {p : ℝ} (hp : 1 < p) :
    CircleIntegrable (fun ζ : ℂ ↦ (rieszFejerTestFnComplex p ζ : ℂ)) 0 1 := by
  rw [CircleIntegrable]
  have hfun : (fun θ : ℝ ↦ (rieszFejerTestFnComplex p (circleMap 0 1 θ) : ℂ)) =
      fun θ : ℝ ↦ (rieszFejerTestFn p θ : ℂ) := by
    ext θ; rw [rieszFejerTestFn_eq_complex]
  rw [hfun]
  have hint := intervalIntegrable_rieszFejerTestFn hp
  exact ⟨hint.1.ofReal, hint.2.ofReal⟩

/-! ### Schur test upper bound $P_\alpha[h](r) \le (1 - r^2)^{-1/p}$ -/

private lemma ascPochhammer_eval_pos (x : ℝ) (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma ascPochhammer_eval_nonneg (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma ascPochhammer_eval_eq_gamma_div_gamma (x : ℝ) (hx : 0 < x) (m : ℕ) :
    (ascPochhammer ℝ m).eval x = Real.Gamma (x + (m : ℝ)) / Real.Gamma x := by
  have hGx : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  induction m with
  | zero => simp [div_self hGx]
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) m])]
    field_simp [hGx]

private lemma neg_one_pow_mul_ringChoose_neg_complex' (b : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * Ring.choose (-b) n = (ascPochhammer ℂ n).eval b / (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1_ne : ((n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
    have hprev : (-1 : ℂ) ^ n * Ring.choose (-b) n * (n ! : ℂ) = (ascPochhammer ℂ n).eval b :=
      (eq_div_iff hn_ne).mp ih
    have hchoose : ((n + 1 : ℕ) : ℂ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff hn1_ne, pow_succ, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℂ) ^ n * (n ! : ℂ) * (-hchoose) + (b + (n : ℂ)) * hprev

private lemma hasSum_one_sub_cpow_neg' (b : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval b / (n ! : ℂ) * z ^ n) ((1 - z) ^ (-b)) := by
  have hz_ball : -z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hz
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hz_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul z, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg_complex']

private lemma integral_exp_int_mul_I_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..2 * π, Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I) = 0 := by
  have hc_ne : (k : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun x : ℝ ↦ Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) / ((k : ℂ) * Complex.I))
        (Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ (k : ℂ) * (x : ℂ) * Complex.I) ((k : ℂ) * Complex.I) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt.const_mul (k : ℂ)).mul_const Complex.I)
    have h2 := ((Complex.hasDerivAt_exp _).comp t h1).div_const ((k : ℂ) * Complex.I)
    rwa [mul_div_cancel_right₀ _ hc_ne] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hexp2pi : Complex.exp ((k : ℂ) * (2 * (π : ℂ)) * Complex.I) = 1 := by
    have harg : (k : ℂ) * (2 * (π : ℂ)) * Complex.I = (k : ℂ) * (2 * (π : ℂ) * Complex.I) := by ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  push_cast
  simp [hexp2pi]

private lemma alphaPoissonIntegral_monomial_ofReal {α : ℝ} (hα : -1 < α) (n : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    alphaPoissonIntegral α (fun ζ : ℂ ↦ ζ ^ n) (r : ℂ) =
      ((alphaNormConst α * ((ascPochhammer ℝ n).eval (α / 2 + 1) / (n ! : ℝ)) *
        ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (r ^ 2) *
        r ^ n : ℝ) : ℂ) := by
  let s : ℝ := α / 2 + 1
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  let d : ℕ → ℝ := fun k ↦ (ascPochhammer ℝ k).eval s / (k ! : ℝ)
  have hd_nonneg : ∀ k : ℕ, 0 ≤ d k := fun k ↦
    div_nonneg (ascPochhammer_eval_nonneg s hs_pos.le k) (Nat.cast_nonneg _)
  have hd_cast : ∀ k : ℕ, (d k : ℂ) = (ascPochhammer ℂ k).eval (s : ℂ) / (k ! : ℂ) := by
    intro k; dsimp only [d]; push_cast; congr 1
    rw [← ascPochhammer_map (algebraMap ℝ ℂ) k, Polynomial.eval_map,
      Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp
  have hsum_d : Summable (fun k : ℕ ↦ d k * r ^ k) := by
    have h := (hasSum_one_sub_cpow_neg' (s : ℂ) (z := (r : ℂ))
      (by simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1)).summable
    refine (Complex.reCLM.summable h).congr fun k ↦ ?_
    simp only [Complex.reCLM_apply, ← hd_cast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  set B : ℝ := ∑' k : ℕ, d k * r ^ k
  let S : ℕ → ℝ → ℂ := fun N t ↦
    ∑ k ∈ Finset.range N, ((d k * r ^ k : ℝ) : ℂ) * Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I))
  let T : ℕ → ℝ → ℂ := fun N t ↦
    ∑ m ∈ Finset.range N, ((d m * r ^ m : ℝ) : ℂ) * Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)
  have hS_bound : ∀ N t, ‖S N t‖ ≤ B := by
    intro N t
    calc ‖S N t‖ ≤ ∑ k ∈ Finset.range N,
          ‖((d k * r ^ k : ℝ) : ℂ) * Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I))‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ Finset.range N, d k * r ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hexp : ‖Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I))‖ = 1 := by
            convert Complex.norm_exp_ofReal_mul_I (-((k : ℝ) * t)) using 2
            push_cast; ring_nf
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hd_nonneg k)
            (pow_nonneg hr0 k)), hexp, mul_one]
      _ ≤ B := hsum_d.sum_le_tsum (Finset.range N)
          (fun k _ ↦ mul_nonneg (hd_nonneg k) (pow_nonneg hr0 k))
  have hT_bound : ∀ N t, ‖T N t‖ ≤ B := by
    intro N t
    calc ‖T N t‖ ≤ ∑ m ∈ Finset.range N,
          ‖((d m * r ^ m : ℝ) : ℂ) * Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)‖ :=
          norm_sum_le _ _
      _ = ∑ m ∈ Finset.range N, d m * r ^ m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hexp : ‖Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
            convert Complex.norm_exp_ofReal_mul_I ((m : ℝ) * t) using 2
            push_cast; ring_nf
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hd_nonneg m)
            (pow_nonneg hr0 m)), hexp, mul_one]
      _ ≤ B := hsum_d.sum_le_tsum (Finset.range N)
          (fun m _ ↦ mul_nonneg (hd_nonneg m) (pow_nonneg hr0 m))
  have hS_lim : ∀ t : ℝ, Tendsto (fun N ↦ S N t) atTop
      (𝓝 ((1 - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) ^ (-(s : ℂ)))) := by
    intro t
    have hz : ‖(r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)‖ < 1 := by
      have hexp : ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
        convert Complex.norm_exp_ofReal_mul_I (-t) using 2; push_cast; ring_nf
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hexp, mul_one]
    refine (hasSum_one_sub_cpow_neg' (s : ℂ) hz).tendsto_sum_nat.congr fun N ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_mul, hd_cast, mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul, mul_assoc]
    congr 2; ring_nf
  have hT_lim : ∀ t : ℝ, Tendsto (fun N ↦ T N t) atTop
      (𝓝 ((1 - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (-(s : ℂ)))) := by
    intro t
    have hz : ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ < 1 := by
      have hexp : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by
        convert Complex.norm_exp_ofReal_mul_I t using 2
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hexp, mul_one]
    refine (hasSum_one_sub_cpow_neg' (s : ℂ) hz).tendsto_sum_nat.congr fun N ↦ ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.ofReal_mul, hd_cast, mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul, mul_assoc]
    congr 2; ring_nf
  have hprod_lim : ∀ t : ℝ, Tendsto
      (fun N ↦ S N t * T N t * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)) atTop
      (𝓝 ((((‖1 - (r : ℂ) * star (circleMap 0 1 t)‖ ^ (α + 2))⁻¹ : ℝ) : ℂ) *
        (circleMap 0 1 t) ^ n)) := by
    intro t
    have hlim1 := ((hS_lim t).mul (hT_lim t)).mul_const
      (Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I))
    have heq_rhs :
        (1 - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) ^ (-(s : ℂ)) *
          (1 - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ (-(s : ℂ)) *
          Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) =
        (((‖1 - (r : ℂ) * star (circleMap 0 1 t)‖ ^ (α + 2))⁻¹ : ℝ) : ℂ) *
          (circleMap 0 1 t) ^ n := by
      have hcmap : circleMap 0 1 t = Complex.exp ((t : ℂ) * Complex.I) := by simp [circleMap]
      have hstar_cmap : star (circleMap 0 1 t) = Complex.exp (-(t : ℂ) * Complex.I) := by
        rw [hcmap, Complex.star_def, ← Complex.exp_conj]; simp [mul_comm]
      have hpow_n : (circleMap 0 1 t) ^ n = Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) := by
        rw [hcmap, ← Complex.exp_nat_mul]; congr 1; ring
      rw [hstar_cmap, hpow_n]
      congr 1
      set w : ℂ := 1 - (r : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)
      have hw_star : 1 - (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) = star w := by
        dsimp only [w]
        rw [star_sub, star_one, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
        simp [mul_comm]
      have hw_re : 0 < w.re := by
        have hneg_t : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
        dsimp only [w]
        rw [hneg_t]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
        nlinarith [Real.cos_le_one (-t)]
      have hw_arg : Complex.arg w ≠ π := by
        intro harg
        have hre_neg : w.re ≤ 0 := by
          rw [← Complex.norm_mul_cos_arg w, harg, Real.cos_pi]
          nlinarith [norm_nonneg w]
        linarith
      have hconj_pow : (starRingEnd ℂ) w ^ (-(s : ℂ)) = (starRingEnd ℂ) (w ^ (-(s : ℂ))) := by
        have h := Complex.cpow_conj w (-(s : ℂ)) hw_arg
        rw [map_neg, Complex.conj_ofReal] at h
        calc (starRingEnd ℂ) w ^ (-(s : ℂ))
            = (starRingEnd ℂ) ((starRingEnd ℂ) ((starRingEnd ℂ) w ^ (-(s : ℂ)))) := by
                rw [starRingEnd_self_apply]
          _ = (starRingEnd ℂ) (w ^ (-(s : ℂ))) := by rw [h]
      rw [hw_star, Complex.star_def, hconj_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_neg, Complex.norm_cpow_real,
        ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_mul_natCast (norm_nonneg _) (-s) 2]
      have hexp2s : -s * (2 : ℕ) = -(α + 2) := by dsimp only [s]; push_cast; ring
      rw [hexp2s, Real.rpow_neg (norm_nonneg _), Complex.ofReal_inv]
    rwa [heq_rhs] at hlim1
  have hint_orth : ∀ N : ℕ, n < N →
      (2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π,
          S N t * T N t * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) =
        ((∑ m ∈ Finset.range (N - n), d (m + n) * d m * r ^ (2 * m + n) : ℝ) : ℂ) := by
    intro N hN
    have hexpand : ∀ t : ℝ,
        S N t * T N t * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) =
          ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N,
            ((d k * d m * r ^ (k + m) : ℝ) : ℂ) *
              Complex.exp ((((m + n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
      intro t
      dsimp only [S, T]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hexp :
          Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) *
            Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) *
            Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) =
          Complex.exp ((((m + n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc ((d k * r ^ k : ℝ) : ℂ) * Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) *
            (((d m * r ^ m : ℝ) : ℂ) * Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) *
            Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)
          = ((d k * d m * r ^ (k + m) : ℝ) : ℂ) *
              (Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) *
                Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I) *
                Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)) := by
              push_cast; rw [pow_add]; ring
        _ = _ := by rw [hexp]
    simp_rw [hexpand]
    have hcont_sum : ∀ (S_set : Finset ℕ) (g : ℕ → ℝ → ℂ),
        (∀ i ∈ S_set, Continuous (g i)) → Continuous (fun t : ℝ ↦ ∑ i ∈ S_set, g i t) := by
      intro S_set g hg
      classical
      induction S_set using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a b ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hg a (Finset.mem_insert_self a b)).add
          (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    have hsum_int : ∀ (s_set : Finset ℕ) (g : ℕ → ℝ → ℂ),
        (∀ i ∈ s_set, Continuous (g i)) →
        ∫ t in (0 : ℝ)..2 * π, ∑ i ∈ s_set, g i t = ∑ i ∈ s_set, ∫ t in (0 : ℝ)..2 * π, g i t := by
      intro s_set g hg
      classical
      induction s_set using Finset.induction_on with
      | empty => simp
      | @insert i s_set hi ih =>
        simp only [Finset.sum_insert hi]
        rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (hg i (Finset.mem_insert_self i s_set)) _ _)
          (Continuous.intervalIntegrable
            (hcont_sum s_set g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)) _ _),
          ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]
    rw [hsum_int _ _ (fun k _ ↦ by fun_prop)]
    have hinner : ∀ k ∈ Finset.range N,
        (∫ t in (0 : ℝ)..2 * π, ∑ m ∈ Finset.range N,
          ((d k * d m * r ^ (k + m) : ℝ) : ℂ) *
            Complex.exp ((((m + n : ℤ) - (k : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I)) =
        if n ≤ k then ((2 * π * (d k * d (k - n) * r ^ (k + (k - n))) : ℝ) : ℂ) else 0 := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      rw [hsum_int _ _ (fun m _ ↦ by fun_prop)]
      split_ifs with hnk
      · have hmem : k - n ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (k - n)]
        · have hzero : ((k - n : ℕ) + n : ℤ) - (k : ℤ) = 0 := by omega
          simp only [hzero, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one,
            intervalIntegral.integral_const, sub_zero, real_smul]
          push_cast; ring
        · intro m _ hmn
          have hne : ((m + n : ℤ) - (k : ℤ)) ≠ 0 := by omega
          rw [intervalIntegral.integral_const_mul,
            integral_exp_int_mul_I_eq_zero hne, mul_zero]
        · intro hnot; exact absurd hmem hnot
      · refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hne : ((m + n : ℤ) - (k : ℤ)) ≠ 0 := by omega
        rw [intervalIntegral.integral_const_mul,
          integral_exp_int_mul_I_eq_zero hne, mul_zero]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hreindex :
        ∑ k ∈ (Finset.range N).filter (fun k ↦ n ≤ k),
          ((2 * π * (d k * d (k - n) * r ^ (k + (k - n))) : ℝ) : ℂ) =
        ∑ m ∈ Finset.range (N - n),
          ((2 * π * (d (m + n) * d m * r ^ (2 * m + n)) : ℝ) : ℂ) := by
      refine Finset.sum_nbij' (fun k ↦ k - n) (fun m ↦ m + n) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk; omega
      · intro m _; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have h1 : k - n + n = k := Nat.sub_add_cancel hk.2
        have h2 : 2 * (k - n) + n = k + (k - n) := by omega
        rw [h1, h2]
    rw [hreindex, Complex.real_smul, ← Complex.ofReal_sum, ← Finset.mul_sum, Complex.ofReal_mul,
      ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one,
      one_mul]
  have hsum_prod : Summable (fun m : ℕ ↦ d (m + n) * d m * r ^ (2 * m + n)) := by
    have hdom : Summable (fun m : ℕ ↦ B * (d m * r ^ m)) := hsum_d.mul_left B
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (mul_nonneg (hd_nonneg _) (hd_nonneg _)) (pow_nonneg hr0 _))
      (fun m ↦ ?_) hdom
    have hd_mn : d (m + n) * r ^ (m + n) ≤ B :=
      hsum_d.le_tsum (m + n) (fun k _ ↦ mul_nonneg (hd_nonneg k) (pow_nonneg hr0 k))
    have hexp : 2 * m + n = (m + n) + m := by omega
    calc d (m + n) * d m * r ^ (2 * m + n)
        = (d (m + n) * r ^ (m + n)) * (d m * r ^ m) := by rw [hexp, pow_add]; ring
      _ ≤ B * (d m * r ^ m) :=
          mul_le_mul_of_nonneg_right hd_mn (mul_nonneg (hd_nonneg m) (pow_nonneg hr0 m))
  have hlim_int : Tendsto
      (fun N : ℕ ↦ (2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π,
        S N t * T N t * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)) atTop
      (𝓝 ((2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π,
        (((‖1 - (r : ℂ) * star (circleMap 0 1 t)‖ ^ (α + 2))⁻¹ : ℝ) : ℂ) *
          (circleMap 0 1 t) ^ n)) := by
    refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ B ^ 2)
      (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun t _ ↦ ?_)
      intervalIntegrable_const
      (Eventually.of_forall fun t _ ↦ hprod_lim t)).const_smul _
    have hexp : ‖Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)‖ = 1 := by
      convert Complex.norm_exp_ofReal_mul_I ((n : ℝ) * t) using 2; push_cast; ring
    rw [norm_mul, norm_mul, hexp, mul_one, sq]
    exact mul_le_mul (hS_bound N t) (hT_bound N t) (norm_nonneg _)
      (le_trans (norm_nonneg _) (hS_bound N t))
  have hlim_sum : Tendsto
      (fun N : ℕ ↦ (2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π,
        S N t * T N t * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)) atTop
      (𝓝 (((∑' m : ℕ, d (m + n) * d m * r ^ (2 * m + n) : ℝ) : ℂ))) := by
    have hshift_sub : Tendsto (fun N : ℕ ↦ N - n) atTop atTop :=
      tendsto_sub_atTop_nat n
    have hbase := ((Complex.continuous_ofReal.tendsto _).comp
      hsum_prod.hasSum.tendsto_sum_nat).comp hshift_sub
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop n] with N hN
    exact (hint_orth N hN).symm
  have hcircle_eq :
      circleAverage (fun ζ ↦ (‖1 - (r : ℂ) * star ζ‖ ^ (α + 2))⁻¹ * ζ ^ n) 0 1 =
        ∑' m : ℕ, d (m + n) * d m * r ^ (2 * m + n) := by
    rw [circleAverage_def]
    exact tendsto_nhds_unique hlim_int hlim_sum
  have hseries_2f1 :
      ∑' m : ℕ, d (m + n) * d m * r ^ (2 * m + n) =
        d n * ordinaryHypergeometric (s + (n : ℝ)) s ((n : ℝ) + 1) (r ^ 2) * r ^ n := by
    simp only [ordinaryHypergeometric_eq_tsum, smul_eq_mul]
    have hterm_eq : ∀ m : ℕ,
        d (m + n) * d m * r ^ (2 * m + n) =
          d n * (ordinaryHypergeometricCoefficient (s + (n : ℝ)) s ((n : ℝ) + 1) m *
            (r ^ 2) ^ m * r ^ n) := by
      intro m
      dsimp only [d, ordinaryHypergeometricCoefficient]
      have hfact_add : ((m + n)! : ℝ) = (n ! : ℝ) * (ascPochhammer ℝ m).eval ((n : ℝ) + 1) := by
        induction m with
        | zero => simp [ascPochhammer_zero]
        | succ m ih =>
          have h1 : m + 1 + n = (m + n) + 1 := by omega
          rw [h1, Nat.factorial_succ, Nat.cast_mul, ih, ascPochhammer_succ_eval]
          push_cast; ring
      have hpoch_add : (ascPochhammer ℝ (m + n)).eval s =
          (ascPochhammer ℝ n).eval s * (ascPochhammer ℝ m).eval (s + (n : ℝ)) := by
        clear hfact_add
        induction m with
        | zero => simp [ascPochhammer_zero]
        | succ m ih =>
          have h1 : m + 1 + n = (m + n) + 1 := by omega
          rw [h1, ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval]
          push_cast; ring
      have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have hpoch_n1_ne : (ascPochhammer ℝ m).eval ((n : ℝ) + 1) ≠ 0 :=
        (ascPochhammer_eval_pos ((n : ℝ) + 1) (by positivity) m).ne'
      have hpow : r ^ (2 * m + n) = (r ^ 2) ^ m * r ^ n := by
        rw [pow_add, pow_mul]
      rw [hpoch_add, hfact_add, hpow]
      field_simp [hn_ne, hm_ne, hpoch_n1_ne]
    simp_rw [hterm_eq]
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · cases n with
      | zero =>
        have h0 : (fun m : ℕ ↦ d 0 * (ordinaryHypergeometricCoefficient (s + ((0 : ℕ) : ℝ)) s
            (((0 : ℕ) : ℝ) + 1) m * ((0 : ℝ) ^ 2) ^ m * (0 : ℝ) ^ 0)) =
            fun m : ℕ ↦ if m = 0 then d 0 else 0 := by
          ext m; cases m <;> simp [ordinaryHypergeometricCoefficient, ascPochhammer_zero]
        rw [h0, tsum_ite_eq]
        have h0' : (fun n : ℕ ↦ (n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (s + ((0 : ℕ) : ℝ)) *
            (ascPochhammer ℝ n).eval s * ((ascPochhammer ℝ n).eval (((0 : ℕ) : ℝ) + 1))⁻¹ *
            ((0 : ℝ) ^ 2) ^ n) = fun n : ℕ ↦ if n = 0 then 1 else 0 := by
          ext m; cases m <;> simp [ascPochhammer_zero]
        rw [h0', tsum_ite_eq]; ring
      | succ n =>
        simp
    · have hdn_pos : 0 < d n := div_pos (ascPochhammer_eval_pos s hs_pos n)
        (Nat.cast_pos.mpr n.factorial_pos)
      have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
      have hsum1 : Summable (fun m : ℕ ↦
          ordinaryHypergeometricCoefficient (s + (n : ℝ)) s ((n : ℝ) + 1) m *
            (r ^ 2) ^ m * r ^ n) := by
        have h := (hsum_prod.congr hterm_eq).mul_left (d n)⁻¹
        simpa [inv_mul_cancel_left₀ hdn_pos.ne'] using h
      have hsum2 : Summable (fun m : ℕ ↦
          ordinaryHypergeometricCoefficient (s + (n : ℝ)) s ((n : ℝ) + 1) m * (r ^ 2) ^ m) := by
        have h := hsum1.mul_right (r ^ n)⁻¹
        simpa [mul_inv_cancel_right₀ hrn_pos.ne'] using h
      rw [hsum1.tsum_mul_left, hsum2.tsum_mul_right, mul_assoc (d n)]
  have heuler := Real.ordinaryHypergeometric_euler_transform (s + (n : ℝ)) s
    (c := (n : ℝ) + 1) (x := r ^ 2)
    (fun k ↦ by positivity)
    (by rw [abs_of_nonneg (sq_nonneg r)]; nlinarith)
  have harg1 : (n : ℝ) + 1 - (s + (n : ℝ)) - s = -α - 1 := by dsimp only [s]; ring
  have harg2 : (n : ℝ) + 1 - (s + (n : ℝ)) = -(α / 2) := by dsimp only [s]; ring
  have harg3 : (n : ℝ) + 1 - s = (n : ℝ) - α / 2 := by dsimp only [s]; ring
  rw [harg1, harg2, harg3] at heuler
  rw [alphaPoissonIntegral_def]
  have hker_pull :
      circleAverage (fun ζ ↦ (alphaPoissonKernel α ((r : ℂ) * star ζ) : ℂ) * ζ ^ n) 0 1 =
        ((alphaNormConst α * (1 - r ^ 2) ^ (α + 1) : ℝ) : ℂ) *
          circleAverage (fun ζ ↦ (‖1 - (r : ℂ) * star ζ‖ ^ (α + 2))⁻¹ * ζ ^ n) 0 1 := by
    rw [circleAverage_def, circleAverage_def]
    simp only [Complex.real_smul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hnorm : ‖(r : ℂ) * star (circleMap 0 1 t)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_star,
        norm_circleMap_zero, abs_one, mul_one]
    simp only [alphaPoissonKernel_def, hnorm, div_eq_mul_inv]
    push_cast; ring
  rw [hker_pull, hcircle_eq, hseries_2f1, heuler, ← Complex.ofReal_mul]
  congr 1
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hpow_cancel : (1 - r ^ 2) ^ (α + 1) * (1 - r ^ 2) ^ (-α - 1) = 1 := by
    rw [← Real.rpow_add h1r2]; simp
  calc
    alphaNormConst α * (1 - r ^ 2) ^ (α + 1) *
        (d n * ((1 - r ^ 2) ^ (-α - 1) *
          ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (r ^ 2)) * r ^ n)
      = alphaNormConst α * d n *
          ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (r ^ 2) * r ^ n *
          ((1 - r ^ 2) ^ (α + 1) * (1 - r ^ 2) ^ (-α - 1)) := by ring
    _ = alphaNormConst α * ((ascPochhammer ℝ n).eval (α / 2 + 1) / (n ! : ℝ)) *
          ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (r ^ 2) * r ^ n := by
        dsimp only [d, s]
        rw [hpow_cancel, mul_one]

/-- **Schur test upper bound for $Th(r)$** (Section 3, eq. preceding `\label{3.14}`):
for $-1 < \alpha \le 0$, $p > 1$, and $r \in (-1, 1)$,
$$0 \le P_\alpha[h](r) \le (1 - r^2)^{-1/p}.$$ -/
theorem alphaPoissonIntegralReal_rieszFejerTestFn_le {α p r : ℝ}
    (hα0 : -1 < α) (hα1 : α ≤ 0) (hp : 1 < p) (hr_neg1 : -1 < r) (hr_1 : r < 1) :
    0 ≤ alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ) ∧
      alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ) ≤
        (1 - r ^ 2) ^ (-(1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hexp_ne : -(1 / (p : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (one_div_ne_zero (Complex.ofReal_ne_zero.mpr hp0.ne'))
  have h0pow : ((0 : ℂ) ^ (-(p : ℂ)⁻¹)).re = 0 := by
    rw [Complex.zero_cpow (neg_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr hp0.ne'))),
      Complex.zero_re]
  have hnonneg_base : ∀ {s : ℝ}, 0 ≤ s → s < 1 →
      0 ≤ alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (s : ℂ) := by
    intro s hs0 hs1
    rw [alphaPoissonIntegralReal_def, circleAverage_def, smul_eq_mul]
    refine mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by positivity) fun t ht ↦ ?_)
    have hK_nn : 0 ≤ alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) :=
      alphaPoissonKernel_nonneg hα0 (mem_unitDisk_iff.mpr (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, norm_star,
          norm_circleMap_zero, abs_one, mul_one]
        exact hs1))
    rw [← rieszFejerTestFn_eq_complex]
    by_cases ht_eq0 : t = 0
    · subst ht_eq0
      rw [rieszFejerTestFn_def]
      simp [h0pow]
    by_cases ht_eq_pi : t = π
    · subst ht_eq_pi
      rw [rieszFejerTestFn_def]
      simp [Complex.exp_two_pi_mul_I, h0pow]
    by_cases ht_eq_2pi : t = 2 * π
    · subst ht_eq_2pi
      have hexp : Complex.exp (2 * ((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
        have harg : 2 * ((2 * π : ℝ) : ℂ) * Complex.I = (2 : ℕ) * (2 * (π : ℂ) * Complex.I) := by
          push_cast; ring
        rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [rieszFejerTestFn_def, hexp, sub_self, one_div, h0pow, mul_zero]
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_eq0)
    have ht_lt2pi : t < 2 * π := lt_of_le_of_ne ht.2 ht_eq_2pi
    rcases lt_or_gt_of_ne ht_eq_pi with ht_lt_pi | ht_gt_pi
    · exact mul_nonneg hK_nn (rieszFejerTestFn_pos_of_mem_Ioo hp ht_pos ht_lt_pi).le
    · have harg : (t - π) + π = t := sub_add_cancel t π
      have hper : rieszFejerTestFn p t = rieszFejerTestFn p (t - π) := by
        conv_lhs => rw [← harg, rieszFejerTestFn_add_pi]
      rw [hper]
      exact mul_nonneg hK_nn
        (rieszFejerTestFn_pos_of_mem_Ioo hp (by linarith) (by linarith)).le
  have hupper_base : ∀ {s : ℝ}, 0 ≤ s → s < 1 →
      alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (s : ℂ) ≤
        (1 - s ^ 2) ^ (-(1 / p)) := by
    intro s hs0 hs1
    let R : ℕ → ℝ := fun k ↦ 1 - ((k + 4 : ℝ))⁻¹
    have hR_pos : ∀ k : ℕ, 0 < R k := fun k ↦ by
      dsimp only [R]
      have : ((k + 4 : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀
        (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    have hR_lt1 : ∀ k : ℕ, R k < 1 := fun k ↦ by
      dsimp only [R]; have : 0 < ((k + 4 : ℝ))⁻¹ := by positivity
      linarith
    have hR_lim : Tendsto R atTop (𝓝 1) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k + 4 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [R] using tendsto_const_nhds.sub hinv
    let h_R : ℕ → ℂ → ℝ := fun k ζ ↦
      (((1 - ((R k : ℂ) * ζ) ^ 2) ^ (-(1 / (p : ℂ)))).re)
    have hK_nonneg : ∀ t : ℝ, 0 ≤ alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) :=
      fun t ↦ alphaPoissonKernel_nonneg hα0 (mem_unitDisk_iff.mpr (by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, norm_star,
          norm_circleMap_zero, abs_one, mul_one]
        exact hs1))
    have hK_cont : Continuous
        (fun t : ℝ ↦ alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t))) := by
      have hfun : (fun t : ℝ ↦ alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t))) =
          fun t : ℝ ↦ alphaNormConst α * (1 - s ^ 2) ^ (α + 1) /
            ‖1 - (s : ℂ) * star (circleMap 0 1 t)‖ ^ (α + 2) := by
        ext t
        have hn : ‖(s : ℂ) * star (circleMap 0 1 t)‖ = s := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, norm_star,
            norm_circleMap_zero, abs_one, mul_one]
        simp only [alphaPoissonKernel_def, hn]
      rw [hfun]
      refine Continuous.div continuous_const ?_ ?_
      · refine Continuous.rpow_const ?_ fun t ↦ Or.inl ?_
        · fun_prop
        · rw [norm_ne_zero_iff, sub_ne_zero]
          intro h
          have h1 : ‖(s : ℂ) * star (circleMap 0 1 t)‖ = 1 := by rw [← h, norm_one]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, norm_star,
            norm_circleMap_zero, abs_one, mul_one] at h1
          linarith
      · intro t
        apply ne_of_gt
        refine Real.rpow_pos_of_pos ?_ _
        rw [norm_pos_iff, sub_ne_zero]
        intro h
        have h1 : ‖(s : ℂ) * star (circleMap 0 1 t)‖ = 1 := by rw [← h, norm_one]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, norm_star,
          norm_circleMap_zero, abs_one, mul_one] at h1
        linarith
    obtain ⟨M_K, hM_K⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 2 * π) |>.exists_bound_of_continuousOn
      hK_cont.continuousOn
    have hR_bound : ∀ k : ℕ,
        alphaPoissonIntegralReal α (h_R k) (s : ℂ) ≤ (1 - s ^ 2) ^ (-(1 / p)) := by
      intro k
      have hRk0 : 0 ≤ R k := (hR_pos k).le
      have hRk1 : R k < 1 := hR_lt1 k
      have hrs_nn : 0 ≤ R k * s := mul_nonneg hRk0 hs0
      have hrs_lt : R k * s < 1 := by nlinarith
      let b : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval (1 / p) / (n ! : ℝ) * (R k) ^ (2 * n)
      have hb_nn : ∀ n : ℕ, 0 ≤ b n := fun n ↦
        mul_nonneg
          (div_nonneg (ascPochhammer_eval_nonneg (1 / p) (by positivity) n) (Nat.cast_nonneg _))
          (pow_nonneg hRk0 _)
      have hb_cast : ∀ n : ℕ, (b n : ℂ) =
          (ascPochhammer ℂ n).eval (1 / (p : ℂ)) / (n ! : ℂ) * ((R k : ℂ)) ^ (2 * n) := by
        intro n; dsimp only [b]; push_cast; congr 1
        rw [← ascPochhammer_map (algebraMap ℝ ℂ) n, Polynomial.eval_map,
          Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, Complex.ofReal_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp
      have hsum_b : Summable b := by
        have h := (hasSum_one_sub_cpow_neg' (1 / (p : ℂ)) (z := ((R k : ℂ)) ^ 2)
          (by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hRk0]; nlinarith)).summable
        refine (Complex.reCLM.summable h).congr fun n ↦ ?_
        simp only [Complex.reCLM_apply, ← pow_mul, ← hb_cast, Complex.ofReal_re]
      set B_R : ℝ := ∑' n : ℕ, b n
      let F_N : ℕ → ℝ → ℝ := fun N t ↦
        alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) *
          ∑ n ∈ Finset.range N, b n * ((circleMap 0 1 t) ^ (2 * n)).re
      have hFN_lim : ∀ t : ℝ, Tendsto (fun N ↦ F_N N t) atTop
          (𝓝 (alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) *
            h_R k (circleMap 0 1 t))) := by
        intro t
        refine tendsto_const_nhds.mul ?_
        have hz : ‖((R k : ℂ) * circleMap 0 1 t) ^ 2‖ < 1 := by
          rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRk0,
            norm_circleMap_zero, abs_one, mul_one]
          nlinarith
        have hsum_t :=
          (Complex.reCLM.hasSum (hasSum_one_sub_cpow_neg' (1 / (p : ℂ)) hz)).tendsto_sum_nat
        refine hsum_t.congr fun N ↦ ?_
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [Complex.reCLM_apply]
        have hterm : (ascPochhammer ℂ n).eval (1 / (p : ℂ)) / (n ! : ℂ) *
            (((R k : ℂ) * circleMap 0 1 t) ^ 2) ^ n =
            (b n : ℂ) * (circleMap 0 1 t) ^ (2 * n) := by
          rw [hb_cast, ← pow_mul, mul_pow]
          ring
        rw [hterm, Complex.re_ofReal_mul]
      have hFN_bound : ∀ N : ℕ, ∀ t ∈ uIoc (0 : ℝ) (2 * π),
          ‖F_N N t‖ ≤ max M_K 0 * B_R := by
        intro N t ht
        rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at ht
        dsimp only [F_N]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg t)]
        have hK_le : alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) ≤ max M_K 0 := by
          have := hM_K t ⟨ht.1.le, ht.2⟩
          rw [Real.norm_of_nonneg (hK_nonneg t)] at this
          exact this.trans (le_max_left _ _)
        have hsum_abs : |∑ n ∈ Finset.range N, b n * ((circleMap 0 1 t) ^ (2 * n)).re| ≤ B_R := by
          calc |∑ n ∈ Finset.range N, b n * ((circleMap 0 1 t) ^ (2 * n)).re|
              ≤ ∑ n ∈ Finset.range N, |b n * ((circleMap 0 1 t) ^ (2 * n)).re| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ n ∈ Finset.range N, b n := by
                refine Finset.sum_le_sum fun n _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (hb_nn n)]
                have hre_le : |((circleMap 0 1 t) ^ (2 * n)).re| ≤ 1 := by
                  calc |((circleMap 0 1 t) ^ (2 * n)).re|
                      ≤ ‖(circleMap 0 1 t) ^ (2 * n)‖ := Complex.abs_re_le_norm _
                    _ = 1 := by rw [norm_pow, norm_circleMap_zero, abs_one, one_pow]
                exact mul_le_of_le_one_right (hb_nn n) hre_le
            _ ≤ B_R := hsum_b.sum_le_tsum (Finset.range N) (fun n _ ↦ hb_nn n)
        exact mul_le_mul hK_le hsum_abs (abs_nonneg _) (le_max_right _ _)
      have hlim_int : Tendsto
          (fun N : ℕ ↦ (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, F_N N t) atTop
          (𝓝 (alphaPoissonIntegralReal α (h_R k) (s : ℂ))) := by
        rw [alphaPoissonIntegralReal_def, circleAverage_def, smul_eq_mul]
        exact (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ ↦ max M_K 0 * B_R)
          (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
          (Eventually.of_forall fun N ↦ Eventually.of_forall fun t ht ↦ hFN_bound N t ht)
          intervalIntegrable_const
          (Eventually.of_forall fun t _ ↦ hFN_lim t)).const_mul _
      have hint_FN : ∀ N : ℕ,
          (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, F_N N t =
            ∑ n ∈ Finset.range N, b n *
              (alphaNormConst α * ((ascPochhammer ℝ (2 * n)).eval (α / 2 + 1) / ((2 * n)! : ℝ)) *
                ordinaryHypergeometric (-(α / 2)) (((2 * n : ℕ) : ℝ) - α / 2)
                  (((2 * n : ℕ) : ℝ) + 1) (s ^ 2) * s ^ (2 * n)) := by
        intro N
        dsimp only [F_N]
        simp_rw [Finset.mul_sum]
        have hsum_int : ∀ (s_set : Finset ℕ),
            (∫ t in (0 : ℝ)..2 * π, ∑ n ∈ s_set,
              alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) *
                (b n * ((circleMap 0 1 t) ^ (2 * n)).re)) =
            ∑ n ∈ s_set, ∫ t in (0 : ℝ)..2 * π,
              alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) *
                (b n * ((circleMap 0 1 t) ^ (2 * n)).re) := by
          intro s_set
          induction s_set using Finset.cons_induction_on with
          | empty => simp
          | cons i s_set hi ih =>
            simp only [Finset.cons_eq_insert, Finset.sum_insert hi]
            have hcont_rest : Continuous (fun t : ℝ ↦ ∑ n ∈ s_set,
                alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) *
                  (b n * ((circleMap 0 1 t) ^ (2 * n)).re)) := by
              clear ih hi
              induction s_set using Finset.cons_induction_on with
              | empty => simpa using continuous_const
              | cons a b' ha ih2 =>
                simp only [Finset.cons_eq_insert, Finset.sum_insert ha]
                exact (hK_cont.mul (by fun_prop)).add ih2
            rw [intervalIntegral.integral_add
              (f := fun t ↦ alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) *
                (b i * ((circleMap 0 1 t) ^ (2 * i)).re))
              (g := fun t ↦ ∑ n ∈ s_set, alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) *
                (b n * ((circleMap 0 1 t) ^ (2 * n)).re))
              (Continuous.intervalIntegrable (hK_cont.mul (by fun_prop)) _ _)
              (Continuous.intervalIntegrable hcont_rest _ _), ih]
        rw [hsum_int, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hmono := congrArg Complex.re (alphaPoissonIntegral_monomial_ofReal hα0 (2 * n) hs0 hs1)
        rw [alphaPoissonIntegral_def, circleAverage_def, Complex.real_smul, Complex.ofReal_mul,
          Complex.re_ofReal_mul, ← Complex.reCLM_apply,
          ← Complex.reCLM.intervalIntegral_comp_comm
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          ← Complex.ofReal_mul, Complex.ofReal_re] at hmono
        have hre_fun : (fun t : ℝ ↦
            Complex.reCLM ((alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) : ℂ) *
              (circleMap 0 1 t) ^ (2 * n))) =
            fun t : ℝ ↦ alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) *
              ((circleMap 0 1 t) ^ (2 * n)).re := by
          ext t
          simp
        rw [hre_fun] at hmono
        have hpull : (∫ t in (0 : ℝ)..2 * π,
            alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) *
              (b n * ((circleMap 0 1 t) ^ (2 * n)).re)) =
            b n * ∫ t in (0 : ℝ)..2 * π,
              alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) *
                ((circleMap 0 1 t) ^ (2 * n)).re := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_; ring
        rw [hpull, mul_left_comm, hmono]
      have hterm_le : ∀ n : ℕ,
          b n * (alphaNormConst α * ((ascPochhammer ℝ (2 * n)).eval (α / 2 + 1) / ((2 * n)! : ℝ)) *
            ordinaryHypergeometric (-(α / 2)) (((2 * n : ℕ) : ℝ) - α / 2)
              (((2 * n : ℕ) : ℝ) + 1) (s ^ 2) * s ^ (2 * n)) ≤
          (ascPochhammer ℝ n).eval (1 / p) / (n ! : ℝ) * (R k * s) ^ (2 * n) := by
        intro n
        have ha_nn : 0 ≤ -(α / 2) := by linarith
        have hb_nn' : 0 ≤ ((2 * n : ℕ) : ℝ) - α / 2 := by
          linarith [Nat.cast_nonneg (α := ℝ) (2 * n)]
        have hc_pos : 0 < ((2 * n : ℕ) : ℝ) + 1 := by positivity
        have ha_le_c : -(α / 2) ≤ ((2 * n : ℕ) : ℝ) + 1 :=
          by linarith [Nat.cast_nonneg (α := ℝ) (2 * n)]
        have hb_le_c : ((2 * n : ℕ) : ℝ) - α / 2 ≤ ((2 * n : ℕ) : ℝ) + 1 := by linarith
        have hmono_2f1 :
            MonotoneOn (ordinaryHypergeometric (-(α / 2)) (((2 * n : ℕ) : ℝ) - α / 2)
              (((2 * n : ℕ) : ℝ) + 1)) (Ico (0 : ℝ) 1) :=
          ordinaryHypergeometric_monotoneOn_of_mul_nonneg hc_pos ha_le_c hb_le_c
            (mul_nonneg ha_nn hb_nn')
        have hlim_2f1 := tendsto_ordinaryHypergeometric_one_of_neg_half hα0 (2 * n)
        have h2f1_le :
            ordinaryHypergeometric (-(α / 2)) (((2 * n : ℕ) : ℝ) - α / 2)
              (((2 * n : ℕ) : ℝ) + 1) (s ^ 2) ≤
            Real.Gamma (((2 * n : ℕ) : ℝ) + 1) * Real.Gamma (1 + α) /
              (Real.Gamma (((2 * n : ℕ) : ℝ) + 1 + α / 2) * Real.Gamma (1 + α / 2)) := by
          refine ge_of_tendsto hlim_2f1 ?_
          filter_upwards [Ioo_mem_nhdsLT (by nlinarith : s ^ 2 < 1)] with x hx
          exact hmono_2f1 ⟨sq_nonneg s, by nlinarith⟩ ⟨(sq_nonneg s).trans hx.1.le, hx.2⟩ hx.1.le
        have hgamma_cancel :
            alphaNormConst α * ((ascPochhammer ℝ (2 * n)).eval (α / 2 + 1) / ((2 * n)! : ℝ)) *
              (Real.Gamma (((2 * n : ℕ) : ℝ) + 1) * Real.Gamma (1 + α) /
                (Real.Gamma (((2 * n : ℕ) : ℝ) + 1 + α / 2) * Real.Gamma (1 + α / 2))) = 1 := by
          rw [alphaNormConst_def, ascPochhammer_eval_eq_gamma_div_gamma (α / 2 + 1)
              (by linarith) (2 * n), Real.Gamma_nat_eq_factorial]
          have h1 : α / 2 + 1 + ((2 * n : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) + 1 + α / 2 := by ring
          have h2 : 1 + α / 2 = α / 2 + 1 := by ring
          have h3 : 1 + α = α + 1 := by ring
          rw [h1, h2, h3]
          have hg1 : Real.Gamma (α / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
          have hg2 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
          have hg3 : Real.Gamma (((2 * n : ℕ) : ℝ) + 1 + α / 2) ≠ 0 :=
            (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (2 * n)])).ne'
          have hg4 : Real.Gamma ((α + 2) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
          have hg5 : Real.Gamma ((2 * (((2 * n : ℕ) : ℝ) + 1) + α) / 2) ≠ 0 :=
            (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (2 * n)])).ne'
          have hf_ne : (((2 * n)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
          field_simp [hg1, hg2, hg3, hg4, hg5, hf_ne]
        have hpref_nn : 0 ≤ b n * (alphaNormConst α *
            ((ascPochhammer ℝ (2 * n)).eval (α / 2 + 1) / ((2 * n)! : ℝ))) :=
          mul_nonneg (hb_nn n) (mul_nonneg (alphaNormConst_pos hα0).le
            (div_nonneg (ascPochhammer_eval_nonneg _ (by linarith) _) (Nat.cast_nonneg _)))
        calc b n * (alphaNormConst α *
              ((ascPochhammer ℝ (2 * n)).eval (α / 2 + 1) / ((2 * n)! : ℝ)) *
              ordinaryHypergeometric (-(α / 2)) (((2 * n : ℕ) : ℝ) - α / 2)
                (((2 * n : ℕ) : ℝ) + 1) (s ^ 2) * s ^ (2 * n))
            = (b n * (alphaNormConst α *
                ((ascPochhammer ℝ (2 * n)).eval (α / 2 + 1) / ((2 * n)! : ℝ)))) *
                ordinaryHypergeometric (-(α / 2)) (((2 * n : ℕ) : ℝ) - α / 2)
                  (((2 * n : ℕ) : ℝ) + 1) (s ^ 2) * s ^ (2 * n) := by ring
          _ ≤ (b n * (alphaNormConst α *
                ((ascPochhammer ℝ (2 * n)).eval (α / 2 + 1) / ((2 * n)! : ℝ)))) *
                (Real.Gamma (((2 * n : ℕ) : ℝ) + 1) * Real.Gamma (1 + α) /
                  (Real.Gamma (((2 * n : ℕ) : ℝ) + 1 + α / 2) * Real.Gamma (1 + α / 2))) *
                s ^ (2 * n) := by gcongr
          _ = b n * (alphaNormConst α *
                ((ascPochhammer ℝ (2 * n)).eval (α / 2 + 1) / ((2 * n)! : ℝ)) *
                (Real.Gamma (((2 * n : ℕ) : ℝ) + 1) * Real.Gamma (1 + α) /
                  (Real.Gamma (((2 * n : ℕ) : ℝ) + 1 + α / 2) * Real.Gamma (1 + α / 2)))) *
                s ^ (2 * n) := by ring
          _ = (ascPochhammer ℝ n).eval (1 / p) / (n ! : ℝ) * (R k * s) ^ (2 * n) := by
              rw [hgamma_cancel, mul_one]
              dsimp only [b]
              rw [mul_pow]; ring
      have hgeom_sum :
          HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval (1 / p) / (n ! : ℝ) * (R k * s) ^ (2 * n))
            ((1 - (R k * s) ^ 2) ^ (-(1 / p))) := by
        have hz : ‖((R k * s : ℝ) : ℂ) ^ 2‖ < 1 := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hrs_nn]
          nlinarith
        have h := Complex.reCLM.hasSum (hasSum_one_sub_cpow_neg' (1 / (p : ℂ)) hz)
        have h1rs2 : 0 ≤ 1 - (R k * s) ^ 2 := by nlinarith
        have hrhs : (Complex.reCLM ((1 - ((R k * s : ℝ) : ℂ) ^ 2) ^ (-(1 / (p : ℂ))))) =
            (1 - (R k * s) ^ 2) ^ (-(1 / p)) := by
          simp only [Complex.reCLM_apply]
          have hcast : 1 - ((R k * s : ℝ) : ℂ) ^ 2 = ((1 - (R k * s) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          have hexp : -(1 / (p : ℂ)) = ((-(1 / p) : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, hexp, ← Complex.ofReal_cpow h1rs2, Complex.ofReal_re]
        rw [hrhs] at h
        refine h.congr_fun fun n ↦ ?_
        simp only [Complex.reCLM_apply]
        have hcast : (ascPochhammer ℂ n).eval (1 / (p : ℂ)) / (n ! : ℂ) *
            (((R k * s : ℝ) : ℂ) ^ 2) ^ n =
            (((ascPochhammer ℝ n).eval (1 / p) / (n ! : ℝ) * (R k * s) ^ (2 * n) : ℝ) : ℂ) := by
          push_cast
          rw [← ascPochhammer_map (algebraMap ℝ ℂ) n, Polynomial.eval_map,
            Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, Complex.ofReal_sum,
            ← pow_mul]
          congr 2
          refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; rfl
        rw [hcast, Complex.ofReal_re]
      have hpartial_le : ∀ N : ℕ,
          (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, F_N N t ≤ (1 - s ^ 2) ^ (-(1 / p)) := by
        intro N
        rw [hint_FN]
        calc ∑ n ∈ Finset.range N, b n *
              (alphaNormConst α * ((ascPochhammer ℝ (2 * n)).eval (α / 2 + 1) / ((2 * n)! : ℝ)) *
                ordinaryHypergeometric (-(α / 2)) (((2 * n : ℕ) : ℝ) - α / 2)
                  (((2 * n : ℕ) : ℝ) + 1) (s ^ 2) * s ^ (2 * n))
            ≤ ∑ n ∈ Finset.range N,
                (ascPochhammer ℝ n).eval (1 / p) / (n ! : ℝ) * (R k * s) ^ (2 * n) :=
              Finset.sum_le_sum fun n _ ↦ hterm_le n
          _ ≤ (1 - (R k * s) ^ 2) ^ (-(1 / p)) :=
              hgeom_sum.summable.sum_le_tsum (Finset.range N) (fun n _ ↦
                mul_nonneg (div_nonneg (ascPochhammer_eval_nonneg _ (by positivity) _)
                  (Nat.cast_nonneg _)) (pow_nonneg hrs_nn _)) |>.trans_eq
                hgeom_sum.tsum_eq
          _ ≤ (1 - s ^ 2) ^ (-(1 / p)) := by
              have hexp_nonpos : -(1 / p) ≤ 0 := by
                have : 0 ≤ 1 / p := by positivity
                linarith
              refine Real.rpow_le_rpow_of_nonpos (by nlinarith) ?_ hexp_nonpos
              have hdiff : s ^ 2 - (R k * s) ^ 2 = (1 - R k) * (1 + R k) * s ^ 2 := by ring
              have hdiff_nn : 0 ≤ (1 - R k) * (1 + R k) * s ^ 2 := by positivity
              linarith
      exact le_of_tendsto hlim_int (Eventually.of_forall hpartial_le)
    -- Pass to the limit R k → 1⁻ by Dominated Convergence on (0, 2π)
    have hdom_tendsto : Tendsto
        (fun k : ℕ ↦ alphaPoissonIntegralReal α (h_R k) (s : ℂ)) atTop
        (𝓝 (alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (s : ℂ))) := by
      simp only [alphaPoissonIntegralReal_def, circleAverage_def, smul_eq_mul]
      have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable
          (fun t : ℝ ↦ alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) *
            h_R k (circleMap 0 1 t)) (volume.restrict (uIoc 0 (2 * π))) := by
        intro k
        refine aestronglyMeasurable_iff_aemeasurable.mpr ?_
        have hmeas_fn : Measurable (fun t : ℝ ↦
            alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) * h_R k (circleMap 0 1 t)) := by
          simp only [alphaPoissonKernel_def, h_R]
          fun_prop
        exact hmeas_fn.aemeasurable
      have hnull0 : volume ({π, 2 * π} : Set ℝ) = 0 :=
        (Set.toFinite ({π, 2 * π} : Set ℝ)).measure_zero volume
      have hae_ne0 : ∀ᵐ t : ℝ, t ∉ ({π, 2 * π} : Set ℝ) :=
        compl_mem_ae_iff.mpr hnull0
      refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun t : ℝ ↦ alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) *
          (|Real.sin t|) ^ (-(1 / p)))
        (Eventually.of_forall hmeas_k)
        ?_ ?_ ?_).const_mul _
      · refine Eventually.of_forall fun k ↦ ?_
        filter_upwards [hae_ne0] with t ht_ne ht
        rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht_ne
        have hsin0 : Real.sin t ≠ 0 := by
          intro h0
          rw [Real.sin_eq_zero_iff] at h0
          rcases h0 with ⟨n, hn⟩
          have hn_pos : (0 : ℝ) < n := by
            by_contra hle
            push Not at hle
            have : (n : ℝ) * π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle Real.pi_pos.le
            linarith [ht.1]
          have hn_lt3 : (n : ℝ) < 3 := by
            by_contra hge
            push Not at hge
            have : 3 * π ≤ (n : ℝ) * π := mul_le_mul_of_nonneg_right hge Real.pi_pos.le
            linarith [ht.2, Real.pi_pos]
          have hn1 : 1 ≤ n := Int.cast_pos.mp hn_pos
          have hn2 : n ≤ 2 := by
            have : n < 3 := Int.cast_lt.mp hn_lt3
            omega
          interval_cases n
          · simp at hn
            exact ht_ne.1 hn.symm
          · simp at hn
            exact ht_ne.2 (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg t)]
        refine mul_le_mul_of_nonneg_left ?_ (hK_nonneg t)
        have habs_sin : 0 < |Real.sin t| := abs_pos.mpr hsin0
        have hRk_ge : (3 / 4 : ℝ) ≤ R k := by
          dsimp only [R]
          have : ((k + 4 : ℝ))⁻¹ ≤ 1 / 4 := by
            rw [inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 1 / 4)]
            linarith [Nat.cast_nonneg (α := ℝ) k]
          linarith
        have hRk1 : R k ≤ 1 := (hR_lt1 k).le
        have hnorm_ge : |Real.sin t| ≤ ‖1 - ((R k : ℂ) * circleMap 0 1 t) ^ 2‖ := by
          have hsq : (Real.sin t) ^ 2 ≤ ‖1 - ((R k : ℂ) * circleMap 0 1 t) ^ 2‖ ^ 2 := by
            have hre_im : 1 - ((R k : ℂ) * circleMap 0 1 t) ^ 2 =
                ((1 - (R k) ^ 2 * Real.cos (2 * t) : ℝ) : ℂ) +
                  ((-(R k) ^ 2 * Real.sin (2 * t) : ℝ) : ℂ) * Complex.I := by
              have hcmap2 : (circleMap 0 1 t) ^ 2 =
                  (Real.cos (2 * t) : ℂ) + (Real.sin (2 * t) : ℂ) * Complex.I := by
                simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
                rw [← Complex.exp_nat_mul]
                have harg : (2 : ℕ) * ((t : ℂ) * Complex.I) = ((2 * t : ℝ) : ℂ) * Complex.I := by
                  push_cast; ring
                rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
              rw [mul_pow, hcmap2, ← Complex.ofReal_pow]
              apply Complex.ext <;> simp <;> ring
            rw [hre_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
              Complex.add_im, Complex.mul_im, zero_add]
            have hcos2 : Real.cos (2 * t) = 1 - 2 * (Real.sin t) ^ 2 := by
              rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq t]
            have hsin2 : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
            rw [hcos2, hsin2]
            rw [← sq (1 - (R k) ^ 2 * (1 - 2 * (Real.sin t) ^ 2)),
              ← sq (-(R k) ^ 2 * (2 * Real.sin t * Real.cos t))]
            have hid : (1 - (R k) ^ 2 * (1 - 2 * (Real.sin t) ^ 2)) ^ 2 +
                (-(R k) ^ 2 * (2 * Real.sin t * Real.cos t)) ^ 2 =
                (1 - (R k) ^ 2) ^ 2 +
                  4 * (R k) ^ 2 * (1 - (R k) ^ 2) * (Real.sin t) ^ 2 +
                  4 * (R k) ^ 4 * (Real.sin t) ^ 2 * ((Real.sin t) ^ 2 + (Real.cos t) ^ 2) := by
              ring
            rw [hid, Real.sin_sq_add_cos_sq, mul_one]
            have h1R : 0 ≤ 1 - (R k) ^ 2 := by
              have : (R k) ^ 2 ≤ 1 := by nlinarith [hRk_ge, hRk1]
              linarith
            have h4R4 : 1 ≤ 4 * (R k) ^ 4 := by
              have hR2 : (9 / 16 : ℝ) ≤ (R k) ^ 2 := by nlinarith [hRk_ge]
              have hpow4 : (R k) ^ 4 = ((R k) ^ 2) ^ 2 := by ring
              have : (81 / 256 : ℝ) ≤ (R k) ^ 4 := by nlinarith
              linarith
            have ht1 : 0 ≤ (1 - (R k) ^ 2) ^ 2 := sq_nonneg _
            have ht2 : 0 ≤ 4 * (R k) ^ 2 * (1 - (R k) ^ 2) * (Real.sin t) ^ 2 := by positivity
            have ht3 : (Real.sin t) ^ 2 ≤ 4 * (R k) ^ 4 * (Real.sin t) ^ 2 := by
              nlinarith [sq_nonneg (Real.sin t)]
            linarith
          have h1 := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h1
        have hexp_nonpos : -(1 / p) ≤ 0 := by
          have : 0 ≤ 1 / p := by positivity
          linarith
        calc |h_R k (circleMap 0 1 t)|
            ≤ ‖(1 - ((R k : ℂ) * circleMap 0 1 t) ^ 2) ^ (-(1 / (p : ℂ)))‖ :=
              Complex.abs_re_le_norm _
          _ = ‖1 - ((R k : ℂ) * circleMap 0 1 t) ^ 2‖ ^ (-(1 / p)) := by
              have hexp : -(1 / (p : ℂ)) = ((-(1 / p) : ℝ) : ℂ) := by push_cast; ring
              rw [hexp, Complex.norm_cpow_real]
          _ ≤ (|Real.sin t|) ^ (-(1 / p)) :=
              Real.rpow_le_rpow_of_nonpos habs_sin hnorm_ge hexp_nonpos
      · have hsin_int_half :
            IntervalIntegrable (fun t : ℝ ↦ (|Real.sin t|) ^ (-(1 / p))) volume 0 (π / 2) := by
          have hexp_gt : -1 < -(1 / p) := by
            have : 1 / p < 1 := (div_lt_one hp0).mpr hp
            linarith
          have hrpow : IntervalIntegrable
              (fun t : ℝ ↦ (2 / π) ^ (-(1 / p)) * t ^ (-(1 / p))) volume 0 (π / 2) :=
            (intervalIntegral.intervalIntegrable_rpow' hexp_gt).const_mul _
          have hmeas_sin : Measurable (fun t : ℝ ↦ (|Real.sin t|) ^ (-(1 / p))) := by fun_prop
          refine hrpow.mono_fun' hmeas_sin.aestronglyMeasurable ?_
          refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht ↦ ?_)
          rw [uIoc_of_le (half_pos Real.pi_pos).le] at ht
          have hsin_pos : 0 < Real.sin t :=
            Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_of_le_of_lt ht.2 (half_lt_self Real.pi_pos))
          dsimp only
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_pos hsin_pos]
          have hjordan : 2 / π * t ≤ Real.sin t := Real.mul_le_sin ht.1.le ht.2
          have h2pit_pos : 0 < 2 / π * t := mul_pos (div_pos two_pos Real.pi_pos) ht.1
          have hexp_nonpos : -(1 / p) ≤ 0 := by
            have : 0 ≤ 1 / p := by positivity
            linarith
          calc (Real.sin t) ^ (-(1 / p))
              ≤ (2 / π * t) ^ (-(1 / p)) :=
                Real.rpow_le_rpow_of_nonpos h2pit_pos hjordan hexp_nonpos
            _ = (2 / π) ^ (-(1 / p)) * t ^ (-(1 / p)) :=
                Real.mul_rpow (by positivity) ht.1.le
        have hsin_int_pi :
            IntervalIntegrable (fun t : ℝ ↦ (|Real.sin t|) ^ (-(1 / p))) volume 0 π := by
          refine hsin_int_half.trans ?_
          have hpi_sub : π - π / 2 = π / 2 := by ring
          have hcomp : IntervalIntegrable
              (fun t : ℝ ↦ (|Real.sin (π - t)|) ^ (-(1 / p))) volume (π / 2) π := by
            have h := (hsin_int_half.comp_sub_left π).symm
            simpa [hpi_sub] using h
          exact ⟨hcomp.1.congr_fun (fun t _ ↦ by simp [Real.sin_pi_sub]) measurableSet_Ioc,
            hcomp.2.congr_fun (fun t _ ↦ by simp [Real.sin_pi_sub]) measurableSet_Ioc⟩
        have hsin_int_2pi :
            IntervalIntegrable (fun t : ℝ ↦ (|Real.sin t|) ^ (-(1 / p))) volume 0 (2 * π) := by
          refine hsin_int_pi.trans ?_
          have hcomp : IntervalIntegrable
              (fun t : ℝ ↦ (|Real.sin (t - π)|) ^ (-(1 / p))) volume π (2 * π) := by
            simpa [← two_mul] using hsin_int_pi.comp_sub_right π
          have hcongr : ∀ t : ℝ,
              (|Real.sin (t - π)|) ^ (-(1 / p)) = (|Real.sin t|) ^ (-(1 / p)) := by
            intro t
            have hsin_sub : Real.sin (t - π) = -Real.sin t := by
              have h := Real.sin_add_pi (t - π)
              rw [sub_add_cancel] at h
              linarith
            rw [hsin_sub, abs_neg]
          exact ⟨hcomp.1.congr_fun (fun t _ ↦ hcongr t) measurableSet_Ioc,
            hcomp.2.congr_fun (fun t _ ↦ hcongr t) measurableSet_Ioc⟩
        have hmeas_prod : Measurable (fun t : ℝ ↦
            alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) *
              (|Real.sin t|) ^ (-(1 / p))) := by
          simp only [alphaPoissonKernel_def]
          fun_prop
        refine (hsin_int_2pi.const_mul (max M_K 0)).mono_fun' hmeas_prod.aestronglyMeasurable ?_
        refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht ↦ ?_)
        rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at ht
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg t),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hK_le : alphaPoissonKernel α ((s : ℂ) * star (circleMap 0 1 t)) ≤ max M_K 0 := by
          have := hM_K t ⟨ht.1.le, ht.2⟩
          rw [Real.norm_of_nonneg (hK_nonneg t)] at this
          exact this.trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg (abs_nonneg _) _)
      · have hnull : volume ({π, 2 * π} : Set ℝ) = 0 :=
          (Set.toFinite ({π, 2 * π} : Set ℝ)).measure_zero volume
        have hae_ne : ∀ᵐ t : ℝ, t ∉ ({π, 2 * π} : Set ℝ) :=
          compl_mem_ae_iff.mpr hnull
        filter_upwards [hae_ne] with t ht_ne ht
        rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht_ne
        have hsin0 : Real.sin t ≠ 0 := by
          intro h0
          rw [Real.sin_eq_zero_iff] at h0
          rcases h0 with ⟨n, hn⟩
          have hn_pos : (0 : ℝ) < n := by
            by_contra hle
            push Not at hle
            have : (n : ℝ) * π ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle Real.pi_pos.le
            linarith [ht.1]
          have hn_lt3 : (n : ℝ) < 3 := by
            by_contra hge
            push Not at hge
            have : 3 * π ≤ (n : ℝ) * π := mul_le_mul_of_nonneg_right hge Real.pi_pos.le
            linarith [ht.2, Real.pi_pos]
          have hn1 : 1 ≤ n := Int.cast_pos.mp hn_pos
          have hn2 : n ≤ 2 := by
            have : n < 3 := Int.cast_lt.mp hn_lt3
            omega
          interval_cases n
          · simp at hn
            exact ht_ne.1 hn.symm
          · simp at hn
            exact ht_ne.2 (by linarith)
        refine tendsto_const_nhds.mul ?_
        dsimp only [h_R, rieszFejerTestFnComplex_def]
        refine (Complex.reCLM.continuous.tendsto _).comp ?_
        have hlim_base : Tendsto
            (fun k : ℕ ↦ 1 - ((R k : ℂ) * circleMap 0 1 t) ^ 2) atTop
            (𝓝 (1 - (circleMap 0 1 t) ^ 2)) := by
          have h1 : Tendsto (fun k : ℕ ↦ (R k : ℂ)) atTop (𝓝 (1 : ℂ)) :=
            (Complex.continuous_ofReal.tendsto 1).comp hR_lim
          simpa using tendsto_const_nhds.sub ((h1.mul_const (circleMap 0 1 t)).pow 2)
        have hslit : 1 - (circleMap 0 1 t) ^ 2 ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]
          left
          have hcmap2 : (circleMap 0 1 t) ^ 2 =
              (Real.cos (2 * t) : ℂ) + (Real.sin (2 * t) : ℂ) * Complex.I := by
            simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
            rw [← Complex.exp_nat_mul]
            have harg : (2 : ℕ) * ((t : ℂ) * Complex.I) = ((2 * t : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [harg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
          rw [hcmap2]
          simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
            sub_zero, add_zero]
          have hcos2 : Real.cos (2 * t) = 1 - 2 * (Real.sin t) ^ 2 := by
            rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq t]
          rw [hcos2]
          have hsin_sq_pos : 0 < (Real.sin t) ^ 2 := sq_pos_of_ne_zero hsin0
          linarith
        exact (continuousAt_cpow_const hslit).tendsto.comp hlim_base
    exact le_of_tendsto hdom_tendsto (Eventually.of_forall hR_bound)
  rcases le_or_gt 0 r with hr0 | hr_neg
  · exact ⟨hnonneg_base hr0 hr_1, hupper_base hr0 hr_1⟩
  · have hs0 : 0 ≤ -r := by linarith
    have hs1 : -r < 1 := by linarith
    have hsymm : alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) (r : ℂ) =
        alphaPoissonIntegralReal α (rieszFejerTestFnComplex p) ((-r : ℝ) : ℂ) := by
      rw [alphaPoissonIntegralReal_def, alphaPoissonIntegralReal_def, circleAverage_def,
        circleAverage_def, smul_eq_mul, smul_eq_mul]
      congr 1
      have hperiod : Function.Periodic (fun t : ℝ ↦
          alphaPoissonKernel α (((-r : ℝ) : ℂ) * star (circleMap 0 1 t)) *
            rieszFejerTestFnComplex p (circleMap 0 1 t)) (2 * π) := by
        intro t
        have harg : ((t + 2 * π : ℝ) : ℂ) * Complex.I =
            (t : ℂ) * Complex.I + 2 * (π : ℂ) * Complex.I := by push_cast; ring
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, harg,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hshift := hperiod.intervalIntegral_add_eq 0 π
      have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
        (fun u : ℝ ↦ alphaPoissonKernel α (((-r : ℝ) : ℂ) * star (circleMap 0 1 u)) *
          rieszFejerTestFnComplex p (circleMap 0 1 u)) π
      rw [zero_add, add_comm (2 * π) π, ← hshift, zero_add] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hcmap_pi : circleMap 0 1 (t + π) = -circleMap 0 1 t := by
        have harg : ((t + π : ℝ) : ℂ) * Complex.I =
            (t : ℂ) * Complex.I + (π : ℂ) * Complex.I := by push_cast; ring
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, harg,
          Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      have harg : ((-r : ℝ) : ℂ) * star (circleMap 0 1 (t + π)) =
          (r : ℂ) * star (circleMap 0 1 t) := by
        rw [hcmap_pi, star_neg, Complex.ofReal_neg, neg_mul_neg]
      rw [harg, ← rieszFejerTestFn_eq_complex, ← rieszFejerTestFn_eq_complex,
        rieszFejerTestFn_add_pi]
    rw [hsymm]
    have res := hupper_base hs0 hs1
    rw [show 1 - (-r) ^ 2 = 1 - r ^ 2 by ring] at res
    exact ⟨hnonneg_base hs0 hs1, res⟩

end Papers.arxiv_2410_12137
