module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander G. Ramm, "On the Laplace
   transform", arXiv:2411.12932v1, https://arxiv.org/abs/2411.12932v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2411_12932.Defs

import PaperLib.Analysis.Fourier.HardyHalfLine.Factorization
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Paley--Wiener Theorem on the Right Half-Plane (`arXiv:2411.12932`, Proposition 1)

Formalization of Proposition 1 of `arXiv:2411.12932` under standard Lean axioms: a function $F$
analytic on $\{p \in \mathbb{C} : \mathrm{Re}(p) > 0\}$ satisfies $\sup_{\sigma > 0}
\int_{-\infty}^\infty |F(\sigma + i s)|^2\,ds < \infty$ (equivalently, extends to $\sigma \ge 0$
with $\sup_{\sigma \ge 0}$) iff $F$ is the Laplace transform of some $f \in L^2((0, \infty))$.

## Main declarations

- `Papers.«arxiv-2411.12932».paleyWiener_forward_ray_decay`, `..._analytic`, `..._parseval`,
  `..._forward`: forward ray decay, holomorphy, Parseval identity, and $H^2(\mathbb{C}_+)$
  extension to $\sigma \ge 0$.
- `Papers.«arxiv-2411.12932».paleyWiener_converse`, `..._converse_nonneg`, `..._iff`,
  `..._nonneg_iff`: converse and full characterizations.

## Source correspondence

In `main.tex`:
- Section 2(d) (`Proposition 1`, `\label{e24}`–`\label{e26}`): `paleyWiener_forward_ray_decay`,
  `paleyWiener_forward_analytic`, `paleyWiener_forward_parseval`, `paleyWiener_forward`,
  `paleyWiener_converse`, `paleyWiener_converse_nonneg`, `paleyWiener_iff`,
  `paleyWiener_nonneg_iff`.

## Formalization notes

See `README.md#formalization-notes`. (Proposition 1 is proved in Lean using standard Lean
axioms, without relying on the paper's flawed appeal to Theorem 1.)
-/

public section

namespace Papers.arxiv_2411_12932

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform Real

/-! ### Private Measure-Theoretic & Analytic Utilities -/

private lemma isOpen_re_gt (σ₀ : ℝ) : IsOpen {p : ℂ | σ₀ < p.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma quasiMeasurePreserving_mul_left_real {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ ↦ c * x) volume volume := by
  have hmap : Measure.map (fun x : ℝ ↦ c • x) (volume : Measure ℝ) =
      ENNReal.ofReal |(c ^ Module.finrank ℝ ℝ)⁻¹| • volume :=
    Measure.map_addHaar_smul volume hc
  refine ⟨(continuous_const.mul continuous_id :
    Continuous fun x : ℝ ↦ c * x).measurable.aemeasurable, ?_⟩
  simp_rw [← smul_eq_mul]; rw [hmap]
  exact Measure.AbsolutelyContinuous.rfl.smul_left _

private lemma integrable_mul_of_memLp_two {μ : Measure ℝ}
    {f g : ℝ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun t : ℝ ↦ f t * g t) μ := by
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  refine ((hf2.add hg2).div_const 2).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
  rw [Pi.add_apply, norm_mul]; nlinarith [sq_nonneg (‖f t‖ - ‖g t‖)]

private lemma norm_sq_lp_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℝ} (u : Lp E 2 μ) :
    ‖u‖ ^ 2 = ∫ t : ℝ, ‖(u : ℝ → E) t‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]

private lemma norm_sq_toLp_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 ∂μ := by
  rw [norm_sq_lp_eq_integral]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])

private lemma memLp_real_exp_neg_Ioi {r : ℝ} (hr : 0 < r) :
    MemLp (fun t : ℝ ↦ Real.exp (-r * t)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  refine (memLp_two_iff_integrable_sq_norm (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).aestronglyMeasurable).mpr
    ((integrableOn_exp_mul_Ioi (a := -(2 * r)) (by linarith) 0).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi)
  simp only [Function.comp_apply, Pi.mul_apply, id_eq]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  exact congrArg Real.exp (by push_cast; ring)

private lemma memLp_cexp_neg_Ioi {p : ℂ} (hp : 0 < p.re) :
    MemLp (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ))) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  refine (memLp_two_iff_integrable_sq_norm (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable).mpr
    ((integrableOn_exp_mul_Ioi (a := -(2 * p.re)) (by linarith) 0).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi)
  simp only [Function.comp_apply, Pi.mul_apply]
  rw [Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, ← Real.exp_nat_mul]
  exact congrArg Real.exp (by push_cast; ring)

private lemma integrableOn_exp_neg_mul_norm_sq {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) {σ : ℝ} (hσ : 0 ≤ σ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * σ * t) * ‖f t‖ ^ 2) (Ioi (0 : ℝ)) volume := by
  refine ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.norm.pow 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [hσ, ht_pos]))

/-! ### Part 1: Forward Direction (`Proposition 1`, forward) -/

/-- Cauchy--Schwarz decay estimate on vertical rays in $\{p : 0 < \mathrm{Re}(p)\}$:
if $f \in L^2((0, \infty))$ and $\mathrm{Re}(p) > 0$, then $t \mapsto e^{-pt} f(t)$ is integrable
on $(0, \infty)$ and $|(\mathcal{L}f)(p)|^2 \le \frac{1}{2\,\mathrm{Re}(p)}
\int_0^\infty |f(t)|^2\,dt$. -/
theorem paleyWiener_forward_ray_decay {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) {p : ℂ} (hp : 0 < p.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) * f t) (Ioi 0) volume ∧
      ‖LaplaceTransform.complexLaplace f p‖ ^ 2 ≤
        (∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2) / (2 * p.re) := by
  refine ⟨integrable_mul_of_memLp_two (memLp_cexp_neg_Ioi hp) hf, ?_⟩
  let μ := volume.restrict (Ioi (0 : ℝ))
  let e : ℝ → ℝ := fun t ↦ Real.exp (-p.re * t)
  have he_mem : MemLp e 2 μ := memLp_real_exp_neg_Ioi hp
  have hf_norm_mem : MemLp (fun t : ℝ ↦ ‖f t‖) 2 μ := hf.norm
  let u : Lp ℝ 2 μ := he_mem.toLp e
  let v : Lp ℝ 2 μ := hf_norm_mem.toLp (fun t : ℝ ↦ ‖f t‖)
  have hnorm_le_int : ‖LaplaceTransform.complexLaplace f p‖ ≤ ∫ t in Ioi (0 : ℝ), e t * ‖f t‖ := by
    rw [LaplaceTransform.complexLaplace_def]
    refine (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re]
  have hinter_eq : ∫ t in Ioi (0 : ℝ), e t * ‖f t‖ = inner ℝ u v := by
    rw [L2.inner_def]
    refine integral_congr_ae (he_mem.coeFn_toLp.and hf_norm_mem.coeFn_toLp |>.mono
      fun t ⟨ht1, ht2⟩ ↦ ?_)
    dsimp only; rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hsq_le : (∫ t in Ioi (0 : ℝ), e t * ‖f t‖) ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [hinter_eq, ← sq_abs (inner ℝ u v), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  have hu_sq : ‖u‖ ^ 2 = (2 * p.re)⁻¹ := by
    rw [norm_sq_toLp_eq_integral he_mem, show (∫ t : ℝ, ‖e t‖ ^ 2 ∂μ) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * p.re) * t) from
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp only [e]; rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
        exact congrArg Real.exp (by push_cast; ring),
      integral_exp_mul_Ioi (a := -(2 * p.re)) (by linarith) 0, mul_zero, Real.exp_zero]
    field_simp [(by linarith : 2 * p.re ≠ 0)]
  have hv_sq : ‖v‖ ^ 2 = ∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2 := by
    rw [norm_sq_toLp_eq_integral hf_norm_mem]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc ‖LaplaceTransform.complexLaplace f p‖ ^ 2
      ≤ (∫ t in Ioi (0 : ℝ), e t * ‖f t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le_int 2
    _ ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := hsq_le
    _ = (∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2) / (2 * p.re) := by rw [hu_sq, hv_sq, div_eq_inv_mul]

/-- Holomorphy of the unilateral Laplace transform: for $f \in L^2((0, \infty))$,
`LaplaceTransform.complexLaplace f` is complex-analytic on
$\{p \in \mathbb{C} : 0 < \mathrm{Re}(p)\}$. -/
theorem paleyWiener_forward_analytic {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    AnalyticOnNhd ℂ (LaplaceTransform.complexLaplace f) {p : ℂ | 0 < p.re} := by
  refine DifferentiableOn.analyticOnNhd (fun p₀ hp₀ ↦ ?_) (isOpen_re_gt 0)
  let r : ℝ := p₀.re / 2
  have hr : 0 < r := half_pos hp₀
  let K : ℂ → ℝ → ℂ := fun p t ↦ Complex.exp (-p * (t : ℂ)) * f t
  let K' : ℂ → ℝ → ℂ := fun p t ↦ -(t : ℂ) * Complex.exp (-p * (t : ℂ)) * f t
  have hp_re : ∀ p ∈ Metric.ball p₀ r, r ≤ p.re := fun p hp ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have h1 : -(p₀.re / 2) ≤ p.re - p₀.re := (abs_le.mp
      ((by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (p - p₀) :
        |p.re - p₀.re| ≤ ‖p - p₀‖).trans hp.le)).1
    dsimp only [r]; linarith
  have hdom_int : IntegrableOn (fun t : ℝ ↦ (r / 2)⁻¹ * (Real.exp (-(r / 2) * t) * ‖f t‖))
      (Ioi (0 : ℝ)) volume := by
    refine IntegrableOn.congr_fun ((paleyWiener_forward_ray_decay hf (p := ((r / 2 : ℝ) : ℂ))
      (by simpa using half_pos hr)).1.norm.const_mul (r / 2)⁻¹) (fun t _ ↦ ?_) measurableSet_Ioi
    rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re]
  have hbd : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ p ∈ Metric.ball p₀ r,
      ‖K' p t‖ ≤ (r / 2)⁻¹ * (Real.exp (-(r / 2) * t) * ‖f t‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht p hp
    have ht_pos : 0 < t := ht
    have hmul_exp : (r / 2) * t * Real.exp (-p.re * t) ≤ Real.exp (-(r / 2) * t) :=
      calc (r / 2) * t * Real.exp (-p.re * t)
          ≤ Real.exp ((r / 2) * t) * Real.exp (-p.re * t) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((r / 2) * t)])
              (Real.exp_pos _).le
        _ = Real.exp ((r / 2 - p.re) * t) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(r / 2) * t) := Real.exp_le_exp.mpr (by nlinarith [hp_re p hp, ht_pos])
    have hdiv : t * Real.exp (-p.re * t) ≤ (r / 2)⁻¹ * Real.exp (-(r / 2) * t) := by
      rw [inv_mul_eq_div, le_div_iff₀ (half_pos hr)]; linarith [hmul_exp]
    dsimp only [K']
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ p ∈ Metric.ball p₀ r,
      HasDerivAt (fun z : ℂ ↦ K z t) (K' p t) p := .of_forall fun t p _ ↦
    (((hasDerivAt_id p).neg.mul_const (t : ℂ)).cexp.mul_const (f t)).congr_deriv
      (by dsimp only [K']; simp only [Pi.neg_apply, id_eq]; ring)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := K')
    (Metric.ball_mem_nhds p₀ hr)
    (.of_forall fun p ↦ (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)
    (paleyWiener_forward_ray_decay hf hp₀).1
    ((Complex.continuous_ofReal.neg.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) hbd hdom_int hdiff).2
  rw [show LaplaceTransform.complexLaplace f = fun p ↦ ∫ t in Ioi (0 : ℝ), K p t from
    funext fun p ↦ LaplaceTransform.complexLaplace_def f p]
  exact hd.differentiableAt.differentiableWithinAt

private def rescaledHalfLine (f : ℝ → ℂ) (σ : ℝ) (ξ : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ)) *
    ((Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ (Real.exp (-σ * t) : ℂ) * f t)) (2 * Real.pi * ξ)

private lemma rescaledHalfLine_memLp {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) {σ : ℝ} (hσ : 0 ≤ σ) :
    MemLp (rescaledHalfLine f σ) 2 volume ∧
      ∫ ξ : ℝ, ‖rescaledHalfLine f σ ξ‖ ^ 2 =
        2 * Real.pi * ∫ t in Ioi (0 : ℝ), Real.exp (-2 * σ * t) * ‖f t‖ ^ 2 := by
  have hmeas_g : AEStronglyMeasurable (rescaledHalfLine f σ) volume :=
    (((aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr
      ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
        hf.aestronglyMeasurable)).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_mul_left_real Real.two_pi_pos.ne')).const_mul _
  have hcomp_w := ((integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_neg_mul_norm_sq hf hσ)).comp_mul_left' Real.two_pi_pos.ne'
  have hnorm_sq_eq : (fun ξ : ℝ ↦ ‖rescaledHalfLine f σ ξ‖ ^ 2) = fun ξ : ℝ ↦
      (2 * Real.pi) ^ 2 * ((Ioi (0 : ℝ)).indicator
        (fun t : ℝ ↦ Real.exp (-2 * σ * t) * ‖f t‖ ^ 2)) (2 * Real.pi * ξ) := by
    ext ξ; dsimp only [rescaledHalfLine]
    by_cases h2 : 2 * Real.pi * ξ ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h2, indicator_of_mem h2, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul,
        show Real.exp ((2 : ℕ) * (-σ * (2 * Real.pi * ξ))) =
          Real.exp (-2 * σ * (2 * Real.pi * ξ)) from congrArg Real.exp (by push_cast; ring)]
    · rw [indicator_of_notMem h2, indicator_of_notMem h2, mul_zero, norm_zero,
        zero_pow (by norm_num), mul_zero]
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas_g).mpr (by
    rw [hnorm_sq_eq]; exact hcomp_w.const_mul ((2 * Real.pi) ^ 2)), ?_⟩
  rw [hnorm_sq_eq, integral_const_mul,
    Measure.integral_comp_mul_left ((Ioi (0 : ℝ)).indicator
      (fun t : ℝ ↦ Real.exp (-2 * σ * t) * ‖f t‖ ^ 2)) (2 * Real.pi),
    smul_eq_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos), integral_indicator measurableSet_Ioi]
  field_simp [Real.two_pi_pos.ne']

private lemma rescaledHalfLine_integrable {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (rescaledHalfLine f σ) volume := by
  have hray : IntegrableOn (fun t : ℝ ↦ (Real.exp (-σ * t) : ℂ) * f t) (Ioi 0) volume := by
    simpa [Complex.ofReal_exp] using
      (paleyWiener_forward_ray_decay hf (p := (σ : ℂ)) (by simpa using hσ)).1
  exact (((integrable_indicator_iff measurableSet_Ioi).mpr hray).comp_mul_left'
    Real.two_pi_pos.ne').const_mul (2 * (Real.pi : ℂ))

private lemma fourier_rescaledHalfLine_eq {f : ℝ → ℂ} {σ : ℝ} (s : ℝ) :
    𝓕 (rescaledHalfLine f σ) s = LaplaceTransform.complexLaplace f ((σ : ℂ) + (s : ℂ) * I) := by
  rw [Real.fourier_real_eq_integral_exp_smul, LaplaceTransform.complexLaplace_def]
  have hrew : (fun ξ : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * ξ * s) * I) • rescaledHalfLine f σ ξ) =
      fun ξ : ℝ ↦ (2 * (Real.pi : ℂ)) * ((Ioi (0 : ℝ)).indicator (fun t : ℝ ↦
        Complex.exp (-((σ : ℂ) + (s : ℂ) * I) * (t : ℂ)) * f t)) (2 * Real.pi * ξ) := by
    ext ξ; dsimp only [rescaledHalfLine]; rw [smul_eq_mul]
    by_cases h2 : 2 * Real.pi * ξ ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h2, indicator_of_mem h2, Complex.ofReal_exp,
        show Complex.exp (↑(-2 * Real.pi * ξ * s) * I) *
            ((2 * (Real.pi : ℂ)) * (Complex.exp ((-σ * (2 * Real.pi * ξ) : ℝ) : ℂ) *
              f (2 * Real.pi * ξ))) = (2 * (Real.pi : ℂ)) *
            ((Complex.exp (↑(-2 * Real.pi * ξ * s) * I) *
              Complex.exp ((-σ * (2 * Real.pi * ξ) : ℝ) : ℂ)) * f (2 * Real.pi * ξ)) by ring,
        ← Complex.exp_add]
      exact congrArg (fun z ↦ (2 * (Real.pi : ℂ)) * (Complex.exp z * f (2 * Real.pi * ξ)))
        (by push_cast; ring)
    · rw [indicator_of_notMem h2, indicator_of_notMem h2, mul_zero, mul_zero]
  rw [hrew, integral_const_mul,
    Measure.integral_comp_mul_left ((Ioi (0 : ℝ)).indicator (fun t : ℝ ↦
      Complex.exp (-((σ : ℂ) + (s : ℂ) * I) * (t : ℂ)) * f t)) (2 * Real.pi),
    Complex.real_smul, abs_of_pos (inv_pos.mpr Real.two_pi_pos),
    integral_indicator measurableSet_Ioi]
  push_cast; field_simp [Real.pi_ne_zero]

/-- Exact Parseval--Plancherel identity along every vertical line $\mathrm{Re}(p) = \sigma > 0$:
for $f \in L^2((0, \infty))$ and $\sigma > 0$,
$\int_{-\infty}^\infty |(\mathcal{L}f)(\sigma + i s)|^2\,ds =
2\pi \int_0^\infty e^{-2\sigma t} |f(t)|^2\,dt$. -/
theorem paleyWiener_forward_parseval {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun s : ℝ ↦
        ‖LaplaceTransform.complexLaplace f ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2) volume ∧
      ∫ s : ℝ, ‖LaplaceTransform.complexLaplace f ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2 =
        2 * Real.pi * ∫ t in Ioi (0 : ℝ), Real.exp (-2 * σ * t) * ‖f t‖ ^ 2 := by
  obtain ⟨hg_mem, hg_int_eq⟩ := rescaledHalfLine_memLp hf hσ.le
  have hg_int := rescaledHalfLine_integrable hf hσ
  have hF_mem := hg_int.memLp_fourier_two hg_mem
  have heq_norm : (fun s : ℝ ↦
      ‖LaplaceTransform.complexLaplace f ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2) =
      fun s : ℝ ↦ ‖𝓕 (rescaledHalfLine f σ) s‖ ^ 2 :=
    funext fun s ↦ by rw [fourier_rescaledHalfLine_eq]
  have hL2_eq : ∫ s : ℝ, ‖𝓕 (rescaledHalfLine f σ) s‖ ^ 2 =
      ∫ ξ : ℝ, ‖rescaledHalfLine f σ ξ‖ ^ 2 := by
    have h1 : ∫ s : ℝ, ‖𝓕 (rescaledHalfLine f σ) s‖ ^ 2 =
        ‖(𝓕 (hg_mem.toLp (rescaledHalfLine f σ)) : Lp ℂ 2 volume)‖ ^ 2 := by
      rw [norm_sq_lp_eq_integral]
      exact integral_congr_ae ((hg_int.coeFn_fourier_toLp hg_mem).symm.mono fun s hs ↦ by
        dsimp only; rw [hs])
    rw [h1, Lp.norm_fourier_eq, norm_sq_toLp_eq_integral hg_mem]
  refine ⟨?_, ?_⟩
  · rw [heq_norm]; exact (memLp_two_iff_integrable_sq_norm hF_mem.aestronglyMeasurable).mp hF_mem
  · rw [heq_norm, hL2_eq, hg_int_eq]

/-- Forward Paley--Wiener theorem on the right half-plane: for $f \in L^2((0, \infty))$,
`LaplaceTransform.complexLaplace f` is analytic on $\{p : 0 < \mathrm{Re}(p)\}$, satisfies
`HasHalfPlaneL2Bound (LaplaceTransform.complexLaplace f) (2 * π * ∫ t in Ioi 0, ‖f t‖ ^ 2)`,
and extends to `Fext` agreeing on $\{p : 0 < \mathrm{Re}(p)\}$ with
`HasHalfPlaneL2BoundNonneg`. -/
theorem paleyWiener_forward {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ)))) :
    AnalyticOnNhd ℂ (LaplaceTransform.complexLaplace f) {p : ℂ | 0 < p.re} ∧
      HasHalfPlaneL2Bound (LaplaceTransform.complexLaplace f)
        (2 * Real.pi * ∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2) ∧
      ∃ Fext : ℂ → ℂ,
        Set.EqOn Fext (LaplaceTransform.complexLaplace f) {p : ℂ | 0 < p.re} ∧
        HasHalfPlaneL2BoundNonneg Fext (2 * Real.pi * ∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2) := by
  have hanal := paleyWiener_forward_analytic hf
  have hbd_open : HasHalfPlaneL2Bound (LaplaceTransform.complexLaplace f)
      (2 * Real.pi * ∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2) := by
    rw [hasHalfPlaneL2Bound_iff]; intro σ hσ
    obtain ⟨hint_s, heq_s⟩ := paleyWiener_forward_parseval hf hσ
    refine ⟨hint_s, heq_s.le.trans (mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le)⟩
    refine setIntegral_mono_on (integrableOn_exp_neg_mul_norm_sq hf hσ.le)
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
      measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    exact mul_le_of_le_one_left (sq_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hσ, ht_pos]))
  obtain ⟨hg0_mem, hg0_int⟩ := rescaledHalfLine_memLp hf le_rfl
  let u0 : Lp ℂ 2 volume := 𝓕 (hg0_mem.toLp (rescaledHalfLine f 0))
  classical
  let Fext : ℂ → ℂ := fun p ↦
    if 0 < p.re then LaplaceTransform.complexLaplace f p
    else if p.re = 0 then (u0 : ℝ → ℂ) p.im else 0
  refine ⟨hanal, hbd_open, Fext, fun p hp ↦ ite_eq_left_iff.mpr fun h ↦ (h hp).elim, ?_⟩
  rw [hasHalfPlaneL2BoundNonneg_iff]; intro σ hσ
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · simp_rw [show ∀ s : ℝ, Fext (((0 : ℝ) : ℂ) + (s : ℂ) * I) = (u0 : ℝ → ℂ) s from
      fun s ↦ by simp [Fext]]
    refine ⟨(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u0)).mp (Lp.memLp u0), ?_⟩
    rw [← norm_sq_lp_eq_integral u0]; dsimp only [u0]
    rw [Lp.norm_fourier_eq, norm_sq_toLp_eq_integral hg0_mem, hg0_int]
    exact le_of_eq (congrArg (2 * Real.pi * ·)
      (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp))
  · simp_rw [show ∀ s : ℝ, Fext ((σ : ℂ) + (s : ℂ) * I) =
        LaplaceTransform.complexLaplace f ((σ : ℂ) + (s : ℂ) * I) from
      fun s ↦ ite_eq_left_iff.mpr fun h ↦ (h (by simpa using hσ_pos)).elim]
    exact (hasHalfPlaneL2Bound_iff.mp hbd_open) σ hσ_pos

/-! ### Part 2: Converse Direction (`Proposition 1`, converse) -/

private lemma isRightHalfPlaneHardy_of_L2 {F : ℂ → ℂ}
    (hF_anal : AnalyticOnNhd ℂ F {p : ℂ | 0 < p.re}) {C : ℝ}
    (hF_bd : HasHalfPlaneL2Bound F C) {σ : ℝ} (hσ : 0 < σ) :
    Complex.IsRightHalfPlaneHardy F
      (fun s : ℝ ↦ F (((σ / 2 : ℝ) : ℂ) + (s : ℂ) * I)) (σ / 2) := by
  rw [hasHalfPlaneL2Bound_iff] at hF_bd
  have hC0 : 0 ≤ C := le_trans (integral_nonneg fun _ ↦ sq_nonneg _) (hF_bd 1 one_pos).2
  have hre_pos : ∀ {a : ℝ}, 0 ≤ a → ∀ s : ℝ,
      0 < (((σ / 2 + a : ℝ) : ℂ) + (s : ℂ) * I).re := fun ha s ↦ by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]; linarith [half_pos hσ]
  have hcont : Continuous (fun s : ℝ ↦ F (((σ / 2 : ℝ) : ℂ) + (s : ℂ) * I)) :=
    hF_anal.continuousOn.comp_continuous (by fun_prop) fun s ↦ by simpa using hre_pos le_rfl s
  rw [Complex.isRightHalfPlaneHardy_iff]
  refine ⟨hF_anal.mono fun p hp ↦ lt_trans (half_pos hσ) hp, hcont.aestronglyMeasurable, ?_,
    C, hC0, ?_, ?_⟩
  · intro a b hab
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ F (((σ / 2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I))
        (Set.Icc 0 1 ×ˢ Set.Icc a b) :=
      hF_anal.continuousOn.comp (by fun_prop) fun p hp ↦ hre_pos hp.1.1 p.2
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
      ((hc1.sub (hcont.comp continuous_snd).continuousOn).norm.pow 2)
    have hlim : Tendsto (fun ε : ℝ ↦ ∫ t in a..b,
        ‖F (((σ / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I) -
          F (((σ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2) (𝓝[>] 0) (𝓝 (∫ _ in a..b, (0 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ max M 0) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        exact (((hF_anal.continuousOn.comp_continuous (by fun_prop)
          fun t ↦ hre_pos hε.1.le t).sub hcont).norm.pow 2).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        filter_upwards with t ht
        rw [Set.uIoc_of_le hab] at ht; rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (hM ⟨(ε, t), ⟨⟨hε.1.le, hε.2.le⟩, ⟨ht.1.le, ht.2⟩⟩, rfl⟩).trans (le_max_left M 0)
      · filter_upwards with t _
        have hc_at : ContinuousAt (fun ε : ℝ ↦ F (((σ / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I)) 0 :=
          (hF_anal.continuousOn.continuousAt ((isOpen_re_gt 0).mem_nhds
            (by simp [half_pos hσ]))).comp (by fun_prop)
        have hsub : ContinuousAt (fun ε : ℝ ↦ ‖F (((σ / 2 + ε : ℝ) : ℂ) + (t : ℂ) * I) -
            F (((σ / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2) 0 :=
          (hc_at.sub continuousAt_const).norm.pow 2
        simpa using hsub.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hlim
  · intro a
    refine ⟨(hcont.norm.pow 2).continuousOn.integrableOn_Icc, ?_⟩
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_le_integral (hF_bd (σ / 2) (half_pos hσ)).1
      (.of_forall fun _ ↦ sq_nonneg _)).trans (hF_bd (σ / 2) (half_pos hσ)).2
  · intro ε hε a
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_le_integral (hF_bd (σ / 2 + ε) (by linarith)).1
      (.of_forall fun _ ↦ sq_nonneg _)).trans (hF_bd (σ / 2 + ε) (by linarith)).2

private lemma norm_damp_ge_one {δ : ℝ} (hδ : 0 < δ) {q : ℂ} (hq : 0 ≤ q.re) :
    1 ≤ ‖(1 : ℂ) + (δ : ℂ) * q‖ := by
  have hre : 1 ≤ ((1 : ℂ) + (δ : ℂ) * q).re := by
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; nlinarith
  exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

private lemma damped_hasHalfPlaneDecay {F : ℂ → ℂ}
    (hF_anal : AnalyticOnNhd ℂ F {p : ℂ | 0 < p.re}) {C : ℝ}
    (hF_bd : HasHalfPlaneL2Bound F C) {δ : ℝ} (hδ : 0 < δ) :
    HasHalfPlaneDecay 0 0 (fun q : ℂ ↦ F q / (1 + (δ : ℂ) * q) ^ 2) := by
  rw [hasHalfPlaneDecay_iff]
  have hden_ne : ∀ q : ℂ, 0 < q.re → (1 : ℂ) + (δ : ℂ) * q ≠ 0 := fun q hq h0 ↦ by
    have h1 := norm_damp_ge_one hδ hq.le; rw [h0, norm_zero] at h1; linarith
  refine ⟨hF_anal.differentiableOn.div (by fun_prop) fun q hq ↦ pow_ne_zero 2 (hden_ne q hq),
    fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨M, hM, hF_le⟩ :=
    (isRightHalfPlaneHardy_of_L2 hF_anal hF_bd hσ₁).exists_norm_le_on_re_ge (half_pos hσ₁)
  let m : ℝ := min 1 (δ ^ 2)
  have hm : 0 < m := lt_min zero_lt_one (sq_pos_of_pos hδ)
  refine ⟨2 * M / m, by positivity, fun q hq ↦ ?_⟩
  have hq0 : 0 ≤ q.re := (hσ₁.trans_le hq).le
  have hden_sq : (m / 2) * (1 + ‖q‖) ^ 2 ≤ ‖(1 : ℂ) + (δ : ℂ) * q‖ ^ 2 := by
    have hnsq := Complex.normSq_eq_norm_sq ((1 : ℂ) + (δ : ℂ) * q)
    rw [Complex.normSq_apply] at hnsq
    have hq_sq := Complex.normSq_eq_norm_sq q; rw [Complex.normSq_apply] at hq_sq
    have hre : ((1 : ℂ) + (δ : ℂ) * q).re = 1 + δ * q.re := by simp
    have him : ((1 : ℂ) + (δ : ℂ) * q).im = δ * q.im := by simp
    rw [hre, him] at hnsq
    have h1 : 1 + δ ^ 2 * ‖q‖ ^ 2 ≤ ‖(1 : ℂ) + (δ : ℂ) * q‖ ^ 2 := by
      nlinarith [mul_nonneg hδ.le hq0]
    have h2 : m * (1 + ‖q‖ ^ 2) ≤ 1 + δ ^ 2 * ‖q‖ ^ 2 := by
      nlinarith [min_le_left 1 (δ ^ 2), min_le_right 1 (δ ^ 2), sq_nonneg ‖q‖]
    nlinarith [sq_nonneg (‖q‖ - 1)]
  rw [norm_div, norm_pow, zero_add]
  calc ‖F q‖ / ‖(1 : ℂ) + (δ : ℂ) * q‖ ^ 2
      ≤ M / ((m / 2) * (1 + ‖q‖) ^ 2) :=
        div_le_div₀ hM (hF_le q (by linarith)) (by positivity) hden_sq
    _ = (2 * M / m) / (1 + ‖q‖) ^ 2 := by
        field_simp [hm.ne', (by positivity : (1 + ‖q‖) ^ 2 ≠ 0)]

private lemma bromwich_exp_neg_eq_fourier (σ : ℝ) (H : ℂ → ℂ) (t : ℝ) :
    (Real.exp (-σ * t) : ℂ) * bromwichHalfPlane σ H t =
      (2 * (Real.pi : ℂ))⁻¹ *
        𝓕 (fun s : ℝ ↦ H ((σ : ℂ) - (s : ℂ) * I)) (t / (2 * Real.pi)) := by
  rw [bromwichHalfPlane_def, verticalLineIntegral_def, Real.fourier_real_eq_integral_exp_smul,
    ← mul_assoc, mul_comm (Real.exp (-σ * t) : ℂ) (1 / (2 * (Real.pi : ℂ))), mul_assoc,
    ← integral_const_mul, one_div]
  conv_rhs => rw [← integral_neg_eq_self]
  congr 1; refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
  rw [smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  have hpi : -2 * Real.pi * (-y) * (t / (2 * Real.pi)) = y * t := by field_simp [Real.pi_ne_zero]
  rw [hpi]
  exact congrArg₂ (· * ·) (congrArg Complex.exp (by push_cast; ring)) (congrArg H (by ring))

private def scaledFourier (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * w (t / (2 * Real.pi))

private lemma scaledFourier_norm_sq_eq (w : ℝ → ℂ) (t : ℝ) :
    ‖scaledFourier w t‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * ‖w (t / (2 * Real.pi))‖ ^ 2 := by
  dsimp only [scaledFourier]
  rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, mul_pow]

private lemma scaledFourier_integrable_sq (w : Lp ℂ 2 volume) :
    Integrable (fun t : ℝ ↦ ‖scaledFourier w t‖ ^ 2) volume := by
  have hw_sq : Integrable (fun ξ : ℝ ↦ ‖(w : ℝ → ℂ) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  exact ((hw_sq.comp_div Real.two_pi_pos.ne').const_mul ((2 * Real.pi)⁻¹ ^ 2)).congr
    (.of_forall fun t ↦ (scaledFourier_norm_sq_eq w t).symm)

private lemma scaledFourier_memLp (w : Lp ℂ 2 volume) :
    MemLp (scaledFourier w) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (measurable_const.mul
    ((Lp.stronglyMeasurable w).measurable.comp
      (measurable_id.div_const (2 * Real.pi)))).aestronglyMeasurable).mpr
    (scaledFourier_integrable_sq w)

private lemma scaledFourier_norm_sq (w : Lp ℂ 2 volume) :
    ∫ t : ℝ, ‖scaledFourier w t‖ ^ 2 = (2 * Real.pi)⁻¹ * ‖w‖ ^ 2 := by
  rw [show (fun t : ℝ ↦ ‖scaledFourier w t‖ ^ 2) = fun t : ℝ ↦
      (2 * Real.pi)⁻¹ ^ 2 * ‖(w : ℝ → ℂ) (t / (2 * Real.pi))‖ ^ 2 from
    funext (scaledFourier_norm_sq_eq w), integral_const_mul,
    Measure.integral_comp_div (fun ξ : ℝ ↦ ‖(w : ℝ → ℂ) ξ‖ ^ 2) (2 * Real.pi),
    smul_eq_mul, abs_of_pos Real.two_pi_pos, ← norm_sq_lp_eq_integral w]
  field_simp [Real.pi_ne_zero]

private lemma tendsto_damp_div_atTop (F : ℂ → ℂ) (q : ℂ) :
    Tendsto (fun n : ℕ ↦ F q / (1 + ((1 / (n + 1 : ℝ) : ℝ) : ℂ) * q) ^ 2)
      atTop (𝓝 (F q)) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp
  have hδ0 : Tendsto (fun n : ℕ ↦ ((1 / (n + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop hnat)
  have hden : Tendsto (fun n : ℕ ↦
      (1 + ((1 / (n + 1 : ℝ) : ℝ) : ℂ) * q) ^ 2) atTop (𝓝 (1 : ℂ)) := by
    simpa only [zero_mul, add_zero, one_pow] using
      ((tendsto_const_nhds (x := (1 : ℂ))).add (hδ0.mul_const q)).pow 2
  have hdiv : Tendsto (fun n : ℕ ↦ F q / (1 + ((1 / (n + 1 : ℝ) : ℝ) : ℂ) * q) ^ 2)
      atTop (𝓝 (F q / 1)) := tendsto_const_nhds.div hden one_ne_zero
  rwa [div_one] at hdiv

private lemma halfPlane_slice_repr {F : ℂ → ℂ}
    (hF_anal : AnalyticOnNhd ℂ F {p : ℂ | 0 < p.re}) {C : ℝ}
    (hF_bd : HasHalfPlaneL2Bound F C) {σ : ℝ} (hσ : 0 < σ) :
    ∃ g : ℝ → ℂ, Measurable g ∧ MemLp g 2 volume ∧ (∫ t : ℝ, ‖g t‖ ^ 2 ≤ C / (2 * Real.pi)) ∧
      ∀ p : ℂ, σ < p.re →
        F p = ∫ t in Ioi (0 : ℝ), Complex.exp (-(p - (σ : ℂ)) * (t : ℂ)) * g t := by
  have hF_bd_raw := hasHalfPlaneL2Bound_iff.mp hF_bd
  obtain ⟨u, hu_eq, _⟩ :=
    MeasureTheory.Lp.isPaleyWienerOn_Ioi_zero_of_halfPlane_bound hF_anal.differentiableOn
      hF_bd_raw hσ
  let g : ℝ → ℂ := scaledFourier (𝓕 u : Lp ℂ 2 volume)
  have hg_meas : Measurable g := measurable_const.mul
    ((Lp.stronglyMeasurable (𝓕 u)).measurable.comp (measurable_id.div_const (2 * Real.pi)))
  have hg_mem : MemLp g 2 volume := scaledFourier_memLp (𝓕 u)
  have hg_l2_bd : ∫ t : ℝ, ‖g t‖ ^ 2 ≤ C / (2 * Real.pi) := by
    have hu_eq_int : ∫ s : ℝ, ‖(u : ℝ → ℂ) s‖ ^ 2 =
        ∫ s : ℝ, ‖F ((σ : ℂ) - (s : ℂ) * I)‖ ^ 2 :=
      integral_congr_ae (hu_eq.mono fun s hs ↦ by dsimp only; rw [hs])
    have hu_norm : ‖u‖ ^ 2 = ∫ s : ℝ, ‖F ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2 := by
      rw [norm_sq_lp_eq_integral u, hu_eq_int]
      simpa only [sub_eq_add_neg, Complex.ofReal_neg, neg_mul] using
        integral_neg_eq_self (fun s : ℝ ↦ ‖F ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2) volume
    rw [scaledFourier_norm_sq (𝓕 u), Lp.norm_fourier_eq, hu_norm, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hF_bd_raw σ hσ).2 Real.two_pi_pos.le
  refine ⟨g, hg_meas, hg_mem, hg_l2_bd, fun p hp ↦ ?_⟩
  let H : ℝ → ℂ → ℂ := fun δ q ↦ F q / (1 + (δ : ℂ) * q) ^ 2
  let h : ℝ → ℝ → ℂ := fun δ s ↦ H δ ((σ : ℂ) - (s : ℂ) * I)
  have hfσ_sq : Integrable (fun s : ℝ ↦ ‖F ((σ : ℂ) - (s : ℂ) * I)‖ ^ 2) volume := by
    simpa [sub_eq_add_neg, Complex.ofReal_neg] using (hF_bd_raw σ hσ).1.comp_neg
  have hh_props : ∀ δ : ℝ, 0 < δ → Integrable (h δ) volume ∧ MemLp (h δ) 2 volume :=
    fun δ hδ ↦ by
      have hint : Integrable (h δ) volume := by
        simpa [h, sub_eq_add_neg, Complex.ofReal_neg] using
          ((damped_hasHalfPlaneDecay hF_anal hF_bd hδ).verticalIntegrable hσ).comp_neg
      refine ⟨hint, (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr
        (hfσ_sq.mono (hint.aestronglyMeasurable.norm.pow 2) (.of_forall fun s ↦ ?_))⟩
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [h, H]; rw [norm_div, norm_pow]
      exact pow_le_pow_left₀ (by positivity) (div_le_self (norm_nonneg _) (by
        nlinarith [norm_damp_ge_one hδ (q := (σ : ℂ) - (s : ℂ) * I) (by simp [hσ.le])])) 2
  let δn : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hδn_pos : ∀ n : ℕ, 0 < δn n := fun n ↦ by dsimp [δn]; positivity
  let un : ℕ → Lp ℂ 2 volume := fun n ↦ (hh_props (δn n) (hδn_pos n)).2.toLp (h (δn n))
  have hun_tend : Tendsto un atTop (𝓝 u) := by
    have hlim_sq : Tendsto (fun n : ℕ ↦
        ∫ s : ℝ, ‖h (δn n) s - F ((σ : ℂ) - (s : ℂ) * I)‖ ^ 2) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence
        (fun s ↦ 4 * ‖F ((σ : ℂ) - (s : ℂ) * I)‖ ^ 2)
        (fun n ↦ (((hh_props (δn n) (hδn_pos n)).2.aestronglyMeasurable.sub
          (Lp.aestronglyMeasurable u |>.congr hu_eq)).norm.pow 2))
        (hfσ_sq.const_mul 4) (fun n ↦ .of_forall fun s ↦ ?_) (.of_forall fun s ↦ ?_)
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle : ‖h (δn n) s‖ ≤ ‖F ((σ : ℂ) - (s : ℂ) * I)‖ := by
          dsimp only [h, H]; rw [norm_div, norm_pow]
          exact div_le_self (norm_nonneg _) (by
            nlinarith [norm_damp_ge_one (hδn_pos n) (q := (σ : ℂ) - (s : ℂ) * I)
              (by simp [hσ.le])])
        calc ‖h (δn n) s - F ((σ : ℂ) - (s : ℂ) * I)‖ ^ 2
            ≤ (‖h (δn n) s‖ + ‖F ((σ : ℂ) - (s : ℂ) * I)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
          _ ≤ (2 * ‖F ((σ : ℂ) - (s : ℂ) * I)‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = 4 * ‖F ((σ : ℂ) - (s : ℂ) * I)‖ ^ 2 := by ring
      · have htend : Tendsto (fun n : ℕ ↦ h (δn n) s) atTop
            (𝓝 (F ((σ : ℂ) - (s : ℂ) * I))) :=
          tendsto_damp_div_atTop F ((σ : ℂ) - (s : ℂ) * I)
        simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] using
          (htend.sub (tendsto_const_nhds (x := F ((σ : ℂ) - (s : ℂ) * I)))).norm.pow 2
    have hsqrt := hlim_sq.sqrt; rw [Real.sqrt_zero] at hsqrt
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (hsqrt.congr fun n ↦ ?_)
    have hnorm_sq : ∫ s : ℝ, ‖h (δn n) s - F ((σ : ℂ) - (s : ℂ) * I)‖ ^ 2 = ‖un n - u‖ ^ 2 := by
      rw [norm_sq_lp_eq_integral]
      refine integral_congr_ae ((Lp.coeFn_sub (un n) u).and
        (((hh_props (δn n) (hδn_pos n)).2.coeFn_toLp).and hu_eq) |>.mono
        fun s ⟨hsub, h1, h2⟩ ↦ ?_)
      dsimp only [un] at hsub ⊢; rw [hsub, Pi.sub_apply, h1, h2]
    exact (Real.sqrt_eq_iff_eq_sq (integral_nonneg fun _ ↦ sq_nonneg _)
      (norm_nonneg _)).mpr hnorm_sq
  have hFun_tend : Tendsto (fun n : ℕ ↦ (𝓕 (un n) : Lp ℂ 2 volume)) atTop
      (𝓝 (𝓕 u : Lp ℂ 2 volume)) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.continuousAt.tendsto.comp hun_tend
  let bn : ℕ → ℝ → ℂ := fun n t ↦ (Real.exp (-σ * t) : ℂ) * bromwichHalfPlane σ (H (δn n)) t
  let gn : ℕ → ℝ → ℂ := fun n ↦ scaledFourier (𝓕 (un n) : Lp ℂ 2 volume)
  have hqmp_div := quasiMeasurePreserving_mul_left_real (inv_ne_zero Real.two_pi_pos.ne')
  have hbn_eq_gn : ∀ n : ℕ, bn n =ᵐ[volume] gn n := fun n ↦ by
    have hcoe := (hh_props (δn n) (hδn_pos n)).1.coeFn_fourier_toLp
      (hh_props (δn n) (hδn_pos n)).2
    have hcoe_div : (fun t : ℝ ↦ (𝓕 (un n) : Lp ℂ 2 volume) (t / (2 * Real.pi))) =ᵐ[volume]
        fun t : ℝ ↦ 𝓕 (h (δn n)) (t / (2 * Real.pi)) :=
      (hqmp_div.ae hcoe).mono fun t ht ↦ by dsimp only [un]; rwa [inv_mul_eq_div] at ht
    filter_upwards [hcoe_div] with t ht
    dsimp only [bn, gn, scaledFourier]; rw [bromwich_exp_neg_eq_fourier, ht]
  have hbn_mem : ∀ n : ℕ, MemLp (bn n) 2 volume := fun n ↦ by
    have hcont_b : Continuous (bn n) :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        (continuous_bromwichHalfPlane (damped_hasHalfPlaneDecay hF_anal hF_bd (hδn_pos n)) hσ)
    exact (memLp_two_iff_integrable_sq_norm hcont_b.aestronglyMeasurable).mpr
      ((scaledFourier_integrable_sq (𝓕 (un n))).congr
        ((hbn_eq_gn n).symm.mono fun t ht ↦ by dsimp only [gn] at ht; dsimp only; rw [ht]))
  let vn : ℕ → Lp ℂ 2 volume := fun n ↦ (hbn_mem n).toLp (bn n)
  let v : Lp ℂ 2 volume := hg_mem.toLp g
  have hvn_tend : Tendsto vn atTop (𝓝 v) := by
    have hdiff_tend := (tendsto_iff_norm_sub_tendsto_zero.mp hFun_tend).const_mul
      (Real.sqrt (2 * Real.pi)⁻¹)
    rw [mul_zero] at hdiff_tend
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (hdiff_tend.congr fun n ↦ ?_)
    have hvn_sub : ∫ t : ℝ, ‖bn n t - g t‖ ^ 2 = ‖vn n - v‖ ^ 2 := by
      rw [norm_sq_lp_eq_integral]
      refine integral_congr_ae ((Lp.coeFn_sub (vn n) v).and
        ((hbn_mem n).coeFn_toLp.and hg_mem.coeFn_toLp) |>.mono fun t ⟨h1, h2, h3⟩ ↦ ?_)
      dsimp only [vn, v] at h1 ⊢; rw [h1, Pi.sub_apply, h2, h3]
    let w : Lp ℂ 2 volume := 𝓕 (un n) - 𝓕 u
    have hpt : (fun t : ℝ ↦ ‖gn n t - g t‖ ^ 2) =ᵐ[volume]
        fun t : ℝ ↦ ‖scaledFourier (w : ℝ → ℂ) t‖ ^ 2 := by
      filter_upwards [hqmp_div.ae (Lp.coeFn_sub (𝓕 (un n)) (𝓕 u))] with t ht
      rw [inv_mul_eq_div] at ht
      dsimp only [gn, g, scaledFourier, w]; rw [ht, Pi.sub_apply, mul_sub]
    have hsq : ‖vn n - v‖ ^ 2 = (2 * Real.pi)⁻¹ * ‖w‖ ^ 2 := by
      rw [← hvn_sub, integral_congr_ae (show (fun t : ℝ ↦ ‖bn n t - g t‖ ^ 2) =ᵐ[volume]
          fun t : ℝ ↦ ‖gn n t - g t‖ ^ 2 from
        (hbn_eq_gn n).mono fun t ht ↦ by dsimp only; rw [ht]),
        integral_congr_ae hpt, scaledFourier_norm_sq w]
    rw [← Real.sqrt_sq (norm_nonneg (vn n - v)), hsq, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _)]
  let φ : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun t ↦ Complex.exp (-(p - (σ : ℂ)) * (t : ℂ)))
  let ψ : ℝ → ℂ := fun t ↦ star (φ t)
  have hψ_mem : MemLp ψ 2 volume :=
    ((memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).mpr
      (memLp_cexp_neg_Ioi (by simpa using sub_pos.mpr hp))).star
  let wψ : Lp ℂ 2 volume := hψ_mem.toLp ψ
  have hinner_tend : Tendsto (fun n : ℕ ↦ inner ℂ wψ (vn n)) atTop (𝓝 (inner ℂ wψ v)) :=
    ((Continuous.inner continuous_const continuous_id).tendsto v).comp hvn_tend
  have hinner_n : ∀ n : ℕ, inner ℂ wψ (vn n) = H (δn n) p := fun n ↦
    Eq.trans (by
      rw [L2.inner_def, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae
        ((hψ_mem.coeFn_toLp.and (hbn_mem n).coeFn_toLp).mono fun t ⟨h1, h2⟩ ↦ ?_)
      dsimp only [wψ, vn]; rw [h1, h2, RCLike.inner_apply, starRingEnd_apply]
      dsimp only [ψ, φ, bn]; rw [star_star]
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem ht, indicator_of_mem ht, Complex.ofReal_exp, mul_right_comm,
          ← Complex.exp_add]
        exact congrArg (· * bromwichHalfPlane σ (H (δn n)) t)
          (congrArg Complex.exp (by push_cast; ring))
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero])
      (integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq
        (damped_hasHalfPlaneDecay hF_anal hF_bd (hδn_pos n)) hσ (hσ.trans hp))
  have hinner_lim : inner ℂ wψ v =
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(p - (σ : ℂ)) * (t : ℂ)) * g t := by
    rw [L2.inner_def, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ((hψ_mem.coeFn_toLp.and hg_mem.coeFn_toLp).mono fun t ⟨h1, h2⟩ ↦ ?_)
    dsimp only [wψ, v]; rw [h1, h2, RCLike.inner_apply, starRingEnd_apply]
    dsimp only [ψ, φ]; rw [star_star]
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, mul_comm]
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
  rw [← hinner_lim]
  exact tendsto_nhds_unique (tendsto_damp_div_atTop F p) (hinner_tend.congr fun n ↦ hinner_n n)

private lemma halfPlane_slice_compat {F : ℂ → ℂ} {σ₁ σ₂ : ℝ} {g₁ g₂ : ℝ → ℂ}
    (hg₁ : MemLp g₁ 2 volume) (hg₂ : MemLp g₂ 2 volume)
    (hrep₁ : ∀ p : ℂ, σ₁ < p.re →
      F p = ∫ t in Ioi (0 : ℝ), Complex.exp (-(p - (σ₁ : ℂ)) * (t : ℂ)) * g₁ t)
    (hrep₂ : ∀ p : ℂ, σ₂ < p.re →
      F p = ∫ t in Ioi (0 : ℝ), Complex.exp (-(p - (σ₂ : ℂ)) * (t : ℂ)) * g₂ t) :
    (fun t : ℝ ↦ (Real.exp (σ₁ * t) : ℂ) * g₁ t) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ (Real.exp (σ₂ * t) : ℂ) * g₂ t := by
  let r : ℝ := max σ₁ σ₂ + 1
  have hr₁ : 0 < r - σ₁ := by dsimp [r]; linarith [le_max_left σ₁ σ₂]
  have hr₂ : 0 < r - σ₂ := by dsimp [r]; linarith [le_max_right σ₁ σ₂]
  let h₁ : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun t ↦ (Real.exp (-(r - σ₁) * t) : ℂ) * g₁ t)
  let h₂ : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun t ↦ (Real.exp (-(r - σ₂) * t) : ℂ) * g₂ t)
  have hh₁_int : Integrable h₁ volume := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrable_mul_of_memLp_two (Complex.ofRealCLM.comp_memLp' (memLp_real_exp_neg_Ioi hr₁))
      (hg₁.restrict _))
  have hh₂_int : Integrable h₂ volume := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrable_mul_of_memLp_two (Complex.ofRealCLM.comp_memLp' (memLp_real_exp_neg_Ioi hr₂))
      (hg₂.restrict _))
  have hF_eval : ∀ (σ' : ℝ) (g' : ℝ → ℂ),
      (∀ q : ℂ, σ' < q.re →
        F q = ∫ t in Ioi (0 : ℝ), Complex.exp (-(q - (σ' : ℂ)) * (t : ℂ)) * g' t) →
      σ' < r → ∀ ξ : ℝ,
      𝓕 ((Ioi (0 : ℝ)).indicator fun t ↦ (Real.exp (-(r - σ') * t) : ℂ) * g' t) ξ =
        F ((r : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) := fun σ' g' hrep hσ' ξ ↦ by
    let p : ℂ := (r : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I
    have hp : σ' < p.re := by dsimp [p]; simpa using hσ'
    rw [hrep p hp, Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul, Complex.ofReal_exp, ← mul_assoc,
        ← Complex.exp_add]
      exact congrArg (· * g' t) (congrArg Complex.exp (by dsimp [p]; push_cast; ring))
    · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
  have hF_diff : 𝓕 (h₁ - h₂) =ᵐ[volume] 0 := .of_forall fun ξ ↦ by
    rw [Pi.zero_apply, hh₁_int.fourier_sub hh₂_int, Pi.sub_apply,
      hF_eval σ₁ g₁ hrep₁ (by linarith), hF_eval σ₂ g₂ hrep₂ (by linarith), sub_self]
  have hae : h₁ =ᵐ[volume] h₂ :=
    ((hh₁_int.sub hh₂_int).ae_eq_zero_of_fourier_ae_eq_zero hF_diff).mono fun _ ht ↦
      sub_eq_zero.mp ht
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Ioi] with t ht hmem
  dsimp only [h₁, h₂] at ht; rw [indicator_of_mem hmem, indicator_of_mem hmem] at ht
  have hexp_ne : (Real.exp (-r * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hrew : ∀ (σ' : ℝ) (g' : ℝ → ℂ),
      (Real.exp (-r * t) : ℂ) * ((Real.exp (σ' * t) : ℂ) * g' t) =
        (Real.exp (-(r - σ') * t) : ℂ) * g' t := fun σ' g' ↦ by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    exact congrArg (· * g' t) (congrArg (fun x : ℝ ↦ (Real.exp x : ℂ)) (by ring))
  exact mul_left_cancel₀ hexp_ne (by rw [hrew σ₁ g₁, hrew σ₂ g₂, ht])

/-- Converse Paley--Wiener theorem on the open right half-plane: if $F$ is analytic on
$\{p : 0 < \mathrm{Re}(p)\}$ and satisfies `HasHalfPlaneL2Bound F C`, then there exists
$f \in L^2((0, \infty))$ vanishing on $(-\infty, 0]$ with $\int_0^\infty |f(t)|^2\,dt \le
C / (2\pi)$ such that $F(p) = (\mathcal{L}f)(p)$ for all $\mathrm{Re}(p) > 0$. -/
theorem paleyWiener_converse {F : ℂ → ℂ}
    (hF_anal : AnalyticOnNhd ℂ F {p : ℂ | 0 < p.re}) {C : ℝ}
    (hF_bd : HasHalfPlaneL2Bound F C) :
    ∃ f : ℝ → ℂ,
      MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      (∀ t : ℝ, t ≤ 0 → f t = 0) ∧
      (∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2 ≤ C / (2 * Real.pi)) ∧
      ∀ p : ℂ, 0 < p.re → F p = LaplaceTransform.complexLaplace f p := by
  have hC0 : 0 ≤ C := le_trans (integral_nonneg fun _ ↦ sq_nonneg _)
    ((hasHalfPlaneL2Bound_iff.mp hF_bd) 1 one_pos).2
  have hslice : ∀ σ : ℝ, 0 < σ → ∃ g : ℝ → ℂ, Measurable g ∧ MemLp g 2 volume ∧
      (∫ t : ℝ, ‖g t‖ ^ 2 ≤ C / (2 * Real.pi)) ∧ ∀ p : ℂ, σ < p.re →
        F p = ∫ t in Ioi (0 : ℝ), Complex.exp (-(p - (σ : ℂ)) * (t : ℂ)) * g t :=
    fun σ hσ ↦ halfPlane_slice_repr hF_anal hF_bd hσ
  classical
  let g1 : ℝ → ℂ := Classical.choose (hslice 1 one_pos)
  have hg1_spec := Classical.choose_spec (hslice 1 one_pos)
  let f : ℝ → ℂ := fun t ↦ if 0 < t then (Real.exp t : ℂ) * g1 t else 0
  have hf_nonpos : ∀ t : ℝ, t ≤ 0 → f t = 0 := fun t ht ↦
    ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht h).elim
  have hf_meas : Measurable f := Measurable.ite measurableSet_Ioi
    ((Complex.continuous_ofReal.comp Real.continuous_exp).measurable.mul hg1_spec.1)
    measurable_const
  have hcompat_slice : ∀ σ : ℝ, ∀ g : ℝ → ℂ, MemLp g 2 volume →
      (∀ p : ℂ, σ < p.re →
        F p = ∫ t in Ioi (0 : ℝ), Complex.exp (-(p - (σ : ℂ)) * (t : ℂ)) * g t) →
      (fun t : ℝ ↦ (Real.exp (-σ * t) : ℂ) * f t) =ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    intro σ g hg_mem hg_rep
    filter_upwards [halfPlane_slice_compat hg1_spec.2.1 hg_mem hg1_spec.2.2.2 hg_rep,
      ae_restrict_mem measurableSet_Ioi] with t ht hmem
    have hf_t : f t = (Real.exp t : ℂ) * g1 t := ite_eq_left_iff.mpr fun h ↦ (h hmem).elim
    have h1 : (Real.exp (1 * t) : ℂ) * g1 t = (Real.exp (σ * t) : ℂ) * g t := ht
    rw [one_mul] at h1
    rw [hf_t, h1, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp
  have hF_eq : ∀ p : ℂ, 0 < p.re → F p = LaplaceTransform.complexLaplace f p := fun p hp ↦ by
    obtain ⟨gσ, _, hgσ_mem, _, hgσ_rep⟩ := hslice (p.re / 2) (half_pos hp)
    rw [hgσ_rep p (by linarith), LaplaceTransform.complexLaplace_def]
    refine integral_congr_ae
      ((hcompat_slice (p.re / 2) gσ hgσ_mem hgσ_rep).mono fun t ht ↦ ?_)
    dsimp only at ht ⊢
    rw [← ht, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    exact congrArg (· * f t) (congrArg Complex.exp (by push_cast; ring))
  let σn : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  let gn : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ENNReal.ofReal (Real.exp (-2 * σn n * t) * ‖f t‖ ^ 2)
  have hgn_meas : ∀ n : ℕ, Measurable (gn n) := fun n ↦ ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (hf_meas.norm.pow_const 2))
  have hgn_mono : Monotone gn := fun m n hmn t ↦ by
    dsimp only [gn]
    by_cases ht : 0 < t
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (sq_nonneg _))
      have hdiv : σn n ≤ σn m :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      nlinarith
    · simp [hf_nonpos t (not_lt.mp ht)]
  have hsup : ∀ t : ℝ, ⨆ n : ℕ, gn n t = ENNReal.ofReal (‖f t‖ ^ 2) := fun t ↦ by
    refine iSup_eq_of_tendsto (fun m n hmn ↦ hgn_mono hmn t) (ENNReal.tendsto_ofReal ?_)
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp
    have hlim : Tendsto (fun n : ℕ ↦ -2 * σn n * t) atTop (𝓝 0) := by
      simpa [σn] using
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat |>.const_mul (-2)).mul_const t
    simpa using ((Real.continuous_exp.tendsto 0).comp hlim).mul_const (‖f t‖ ^ 2)
  have hgn_bd : ∀ n : ℕ, ∫⁻ t in Ioi (0 : ℝ), gn n t ≤ ENNReal.ofReal (C / (2 * Real.pi)) :=
    fun n ↦ by
      obtain ⟨gn_fn, _, hgn_mem, hgn_l2, hgn_rep⟩ := hslice (σn n) (by dsimp [σn]; positivity)
      have hgn_eq : ∫⁻ t in Ioi (0 : ℝ), gn n t =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖gn_fn t‖ ^ 2) :=
        lintegral_congr_ae ((hcompat_slice (σn n) gn_fn hgn_mem hgn_rep).mono fun t ht ↦ by
          dsimp only [gn]; dsimp only at ht
          rw [← ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
            mul_pow, ← Real.exp_nat_mul]
          exact congrArg ENNReal.ofReal (congrArg (· * ‖f t‖ ^ 2)
            (congrArg Real.exp (by push_cast; ring))))
      have hgn_int := (memLp_two_iff_integrable_sq_norm hgn_mem.aestronglyMeasurable).mp hgn_mem
      rw [hgn_eq, ← ofReal_integral_eq_lintegral_ofReal hgn_int.integrableOn
        (.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((setIntegral_le_integral hgn_int
        (.of_forall fun _ ↦ sq_nonneg _)).trans hgn_l2)
  have hlin_le : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖f t‖ ^ 2) ≤
      ENNReal.ofReal (C / (2 * Real.pi)) := by
    rw [show (fun t : ℝ ↦ ENNReal.ofReal (‖f t‖ ^ 2)) = fun t : ℝ ↦ ⨆ n : ℕ, gn n t from
      (funext hsup).symm, lintegral_iSup hgn_meas hgn_mono]
    exact iSup_le hgn_bd
  have hf_sq_int : IntegrableOn (fun t : ℝ ↦ ‖f t‖ ^ 2) (Ioi (0 : ℝ)) volume :=
    ⟨(hf_meas.norm.pow_const 2).aestronglyMeasurable.restrict,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
        (hlin_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨f, (memLp_two_iff_integrable_sq_norm hf_meas.aestronglyMeasurable.restrict).mpr
    hf_sq_int, hf_nonpos, ?_, hF_eq⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (div_nonneg hC0 Real.two_pi_pos.le),
    ofReal_integral_eq_lintegral_ofReal hf_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
  exact hlin_le

/-- Nonnegative-abscissa corollary of `paleyWiener_converse` under `HasHalfPlaneL2BoundNonneg`. -/
theorem paleyWiener_converse_nonneg {F : ℂ → ℂ}
    (hF_anal : AnalyticOnNhd ℂ F {p : ℂ | 0 < p.re}) {C : ℝ}
    (hF_bd : HasHalfPlaneL2BoundNonneg F C) :
    ∃ f : ℝ → ℂ,
      MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      (∀ t : ℝ, t ≤ 0 → f t = 0) ∧
      (∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2 ≤ C / (2 * Real.pi)) ∧
      ∀ p : ℂ, 0 < p.re → F p = LaplaceTransform.complexLaplace f p :=
  paleyWiener_converse hF_anal hF_bd.toOpen

/-! ### Part 3: Full Equivalences (`Proposition 1`) -/

/-- Full Paley--Wiener characterization on the open right half-plane: $F$ is the unilateral
Laplace transform of some $f \in L^2((0, \infty))$ vanishing on $(-\infty, 0]$ on
$\{p : 0 < \mathrm{Re}(p)\}$ iff $F$ is analytic there and satisfies `HasHalfPlaneL2Bound`. -/
theorem paleyWiener_iff (F : ℂ → ℂ) :
    (∃ f : ℝ → ℂ,
      MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      (∀ t : ℝ, t ≤ 0 → f t = 0) ∧
      ∀ p : ℂ, 0 < p.re → F p = LaplaceTransform.complexLaplace f p) ↔
    AnalyticOnNhd ℂ F {p : ℂ | 0 < p.re} ∧ ∃ C : ℝ, HasHalfPlaneL2Bound F C := by
  refine ⟨fun ⟨f, hf_mem, _, hF_eq⟩ ↦ ?_, fun ⟨hF_anal, C, hF_bd⟩ ↦ ?_⟩
  · obtain ⟨hanal, hbd, _⟩ := paleyWiener_forward hf_mem
    refine ⟨hanal.congr (isOpen_re_gt 0) fun p hp ↦ (hF_eq p hp).symm,
      2 * Real.pi * ∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2, ?_⟩
    rw [hasHalfPlaneL2Bound_iff]; intro σ hσ
    simp_rw [fun s : ℝ ↦ hF_eq ((σ : ℂ) + (s : ℂ) * I) (by simpa using hσ)]
    exact (hasHalfPlaneL2Bound_iff.mp hbd) σ hσ
  · obtain ⟨f, hf_mem, hf_nonpos, _, hF_eq⟩ := paleyWiener_converse hF_anal hF_bd
    exact ⟨f, hf_mem, hf_nonpos, hF_eq⟩

/-- Full Paley--Wiener characterization with closed-half-plane $L^2$ extension: $F$ is the
unilateral Laplace transform of some $f \in L^2((0, \infty))$ vanishing on $(-\infty, 0]$ on
$\{p : 0 < \mathrm{Re}(p)\}$ iff $F$ is analytic there and agrees with an extension `Fext`
satisfying `HasHalfPlaneL2BoundNonneg Fext C`. -/
theorem paleyWiener_nonneg_iff (F : ℂ → ℂ) :
    (∃ f : ℝ → ℂ,
      MemLp f 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      (∀ t : ℝ, t ≤ 0 → f t = 0) ∧
      ∀ p : ℂ, 0 < p.re → F p = LaplaceTransform.complexLaplace f p) ↔
    AnalyticOnNhd ℂ F {p : ℂ | 0 < p.re} ∧
      ∃ (Fext : ℂ → ℂ) (C : ℝ),
        Set.EqOn Fext F {p : ℂ | 0 < p.re} ∧ HasHalfPlaneL2BoundNonneg Fext C := by
  refine ⟨fun ⟨f, hf_mem, _, hF_eq⟩ ↦ ?_, fun ⟨hF_anal, Fext, C, hEq, hExt⟩ ↦ ?_⟩
  · obtain ⟨hanal, _, Fext, hEq, hExt⟩ := paleyWiener_forward hf_mem
    exact ⟨hanal.congr (isOpen_re_gt 0) fun p hp ↦ (hF_eq p hp).symm,
      Fext, 2 * Real.pi * ∫ t in Ioi (0 : ℝ), ‖f t‖ ^ 2,
      fun p hp ↦ (hEq hp).trans (hF_eq p hp).symm, hExt⟩
  · have hF_bd : HasHalfPlaneL2Bound F C := by
      rw [hasHalfPlaneL2Bound_iff]; intro σ hσ
      simp_rw [fun s : ℝ ↦ (hEq (show 0 < ((σ : ℂ) + (s : ℂ) * I).re by simpa using hσ)).symm]
      exact (hasHalfPlaneL2Bound_iff.mp hExt.toOpen) σ hσ
    obtain ⟨f, hf_mem, hf_nonpos, _, hF_eq⟩ := paleyWiener_converse hF_anal hF_bd
    exact ⟨f, hf_mem, hf_nonpos, hF_eq⟩

end

end Papers.arxiv_2411_12932
