module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Gan, Xuanzhao Gao, Jiuyang Liang,
   Zhenli Xu, "Random Batch Ewald Method for Dielectrically Confined Coulomb Systems",
   arXiv:2405.06333 (v1), https://arxiv.org/abs/2405.06333. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06333.Defs

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Integral Identities and Trapezoidal Rule Error Analysis

This module proves the Fourier--Gaussian integral identities of Section 2.2 and the whole-line
trapezoidal quadrature remainder decomposition and exponential error bound of Appendix A
(`arXiv:2405.06333v1`).

## Main declarations

- `Papers.arxiv_2405_06333.erfc_le_exp_neg_sq`: Gaussian tail inequality
  $\mathrm{erfc}(x) \le e^{-x^2}$ for $x \ge 0$.
- `Papers.arxiv_2405_06333.erdelyi_gaussian_cauchy_integral_real`,
  `Papers.arxiv_2405_06333.erdelyi_gaussian_cauchy_integral`: Erdélyi's integral identity for
  $\mathcal{G}_\alpha$.
- `Papers.arxiv_2405_06333.erdelyi_zero_mode_integral_cos`,
  `Papers.arxiv_2405_06333.ewald2DZeroMode_eq_integral`: zero-mode regularized Gaussian integral
  identities.
- `Papers.arxiv_2405_06333.trapezoidalTargetIntegral`, `trapezoidalApproxSum`,
  `trapezoidalRemainder`, `trapezoidalInfiniteSum`, `trapezoidalLimitRemainder`,
  `trapezoidalResidueTerm`, `trapezoidalErrTerm`: Appendix A quadrature definitions.
- `Papers.arxiv_2405_06333.tendsto_trapezoidalRemainder_atTop`,
  `Papers.arxiv_2405_06333.trapezoidalLimitRemainder_eq`,
  `Papers.arxiv_2405_06333.norm_trapezoidalErrTerm_le`,
  `Papers.arxiv_2405_06333.trapezoidalErrTerm_isBigO`: Appendix A trapezoidal error formula and
  exponential decay rate.

## Source correspondence

- `new.tex` `\label{eq:int-identity1}` (L295--299): `erdelyi_gaussian_cauchy_integral`,
  `erdelyi_gaussian_cauchy_integral_real`.
- `new.tex` `\label{eq:int-identity2}`, `\label{eq::J02}` (L301--316):
  `erdelyi_zero_mode_integral_cos`, `ewald2DZeroMode_eq_integral`.
- `new.tex` `\label{app::trapezoidal}` (Appendix A, L991--1031):
  `tendsto_trapezoidalRemainder_atTop`, `trapezoidalLimitRemainder_eq`,
  `norm_trapezoidalErrTerm_le`, `trapezoidalErrTerm_isBigO`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06333

open MeasureTheory Complex Real Filter Set Asymptotics
open scoped BigOperators Topology FourierTransform RealInnerProductSpace

/-! ### 1. Gaussian tail inequality for the complementary error function -/

/-- On $[0, \infty)$, the complementary error function satisfies $\mathrm{erfc}(x) \le e^{-x^2}$. -/
theorem erfc_le_exp_neg_sq {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Real.erfc x ≤ Real.exp (-x ^ 2) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2) - TauCeti.Real.erfc t
  let g' : ℝ → ℝ := fun t ↦ 2 * Real.exp (-t ^ 2) * (1 / √π - t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2)) (-2 * t * Real.exp (-t ^ 2)) t := by
      convert ((hasDerivAt_pow 2 t).neg).exp using 1
      dsimp
      ring
    exact (h1.sub (TauCeti.Real.hasDerivAt_erfc t)).congr_deriv (by ring)
  have hg'_cont : Continuous g' := by fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
    simpa [g] using hexp.sub TauCeti.Real.tendsto_erfc_atTop
  suffices 0 ≤ g x by simp only [g] at this; linarith
  rcases le_total x (1 / √π) with hx1 | hx1
  · have hftc : ∫ t in (0 : ℝ)..x, g' t = g x - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
        (hg'_cont.intervalIntegrable 0 x)
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, g' t :=
      intervalIntegral.integral_nonneg hx fun t ht ↦
        mul_nonneg (by positivity) (sub_nonneg.mpr (ht.2.trans hx1))
    linarith
  · have hle : ∀ᶠ y in atTop, g y ≤ g x := by
      filter_upwards [Filter.eventually_ge_atTop x] with y hxy
      have hftc : ∫ t in x..y, (-g' t) = -g y - -g x :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hg_deriv t).neg)
          (hg'_cont.neg.intervalIntegrable x y)
      have hnn : 0 ≤ ∫ t in x..y, (-g' t) :=
        intervalIntegral.integral_nonneg hxy fun t ht ↦ by
          have ht1 : 1 / √π ≤ t := hx1.trans ht.1
          have hexp : 0 ≤ 2 * Real.exp (-t ^ 2) := by positivity
          dsimp [g']
          nlinarith
      linarith
    exact le_of_tendsto hg_top hle

/-! ### 2. Erdélyi's Gaussian--Cauchy Fourier integral identity (Eq. 2.10) -/

private lemma integral_cos_gaussian {s : ℝ} (hs : 0 < s) (ν : ℝ) :
    ∫ t : ℝ, Real.exp (-s * t ^ 2) * Real.cos (t * ν) =
      √(π / s) * Real.exp (-ν ^ 2 / (4 * s)) := by
  have hb : 0 < ((s : ℂ)).re := by simpa using hs
  have hf := fourierIntegral_gaussian (b := (s : ℂ)) hb (ν : ℂ)
  have hint :
      Integrable (fun t : ℝ ↦ cexp (I * (ν : ℂ) * (t : ℂ)) * cexp (-(s : ℂ) * (t : ℂ) ^ 2)) := by
    have hq := integrable_cexp_quadratic hb (I * (ν : ℂ)) 0
    refine hq.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp
    rw [← Complex.exp_add]
    congr 1
    ring
  have hre := congrArg RCLike.re hf
  rw [← integral_re hint] at hre
  have hL :
      (∫ t : ℝ, RCLike.re (cexp (I * (ν : ℂ) * (t : ℂ)) * cexp (-(s : ℂ) * (t : ℂ) ^ 2))) =
        ∫ t : ℝ, Real.exp (-s * t ^ 2) * Real.cos (t * ν) := by
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp
    have h1 : I * (ν : ℂ) * (t : ℂ) = ((t * ν : ℝ) : ℂ) * I := by push_cast; ring
    have h2 : -(s : ℂ) * (t : ℂ) ^ 2 = ((-s * t ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.mul_I_re, Complex.mul_I_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hR : RCLike.re ((π / (s : ℂ)) ^ (1 / 2 : ℂ) * cexp (-(ν : ℂ) ^ 2 / (4 * (s : ℂ)))) =
      √(π / s) * Real.exp (-ν ^ 2 / (4 * s)) := by
    rw [RCLike.re_eq_complex_re]
    have hps : 0 ≤ π / s := by positivity
    have hc1 : ((π : ℂ) / (s : ℂ)) ^ (1 / 2 : ℂ) = ((√(π / s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hps, Real.sqrt_eq_rpow]
    have hc2 : -(ν : ℂ) ^ 2 / (4 * (s : ℂ)) = ((-ν ^ 2 / (4 * s) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc1, hc2, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hL, hR] at hre
  exact hre

private lemma integral_Ioi_one_exp_neg_mul {A : ℝ} (hA : 0 < A) :
    ∫ s in Ioi (1 : ℝ), Real.exp (-s * A) = Real.exp (-A) / A := by
  let F : ℝ → ℝ := fun s ↦ -Real.exp (-s * A) / A
  have hderiv : ∀ s ∈ Ici (1 : ℝ), HasDerivAt F (Real.exp (-s * A)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -u * A) (-A) s := by
      simpa using (hasDerivAt_id s).neg.mul_const A
    convert h1.exp.neg.div_const A using 1
    field_simp
  have hpos : ∀ s ∈ Ioi (1 : ℝ), 0 ≤ Real.exp (-s * A) := fun _ _ ↦ (Real.exp_pos _).le
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ -(s * A)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hA)
    have h2 : Tendsto (fun s : ℝ ↦ -Real.exp (-(s * A)) / A) atTop (𝓝 (-0 / A)) :=
      (Real.tendsto_exp_atBot.comp h1).neg.div_const A
    refine (h2.congr fun s ↦ ?_).trans (by simp)
    dsimp [F]
    rw [neg_mul]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend]
  dsimp [F]
  ring_nf

private lemma hasDerivAt_erdelyi_primitive {ω : ℝ} (hω : 0 < ω) (ν : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun u : ℝ ↦ -(π / (2 * ω)) *
        (Real.exp (ω * ν) * TauCeti.Real.erfc (√u * ω + ν / (2 * √u)) +
          Real.exp (-ω * ν) * TauCeti.Real.erfc (√u * ω - ν / (2 * √u))))
      (√(π / s) * Real.exp (-s * ω ^ 2 - ν ^ 2 / (4 * s))) s := by
  have hsq_pos : 0 < √s := Real.sqrt_pos.mpr hs
  have hsq : HasDerivAt Real.sqrt (1 / (2 * √s)) s := Real.hasDerivAt_sqrt hs.ne'
  have hdiv : HasDerivAt (fun u : ℝ ↦ ν / (2 * √u)) (-ν / (4 * s * √s)) s := by
    have hd : HasDerivAt (fun u : ℝ ↦ 2 * √u) (1 / √s) s := by
      convert hsq.const_mul 2 using 1
      field_simp
    convert (hasDerivAt_const s ν).div hd (by positivity) using 1
    have hss : √s ^ 2 = s := Real.sq_sqrt hs.le
    field_simp
    rw [hss]
    ring
  have harg1 : HasDerivAt (fun u : ℝ ↦ √u * ω + ν / (2 * √u))
      (ω / (2 * √s) - ν / (4 * s * √s)) s := by
    convert (hsq.mul_const ω).add hdiv using 1
    ring
  have harg2 : HasDerivAt (fun u : ℝ ↦ √u * ω - ν / (2 * √u))
      (ω / (2 * √s) + ν / (4 * s * √s)) s := by
    convert (hsq.mul_const ω).sub hdiv using 1
    ring
  have he1 := ((TauCeti.Real.hasDerivAt_erfc _).comp s harg1).const_mul (Real.exp (ω * ν))
  have he2 := ((TauCeti.Real.hasDerivAt_erfc _).comp s harg2).const_mul (Real.exp (-ω * ν))
  have hsum := (he1.add he2).const_mul (-(π / (2 * ω)))
  refine hsum.congr_deriv ?_
  have hss : √s ^ 2 = s := Real.sq_sqrt hs.le
  have hsq1 : -(√s * ω + ν / (2 * √s)) ^ 2 = -s * ω ^ 2 - ω * ν - ν ^ 2 / (4 * s) := by
    have h1 : (√s * ω + ν / (2 * √s)) ^ 2 =
        √s ^ 2 * ω ^ 2 + 2 * (√s * ω) * (ν / (2 * √s)) + ν ^ 2 / (4 * √s ^ 2) := by ring
    rw [h1, hss]
    field_simp [hsq_pos.ne']
    ring
  have hsq2 : -(√s * ω - ν / (2 * √s)) ^ 2 = -s * ω ^ 2 + ω * ν - ν ^ 2 / (4 * s) := by
    have h1 : (√s * ω - ν / (2 * √s)) ^ 2 =
        √s ^ 2 * ω ^ 2 - 2 * (√s * ω) * (ν / (2 * √s)) + ν ^ 2 / (4 * √s ^ 2) := by ring
    rw [h1, hss]
    field_simp [hsq_pos.ne']
    ring
  have hexp1 : Real.exp (ω * ν) * Real.exp (-(√s * ω + ν / (2 * √s)) ^ 2) =
      Real.exp (-s * ω ^ 2 - ν ^ 2 / (4 * s)) := by
    rw [← Real.exp_add, hsq1]
    congr 1
    ring
  have hexp2 : Real.exp (-ω * ν) * Real.exp (-(√s * ω - ν / (2 * √s)) ^ 2) =
      Real.exp (-s * ω ^ 2 - ν ^ 2 / (4 * s)) := by
    rw [← Real.exp_add, hsq2]
    congr 1
    ring
  have hrt : √(π / s) = √π / √s := Real.sqrt_div pi_pos.le s
  rw [hrt]
  calc
    -(π / (2 * ω)) *
        (Real.exp (ω * ν) * (-(2 / √π * Real.exp (-(√s * ω + ν / (2 * √s)) ^ 2)) *
            (ω / (2 * √s) - ν / (4 * s * √s))) +
          Real.exp (-ω * ν) * (-(2 / √π * Real.exp (-(√s * ω - ν / (2 * √s)) ^ 2)) *
            (ω / (2 * √s) + ν / (4 * s * √s))))
      = (π / (2 * ω)) * (2 / √π) *
          ((Real.exp (ω * ν) * Real.exp (-(√s * ω + ν / (2 * √s)) ^ 2)) *
              (ω / (2 * √s) - ν / (4 * s * √s)) +
            (Real.exp (-ω * ν) * Real.exp (-(√s * ω - ν / (2 * √s)) ^ 2)) *
              (ω / (2 * √s) + ν / (4 * s * √s))) := by ring
    _ = (π / (2 * ω)) * (2 / √π) *
          (Real.exp (-s * ω ^ 2 - ν ^ 2 / (4 * s)) * (ω / √s)) := by
          rw [hexp1, hexp2]; ring
    _ = √π / √s * Real.exp (-s * ω ^ 2 - ν ^ 2 / (4 * s)) := by
          have hpi_sq : √π * √π = π := Real.mul_self_sqrt pi_pos.le
          field_simp
          nlinarith [hpi_sq]

/-- Real cosine form of Erdélyi's integral identity: for $\omega > 0$
and $\nu \in \mathbb{R}$,
$\frac{\pi}{2\omega}\bigl(e^{\omega\nu}\mathrm{erfc}(\omega + \nu/2)
  + e^{-\omega\nu}\mathrm{erfc}(\omega - \nu/2)\bigr)
  = e^{-\omega^2} \int_{-\infty}^\infty \frac{e^{-t^2}}{\omega^2 + t^2} \cos(t\nu)\,dt$. -/
theorem erdelyi_gaussian_cauchy_integral_real {ω : ℝ} (hω : 0 < ω) (ν : ℝ) :
    (π / (2 * ω)) *
      (Real.exp (ω * ν) * TauCeti.Real.erfc (ω + ν / 2) +
        Real.exp (-ω * ν) * TauCeti.Real.erfc (ω - ν / 2)) =
      Real.exp (-ω ^ 2) *
        ∫ t : ℝ, Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * Real.cos (t * ν) := by
  let μs : Measure ℝ := volume.restrict (Ioi 1)
  let F : ℝ → ℝ → ℝ := fun s t ↦ Real.exp (-s * (ω ^ 2 + t ^ 2)) * Real.cos (t * ν)
  have hprod : Integrable (Function.uncurry F) (μs.prod volume) := by
    have hs_int : Integrable (fun s : ℝ ↦ Real.exp (-s * ω ^ 2)) μs :=
      integrableOn_Ioi_deriv_of_nonneg' (a := 1)
        (g := fun s ↦ -Real.exp (-s * ω ^ 2) / ω ^ 2)
        (g' := fun s ↦ Real.exp (-s * ω ^ 2))
        (l := 0)
        (fun s _ ↦ by
          have hd : HasDerivAt (fun u : ℝ ↦ -u * ω ^ 2) (-ω ^ 2) s := by
            simpa using (hasDerivAt_id s).neg.mul_const (ω ^ 2)
          convert hd.exp.neg.div_const (ω ^ 2) using 1
          field_simp)
        (fun _ _ ↦ (Real.exp_pos _).le)
        (by
          have h1 : Tendsto (fun s : ℝ ↦ -(s * ω ^ 2)) atTop atBot :=
            tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (sq_pos_of_pos hω))
          have h2 : Tendsto (fun s : ℝ ↦ -Real.exp (-(s * ω ^ 2)) / ω ^ 2) atTop (𝓝 (-0 / ω ^ 2)) :=
            (Real.tendsto_exp_atBot.comp h1).neg.div_const (ω ^ 2)
          exact (h2.congr fun s ↦ by rw [neg_mul]).trans (by simp))
    have ht_int : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
      simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
    have hdom : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-p.1 * ω ^ 2) * Real.exp (-p.2 ^ 2))
        (μs.prod volume) := hs_int.mul_prod ht_int
    have hmeas : AEStronglyMeasurable (Function.uncurry F) (μs.prod volume) :=
      (by fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μs.prod volume), 1 < p.1 :=
      (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ ↦ 1 < p.1)
        (measurableSet_Ioi.preimage measurable_fst)).mpr
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs ↦ Eventually.of_forall fun _ ↦ hs)
    filter_upwards [hae] with p hp
    have hs1 : 1 ≤ p.1 := le_of_lt hp
    dsimp [Function.uncurry, F]
    simp only [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-p.1 * (ω ^ 2 + p.2 ^ 2)) * |Real.cos (p.2 * ν)|
          ≤ Real.exp (-p.1 * (ω ^ 2 + p.2 ^ 2)) * 1 := by
            gcongr; exact Real.abs_cos_le_one _
      _ = Real.exp (-p.1 * (ω ^ 2 + p.2 ^ 2)) := mul_one _
      _ ≤ Real.exp (-p.1 * ω ^ 2 + -p.2 ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p.2])
      _ = Real.exp (-p.1 * ω ^ 2) * Real.exp (-p.2 ^ 2) := Real.exp_add _ _
  have hswap := MeasureTheory.integral_integral_swap hprod
  have hLHS : ∫ s, (∫ t : ℝ, F s t) ∂μs =
      (π / (2 * ω)) *
        (Real.exp (ω * ν) * TauCeti.Real.erfc (ω + ν / 2) +
          Real.exp (-ω * ν) * TauCeti.Real.erfc (ω - ν / 2)) := by
    have hcongr : ∀ s ∈ Ioi (1 : ℝ),
        (∫ t : ℝ, F s t) = √(π / s) * Real.exp (-s * ω ^ 2 - ν ^ 2 / (4 * s)) := by
      intro s hs
      have hs0 : 0 < s := zero_lt_one.trans hs
      have heq : (fun t : ℝ ↦ F s t) =
          fun t : ℝ ↦ Real.exp (-s * ω ^ 2) * (Real.exp (-s * t ^ 2) * Real.cos (t * ν)) := by
        ext t; dsimp [F]; rw [← mul_assoc, ← Real.exp_add]; ring_nf
      rw [heq, integral_const_mul, integral_cos_gaussian hs0 ν, mul_left_comm, ← Real.exp_add]
      ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    let G : ℝ → ℝ := fun u ↦ -(π / (2 * ω)) *
      (Real.exp (ω * ν) * TauCeti.Real.erfc (√u * ω + ν / (2 * √u)) +
        Real.exp (-ω * ν) * TauCeti.Real.erfc (√u * ω - ν / (2 * √u)))
    have hG_deriv : ∀ s ∈ Ici (1 : ℝ),
        HasDerivAt G (√(π / s) * Real.exp (-s * ω ^ 2 - ν ^ 2 / (4 * s))) s :=
      fun s hs ↦ hasDerivAt_erdelyi_primitive hω ν (zero_lt_one.trans_le hs)
    have hG_nonneg : ∀ s ∈ Ioi (1 : ℝ),
        0 ≤ √(π / s) * Real.exp (-s * ω ^ 2 - ν ^ 2 / (4 * s)) :=
      fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    have harg_top1 : Tendsto (fun u : ℝ ↦ √u * ω + ν / (2 * √u)) atTop atTop := by
      have h1 : Tendsto (fun u : ℝ ↦ √u * ω) atTop atTop :=
        (tendsto_mul_const_atTop_of_pos hω).mpr tendsto_sqrt_atTop
      have h2 : Tendsto (fun u : ℝ ↦ ν / (2 * √u)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop
          ((tendsto_const_mul_atTop_of_pos two_pos).mpr tendsto_sqrt_atTop)
      exact Tendsto.atTop_add h1 h2
    have harg_top2 : Tendsto (fun u : ℝ ↦ √u * ω - ν / (2 * √u)) atTop atTop := by
      have h1 : Tendsto (fun u : ℝ ↦ √u * ω) atTop atTop :=
        (tendsto_mul_const_atTop_of_pos hω).mpr tendsto_sqrt_atTop
      have h2 : Tendsto (fun u : ℝ ↦ -(ν / (2 * √u))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop
          ((tendsto_const_mul_atTop_of_pos two_pos).mpr tendsto_sqrt_atTop)).neg
      simpa [sub_eq_add_neg] using Tendsto.atTop_add h1 h2
    have hG_top : Tendsto G atTop (𝓝 0) := by
      have he1 := (TauCeti.Real.tendsto_erfc_atTop.comp harg_top1).const_mul (Real.exp (ω * ν))
      have he2 := (TauCeti.Real.tendsto_erfc_atTop.comp harg_top2).const_mul (Real.exp (-ω * ν))
      simpa [G] using (he1.add he2).const_mul (-(π / (2 * ω)))
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hG_deriv hG_nonneg hG_top]
    simp [G]
  have hRHS : ∫ t : ℝ, (∫ s, F s t ∂μs) =
      Real.exp (-ω ^ 2) * ∫ t : ℝ, Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * Real.cos (t * ν) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hA : 0 < ω ^ 2 + t ^ 2 := by positivity
    dsimp [F, μs]
    rw [integral_mul_const, integral_Ioi_one_exp_neg_mul hA]
    have hexp_split : Real.exp (-(ω ^ 2 + t ^ 2)) = Real.exp (-ω ^ 2) * Real.exp (-t ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp_split]
    ring
  linarith

/-- Complex exponential form of Erdélyi's integral identity:
$\frac{\pi}{2\omega}\bigl(e^{\omega\nu}\mathrm{erfc}(\omega + \nu/2)
  + e^{-\omega\nu}\mathrm{erfc}(\omega - \nu/2)\bigr)
  = e^{-\omega^2} \int_{-\infty}^\infty \frac{e^{-t^2}}{\omega^2 + t^2} e^{\mathsf{i} t\nu}\,dt$. -/
theorem erdelyi_gaussian_cauchy_integral {ω : ℝ} (hω : 0 < ω) (ν : ℝ) :
    (((π / (2 * ω)) *
      (Real.exp (ω * ν) * TauCeti.Real.erfc (ω + ν / 2) +
        Real.exp (-ω * ν) * TauCeti.Real.erfc (ω - ν / 2)) : ℝ) : ℂ) =
      (Real.exp (-ω ^ 2) : ℂ) *
        ∫ t : ℝ, ((Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (ν : ℂ)) := by
  rw [erdelyi_gaussian_cauchy_integral_real hω ν, Complex.ofReal_mul]
  congr 1
  have hgauss0 : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hgauss : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2) / ω ^ 2) :=
    hgauss0.div_const (ω ^ 2)
  have hcos_int :
      Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * Real.cos (t * ν)) := by
    refine hgauss.mono'
      (by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    calc
      Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * |Real.cos (t * ν)|
          ≤ Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * 1 := by gcongr; exact Real.abs_cos_le_one _
      _ ≤ Real.exp (-t ^ 2) / ω ^ 2 := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hω) (by nlinarith)
  have hsin_int :
      Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * Real.sin (t * ν)) := by
    refine hgauss.mono'
      (by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    calc
      Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * |Real.sin (t * ν)|
          ≤ Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ ≤ Real.exp (-t ^ 2) / ω ^ 2 := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hω) (by nlinarith)
  have hsin_zero : ∫ t : ℝ, Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * Real.sin (t * ν) = 0 := by
    have hneg := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * Real.sin (t * ν)) (-1 : ℝ)
    have h1 : |(-1 : ℝ)⁻¹| = 1 := by norm_num
    simp only [neg_one_mul] at hneg
    rw [h1, one_smul] at hneg
    have hodd : (fun t : ℝ ↦ Real.exp (-(-t) ^ 2) / (ω ^ 2 + (-t) ^ 2) * Real.sin (-t * ν)) =
        fun t : ℝ ↦ -(Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * Real.sin (t * ν)) := by
      ext t; simp [neg_mul, Real.sin_neg]
    rw [hodd, integral_neg] at hneg
    linarith
  have hsplit : ∀ t : ℝ, ((Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (ν : ℂ)) =
      ((Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * Real.cos (t * ν) : ℝ) : ℂ) +
        Complex.I * ((Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * Real.sin (t * ν) : ℝ) : ℂ) := by
    intro t
    have h1 : Complex.I * (t : ℂ) * (ν : ℂ) = ((t * ν : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I]
    push_cast
    ring
  simp_rw [hsplit]
  have hint_c1 : Integrable (fun t : ℝ ↦
      ((Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * Real.cos (t * ν) : ℝ) : ℂ)) := hcos_int.ofReal
  have hint_c2 : Integrable (fun t : ℝ ↦
      Complex.I * ((Real.exp (-t ^ 2) / (ω ^ 2 + t ^ 2) * Real.sin (t * ν) : ℝ) : ℂ)) :=
    hsin_int.ofReal.const_mul Complex.I
  have hc_re : (∫ a : ℝ, ((Real.exp (-a ^ 2) / (ω ^ 2 + a ^ 2) * Real.cos (a * ν) : ℝ) : ℂ)) =
      ((∫ a : ℝ, Real.exp (-a ^ 2) / (ω ^ 2 + a ^ 2) * Real.cos (a * ν) : ℝ) : ℂ) :=
    integral_ofReal
  have hs_re : (∫ a : ℝ, ((Real.exp (-a ^ 2) / (ω ^ 2 + a ^ 2) * Real.sin (a * ν) : ℝ) : ℂ)) =
      ((∫ a : ℝ, Real.exp (-a ^ 2) / (ω ^ 2 + a ^ 2) * Real.sin (a * ν) : ℝ) : ℂ) :=
    integral_ofReal
  rw [integral_add hint_c1 hint_c2, integral_const_mul, hc_re, hs_re, hsin_zero]
  simp

/-! ### 3. Zero-mode integral identity (Eq. 2.11 and Eq. 2.13) -/

private lemma integral_inv_omega_sq_add_sq {ω : ℝ} (hω : 0 < ω) :
    ∫ t : ℝ, (1 : ℝ) / (ω ^ 2 + t ^ 2) = π / ω := by
  have hsub : (fun t : ℝ ↦ (1 : ℝ) / (ω ^ 2 + t ^ 2)) =
      fun t : ℝ ↦ (1 / ω ^ 2) * (1 + (ω⁻¹ * t) ^ 2)⁻¹ := by
    ext t
    field_simp
  rw [hsub, integral_const_mul, Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) ω⁻¹]
  simp only [inv_inv, abs_of_pos hω, smul_eq_mul, integral_univ_inv_one_add_sq]
  field_simp

private lemma abs_one_sub_exp_neg_sq_mul_cos_le (ν t : ℝ) :
    |Real.exp (-t ^ 2) * Real.cos (t * ν) - 1| ≤ (1 + ν ^ 2 / 2) * t ^ 2 := by
  have h1 : 0 ≤ 1 - Real.exp (-t ^ 2) := by
    have : Real.exp (-t ^ 2) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
    simpa using this
  have h2 : 1 - Real.exp (-t ^ 2) ≤ t ^ 2 := by
    linarith [Real.add_one_le_exp (-t ^ 2)]
  have h3 : 0 ≤ 1 - Real.cos (t * ν) := by linarith [Real.cos_le_one (t * ν)]
  have h4 : 1 - Real.cos (t * ν) ≤ (t * ν) ^ 2 / 2 := by
    have hsin : 1 - Real.cos (t * ν) = 2 * Real.sin (t * ν / 2) ^ 2 := by
      have hc := Real.cos_two_mul (t * ν / 2)
      have hs := Real.sin_sq_add_cos_sq (t * ν / 2)
      have harg : 2 * (t * ν / 2) = t * ν := by ring
      rw [harg] at hc
      linarith
    have habs : |Real.sin (t * ν / 2)| ≤ |t * ν / 2| := Real.abs_sin_le_abs
    have hsq : Real.sin (t * ν / 2) ^ 2 ≤ (t * ν / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    linarith
  have hexp_le : Real.exp (-t ^ 2) ≤ 1 := by linarith
  have hdecomp : 1 - Real.exp (-t ^ 2) * Real.cos (t * ν) =
      (1 - Real.exp (-t ^ 2)) + Real.exp (-t ^ 2) * (1 - Real.cos (t * ν)) := by ring
  have hnonneg : 0 ≤ 1 - Real.exp (-t ^ 2) * Real.cos (t * ν) := by
    rw [hdecomp]
    exact add_nonneg h1 (mul_nonneg (Real.exp_pos _).le h3)
  rw [abs_sub_comm, abs_of_nonneg hnonneg, hdecomp]
  calc
    (1 - Real.exp (-t ^ 2)) + Real.exp (-t ^ 2) * (1 - Real.cos (t * ν))
        ≤ t ^ 2 + 1 * ((t * ν) ^ 2 / 2) := by gcongr
    _ = (1 + ν ^ 2 / 2) * t ^ 2 := by ring

/-- Integrability of the real zero-mode kernel $(e^{-t^2}\cos(t\nu) - 1) / t^2$
over $\mathbb{R}$. -/
theorem integrable_zero_mode_cos (ν : ℝ) :
    Integrable (fun t : ℝ ↦ (Real.exp (-t ^ 2) * Real.cos (t * ν) - 1) / t ^ 2) := by
  have hdom : Integrable (fun t : ℝ ↦ (4 + ν ^ 2) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (4 + ν ^ 2)
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [zero_pow two_ne_zero, div_zero]
    positivity
  · have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    rcases le_or_gt (t ^ 2) 1 with ht1 | ht1
    · calc
        |Real.exp (-t ^ 2) * Real.cos (t * ν) - 1| / t ^ 2
            ≤ (1 + ν ^ 2 / 2) * t ^ 2 / t ^ 2 :=
              div_le_div_of_nonneg_right (abs_one_sub_exp_neg_sq_mul_cos_le ν t) ht2.le
        _ = 1 + ν ^ 2 / 2 := mul_div_cancel_right₀ _ ht2.ne'
        _ ≤ (4 + ν ^ 2) * (1 + t ^ 2)⁻¹ := by
              rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
              nlinarith
    · have habs2 : |Real.exp (-t ^ 2) * Real.cos (t * ν) - 1| ≤ 2 := by
        have hc : |Real.exp (-t ^ 2) * Real.cos (t * ν)| ≤ 1 := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc
            Real.exp (-t ^ 2) * |Real.cos (t * ν)| ≤ 1 * 1 := by
              gcongr
              · exact Real.exp_le_one_iff.mpr (by nlinarith)
              · exact Real.abs_cos_le_one _
            _ = 1 := mul_one 1
        have htri := abs_sub (Real.exp (-t ^ 2) * Real.cos (t * ν)) 1
        rw [abs_one] at htri
        linarith
      calc
        |Real.exp (-t ^ 2) * Real.cos (t * ν) - 1| / t ^ 2
            ≤ 2 / t ^ 2 := div_le_div_of_nonneg_right habs2 ht2.le
        _ ≤ (4 + ν ^ 2) * (1 + t ^ 2)⁻¹ := by
            rw [← div_eq_mul_inv, div_le_div_iff₀ ht2 (by positivity)]
            nlinarith [sq_nonneg ν]

/-- Zero-mode integral identity: for all $\nu \in \mathbb{R}$,
$\int_{-\infty}^\infty \frac{e^{-t^2}\cos(t\nu) - 1}{t^2}\,dt
  = -\pi\bigl(\nu\,\mathrm{erf}(\nu/2) + \frac{2 e^{-\nu^2/4}}{\sqrt{\pi}}\bigr)$. -/
theorem erdelyi_zero_mode_integral_cos (ν : ℝ) :
    ∫ t : ℝ, (Real.exp (-t ^ 2) * Real.cos (t * ν) - 1) / t ^ 2 =
      -π * (ν * TauCeti.Real.erf (ν / 2) + 2 * Real.exp (-ν ^ 2 / 4) / √π) := by
  let F : ℝ → ℝ := fun ω ↦ (π / 2) * Real.exp (ω ^ 2) *
    (Real.exp (ω * ν) * TauCeti.Real.erfc (ω + ν / 2) +
      Real.exp (-ω * ν) * TauCeti.Real.erfc (ω - ν / 2))
  have hF0 : F 0 = π := by
    simp [F, TauCeti.Real.erfc_def, TauCeti.Real.erf_neg]
    ring
  have hF_deriv : HasDerivAt F
      (-π * (ν * TauCeti.Real.erf (ν / 2) + 2 * Real.exp (-ν ^ 2 / 4) / √π)) 0 := by
    have he_sq : HasDerivAt (fun ω : ℝ ↦ Real.exp (ω ^ 2)) 0 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).exp).congr_deriv (by simp)
    have hp1 : HasDerivAt (fun ω : ℝ ↦ Real.exp (ω * ν)) ν 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const ν).exp).congr_deriv (by simp)
    have hp2 : HasDerivAt (fun ω : ℝ ↦ Real.exp (-ω * ν)) (-ν) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).neg).mul_const ν).exp).congr_deriv (by simp)
    have hc1 : HasDerivAt (fun ω : ℝ ↦ TauCeti.Real.erfc (ω + ν / 2))
        (-(2 / √π * Real.exp (-(ν / 2) ^ 2))) 0 :=
      ((TauCeti.Real.hasDerivAt_erfc (0 + ν / 2)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).add_const (ν / 2))).congr_deriv (by simp)
    have hc2 : HasDerivAt (fun ω : ℝ ↦ TauCeti.Real.erfc (ω - ν / 2))
        (-(2 / √π * Real.exp (-(ν / 2) ^ 2))) 0 := by
      have h0 : 0 - ν / 2 = -(ν / 2) := zero_sub _
      have hd := (TauCeti.Real.hasDerivAt_erfc (0 - ν / 2)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).sub_const (ν / 2))
      refine hd.congr_deriv ?_
      rw [h0, neg_sq]
      ring
    have hinner := (hp1.mul hc1).add (hp2.mul hc2)
    have hprod := (he_sq.const_mul (π / 2)).mul hinner
    refine hprod.congr_deriv ?_
    simp only [zero_pow two_ne_zero, Real.exp_zero, neg_zero, zero_mul, mul_zero, zero_add,
      zero_sub, TauCeti.Real.erfc_def, TauCeti.Real.erf_neg]
    have hexp_eq : -(ν / 2) ^ 2 = -ν ^ 2 / 4 := by ring
    rw [hexp_eq]
    ring
  let ωseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hω_pos : ∀ n, 0 < ωseq n := fun n ↦ by dsimp [ωseq]; positivity
  have hω_tendsto : Tendsto ωseq atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (hω_pos n).ne'⟩
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact ht.congr fun n ↦ by simp [ωseq]
  have hslope : Tendsto (fun n ↦ (F (ωseq n) - F 0) / ωseq n) atTop
      (𝓝 (-π * (ν * TauCeti.Real.erf (ν / 2) + 2 * Real.exp (-ν ^ 2 / 4) / √π))) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hF_deriv).comp hω_tendsto
    simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using hs
  have hseq_eq : ∀ n, (F (ωseq n) - F 0) / ωseq n =
      ∫ t : ℝ, (Real.exp (-t ^ 2) * Real.cos (t * ν) - 1) / (ωseq n ^ 2 + t ^ 2) := by
    intro n
    have hpos := hω_pos n
    have herd := erdelyi_gaussian_cauchy_integral_real hpos ν
    have hF_val : F (ωseq n) / ωseq n =
        ∫ t : ℝ, Real.exp (-t ^ 2) / (ωseq n ^ 2 + t ^ 2) * Real.cos (t * ν) := by
      have h1 : F (ωseq n) / ωseq n = Real.exp (ωseq n ^ 2) *
          ((π / (2 * ωseq n)) *
            (Real.exp (ωseq n * ν) * TauCeti.Real.erfc (ωseq n + ν / 2) +
              Real.exp (-ωseq n * ν) * TauCeti.Real.erfc (ωseq n - ν / 2))) := by
        dsimp [F]; field_simp
      rw [h1, herd, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hgauss0 : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
    have hgauss : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2) / ωseq n ^ 2) :=
      hgauss0.div_const (ωseq n ^ 2)
    have hint1 : Integrable (fun t : ℝ ↦
        Real.exp (-t ^ 2) / (ωseq n ^ 2 + t ^ 2) * Real.cos (t * ν)) := by
      refine hgauss.mono'
        (by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      calc
        Real.exp (-t ^ 2) / (ωseq n ^ 2 + t ^ 2) * |Real.cos (t * ν)|
            ≤ Real.exp (-t ^ 2) / (ωseq n ^ 2 + t ^ 2) * 1 := by gcongr; exact Real.abs_cos_le_one _
        _ ≤ Real.exp (-t ^ 2) / ωseq n ^ 2 := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hpos) (by nlinarith)
    have hint2 : Integrable (fun t : ℝ ↦ (1 : ℝ) / (ωseq n ^ 2 + t ^ 2)) := by
      have hsub : (fun t : ℝ ↦ (1 : ℝ) / (ωseq n ^ 2 + t ^ 2)) =
          fun t ↦ (1 / ωseq n ^ 2) * (1 + ((ωseq n)⁻¹ * t) ^ 2)⁻¹ := by
        ext t; field_simp
      rw [hsub]
      exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hpos.ne')).const_mul _
    rw [sub_div, hF_val, hF0, ← integral_inv_omega_sq_add_sq hpos, ← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    ring
  have hdct : Tendsto (fun n ↦
      ∫ t : ℝ, (Real.exp (-t ^ 2) * Real.cos (t * ν) - 1) / (ωseq n ^ 2 + t ^ 2)) atTop
      (𝓝 (∫ t : ℝ, (Real.exp (-t ^ 2) * Real.cos (t * ν) - 1) / t ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t ↦ |(Real.exp (-t ^ 2) * Real.cos (t * ν) - 1) / t ^ 2|)
      (fun n ↦ (by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable)
      (integrable_zero_mode_cos ν).abs
      (fun n ↦ Eventually.of_forall fun t ↦ ?_)
      (Eventually.of_forall fun t ↦ ?_)
    · rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos (by positivity : 0 < ωseq n ^ 2 + t ^ 2),
        abs_of_nonneg (sq_nonneg t)]
      by_cases ht : t = 0
      · subst ht; simp
      · exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_ne_zero ht)
          (by nlinarith [sq_nonneg (ωseq n)])
    · by_cases ht : t = 0
      · subst ht; simp
      · have h0 : Tendsto (fun n ↦ ωseq n ^ 2 + t ^ 2) atTop (𝓝 (t ^ 2)) := by
          have hw0 : Tendsto ωseq atTop (𝓝 0) :=
            (tendsto_nhdsWithin_iff.mp hω_tendsto).1
          simpa using (hw0.pow 2).add tendsto_const_nhds
        exact tendsto_const_nhds.div h0 (pow_ne_zero 2 ht)
  have hslope' : Tendsto (fun n ↦
      ∫ t : ℝ, (Real.exp (-t ^ 2) * Real.cos (t * ν) - 1) / (ωseq n ^ 2 + t ^ 2)) atTop
      (𝓝 (-π * (ν * TauCeti.Real.erf (ν / 2) + 2 * Real.exp (-ν ^ 2 / 4) / √π))) := by
    simpa [hseq_eq] using hslope
  exact tendsto_nhds_unique hdct hslope'

/-- Pairwise summed integral representation of the zero-mode correction $\mathcal{J}_0$
(`\label{eq::J02}`, `new.tex:315`): antisymmetry of $z_i - z_j$ cancels the odd imaginary part
pointwise, making the complex integrand Bochner integrable over $\mathbb{R}$. -/
theorem ewald2DZeroMode_eq_integral {Lx Ly α : ℝ} (hα : 0 < α) {N : ℕ} (q : Fin N → ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (ewald2DZeroMode Lx Ly α q r : ℂ) =
      (1 / (2 * α * Lx * Ly) : ℂ) *
        ∫ t : ℝ, ∑ i, ∑ j, (q i * q j : ℂ) *
          (((Real.exp (-t ^ 2) : ℂ) *
              Complex.exp (2 * Complex.I * (α : ℂ) *
                ((coordZ (r i) - coordZ (r j) : ℝ) : ℂ) * (t : ℂ)) - 1) /
            (t : ℂ) ^ 2) := by
  have hpt : ∀ t : ℝ,
      (∑ i, ∑ j, (q i * q j : ℂ) *
        (((Real.exp (-t ^ 2) : ℂ) *
            Complex.exp (2 * Complex.I * (α : ℂ) *
              ((coordZ (r i) - coordZ (r j) : ℝ) : ℂ) * (t : ℂ)) - 1) /
          (t : ℂ) ^ 2)) =
      ((∑ i, ∑ j, q i * q j *
        ((Real.exp (-t ^ 2) *
            Real.cos (t * (2 * α * (coordZ (r i) - coordZ (r j)))) - 1) / t ^ 2) : ℝ) : ℂ) := by
    intro t
    have hsin_sum : ∑ i, ∑ j, q i * q j *
        (Real.exp (-t ^ 2) * Real.sin (t * (2 * α * (coordZ (r i) - coordZ (r j)))) / t ^ 2) =
        0 := by
      have hswap : ∑ i, ∑ j, q i * q j *
          (Real.exp (-t ^ 2) * Real.sin (t * (2 * α * (coordZ (r i) - coordZ (r j)))) / t ^ 2) =
          -(∑ i, ∑ j, q i * q j *
            (Real.exp (-t ^ 2) * Real.sin (t * (2 * α * (coordZ (r i) - coordZ (r j)))) /
              t ^ 2)) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have harg : t * (2 * α * (coordZ (r j) - coordZ (r i))) =
            -(t * (2 * α * (coordZ (r i) - coordZ (r j)))) := by ring
        rw [harg, Real.sin_neg]
        ring
      linarith
    have hexpand : ∀ i j,
        (q i * q j : ℂ) *
          (((Real.exp (-t ^ 2) : ℂ) *
              Complex.exp (2 * Complex.I * (α : ℂ) *
                ((coordZ (r i) - coordZ (r j) : ℝ) : ℂ) * (t : ℂ)) - 1) /
            (t : ℂ) ^ 2) =
        ((q i * q j *
          ((Real.exp (-t ^ 2) *
              Real.cos (t * (2 * α * (coordZ (r i) - coordZ (r j)))) - 1) / t ^ 2) : ℝ) : ℂ) +
        Complex.I * ((q i * q j *
          (Real.exp (-t ^ 2) *
            Real.sin (t * (2 * α * (coordZ (r i) - coordZ (r j)))) / t ^ 2) : ℝ) : ℂ) := by
      intro i j
      have harg : 2 * Complex.I * (α : ℂ) * ((coordZ (r i) - coordZ (r j) : ℝ) : ℂ) * (t : ℂ) =
          ((t * (2 * α * (coordZ (r i) - coordZ (r j))) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      by_cases ht : t = 0
      · subst ht; simp
      · have htc : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht)
        have htr : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
        push_cast
        field_simp [htc, htr]
        ring
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum, hsin_sum,
      Complex.ofReal_zero, mul_zero, add_zero]
  simp_rw [hpt]
  have hcast_int : (∫ t : ℝ, ((∑ i, ∑ j, q i * q j *
      ((Real.exp (-t ^ 2) *
          Real.cos (t * (2 * α * (coordZ (r i) - coordZ (r j)))) - 1) / t ^ 2) : ℝ) : ℂ)) =
      ((∫ t : ℝ, ∑ i, ∑ j, q i * q j *
        ((Real.exp (-t ^ 2) *
            Real.cos (t * (2 * α * (coordZ (r i) - coordZ (r j)))) - 1) / t ^ 2) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcast_int]
  have hint : ∀ i j : Fin N, Integrable (fun t : ℝ ↦ q i * q j *
      ((Real.exp (-t ^ 2) *
          Real.cos (t * (2 * α * (coordZ (r i) - coordZ (r j)))) - 1) / t ^ 2)) :=
    fun i j ↦ (integrable_zero_mode_cos (2 * α * (coordZ (r i) - coordZ (r j)))).const_mul _
  have hfin_int : ∀ (s : Finset (Fin N)) (g : Fin N → ℝ → ℝ),
      (∀ i ∈ s, Integrable (g i)) →
        Integrable (fun t : ℝ ↦ ∑ i ∈ s, g i t) ∧
          ∫ t : ℝ, ∑ i ∈ s, g i t = ∑ i ∈ s, ∫ t : ℝ, g i t := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        obtain ⟨hs_i, hs_eq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
        have ha_i := hg a (Finset.mem_insert_self a s)
        simp_rw [Finset.sum_insert ha]
        refine ⟨ha_i.add hs_i, ?_⟩
        have hadd := integral_add ha_i hs_i
        rw [hadd, hs_eq]
  have hsum_int : ∫ t : ℝ, ∑ i, ∑ j, q i * q j *
      ((Real.exp (-t ^ 2) *
          Real.cos (t * (2 * α * (coordZ (r i) - coordZ (r j)))) - 1) / t ^ 2) =
      ∑ i, ∑ j, q i * q j * (-π *
        ((2 * α * (coordZ (r i) - coordZ (r j))) *
            TauCeti.Real.erf ((2 * α * (coordZ (r i) - coordZ (r j))) / 2) +
          2 * Real.exp (-(2 * α * (coordZ (r i) - coordZ (r j))) ^ 2 / 4) / √π)) := by
    let term : Fin N → Fin N → ℝ → ℝ := fun i j t ↦ q i * q j *
      ((Real.exp (-t ^ 2) *
          Real.cos (t * (2 * α * (coordZ (r i) - coordZ (r j)))) - 1) / t ^ 2)
    change ∫ t : ℝ, ∑ i, ∑ j, term i j t = _
    rw [(hfin_int Finset.univ (fun i t ↦ ∑ j, term i j t)
      fun i _ ↦ (hfin_int Finset.univ (term i) fun j _ ↦ hint i j).1).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hfin_int Finset.univ (term i) fun j _ ↦ hint i j).2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [term]
    rw [integral_const_mul, erdelyi_zero_mode_integral_cos]
  rw [hsum_int, ewald2DZeroMode_def]
  have hreal : (-π / (Lx * Ly)) * ∑ i, ∑ j, q i * q j *
        ((coordZ (r i) - coordZ (r j)) * TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r j))) +
          1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2)) =
      (1 / (2 * α * Lx * Ly)) * ∑ i, ∑ j, q i * q j * (-π *
        ((2 * α * (coordZ (r i) - coordZ (r j))) *
            TauCeti.Real.erf ((2 * α * (coordZ (r i) - coordZ (r j))) / 2) +
          2 * Real.exp (-(2 * α * (coordZ (r i) - coordZ (r j))) ^ 2 / 4) / √π)) := by
    by_cases hLx0 : Lx = 0
    · simp [hLx0]
    by_cases hLy0 : Ly = 0
    · simp [hLy0]
    have hpic : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    have hterm_eq : ∀ i j : Fin N,
        q i * q j * (-π *
          ((2 * α * (coordZ (r i) - coordZ (r j))) *
              TauCeti.Real.erf ((2 * α * (coordZ (r i) - coordZ (r j))) / 2) +
            2 * Real.exp (-(2 * α * (coordZ (r i) - coordZ (r j))) ^ 2 / 4) / √π)) =
        (-2 * α * π) * (q i * q j *
          ((coordZ (r i) - coordZ (r j)) *
              TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r j))) +
            1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2))) := by
      intro i j
      have h1 : (2 * α * (coordZ (r i) - coordZ (r j))) / 2 =
          α * (coordZ (r i) - coordZ (r j)) := by ring
      have h2 : -(2 * α * (coordZ (r i) - coordZ (r j))) ^ 2 / 4 =
          -α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2 := by ring
      rw [h1, h2]
      field_simp [hα.ne', hpic]
    simp_rw [hterm_eq, ← Finset.mul_sum]
    generalize (∑ i, ∑ j, q i * q j *
      ((coordZ (r i) - coordZ (r j)) * TauCeti.Real.erf (α * (coordZ (r i) - coordZ (r j))) +
        1 / (α * √π) * Real.exp (-α ^ 2 * (coordZ (r i) - coordZ (r j)) ^ 2))) = S
    field_simp [hα.ne', hLx0, hLy0]
  simpa using congrArg (Complex.ofReal : ℝ → ℂ) hreal

/-! ### 4. Appendix A: Whole-line trapezoidal rule error analysis -/

/-- Whole-line target integral $I(a, b) = \int_{-\infty}^\infty \frac{e^{-(a^2+t^2)}}{a^2+t^2}
e^{\mathsf{i} b t}\,dt$ of Appendix A. -/
def trapezoidalTargetIntegral (a b : ℝ) : ℂ :=
  ∫ t : ℝ, ((Real.exp (-(a ^ 2 + t ^ 2)) / (a ^ 2 + t ^ 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (b : ℂ) * (t : ℂ))

theorem trapezoidalTargetIntegral_def (a b : ℝ) :
    trapezoidalTargetIntegral a b =
      ∫ t : ℝ, ((Real.exp (-(a ^ 2 + t ^ 2)) / (a ^ 2 + t ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) := (rfl)

/-- Finite $(2M + 1)$-point trapezoidal rule sum $I_{M,\xi}$ (`new.tex:998`). -/
def trapezoidalApproxSum (M : ℕ) (ξ a b : ℝ) : ℂ :=
  (ξ : ℂ) * ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    ((Real.exp (-a ^ 2 - ((j : ℝ) * ξ) ^ 2) / (a ^ 2 + ((j : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (b : ℂ) * (j : ℂ) * (ξ : ℂ))

theorem trapezoidalApproxSum_def (M : ℕ) (ξ a b : ℝ) :
    trapezoidalApproxSum M ξ a b =
      (ξ : ℂ) * ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ((Real.exp (-a ^ 2 - ((j : ℝ) * ξ) ^ 2) / (a ^ 2 + ((j : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (b : ℂ) * (j : ℂ) * (ξ : ℂ)) := (rfl)

/-- Finite trapezoidal quadrature remainder $E_{M,\xi} := I - I_{M,\xi}$ (`new.tex:1000`). -/
def trapezoidalRemainder (M : ℕ) (ξ a b : ℝ) : ℂ :=
  trapezoidalTargetIntegral a b - trapezoidalApproxSum M ξ a b

theorem trapezoidalRemainder_def (M : ℕ) (ξ a b : ℝ) :
    trapezoidalRemainder M ξ a b =
      trapezoidalTargetIntegral a b - trapezoidalApproxSum M ξ a b := (rfl)

/-- Infinite-grid trapezoidal series $I_{\infty,\xi}$ obtained as $M \to \infty$. -/
def trapezoidalInfiniteSum (ξ a b : ℝ) : ℂ :=
  (ξ : ℂ) * ∑' j : ℤ,
    ((Real.exp (-a ^ 2 - ((j : ℝ) * ξ) ^ 2) / (a ^ 2 + ((j : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (b : ℂ) * (j : ℂ) * (ξ : ℂ))

theorem trapezoidalInfiniteSum_def (ξ a b : ℝ) :
    trapezoidalInfiniteSum ξ a b =
      (ξ : ℂ) * ∑' j : ℤ,
        ((Real.exp (-a ^ 2 - ((j : ℝ) * ξ) ^ 2) / (a ^ 2 + ((j : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (b : ℂ) * (j : ℂ) * (ξ : ℂ)) := (rfl)

/-- Asymptotic $M \to \infty$ trapezoidal quadrature remainder $E_{\infty,\xi}$. -/
def trapezoidalLimitRemainder (ξ a b : ℝ) : ℂ :=
  trapezoidalTargetIntegral a b - trapezoidalInfiniteSum ξ a b

theorem trapezoidalLimitRemainder_def (ξ a b : ℝ) :
    trapezoidalLimitRemainder ξ a b =
      trapezoidalTargetIntegral a b - trapezoidalInfiniteSum ξ a b := (rfl)

/-- Pole/residue correction term $\frac{\pi}{a} \frac{e^{-ab} + e^{ab}}{1 - e^{2\pi a / \xi}}$
of the whole-line trapezoidal rule (`new.tex:1013, 1025`). -/
def trapezoidalResidueTerm (ξ a b : ℝ) : ℝ :=
  (π / a) * ((Real.exp (-a * b) + Real.exp (a * b)) / (1 - Real.exp (2 * π * a / ξ)))

theorem trapezoidalResidueTerm_def (ξ a b : ℝ) :
    trapezoidalResidueTerm ξ a b =
      (π / a) * ((Real.exp (-a * b) + Real.exp (a * b)) / (1 - Real.exp (2 * π * a / ξ))) := (rfl)

/-- Remainder error term $E_{\mathrm{err}}$ after extracting the simple-pole residue contribution
(`new.tex:1025`). -/
def trapezoidalErrTerm (ξ a b : ℝ) : ℂ :=
  trapezoidalLimitRemainder ξ a b - (trapezoidalResidueTerm ξ a b : ℂ)

theorem trapezoidalErrTerm_def (ξ a b : ℝ) :
    trapezoidalErrTerm ξ a b =
      trapezoidalLimitRemainder ξ a b - (trapezoidalResidueTerm ξ a b : ℂ) := (rfl)

/-- Exact closed form of $I(a, b)$ from Erdélyi's identity. -/
theorem trapezoidalTargetIntegral_eq_erfc {a : ℝ} (ha : 0 < a) (b : ℝ) :
    trapezoidalTargetIntegral a b =
      (((π / (2 * a)) *
        (Real.exp (a * b) * TauCeti.Real.erfc (a + b / 2) +
          Real.exp (-a * b) * TauCeti.Real.erfc (a - b / 2)) : ℝ) : ℂ) := by
  rw [trapezoidalTargetIntegral_def, erdelyi_gaussian_cauchy_integral ha b, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp
  have hexp : Real.exp (-a ^ 2) * (Real.exp (-t ^ 2) / (a ^ 2 + t ^ 2)) =
      Real.exp (-(a ^ 2 + t ^ 2)) / (a ^ 2 + t ^ 2) := by
    rw [← mul_div_assoc, ← Real.exp_add]
    ring_nf
  have h1 : Complex.I * (t : ℂ) * (b : ℂ) = Complex.I * (b : ℂ) * (t : ℂ) := by ring
  rw [← hexp, h1, Complex.ofReal_mul, mul_assoc]

private lemma finset_sum_Icc_neg_eq {α : Type*} [AddCommMonoid α] (f : ℤ → α) (M : ℕ) :
    ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f j =
      (∑ k ∈ Finset.range M, f ((k : ℤ) + 1)) + f 0 +
        ∑ k ∈ Finset.range M, f (-((k : ℤ) + 1)) := by
  induction M with
  | zero => simp
  | succ m ih =>
      have hsub : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (((m : ℤ) + 1)) (insert (-((m : ℤ) + 1)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
        omega
      have hni1 : ((m : ℤ) + 1) ∉ insert (-((m : ℤ) + 1)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hni2 : -((m : ℤ) + 1) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsub, Finset.sum_insert hni1, Finset.sum_insert hni2, ih, Finset.sum_range_succ,
        Finset.sum_range_succ]
      abel

private lemma summable_trapezoidal_nodes {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (b : ℝ) :
    Summable (fun j : ℤ ↦
      ((Real.exp (-a ^ 2 - ((j : ℝ) * ξ) ^ 2) / (a ^ 2 + ((j : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (b : ℂ) * (j : ℂ) * (ξ : ℂ))) := by
  have hbound : Summable (fun j : ℤ ↦ (1 / a ^ 2) * Real.exp (-ξ ^ 2 * |(j : ℝ)|)) := by
    have hnat : Summable (fun n : ℕ ↦ (1 / a ^ 2) * (Real.exp (-ξ ^ 2)) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by nlinarith))).mul_left _
    have hpos : Summable (fun n : ℕ ↦ (1 / a ^ 2) * Real.exp (-ξ ^ 2 * |((n : ℤ) : ℝ)|)) := by
      refine hnat.congr fun n ↦ ?_
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), ← Real.exp_nat_mul]
      ring_nf
    refine Summable.of_nat_of_neg hpos ?_
    refine hpos.congr fun n ↦ ?_
    simp [abs_neg]
  refine Summable.of_norm (hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_)
  have hcexp : ‖Complex.exp (Complex.I * (b : ℂ) * (j : ℂ) * (ξ : ℂ))‖ = 1 := by
    have h1 : Complex.I * (b : ℂ) * (j : ℂ) * (ξ : ℂ) =
        ((b * (j : ℝ) * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hcexp, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have hj_sq : |(j : ℝ)| ≤ (j : ℝ) ^ 2 := by
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
      nlinarith [sq_abs (j : ℝ)]
  calc
    Real.exp (-a ^ 2 - ((j : ℝ) * ξ) ^ 2) / (a ^ 2 + ((j : ℝ) * ξ) ^ 2)
        ≤ Real.exp (-((j : ℝ) * ξ) ^ 2) / a ^ 2 := by
          have he : Real.exp (-a ^ 2 - ((j : ℝ) * ξ) ^ 2) ≤ Real.exp (-((j : ℝ) * ξ) ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact (div_le_div_of_nonneg_right he (by positivity)).trans
            (div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos ha) (by nlinarith))
    _ = (1 / a ^ 2) * Real.exp (-((j : ℝ) * ξ) ^ 2) := by ring
    _ ≤ (1 / a ^ 2) * Real.exp (-ξ ^ 2 * |(j : ℝ)|) := by
          gcongr
          nlinarith

/-- As $M \to \infty$, the $(2M+1)$-point trapezoidal remainder $E_{M,\xi}$ converges to
$E_{\infty,\xi}$ (`new.tex:1001`). -/
theorem tendsto_trapezoidalRemainder_atTop {ξ a : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (b : ℝ) :
    Tendsto (fun M : ℕ ↦ trapezoidalRemainder M ξ a b) atTop
      (𝓝 (trapezoidalLimitRemainder ξ a b)) := by
  let term : ℤ → ℂ := fun j ↦
    ((Real.exp (-a ^ 2 - ((j : ℝ) * ξ) ^ 2) / (a ^ 2 + ((j : ℝ) * ξ) ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (b : ℂ) * (j : ℂ) * (ξ : ℂ))
  have hsum : Summable term := summable_trapezoidal_nodes hξ ha b
  have hs1 : Summable (fun k : ℕ ↦ term ((k : ℤ) + 1)) :=
    hsum.comp_injective fun _ _ h ↦ by omega
  have hs2 : Summable (fun k : ℕ ↦ term (-((k : ℤ) + 1))) :=
    hsum.comp_injective fun _ _ h ↦ by omega
  have ht1 := hs1.hasSum.tendsto_sum_nat
  have ht2 := hs2.hasSum.tendsto_sum_nat
  have htsum := tsum_of_add_one_of_neg_add_one hs1 hs2
  have hpart : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term j) atTop
      (𝓝 (∑' j : ℤ, term j)) := by
    simp_rw [finset_sum_Icc_neg_eq term]
    rw [htsum]
    exact (ht1.add tendsto_const_nhds).add ht2
  rw [trapezoidalLimitRemainder_def, trapezoidalInfiniteSum_def]
  have hrew : (fun M : ℕ ↦ trapezoidalRemainder M ξ a b) =
      fun M : ℕ ↦ trapezoidalTargetIntegral a b -
        (ξ : ℂ) * ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), term j := by
    ext M; rw [trapezoidalRemainder_def, trapezoidalApproxSum_def]
  rw [hrew]
  exact tendsto_const_nhds.sub (hpart.const_mul (ξ : ℂ))

/-- Exact residue-plus-remainder decomposition $E_{\infty,\xi} =
\frac{\pi}{a} \frac{e^{-ab} + e^{ab}}{1 - e^{2\pi a / \xi}} + E_{\mathrm{err}}$
(`new.tex:1025`). -/
theorem trapezoidalLimitRemainder_eq (ξ a b : ℝ) :
    trapezoidalLimitRemainder ξ a b =
      (trapezoidalResidueTerm ξ a b : ℂ) + trapezoidalErrTerm ξ a b := by
  rw [trapezoidalErrTerm_def]
  ring

private lemma fourier_scaled_trapezoidal_kernel {ξ a : ℝ} (hξ : 0 < ξ) (b w : ℝ) :
    (𝓕 (fun u : ℝ ↦ (ξ : ℂ) *
      (((Real.exp (-a ^ 2 - (u * ξ) ^ 2) / (a ^ 2 + (u * ξ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (b : ℂ) * (u : ℂ) * (ξ : ℂ)))) w) =
      trapezoidalTargetIntegral a (b - 2 * π * w / ξ) := by
  rw [fourier_real_eq_integral_exp_smul, trapezoidalTargetIntegral_def]
  have hsub : (fun x : ℝ ↦
      Complex.exp (↑(-2 * π * x * w) * Complex.I) •
        ((ξ : ℂ) * (((Real.exp (-a ^ 2 - (x * ξ) ^ 2) / (a ^ 2 + (x * ξ) ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (b : ℂ) * (x : ℂ) * (ξ : ℂ))))) =
      fun x : ℝ ↦ (ξ : ℂ) *
        ((((Real.exp (-(a ^ 2 + (ξ * x) ^ 2)) / (a ^ 2 + (ξ * x) ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((b - 2 * π * w / ξ : ℝ) : ℂ) * ((ξ * x : ℝ) : ℂ)))) := by
    ext x
    simp only [smul_eq_mul]
    have hexp1 : -a ^ 2 - (x * ξ) ^ 2 = -(a ^ 2 + (ξ * x) ^ 2) := by ring
    have hexp2 : (x * ξ) ^ 2 = (ξ * x) ^ 2 := by ring
    rw [hexp1, hexp2]
    have hmul : Complex.exp (↑(-2 * π * x * w) * Complex.I) *
        ((ξ : ℂ) * (((Real.exp (-(a ^ 2 + (ξ * x) ^ 2)) / (a ^ 2 + (ξ * x) ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (b : ℂ) * (x : ℂ) * (ξ : ℂ)))) =
        (ξ : ℂ) * (((Real.exp (-(a ^ 2 + (ξ * x) ^ 2)) / (a ^ 2 + (ξ * x) ^ 2) : ℝ) : ℂ) *
          (Complex.exp (↑(-2 * π * x * w) * Complex.I) *
            Complex.exp (Complex.I * (b : ℂ) * (x : ℂ) * (ξ : ℂ)))) := by ring
    rw [hmul, ← Complex.exp_add]
    congr 3
    push_cast
    have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
    field_simp [hξc]
    ring
  rw [hsub, integral_const_mul,
    Measure.integral_comp_mul_left
      (fun t : ℝ ↦ ((Real.exp (-(a ^ 2 + t ^ 2)) / (a ^ 2 + t ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((b - 2 * π * w / ξ : ℝ) : ℂ) * (t : ℂ))) ξ]
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  simp [abs_of_pos hξ, Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hξc]

private lemma erfc_mode_pair_bound {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    |Real.exp (2 * a * X) * TauCeti.Real.erfc (a + X) -
        Real.exp (-2 * a * X) * TauCeti.Real.erfc (X - a)| ≤
      (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * X)) * Real.exp (-X ^ 2) := by
  have h1 : Real.exp (2 * a * X) * TauCeti.Real.erfc (a + X) ≤ Real.exp (-a ^ 2 - X ^ 2) := by
    calc
      Real.exp (2 * a * X) * TauCeti.Real.erfc (a + X)
          ≤ Real.exp (2 * a * X) * Real.exp (-(a + X) ^ 2) := by
            gcongr; exact erfc_le_exp_neg_sq (by linarith)
      _ = Real.exp (-a ^ 2 - X ^ 2) := by rw [← Real.exp_add]; ring_nf
  have h1_nn : 0 ≤ Real.exp (2 * a * X) * TauCeti.Real.erfc (a + X) :=
    mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erfc_pos _).le
  have h2_nn : 0 ≤ Real.exp (-2 * a * X) * TauCeti.Real.erfc (X - a) :=
    mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erfc_pos _).le
  have h2 : Real.exp (-2 * a * X) * TauCeti.Real.erfc (X - a) ≤
      (Real.exp (-a ^ 2) + 2 * Real.exp (-a * X)) * Real.exp (-X ^ 2) := by
    rcases le_or_gt a X with haX | haX
    · calc
        Real.exp (-2 * a * X) * TauCeti.Real.erfc (X - a)
            ≤ Real.exp (-2 * a * X) * Real.exp (-(X - a) ^ 2) := by
              gcongr; exact erfc_le_exp_neg_sq (by linarith)
        _ = Real.exp (-a ^ 2) * Real.exp (-X ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ (Real.exp (-a ^ 2) + 2 * Real.exp (-a * X)) * Real.exp (-X ^ 2) := by
              gcongr; linarith [Real.exp_pos (-a * X)]
    · calc
        Real.exp (-2 * a * X) * TauCeti.Real.erfc (X - a)
            ≤ Real.exp (-2 * a * X) * 2 := by
              gcongr; exact (TauCeti.Real.erfc_lt_two _).le
        _ ≤ 2 * Real.exp (-a * X - X ^ 2) := by
              rw [mul_comm]
              gcongr
              nlinarith
        _ = 2 * Real.exp (-a * X) * Real.exp (-X ^ 2) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ (Real.exp (-a ^ 2) + 2 * Real.exp (-a * X)) * Real.exp (-X ^ 2) := by
              linarith [mul_nonneg (Real.exp_pos (-a ^ 2)).le (Real.exp_pos (-X ^ 2)).le]
  have h1' : Real.exp (-a ^ 2 - X ^ 2) = Real.exp (-a ^ 2) * Real.exp (-X ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1'] at h1
  have habs : |Real.exp (2 * a * X) * TauCeti.Real.erfc (a + X) -
      Real.exp (-2 * a * X) * TauCeti.Real.erfc (X - a)| ≤
      Real.exp (2 * a * X) * TauCeti.Real.erfc (a + X) +
        Real.exp (-2 * a * X) * TauCeti.Real.erfc (X - a) := by
    linarith [abs_sub (Real.exp (2 * a * X) * TauCeti.Real.erfc (a + X))
      (Real.exp (-2 * a * X) * TauCeti.Real.erfc (X - a)),
      abs_of_nonneg h1_nn, abs_of_nonneg h2_nn]
  linarith

/-- Individual mode term in the Poisson-summation tail expansion of `trapezoidalErrTerm`. -/
def trapezoidalTailMode (a X : ℝ) : ℝ :=
  (π / (2 * a)) * (Real.exp (2 * a * X) * TauCeti.Real.erfc (a + X) -
    Real.exp (-2 * a * X) * TauCeti.Real.erfc (X - a))

theorem trapezoidalTailMode_def (a X : ℝ) :
    trapezoidalTailMode a X =
      (π / (2 * a)) * (Real.exp (2 * a * X) * TauCeti.Real.erfc (a + X) -
        Real.exp (-2 * a * X) * TauCeti.Real.erfc (X - a)) := (rfl)

/-- Exact Poisson-tail series representation and quantitative upper bound on
$E_{\mathrm{err}}(\xi, a, b)$ when $D := \pi / \xi - |b| / 2 > 0$. -/
theorem trapezoidalErrTerm_eq_and_norm_le {ξ a b : ℝ} (hξ : 0 < ξ) (ha : 0 < a)
    (hD : 0 < π / ξ - |b| / 2) :
    (Summable (fun k : ℕ ↦ trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ - b / 2)) ∧
      Summable (fun k : ℕ ↦ trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ + b / 2)) ∧
      trapezoidalErrTerm ξ a b =
        -(((∑' k : ℕ, trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ - b / 2)) +
          ∑' k : ℕ, trapezoidalTailMode a (π * ((k : ℝ) + 1) / ξ + b / 2) : ℝ) : ℂ)) ∧
    ‖trapezoidalErrTerm ξ a b‖ ≤
      (π / a) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * (π / ξ - |b| / 2))) *
        (Real.exp (-(π / ξ - |b| / 2) ^ 2) / (1 - Real.exp (-(π / ξ - |b| / 2) ^ 2))) := by
  let D : ℝ := π / ξ - |b| / 2
  let f : ℝ → ℂ := fun u ↦ (ξ : ℂ) *
    (((Real.exp (-a ^ 2 - (u * ξ) ^ 2) / (a ^ 2 + (u * ξ) ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (b : ℂ) * (u : ℂ) * (ξ : ℂ)))
  have hf_cont : Continuous f := by dsimp [f]; fun_prop (disch := intro _; positivity)
  have hf_decay : f =O[cocompact ℝ] (|·| ^ (-2 : ℝ)) := by
    rw [isBigO_iff]
    refine ⟨ξ / a ^ 2 * (2 / ξ ^ 2), ?_⟩
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    have hbd : ∀ u : ℝ, 1 ≤ |u| → ‖f u‖ ≤ (ξ / a ^ 2 * (2 / ξ ^ 2)) * |u| ^ (-2 : ℝ) := by
      intro u hu1
      have hu0 : 0 < |u| := zero_lt_one.trans_le hu1
      have hcexp : ‖Complex.exp (Complex.I * (b : ℂ) * (u : ℂ) * (ξ : ℂ))‖ = 1 := by
        have h1 : Complex.I * (b : ℂ) * (u : ℂ) * (ξ : ℂ) =
            ((b * u * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I]
      dsimp [f]
      rw [norm_mul, norm_mul, hcexp, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hξ, abs_of_pos (by positivity)]
      have hexp_sq : Real.exp (-(u * ξ) ^ 2) ≤ 2 / ((u * ξ) ^ 2) := by
        have hux_ne : u * ξ ≠ 0 := mul_ne_zero (abs_pos.mp hu0) hξ.ne'
        have hux_pos : 0 < (u * ξ) ^ 2 := sq_pos_of_ne_zero hux_ne
        have h1 : 1 + (u * ξ) ^ 2 ≤ Real.exp ((u * ξ) ^ 2) := by
          linarith [Real.add_one_le_exp ((u * ξ) ^ 2)]
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (div_pos two_pos hux_pos)]
        have h2 : (2 / (u * ξ) ^ 2)⁻¹ ≤ 1 + (u * ξ) ^ 2 := by
          rw [inv_div]
          linarith
        exact h2.trans h1
      have hrpow : |u| ^ (-2 : ℝ) = 1 / u ^ 2 := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two,
          abs_mul_abs_self, ← sq, one_div]
      rw [hrpow]
      calc
        ξ * (Real.exp (-a ^ 2 - (u * ξ) ^ 2) / (a ^ 2 + (u * ξ) ^ 2))
            ≤ ξ * (Real.exp (-(u * ξ) ^ 2) / a ^ 2) := by
              gcongr
              · nlinarith
              · nlinarith
        _ ≤ ξ * ((2 / (u * ξ) ^ 2) / a ^ 2) := by gcongr
        _ = ξ / a ^ 2 * (2 / ξ ^ 2) * (1 / u ^ 2) := by field_simp
    refine ⟨?_, ?_⟩
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with u hu
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbd u (by rw [abs_of_neg (by linarith)]; linarith)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      rw [Real.norm_of_nonneg (by positivity)]
      exact hbd u (by rw [abs_of_pos (by linarith)]; linarith)
  have hFf_eq : ∀ w : ℝ, 𝓕 f w = trapezoidalTargetIntegral a (b - 2 * π * w / ξ) :=
    fourier_scaled_trapezoidal_kernel hξ b
  let q_pole : ℝ := Real.exp (-2 * π * a / ξ)
  have hq_pole_lt : q_pole < 1 := Real.exp_lt_one_iff.mpr (by
    have hp : 0 < 2 * π * a / ξ := by positivity
    rw [show -2 * π * a / ξ = -(2 * π * a / ξ) by ring]
    linarith)
  let q_err : ℝ := Real.exp (-D ^ 2)
  have hq_err_lt : q_err < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < D ^ 2 := sq_pos_of_pos hD
    linarith)
  let Xplus : ℕ → ℝ := fun k ↦ π * ((k : ℝ) + 1) / ξ - b / 2
  let Xminus : ℕ → ℝ := fun k ↦ π * ((k : ℝ) + 1) / ξ + b / 2
  let tailPlus : ℕ → ℝ := fun k ↦
    (π / (2 * a)) * (Real.exp (2 * a * Xplus k) * TauCeti.Real.erfc (a + Xplus k) -
      Real.exp (-2 * a * Xplus k) * TauCeti.Real.erfc (Xplus k - a))
  let tailMinus : ℕ → ℝ := fun k ↦
    (π / (2 * a)) * (Real.exp (2 * a * Xminus k) * TauCeti.Real.erfc (a + Xminus k) -
      Real.exp (-2 * a * Xminus k) * TauCeti.Real.erfc (Xminus k - a))
  let polePlus : ℕ → ℝ := fun k ↦ (π / a) * Real.exp (a * b) * q_pole ^ (k + 1)
  let poleMinus : ℕ → ℝ := fun k ↦ (π / a) * Real.exp (-a * b) * q_pole ^ (k + 1)
  have hXplus_ge : ∀ k : ℕ, ((k : ℝ) + 1) * D ≤ Xplus k := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hb_le : b / 2 ≤ |b| / 2 := by linarith [le_abs_self b]
    have hmul : ((k : ℝ) + 1) * (|b| / 2) ≥ |b| / 2 :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    have hrew : π * ((k : ℝ) + 1) / ξ = ((k : ℝ) + 1) * (π / ξ) := by ring
    dsimp [Xplus, D]
    rw [hrew]
    linarith
  have hXminus_ge : ∀ k : ℕ, ((k : ℝ) + 1) * D ≤ Xminus k := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hb_le : -(|b| / 2) ≤ b / 2 := by linarith [neg_abs_le b]
    have hmul : ((k : ℝ) + 1) * (|b| / 2) ≥ |b| / 2 :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    have hrew : π * ((k : ℝ) + 1) / ξ = ((k : ℝ) + 1) * (π / ξ) := by ring
    dsimp [Xminus, D]
    rw [hrew]
    linarith
  have htailPlus_le : ∀ k : ℕ, |tailPlus k| ≤
      (π / (2 * a)) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) * q_err ^ (k + 1) := by
    intro k
    have hXk_ge : D ≤ Xplus k := by
      have hk1 : 1 * D ≤ ((k : ℝ) + 1) * D := by
        gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [hXplus_ge k]
    have hXk_pos : 0 < Xplus k := hD.trans_le hXk_ge
    dsimp [tailPlus]
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / (2 * a))]
    have hbd := erfc_mode_pair_bound ha hXk_pos
    have hexp_a : Real.exp (-a * Xplus k) ≤ Real.exp (-a * D) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_sq : Real.exp (-Xplus k ^ 2) ≤ q_err ^ (k + 1) := by
      have hsq1 : (((k : ℝ) + 1) * D) ^ 2 ≤ Xplus k ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hXplus_ge k) 2
      have hsq2 : ((k : ℝ) + 1) * D ^ 2 ≤ (((k : ℝ) + 1) * D) ^ 2 := by
        have hk_sq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [sq_nonneg D]
      dsimp [q_err]
      rw [← Real.exp_nat_mul]
      push_cast
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      (π / (2 * a)) * |Real.exp (2 * a * Xplus k) * TauCeti.Real.erfc (a + Xplus k) -
          Real.exp (-2 * a * Xplus k) * TauCeti.Real.erfc (Xplus k - a)|
          ≤ (π / (2 * a)) * ((2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * Xplus k)) *
              Real.exp (-Xplus k ^ 2)) := by gcongr
      _ ≤ (π / (2 * a)) * ((2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) *
              q_err ^ (k + 1)) := by gcongr
      _ = (π / (2 * a)) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) *
              q_err ^ (k + 1) := by ring
  have htailMinus_le : ∀ k : ℕ, |tailMinus k| ≤
      (π / (2 * a)) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) * q_err ^ (k + 1) := by
    intro k
    have hXk_ge : D ≤ Xminus k := by
      have hk1 : 1 * D ≤ ((k : ℝ) + 1) * D := by
        gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [hXminus_ge k]
    have hXk_pos : 0 < Xminus k := hD.trans_le hXk_ge
    dsimp [tailMinus]
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / (2 * a))]
    have hbd := erfc_mode_pair_bound ha hXk_pos
    have hexp_a : Real.exp (-a * Xminus k) ≤ Real.exp (-a * D) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_sq : Real.exp (-Xminus k ^ 2) ≤ q_err ^ (k + 1) := by
      have hsq1 : (((k : ℝ) + 1) * D) ^ 2 ≤ Xminus k ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hXminus_ge k) 2
      have hsq2 : ((k : ℝ) + 1) * D ^ 2 ≤ (((k : ℝ) + 1) * D) ^ 2 := by
        have hk_sq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [sq_nonneg D]
      dsimp [q_err]
      rw [← Real.exp_nat_mul]
      push_cast
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      (π / (2 * a)) * |Real.exp (2 * a * Xminus k) * TauCeti.Real.erfc (a + Xminus k) -
          Real.exp (-2 * a * Xminus k) * TauCeti.Real.erfc (Xminus k - a)|
          ≤ (π / (2 * a)) * ((2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * Xminus k)) *
              Real.exp (-Xminus k ^ 2)) := by gcongr
      _ ≤ (π / (2 * a)) * ((2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) *
              q_err ^ (k + 1)) := by gcongr
      _ = (π / (2 * a)) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) *
              q_err ^ (k + 1) := by ring
  let gF : ℤ → ℂ := fun m ↦ 𝓕 f (m : ℝ)
  have hFf_pos_eq : ∀ k : ℕ, gF ((k + 1 : ℕ) : ℤ) =
      ((polePlus k + tailPlus k : ℝ) : ℂ) := by
    intro k
    dsimp [gF]
    rw [hFf_eq, trapezoidalTargetIntegral_eq_erfc ha]
    congr 1
    push_cast
    have hν : b - 2 * π * ((k : ℝ) + 1) / ξ = -2 * Xplus k := by dsimp [Xplus]; ring
    have hν2 : -2 * Xplus k / 2 = -Xplus k := by ring
    rw [hν, hν2]
    have herfc : TauCeti.Real.erfc (a + -Xplus k) = 2 - TauCeti.Real.erfc (Xplus k - a) := by
      have harg : a + -Xplus k = -(Xplus k - a) := by ring
      rw [harg, TauCeti.Real.erfc_neg]
    have hp : Real.exp (a * (-2 * Xplus k)) = Real.exp (a * b) * q_pole ^ (k + 1) := by
      dsimp [q_pole, Xplus]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      push_cast
      congr 1
      field_simp
      ring
    have hm : Real.exp (-a * (-2 * Xplus k)) = Real.exp (2 * a * Xplus k) := by ring_nf
    have hm2 : Real.exp (a * (-2 * Xplus k)) = Real.exp (-2 * a * Xplus k) := by ring_nf
    have ha2 : a - -Xplus k = a + Xplus k := by ring
    rw [herfc, ha2]
    calc
      π / (2 * a) * (Real.exp (a * (-2 * Xplus k)) * (2 - TauCeti.Real.erfc (Xplus k - a)) +
          Real.exp (-a * (-2 * Xplus k)) * TauCeti.Real.erfc (a + Xplus k))
          = (π / a) * Real.exp (a * (-2 * Xplus k)) +
              (π / (2 * a)) *
                (Real.exp (-a * (-2 * Xplus k)) * TauCeti.Real.erfc (a + Xplus k) -
                  Real.exp (a * (-2 * Xplus k)) * TauCeti.Real.erfc (Xplus k - a)) := by ring
      _ = polePlus k + tailPlus k := by
            have hp' : polePlus k = (π / a) * Real.exp (a * (-2 * Xplus k)) := by
              dsimp [polePlus]; rw [hp]; ring
            dsimp [tailPlus]
            rw [hp', hm, hm2]
  have hFf_neg_eq : ∀ k : ℕ, gF (-((k + 1 : ℕ) : ℤ)) =
      ((poleMinus k + tailMinus k : ℝ) : ℂ) := by
    intro k
    dsimp [gF]
    rw [hFf_eq, trapezoidalTargetIntegral_eq_erfc ha]
    congr 1
    push_cast
    have hν : b - 2 * π * -((k : ℝ) + 1) / ξ = 2 * Xminus k := by dsimp [Xminus]; ring
    have hν2 : 2 * Xminus k / 2 = Xminus k := by ring
    rw [hν, hν2]
    have herfc : TauCeti.Real.erfc (a - Xminus k) = 2 - TauCeti.Real.erfc (Xminus k - a) := by
      have harg : a - Xminus k = -(Xminus k - a) := by ring
      rw [harg, TauCeti.Real.erfc_neg]
    have hp : Real.exp (-a * (2 * Xminus k)) = Real.exp (-a * b) * q_pole ^ (k + 1) := by
      dsimp [q_pole, Xminus]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      push_cast
      congr 1
      field_simp
      ring
    have hm : Real.exp (a * (2 * Xminus k)) = Real.exp (2 * a * Xminus k) := by ring_nf
    have hm2 : Real.exp (-a * (2 * Xminus k)) = Real.exp (-2 * a * Xminus k) := by ring_nf
    rw [herfc]
    calc
      π / (2 * a) * (Real.exp (a * (2 * Xminus k)) * TauCeti.Real.erfc (a + Xminus k) +
          Real.exp (-a * (2 * Xminus k)) * (2 - TauCeti.Real.erfc (Xminus k - a)))
          = (π / a) * Real.exp (-a * (2 * Xminus k)) +
              (π / (2 * a)) *
                (Real.exp (a * (2 * Xminus k)) * TauCeti.Real.erfc (a + Xminus k) -
                  Real.exp (-a * (2 * Xminus k)) * TauCeti.Real.erfc (Xminus k - a)) := by ring
      _ = poleMinus k + tailMinus k := by
            have hp' : poleMinus k = (π / a) * Real.exp (-a * (2 * Xminus k)) := by
              dsimp [poleMinus]; rw [hp]; ring
            dsimp [tailMinus]
            rw [hp', hm, hm2]
  have hs_geom_pole : Summable (fun k : ℕ ↦ q_pole ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by dsimp [q_pole]; positivity) hq_pole_lt).mul_left
      q_pole).congr fun k ↦ (pow_succ' q_pole k).symm
  have hs_geom_err : Summable (fun k : ℕ ↦ q_err ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (by dsimp [q_err]; positivity) hq_err_lt).mul_left
      q_err).congr fun k ↦ (pow_succ' q_err k).symm
  have hs_polePlus : Summable polePlus := hs_geom_pole.mul_left _
  have hs_poleMinus : Summable poleMinus := hs_geom_pole.mul_left _
  have hs_tailPlus : Summable tailPlus :=
    Summable.of_abs ((hs_geom_err.mul_left _).of_nonneg_of_le (fun _ ↦ abs_nonneg _) htailPlus_le)
  have hs_tailMinus : Summable tailMinus :=
    Summable.of_abs ((hs_geom_err.mul_left _).of_nonneg_of_le (fun _ ↦ abs_nonneg _) htailMinus_le)
  have hs_Ff_pos : Summable (fun k : ℕ ↦ gF ((k : ℤ) + 1)) := by
    have hcast : (fun k : ℕ ↦ gF ((k : ℤ) + 1)) = fun k : ℕ ↦ gF ((k + 1 : ℕ) : ℤ) := by
      ext k; simp
    rw [hcast]
    simp_rw [hFf_pos_eq]
    exact Complex.summable_ofReal.mpr (hs_polePlus.add hs_tailPlus)
  have hs_Ff_neg : Summable (fun k : ℕ ↦ gF (-((k : ℤ) + 1))) := by
    have hcast : (fun k : ℕ ↦ gF (-((k : ℤ) + 1))) = fun k : ℕ ↦ gF (-((k + 1 : ℕ) : ℤ)) := by
      ext k; simp
    rw [hcast]
    simp_rw [hFf_neg_eq]
    exact Complex.summable_ofReal.mpr (hs_poleMinus.add hs_tailMinus)
  have hs_Ff : Summable gF :=
    Summable.of_add_one_of_neg_add_one hs_Ff_pos hs_Ff_neg
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf_cont one_lt_two
    hf_decay hs_Ff 0
  have hLHS_p : (∑' j : ℤ, f (0 + (j : ℝ))) = trapezoidalInfiniteSum ξ a b := by
    simp only [zero_add, f, trapezoidalInfiniteSum_def, tsum_mul_left, Complex.ofReal_intCast]
  have hRHS_p : (∑' m : ℤ, 𝓕 f m * fourier m ((0 : ℝ) : UnitAddCircle)) =
      trapezoidalTargetIntegral a b +
        (((∑' k : ℕ, polePlus k) + (∑' k : ℕ, poleMinus k) +
          ((∑' k : ℕ, tailPlus k) + (∑' k : ℕ, tailMinus k)) : ℝ) : ℂ) := by
    have hf0 : ∀ m : ℤ, fourier m ((0 : ℝ) : UnitAddCircle) = 1 := fun m ↦ by simp
    simp_rw [hf0, mul_one]
    change (∑' m : ℤ, gF m) = _
    rw [tsum_of_add_one_of_neg_add_one hs_Ff_pos hs_Ff_neg]
    have h0 : gF 0 = trapezoidalTargetIntegral a b := by dsimp [gF]; simpa using hFf_eq 0
    have hp_eq : ∀ k : ℕ, gF ((k : ℤ) + 1) = ((polePlus k + tailPlus k : ℝ) : ℂ) := fun k ↦ by
      simpa using hFf_pos_eq k
    have hn_eq : ∀ k : ℕ, gF (-((k : ℤ) + 1)) = ((poleMinus k + tailMinus k : ℝ) : ℂ) := fun k ↦ by
      simpa using hFf_neg_eq k
    simp_rw [hp_eq, hn_eq]
    rw [h0, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, hs_polePlus.tsum_add hs_tailPlus,
      hs_poleMinus.tsum_add hs_tailMinus]
    push_cast
    ring
  rw [hLHS_p, hRHS_p] at hpoisson
  have hpole_sum : (∑' k : ℕ, polePlus k) + (∑' k : ℕ, poleMinus k) =
      -trapezoidalResidueTerm ξ a b := by
    have hgsum : ∑' k : ℕ, q_pole ^ (k + 1) = q_pole / (1 - q_pole) := by
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by dsimp [q_pole]; positivity) hq_pole_lt]
      ring
    dsimp [polePlus, poleMinus]
    rw [tsum_mul_left, tsum_mul_left, hgsum, trapezoidalResidueTerm_def]
    have hq_inv : q_pole / (1 - q_pole) = -1 / (1 - Real.exp (2 * π * a / ξ)) := by
      have hprod : q_pole * Real.exp (2 * π * a / ξ) = 1 := by
        dsimp [q_pole]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hne1 : 1 - q_pole ≠ 0 := sub_ne_zero.mpr hq_pole_lt.ne'
      have hne2 : 1 - Real.exp (2 * π * a / ξ) ≠ 0 := by
        have : 1 < Real.exp (2 * π * a / ξ) :=
          Real.one_lt_exp_iff.mpr (by positivity)
        linarith
      field_simp [hne1, hne2]
      nlinarith [hprod]
    rw [hq_inv]
    ring
  have herr_eq : trapezoidalErrTerm ξ a b =
      -((∑' k : ℕ, tailPlus k) + (∑' k : ℕ, tailMinus k) : ℝ) := by
    rw [trapezoidalErrTerm_def, trapezoidalLimitRemainder_def, hpoisson, hpole_sum]
    push_cast
    ring
  refine ⟨⟨hs_tailPlus, hs_tailMinus, herr_eq⟩, ?_⟩
  rw [herr_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hgerr_sum : ∑' k : ℕ, q_err ^ (k + 1) = q_err / (1 - q_err) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hq_err_lt]
    ring
  have hsum_plus : |∑' k : ℕ, tailPlus k| ≤
      (π / (2 * a)) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) * (q_err / (1 - q_err)) := by
    calc
      |∑' k : ℕ, tailPlus k|
          ≤ ∑' k : ℕ, |tailPlus k| := by
            simpa using norm_tsum_le_tsum_norm hs_tailPlus.norm
      _ ≤ ∑' k : ℕ, (π / (2 * a)) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) *
            q_err ^ (k + 1) :=
          Summable.tsum_le_tsum htailPlus_le hs_tailPlus.abs (hs_geom_err.mul_left _)
      _ = (π / (2 * a)) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) *
            (q_err / (1 - q_err)) := by
          rw [tsum_mul_left, hgerr_sum]
  have hsum_minus : |∑' k : ℕ, tailMinus k| ≤
      (π / (2 * a)) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) * (q_err / (1 - q_err)) := by
    calc
      |∑' k : ℕ, tailMinus k|
          ≤ ∑' k : ℕ, |tailMinus k| := by
            simpa using norm_tsum_le_tsum_norm hs_tailMinus.norm
      _ ≤ ∑' k : ℕ, (π / (2 * a)) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) *
            q_err ^ (k + 1) :=
          Summable.tsum_le_tsum htailMinus_le hs_tailMinus.abs (hs_geom_err.mul_left _)
      _ = (π / (2 * a)) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) *
            (q_err / (1 - q_err)) := by
          rw [tsum_mul_left, hgerr_sum]
  calc
    |(∑' k : ℕ, tailPlus k) + (∑' k : ℕ, tailMinus k)|
        ≤ |∑' k : ℕ, tailPlus k| + |∑' k : ℕ, tailMinus k| := abs_add_le _ _
    _ ≤ (π / (2 * a)) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) * (q_err / (1 - q_err)) +
          (π / (2 * a)) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) *
            (q_err / (1 - q_err)) := add_le_add hsum_plus hsum_minus
    _ = (π / a) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * D)) * (q_err / (1 - q_err)) := by
        ring

/-- Quantitative upper bound on the trapezoidal remainder error $E_{\mathrm{err}}(\xi, a, b)$
uniform in $a > 0$, valid whenever $D := \pi / \xi - |b| / 2 > 0$:
$\|E_{\mathrm{err}}(\xi, a, b)\| \le \frac{\pi}{a}
  (2 e^{-a^2} + 2 e^{-a D}) \frac{e^{-D^2}}{1 - e^{-D^2}}$. -/
theorem norm_trapezoidalErrTerm_le {ξ a b : ℝ} (hξ : 0 < ξ) (ha : 0 < a)
    (hD : 0 < π / ξ - |b| / 2) :
    ‖trapezoidalErrTerm ξ a b‖ ≤
      (π / a) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * (π / ξ - |b| / 2))) *
        (Real.exp (-(π / ξ - |b| / 2) ^ 2) / (1 - Real.exp (-(π / ξ - |b| / 2) ^ 2))) :=
  (trapezoidalErrTerm_eq_and_norm_le hξ ha hD).2

/-- Spectral convergence rate of the whole-line trapezoidal rule remainder as $\xi \to 0^+$
(`\label{eq::A.8}`, `new.tex:1029`):
$\|E_{\mathrm{err}}(\xi, a, b)\| = \mathcal{O}\bigl(e^{-(\pi / \xi - |b| / 2)^2}\bigr)$. -/
theorem trapezoidalErrTerm_isBigO {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun ξ : ℝ ↦ trapezoidalErrTerm ξ a b) =O[𝓝[>] 0]
      (fun ξ : ℝ ↦ Real.exp (-(π / ξ - |b| / 2) ^ 2)) := by
  rw [isBigO_iff]
  refine ⟨(π / a) * 4 * 2, ?_⟩
  have htop : Tendsto (fun ξ : ℝ ↦ π / ξ) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_mul_atTop_of_pos pi_pos).mpr tendsto_inv_nhdsGT_zero
  have hD_ev : ∀ᶠ ξ : ℝ in 𝓝[>] 0, 1 ≤ π / ξ - |b| / 2 ∧ 0 < ξ := by
    refine ((htop.eventually_ge_atTop (1 + |b| / 2)).and (self_mem_nhdsWithin)).mono ?_
    rintro ξ ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  filter_upwards [hD_ev] with ξ ⟨hD1, hξ⟩
  have hD0 : 0 < π / ξ - |b| / 2 := zero_lt_one.trans_le hD1
  have hbd := norm_trapezoidalErrTerm_le hξ ha hD0
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h4 : 2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * (π / ξ - |b| / 2)) ≤ 4 := by
    have he1 : Real.exp (-a ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have he2 : Real.exp (-a * (π / ξ - |b| / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hdenom : 1 / 2 ≤ 1 - Real.exp (-(π / ξ - |b| / 2) ^ 2) := by
    have hsq : 1 ≤ (π / ξ - |b| / 2) ^ 2 := by nlinarith
    have he : Real.exp (-(π / ξ - |b| / 2) ^ 2) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have he1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by positivity), inv_div, div_one]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hdiv2 : Real.exp (-(π / ξ - |b| / 2) ^ 2) / (1 - Real.exp (-(π / ξ - |b| / 2) ^ 2)) ≤
      2 * Real.exp (-(π / ξ - |b| / 2) ^ 2) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (-(π / ξ - |b| / 2) ^ 2)]
  calc
    ‖trapezoidalErrTerm ξ a b‖
        ≤ (π / a) * (2 * Real.exp (-a ^ 2) + 2 * Real.exp (-a * (π / ξ - |b| / 2))) *
            (Real.exp (-(π / ξ - |b| / 2) ^ 2) /
              (1 - Real.exp (-(π / ξ - |b| / 2) ^ 2))) := hbd
    _ ≤ (π / a) * 4 * (2 * Real.exp (-(π / ξ - |b| / 2) ^ 2)) := by
          have hp : 0 ≤ π / a := by positivity
          gcongr
    _ = π / a * 4 * 2 * Real.exp (-(π / ξ - |b| / 2) ^ 2) := by ring

end Papers.arxiv_2405_06333

end

end
