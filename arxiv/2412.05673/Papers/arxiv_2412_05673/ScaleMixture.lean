module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Chakraborty, Kshitij Khare,
   George Michailidis, "A generalized Bayesian approach for high-dimensional robust regression
   with serially correlated errors and predictors", arXiv:2412.05673 (v1),
   https://arxiv.org/abs/2412.05673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05673.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.InverseGaussian.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.MeasureTheory.Integral.Pi

/-!
# SPH Loss Limits, GIG Scale-Mixture Representation, and Conjugate Identities

Analytical, probabilistic, and linear-algebraic properties of the scaled pseudo-Huber (SPH) loss
and its generalized Inverse-Gaussian (GIG) scale-mixture hierarchy from Sections 1–2.1 and
Supplement Sections S.1–S.2 of `arXiv:2412.05673v1`:

1. **Loss limits**: recovery of $|t|$ as $\alpha \to 0^+$ and $t^2 / 2$ as $\alpha \to \infty$,
   contrasted with unscaled pseudo-Huber collapse to $0$ as $\alpha \to 0^+$.
2. **Proposition 1 (`prop:pseudo-huber-mixture`)**: reciprocal GIG duality, Inverse-Gaussian
   conditional density, marginal SPH density, normalization, and `withDensity` measure identity.
3. **Remark S.1 (`rem:pseudo-Huber`)**: Laplace and standard Gaussian density limits.
4. **Supplement S.2 MCMC identities**: $n$-fold Gaussian–GIG marginalization for $\alpha^2$ and
   rank-one spike-and-slab coordinate marginal likelihood ratio identities.

## Main declarations

* `Papers.arxiv_2412_05673.tendsto_sphLoss_nhdsGT_zero`,
  `Papers.arxiv_2412_05673.tendsto_pseudoHuberLoss_nhdsGT_zero`,
  `Papers.arxiv_2412_05673.tendsto_sphLoss_atTop`
* `Papers.arxiv_2412_05673.gigMeasure_inv_eq`,
  `Papers.arxiv_2412_05673.inv_gig_eq_inverseGaussian`,
  `Papers.arxiv_2412_05673.sph_scale_mixture_marginal_pdf`,
  `Papers.arxiv_2412_05673.integral_sphErrorPDFReal`,
  `Papers.arxiv_2412_05673.sphErrorMeasure_eq_withDensity`,
  `Papers.arxiv_2412_05673.isProbabilityMeasure_sphErrorMeasure`
* `Papers.arxiv_2412_05673.tendsto_sphNormConst_nhdsGT_zero`,
  `Papers.arxiv_2412_05673.tendsto_sphErrorPDFReal_nhdsGT_zero`,
  `Papers.arxiv_2412_05673.tendsto_sphNormConst_atTop`,
  `Papers.arxiv_2412_05673.tendsto_sphErrorPDFReal_atTop`
* `Papers.arxiv_2412_05673.integral_prod_gaussian_gig_eq_alphaSqCondKernel`,
  `Papers.arxiv_2412_05673.spikeSlab_det_ratio`,
  `Papers.arxiv_2412_05673.spikeSlab_quadForm_diff`,
  `Papers.arxiv_2412_05673.spikeSlab_gaussianPDF_ratio`,
  `Papers.arxiv_2412_05673.spikeSlabInclusionProb_mem_Ioo`

## Source correspondence

* `paper_arxiv.tex` (`arXiv:2412.05673v1`): `\label{ph}`, and
  `\label{algo:mcmc-sampler-ss}` (lines 193–270, 789–828, 881–1004).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_05673

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Asymptotic loss limits -/

private lemma mul_sqrt_one_add_div_sq {α : ℝ} (hα : 0 < α) (t : ℝ) :
    α * Real.sqrt (1 + (t / α) ^ 2) = Real.sqrt (α ^ 2 + t ^ 2) := by
  nth_rw 1 [← Real.sqrt_sq hα.le]; rw [← Real.sqrt_mul (sq_nonneg α)]; congr 1; field_simp [hα.ne']

/-- As $\alpha \to 0^+$, `sphLoss α t` converges to the exact $\ell_1$ absolute loss $|t|$. -/
theorem tendsto_sphLoss_nhdsGT_zero (t : ℝ) :
    Tendsto (fun α ↦ sphLoss α t) (𝓝[>] 0) (𝓝 |t|) := by
  have hcont : Continuous fun α : ℝ ↦
      Real.sqrt (α ^ 2 + 1) * (Real.sqrt (α ^ 2 + t ^ 2) - α) := by fun_prop
  have hval : Real.sqrt ((0 : ℝ) ^ 2 + 1) * (Real.sqrt ((0 : ℝ) ^ 2 + t ^ 2) - 0) = |t| := by
    simp [Real.sqrt_sq_eq_abs]
  refine (hval ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [sphLoss_def]; linear_combination Real.sqrt (α ^ 2 + 1) * (mul_sqrt_one_add_div_sq hα t).symm

/-- As $\alpha \to 0^+$, the unscaled `pseudoHuberLoss α t` collapses to `0`. -/
theorem tendsto_pseudoHuberLoss_nhdsGT_zero (t : ℝ) :
    Tendsto (fun α ↦ pseudoHuberLoss α t) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous fun α : ℝ ↦ α * (Real.sqrt (α ^ 2 + t ^ 2) - α) := by fun_prop
  have hval : (0 : ℝ) * (Real.sqrt ((0 : ℝ) ^ 2 + t ^ 2) - 0) = 0 := by simp
  refine (hval ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [pseudoHuberLoss_def]; linear_combination α * (mul_sqrt_one_add_div_sq hα t).symm

private lemma sqrt_one_add_sq_sub_one_eq (x : ℝ) :
    Real.sqrt (1 + x ^ 2) - 1 = x ^ 2 / (Real.sqrt (1 + x ^ 2) + 1) := by
  rw [eq_div_iff (by positivity : Real.sqrt (1 + x ^ 2) + 1 ≠ 0)]
  calc (Real.sqrt (1 + x ^ 2) - 1) * (Real.sqrt (1 + x ^ 2) + 1)
      = Real.sqrt (1 + x ^ 2) ^ 2 - 1 := by ring
    _ = x ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring

/-- As $\alpha \to \infty$, `pseudoHuberLoss α t` converges to the quadratic loss $t^2 / 2$. -/
theorem tendsto_pseudoHuberLoss_atTop (t : ℝ) :
    Tendsto (fun α ↦ pseudoHuberLoss α t) atTop (𝓝 (t ^ 2 / 2)) := by
  let g : ℝ → ℝ := fun u ↦ t ^ 2 / (Real.sqrt (1 + (t * u) ^ 2) + 1)
  have hg_cont : ContinuousAt g 0 :=
    ContinuousAt.div continuousAt_const (by fun_prop) (by positivity)
  have hg0 : g 0 = t ^ 2 / 2 := by dsimp only [g]; norm_num
  refine (hg0 ▸ hg_cont.tendsto.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  dsimp only [Function.comp_apply, g]
  rw [pseudoHuberLoss_def, sqrt_one_add_sq_sub_one_eq, div_eq_mul_inv t α]
  field_simp [hα.ne', (by positivity : Real.sqrt (1 + (t * α⁻¹) ^ 2) + 1 ≠ 0)]

/-- As $\alpha \to \infty$, `sphLoss α t` converges to the exact quadratic loss $t^2 / 2$. -/
theorem tendsto_sphLoss_atTop (t : ℝ) :
    Tendsto (fun α ↦ sphLoss α t) atTop (𝓝 (t ^ 2 / 2)) := by
  let g : ℝ → ℝ := fun u ↦ Real.sqrt (1 + u ^ 2) * t ^ 2 / (Real.sqrt (1 + (t * u) ^ 2) + 1)
  have hg_cont : ContinuousAt g 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  have hg0 : g 0 = t ^ 2 / 2 := by dsimp only [g]; norm_num
  refine (hg0 ▸ hg_cont.tendsto.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  have hsqrt : Real.sqrt (α ^ 2 + 1) = α * Real.sqrt (1 + α⁻¹ ^ 2) := by
    rw [show α ^ 2 + 1 = α ^ 2 * (1 + α⁻¹ ^ 2) by field_simp [hα.ne'],
      Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  dsimp only [Function.comp_apply, g]
  rw [sphLoss_def, hsqrt, sqrt_one_add_sq_sub_one_eq, div_eq_mul_inv t α]
  field_simp [hα.ne', (by positivity : Real.sqrt (1 + (t * α⁻¹) ^ 2) + 1 ≠ 0)]

/-! ### 2. Proposition 1: GIG scale-mixture representation -/

/-- Reciprocal GIG duality: if $\lambda \sim \mathrm{GIG}(1, 1 + \alpha^2, \alpha^2)$, then
$\lambda^{-1} \sim \mathrm{GIG}(-1, \alpha^2, 1 + \alpha^2)$. -/
theorem gigMeasure_inv_eq (α : ℝ) :
    (ProbabilityTheory.gigMeasure 1 (1 + α ^ 2) (α ^ 2)).map Inv.inv =
      ProbabilityTheory.gigMeasure (-1) (α ^ 2) (1 + α ^ 2) :=
  ProbabilityTheory.map_inv_gigMeasure 1 (1 + α ^ 2) (α ^ 2)

private lemma gigNormConst_one_half_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.gigNormConst (1 / 2) a b =
      Real.sqrt (2 * Real.pi / a) * Real.exp (-Real.sqrt (a * b)) := by
  have hab : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  rw [ProbabilityTheory.gigNormConst_def, Real.besselK_one_half hab,
    show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
  have hpref : 2 * (b / a) ^ (1 / 4 : ℝ) * Real.sqrt (Real.pi / (2 * Real.sqrt (a * b))) =
      Real.sqrt (2 * Real.pi / a) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    have hrpow : ((b / a) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (b / a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hb ha).le,
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hsq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
    calc (2 * (b / a) ^ (1 / 4 : ℝ) * Real.sqrt (Real.pi / (2 * Real.sqrt (a * b)))) ^ 2
        = 4 * (Real.sqrt b / Real.sqrt a) * (Real.pi / (2 * (Real.sqrt a * Real.sqrt b))) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hrpow, Real.sqrt_div hb.le,
              Real.sqrt_mul ha.le]; ring
      _ = 2 * Real.pi / a := by
            field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hb).ne', ha.ne']
            rw [hsq]; ring
      _ = (Real.sqrt (2 * Real.pi / a)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  linear_combination Real.exp (-Real.sqrt (a * b)) * hpref

private lemma gigPDFReal_neg_one_half_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    ProbabilityTheory.gigPDFReal (-1 / 2) a b x =
      TauCeti.Probability.inverseGaussianPDFReal (Real.sqrt b / Real.sqrt a) b x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [ProbabilityTheory.gigPDFReal_of_nonpos (-1 / 2) a b hx,
      TauCeti.Probability.inverseGaussianPDFReal_of_nonpos hx]
  · have hμ : 0 < Real.sqrt b / Real.sqrt a :=
      div_pos (Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr ha)
    rw [ProbabilityTheory.gigPDFReal_of_pos (-1 / 2) ha hb hx,
      TauCeti.Probability.inverseGaussianPDFReal_of_pos hμ hb hx]
    have hnorm : ProbabilityTheory.gigNormConst (-1 / 2) a b =
        Real.sqrt (2 * Real.pi / b) * Real.exp (-Real.sqrt (b * a)) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
        ProbabilityTheory.gigNormConst_neg_swap hb ha, gigNormConst_one_half_eq hb ha]
    have hpref : x ^ (-1 / 2 - 1 : ℝ) / Real.sqrt (2 * Real.pi / b) =
        Real.sqrt (b / (2 * Real.pi * x ^ 3)) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      have hxpow : (x ^ (-1 / 2 - 1 : ℝ)) ^ 2 = (x ^ 3)⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le,
          show (-1 / 2 - 1 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hx.le, Real.rpow_natCast]
      rw [div_pow, hxpow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hb.ne', Real.pi_pos.ne', hx.ne']
    have hexp : Real.exp (-(a * x + b / x) / 2) / Real.exp (-Real.sqrt (b * a)) =
        Real.exp (-(b * (x - Real.sqrt b / Real.sqrt a) ^ 2) /
          (2 * (Real.sqrt b / Real.sqrt a) ^ 2 * x)) := by
      rw [← Real.exp_sub]; congr 1
      have hμ_sq : (Real.sqrt b / Real.sqrt a) ^ 2 = b / a := by
        rw [div_pow, Real.sq_sqrt hb.le, Real.sq_sqrt ha.le]
      have hab_sqrt : Real.sqrt (b * a) = a * (Real.sqrt b / Real.sqrt a) := by
        nth_rw 2 [← Real.sq_sqrt ha.le]
        rw [Real.sqrt_mul hb.le]; field_simp [(Real.sqrt_pos.mpr ha).ne']
      rw [hab_sqrt, show (x - Real.sqrt b / Real.sqrt a) ^ 2 =
        x ^ 2 - 2 * x * (Real.sqrt b / Real.sqrt a) + (Real.sqrt b / Real.sqrt a) ^ 2 by ring,
        hμ_sq]
      field_simp [ha.ne', hb.ne', hx.ne']; ring
    rw [hnorm, ← div_mul_div_comm, hpref, hexp]

/-- Conditional reciprocal $\mathrm{GIG}(-1/2, \alpha^2 + \varepsilon^2, 1 + \alpha^2)$ density of
$\kappa = \lambda^{-1}$ given $\varepsilon$ equals the Inverse-Gaussian density with mean
$\sqrt{1 + \alpha^2} / \sqrt{\alpha^2 + \varepsilon^2}$ and shape $1 + \alpha^2$. -/
theorem inv_gig_eq_inverseGaussian {α : ℝ} (hα : 0 < α) (ε x : ℝ) :
    ProbabilityTheory.gigPDFReal (-1 / 2) (α ^ 2 + ε ^ 2) (1 + α ^ 2) x =
      TauCeti.Probability.inverseGaussianPDFReal
        (Real.sqrt (1 + α ^ 2) / Real.sqrt (α ^ 2 + ε ^ 2)) (1 + α ^ 2) x :=
  gigPDFReal_neg_one_half_eq (by positivity) (by positivity) x

private lemma gaussian_mul_gig_eq_sphJointNormConst_mul_gigKernel {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (ε : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 lam.toNNReal ε *
        ProbabilityTheory.gigPDFReal 1 (1 + α ^ 2) (α ^ 2) lam =
      sphJointNormConst α *
        ProbabilityTheory.gigKernel (1 / 2) (1 + α ^ 2) (α ^ 2 + ε ^ 2) lam := by
  have ha : 0 < 1 + α ^ 2 := by positivity
  have hb : 0 < α ^ 2 := sq_pos_of_pos hα
  rw [ProbabilityTheory.gaussianPDFReal_def, Real.coe_toNNReal lam hlam.le,
    ProbabilityTheory.gigPDFReal_of_pos 1 ha hb hlam,
    ProbabilityTheory.gigKernel_of_pos (1 / 2) (1 + α ^ 2) (α ^ 2 + ε ^ 2) hlam,
    ProbabilityTheory.gigNormConst_def, sphJointNormConst_def]
  dsimp only
  have hnorm_arg : Real.sqrt ((1 + α ^ 2) * α ^ 2) = α * Real.sqrt (1 + α ^ 2) := by
    rw [mul_comm (1 + α ^ 2) (α ^ 2), Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  have hnorm_pow : (α ^ 2 / (1 + α ^ 2)) ^ ((1 : ℝ) / 2) = α / Real.sqrt (1 + α ^ 2) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg α), Real.sqrt_sq hα.le]
  have hlam_pow : (Real.sqrt (2 * Real.pi * lam))⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ * lam ^ (1 / 2 - 1 : ℝ) := by
    rw [Real.sqrt_mul (by positivity), mul_inv, show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow]
  have hexp : Real.exp (-(ε - 0) ^ 2 / (2 * lam)) *
      Real.exp (-((1 + α ^ 2) * lam + α ^ 2 / lam) / 2) =
      Real.exp (-((1 + α ^ 2) * lam + (α ^ 2 + ε ^ 2) / lam) / 2) := by
    rw [← Real.exp_add]; congr 1; field_simp [hlam.ne']; ring
  rw [hnorm_arg, hnorm_pow, hlam_pow, show lam ^ (1 - 1 : ℝ) = 1 by norm_num, one_mul]
  have hpos_bessel : Real.besselK 1 (α * Real.sqrt (1 + α ^ 2)) ≠ 0 :=
    (Real.besselK_pos 1 (by positivity)).ne'
  have hpref : (Real.sqrt (2 * Real.pi))⁻¹ /
      (2 * (α / Real.sqrt (1 + α ^ 2)) * Real.besselK 1 (α * Real.sqrt (1 + α ^ 2))) =
      Real.sqrt (1 + α ^ 2) /
        (2 * Real.sqrt (2 * Real.pi) * α * Real.besselK 1 (α * Real.sqrt (1 + α ^ 2))) := by
    field_simp [hα.ne', hpos_bessel, (Real.sqrt_pos.mpr ha).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  rw [← hpref, ← hexp]; ring

/-- **Proposition 1 (`prop:pseudo-huber-mixture`)**: integrating the joint Gaussian–GIG hierarchy
$\varepsilon \mid \lambda \sim \mathcal{N}(0, \lambda)$,
$\lambda \sim \mathrm{GIG}(1, 1 + \alpha^2, \alpha^2)$ over $\lambda \in (0, \infty)$ yields
`sphErrorPDFReal α ε`. -/
theorem sph_scale_mixture_marginal_pdf {α : ℝ} (hα : 0 < α) (ε : ℝ) :
    ∫ lam in Ioi (0 : ℝ),
      ProbabilityTheory.gaussianPDFReal 0 lam.toNNReal ε *
        ProbabilityTheory.gigPDFReal 1 (1 + α ^ 2) (α ^ 2) lam = sphErrorPDFReal α ε := by
  have ha : 0 < 1 + α ^ 2 := by positivity
  have hb : 0 < α ^ 2 + ε ^ 2 := by positivity
  have hcongr : ∫ lam in Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 lam.toNNReal ε *
        ProbabilityTheory.gigPDFReal 1 (1 + α ^ 2) (α ^ 2) lam =
      sphJointNormConst α * ∫ lam in Ioi (0 : ℝ),
        ProbabilityTheory.gigKernel (1 / 2) (1 + α ^ 2) (α ^ 2 + ε ^ 2) lam := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦
      gaussian_mul_gig_eq_sphJointNormConst_mul_gigKernel hα hlam ε
  rw [hcongr, ProbabilityTheory.integral_gigKernel_Ioi (1 / 2) ha hb,
    gigNormConst_one_half_eq ha hb, sphErrorPDFReal_of_pos hα, sphJointNormConst_def,
    sphNormConst_def, sphLoss_def]
  have hsqrt_prod : Real.sqrt ((1 + α ^ 2) * (α ^ 2 + ε ^ 2)) =
      α * Real.sqrt (1 + α ^ 2) +
        α * Real.sqrt (α ^ 2 + 1) * (Real.sqrt (1 + (ε / α) ^ 2) - 1) := by
    rw [Real.sqrt_mul ha.le, ← mul_sqrt_one_add_div_sq hα ε, add_comm (α ^ 2) 1]; ring
  have hpos_bessel : Real.besselK 1 (α * Real.sqrt (1 + α ^ 2)) ≠ 0 :=
    (Real.besselK_pos 1 (by positivity)).ne'
  rw [hsqrt_prod, show -(α * Real.sqrt (1 + α ^ 2) +
      α * Real.sqrt (α ^ 2 + 1) * (Real.sqrt (1 + (ε / α) ^ 2) - 1)) =
      (-α * Real.sqrt (1 + α ^ 2)) +
        -(α * Real.sqrt (α ^ 2 + 1) * (Real.sqrt (1 + (ε / α) ^ 2) - 1)) by ring,
    Real.exp_add, Real.sqrt_div (by positivity)]
  field_simp [hα.ne', hpos_bessel, (Real.sqrt_pos.mpr ha).ne',
    (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

/-- `sphNormConst α` is strictly positive for `0 < α`. -/
theorem sphNormConst_pos {α : ℝ} (hα : 0 < α) : 0 < sphNormConst α := by
  rw [sphNormConst_def]
  have hbessel : 0 < Real.besselK 1 (α * Real.sqrt (1 + α ^ 2)) :=
    Real.besselK_pos 1 (by positivity)
  positivity

/-- `sphErrorPDFReal α ε` is strictly positive for `0 < α`. -/
theorem sphErrorPDFReal_pos {α : ℝ} (hα : 0 < α) (ε : ℝ) : 0 < sphErrorPDFReal α ε := by
  rw [sphErrorPDFReal_of_pos hα]; exact mul_pos (sphNormConst_pos hα) (Real.exp_pos _)

/-- `sphErrorPDFReal α ε` is nonnegative for all `α, ε : ℝ`. -/
theorem sphErrorPDFReal_nonneg (α ε : ℝ) : 0 ≤ sphErrorPDFReal α ε := by
  rcases le_or_gt α 0 with hα | hα
  · rw [sphErrorPDFReal_of_nonpos hα]
  · exact (sphErrorPDFReal_pos hα ε).le

private lemma measurable_sphErrorPDFReal (α : ℝ) : Measurable (sphErrorPDFReal α) := by
  rcases le_or_gt α 0 with hα | hα
  · rw [show sphErrorPDFReal α = fun _ ↦ 0 from funext (sphErrorPDFReal_of_nonpos hα)]
    exact measurable_const
  · rw [show sphErrorPDFReal α = fun ε ↦ sphNormConst α * Real.exp (-sphLoss α ε) from
      funext (sphErrorPDFReal_of_pos hα)]
    simp_rw [sphLoss_def]; fun_prop

/-- For `0 < α`, `sphErrorMeasure α` has Lebesgue density `sphErrorPDFReal α`. -/
theorem sphErrorMeasure_eq_withDensity {α : ℝ} (hα : 0 < α) :
    sphErrorMeasure α =
      MeasureTheory.volume.withDensity (fun ε ↦ ENNReal.ofReal (sphErrorPDFReal α ε)) := by
  rw [sphErrorMeasure_of_pos hα]; ext s hs
  have hmeas_kern : Measurable fun lam : ℝ ↦ ProbabilityTheory.gaussianReal 0 lam.toNNReal :=
    ProbabilityTheory.measurable_gaussianReal.comp
      (measurable_const.prodMk measurable_real_toNNReal)
  have hmeas_eval : Measurable fun lam : ℝ ↦ ProbabilityTheory.gaussianReal 0 lam.toNNReal s :=
    (Measure.measurable_coe hs).comp hmeas_kern
  rw [Measure.bind_apply hs hmeas_kern.aemeasurable,
    ProbabilityTheory.gigMeasure_eq_withDensity_restrict_Ioi,
    lintegral_withDensity_eq_lintegral_mul₀
      (ProbabilityTheory.measurable_gigPDF 1 (1 + α ^ 2) (α ^ 2)).aemeasurable
      hmeas_eval.aemeasurable, withDensity_apply _ hs]
  dsimp only [Pi.mul_apply]
  have hinner : ∀ lam ∈ Ioi (0 : ℝ),
      ProbabilityTheory.gigPDF 1 (1 + α ^ 2) (α ^ 2) lam *
        ProbabilityTheory.gaussianReal 0 lam.toNNReal s =
      ∫⁻ ε in s, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 lam.toNNReal ε *
        ProbabilityTheory.gigPDFReal 1 (1 + α ^ 2) (α ^ 2) lam) := fun lam hlam ↦ by
    rw [ProbabilityTheory.gaussianReal_apply 0 (Real.toNNReal_pos.mpr hlam).ne' s,
      ← lintegral_const_mul _ (ProbabilityTheory.measurable_gaussianPDF 0 lam.toNNReal)]
    refine setLIntegral_congr_fun hs fun ε _ ↦ ?_
    rw [ProbabilityTheory.gigPDF_eq_ofReal, ProbabilityTheory.gaussianPDF_def,
      ← ENNReal.ofReal_mul (ProbabilityTheory.gigPDFReal_nonneg _ _ _ _), mul_comm]
  have hmeas_joint : Measurable (Function.uncurry fun lam ε : ℝ ↦
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 lam.toNNReal ε *
        ProbabilityTheory.gigPDFReal 1 (1 + α ^ 2) (α ^ 2) lam)) :=
    Measurable.ennreal_ofReal <| Measurable.mul
      (ProbabilityTheory.measurable_uncurry_gaussianPDFReal.comp
        (measurable_const.prodMk ((measurable_real_toNNReal.comp measurable_fst).prodMk
          measurable_snd)))
      ((ProbabilityTheory.measurable_gigPDFReal 1 (1 + α ^ 2) (α ^ 2)).comp measurable_fst)
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    lintegral_lintegral_swap hmeas_joint.aemeasurable]
  refine setLIntegral_congr_fun hs fun ε _ ↦ ?_
  have hint : IntegrableOn (fun lam : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 lam.toNNReal ε *
        ProbabilityTheory.gigPDFReal 1 (1 + α ^ 2) (α ^ 2) lam) (Ioi 0) :=
    IntegrableOn.congr_fun ((ProbabilityTheory.integrableOn_gigKernel_Ioi (1 / 2)
      (by positivity : 0 < 1 + α ^ 2) (by positivity : 0 < α ^ 2 + ε ^ 2)).const_mul
      (sphJointNormConst α))
      (fun lam hlam ↦ (gaussian_mul_gig_eq_sphJointNormConst_mul_gigKernel hα hlam ε).symm)
      measurableSet_Ioi
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun lam : ℝ ↦
      ProbabilityTheory.gaussianPDFReal 0 lam.toNNReal ε *
        ProbabilityTheory.gigPDFReal 1 (1 + α ^ 2) (α ^ 2) lam :=
    ae_of_all _ fun lam ↦ mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      (ProbabilityTheory.gigPDFReal_nonneg _ _ _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, sph_scale_mixture_marginal_pdf hα ε]

/-- For `0 < α`, `sphErrorMeasure α` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_sphErrorMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (sphErrorMeasure α) := by
  have : IsProbabilityMeasure (ProbabilityTheory.gigMeasure 1 (1 + α ^ 2) (α ^ 2)) :=
    ProbabilityTheory.isProbabilityMeasure_gigMeasure 1 (by positivity) (by positivity)
  have hmeas_kern : Measurable fun lam : ℝ ↦ ProbabilityTheory.gaussianReal 0 lam.toNNReal :=
    ProbabilityTheory.measurable_gaussianReal.comp
      (measurable_const.prodMk measurable_real_toNNReal)
  refine ⟨?_⟩
  rw [sphErrorMeasure_of_pos hα, Measure.bind_apply MeasurableSet.univ hmeas_kern.aemeasurable]
  simp

/-- For `0 < α`, `sphErrorPDFReal α` integrates to `1` over `ℝ`. -/
theorem integral_sphErrorPDFReal {α : ℝ} (hα : 0 < α) : ∫ ε : ℝ, sphErrorPDFReal α ε = 1 := by
  have := isProbabilityMeasure_sphErrorMeasure hα
  have hlint : ∫⁻ ε : ℝ, ENNReal.ofReal (sphErrorPDFReal α ε) = 1 := by
    have huniv := measure_univ (μ := sphErrorMeasure α)
    rwa [sphErrorMeasure_eq_withDensity hα, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at huniv
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (sphErrorPDFReal_nonneg α))
    (measurable_sphErrorPDFReal α).aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-! ### 3. Remark S.1: Laplace and Gaussian density limits -/

/-- As $\alpha \to 0^+$, `sphNormConst α` converges to `1 / 2`. -/
theorem tendsto_sphNormConst_nhdsGT_zero : Tendsto sphNormConst (𝓝[>] 0) (𝓝 (1 / 2)) := by
  let g : ℝ → ℝ := fun α ↦ α * Real.sqrt (1 + α ^ 2)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa [g] using (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hg_tendsto : Tendsto g (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g hg_lim
      (eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ mem_Ioi.mpr (by dsimp [g]; positivity))
  have hbessel : Tendsto (fun x : ℝ ↦ x * Real.besselK 1 x) (𝓝[>] 0) (𝓝 1) := by
    have h1 := Real.tendsto_rpow_mul_besselK_nhdsGT_zero one_pos
    rw [show (1 : ℝ) - 1 = 0 by ring, Real.rpow_zero, Real.Gamma_one, mul_one] at h1
    exact h1.congr' (eventually_nhdsWithin_of_forall fun x _ ↦ by rw [Real.rpow_one])
  have hnum : Tendsto (fun α : ℝ ↦ Real.exp (-α * Real.sqrt (1 + α ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous fun α : ℝ ↦ Real.exp (-α * Real.sqrt (1 + α ^ 2)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpref : Tendsto (fun α : ℝ ↦ 2 / Real.sqrt (1 + α ^ 2)) (𝓝[>] 0) (𝓝 2) := by
    have hcont : Continuous fun α : ℝ ↦ 2 / Real.sqrt (1 + α ^ 2) :=
      continuous_const.div (by fun_prop) (fun _ ↦ by positivity)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun α : ℝ ↦ (2 / Real.sqrt (1 + α ^ 2)) * (g α * Real.besselK 1 (g α)))
      (𝓝[>] 0) (𝓝 2) := by simpa using hpref.mul (hbessel.comp hg_tendsto)
  have hquot : Tendsto (fun α : ℝ ↦ Real.exp (-α * Real.sqrt (1 + α ^ 2)) /
      ((2 / Real.sqrt (1 + α ^ 2)) * (g α * Real.besselK 1 (g α)))) (𝓝[>] 0) (𝓝 (1 / 2)) :=
    hnum.div hden two_ne_zero
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [sphNormConst_def]; dsimp only [g]
  have hsqrt : Real.sqrt (1 + α ^ 2) ≠ 0 := by positivity
  congr 1; field_simp [hsqrt]

/-- **Remark S.1 (`rem:pseudo-Huber`, $\alpha \to 0^+$)**: `sphErrorPDFReal α ε` converges to the
standard Laplace density `TauCeti.Probability.laplacePDFReal 0 1 ε` as $\alpha \to 0^+$. -/
theorem tendsto_sphErrorPDFReal_nhdsGT_zero (ε : ℝ) :
    Tendsto (fun α ↦ sphErrorPDFReal α ε) (𝓝[>] 0)
      (𝓝 (TauCeti.Probability.laplacePDFReal 0 1 ε)) := by
  have hexp : Tendsto (fun α ↦ Real.exp (-sphLoss α ε)) (𝓝[>] 0) (𝓝 (Real.exp (-|ε|))) :=
    (Real.continuous_exp.tendsto (-|ε|)).comp (tendsto_sphLoss_nhdsGT_zero ε).neg
  have hlap : (1 / 2 : ℝ) * Real.exp (-|ε|) = TauCeti.Probability.laplacePDFReal 0 1 ε := by
    rw [TauCeti.Probability.laplacePDFReal_of_pos one_pos]; ring_nf
  refine (hlap ▸ tendsto_sphNormConst_nhdsGT_zero.mul hexp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [sphErrorPDFReal_of_pos hα]

/-- As $\alpha \to \infty$, `sphNormConst α` converges to $1 / \sqrt{2\pi}$. -/
theorem tendsto_sphNormConst_atTop :
    Tendsto sphNormConst atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
  let g : ℝ → ℝ := fun α ↦ α * Real.sqrt (1 + α ^ 2)
  have hg_atTop : Tendsto g atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
    dsimp only [g, id_eq]
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + α ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    nlinarith
  have hbessel : Tendsto (fun α : ℝ ↦ Real.sqrt (2 * g α / Real.pi) * Real.exp (g α) *
      Real.besselK 1 (g α)) atTop (𝓝 1) :=
    (Real.tendsto_sqrt_mul_exp_mul_besselK 1).comp hg_atTop
  let h : ℝ → ℝ := fun u ↦ 2 / Real.sqrt (2 * Real.sqrt (1 + u ^ 2) / Real.pi)
  have hh_cont : ContinuousAt h 0 := by
    dsimp only [h]; refine ContinuousAt.div continuousAt_const ?_ (by positivity)
    exact Real.continuous_sqrt.continuousAt.comp
      (ContinuousAt.div (continuousAt_const.mul (by fun_prop)) continuousAt_const Real.pi_ne_zero)
  have hh0 : h 0 = Real.sqrt (2 * Real.pi) := by
    dsimp only [h]; rw [show (1 + (0 : ℝ) ^ 2 : ℝ) = 1 by norm_num, Real.sqrt_one, mul_one]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_ne_zero]
  have hh_lim : Tendsto (fun α : ℝ ↦ h α⁻¹) atTop (𝓝 (Real.sqrt (2 * Real.pi))) :=
    hh0 ▸ hh_cont.tendsto.comp tendsto_inv_atTop_zero
  have hden : Tendsto (fun α : ℝ ↦ h α⁻¹ *
      (Real.sqrt (2 * g α / Real.pi) * Real.exp (g α) * Real.besselK 1 (g α)))
      atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by simpa only [mul_one] using hh_lim.mul hbessel
  have hquot : Tendsto (fun α : ℝ ↦ 1 / (h α⁻¹ *
      (Real.sqrt (2 * g α / Real.pi) * Real.exp (g α) * Real.besselK 1 (g α))))
      atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := tendsto_const_nhds.div hden (by positivity)
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  rw [sphNormConst_def]; dsimp only [h, g]
  have hsqrt_inv : Real.sqrt (1 + α ^ 2) = α * Real.sqrt (1 + α⁻¹ ^ 2) := by
    rw [show 1 + α ^ 2 = α ^ 2 * (1 + α⁻¹ ^ 2) by field_simp [hα.ne']; ring,
      Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  have hg_sqrt : Real.sqrt (2 * (α * Real.sqrt (1 + α ^ 2)) / Real.pi) =
      α * Real.sqrt (2 * Real.sqrt (1 + α⁻¹ ^ 2) / Real.pi) := by
    rw [hsqrt_inv, show 2 * (α * (α * Real.sqrt (1 + α⁻¹ ^ 2))) / Real.pi =
      α ^ 2 * (2 * Real.sqrt (1 + α⁻¹ ^ 2) / Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  have hpos_sub : Real.sqrt (2 * Real.sqrt (1 + α⁻¹ ^ 2) / Real.pi) ≠ 0 := by positivity
  have hpos_exp : Real.exp (α * Real.sqrt (1 + α ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  have hpos_bessel : Real.besselK 1 (α * Real.sqrt (1 + α ^ 2)) ≠ 0 :=
    (Real.besselK_pos 1 (by positivity)).ne'
  rw [hg_sqrt, show -α * Real.sqrt (1 + α ^ 2) = -(α * Real.sqrt (1 + α ^ 2)) by ring,
    Real.exp_neg]
  field_simp [hα.ne', hpos_sub, hpos_exp, hpos_bessel]

/-- **Remark S.1 (`rem:pseudo-Huber`, $\alpha \to \infty$)**: `sphErrorPDFReal α ε` converges to
the standard Gaussian density `ProbabilityTheory.gaussianPDFReal 0 1 ε` as $\alpha \to \infty$. -/
theorem tendsto_sphErrorPDFReal_atTop (ε : ℝ) :
    Tendsto (fun α ↦ sphErrorPDFReal α ε) atTop (𝓝 (ProbabilityTheory.gaussianPDFReal 0 1 ε)) := by
  have hexp : Tendsto (fun α ↦ Real.exp (-sphLoss α ε)) atTop (𝓝 (Real.exp (-(ε ^ 2 / 2)))) :=
    (Real.continuous_exp.tendsto (-(ε ^ 2 / 2))).comp (tendsto_sphLoss_atTop ε).neg
  have hgauss : (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(ε ^ 2 / 2)) =
      ProbabilityTheory.gaussianPDFReal 0 1 ε := by
    rw [ProbabilityTheory.gaussianPDFReal_def]; simp [one_div, neg_div]
  refine (hgauss ▸ tendsto_sphNormConst_atTop.mul hexp).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  rw [sphErrorPDFReal_of_pos hα]

/-! ### 4. Supplement S.2: Conjugate conditionals and Sherman–Morrison identities -/

private lemma integral_single_gaussian_gig_scaled {α_sq σ : ℝ} (hα : 0 < α_sq) (hσ : 0 < σ)
    (r : ℝ) :
    ∫ lam : ℝ, ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2 * lam).toNNReal r *
        ProbabilityTheory.gigPDFReal 1 (1 + α_sq) α_sq lam =
      (2 * σ)⁻¹ * (1 / (Real.sqrt α_sq * Real.besselK 1 (Real.sqrt (α_sq * (1 + α_sq))))) *
        Real.exp (-Real.sqrt (1 + α_sq) * Real.sqrt (α_sq + (r / σ) ^ 2)) := by
  set α := Real.sqrt α_sq
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hα
  have hα_sq : α ^ 2 = α_sq := Real.sq_sqrt hα.le
  have hsplit : ∫ lam : ℝ, ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2 * lam).toNNReal r *
        ProbabilityTheory.gigPDFReal 1 (1 + α_sq) α_sq lam =
      ∫ lam in Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2 * lam).toNNReal r *
        ProbabilityTheory.gigPDFReal 1 (1 + α_sq) α_sq lam := by
    rw [← integral_indicator measurableSet_Ioi]; refine integral_congr_ae (ae_of_all _ fun lam ↦ ?_)
    rcases le_or_gt lam 0 with hlam | hlam
    · rw [Set.indicator_of_notMem (not_lt.mpr hlam)]; dsimp only
      rw [ProbabilityTheory.gigPDFReal_of_nonpos _ _ _ hlam, mul_zero]
    · rw [Set.indicator_of_mem hlam]
  have hscale : ∀ lam ∈ Ioi (0 : ℝ),
      ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2 * lam).toNNReal r *
        ProbabilityTheory.gigPDFReal 1 (1 + α_sq) α_sq lam =
      σ⁻¹ * (ProbabilityTheory.gaussianPDFReal 0 lam.toNNReal (r / σ) *
        ProbabilityTheory.gigPDFReal 1 (1 + α ^ 2) (α ^ 2) lam) := fun lam (hlam : 0 < lam) ↦ by
    rw [hα_sq, ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def,
      Real.coe_toNNReal (σ ^ 2 * lam) (by positivity), Real.coe_toNNReal lam hlam.le]
    dsimp only
    rw [show 2 * Real.pi * (σ ^ 2 * lam) = σ ^ 2 * (2 * Real.pi * lam) by ring,
      Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le, mul_inv, sub_zero, sub_zero]
    have hexp : Real.exp (-r ^ 2 / (2 * (σ ^ 2 * lam))) =
        Real.exp (-(r / σ) ^ 2 / (2 * lam)) := by congr 1; field_simp [hσ.ne', hlam.ne']
    rw [hexp]; ring
  rw [hsplit, setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul,
    sph_scale_mixture_marginal_pdf hα_pos (r / σ), sphErrorPDFReal_of_pos hα_pos,
    sphNormConst_def, sphLoss_def, hα_sq]
  have hbessel_arg : α * Real.sqrt (1 + α_sq) = Real.sqrt (α_sq * (1 + α_sq)) := by
    rw [Real.sqrt_mul hα.le]
  have hloss_arg : -α * Real.sqrt (1 + α_sq) +
      -(α * Real.sqrt (α_sq + 1) * (Real.sqrt (1 + (r / σ / α) ^ 2) - 1)) =
      -Real.sqrt (1 + α_sq) * Real.sqrt (α_sq + (r / σ) ^ 2) := by
    have hmul := mul_sqrt_one_add_div_sq hα_pos (r / σ)
    rw [hα_sq] at hmul; rw [add_comm α_sq 1]; linear_combination -Real.sqrt (1 + α_sq) * hmul
  have hbessel_ne : Real.besselK 1 (Real.sqrt (α_sq * (1 + α_sq))) ≠ 0 :=
    (Real.besselK_pos 1 (by positivity)).ne'
  rw [hbessel_arg]
  calc σ⁻¹ * (Real.exp (-α * Real.sqrt (1 + α_sq)) /
        (2 * α * Real.besselK 1 (Real.sqrt (α_sq * (1 + α_sq)))) *
        Real.exp (-(α * Real.sqrt (α_sq + 1) * (Real.sqrt (1 + (r / σ / α) ^ 2) - 1))))
      = (2 * σ)⁻¹ * (1 / (α * Real.besselK 1 (Real.sqrt (α_sq * (1 + α_sq))))) *
          (Real.exp (-α * Real.sqrt (1 + α_sq)) *
            Real.exp (-(α * Real.sqrt (α_sq + 1) * (Real.sqrt (1 + (r / σ / α) ^ 2) - 1)))) := by
        field_simp [hσ.ne', hα_pos.ne', hbessel_ne]
    _ = (2 * σ)⁻¹ * (1 / (Real.sqrt α_sq * Real.besselK 1 (Real.sqrt (α_sq * (1 + α_sq))))) *
          Real.exp (-Real.sqrt (1 + α_sq) * Real.sqrt (α_sq + (r / σ) ^ 2)) := by
        rw [← Real.exp_add, hloss_arg]

/-- `alphaSqCondKernel α_sq scaledResid` is strictly positive whenever `0 < α_sq`. -/
theorem alphaSqCondKernel_pos {n : ℕ} {α_sq : ℝ} (hα : 0 < α_sq) (scaledResid : Fin n → ℝ) :
    0 < alphaSqCondKernel α_sq scaledResid := by
  rw [alphaSqCondKernel_def, ite_eq_left hα]
  have hbessel : 0 < Real.besselK 1 (Real.sqrt (α_sq * (1 + α_sq))) :=
    Real.besselK_pos 1 (by positivity)
  positivity

/-- **Supplement S.2**: integrating out the $n$ independent
latent scales $\lambda_1, \dots, \lambda_n$ from the joint Gaussian–GIG likelihood recovers
`alphaSqCondKernel α_sq (fun i ↦ resid i / σ)` up to the $\alpha^2$-free factor $(2\sigma)^{-n}$. -/
theorem integral_prod_gaussian_gig_eq_alphaSqCondKernel {n : ℕ} {α_sq σ : ℝ}
    (hα : 0 < α_sq) (hσ : 0 < σ) (resid : Fin n → ℝ) :
    (∫ lam : Fin n → ℝ, ∏ i : Fin n,
      (ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2 * lam i).toNNReal (resid i) *
        ProbabilityTheory.gigPDFReal 1 (1 + α_sq) α_sq (lam i))) =
      (2 * σ)⁻¹ ^ n * alphaSqCondKernel α_sq (fun i ↦ resid i / σ) := by
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun i x ↦ ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2 * x).toNNReal (resid i) *
      ProbabilityTheory.gigPDFReal 1 (1 + α_sq) α_sq x)]
  simp_rw [integral_single_gaussian_gig_scaled hα hσ]
  rw [alphaSqCondKernel_def, ite_eq_left hα, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    ← Finset.mul_sum, mul_assoc]

private lemma smul_diagonal_isUnit_and_inv {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    0 < (σ_sq • Matrix.diagonal lam).det ∧ IsUnit (σ_sq • Matrix.diagonal lam) ∧
      (σ_sq • Matrix.diagonal lam)⁻¹ = Matrix.diagonal (fun i ↦ (σ_sq * lam i)⁻¹) := by
  have hdiag : σ_sq • Matrix.diagonal lam = Matrix.diagonal (fun i ↦ σ_sq * lam i) := by
    ext i k; simp [Matrix.diagonal_apply]
  have hdet : 0 < (σ_sq • Matrix.diagonal lam).det := by
    rw [hdiag, Matrix.det_diagonal]; exact Finset.prod_pos fun i _ ↦ mul_pos hσ (hlam i)
  refine ⟨hdet, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet.ne'),
    Matrix.inv_eq_right_inv ?_⟩
  rw [hdiag, Matrix.diagonal_mul_diagonal]; ext i k
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> [exact mul_inv_cancel₀ (mul_pos hσ (hlam i)).ne'; rfl]

private lemma quadForm_inv_smul_diagonal {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (u v : Fin n → ℝ) :
    u ⬝ᵥ ((σ_sq • Matrix.diagonal lam)⁻¹ *ᵥ v) =
      σ_sq⁻¹ * ∑ i : Fin n, (lam i)⁻¹ * u i * v i := by
  rw [(smul_diagonal_isUnit_and_inv hlam hσ).2.2]
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma quadForm_smul_vecMulVec {n : ℕ} (c : ℝ) (u v r : Fin n → ℝ) :
    r ⬝ᵥ ((c • Matrix.vecMulVec u v) *ᵥ r) = c * (r ⬝ᵥ u) * (v ⬝ᵥ r) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  calc ∑ i, r i * ∑ k, c * (u i * v k) * r k
      = ∑ i, (c * (r i * u i)) * ∑ k, v k * r k :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ i, c * (r i * u i)) * ∑ k, v k * r k := (Finset.sum_mul _ _ _).symm
    _ = c * (∑ i, r i * u i) * ∑ k, v k * r k := by rw [← Finset.mul_sum]

/-- **Rank-one matrix determinant ratio (Supplement S.2.2)**: for $S_0 = \sigma^2 \Lambda$ and
$S_1 = \sigma^2 \Lambda + \tau^2 x_j x_j^\top$ with $\Lambda = \mathrm{diag}(\lambda)$,
$\det(S_0) / \det(S_1) = (1 + (\tau^2 / \sigma^2) t_j)^{-1}$. -/
theorem spikeSlab_det_ratio {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {σ_sq τ_sq : ℝ} (hσ : 0 < σ_sq) (hτ : 0 < τ_sq) (x_j : Fin n → ℝ) :
    (σ_sq • Matrix.diagonal lam).det /
      (σ_sq • Matrix.diagonal lam + τ_sq • Matrix.vecMulVec x_j x_j).det =
      (1 + (τ_sq / σ_sq) * ∑ i : Fin n, (lam i)⁻¹ * x_j i ^ 2)⁻¹ := by
  obtain ⟨hdet₀, hunit₀, -⟩ := smul_diagonal_isUnit_and_inv hlam hσ
  have hquad := quadForm_inv_smul_diagonal hlam hσ x_j x_j
  set S₀ : Matrix (Fin n) (Fin n) ℝ := σ_sq • Matrix.diagonal lam
  set t_j : ℝ := ∑ i : Fin n, (lam i)⁻¹ * x_j i ^ 2
  have hsmul : τ_sq • Matrix.vecMulVec x_j x_j = Matrix.vecMulVec (τ_sq • x_j) x_j := by
    ext i k; simp [Matrix.vecMulVec_apply, mul_assoc]
  have hquad' : x_j ⬝ᵥ (S₀⁻¹ *ᵥ (τ_sq • x_j)) = (τ_sq / σ_sq) * t_j := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hquad]
    have hsum : (∑ i : Fin n, (lam i)⁻¹ * x_j i * x_j i) = t_j :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, div_eq_mul_inv]; ring
  have ht_nn : 0 ≤ t_j :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hlam i).le) (sq_nonneg _)
  have hden_pos : 0 < 1 + (τ_sq / σ_sq) * t_j :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (div_pos hτ hσ).le ht_nn)
  rw [hsmul, Matrix.det_add_vecMulVec hunit₀, hquad']
  field_simp [hdet₀.ne', hden_pos.ne']

/-- **Sherman–Morrison partial-residual quadratic form difference (Supplement S.2.2)**:
$r_j^\top S_1^{-1} r_j - r_j^\top S_0^{-1} r_j =
-\frac{\tau^2}{\sigma^2 (\sigma^2 + \tau^2 t_j)} s_j^2$. -/
theorem spikeSlab_quadForm_diff {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {σ_sq τ_sq : ℝ} (hσ : 0 < σ_sq) (hτ : 0 < τ_sq) (x_j r_j : Fin n → ℝ) :
    r_j ⬝ᵥ ((σ_sq • Matrix.diagonal lam + τ_sq • Matrix.vecMulVec x_j x_j)⁻¹ *ᵥ r_j) -
      r_j ⬝ᵥ ((σ_sq • Matrix.diagonal lam)⁻¹ *ᵥ r_j) =
      -(τ_sq / (σ_sq * (σ_sq + τ_sq * ∑ i : Fin n, (lam i)⁻¹ * x_j i ^ 2))) *
        (∑ i : Fin n, (lam i)⁻¹ * x_j i * r_j i) ^ 2 := by
  obtain ⟨-, hunit₀, hinv₀⟩ := smul_diagonal_isUnit_and_inv hlam hσ
  have hqx0 := quadForm_inv_smul_diagonal hlam hσ x_j x_j
  have hqr0 := quadForm_inv_smul_diagonal hlam hσ r_j x_j
  set S₀ : Matrix (Fin n) (Fin n) ℝ := σ_sq • Matrix.diagonal lam
  set t_j : ℝ := ∑ i : Fin n, (lam i)⁻¹ * x_j i ^ 2
  set s_j : ℝ := ∑ i : Fin n, (lam i)⁻¹ * x_j i * r_j i
  have ht_nn : 0 ≤ t_j :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hlam i).le) (sq_nonneg _)
  have hquad_x : x_j ⬝ᵥ (S₀⁻¹ *ᵥ x_j) = t_j / σ_sq := by
    rw [hqx0, div_eq_inv_mul]; exact congrArg (σ_sq⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hd_pos : 0 < 1 + τ_sq * (x_j ⬝ᵥ (S₀⁻¹ *ᵥ x_j)) := by
    rw [hquad_x]; exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hτ.le (div_nonneg ht_nn hσ.le))
  have hsm := Matrix.sherman_morrison_inv_add_smul_vecMulVec hunit₀ τ_sq (u := x_j) (v := x_j)
    hd_pos.ne'
  have hsymm_vec : x_j ᵥ* S₀⁻¹ = S₀⁻¹ *ᵥ x_j := by
    ext i; rw [hinv₀, Matrix.vecMul_diagonal, Matrix.mulVec_diagonal, mul_comm]
  have hquad_r : r_j ⬝ᵥ (S₀⁻¹ *ᵥ x_j) = s_j / σ_sq := by
    rw [hqr0, div_eq_inv_mul]; exact congrArg (σ_sq⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hsm, Matrix.sub_mulVec, dotProduct_sub, quadForm_smul_vecMulVec, hsymm_vec,
    dotProduct_comm (S₀⁻¹ *ᵥ x_j) r_j, hquad_x, hquad_r, sub_right_comm, sub_self, zero_sub]
  have hden_pos : 0 < σ_sq + τ_sq * t_j := by positivity
  field_simp [hσ.ne', hden_pos.ne', hd_pos.ne']

/-- **Spike-and-slab coordinate marginal Gaussian density ratio (Supplement S.2.2)**:
$\mathcal{N}(r_j \mid 0, S_1) / \mathcal{N}(r_j \mid 0, S_0) =
\exp(\mathrm{spikeSlabCoordLogLR}(\sigma^2, \tau^2, t_j, s_j))$. -/
theorem spikeSlab_gaussianPDF_ratio {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {σ_sq τ_sq : ℝ} (hσ : 0 < σ_sq) (hτ : 0 < τ_sq) (x_j r_j : Fin n → ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 0)
        (σ_sq • Matrix.diagonal lam + τ_sq • Matrix.vecMulVec x_j x_j) (WithLp.toLp 2 r_j) /
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 0)
        (σ_sq • Matrix.diagonal lam) (WithLp.toLp 2 r_j) =
      Real.exp (spikeSlabCoordLogLR σ_sq τ_sq (∑ i : Fin n, (lam i)⁻¹ * x_j i ^ 2)
        (∑ i : Fin n, (lam i)⁻¹ * x_j i * r_j i)) := by
  obtain ⟨hdet₀, -, -⟩ := smul_diagonal_isUnit_and_inv hlam hσ
  have hdet_raw := spikeSlab_det_ratio hlam hσ hτ x_j
  have hqdiff_raw := spikeSlab_quadForm_diff hlam hσ hτ x_j r_j
  set S₀ : Matrix (Fin n) (Fin n) ℝ := σ_sq • Matrix.diagonal lam
  set S₁ : Matrix (Fin n) (Fin n) ℝ := S₀ + τ_sq • Matrix.vecMulVec x_j x_j
  set t_j : ℝ := ∑ i : Fin n, (lam i)⁻¹ * x_j i ^ 2
  set s_j : ℝ := ∑ i : Fin n, (lam i)⁻¹ * x_j i * r_j i
  have ht_nn : 0 ≤ t_j :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hlam i).le) (sq_nonneg _)
  have hfac_pos : 0 < 1 + τ_sq * t_j / σ_sq :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (mul_nonneg hτ.le ht_nn) hσ.le)
  have hdet_ratio : S₀.det / S₁.det = (1 + τ_sq * t_j / σ_sq)⁻¹ := by
    rwa [div_mul_eq_mul_div] at hdet_raw
  have hdet₁ : S₁.det = S₀.det * (1 + τ_sq * t_j / σ_sq) := by
    have hne₁ : S₁.det ≠ 0 := fun h0 ↦ by
      rw [h0, div_zero] at hdet_ratio; exact (inv_pos.mpr hfac_pos).ne' hdet_ratio.symm
    rw [div_eq_iff hne₁] at hdet_ratio
    calc S₁.det = (1 + τ_sq * t_j / σ_sq) * ((1 + τ_sq * t_j / σ_sq)⁻¹ * S₁.det) := by
          field_simp [hfac_pos.ne']
      _ = S₀.det * (1 + τ_sq * t_j / σ_sq) := by rw [← hdet_ratio, mul_comm]
  have hinner : ∀ S : Matrix (Fin n) (Fin n) ℝ,
      ⟪WithLp.toLp 2 r_j - WithLp.toLp 2 (0 : Fin n → ℝ),
        S⁻¹.toEuclideanLin (WithLp.toLp 2 r_j - WithLp.toLp 2 (0 : Fin n → ℝ))⟫ =
      r_j ⬝ᵥ (S⁻¹ *ᵥ r_j) := fun S ↦ by
    have hsub : WithLp.toLp 2 r_j - WithLp.toLp 2 (0 : Fin n → ℝ) = WithLp.toLp 2 r_j := by
      ext i; simp
    rw [hsub, PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; rw [hinner S₁, hinner S₀, hdet₁]
  set p_exp : ℝ := -(1 : ℝ) / 2
  rw [Real.mul_rpow hdet₀.le hfac_pos.le, show (1 + τ_sq * t_j / σ_sq) ^ p_exp =
      Real.exp (-(1 / 2 : ℝ) * Real.log (1 + τ_sq * t_j / σ_sq)) by
      rw [Real.rpow_def_of_pos hfac_pos]; dsimp only [p_exp]; congr 1; ring]
  have hc_pos : (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) ≠ 0 := by positivity
  have hd₀_pos : S₀.det ^ p_exp ≠ 0 := (Real.rpow_pos_of_pos hdet₀ p_exp).ne'
  have hexp₀_pos : Real.exp (-(r_j ⬝ᵥ (S₀⁻¹ *ᵥ r_j)) / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hdiv : ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
      (S₀.det ^ p_exp * Real.exp (-(1 / 2 : ℝ) * Real.log (1 + τ_sq * t_j / σ_sq))) *
      Real.exp (-(r_j ⬝ᵥ (S₁⁻¹ *ᵥ r_j)) / 2)) /
      ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * S₀.det ^ p_exp *
        Real.exp (-(r_j ⬝ᵥ (S₀⁻¹ *ᵥ r_j)) / 2)) =
      Real.exp (-(1 / 2 : ℝ) * Real.log (1 + τ_sq * t_j / σ_sq)) *
        (Real.exp (-(r_j ⬝ᵥ (S₁⁻¹ *ᵥ r_j)) / 2) /
          Real.exp (-(r_j ⬝ᵥ (S₀⁻¹ *ᵥ r_j)) / 2)) := by field_simp [hc_pos, hd₀_pos, hexp₀_pos]
  rw [hdiv, ← Real.exp_sub, ← Real.exp_add, spikeSlabCoordLogLR_def]
  congr 1; linear_combination -(1 / 2 : ℝ) * hqdiff_raw

/-- For $q \in (0, 1)$, `spikeSlabInclusionProb q logLR` lies strictly in $(0, 1)$. -/
theorem spikeSlabInclusionProb_mem_Ioo {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (logLR : ℝ) :
    0 < spikeSlabInclusionProb q logLR ∧ spikeSlabInclusionProb q logLR < 1 := by
  rw [spikeSlabInclusionProb_def]
  have ha : 0 < q * Real.exp logLR := mul_pos hq0 (Real.exp_pos logLR)
  have hb : 0 < 1 - q := sub_pos.mpr hq1
  exact ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

/-- Active-coordinate slab variance `spikeSlabCoordVar σ_sq τ_sq t_j` is positive and equals
$(t_j / \sigma^2 + \tau^{-2})^{-1}$. -/
theorem spikeSlabCoordVar_pos_and_eq_inv_prec {σ_sq τ_sq t_j : ℝ}
    (hσ : 0 < σ_sq) (hτ : 0 < τ_sq) (ht : 0 ≤ t_j) :
    0 < spikeSlabCoordVar σ_sq τ_sq t_j ∧
      spikeSlabCoordVar σ_sq τ_sq t_j = (t_j / σ_sq + τ_sq⁻¹)⁻¹ := by
  rw [spikeSlabCoordVar_def]
  have hden : 0 < t_j + σ_sq / τ_sq := add_pos_of_nonneg_of_pos ht (div_pos hσ hτ)
  have hprec : 0 < t_j / σ_sq + τ_sq⁻¹ :=
    add_pos_of_nonneg_of_pos (div_nonneg ht hσ.le) (inv_pos.mpr hτ)
  exact ⟨div_pos hσ hden, by field_simp [hσ.ne', hτ.ne', hden.ne', hprec.ne']⟩

end Papers.arxiv_2412_05673
