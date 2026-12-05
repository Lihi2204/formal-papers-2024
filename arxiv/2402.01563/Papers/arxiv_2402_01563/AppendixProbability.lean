module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Papers.arxiv_2402_01563.Defs

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# First-Order Planar Autoregressive Model: Auxiliary Probability Results

Auxiliary probability and $L^2(\Omega, P)$ series results supporting the spectral representation
and moving-average analysis of the first-order planar autoregressive model on $\mathbb{Z}^2$
(`arXiv:2402.01563v1`):

1. Existence of a stationary centered Gaussian random field on $\mathbb{Z}^2$ with a given even,
   nonnegative, integrable (or `ℝ≥0∞`-valued) spectral density on $[-1/2, 1/2]^2$, realized on the
   canonical path space $(\mathbb{Z}^2 \to \mathbb{R})$ via `ProbabilityTheory.gaussianProcessLaw`.
2. Unconditional $L^2(\Omega, P)$, $L^1(\Omega, P)$, in-probability (`TendstoInMeasure`), and
   almost-sure convergence of absolutely weighted planar double series
   $\sum_{i,j \in \mathbb{Z}} a_{i,j} \xi_{i,j}$ with uniformly $L^2$-bounded terms, iterated
   summation, expectation/covariance linearity, and preservation of wide-sense stationarity under
   absolutely summable planar linear filters.
3. Unconditional $L^2(\Omega, P)$, $L^1(\Omega, P)$, and in-probability convergence of
   square-summably weighted planar white-noise double series
   $\sum_{i,j \in \mathbb{Z}} a_{i,j} \epsilon_{i,j}$, iterated $L^2$ summation, and Parseval
   inner-product / covariance identities.

## Main declarations

- `planarSpectralCovKernel`, `isCovarianceKernel_planarSpectralCovKernel`,
  `planarSpectralGaussianLaw`: cosine spectral covariance kernel on $\mathbb{Z}^2$,
  positive-semidefiniteness certificate, and canonical Gaussian path-space law.
- `exists_gaussian_isPlanarStationary_hasPlanarSpectralDensity`,
  `exists_gaussian_isPlanarStationary_hasPlanarSpectralDensity_of_even_nonneg`,
  `exists_gaussian_isPlanarStationary_hasPlanarSpectralDensity_ennreal`: existence of a centered
  stationary Gaussian field with prescribed spectral density.
- `summable_lp_two_of_summable_abs`, `ae_summable_abs_mul_of_summable_abs`,
  `memLp_two_tsum_and_toLp_eq`, `integral_tsum_mul_of_summable_abs`,
  `covariance_tsum_mul_left_of_summable_abs`, `IsPlanarStationary.linearFilter`,
  `IsPlanarStationary.isJointlyPlanarStationary_linearFilter`: convergence, moment linearity, and
  stationarity preservation for absolutely weighted double series.
- `IsPlanarWhiteNoise.summable_lp_two_of_summable_sq`,
  `IsPlanarWhiteNoise.tsum_prod_lp_two_of_summable_sq`,
  `IsPlanarWhiteNoise.inner_tsum_lp_two`,
  `IsPlanarWhiteNoise.norm_sq_tsum_lp_two`: unconditional $L^2$, $L^1$, and in-probability
  convergence and Parseval identity for square-summably weighted planar white noise.

## Source correspondence

- `\label{lem:existence-field-dessdens}` (`arXiv:2402.01563v1`): `planarSpectralCovKernel`,
  `isCovarianceKernel_planarSpectralCovKernel`, `planarSpectralGaussianLaw`,
  `exists_gaussian_isPlanarStationary_hasPlanarSpectralDensity`,
  `exists_gaussian_isPlanarStationary_hasPlanarSpectralDensity_of_even_nonneg`,
  `exists_gaussian_isPlanarStationary_hasPlanarSpectralDensity_ennreal`.
- `\label{prop:absolute-double-series}` and accompanying remarks (`arXiv:2402.01563v1`):
  `summable_lp_two_of_summable_abs`, `hasSum_lp_two_of_summable_abs`,
  `hasSum_lp_two_comp_equiv_of_summable_abs`, `tsum_prod_lp_two_of_summable_abs`,
  `ae_summable_abs_mul_of_summable_abs`, `hasSum_mul_of_summable_abs_mul`,
  `tsum_prod_mul_of_summable_abs_mul`, `memLp_two_tsum_and_toLp_eq`,
  `summable_lp_one_of_summable_abs`, `tendstoInMeasure_sum_tsum_of_summable_abs`,
  `integral_tsum_mul_of_summable_abs`, `covariance_tsum_mul_left_of_summable_abs`,
  `covariance_tsum_mul_right_of_summable_abs`, `IsPlanarStationary.linearFilter`.
- `\label{prop:unconditional-double-series}` and accompanying remarks (`arXiv:2402.01563v1`):
  `IsPlanarWhiteNoise.inner_toLp_eq_zero`, `IsPlanarWhiteNoise.norm_toLp_sq`,
  `IsPlanarWhiteNoise.summable_lp_two_of_summable_sq`,
  `IsPlanarWhiteNoise.hasSum_lp_two_of_summable_sq`,
  `IsPlanarWhiteNoise.hasSum_lp_two_comp_equiv_of_summable_sq`,
  `IsPlanarWhiteNoise.tsum_prod_lp_two_of_summable_sq`,
  `IsPlanarWhiteNoise.summable_lp_one_of_summable_sq`,
  `IsPlanarWhiteNoise.tendsto_integral_abs_sub_of_summable_sq`,
  `IsPlanarWhiteNoise.tendstoInMeasure_of_summable_sq`,
  `IsPlanarWhiteNoise.tendstoInMeasure_comp_equiv_of_summable_sq`,
  `IsPlanarWhiteNoise.inner_tsum_lp_two`, `IsPlanarWhiteNoise.norm_sq_tsum_lp_two`,
  `IsPlanarWhiteNoise.integral_tsum_lp_two_eq_zero`,
  `IsPlanarWhiteNoise.covariance_tsum_lp_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_01563

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real RealInnerProductSpace Topology

/-! ### Existence of a Gaussian stationary field with given spectral density -/

section SpectralFieldExistence

private noncomputable abbrev unitFreqBox : Set (ℝ × ℝ) :=
  Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)

private lemma measurableSet_unitFreqBox : MeasurableSet unitFreqBox :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma neg_mem_unitFreqBox_iff {ν : ℝ × ℝ} : -ν ∈ unitFreqBox ↔ ν ∈ unitFreqBox := by
  simp only [unitFreqBox, Set.mem_prod, Set.mem_Icc, Prod.fst_neg, Prod.snd_neg]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

private lemma integrableOn_cos_mul {f : ℝ × ℝ → ℝ}
    (hint : IntegrableOn f unitFreqBox volume) (h₁ h₂ : ℤ) :
    IntegrableOn (fun ν : ℝ × ℝ ↦ Real.cos (2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2)) * f ν)
      unitFreqBox volume := by
  refine Integrable.bdd_mul (c := 1) hint (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun ν ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- Spectral cosine covariance kernel on $\mathbb{Z}^2$ associated with $f : \mathbb{R}^2 \to
\mathbb{R}$ integrated over $[-1/2, 1/2]^2$:
$K_f(p, q) = \iint_{[-1/2, 1/2]^2} \cos(2\pi ((p_1 - q_1)\nu_1 + (p_2 - q_2)\nu_2)) f(\nu) \, d\nu$.
-/
noncomputable def planarSpectralCovKernel (f : ℝ × ℝ → ℝ) (p q : ℤ × ℤ) : ℝ :=
  ∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
    Real.cos (2 * Real.pi * ((p.1 - q.1) * ν.1 + (p.2 - q.2) * ν.2)) * f ν

/-- Definitional expansion of `planarSpectralCovKernel`. -/
theorem planarSpectralCovKernel_def (f : ℝ × ℝ → ℝ) :
    planarSpectralCovKernel f = fun p q ↦
      ∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        Real.cos (2 * Real.pi * ((p.1 - q.1) * ν.1 + (p.2 - q.2) * ν.2)) * f ν := rfl

@[simp, grind =]
lemma planarSpectralCovKernel_apply (f : ℝ × ℝ → ℝ) (p q : ℤ × ℤ) :
    planarSpectralCovKernel f p q =
      ∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        Real.cos (2 * Real.pi * ((p.1 - q.1) * ν.1 + (p.2 - q.2) * ν.2)) * f ν := rfl

private lemma planarSpectralCovKernel_symm (f : ℝ × ℝ → ℝ) (p q : ℤ × ℤ) :
    planarSpectralCovKernel f p q = planarSpectralCovKernel f q p := by
  simp only [planarSpectralCovKernel_apply]
  refine setIntegral_congr_fun measurableSet_unitFreqBox fun ν _ ↦ ?_
  have harg :
      2 * Real.pi * ((p.1 - q.1 : ℝ) * ν.1 + (p.2 - q.2 : ℝ) * ν.2) =
        -(2 * Real.pi * ((q.1 - p.1 : ℝ) * ν.1 + (q.2 - p.2 : ℝ) * ν.2)) := by
    ring
  rw [harg, Real.cos_neg]

private lemma sum_cos_eq_norm_sq_exp {I : Finset (ℤ × ℤ)} (c : I → ℝ) (ν : ℝ × ℝ) :
    ∑ i : I, ∑ j : I,
      c i * c j *
        Real.cos (2 * Real.pi * (((i.1.1 - j.1.1 : ℤ) : ℝ) * ν.1 +
          ((i.1.2 - j.1.2 : ℤ) : ℝ) * ν.2)) =
      ‖∑ i : I, (c i : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        ((i.1.1 : ℝ) * ν.1 + (i.1.2 : ℝ) * ν.2))‖ ^ 2 := by
  let z : I → ℂ := fun i ↦
    (c i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((i.1.1 : ℝ) * ν.1 + (i.1.2 : ℝ) * ν.2))
  have hnorm : (‖∑ i : I, z i‖ ^ 2 : ℝ) = ((∑ i : I, z i) * conj (∑ j : I, z j)).re := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hnorm, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp :
      Complex.exp (2 * Real.pi * Complex.I * ((i.1.1 : ℝ) * ν.1 + (i.1.2 : ℝ) * ν.2)) *
        conj (Complex.exp (2 * Real.pi * Complex.I * ((j.1.1 : ℝ) * ν.1 + (j.1.2 : ℝ) * ν.2))) =
      Complex.exp (((2 * Real.pi * (((i.1.1 - j.1.1 : ℤ) : ℝ) * ν.1 +
          ((i.1.2 - j.1.2 : ℤ) : ℝ) * ν.2) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp only [map_mul, map_ofNat, map_add, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have hterm : z i * conj (z j) = ((c i * c j : ℝ) : ℂ) * Complex.exp (((2 * Real.pi *
      (((i.1.1 - j.1.1 : ℤ) : ℝ) * ν.1 + ((i.1.2 - j.1.2 : ℤ) : ℝ) * ν.2) : ℝ) : ℂ) *
      Complex.I) := by
    simp only [z, map_mul, Complex.conj_ofReal]; rw [← hexp]; push_cast; ring
  rw [hterm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im, Complex.add_im,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_mul, sub_zero]

/-- If $f$ is integrable and nonnegative on $[-1/2, 1/2]^2$, then `planarSpectralCovKernel f` is
a positive-semidefinite covariance kernel on $\mathbb{Z}^2$. -/
theorem isCovarianceKernel_planarSpectralCovKernel {f : ℝ × ℝ → ℝ}
    (hint : IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume)
    (hnonneg : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ f ν) :
    IsCovarianceKernel (planarSpectralCovKernel f) := by
  intro I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by
      simpa using planarSpectralCovKernel_symm f j i) fun c ↦ ?_
  have hint_ij (i j : I) :
      IntegrableOn
        (fun ν : ℝ × ℝ ↦
          c i * c j *
            (Real.cos (2 * Real.pi * (((i.1.1 - j.1.1 : ℤ) : ℝ) * ν.1 +
              ((i.1.2 - j.1.2 : ℤ) : ℝ) * ν.2)) * f ν))
        unitFreqBox volume :=
    (integrableOn_cos_mul hint (i.1.1 - j.1.1) (i.1.2 - j.1.2)).const_mul (c i * c j)
  have hsum_eq :
      star c ⬝ᵥ ((Matrix.of fun i j : I ↦ planarSpectralCovKernel f i j) *ᵥ c) =
        ∫ ν in unitFreqBox,
          ‖∑ i : I, (c i : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
            ((i.1.1 : ℝ) * ν.1 + (i.1.2 : ℝ) * ν.2))‖ ^ 2 * f ν := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    have hpull :
        (∑ i : I, ∑ j : I, c i * (planarSpectralCovKernel f i.1 j.1 * c j)) =
          ∑ i : I, ∑ j : I, ∫ ν in unitFreqBox, c i * c j *
            (Real.cos (2 * Real.pi * (((i.1.1 - j.1.1 : ℤ) : ℝ) * ν.1 +
              ((i.1.2 - j.1.2 : ℤ) : ℝ) * ν.2)) * f ν) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [planarSpectralCovKernel_apply, mul_comm _ (c j), ← mul_assoc,
        ← integral_const_mul (c i * c j)]
      refine setIntegral_congr_fun measurableSet_unitFreqBox fun ν _ ↦ ?_
      push_cast; ring
    have hswap1 :
        (∑ i : I, ∑ j : I, ∫ ν in unitFreqBox, c i * c j *
            (Real.cos (2 * Real.pi * (((i.1.1 - j.1.1 : ℤ) : ℝ) * ν.1 +
              ((i.1.2 - j.1.2 : ℤ) : ℝ) * ν.2)) * f ν)) =
          ∑ i : I, ∫ ν in unitFreqBox, ∑ j : I, c i * c j *
            (Real.cos (2 * Real.pi * (((i.1.1 - j.1.1 : ℤ) : ℝ) * ν.1 +
              ((i.1.2 - j.1.2 : ℤ) : ℝ) * ν.2)) * f ν) :=
      Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j).symm
    rw [hpull, hswap1, ← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    refine setIntegral_congr_fun measurableSet_unitFreqBox fun ν _ ↦ ?_
    rw [← sum_cos_eq_norm_sq_exp c ν, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]
  exact setIntegral_nonneg measurableSet_unitFreqBox fun ν hν ↦
    mul_nonneg (sq_nonneg _) (hnonneg ν hν)

/-- Canonical centered Gaussian probability measure on the planar path space
$(\mathbb{Z} \times \mathbb{Z}) \to \mathbb{R}$ with spectral cosine covariance kernel
`planarSpectralCovKernel f`. -/
noncomputable def planarSpectralGaussianLaw (f : ℝ × ℝ → ℝ)
    (hint : IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume)
    (hnonneg : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ f ν) :
    Measure ((ℤ × ℤ) → ℝ) :=
  gaussianProcessLaw 0 (planarSpectralCovKernel f)
    (isCovarianceKernel_planarSpectralCovKernel hint hnonneg)

/-- Definitional expansion of `planarSpectralGaussianLaw`. -/
theorem planarSpectralGaussianLaw_def (f : ℝ × ℝ → ℝ)
    (hint : IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume)
    (hnonneg : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ f ν) :
    planarSpectralGaussianLaw f hint hnonneg =
      gaussianProcessLaw 0 (planarSpectralCovKernel f)
        (isCovarianceKernel_planarSpectralCovKernel hint hnonneg) := rfl

instance instIsProbabilityMeasurePlanarSpectralGaussianLaw (f : ℝ × ℝ → ℝ)
    (hint : IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume)
    (hnonneg : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ f ν) :
    IsProbabilityMeasure (planarSpectralGaussianLaw f hint hnonneg) := by
  rw [planarSpectralGaussianLaw_def]
  infer_instance

/-- The coordinate evaluation process $(p, \omega) \mapsto \omega(p)$ under
`planarSpectralGaussianLaw f hint hnonneg` is a Gaussian stochastic process. -/
theorem isGaussianProcess_eval_planarSpectralGaussianLaw {f : ℝ × ℝ → ℝ}
    (hint : IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume)
    (hnonneg : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ f ν) :
    IsGaussianProcess (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p)
      (planarSpectralGaussianLaw f hint hnonneg) :=
  isGaussianProcess_eval_gaussianProcessLaw 0 (planarSpectralCovKernel f)
    (isCovarianceKernel_planarSpectralCovKernel hint hnonneg)

@[simp]
theorem integral_eval_planarSpectralGaussianLaw {f : ℝ × ℝ → ℝ}
    (hint : IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume)
    (hnonneg : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ f ν)
    (p : ℤ × ℤ) :
    ∫ ω, ω p ∂planarSpectralGaussianLaw f hint hnonneg = 0 :=
  integral_eval_gaussianProcessLaw 0 (planarSpectralCovKernel f)
    (isCovarianceKernel_planarSpectralCovKernel hint hnonneg) p

@[simp]
theorem covariance_eval_planarSpectralGaussianLaw {f : ℝ × ℝ → ℝ}
    (hint : IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume)
    (hnonneg : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ f ν)
    (p q : ℤ × ℤ) :
    cov[fun ω ↦ ω p, fun ω ↦ ω q; planarSpectralGaussianLaw f hint hnonneg] =
      planarSpectralCovKernel f p q :=
  covariance_eval_gaussianProcessLaw 0 (planarSpectralCovKernel f)
    (isCovarianceKernel_planarSpectralCovKernel hint hnonneg) p q

/-- The coordinate evaluation field $(p, \omega) \mapsto \omega(p)$ under
`planarSpectralGaussianLaw f hint hnonneg` is wide-sense stationary. -/
theorem isPlanarStationary_eval_planarSpectralGaussianLaw {f : ℝ × ℝ → ℝ}
    (hint : IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume)
    (hnonneg : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ f ν) :
    IsPlanarStationary (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p)
      (planarSpectralGaussianLaw f hint hnonneg) := by
  have hgp := isGaussianProcess_eval_planarSpectralGaussianLaw hint hnonneg
  refine ⟨fun p ↦ (hgp.hasGaussianLaw_eval p).memLp_two, fun p ↦ ?_, fun p h ↦ ?_⟩
  · simp [integral_eval_planarSpectralGaussianLaw]
  · simp only [covariance_eval_planarSpectralGaussianLaw, planarSpectralCovKernel_apply]
    refine setIntegral_congr_fun measurableSet_unitFreqBox fun ν _ ↦ ?_
    have hidx1 : (p.1 - (p - h).1 : ℝ) = h.1 - (0 : ℝ) := by norm_cast; simp
    have hidx2 : (p.2 - (p - h).2 : ℝ) = h.2 - (0 : ℝ) := by norm_cast; simp
    rw [show ((p.1 : ℝ) - ((p - h).1 : ℝ)) = h.1 - (0 : ℝ) from hidx1,
      show ((p.2 : ℝ) - ((p - h).2 : ℝ)) = h.2 - (0 : ℝ) from hidx2]
    simp

/-- For a function $f$ that is even on $[-1/2, 1/2]^2$, `HasPlanarSpectralDensity X f P` is
equivalent to integrability on $[-1/2, 1/2]^2$ together with the real cosine integral formula for
`planarAutocov X P`. -/
theorem hasPlanarSpectralDensity_iff_cos_on_box {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ × ℤ → Ω → ℝ} {f : ℝ × ℝ → ℝ} {P : Measure Ω}
    (heven : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), f (-ν) = f ν) :
    HasPlanarSpectralDensity X f P ↔
      IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume ∧
        ∀ h₁ h₂ : ℤ,
          planarAutocov X P (h₁, h₂) =
            ∫ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
              Real.cos (2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2)) * f ν := by
  let f₀ : ℝ × ℝ → ℝ := unitFreqBox.indicator f
  have heven₀ : ∀ ν : ℝ × ℝ, f₀ (-ν) = f₀ ν := fun ν ↦ by
    by_cases hν : ν ∈ unitFreqBox
    · have hn : -ν ∈ unitFreqBox := neg_mem_unitFreqBox_iff.mpr hν
      simp only [f₀, Set.indicator_of_mem hν, Set.indicator_of_mem hn, heven ν hν]
    · have hn : -ν ∉ unitFreqBox := by rwa [neg_mem_unitFreqBox_iff]
      simp only [f₀, Set.indicator_of_notMem hν, Set.indicator_of_notMem hn]
  have hint_iff : IntegrableOn f unitFreqBox volume ↔ IntegrableOn f₀ unitFreqBox volume :=
    integrableOn_congr_fun (fun ν hν ↦ (Set.indicator_of_mem hν f).symm) measurableSet_unitFreqBox
  have heq_cos (h₁ h₂ : ℤ) :
      (∫ ν in unitFreqBox, Real.cos (2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2)) * f ν) =
        ∫ ν in unitFreqBox, Real.cos (2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2)) * f₀ ν :=
    setIntegral_congr_fun measurableSet_unitFreqBox fun ν hν ↦ by
      dsimp only [f₀]; rw [Set.indicator_of_mem hν]
  have heq_exp (h₁ h₂ : ℤ) :
      (∫ ν in unitFreqBox,
        Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (f ν : ℂ)) =
        ∫ ν in unitFreqBox,
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) * (f₀ ν : ℂ) :=
    setIntegral_congr_fun measurableSet_unitFreqBox fun ν hν ↦ by
      dsimp only [f₀]; rw [Set.indicator_of_mem hν]
  have hsd_iff : HasPlanarSpectralDensity X f P ↔ HasPlanarSpectralDensity X f₀ P := by
    simp only [hasPlanarSpectralDensity_iff, hint_iff]
    exact and_congr Iff.rfl ⟨fun h h₁ h₂ ↦ (heq_exp h₁ h₂) ▸ h h₁ h₂,
      fun h h₁ h₂ ↦ (heq_exp h₁ h₂).symm ▸ h h₁ h₂⟩
  rw [hsd_iff, hasPlanarSpectralDensity_iff_cos heven₀, hint_iff]
  exact and_congr Iff.rfl ⟨fun h h₁ h₂ ↦ by
      change planarAutocov X P (h₁, h₂) =
        ∫ ν in unitFreqBox, Real.cos (2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2)) * f ν
      rw [heq_cos]; exact h h₁ h₂,
    fun h h₁ h₂ ↦ by
      change planarAutocov X P (h₁, h₂) =
        ∫ ν in unitFreqBox, Real.cos (2 * Real.pi * (h₁ * ν.1 + h₂ * ν.2)) * f₀ ν
      rw [← heq_cos]; exact h h₁ h₂⟩

/-- When $f$ is even on $[-1/2, 1/2]^2$, the coordinate evaluation field under
`planarSpectralGaussianLaw f hint hnonneg` has spectral density $f$. -/
theorem hasPlanarSpectralDensity_eval_planarSpectralGaussianLaw {f : ℝ × ℝ → ℝ}
    (heven : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), f (-ν) = f ν)
    (hint : IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume)
    (hnonneg : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ f ν) :
    HasPlanarSpectralDensity (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) f
      (planarSpectralGaussianLaw f hint hnonneg) := by
  rw [hasPlanarSpectralDensity_iff_cos_on_box heven]
  refine ⟨hint, fun h₁ h₂ ↦ ?_⟩
  rw [planarAutocov_apply, covariance_eval_planarSpectralGaussianLaw, planarSpectralCovKernel_apply]
  refine setIntegral_congr_fun measurableSet_unitFreqBox fun ν _ ↦ ?_
  simp

/-- Existence of a centered stationary Gaussian planar random field with a given even,
nonnegative, integrable spectral density $f : \mathbb{R}^2 \to \mathbb{R}$ on $[-1/2, 1/2]^2$. -/
theorem exists_gaussian_isPlanarStationary_hasPlanarSpectralDensity {f : ℝ × ℝ → ℝ}
    (heven : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), f (-ν) = f ν)
    (hnonneg : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), 0 ≤ f ν)
    (hint : IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℤ × ℤ → Ω → ℝ),
      (∀ p, Measurable (X p)) ∧ IsGaussianProcess X P ∧ (∀ p, ∫ ω, X p ω ∂P = 0) ∧
        IsPlanarStationary X P ∧ HasPlanarSpectralDensity X f P :=
  ⟨(ℤ × ℤ) → ℝ, inferInstance, planarSpectralGaussianLaw f hint hnonneg, inferInstance,
    fun p ω ↦ ω p, fun p ↦ measurable_pi_apply p,
    isGaussianProcess_eval_planarSpectralGaussianLaw hint hnonneg,
    integral_eval_planarSpectralGaussianLaw hint hnonneg,
    isPlanarStationary_eval_planarSpectralGaussianLaw hint hnonneg,
    hasPlanarSpectralDensity_eval_planarSpectralGaussianLaw heven hint hnonneg⟩

/-- Existence of a centered stationary Gaussian planar random field for a globally even and
nonnegative spectral density $f : \mathbb{R}^2 \to \mathbb{R}$ integrable on $[-1/2, 1/2]^2$. -/
theorem exists_gaussian_isPlanarStationary_hasPlanarSpectralDensity_of_even_nonneg {f : ℝ × ℝ → ℝ}
    (heven : ∀ ν : ℝ × ℝ, f (-ν) = f ν) (hnonneg : ∀ ν : ℝ × ℝ, 0 ≤ f ν)
    (hint : IntegrableOn f (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℤ × ℤ → Ω → ℝ),
      (∀ p, Measurable (X p)) ∧ IsGaussianProcess X P ∧ (∀ p, ∫ ω, X p ω ∂P = 0) ∧
        IsPlanarStationary X P ∧ HasPlanarSpectralDensity X f P :=
  exists_gaussian_isPlanarStationary_hasPlanarSpectralDensity
    (fun ν _ ↦ heven ν) (fun ν _ ↦ hnonneg ν) hint

/-- Existence of a centered stationary Gaussian planar random field for an extended nonnegative
(`ℝ≥0∞`-valued) even integrable spectral density $F$ on $[-1/2, 1/2]^2$, realized via
`f ν = (F ν).toReal` (with $\{ \nu \in [-1/2, 1/2]^2 : F(\nu) = \infty \}$ null). -/
theorem exists_gaussian_isPlanarStationary_hasPlanarSpectralDensity_ennreal
    {F : ℝ × ℝ → ℝ≥0∞}
    (hmeas : AEMeasurable F
      (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2))))
    (heven : ∀ ν ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), F (-ν) = F ν)
    (hint : ∫⁻ ν in Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), F ν ∂volume < ⊤) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℤ × ℤ → Ω → ℝ),
      (∀ p, Measurable (X p)) ∧ IsGaussianProcess X P ∧ (∀ p, ∫ ω, X p ω ∂P = 0) ∧
        IsPlanarStationary X P ∧ HasPlanarSpectralDensity X (fun ν ↦ (F ν).toReal) P ∧
        ∀ᵐ ν ∂(volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2))),
          F ν ≠ ⊤ := by
  have hf_int : IntegrableOn (fun ν ↦ (F ν).toReal) unitFreqBox volume :=
    integrable_toReal_of_lintegral_ne_top hmeas hint.ne
  have hf_even : ∀ ν ∈ unitFreqBox, (F (-ν)).toReal = (F ν).toReal := fun ν hν ↦ by
    rw [heven ν hν]
  have hf_nonneg : ∀ ν ∈ unitFreqBox, 0 ≤ (F ν).toReal := fun ν _ ↦ ENNReal.toReal_nonneg
  obtain ⟨Ω, mΩ, P, hP, X, hXm, hXgp, hXmean, hXstat, hXsd⟩ :=
    exists_gaussian_isPlanarStationary_hasPlanarSpectralDensity hf_even hf_nonneg hf_int
  have hae : ∀ᵐ ν ∂(volume.restrict unitFreqBox), F ν ≠ ⊤ := by
    filter_upwards [ae_lt_top' hmeas hint.ne] with ν hν using hν.ne
  exact ⟨Ω, mΩ, P, hP, X, hXm, hXgp, hXmean, hXstat, hXsd, hae⟩

end SpectralFieldExistence

/-! ### General $L^2(\Omega, P)$ and Hilbert-space series convergence helpers -/

section L2SeriesHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma inner_toLp_eq_integral_mul {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ⟪hX.toLp X, hY.toLp Y⟫ = ∫ ω, X ω * Y ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with ω hω1 hω2
  simp [hω1, hω2, mul_comm]

private lemma norm_sq_toLp_eq_integral_sq {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ‖hX.toLp X‖ ^ 2 = ∫ ω, (X ω) ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_integral_mul hX hX]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)

private lemma covariance_congr_left {X₁ X₂ Y : Ω → ℝ} (hX : X₁ =ᵐ[P] X₂) :
    cov[X₁, Y; P] = cov[X₂, Y; P] := by
  simp only [covariance, integral_congr_ae hX]
  refine integral_congr_ae ?_
  filter_upwards [hX] with ω hω
  rw [hω]

private lemma hasSum_integral_of_hasSum_lp_two [IsFiniteMeasure P] {ι : Type*}
    {u : ι → Lp ℝ 2 P} {S : Lp ℝ 2 P} (hu : HasSum u S) :
    HasSum (fun i ↦ ∫ ω, u i ω ∂P) (∫ ω, S ω ∂P) := by
  let oneLp : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  let L : Lp ℝ 2 P →L[ℝ] ℝ := innerSL ℝ oneLp
  have hL (f : Lp ℝ 2 P) : L f = ∫ ω, f ω ∂P := by
    simp only [L, innerSL_apply_apply]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with ω hω
    have hω' : (oneLp : Ω → ℝ) ω = 1 := hω
    rw [hω']; simp
  simpa [hL] using L.hasSum hu

private lemma hasSum_covariance_left_of_hasSum_lp_two [IsProbabilityMeasure P] {ι : Type*}
    {u : ι → Lp ℝ 2 P} {S : Lp ℝ 2 P} (hu : HasSum u S) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    HasSum (fun i ↦ cov[u i, Y; P]) cov[S, Y; P] := by
  let oneLp : Lp ℝ 2 P := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  let yLp : Lp ℝ 2 P := hY.toLp Y
  let L : Lp ℝ 2 P →L[ℝ] ℝ := (innerSL ℝ yLp) - (∫ ω, Y ω ∂P) • (innerSL ℝ oneLp)
  have hL (f : Lp ℝ 2 P) : L f = cov[⇑f, Y; P] := by
    rw [covariance_eq_sub (Lp.memLp f) hY]
    simp only [L, FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply]
    have h1 : ⟪yLp, f⟫ = ∫ ω, f ω * Y ω ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hY.coeFn_toLp] with ω hω
      have hω' : (yLp : Ω → ℝ) ω = Y ω := hω
      rw [hω']; simp [mul_comm]
    have h2 : ⟪oneLp, f⟫ = ∫ ω, f ω ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with ω hω
      have hω' : (oneLp : Ω → ℝ) ω = 1 := hω
      rw [hω']; simp
    rw [h1, h2]
    change ∫ ω, f ω * Y ω ∂P - (∫ ω, Y ω ∂P) * ∫ ω, f ω ∂P =
      ∫ ω, (⇑f * Y) ω ∂P - (∫ ω, f ω ∂P) * ∫ ω, Y ω ∂P
    simp [Pi.mul_apply, mul_comm]
  simpa [hL] using L.hasSum hu

private noncomputable def lpTwoToLpOne [IsFiniteMeasure P] (u : Lp ℝ 2 P) : Lp ℝ 1 P :=
  ⟨u.1, Lp.antitone one_le_two u.2⟩

private noncomputable def lpTwoToLpOneCLM [IsProbabilityMeasure P] :
    Lp ℝ 2 P →L[ℝ] Lp ℝ 1 P := by
  refine LinearMap.mkContinuous
    { toFun := lpTwoToLpOne
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [Lp.coeFn_add u v,
          Lp.coeFn_add (lpTwoToLpOne u) (lpTwoToLpOne v)] with ω h1 h2
        change ⇑(lpTwoToLpOne (u + v)) ω = ⇑(lpTwoToLpOne u + lpTwoToLpOne v) ω
        rw [h2, Pi.add_apply]; exact h1.symm ▸ rfl
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [Lp.coeFn_smul c u, Lp.coeFn_smul c (lpTwoToLpOne u)] with ω h1 h2
        change ⇑(lpTwoToLpOne (c • u)) ω = ⇑(c • lpTwoToLpOne u) ω
        exact (h1 : ⇑(c • u) ω = c • ⇑u ω).trans h2.symm }
    1 fun u ↦ ?_
  rw [one_mul, Lp.norm_def, Lp.norm_def, ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _)
    (Lp.eLpNorm_ne_top _)]
  simpa [measure_univ, lpTwoToLpOne] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
    (f := (u : Ω → ℝ)) (p := (1 : ℝ≥0∞)) (q := 2) one_le_two zero_lt_one (μ := P)

private lemma lpTwoToLpOneCLM_coeFn [IsProbabilityMeasure P] (u : Lp ℝ 2 P) :
    ⇑(lpTwoToLpOneCLM u) =ᵐ[P] ⇑u := Filter.EventuallyEq.rfl

private lemma lpTwoToLpOneCLM_toLp [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    lpTwoToLpOneCLM (hf.toLp f) = (hf.mono_exponent one_le_two).toLp f := by
  apply Lp.ext
  exact (lpTwoToLpOneCLM_coeFn (hf.toLp f)).trans
    (hf.coeFn_toLp.trans (hf.mono_exponent one_le_two).coeFn_toLp.symm)

private lemma tendsto_integral_abs_sub_of_hasSum_lp_two [IsProbabilityMeasure P] {ι : Type*}
    {u : ι → Lp ℝ 2 P} {S : Lp ℝ 2 P} (hu : HasSum u S)
    {U : ι → Ω → ℝ} (hU : ∀ i, ⇑(u i) =ᵐ[P] U i) {X : Ω → ℝ} (hX : ⇑S =ᵐ[P] X) :
    Tendsto (fun s : Finset ι ↦ ∫ ω, |∑ i ∈ s, U i ω - X ω| ∂P) atTop (𝓝 0) := by
  refine (tendsto_iff_norm_sub_tendsto_zero.mp (lpTwoToLpOneCLM.hasSum hu)).congr fun s ↦ ?_
  have hs_ae : ⇑(∑ i ∈ s, lpTwoToLpOneCLM (u i) - lpTwoToLpOneCLM S) =ᵐ[P]
      fun ω ↦ ∑ i ∈ s, U i ω - X ω := by
    have hsum2 : (fun ω ↦ ∑ i ∈ s, ⇑(lpTwoToLpOneCLM (u i)) ω) =ᵐ[P] fun ω ↦ ∑ i ∈ s, U i ω := by
      filter_upwards [(ae_ball_iff s.countable_toSet).mpr fun i _ ↦
        (lpTwoToLpOneCLM_coeFn (u i)).trans (hU i)] with ω hω
      exact Finset.sum_congr rfl fun i hi ↦ hω i hi
    filter_upwards [Lp.coeFn_sub (∑ i ∈ s, lpTwoToLpOneCLM (u i)) (lpTwoToLpOneCLM S),
      Lp.coeFn_fun_finsetSum s (fun i ↦ lpTwoToLpOneCLM (u i)),
      hsum2, lpTwoToLpOneCLM_coeFn S, hX] with ω hsub hs1 hs2 hSω hx
    simp only [Pi.sub_apply] at hsub ⊢; rw [hsub, hs1, hs2, hSω, hx]
  have hint : Integrable (fun ω ↦ ∑ i ∈ s, U i ω - X ω) P :=
    memLp_one_iff_integrable.mp ((Lp.memLp _).ae_eq hs_ae)
  rw [Lp.norm_def, eLpNorm_congr_ae hs_ae, eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp [Real.norm_eq_abs]

private lemma tendstoInMeasure_of_hasSum_lp_two {ι : Type*}
    {u : ι → Lp ℝ 2 P} {S : Lp ℝ 2 P} (hu : HasSum u S)
    {U : ι → Ω → ℝ} (hU : ∀ i, ⇑(u i) =ᵐ[P] U i) {X : Ω → ℝ} (hX : ⇑S =ᵐ[P] X) :
    TendstoInMeasure P (fun (s : Finset ι) ω ↦ ∑ i ∈ s, U i ω) atTop X := by
  have hnorm : Tendsto (fun s : Finset ι ↦ eLpNorm (fun ω ↦ ∑ i ∈ s, U i ω - X ω) 2 P)
      atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hu)
    rw [ENNReal.ofReal_zero] at ht
    refine ht.congr fun s ↦ ?_
    have hs_ae : ⇑(∑ i ∈ s, u i - S) =ᵐ[P] fun ω ↦ ∑ i ∈ s, U i ω - X ω := by
      have hsum2 : (fun ω ↦ ∑ i ∈ s, u i ω) =ᵐ[P] fun ω ↦ ∑ i ∈ s, U i ω := by
        filter_upwards [(ae_ball_iff s.countable_toSet).mpr fun i _ ↦ hU i] with ω hω
        exact Finset.sum_congr rfl fun i hi ↦ hω i hi
      filter_upwards [Lp.coeFn_sub (∑ i ∈ s, u i) S, Lp.coeFn_fun_finsetSum s u,
        hsum2, hX] with ω hsub hs1 hs2 hx
      simp only [Pi.sub_apply] at hsub ⊢; rw [hsub, hs1, hs2, hx]
    change ENNReal.ofReal ‖∑ i ∈ s, u i - S‖ = eLpNorm (fun ω ↦ ∑ i ∈ s, U i ω - X ω) 2 P
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae hs_ae]
  exact tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hnorm

private lemma tendstoInMeasure_comp_equiv_of_hasSum_lp_two {ι : Type*}
    {u : ι → Lp ℝ 2 P} {S : Lp ℝ 2 P} (hu : HasSum u S)
    {U : ι → Ω → ℝ} (hU : ∀ i, ⇑(u i) =ᵐ[P] U i) {X : Ω → ℝ} (hX : ⇑S =ᵐ[P] X)
    (e : ℕ ≃ ι) :
    TendstoInMeasure P (fun n ω ↦ ∑ k ∈ Finset.range n, U (e k) ω) atTop X :=
  (tendstoInMeasure_of_hasSum_lp_two ((e.hasSum_iff).mpr hu) (fun k ↦ hU (e k)) hX).comp
    tendsto_finset_range

private lemma summable_of_pairwise_inner_eq_zero {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {v : ι → H} (horth : Pairwise (fun i j ↦ ⟪v i, v j⟫ = 0))
    (hsq : Summable (fun i ↦ ‖v i‖ ^ 2)) : Summable v := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t hts ↦ ?_⟩
  have hnorm_sq : ‖∑ i ∈ t, v i‖ ^ 2 = ∑ i ∈ t, ‖v i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [sum_inner, Finset.sum_eq_single i]
    · exact real_inner_self_eq_norm_sq _
    · intro j _ hji
      exact horth hji
    · intro hi'
      exact (hi' hi).elim
  have hsum_lt : ∑ i ∈ t, ‖v i‖ ^ 2 < ε ^ 2 := by
    have hnonneg : 0 ≤ ∑ i ∈ t, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    simpa [Real.norm_of_nonneg hnonneg] using hs t hts
  rw [← sq_lt_sq₀ (norm_nonneg _) hε.le]
  linarith

private lemma inner_tsum_of_pairwise_inner_eq_zero {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {v : ι → H} (horth : Pairwise (fun i j ↦ ⟪v i, v j⟫ = 0))
    {a b : ι → ℝ} (ha : Summable (fun i ↦ ‖a i • v i‖ ^ 2))
    (hb : Summable (fun i ↦ ‖b i • v i‖ ^ 2)) :
    ⟪∑' i, a i • v i, ∑' i, b i • v i⟫ = ∑' i, a i * b i * ‖v i‖ ^ 2 := by
  have ha_orth : Pairwise (fun i j ↦ ⟪a i • v i, a j • v j⟫ = 0) := fun i j hij ↦ by
    simp [inner_smul_left, inner_smul_right, horth hij]
  have hb_orth : Pairwise (fun i j ↦ ⟪b i • v i, b j • v j⟫ = 0) := fun i j hij ↦ by
    simp [inner_smul_left, inner_smul_right, horth hij]
  have hSa : Summable (fun i ↦ a i • v i) := summable_of_pairwise_inner_eq_zero ha_orth ha
  have hSb : Summable (fun i ↦ b i • v i) := summable_of_pairwise_inner_eq_zero hb_orth hb
  have hinner_i (i : ι) :
      ⟪a i • v i, ∑' j, b j • v j⟫ = a i * b i * ‖v i‖ ^ 2 := by
    have hhas : HasSum (fun j ↦ ⟪a i • v i, b j • v j⟫) ⟪a i • v i, ∑' j, b j • v j⟫ :=
      (innerSL ℝ (a i • v i)).hasSum hSb.hasSum
    rw [← hhas.tsum_eq, tsum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    · intro j hji
      rw [real_inner_smul_left, real_inner_smul_right, horth hji.symm]
      ring
  have hhas_outer :
      HasSum (fun i ↦ ⟪a i • v i, ∑' j, b j • v j⟫)
        ⟪∑' i, a i • v i, ∑' j, b j • v j⟫ := by
    have hL := (innerSL ℝ (∑' j, b j • v j)).hasSum hSa.hasSum
    simpa only [innerSL_apply_apply, real_inner_comm] using hL
  rw [← hhas_outer.tsum_eq]
  exact tsum_congr hinner_i

end L2SeriesHelpers

/-! ### Double series with absolutely summable coefficients
-/

section AbsoluteDoubleSeries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma coeFn_smul_toLp_ae {ξ : Ω → ℝ} (hξ : MemLp ξ 2 P) (c : ℝ) :
    ⇑(c • hξ.toLp ξ) =ᵐ[P] fun ω ↦ c * ξ ω := by
  filter_upwards [Lp.coeFn_smul c (hξ.toLp ξ), hξ.coeFn_toLp] with ω h1 h2
  simp [h1, h2]

private lemma norm_toLp_le_of_integral_sq_le {ξ : ℤ × ℤ → Ω → ℝ}
    (hξ : ∀ p, MemLp (ξ p) 2 P) {M : ℝ} (hM : ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M) (p : ℤ × ℤ) :
    ‖(hξ p).toLp (ξ p)‖ ≤ √M := by
  have hsq : ‖(hξ p).toLp (ξ p)‖ ^ 2 ≤ M := by
    rw [norm_sq_toLp_eq_integral_sq (hξ p)]
    exact hM p
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma tsum_eLpNorm_smul_ne_top {ξ : ℤ × ℤ → Ω → ℝ} (hξ : ∀ p, MemLp (ξ p) 2 P)
    {M : ℝ} (hM : ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    (∑' p : ℤ × ℤ, eLpNorm (fun ω ↦ a p * ξ p ω) 2 P) ≠ ⊤ := by
  have hsum : Summable (fun p : ℤ × ℤ ↦ |a p| * √M) := ha.mul_right √M
  have hle (p : ℤ × ℤ) : eLpNorm (fun ω ↦ a p * ξ p ω) 2 P ≤ ENNReal.ofReal (|a p| * √M) := by
    have hsmul : MemLp (fun ω ↦ a p * ξ p ω) 2 P := (hξ p).const_mul (a p)
    have hnorm : ‖hsmul.toLp (fun ω ↦ a p * ξ p ω)‖ ≤ |a p| * √M := by
      have heq : hsmul.toLp (fun ω ↦ a p * ξ p ω) = a p • (hξ p).toLp (ξ p) := by
        apply Lp.ext
        filter_upwards [hsmul.coeFn_toLp, Lp.coeFn_smul (a p) ((hξ p).toLp (ξ p)),
          (hξ p).coeFn_toLp] with ω h1 h2 h3
        rw [h1, h2]
        simp [h3]
      rw [heq, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_toLp_le_of_integral_sq_le hξ hM p) (abs_nonneg _)
    have hlp : eLpNorm (fun ω ↦ a p * ξ p ω) 2 P = ENNReal.ofReal ‖hsmul.toLp _‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae hsmul.coeFn_toLp]
    rw [hlp]
    exact ENNReal.ofReal_le_ofReal hnorm
  have heq_tsum :
      (∑' p : ℤ × ℤ, eLpNorm (fun ω ↦ a p * ξ p ω) 2 P) ≤
        ∑' p : ℤ × ℤ, ENNReal.ofReal (|a p| * √M) := tsum_le_tsum hle
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun p ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    hsum] at heq_tsum
  exact (heq_tsum.trans_lt ENNReal.ofReal_lt_top).ne

/-- Summability in $L^2(\Omega, P)$ of the planar series $\sum_{p \in \mathbb{Z}^2} a_p \xi_p$
when $\sup_p \int \xi_p^2 \, dP < \infty$ and $\sum_p |a_p| < \infty$. -/
theorem summable_lp_two_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ} (hξ : ∀ p, MemLp (ξ p) 2 P)
    (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    Summable (fun p : ℤ × ℤ ↦ a p • (hξ p).toLp (ξ p)) := by
  obtain ⟨M, hM⟩ := hM
  refine Summable.of_norm_bounded (ha.mul_right √M) fun p ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_toLp_le_of_integral_sq_le hξ hM p) (abs_nonneg _)

/-- Unconditional `HasSum` in $L^2(\Omega, P)$ for $\sum_{p \in \mathbb{Z}^2} a_p \xi_p$. -/
theorem hasSum_lp_two_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ} (hξ : ∀ p, MemLp (ξ p) 2 P)
    (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    HasSum (fun p : ℤ × ℤ ↦ a p • (hξ p).toLp (ξ p))
      (∑' p : ℤ × ℤ, a p • (hξ p).toLp (ξ p)) :=
  (summable_lp_two_of_summable_abs hξ hM ha).hasSum

/-- Order-independence of $L^2(\Omega, P)$ summation across any enumeration bijection
$e : \mathbb{N} \simeq \mathbb{Z} \times \mathbb{Z}$. -/
theorem hasSum_lp_two_comp_equiv_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ} (hξ : ∀ p, MemLp (ξ p) 2 P)
    (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) (e : ℕ ≃ ℤ × ℤ) :
    HasSum (fun n ↦ a (e n) • (hξ (e n)).toLp (ξ (e n)))
      (∑' p : ℤ × ℤ, a p • (hξ p).toLp (ξ p)) :=
  (e.hasSum_iff).mpr (hasSum_lp_two_of_summable_abs hξ hM ha)

/-- Iterated $L^2(\Omega, P)$ sum equality
$\sum_{i \in \mathbb{Z}} \sum_{j \in \mathbb{Z}} a_{i,j} \xi_{i,j} =
\sum_{p \in \mathbb{Z}^2} a_p \xi_p$. -/
theorem tsum_prod_lp_two_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ} (hξ : ∀ p, MemLp (ξ p) 2 P)
    (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    (∑' i : ℤ, ∑' j : ℤ, a (i, j) • (hξ (i, j)).toLp (ξ (i, j))) =
      ∑' p : ℤ × ℤ, a p • (hξ p).toLp (ξ p) := by
  have hs := summable_lp_two_of_summable_abs hξ hM ha
  have hs_row (i : ℤ) : Summable (fun j : ℤ ↦ a (i, j) • (hξ (i, j)).toLp (ξ (i, j))) :=
    hs.comp_injective fun j₁ j₂ h ↦ (Prod.mk.inj h).2
  exact (hs.tsum_prod' hs_row).symm

/-- Almost-everywhere absolute summability $\sum_{p \in \mathbb{Z}^2} |a_p \xi_p(\omega)| < \infty$
under $P$. -/
theorem ae_summable_abs_mul_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ} (hξ : ∀ p, MemLp (ξ p) 2 P)
    (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    ∀ᵐ ω ∂P, Summable (fun p : ℤ × ℤ ↦ |a p * ξ p ω|) := by
  obtain ⟨M, hM⟩ := hM
  simpa [Real.norm_eq_abs] using
    summable_norm_of_tsum_eLpNorm_ne_top (p := 2) one_le_two
      (tsum_eLpNorm_smul_ne_top hξ hM ha)

/-- The event $\{\omega : \sum_{p \in \mathbb{Z}^2} |a_p \xi_p(\omega)| < \infty\}$ has
probability $1$. -/
theorem prob_summable_abs_mul_eq_one_of_summable_abs [IsProbabilityMeasure P]
    {ξ : ℤ × ℤ → Ω → ℝ} (hξ : ∀ p, MemLp (ξ p) 2 P)
    (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    P {ω | Summable (fun p : ℤ × ℤ ↦ |a p * ξ p ω|)} = 1 := by
  have hae := ae_iff.mp (ae_summable_abs_mul_of_summable_abs hξ hM ha)
  have hnull : NullMeasurableSet {ω | Summable (fun p : ℤ × ℤ ↦ |a p * ξ p ω|)} P :=
    (NullMeasurableSet.of_null hae).of_compl
  exact (mem_ae_iff_prob_eq_one₀ hnull).mp
    (ae_summable_abs_mul_of_summable_abs hξ hM ha)

omit [MeasurableSpace Ω] in
/-- Whenever $\sum_p |a_p \xi_p(\omega)| < \infty$, the series $\sum_p a_p \xi_p(\omega)$
converges unconditionally to $\sum'_p a_p \xi_p(\omega)$ and is order-independent across any
bijection $e : \mathbb{N} \simeq \mathbb{Z} \times \mathbb{Z}$. -/
theorem hasSum_mul_of_summable_abs_mul {ξ : ℤ × ℤ → Ω → ℝ} {a : ℤ × ℤ → ℝ} {ω : Ω}
    (hω : Summable (fun p : ℤ × ℤ ↦ |a p * ξ p ω|)) :
    HasSum (fun p : ℤ × ℤ ↦ a p * ξ p ω) (∑' p : ℤ × ℤ, a p * ξ p ω) ∧
      ∀ e : ℕ ≃ ℤ × ℤ,
        HasSum (fun n ↦ a (e n) * ξ (e n) ω) (∑' p : ℤ × ℤ, a p * ξ p ω) := by
  have hs : Summable (fun p : ℤ × ℤ ↦ a p * ξ p ω) := Summable.of_abs hω
  exact ⟨hs.hasSum, fun e ↦ (e.hasSum_iff).mpr hs.hasSum⟩

omit [MeasurableSpace Ω] in
/-- Whenever $\sum_p |a_p \xi_p(\omega)| < \infty$, the double sum equals the iterated sum
$\sum_{i \in \mathbb{Z}} \sum_{j \in \mathbb{Z}} a_{i,j} \xi_{i,j}(\omega)$. -/
theorem tsum_prod_mul_of_summable_abs_mul {ξ : ℤ × ℤ → Ω → ℝ} {a : ℤ × ℤ → ℝ} {ω : Ω}
    (hω : Summable (fun p : ℤ × ℤ ↦ |a p * ξ p ω|)) :
    (∑' i : ℤ, ∑' j : ℤ, a (i, j) * ξ (i, j) ω) = ∑' p : ℤ × ℤ, a p * ξ p ω := by
  have hs : Summable (fun p : ℤ × ℤ ↦ a p * ξ p ω) := Summable.of_abs hω
  have hs_row (i : ℤ) : Summable (fun j : ℤ ↦ a (i, j) * ξ (i, j) ω) :=
    hs.comp_injective fun j₁ j₂ h ↦ (Prod.mk.inj h).2
  exact (hs.tsum_prod' hs_row).symm

/-- Almost-everywhere unconditional pointwise convergence of $\sum_p a_p \xi_p(\omega)$. -/
theorem ae_hasSum_mul_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ} (hξ : ∀ p, MemLp (ξ p) 2 P)
    (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    ∀ᵐ ω ∂P, HasSum (fun p : ℤ × ℤ ↦ a p * ξ p ω) (∑' p : ℤ × ℤ, a p * ξ p ω) := by
  filter_upwards [ae_summable_abs_mul_of_summable_abs hξ hM ha] with ω hω
  exact (hasSum_mul_of_summable_abs_mul hω).1

/-- Almost-everywhere equality between the iterated sum and double sum of $a_{i,j} \xi_{i,j}$. -/
theorem ae_tsum_prod_mul_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ} (hξ : ∀ p, MemLp (ξ p) 2 P)
    (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    ∀ᵐ ω ∂P, (∑' i : ℤ, ∑' j : ℤ, a (i, j) * ξ (i, j) ω) = ∑' p : ℤ × ℤ, a p * ξ p ω := by
  filter_upwards [ae_summable_abs_mul_of_summable_abs hξ hM ha] with ω hω
  exact tsum_prod_mul_of_summable_abs_mul hω

/-- The pointwise series $S(\omega) = \sum'_{p \in \mathbb{Z}^2} a_p \xi_p(\omega)$ belongs to
$L^2(\Omega, P)$ and its `Lp ℝ 2 P` image coincides with the $L^2$ series
$\sum'_{p \in \mathbb{Z}^2} a_p \xi_p$. -/
theorem memLp_two_tsum_and_toLp_eq {ξ : ℤ × ℤ → Ω → ℝ} (hξ : ∀ p, MemLp (ξ p) 2 P)
    (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    ∃ hS : MemLp (fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω) 2 P,
      hS.toLp (fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω) =
        ∑' p : ℤ × ℤ, a p • (hξ p).toLp (ξ p) := by
  obtain ⟨M, hM⟩ := hM
  let f : ℤ × ℤ → Lp ℝ 2 P := fun p ↦ a p • (hξ p).toLp (ξ p)
  have hf_sum : Summable (fun p ↦ ‖f p‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ by
        simp only [f, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_toLp_le_of_integral_sq_le hξ hM p) (abs_nonneg _))
      (ha.mul_right √M)
  have hf_enorm : (∑' p : ℤ × ℤ, ‖f p‖ₑ) ≠ ⊤ :=
    tsum_eNorm_ne_top_iff_summable_norm.mpr hf_sum
  have hae_coe : ⇑(∑' p : ℤ × ℤ, f p) =ᵐ[P] fun ω ↦ ∑' p : ℤ × ℤ, f p ω :=
    Lp.coeFn_tsum hf_enorm
  have hae_term : ∀ᵐ ω ∂P, ∀ p : ℤ × ℤ, f p ω = a p * ξ p ω := by
    rw [ae_all_iff]
    intro p
    filter_upwards [Lp.coeFn_smul (a p) ((hξ p).toLp (ξ p)), (hξ p).coeFn_toLp] with ω h1 h2
    simp only [f, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1, h2]
  have hae : ⇑(∑' p : ℤ × ℤ, f p) =ᵐ[P] fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω := by
    filter_upwards [hae_coe, hae_term] with ω hω1 hω2
    rw [hω1]
    exact tsum_congr hω2
  have hS : MemLp (fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω) 2 P :=
    (Lp.memLp (∑' p : ℤ × ℤ, f p)).ae_eq hae
  refine ⟨hS, ?_⟩
  apply Lp.ext
  exact hS.coeFn_toLp.trans hae.symm

/-- Membership in $L^2(\Omega, P)$ of the pointwise series $\sum'_p a_p \xi_p(\omega)$. -/
theorem memLp_two_tsum_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ} (hξ : ∀ p, MemLp (ξ p) 2 P)
    (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    MemLp (fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω) 2 P :=
  (memLp_two_tsum_and_toLp_eq hξ hM ha).1

/-- Convergence in probability (`TendstoInMeasure`) of finite partial sums of $\sum_p a_p \xi_p$
to the pointwise sum $\sum'_p a_p \xi_p(\omega)$. -/
theorem tendstoInMeasure_sum_tsum_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ}
    (hξ : ∀ p, MemLp (ξ p) 2 P) (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    TendstoInMeasure P
      (fun (s : Finset (ℤ × ℤ)) ω ↦ ∑ p ∈ s, a p * ξ p ω)
      atTop (fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω) := by
  obtain ⟨hS, htoLp⟩ := memLp_two_tsum_and_toLp_eq hξ hM ha
  have h2 := hasSum_lp_two_of_summable_abs hξ hM ha
  rw [← htoLp] at h2
  exact tendstoInMeasure_of_hasSum_lp_two h2
    (fun p ↦ coeFn_smul_toLp_ae (hξ p) (a p)) hS.coeFn_toLp

/-- Convergence in probability of partial sums along any enumeration bijection
$e : \mathbb{N} \simeq \mathbb{Z} \times \mathbb{Z}$. -/
theorem tendstoInMeasure_sum_comp_equiv_tsum_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ}
    (hξ : ∀ p, MemLp (ξ p) 2 P) (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) (e : ℕ ≃ ℤ × ℤ) :
    TendstoInMeasure P
      (fun n ω ↦ ∑ k ∈ Finset.range n, a (e k) * ξ (e k) ω)
      atTop (fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω) := by
  obtain ⟨hS, htoLp⟩ := memLp_two_tsum_and_toLp_eq hξ hM ha
  have h2 := hasSum_lp_two_of_summable_abs hξ hM ha
  rw [← htoLp] at h2
  exact tendstoInMeasure_comp_equiv_of_hasSum_lp_two h2
    (fun p ↦ coeFn_smul_toLp_ae (hξ p) (a p)) hS.coeFn_toLp e

variable [IsProbabilityMeasure P]

/-- Summability in $L^1(\Omega, P)$ of $\sum_{p \in \mathbb{Z}^2} a_p \xi_p$ and identification
with the $L^1$ image of the pointwise sum. -/
theorem summable_lp_one_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ} (hξ : ∀ p, MemLp (ξ p) 2 P)
    (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    HasSum (fun p : ℤ × ℤ ↦ a p • ((hξ p).mono_exponent one_le_two).toLp (ξ p))
      (((memLp_two_tsum_of_summable_abs hξ hM ha).mono_exponent one_le_two).toLp
        (fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω)) := by
  obtain ⟨hS, htoLp⟩ := memLp_two_tsum_and_toLp_eq hξ hM ha
  have h1 := lpTwoToLpOneCLM.hasSum (hasSum_lp_two_of_summable_abs hξ hM ha)
  rw [← htoLp, lpTwoToLpOneCLM_toLp hS] at h1
  refine h1.congr_fun fun p ↦ ?_
  rw [map_smul, lpTwoToLpOneCLM_toLp (hξ p)]

/-- $L^1(\Omega, P)$ convergence of finite partial sums of $\sum_p a_p \xi_p$ to the pointwise
sum $\sum'_p a_p \xi_p(\omega)$. -/
theorem tendsto_integral_abs_sub_tsum_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ}
    (hξ : ∀ p, MemLp (ξ p) 2 P) (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    Tendsto (fun s : Finset (ℤ × ℤ) ↦
      ∫ ω, |∑ p ∈ s, a p * ξ p ω - ∑' p : ℤ × ℤ, a p * ξ p ω| ∂P) atTop (𝓝 0) := by
  obtain ⟨hS, htoLp⟩ := memLp_two_tsum_and_toLp_eq hξ hM ha
  have h2 := hasSum_lp_two_of_summable_abs hξ hM ha
  rw [← htoLp] at h2
  exact tendsto_integral_abs_sub_of_hasSum_lp_two h2
    (fun p ↦ coeFn_smul_toLp_ae (hξ p) (a p)) hS.coeFn_toLp

/-- Expectation linearity $\int \left(\sum'_{p \in \mathbb{Z}^2} a_p \xi_p\right) dP =
\sum'_{p \in \mathbb{Z}^2} a_p \int \xi_p \, dP$. -/
theorem integral_tsum_mul_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ}
    (hξ : ∀ p, MemLp (ξ p) 2 P) (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) :
    HasSum (fun p : ℤ × ℤ ↦ a p * ∫ ω, ξ p ω ∂P)
      (∫ ω, (∑' p : ℤ × ℤ, a p * ξ p ω) ∂P) ∧
      ∫ ω, (∑' p : ℤ × ℤ, a p * ξ p ω) ∂P = ∑' p : ℤ × ℤ, a p * ∫ ω, ξ p ω ∂P := by
  obtain ⟨hS, htoLp⟩ := memLp_two_tsum_and_toLp_eq hξ hM ha
  have h2 := hasSum_lp_two_of_summable_abs hξ hM ha
  rw [← htoLp] at h2
  have hint := hasSum_integral_of_hasSum_lp_two h2
  have hterm (p : ℤ × ℤ) : a p * ∫ ω, ξ p ω ∂P = ∫ ω, (a p • (hξ p).toLp (ξ p)) ω ∂P := by
    rw [integral_congr_ae (coeFn_smul_toLp_ae (hξ p) (a p)), integral_const_mul]
  have hlim : ∫ ω, ⇑(hS.toLp (fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω)) ω ∂P =
      ∫ ω, (∑' p : ℤ × ℤ, a p * ξ p ω) ∂P := integral_congr_ae hS.coeFn_toLp
  have hhas : HasSum (fun p : ℤ × ℤ ↦ a p * ∫ ω, ξ p ω ∂P)
      (∫ ω, (∑' p : ℤ × ℤ, a p * ξ p ω) ∂P) := hlim ▸ hint.congr_fun hterm
  exact ⟨hhas, hhas.tsum_eq.symm⟩

/-- Covariance linearity in the left argument for an absolutely summable double series:
$\mathrm{Cov}_P\left(\sum'_{p} a_p \xi_p, Y\right) = \sum'_{p} a_p \mathrm{Cov}_P(\xi_p, Y)$. -/
theorem covariance_tsum_mul_left_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ}
    (hξ : ∀ p, MemLp (ξ p) 2 P) (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    HasSum (fun p : ℤ × ℤ ↦ a p * cov[ξ p, Y; P])
      cov[fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω, Y; P] ∧
      cov[fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω, Y; P] = ∑' p : ℤ × ℤ, a p * cov[ξ p, Y; P] := by
  obtain ⟨hS, htoLp⟩ := memLp_two_tsum_and_toLp_eq hξ hM ha
  have h2 := hasSum_lp_two_of_summable_abs hξ hM ha
  rw [← htoLp] at h2
  have hcov := hasSum_covariance_left_of_hasSum_lp_two h2 hY
  have hterm (p : ℤ × ℤ) :
      a p * cov[ξ p, Y; P] = cov[⇑(a p • (hξ p).toLp (ξ p)), Y; P] := by
    rw [covariance_congr_left (coeFn_smul_toLp_ae (hξ p) (a p)), covariance_const_mul_left]
  have hlim : cov[⇑(hS.toLp (fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω)), Y; P] =
      cov[fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω, Y; P] := covariance_congr_left hS.coeFn_toLp
  have hhas : HasSum (fun p : ℤ × ℤ ↦ a p * cov[ξ p, Y; P])
      cov[fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω, Y; P] := hlim ▸ hcov.congr_fun hterm
  exact ⟨hhas, hhas.tsum_eq.symm⟩

/-- Covariance linearity in the right argument for an absolutely summable double series. -/
theorem covariance_tsum_mul_right_of_summable_abs {ξ : ℤ × ℤ → Ω → ℝ}
    (hξ : ∀ p, MemLp (ξ p) 2 P) (hM : ∃ M : ℝ, ∀ p, ∫ ω, (ξ p ω) ^ 2 ∂P ≤ M)
    {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ |a p|)) {Y : Ω → ℝ} (hY : MemLp Y 2 P) :
    HasSum (fun p : ℤ × ℤ ↦ a p * cov[Y, ξ p; P])
      cov[Y, fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω; P] ∧
      cov[Y, fun ω ↦ ∑' p : ℤ × ℤ, a p * ξ p ω; P] = ∑' p : ℤ × ℤ, a p * cov[Y, ξ p; P] := by
  simpa [covariance_comm] using covariance_tsum_mul_left_of_summable_abs hξ hM ha hY

private lemma IsPlanarStationary.integral_sq_const {ξ : ℤ × ℤ → Ω → ℝ}
    (hξ : IsPlanarStationary ξ P) (p : ℤ × ℤ) :
    ∫ ω, (ξ p ω) ^ 2 ∂P = planarAutocov ξ P (0, 0) + (∫ ω, ξ (0, 0) ω ∂P) ^ 2 := by
  have hvar : Var[ξ p; P] = ∫ ω, (ξ p ω) ^ 2 ∂P - (∫ ω, ξ p ω ∂P) ^ 2 :=
    variance_eq_sub (hξ.memLp p)
  rw [← hξ.planarAutocov_zero_eq_variance p] at hvar
  rw [hξ.integral_eq p] at hvar
  linarith

/-- Absolutely summable planar linear filtering $X_p = \sum'_{q \in \mathbb{Z}^2} \psi_q
\xi_{p - q}$ preserves wide-sense stationarity. -/
theorem IsPlanarStationary.linearFilter {ξ : ℤ × ℤ → Ω → ℝ} (hξ : IsPlanarStationary ξ P)
    {ψ : ℤ × ℤ → ℝ} (hψ : Summable (fun p : ℤ × ℤ ↦ |ψ p|)) :
    IsPlanarStationary (fun p ω ↦ ∑' q : ℤ × ℤ, ψ q * ξ (p - q) ω) P := by
  let M : ℝ := planarAutocov ξ P (0, 0) + (∫ ω, ξ (0, 0) ω ∂P) ^ 2
  have hM (p : ℤ × ℤ) : ∀ q, ∫ ω, (ξ (p - q) ω) ^ 2 ∂P ≤ M := fun q ↦
    (hξ.integral_sq_const (p - q)).le
  have hmemLp (p : ℤ × ℤ) : MemLp (fun ω ↦ ∑' q : ℤ × ℤ, ψ q * ξ (p - q) ω) 2 P :=
    memLp_two_tsum_of_summable_abs (fun q ↦ hξ.memLp (p - q)) ⟨M, hM p⟩ hψ
  refine ⟨hmemLp, fun p ↦ ?_, fun p h ↦ ?_⟩
  · rw [(integral_tsum_mul_of_summable_abs (fun q ↦ hξ.memLp (p - q)) ⟨M, hM p⟩ hψ).2,
      (integral_tsum_mul_of_summable_abs (fun q ↦ hξ.memLp ((0, 0) - q)) ⟨M, hM (0, 0)⟩ hψ).2]
    exact tsum_congr fun q ↦ by rw [hξ.integral_eq (p - q), hξ.integral_eq ((0, 0) - q)]
  · rw [(covariance_tsum_mul_left_of_summable_abs (fun q ↦ hξ.memLp (p - q)) ⟨M, hM p⟩ hψ
      (hmemLp (p - h))).2, (covariance_tsum_mul_left_of_summable_abs (fun q ↦ hξ.memLp (h - q))
      ⟨M, hM h⟩ hψ (hmemLp (0, 0))).2]
    refine tsum_congr fun q ↦ congrArg (ψ q * ·) ?_
    rw [(covariance_tsum_mul_right_of_summable_abs (fun r ↦ hξ.memLp (p - h - r))
      ⟨M, hM (p - h)⟩ hψ (hξ.memLp (p - q))).2, (covariance_tsum_mul_right_of_summable_abs
      (fun r ↦ hξ.memLp ((0, 0) - r)) ⟨M, hM (0, 0)⟩ hψ (hξ.memLp (h - q))).2]
    refine tsum_congr fun r ↦ congrArg (ψ r * ·) ?_
    rw [hξ.cov_eq (p - q) (p - h - r), hξ.cov_eq (h - q) ((0, 0) - r)]
    congr 2; ext <;> dsimp <;> ring

/-- A wide-sense stationary planar field $\xi$ and its absolutely summable linear filter
$X_p = \sum'_{q \in \mathbb{Z}^2} \psi_q \xi_{p - q}$ are jointly wide-sense stationary. -/
theorem IsPlanarStationary.isJointlyPlanarStationary_linearFilter {ξ : ℤ × ℤ → Ω → ℝ}
    (hξ : IsPlanarStationary ξ P) {ψ : ℤ × ℤ → ℝ} (hψ : Summable (fun p : ℤ × ℤ ↦ |ψ p|)) :
    IsJointlyPlanarStationary (fun p ω ↦ ∑' q : ℤ × ℤ, ψ q * ξ (p - q) ω) ξ P := by
  refine ⟨hξ.linearFilter hψ, hξ, fun p h ↦ ?_⟩
  let M : ℝ := planarAutocov ξ P (0, 0) + (∫ ω, ξ (0, 0) ω ∂P) ^ 2
  have hM (u : ℤ × ℤ) : ∀ q, ∫ ω, (ξ (u - q) ω) ^ 2 ∂P ≤ M := fun q ↦
    (hξ.integral_sq_const (u - q)).le
  rw [(covariance_tsum_mul_left_of_summable_abs (fun q ↦ hξ.memLp (p + h - q))
      ⟨M, hM (p + h)⟩ hψ (hξ.memLp p)).2, (covariance_tsum_mul_left_of_summable_abs
      (fun q ↦ hξ.memLp (h - q)) ⟨M, hM h⟩ hψ (hξ.memLp (0, 0))).2]
  refine tsum_congr fun q ↦ congrArg (ψ q * ·) ?_
  rw [hξ.cov_eq (p + h - q) p, hξ.cov_eq (h - q) (0, 0)]
  congr 2; ext <;> dsimp <;> ring

end AbsoluteDoubleSeries

/-! ### Double series of uncorrelated white noise -/

section UnconditionalDoubleSeries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Distinct lattice sites of planar white noise are orthogonal in $L^2(\Omega, P)$. -/
theorem IsPlanarWhiteNoise.inner_toLp_eq_zero [IsProbabilityMeasure P]
    {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} (hε : IsPlanarWhiteNoise ε σSq P)
    {p q : ℤ × ℤ} (hpq : p ≠ q) :
    ⟪(hε.memLp p).toLp (ε p), (hε.memLp q).toLp (ε q)⟫ = 0 := by
  rw [inner_toLp_eq_integral_mul (hε.memLp p) (hε.memLp q)]
  have hcov := hε.cov_eq_zero hpq
  rw [covariance_eq_sub (hε.memLp p) (hε.memLp q), hε.integral_eq_zero p,
    hε.integral_eq_zero q, mul_zero, sub_zero] at hcov
  exact hcov

/-- The squared $L^2(\Omega, P)$ norm of planar white noise at any site equals $\sigma^2$. -/
theorem IsPlanarWhiteNoise.norm_toLp_sq {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) (p : ℤ × ℤ) :
    ‖(hε.memLp p).toLp (ε p)‖ ^ 2 = σSq := by
  rw [norm_sq_toLp_eq_integral_sq (hε.memLp p)]
  exact hε.integral_sq_eq p

variable [IsProbabilityMeasure P]

/-- Summability in $L^2(\Omega, P)$ of $\sum_{p \in \mathbb{Z}^2} a_p \epsilon_p$ for planar
white noise $\epsilon$ and square-summable weights $\sum_p a_p^2 < \infty$. -/
theorem IsPlanarWhiteNoise.summable_lp_two_of_summable_sq {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ (a p) ^ 2)) :
    Summable (fun p : ℤ × ℤ ↦ a p • (hε.memLp p).toLp (ε p)) := by
  refine summable_of_pairwise_inner_eq_zero (fun p q hpq ↦ ?_) ?_
  · simp [inner_smul_left, inner_smul_right, hε.inner_toLp_eq_zero hpq]
  · have hsq : (fun p ↦ ‖a p • (hε.memLp p).toLp (ε p)‖ ^ 2) = fun p ↦ (a p) ^ 2 * σSq := by
      ext p
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hε.norm_toLp_sq]
    exact hsq ▸ ha.mul_right σSq

/-- Unconditional `HasSum` in $L^2(\Omega, P)$ for $\sum_{p \in \mathbb{Z}^2} a_p \epsilon_p$. -/
theorem IsPlanarWhiteNoise.hasSum_lp_two_of_summable_sq {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ (a p) ^ 2)) :
    HasSum (fun p : ℤ × ℤ ↦ a p • (hε.memLp p).toLp (ε p))
      (∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p)) :=
  (hε.summable_lp_two_of_summable_sq ha).hasSum

/-- Order-independence of $L^2(\Omega, P)$ summation of $\sum_{p \in \mathbb{Z}^2} a_p \epsilon_p$
across any enumeration bijection $e : \mathbb{N} \simeq \mathbb{Z} \times \mathbb{Z}$. -/
theorem IsPlanarWhiteNoise.hasSum_lp_two_comp_equiv_of_summable_sq {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ (a p) ^ 2))
    (e : ℕ ≃ ℤ × ℤ) :
    HasSum (fun n ↦ a (e n) • (hε.memLp (e n)).toLp (ε (e n)))
      (∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p)) :=
  (e.hasSum_iff).mpr (hε.hasSum_lp_two_of_summable_sq ha)

/-- Iterated $L^2(\Omega, P)$ sum equality
$\sum_{i \in \mathbb{Z}} \sum_{j \in \mathbb{Z}} a_{i,j} \epsilon_{i,j} =
\sum_{p \in \mathbb{Z}^2} a_p \epsilon_p$. -/
theorem IsPlanarWhiteNoise.tsum_prod_lp_two_of_summable_sq {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ (a p) ^ 2)) :
    (∑' i : ℤ, ∑' j : ℤ, a (i, j) • (hε.memLp (i, j)).toLp (ε (i, j))) =
      ∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p) := by
  have hs := hε.summable_lp_two_of_summable_sq ha
  have hs_row (i : ℤ) : Summable (fun j : ℤ ↦ a (i, j) • (hε.memLp (i, j)).toLp (ε (i, j))) :=
    hs.comp_injective fun j₁ j₂ h ↦ (Prod.mk.inj h).2
  exact (hs.tsum_prod' hs_row).symm

/-- Summability in $L^1(\Omega, P)$ of $\sum_{p \in \mathbb{Z}^2} a_p \epsilon_p$ to the $L^1$
image of the $L^2$ limit. -/
theorem IsPlanarWhiteNoise.summable_lp_one_of_summable_sq {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ (a p) ^ 2)) :
    HasSum (fun p : ℤ × ℤ ↦ a p • ((hε.memLp p).mono_exponent one_le_two).toLp (ε p))
      (((Lp.memLp (∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p))).mono_exponent one_le_two).toLp
        ⇑(∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p))) := by
  have h1 := lpTwoToLpOneCLM.hasSum (hε.hasSum_lp_two_of_summable_sq ha)
  have hlim :
      lpTwoToLpOneCLM (∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p)) =
        ((Lp.memLp (∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p))).mono_exponent one_le_two).toLp
          ⇑(∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p)) := by
    apply Lp.ext
    exact (Filter.EventuallyEq.rfl :
      ⇑(lpTwoToLpOneCLM (∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p))) =ᵐ[P]
        ⇑(∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p))).trans
      ((Lp.memLp _).mono_exponent one_le_two).coeFn_toLp.symm
  rw [hlim] at h1
  refine h1.congr_fun fun p ↦ ?_
  rw [map_smul, lpTwoToLpOneCLM_toLp (hε.memLp p)]

/-- $L^1(\Omega, P)$ convergence of finite partial sums of $\sum_p a_p \epsilon_p$ to the $L^2$
sum representative. -/
theorem IsPlanarWhiteNoise.tendsto_integral_abs_sub_of_summable_sq {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ (a p) ^ 2)) :
    Tendsto (fun s : Finset (ℤ × ℤ) ↦
      ∫ ω, |∑ p ∈ s, a p * ε p ω -
        ⇑(∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p)) ω| ∂P) atTop (𝓝 0) :=
  tendsto_integral_abs_sub_of_hasSum_lp_two (hε.hasSum_lp_two_of_summable_sq ha)
    (fun p ↦ coeFn_smul_toLp_ae (hε.memLp p) (a p)) Filter.EventuallyEq.rfl

/-- Convergence in probability (`TendstoInMeasure`) of finite partial sums of
$\sum_p a_p \epsilon_p$ to the $L^2$ sum representative. -/
theorem IsPlanarWhiteNoise.tendstoInMeasure_of_summable_sq {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ (a p) ^ 2)) :
    TendstoInMeasure P (fun (s : Finset (ℤ × ℤ)) ω ↦ ∑ p ∈ s, a p * ε p ω) atTop
      ⇑(∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p)) :=
  tendstoInMeasure_of_hasSum_lp_two (hε.hasSum_lp_two_of_summable_sq ha)
    (fun p ↦ coeFn_smul_toLp_ae (hε.memLp p) (a p)) Filter.EventuallyEq.rfl

/-- Convergence in probability along any enumeration bijection
$e : \mathbb{N} \simeq \mathbb{Z} \times \mathbb{Z}$ for $\sum_p a_p \epsilon_p$. -/
theorem IsPlanarWhiteNoise.tendstoInMeasure_comp_equiv_of_summable_sq {ε : ℤ × ℤ → Ω → ℝ}
    {σSq : ℝ} (hε : IsPlanarWhiteNoise ε σSq P) {a : ℤ × ℤ → ℝ}
    (ha : Summable (fun p ↦ (a p) ^ 2)) (e : ℕ ≃ ℤ × ℤ) :
    TendstoInMeasure P (fun n ω ↦ ∑ k ∈ Finset.range n, a (e k) * ε (e k) ω) atTop
      ⇑(∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p)) :=
  tendstoInMeasure_comp_equiv_of_hasSum_lp_two (hε.hasSum_lp_two_of_summable_sq ha)
    (fun p ↦ coeFn_smul_toLp_ae (hε.memLp p) (a p)) Filter.EventuallyEq.rfl e

/-- Parseval inner-product formula for two square-summably weighted planar white-noise series in
$L^2(\Omega, P)$:
$\langle \sum'_p a_p \epsilon_p, \sum'_p b_p \epsilon_p \rangle_{L^2} = \sigma^2 \sum'_p a_p b_p$.
-/
theorem IsPlanarWhiteNoise.inner_tsum_lp_two {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) {a b : ℤ × ℤ → ℝ}
    (ha : Summable (fun p ↦ (a p) ^ 2)) (hb : Summable (fun p ↦ (b p) ^ 2)) :
    ⟪∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p),
        ∑' p : ℤ × ℤ, b p • (hε.memLp p).toLp (ε p)⟫ =
      σSq * ∑' p : ℤ × ℤ, a p * b p := by
  have ha' : Summable (fun p ↦ ‖a p • (hε.memLp p).toLp (ε p)‖ ^ 2) :=
    (funext fun p ↦ by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hε.norm_toLp_sq] :
      (fun p ↦ ‖a p • (hε.memLp p).toLp (ε p)‖ ^ 2) = fun p ↦ (a p) ^ 2 * σSq) ▸ ha.mul_right σSq
  have hb' : Summable (fun p ↦ ‖b p • (hε.memLp p).toLp (ε p)‖ ^ 2) :=
    (funext fun p ↦ by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hε.norm_toLp_sq] :
      (fun p ↦ ‖b p • (hε.memLp p).toLp (ε p)‖ ^ 2) = fun p ↦ (b p) ^ 2 * σSq) ▸ hb.mul_right σSq
  rw [inner_tsum_of_pairwise_inner_eq_zero (fun p q hpq ↦ hε.inner_toLp_eq_zero hpq) ha' hb']
  have hcongr :
      (∑' p : ℤ × ℤ, a p * b p * ‖(hε.memLp p).toLp (ε p)‖ ^ 2) =
        ∑' p : ℤ × ℤ, σSq * (a p * b p) :=
    tsum_congr fun p ↦ by rw [hε.norm_toLp_sq]; ring
  rw [hcongr]
  exact tsum_mul_left

/-- Squared $L^2(\Omega, P)$ norm of a square-summably weighted planar white-noise series:
$\|\sum'_p a_p \epsilon_p\|_{L^2}^2 = \sigma^2 \sum'_p a_p^2$. -/
theorem IsPlanarWhiteNoise.norm_sq_tsum_lp_two {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ (a p) ^ 2)) :
    ‖∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p)‖ ^ 2 = σSq * ∑' p : ℤ × ℤ, (a p) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, IsPlanarWhiteNoise.inner_tsum_lp_two hε ha ha]
  exact congrArg (σSq * ·) (tsum_congr fun p ↦ (sq (a p)).symm)

/-- A square-summably weighted planar white-noise series in $L^2(\Omega, P)$ has zero mean. -/
theorem IsPlanarWhiteNoise.integral_tsum_lp_two_eq_zero {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) {a : ℤ × ℤ → ℝ} (ha : Summable (fun p ↦ (a p) ^ 2)) :
    ∫ ω, ⇑(∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p)) ω ∂P = 0 := by
  have hint := hasSum_integral_of_hasSum_lp_two (hε.hasSum_lp_two_of_summable_sq ha)
  have hterm (p : ℤ × ℤ) : ∫ ω, (a p • (hε.memLp p).toLp (ε p)) ω ∂P = 0 := by
    rw [integral_congr_ae (coeFn_smul_toLp_ae (hε.memLp p) (a p)), integral_const_mul,
      hε.integral_eq_zero p, mul_zero]
  simpa [hterm] using hint.tsum_eq.symm

/-- Covariance between two square-summably weighted planar white-noise $L^2(\Omega, P)$ series:
$\mathrm{Cov}_P\left(\sum'_p a_p \epsilon_p, \sum'_p b_p \epsilon_p\right) =
\sigma^2 \sum'_p a_p b_p$. -/
theorem IsPlanarWhiteNoise.covariance_tsum_lp_two {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) {a b : ℤ × ℤ → ℝ}
    (ha : Summable (fun p ↦ (a p) ^ 2)) (hb : Summable (fun p ↦ (b p) ^ 2)) :
    cov[⇑(∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p)),
        ⇑(∑' p : ℤ × ℤ, b p • (hε.memLp p).toLp (ε p)); P] =
      σSq * ∑' p : ℤ × ℤ, a p * b p := by
  let Sa := ∑' p : ℤ × ℤ, a p • (hε.memLp p).toLp (ε p)
  let Sb := ∑' p : ℤ × ℤ, b p • (hε.memLp p).toLp (ε p)
  rw [covariance_eq_sub (Lp.memLp Sa) (Lp.memLp Sb),
    hε.integral_tsum_lp_two_eq_zero ha, hε.integral_tsum_lp_two_eq_zero hb,
    mul_zero, sub_zero]
  have hinner : ⟪Sa, Sb⟫ = ∫ ω, (⇑Sa * ⇑Sb) ω ∂P := by
    rw [L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm _ _)
  rw [← hinner]
  exact IsPlanarWhiteNoise.inner_tsum_lp_two hε ha hb

end UnconditionalDoubleSeries

end Papers.arxiv_2402_01563
