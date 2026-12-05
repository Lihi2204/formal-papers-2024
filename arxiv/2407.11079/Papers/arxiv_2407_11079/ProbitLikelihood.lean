module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu,
   Ya-Feng Liu, Wing-Kin Ma, "One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to
   Amplitude Retrieval Approach", arXiv:2407.11079 (v1), https://arxiv.org/abs/2407.11079.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_11079/README.md.
-/

public import Papers.arxiv_2407_11079.SignalModel
public import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Standard Gaussian Probit Likelihood and One-Bit Maximum-Likelihood Objective

This module formalizes Section II-B of Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu, Ya-Feng Liu, and
Wing-Kin Ma, *"One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to Amplitude
Retrieval Approach"* (`arXiv:2407.11079v1`), under standard Lean axioms:

* Standard Gaussian probability density $\phi(t) = \frac{1}{\sqrt{2\pi}} e^{-t^2/2}$ and cumulative
  distribution function $\Phi(z) = \int_{-\infty}^z \phi(t)\,dt$ (`stdNormalPdf`, `stdNormalCdf`),
  their derivatives, symmetry, and strict monotonicity.
* White Gaussian noise product measure $\mathcal{N}(\bm 0, \sigma^2 \bm I)$ on `Fin M → ℝ`
  (`gaussianNoiseMeasure`) and derivation of the one-bit probit likelihood
  $\mathbb{P}(\mathrm{sgn}(\bm H \bm x + \bm v) = \bm r) =
  \prod_{i=1}^M \Phi(\bm b_i^\top \bm x / \sigma)$ and negative log-likelihood objective
  $f(\bm x) = -\sum_{i=1}^M \log \Phi(\bm b_i^\top \bm x / \sigma)$.
* Discrete ML optimality (`IsMLOptimal`) and attainment of the minimum value `mlMinVal` over the
  binary hypercube $\{-1, 1\}^N$.

## Main declarations

* **Standard Gaussian PDF and CDF**: `Papers.arxiv_2407_11079.stdNormalPdf`,
  `Papers.arxiv_2407_11079.stdNormalCdf`,
  `Papers.arxiv_2407_11079.stdNormalCdf_eq_integral_Iic`,
  `Papers.arxiv_2407_11079.hasDerivAt_stdNormalPdf`,
  `Papers.arxiv_2407_11079.stdNormalCdf_sub_stdNormalCdf`,
  `Papers.arxiv_2407_11079.hasDerivAt_stdNormalCdf`,
  `Papers.arxiv_2407_11079.strictMono_stdNormalCdf`,
  `Papers.arxiv_2407_11079.stdNormalCdf_zero`,
  `Papers.arxiv_2407_11079.stdNormalCdf_neg`.
* **Probit likelihood and ML detection**: `Papers.arxiv_2407_11079.mlTermLoss`,
  `Papers.arxiv_2407_11079.mlObjective`, `Papers.arxiv_2407_11079.gaussianNoiseMeasure`,
  `Papers.arxiv_2407_11079.measureReal_probitObs_eq_prod_stdNormalCdf`,
  `Papers.arxiv_2407_11079.neg_log_measureReal_probitObs_eq_mlObjective`,
  `Papers.arxiv_2407_11079.complexGaussianNoiseMeasure`,
  `Papers.arxiv_2407_11079.map_complexToRealVec_complexGaussianNoiseMeasure`,
  `Papers.arxiv_2407_11079.measureReal_complexProbitObs_eq_prod_stdNormalCdf`,
  `Papers.arxiv_2407_11079.IsMLOptimal`, `Papers.arxiv_2407_11079.mlMinVal`,
  `Papers.arxiv_2407_11079.exists_isMLOptimal`,
  `Papers.arxiv_2407_11079.mlObjective_mlPartition`.

## Source correspondence

`arXiv:2407.11079v1` (`maindraftarxiv.tex`):

* Section II-B: standard Gaussian density/CDF, probit likelihood under
  $\bm v \sim \mathcal{N}(\bm 0, \sigma^2 \bm I)$, and negative log-likelihood ML problem.
* Section III-A: reduction of `mlObjective` on the two-row partition instance.

## Formalization Notes

* In Section II-B (line 496 of `maindraftarxiv.tex`), the inline formula for the standard Gaussian
  cumulative distribution function omits `/2` in the exponent, writing
  $\int_{-\infty}^z \frac{1}{\sqrt{2\pi}} e^{-t^2}\,dt$ while naming it the standard Gaussian CDF
  (and writing $\frac{1}{\sqrt{2\pi}} e^{-t^2/2}$ in Section III-A line 548 and Section III-B line
  633); `unscaledGaussianHalfIntegral_ne_stdNormalCdf_zero` verifies that the unscaled integral at
  $z = 0$ equals $\frac{1}{2\sqrt{2}} \ne \frac{1}{2} = \Phi(0)$.
-/

public section

namespace Papers.arxiv_2407_11079

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### 1. Standard Gaussian density and cumulative distribution function -/

/-- Standard normal probability density function `φ(t) = (2π)^(-1/2) exp(-t² / 2)`. -/
noncomputable def stdNormalPdf (t : ℝ) : ℝ :=
  gaussianPDFReal 0 1 t

/-- Standard normal cumulative distribution function `Φ(z)`. -/
noncomputable def stdNormalCdf (z : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) z

theorem stdNormalPdf_def (t : ℝ) : stdNormalPdf t = gaussianPDFReal 0 1 t := by rfl

theorem stdNormalCdf_def (z : ℝ) : stdNormalCdf z = cdf (gaussianReal 0 1) z := by rfl

/-- Closed form of the standard normal probability density function. -/
theorem stdNormalPdf_eq (t : ℝ) :
    stdNormalPdf t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
  rw [stdNormalPdf_def, TauCeti.Probability.gaussianPDFReal_zero_one, neg_div]

/-- The standard normal density is everywhere strictly positive. -/
theorem stdNormalPdf_pos (t : ℝ) : 0 < stdNormalPdf t := by
  rw [stdNormalPdf_def]
  exact gaussianPDFReal_pos 0 1 t one_ne_zero

/-- The standard normal density is everywhere nonnegative. -/
theorem stdNormalPdf_nonneg (t : ℝ) : 0 ≤ stdNormalPdf t := by
  rw [stdNormalPdf_def]
  exact gaussianPDFReal_nonneg 0 1 t

/-- The standard normal density is an even function. -/
theorem stdNormalPdf_neg (t : ℝ) : stdNormalPdf (-t) = stdNormalPdf t := by
  rw [stdNormalPdf_def, stdNormalPdf_def]
  exact TauCeti.Probability.gaussianPDFReal_zero_neg 1 t

/-- The standard normal density is continuous on `ℝ`. -/
theorem continuous_stdNormalPdf : Continuous stdNormalPdf := by
  have hfun : stdNormalPdf = fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) :=
    funext stdNormalPdf_eq
  rw [hfun]
  fun_prop

/-- The standard normal density is Lebesgue integrable on `ℝ`. -/
theorem integrable_stdNormalPdf : Integrable stdNormalPdf := by
  have hfn : stdNormalPdf = gaussianPDFReal 0 1 := funext stdNormalPdf_def
  rw [hfn]
  exact integrable_gaussianPDFReal 0 1

/-- The derivative of `stdNormalPdf` at `t` is `-t * stdNormalPdf t`. -/
theorem hasDerivAt_stdNormalPdf (t : ℝ) :
    HasDerivAt stdNormalPdf (-t * stdNormalPdf t) t := by
  have h := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t
  have hfn : gaussianPDFReal 0 1 = stdNormalPdf := funext fun u ↦ (stdNormalPdf_def u).symm
  rw [hfn] at h
  convert h using 1
  simp only [sub_zero, NNReal.coe_one, div_one]

/-- Integral representation `Φ(z) = ∫_{(-∞, z]} φ(t) dt` of the standard normal CDF. -/
theorem stdNormalCdf_eq_integral_Iic (z : ℝ) :
    stdNormalCdf z = ∫ t in Set.Iic z, stdNormalPdf t := by
  rw [stdNormalCdf_def, TauCeti.Probability.cdf_gaussianReal_zero_one]
  have hint := TauCeti.Probability.integral_Iic_gaussianPDFReal 0 (v := 1) one_ne_zero z
  have hfn : gaussianPDFReal 0 1 = stdNormalPdf := funext fun u ↦ (stdNormalPdf_def u).symm
  rw [hfn] at hint
  rw [hint]
  simp

/-- Fundamental increment formula for `stdNormalCdf` via the interval integral of
`stdNormalPdf`. -/
theorem stdNormalCdf_sub_stdNormalCdf (a b : ℝ) :
    stdNormalCdf b - stdNormalCdf a = ∫ t in a..b, stdNormalPdf t := by
  rw [stdNormalCdf_def, stdNormalCdf_def, TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  have hint := TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) a b
  have hfn : gaussianPDFReal 0 1 = stdNormalPdf := funext fun u ↦ (stdNormalPdf_def u).symm
  rw [hfn] at hint
  rw [hint]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  ring

/-- The derivative of `stdNormalCdf` at `z` is `stdNormalPdf z`. -/
theorem hasDerivAt_stdNormalCdf (z : ℝ) : HasDerivAt stdNormalCdf (stdNormalPdf z) z := by
  have h := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z
  have hfn : (cdf (gaussianReal 0 1) : ℝ → ℝ) = stdNormalCdf :=
    funext fun u ↦ (stdNormalCdf_def u).symm
  rw [hfn, ← stdNormalPdf_def] at h
  exact h

/-- `stdNormalCdf` is strictly increasing on `ℝ`. -/
theorem strictMono_stdNormalCdf : StrictMono stdNormalCdf := by
  have hfn : stdNormalCdf = cdf (gaussianReal 0 1) := funext stdNormalCdf_def
  rw [hfn]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- `stdNormalCdf` is everywhere strictly positive. -/
theorem stdNormalCdf_pos (z : ℝ) : 0 < stdNormalCdf z := by
  rw [stdNormalCdf_def]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z

/-- `stdNormalCdf` is everywhere strictly less than `1`. -/
theorem stdNormalCdf_lt_one (z : ℝ) : stdNormalCdf z < 1 := by
  rw [stdNormalCdf_def]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z

/-- `stdNormalCdf` equals `1 / 2` at the origin. -/
theorem stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 := by
  rw [stdNormalCdf_def]
  exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero

/-- Reflection symmetry of the standard normal CDF: `Φ(-z) = 1 - Φ(z)`. -/
theorem stdNormalCdf_neg (z : ℝ) : stdNormalCdf (-z) = 1 - stdNormalCdf z := by
  rw [stdNormalCdf_def, stdNormalCdf_def]
  exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg z

/-- `stdNormalCdf` is continuous on `ℝ`. -/
theorem continuous_stdNormalCdf : Continuous stdNormalCdf :=
  continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_stdNormalCdf z).continuousAt

/-! ### 2. Probit negative log-likelihood objective and discrete ML optimality -/

/-- Per-antenna negative log-likelihood term `g_i(x) = -log Φ(b_iᵀ x / σ)`. -/
noncomputable def mlTermLoss {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (i : Fin M) (x : Fin N → ℝ) : ℝ :=
  -Real.log (stdNormalCdf (dotProduct (signedRow H r i) x / σ))

theorem mlTermLoss_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (i : Fin M) (x : Fin N → ℝ) :
    mlTermLoss H r σ i x = -Real.log (stdNormalCdf (dotProduct (signedRow H r i) x / σ)) := by
  rfl

/-- Every per-antenna negative log-likelihood term is strictly positive. -/
theorem mlTermLoss_pos {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (i : Fin M) (x : Fin N → ℝ) :
    0 < mlTermLoss H r σ i x := by
  rw [mlTermLoss_def, neg_pos]
  exact Real.log_neg (stdNormalCdf_pos _) (stdNormalCdf_lt_one _)

/-- Full one-bit ML negative log-likelihood objective `f(x) = ∑ i, g_i(x)`. -/
noncomputable def mlObjective {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin M, mlTermLoss H r σ i x

theorem mlObjective_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (x : Fin N → ℝ) :
    mlObjective H r σ x = ∑ i : Fin M, mlTermLoss H r σ i x := by rfl

/-- The one-bit ML objective is everywhere nonnegative. -/
theorem mlObjective_nonneg {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (x : Fin N → ℝ) :
    0 ≤ mlObjective H r σ x := by
  rw [mlObjective_def]
  exact Finset.sum_nonneg fun i _ ↦ (mlTermLoss_pos H r σ i x).le

/-- White Gaussian noise product measure `𝒩(0, σ² I)` on `Fin M → ℝ`. -/
noncomputable def gaussianNoiseMeasure (M : ℕ) (σ : ℝ) : Measure (Fin M → ℝ) :=
  Measure.pi fun _ : Fin M ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2))

theorem gaussianNoiseMeasure_def (M : ℕ) (σ : ℝ) :
    gaussianNoiseMeasure M σ =
      Measure.pi fun _ : Fin M ↦ gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by rfl

private lemma single_antenna_probit_measureReal {σ : ℝ} (hσ : 0 < σ) (μ : ℝ)
    {ri : ℝ} (hri : ri = -1 ∨ ri = 1) :
    (gaussianReal 0 (Real.toNNReal (σ ^ 2))).real {v : ℝ | signQuantize (μ + v) = ri} =
      stdNormalCdf ((ri * μ) / σ) := by
  let vVar : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hcoe : (vVar : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  have hv : vVar ≠ 0 := by
    intro h0
    have hsq : σ ^ 2 = 0 := by simpa [hcoe] using congrArg NNReal.toReal h0
    nlinarith
  have hsqrt : Real.sqrt (vVar : ℝ) = σ := by rw [hcoe, Real.sqrt_sq hσ.le]
  have _ : NullSingletonClass (gaussianReal 0 vVar) := nullSingletonClass_gaussianReal hv
  rcases hri with rfl | rfl
  · have hset : {v : ℝ | signQuantize (μ + v) = -1} = Set.Iio (-μ) := by
      ext v
      simp only [Set.mem_ofPred_eq, signQuantize_eq_neg_one_iff, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    rw [hset, measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal 0 vVar)),
      ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv (-μ), hsqrt,
      ← stdNormalCdf_def]
    congr 1
    ring
  · have hset : {v : ℝ | signQuantize (μ + v) = 1} = Set.Ici (-μ) := by
      ext v
      simp only [Set.mem_ofPred_eq, signQuantize_eq_one_iff, Set.mem_Ici]
      constructor <;> intro h <;> linarith
    rw [hset, ← measureReal_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 vVar)),
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv (-μ), hsqrt,
      ← stdNormalCdf_def]
    congr 1
    ring

/-- Under white Gaussian noise `v ~ 𝒩(0, σ² I)` with `0 < σ`, the likelihood of observing a binary
vector `r ∈ {-1, 1}^M` from `probitObs H x v` equals `∏ i, Φ(b_iᵀ x / σ)`. -/
theorem measureReal_probitObs_eq_prod_stdNormalCdf {M N : ℕ}
    (H : Matrix (Fin M) (Fin N) ℝ) {r : Fin M → ℝ} (hr : IsBinaryVec r)
    {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ) :
    (gaussianNoiseMeasure M σ).real {v : Fin M → ℝ | probitObs H x v = r} =
      ∏ i : Fin M, stdNormalCdf (dotProduct (signedRow H r i) x / σ) := by
  have hrect : {v : Fin M → ℝ | probitObs H x v = r} =
      Set.univ.pi fun i : Fin M ↦ {vi : ℝ | signQuantize (H.mulVec x i + vi) = r i} := by
    ext v
    simp [funext_iff]
  rw [gaussianNoiseMeasure_def, hrect, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def,
    single_antenna_probit_measureReal hσ (H.mulVec x i) (isBinaryVec_iff.mp hr i),
    dotProduct_signedRow]

/-- Under white Gaussian noise `v ~ 𝒩(0, σ² I)` with `0 < σ` and binary observations
`r ∈ {-1, 1}^M`, the negative log-likelihood `-log ℙ(probitObs H x v = r)` equals
`mlObjective H r σ x`. -/
theorem neg_log_measureReal_probitObs_eq_mlObjective {M N : ℕ}
    (H : Matrix (Fin M) (Fin N) ℝ) {r : Fin M → ℝ} (hr : IsBinaryVec r)
    {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ) :
    -Real.log ((gaussianNoiseMeasure M σ).real {v : Fin M → ℝ | probitObs H x v = r}) =
      mlObjective H r σ x := by
  rw [measureReal_probitObs_eq_prod_stdNormalCdf H hr hσ x,
    Real.log_prod fun i _ ↦ (stdNormalCdf_pos _).ne', ← Finset.sum_neg_distrib, mlObjective_def]
  rfl

/-- Circularly symmetric complex white Gaussian noise measure `𝒞𝒩(0, σ̃² I)` on
`Fin Mtilde → ℂ`, with independent real and imaginary parts distributed as `𝒩(0, σ̃² / 2)`. -/
noncomputable def complexGaussianNoiseMeasure (Mtilde : ℕ) (σTilde : ℝ) :
    Measure (Fin Mtilde → ℂ) :=
  let μR := gaussianReal 0 (Real.toNNReal (σTilde ^ 2 / 2))
  Measure.pi fun _ : Fin Mtilde ↦
    (μR.prod μR).map (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ)

theorem complexGaussianNoiseMeasure_def (Mtilde : ℕ) (σTilde : ℝ) :
    complexGaussianNoiseMeasure Mtilde σTilde =
      Measure.pi fun _ : Fin Mtilde ↦
        ((gaussianReal 0 (Real.toNNReal (σTilde ^ 2 / 2))).prod
          (gaussianReal 0 (Real.toNNReal (σTilde ^ 2 / 2)))).map
            (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) := by rfl

private lemma measurable_complexToRealVec (K : ℕ) :
    Measurable (complexToRealVec (K := K)) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  cases j with
  | inl i =>
    have hfun : (fun v : Fin K → ℂ ↦ complexToRealVec v (Sum.inl i)) = fun v ↦ (v i).re := by
      ext v; exact complexToRealVec_inl v i
    rw [hfun]
    exact Complex.continuous_re.measurable.comp (measurable_pi_apply i)
  | inr i =>
    have hfun : (fun v : Fin K → ℂ ↦ complexToRealVec v (Sum.inr i)) = fun v ↦ (v i).im := by
      ext v; exact complexToRealVec_inr v i
    rw [hfun]
    exact Complex.continuous_im.measurable.comp (measurable_pi_apply i)

/-- Pushing `complexGaussianNoiseMeasure Mtilde σTilde` forward by `complexToRealVec` yields the
real white Gaussian product measure `𝒩(0, (σ̃ / √2)² I)` on `Fin Mtilde ⊕ Fin Mtilde → ℝ`. -/
theorem map_complexToRealVec_complexGaussianNoiseMeasure (Mtilde : ℕ) (σTilde : ℝ) :
    (complexGaussianNoiseMeasure Mtilde σTilde).map complexToRealVec =
      Measure.pi fun _ : Fin Mtilde ⊕ Fin Mtilde ↦
        gaussianReal 0 (Real.toNNReal ((realNoiseStd σTilde) ^ 2)) := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_complexToRealVec Mtilde) (MeasurableSet.univ_pi hs)]
  have hpre : complexToRealVec ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i : Fin Mtilde ↦
        (Complex.equivRealProdCLM : ℂ → ℝ × ℝ) ⁻¹' (s (Sum.inl i) ×ˢ s (Sum.inr i)) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h i
      exact ⟨by simpa [complexToRealVec_inl] using h (Sum.inl i),
        by simpa [complexToRealVec_inr] using h (Sum.inr i)⟩
    · intro h j
      cases j with
      | inl i => simpa [complexToRealVec_inl] using (h i).1
      | inr i => simpa [complexToRealVec_inr] using (h i).2
  let μ1 : Measure ℝ := gaussianReal 0 (Real.toNNReal (realNoiseStd σTilde ^ 2))
  have hrhs :
      (∏ j : Fin Mtilde ⊕ Fin Mtilde, μ1 (s j)) =
        ∏ i : Fin Mtilde, μ1 (s (Sum.inl i)) * μ1 (s (Sum.inr i)) := by
    rw [Fintype.prod_sum_type, Finset.prod_mul_distrib]
  rw [hpre, complexGaussianNoiseMeasure_def, Measure.pi_pi]
  refine Eq.trans ?_ hrhs.symm
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmeasProd : MeasurableSet (s (Sum.inl i) ×ˢ s (Sum.inr i)) :=
    (hs (Sum.inl i)).prod (hs (Sum.inr i))
  have hmeasPre :
      MeasurableSet
        ((Complex.equivRealProdCLM : ℂ → ℝ × ℝ) ⁻¹' (s (Sum.inl i) ×ˢ s (Sum.inr i))) :=
    hmeasProd.preimage Complex.equivRealProdCLM.continuous.measurable
  rw [Measure.map_apply Complex.equivRealProdCLM.symm.continuous.measurable hmeasPre]
  have hpre2 : (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) ⁻¹'
      ((Complex.equivRealProdCLM : ℂ → ℝ × ℝ) ⁻¹' (s (Sum.inl i) ×ˢ s (Sum.inr i))) =
      s (Sum.inl i) ×ˢ s (Sum.inr i) := by
    ext p
    simp
  rw [hpre2, Measure.prod_prod]
  dsimp only [μ1]
  rw [realNoiseStd_sq]

/-- Exact probit likelihood of the complex one-bit MIMO observation under circularly symmetric
complex Gaussian noise `ṽ ~ 𝒞𝒩(0, σ̃² I)` with `0 < σ̃` and QPSK-quantized output `r̃`. -/
theorem measureReal_complexProbitObs_eq_prod_stdNormalCdf {Mtilde Ntilde : ℕ}
    (HTilde : Matrix (Fin Mtilde) (Fin Ntilde) ℂ) {rTilde : Fin Mtilde → ℂ}
    (hr : IsQpskVec rTilde) {σTilde : ℝ} (hσ : 0 < σTilde) (xTilde : Fin Ntilde → ℂ) :
    (complexGaussianNoiseMeasure Mtilde σTilde).real
        {vTilde : Fin Mtilde → ℂ | vecComplexQuantize (HTilde.mulVec xTilde + vTilde) = rTilde} =
      ∏ i : Fin Mtilde ⊕ Fin Mtilde,
        stdNormalCdf
          (dotProduct
            (fun j : Fin Ntilde ⊕ Fin Ntilde ↦
              complexToRealVec rTilde i * complexToRealMatrix HTilde i j)
            (complexToRealVec xTilde) / realNoiseStd σTilde) := by
  let σ := realNoiseStd σTilde
  have hσReal : 0 < σ := realNoiseStd_pos hσ
  let H := complexToRealMatrix HTilde
  let r := complexToRealVec rTilde
  let x := complexToRealVec xTilde
  have hrBin : ∀ i : Fin Mtilde ⊕ Fin Mtilde, r i = -1 ∨ r i = 1 :=
    isBinaryVec_iff.mp ((isQpskVec_iff_isBinaryVec_complexToRealVec rTilde).mp hr)
  let rect : Set (Fin Mtilde ⊕ Fin Mtilde → ℝ) :=
    Set.univ.pi fun i ↦ {vi : ℝ | signQuantize (H.mulVec x i + vi) = r i}
  have hset :
      {vTilde : Fin Mtilde → ℂ | vecComplexQuantize (HTilde.mulVec xTilde + vTilde) = rTilde} =
        complexToRealVec ⁻¹' rect := by
    ext vTilde
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, rect, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · intro heq i
      have hq : complexToRealVec (vecComplexQuantize (HTilde.mulVec xTilde + vTilde)) =
          complexToRealVec rTilde := congrArg complexToRealVec heq
      rw [complexToRealVec_vecComplexQuantize, complexToRealVec_signal] at hq
      have hqi := congrFun hq i
      simpa only [vecSign_apply, Pi.add_apply] using hqi
    · intro hpi
      have hq : complexToRealVec (vecComplexQuantize (HTilde.mulVec xTilde + vTilde)) =
          complexToRealVec rTilde := by
        rw [complexToRealVec_vecComplexQuantize, complexToRealVec_signal]
        ext i
        simpa only [vecSign_apply, Pi.add_apply] using hpi i
      funext i
      apply Complex.ext
      · simpa only [vecComplexQuantize_apply, complexQuantize_re, complexToRealVec_inl] using
          congrFun hq (Sum.inl i)
      · simpa only [vecComplexQuantize_apply, complexQuantize_im, complexToRealVec_inr] using
          congrFun hq (Sum.inr i)
  have hmeasRect : MeasurableSet rect := by
    refine MeasurableSet.univ_pi fun i ↦ ?_
    rcases hrBin i with hneg | hpos
    · have hs : {vi : ℝ | signQuantize (H.mulVec x i + vi) = r i} = Set.Iio (-(H.mulVec x i)) := by
        ext vi; rw [hneg]; simp only [Set.mem_ofPred_eq, signQuantize_eq_neg_one_iff, Set.mem_Iio]
        constructor <;> intro h <;> linarith
      rw [hs]; exact measurableSet_Iio
    · have hs : {vi : ℝ | signQuantize (H.mulVec x i + vi) = r i} = Set.Ici (-(H.mulVec x i)) := by
        ext vi; rw [hpos]; simp only [Set.mem_ofPred_eq, signQuantize_eq_one_iff, Set.mem_Ici]
        constructor <;> intro h <;> linarith
      rw [hs]; exact measurableSet_Ici
  rw [hset, measureReal_def,
    ← Measure.map_apply (measurable_complexToRealVec Mtilde) hmeasRect,
    map_complexToRealVec_complexGaussianNoiseMeasure, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, single_antenna_probit_measureReal hσReal (H.mulVec x i) (hrBin i)]
  congr 2
  simp only [dotProduct, Matrix.mulVec, r, H, x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Verification of the Section II-B inline exponent discrepancy: integrating
`(2π)^(-1/2) exp(-t²)` on `(-∞, 0]` yields `(2√2)⁻¹ ≠ 1 / 2 = Φ(0)`. -/
theorem unscaledGaussianHalfIntegral_ne_stdNormalCdf_zero :
    (∫ t in Set.Iic (0 : ℝ), (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2)) ≠
      stdNormalCdf 0 := by
  have hsub : (∫ t in Set.Iic (0 : ℝ), (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2)) =
      (Real.sqrt 2)⁻¹ * ∫ u in Set.Iic (0 : ℝ), stdNormalPdf u := by
    have hv : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := rfl
    have hint := TauCeti.Probability.integral_Iic_gaussianPDFReal 0 (v := (1 / 2 : ℝ≥0))
      (by norm_num) 0
    have hpdf : (fun t : ℝ ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) t) =
        fun t : ℝ ↦ Real.sqrt 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2)) := by
      ext t
      rw [gaussianPDFReal_def, hv]
      dsimp only
      have hmul : 2 * Real.pi * (1 / 2 : ℝ) = (2 * Real.pi) / 2 := by ring
      have hexp : -(t - 0) ^ 2 / (2 * (1 / 2 : ℝ)) = -t ^ 2 := by ring
      rw [hmul, Real.sqrt_div (by positivity), inv_div, hexp]
      ring
    rw [hpdf, integral_const_mul] at hint
    simp only [sub_zero, zero_div, TauCeti.Real.erf_zero, add_zero] at hint
    rw [← stdNormalCdf_eq_integral_Iic, stdNormalCdf_zero]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    apply mul_left_cancel₀ hsqrt2
    rw [hint, ← mul_assoc, mul_inv_cancel₀ hsqrt2, one_mul]
  rw [hsub, ← stdNormalCdf_eq_integral_Iic, stdNormalCdf_zero]
  intro heq
  have hinv : (Real.sqrt 2)⁻¹ = 1 := by linarith
  have hsq2 : Real.sqrt 2 = 1 := inv_eq_one.mp hinv
  have h2 : (2 : ℝ) = 1 := by
    have h := congrArg (fun u : ℝ ↦ u ^ 2) hsq2
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  norm_num at h2

/-- Optimality predicate for the one-bit ML detection problem over `{-1, 1}^N`. -/
def IsMLOptimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (xStar : Fin N → ℝ) : Prop :=
  IsBinaryVec xStar ∧ ∀ x : Fin N → ℝ, IsBinaryVec x →
    mlObjective H r σ xStar ≤ mlObjective H r σ x

theorem isMLOptimal_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {xStar : Fin N → ℝ} :
    IsMLOptimal H r σ xStar ↔
      IsBinaryVec xStar ∧ ∀ x : Fin N → ℝ, IsBinaryVec x →
        mlObjective H r σ xStar ≤ mlObjective H r σ x := by
  rfl

/-- Minimum value of the one-bit ML objective over the binary hypercube `{-1, 1}^N`. -/
noncomputable def mlMinVal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) : ℝ :=
  (binaryVecFinset N).inf' (binaryVecFinset_nonempty N) (mlObjective H r σ)

theorem mlMinVal_def {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (σ : ℝ) :
    mlMinVal H r σ =
      (binaryVecFinset N).inf' (binaryVecFinset_nonempty N) (mlObjective H r σ) := by rfl

/-- `mlMinVal` lower-bounds `mlObjective` on every binary vector. -/
theorem mlMinVal_le_of_isBinaryVec {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {x : Fin N → ℝ} (hx : IsBinaryVec x) :
    mlMinVal H r σ ≤ mlObjective H r σ x := by
  rw [mlMinVal_def]
  exact Finset.inf'_le _ (mem_binaryVecFinset_iff.mpr hx)

/-- The one-bit ML detection problem attains its minimum value `mlMinVal` at a binary vector. -/
theorem exists_isMLOptimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) :
    ∃ xStar : Fin N → ℝ,
      IsMLOptimal H r σ xStar ∧ mlObjective H r σ xStar = mlMinVal H r σ := by
  obtain ⟨xStar, hxStarMem, hxStarObj⟩ :=
    Finset.exists_mem_eq_inf' (binaryVecFinset_nonempty N) (mlObjective H r σ)
  have hxBin : IsBinaryVec xStar := mem_binaryVecFinset_iff.mp hxStarMem
  refine ⟨xStar, isMLOptimal_iff.mpr ⟨hxBin, fun x hx ↦ ?_⟩, hxStarObj.symm⟩
  rw [← hxStarObj]
  exact mlMinVal_le_of_isBinaryVec hx

/-- A vector is ML-optimal iff it is binary and its objective equals `mlMinVal`. -/
theorem isMLOptimal_iff_mlObjective_eq_mlMinVal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {xStar : Fin N → ℝ} :
    IsMLOptimal H r σ xStar ↔ IsBinaryVec xStar ∧ mlObjective H r σ xStar = mlMinVal H r σ := by
  rw [isMLOptimal_iff]
  constructor
  · rintro ⟨hxStar, hmin⟩
    refine ⟨hxStar, le_antisymm ?_ (mlMinVal_le_of_isBinaryVec hxStar)⟩
    obtain ⟨y, hyOpt, hyVal⟩ := exists_isMLOptimal H r σ
    rw [← hyVal]
    exact hmin y (isMLOptimal_iff.mp hyOpt).1
  · rintro ⟨hxStar, hval⟩
    refine ⟨hxStar, fun x hx ↦ ?_⟩
    rw [hval]
    exact mlMinVal_le_of_isBinaryVec hx

/-- Explicit evaluation of `mlObjective` on the two-row partition reduction instance with
`σ = 1`. -/
theorem mlObjective_mlPartition {n : ℕ} (w : Fin n → ℝ) (x : Fin n → ℝ) :
    mlObjective (mlPartitionH w) mlPartitionR 1 x =
      -Real.log (stdNormalCdf (dotProduct w x)) -
        Real.log (stdNormalCdf (-dotProduct w x)) := by
  rw [mlObjective_def, Fin.sum_univ_two, mlTermLoss_def, mlTermLoss_def,
    dotProduct_signedRow_mlPartition_zero, dotProduct_signedRow_mlPartition_one,
    div_one, div_one, sub_eq_add_neg]

end Papers.arxiv_2407_11079
