module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Levi, "A Simple Model of Inference
   Scaling Laws", arXiv:2410.16377 (v1), https://arxiv.org/abs/2410.16377. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.SpecialFunctions.GammaRatio
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Beta Failure-Probability Model for Inference Scaling Laws

This module formalizes the Beta-distributed failure-probability model for repeated-sampling
inference (`pass@k`) and inference loss (`\mathcal{L}_{\mathrm{inference}}(k)`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_16377.betaMoment`, `Papers.arxiv_2410_16377.betaPassAtK`,
  `Papers.arxiv_2410_16377.inferenceLoss`, `Papers.arxiv_2410_16377.asympPassAtK`,
  `Papers.arxiv_2410_16377.asympInferenceLoss`: $k$-th moment of $\mathrm{Beta}(\alpha, \beta)$,
  coverage (`pass@k`), inference loss, and their large-$k$ power-law approximations.
- `Papers.arxiv_2410_16377.integrableOn_rpow_mul_betaPDFReal`,
  `Papers.arxiv_2410_16377.betaMoment_eq_gamma`,
  `Papers.arxiv_2410_16377.betaMoment_eq_gamma_ratio`,
  `Papers.arxiv_2410_16377.betaMoment_zero`,
  `Papers.arxiv_2410_16377.betaMoment_natCast_eq_prod`,
  `Papers.arxiv_2410_16377.betaPassAtK_eq_gamma`,
  `Papers.arxiv_2410_16377.inferenceLoss_eq_gamma`,
  `Papers.arxiv_2410_16377.betaPassAtK_add_inferenceLoss`: exact Gamma-function and finite-product
  identities for `betaMoment`, `betaPassAtK`, and `inferenceLoss`.
- `Papers.arxiv_2410_16377.tendsto_Gamma_add_div_Gamma_add_mul_rpow`,
  `Papers.arxiv_2410_16377.isEquivalent_Gamma_add_div_Gamma_add_rpow`,
  `Papers.arxiv_2410_16377.inferenceLoss_isEquivalent_atTop`,
  `Papers.arxiv_2410_16377.inferenceLoss_nat_isEquivalent_atTop`,
  `Papers.arxiv_2410_16377.tendsto_inferenceLoss_atTop`,
  `Papers.arxiv_2410_16377.tendsto_inferenceLoss_nat_atTop`,
  `Papers.arxiv_2410_16377.tendsto_betaPassAtK_atTop`,
  `Papers.arxiv_2410_16377.tendsto_betaPassAtK_nat_atTop`,
  `Papers.arxiv_2410_16377.tendsto_log_inferenceLoss_div_log_atTop`: large-$k$ power-law
  scaling, limits, and log--log slope $-\beta$.
- `Papers.arxiv_2410_16377.strictAntiOn_inferenceLoss_in_k`,
  `Papers.arxiv_2410_16377.strictMonoOn_betaPassAtK_in_k`,
  `Papers.arxiv_2410_16377.strictAntiOn_inferenceLoss_in_beta`,
  `Papers.arxiv_2410_16377.strictMonoOn_betaPassAtK_in_beta`: strict monotonicity in trial count
  $k$ and tail exponent $\beta$.
- `Papers.arxiv_2410_16377.betaMean`, `Papers.arxiv_2410_16377.betaVariance`,
  `Papers.arxiv_2410_16377.betaMoment_one`, `Papers.arxiv_2410_16377.betaMean_gt_half_iff`,
  `Papers.arxiv_2410_16377.betaMean_lt_half_iff`,
  `Papers.arxiv_2410_16377.betaVariance_eq_moment`,
  `Papers.arxiv_2410_16377.betaVariance_eq_mean_concentration`,
  `Papers.arxiv_2410_16377.strictAntiOn_betaVariance_concentration`: mean and variance
  interpretability in terms of difficulty balance and concentration $\nu = \alpha + \beta$.
- `Papers.arxiv_2410_16377.difficultyDensity`,
  `Papers.arxiv_2410_16377.laplaceDifficultyTransform`,
  `Papers.arxiv_2410_16377.laplaceDifficultyTransform_eq_betaMoment`,
  `Papers.arxiv_2410_16377.betaPassAtK_eq_laplace`,
  `Papers.arxiv_2410_16377.difficultyDensity_unique_of_betaPassAtK_eq`,
  `Papers.arxiv_2410_16377.difficultyDensity_eq_of_betaPassAtK_eq`: logarithmic-difficulty
  Laplace transform representation and uniqueness via Lerch's theorem.
- `Papers.arxiv_2410_16377.llama3_8B_beta_witness`,
  `Papers.arxiv_2410_16377.gemma_2B_beta_witness`,
  `Papers.arxiv_2410_16377.pythia_2_8B_beta_witness`,
  `Papers.arxiv_2410_16377.llmBenchmarks_betaMean_ordering`,
  `Papers.arxiv_2410_16377.gemma_2B_asymp_ratio_llama3_8B`: concrete LLM benchmark parameter
  witnesses and cross-model scaling comparisons.

## Source correspondence

From `main.tex` (`arXiv:2410.16377v1`, Sections 3.2 and 3.2.1,
lines 263--396):

- Section 3.2, Equation (6) (Beta PDF, `pass@k` moment integral, exact Gamma ratio,
  and large-$k$ asymptotic): `betaMoment`, `betaPassAtK`, `asympPassAtK`,
  `integrableOn_rpow_mul_betaPDFReal`, `betaMoment_eq_gamma`, `betaMoment_eq_gamma_ratio`,
  `betaMoment_zero`, `betaMoment_natCast_eq_prod`, `betaPassAtK_eq_gamma`,
  `tendsto_Gamma_add_div_Gamma_add_mul_rpow`, `isEquivalent_Gamma_add_div_Gamma_add_rpow`,
  `tendsto_betaPassAtK_atTop`, `tendsto_betaPassAtK_nat_atTop`, `strictMonoOn_betaPassAtK_in_k`,
  `strictMonoOn_betaPassAtK_in_beta`.
- Section 3.2, Equation (7) (inference loss $\mathcal{L}_{\mathrm{inference}}(k)$, exact
  Gamma ratio, and power-law decay): `inferenceLoss`, `asympInferenceLoss`,
  `inferenceLoss_eq_gamma`, `betaPassAtK_add_inferenceLoss`, `inferenceLoss_isEquivalent_atTop`,
  `inferenceLoss_nat_isEquivalent_atTop`, `tendsto_inferenceLoss_atTop`,
  `tendsto_inferenceLoss_nat_atTop`, `tendsto_log_inferenceLoss_div_log_atTop`,
  `strictAntiOn_inferenceLoss_in_k`, `strictAntiOn_inferenceLoss_in_beta`.
- Section 3.2.1 (Interpretability: mean $\alpha / (\alpha + \beta)$, concentration
  $\alpha + \beta$, and Laplace transform under $\sigma = \log(1 / p)$): `betaMean`,
  `betaVariance`, `betaMoment_one`, `betaMean_gt_half_iff`, `betaMean_lt_half_iff`,
  `betaVariance_eq_moment`, `betaVariance_eq_mean_concentration`,
  `strictAntiOn_betaVariance_concentration`, `difficultyDensity`, `laplaceDifficultyTransform`,
  `laplaceDifficultyTransform_eq_betaMoment`, `betaPassAtK_eq_laplace`,
  `difficultyDensity_unique_of_betaPassAtK_eq`, `difficultyDensity_eq_of_betaPassAtK_eq`.
- Figures 1 and 2 (fitted LLM curves on MATH for Llama-3-8B, Gemma-2B, and Pythia-2.8B):
  `llama3_8B_beta_witness`, `gemma_2B_beta_witness`, `pythia_2_8B_beta_witness`,
  `llmBenchmarks_betaMean_ordering`, `gemma_2B_asymp_ratio_llama3_8B`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped BigOperators Real

namespace Papers.arxiv_2410_16377

/-! ### Core Definitions -/

/-- The $k$-th raw moment $\int_0^1 p^k \, \mathrm{Beta}(\alpha, \beta; p)\, \mathrm{d}p$ of
the Beta failure-probability distribution on $(0, 1)$. -/
noncomputable def betaMoment (α β k : ℝ) : ℝ :=
  ∫ p in Set.Ioo (0 : ℝ) 1, p ^ k * ProbabilityTheory.betaPDFReal α β p

/-- Definitional unfolding of `betaMoment`. -/
theorem betaMoment_def (α β k : ℝ) :
    betaMoment α β k =
      ∫ p in Set.Ioo (0 : ℝ) 1, p ^ k * ProbabilityTheory.betaPDFReal α β p :=
  rfl

/-- Expected coverage (`pass@k`) with maximal success asymptote `A` under a
$\mathrm{Beta}(\alpha, \beta)$ failure-probability distribution:
`A * (1 - betaMoment α β k)`. -/
noncomputable def betaPassAtK (A α β k : ℝ) : ℝ :=
  A * (1 - betaMoment α β k)

/-- Definitional unfolding of `betaPassAtK`. -/
theorem betaPassAtK_def (A α β k : ℝ) :
    betaPassAtK A α β k = A * (1 - betaMoment α β k) :=
  rfl

/-- Zero-ceiling vanishing of `betaPassAtK`. -/
@[simp]
theorem betaPassAtK_zero_left (α β k : ℝ) : betaPassAtK 0 α β k = 0 := by
  simp [betaPassAtK_def]

/-- Expected inference loss `A * betaMoment α β k` over `k` independent trials under a
$\mathrm{Beta}(\alpha, \beta)$ failure-probability distribution. -/
noncomputable def inferenceLoss (A α β k : ℝ) : ℝ :=
  A * betaMoment α β k

/-- Definitional unfolding of `inferenceLoss`. -/
theorem inferenceLoss_def (A α β k : ℝ) :
    inferenceLoss A α β k = A * betaMoment α β k :=
  rfl

/-- Zero-ceiling vanishing of `inferenceLoss`. -/
@[simp]
theorem inferenceLoss_zero_left (α β k : ℝ) : inferenceLoss 0 α β k = 0 := by
  simp [inferenceLoss_def]

/-- Large-$k$ power-law approximation to `betaPassAtK`:
`A * (1 - (Real.Gamma β / ProbabilityTheory.beta α β) * k ^ (-β))`. -/
noncomputable def asympPassAtK (A α β k : ℝ) : ℝ :=
  A * (1 - (Real.Gamma β / ProbabilityTheory.beta α β) * k ^ (-β))

/-- Definitional unfolding of `asympPassAtK`. -/
theorem asympPassAtK_def (A α β k : ℝ) :
    asympPassAtK A α β k = A * (1 - (Real.Gamma β / ProbabilityTheory.beta α β) * k ^ (-β)) :=
  rfl

/-- Zero-ceiling vanishing of `asympPassAtK`. -/
@[simp]
theorem asympPassAtK_zero_left (α β k : ℝ) : asympPassAtK 0 α β k = 0 := by
  simp [asympPassAtK_def]

/-- Large-$k$ power-law approximation to `inferenceLoss`:
`A * (Real.Gamma β / ProbabilityTheory.beta α β) * k ^ (-β)`. -/
noncomputable def asympInferenceLoss (A α β k : ℝ) : ℝ :=
  A * (Real.Gamma β / ProbabilityTheory.beta α β) * k ^ (-β)

/-- Definitional unfolding of `asympInferenceLoss`. -/
theorem asympInferenceLoss_def (A α β k : ℝ) :
    asympInferenceLoss A α β k = A * (Real.Gamma β / ProbabilityTheory.beta α β) * k ^ (-β) :=
  rfl

/-- Zero-ceiling vanishing of `asympInferenceLoss`. -/
@[simp]
theorem asympInferenceLoss_zero_left (α β k : ℝ) : asympInferenceLoss 0 α β k = 0 := by
  simp [asympInferenceLoss_def]

/-- Mean $\alpha / (\alpha + \beta)$ of the $\mathrm{Beta}(\alpha, \beta)$ distribution. -/
noncomputable def betaMean (α β : ℝ) : ℝ :=
  α / (α + β)

/-- Definitional unfolding of `betaMean`. -/
theorem betaMean_def (α β : ℝ) : betaMean α β = α / (α + β) :=
  rfl

/-- Zero-first-parameter vanishing of `betaMean`. -/
@[simp]
theorem betaMean_zero_left (β : ℝ) : betaMean 0 β = 0 := by
  simp [betaMean_def]

/-- Equal-parameter symmetry `betaMean α α = 1 / 2` for `α ≠ 0`. -/
@[simp]
theorem betaMean_self {α : ℝ} (hα : α ≠ 0) : betaMean α α = 1 / 2 := by
  rw [betaMean_def, ← two_mul, div_mul_cancel_right₀ hα]
  norm_num

/-- Variance $\alpha \beta / ((\alpha + \beta)^2 (\alpha + \beta + 1))$ of the
$\mathrm{Beta}(\alpha, \beta)$ distribution. -/
noncomputable def betaVariance (α β : ℝ) : ℝ :=
  α * β / ((α + β) ^ 2 * (α + β + 1))

/-- Definitional unfolding of `betaVariance`. -/
theorem betaVariance_def (α β : ℝ) :
    betaVariance α β = α * β / ((α + β) ^ 2 * (α + β + 1)) :=
  rfl

/-- Zero-first-parameter vanishing of `betaVariance`. -/
@[simp]
theorem betaVariance_zero_left (β : ℝ) : betaVariance 0 β = 0 := by
  simp [betaVariance_def]

/-- Zero-second-parameter vanishing of `betaVariance`. -/
@[simp]
theorem betaVariance_zero_right (α : ℝ) : betaVariance α 0 = 0 := by
  simp [betaVariance_def]

/-- Induced probability density function on logarithmic difficulty $\sigma = \log(1 / p) > 0$:
`Real.exp (-α * σ) * (1 - Real.exp (-σ)) ^ (β - 1) / ProbabilityTheory.beta α β` for `0 < σ`, and
`0` otherwise. -/
noncomputable def difficultyDensity (α β σ : ℝ) : ℝ :=
  if 0 < σ then
    Real.exp (-α * σ) * (1 - Real.exp (-σ)) ^ (β - 1) / ProbabilityTheory.beta α β
  else 0

/-- Definitional unfolding of `difficultyDensity`. -/
theorem difficultyDensity_def (α β σ : ℝ) :
    difficultyDensity α β σ =
      if 0 < σ then
        Real.exp (-α * σ) * (1 - Real.exp (-σ)) ^ (β - 1) / ProbabilityTheory.beta α β
      else 0 :=
  rfl

/-- Evaluation of `difficultyDensity` at positive logarithmic difficulty `0 < σ`. -/
@[simp]
theorem difficultyDensity_of_pos {α β σ : ℝ} (hσ : 0 < σ) :
    difficultyDensity α β σ =
      Real.exp (-α * σ) * (1 - Real.exp (-σ)) ^ (β - 1) / ProbabilityTheory.beta α β := by
  rw [difficultyDensity_def, ite_eq_left hσ]

/-- Vanishing of `difficultyDensity` at nonpositive `σ ≤ 0`. -/
@[simp]
theorem difficultyDensity_of_nonpos {α β σ : ℝ} (hσ : σ ≤ 0) :
    difficultyDensity α β σ = 0 := by
  rw [difficultyDensity_def, ite_eq_right (fun h ↦ (h.not_ge hσ).elim)]

/-- Laplace transform $\int_0^\infty e^{-\sigma k} f(\sigma)\, \mathrm{d}\sigma$ of the
logarithmic difficulty density `difficultyDensity α β`. -/
noncomputable def laplaceDifficultyTransform (α β k : ℝ) : ℝ :=
  ∫ σ in Set.Ioi (0 : ℝ), Real.exp (-σ * k) * difficultyDensity α β σ

/-- Definitional unfolding of `laplaceDifficultyTransform`. -/
theorem laplaceDifficultyTransform_def (α β k : ℝ) :
    laplaceDifficultyTransform α β k =
      ∫ σ in Set.Ioi (0 : ℝ), Real.exp (-σ * k) * difficultyDensity α β σ :=
  rfl

/-! ### Exact Beta Moment and Gamma Identities -/

private lemma beta_eq_gamma_div (α β : ℝ) :
    ProbabilityTheory.beta α β = Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) :=
  rfl

private lemma betaPDFReal_of_pos_lt_one {α β p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ProbabilityTheory.betaPDFReal α β p =
      (1 / ProbabilityTheory.beta α β) * p ^ (α - 1) * (1 - p) ^ (β - 1) := by
  have h : ProbabilityTheory.betaPDFReal α β p =
      if 0 < p ∧ p < 1 then
        (1 / ProbabilityTheory.beta α β) * p ^ (α - 1) * (1 - p) ^ (β - 1)
      else 0 := rfl
  rw [h, ite_eq_left ⟨hp0, hp1⟩]

private lemma rpow_mul_betaPDFReal_eq {α β k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p ^ k * ProbabilityTheory.betaPDFReal α β p =
      (1 / ProbabilityTheory.beta α β) * (p ^ (k + α - 1) * (1 - p) ^ (β - 1)) := by
  rw [betaPDFReal_of_pos_lt_one hp0 hp1]
  have hrpow : p ^ k * p ^ (α - 1) = p ^ (k + α - 1) := by
    rw [← Real.rpow_add hp0]
    congr 1
    ring
  calc p ^ k * ((1 / ProbabilityTheory.beta α β) * p ^ (α - 1) * (1 - p) ^ (β - 1))
      = (1 / ProbabilityTheory.beta α β) * ((p ^ k * p ^ (α - 1)) * (1 - p) ^ (β - 1)) := by
        ring
    _ = (1 / ProbabilityTheory.beta α β) * (p ^ (k + α - 1) * (1 - p) ^ (β - 1)) := by
        rw [hrpow]

private lemma complex_beta_integrand_re {α β k t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (((t : ℂ) ^ (((k + α : ℝ) : ℂ) - 1) *
        ((1 - t : ℝ) : ℂ) ^ ((β : ℂ) - 1))).re =
      t ^ (k + α - 1) * (1 - t) ^ (β - 1) := by
  have h1 : (t : ℂ) ^ (((k + α : ℝ) : ℂ) - 1) = ((t ^ (k + α - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht0]
  have h2 : ((1 - t : ℝ) : ℂ) ^ ((β : ℂ) - 1) = (((1 - t) ^ (β - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow (sub_nonneg.mpr ht1)]
  rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Integrability on `(0, 1)` of `p ↦ p ^ k * ProbabilityTheory.betaPDFReal α β p` for `0 < α`,
`0 < β`, and `-α < k`. -/
theorem integrableOn_rpow_mul_betaPDFReal {α β k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : -α < k) :
    IntegrableOn (fun p : ℝ ↦ p ^ k * ProbabilityTheory.betaPDFReal α β p) (Set.Ioo 0 1) := by
  have hu : 0 < (((k + α : ℝ) : ℂ)).re := by
    simpa using (by linarith : 0 < k + α)
  have hv : 0 < ((β : ℂ)).re := by simpa using hβ
  have hc := Complex.integrableOn_cpow_mul_one_sub_cpow_Ioc hu hv
  have hre : IntegrableOn (fun t : ℝ ↦
      (((t : ℂ) ^ (((k + α : ℝ) : ℂ) - 1) *
        ((1 - t : ℝ) : ℂ) ^ ((β : ℂ) - 1))).re) (Set.Ioo 0 1) :=
    hc.re.mono_set Ioo_subset_Ioc_self
  have hmul : IntegrableOn (fun t : ℝ ↦
      (1 / ProbabilityTheory.beta α β) *
        (((t : ℂ) ^ (((k + α : ℝ) : ℂ) - 1) *
          ((1 - t : ℝ) : ℂ) ^ ((β : ℂ) - 1))).re) (Set.Ioo 0 1) :=
    hre.const_mul (1 / ProbabilityTheory.beta α β)
  rw [IntegrableOn, ← integrable_norm_iff (Measurable.aestronglyMeasurable (by fun_prop))]
  refine hmul.congr_fun (fun p hp ↦ ?_) measurableSet_Ioo
  rw [mem_Ioo] at hp
  have hnonneg : 0 ≤ p ^ k * ProbabilityTheory.betaPDFReal α β p :=
    mul_nonneg (Real.rpow_nonneg hp.1.le k) (ProbabilityTheory.betaPDFReal_pos hp.1 hp.2 hα hβ).le
  dsimp only
  rw [Real.norm_of_nonneg hnonneg, complex_beta_integrand_re hp.1.le hp.2.le,
    rpow_mul_betaPDFReal_eq hp.1 hp.2]

/-- Exact Gamma-function evaluation of `betaMoment α β k` for `0 < α`, `0 < β`, and `-α < k`. -/
theorem betaMoment_eq_gamma {α β k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : -α < k) :
    betaMoment α β k =
      (Real.Gamma β * Real.Gamma (k + α)) /
        (ProbabilityTheory.beta α β * Real.Gamma (k + α + β)) := by
  rw [betaMoment_def]
  have hcongr : ∫ p in Set.Ioo (0 : ℝ) 1, p ^ k * ProbabilityTheory.betaPDFReal α β p =
      ∫ p in Set.Ioo (0 : ℝ) 1,
        (1 / ProbabilityTheory.beta α β) * (p ^ (k + α - 1) * (1 - p) ^ (β - 1)) :=
    setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ rpow_mul_betaPDFReal_eq hp.1 hp.2
  rw [hcongr, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hu : 0 < (((k + α : ℝ) : ℂ)).re := by simpa using (by linarith : 0 < k + α)
  have hv : 0 < ((β : ℂ)).re := by simpa using hβ
  have hc_int := Complex.integrableOn_cpow_mul_one_sub_cpow_Ioc hu hv
  have hc_val := Complex.integral_Ioc_cpow_mul_one_sub_cpow hu hv
  have h_re_int : ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (k + α - 1) * (1 - t) ^ (β - 1) =
      (∫ t in Set.Ioc (0 : ℝ) 1,
        (t : ℂ) ^ (((k + α : ℝ) : ℂ) - 1) * ((1 - t : ℝ) : ℂ) ^ ((β : ℂ) - 1)).re := by
    rw [← RCLike.re_to_complex, ← integral_re hc_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [RCLike.re_to_complex, complex_beta_integrand_re ht.1.le ht.2]
  rw [h_re_int, hc_val]
  have hgamma_c :
      Complex.Gamma ((k + α : ℝ) : ℂ) * Complex.Gamma (β : ℂ) /
          Complex.Gamma (((k + α : ℝ) : ℂ) + (β : ℂ)) =
        ((Real.Gamma (k + α) * Real.Gamma β / Real.Gamma (k + α + β) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast
    ring
  rw [hgamma_c, Complex.ofReal_re]
  have hB_ne : ProbabilityTheory.beta α β ≠ 0 := (ProbabilityTheory.beta_pos hα hβ).ne'
  have hG_ne : Real.Gamma (k + α + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp

/-- Pure Gamma-ratio form of `betaMoment α β k` for `0 < α`, `0 < β`, and `-α < k`. -/
theorem betaMoment_eq_gamma_ratio {α β k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : -α < k) :
    betaMoment α β k =
      (Real.Gamma (k + α) * Real.Gamma (α + β)) /
        (Real.Gamma α * Real.Gamma (k + α + β)) := by
  rw [betaMoment_eq_gamma hα hβ hk, beta_eq_gamma_div]
  have hα_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hβ_ne : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hαβ_ne : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have hkαβ_ne : Real.Gamma (k + α + β) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp

/-- Zero-th Beta moment normalization `betaMoment α β 0 = 1` for `0 < α` and `0 < β`. -/
@[simp]
theorem betaMoment_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaMoment α β 0 = 1 := by
  rw [betaMoment_eq_gamma_ratio hα hβ (by linarith), zero_add]
  have hnum_pos : 0 < Real.Gamma α * Real.Gamma (α + β) :=
    mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos (add_pos hα hβ))
  exact div_self hnum_pos.ne'

/-- Zero-trial vanishing of `betaPassAtK` for `0 < α` and `0 < β`. -/
@[simp]
theorem betaPassAtK_zero {A α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaPassAtK A α β 0 = 0 := by
  simp [betaPassAtK_def, hα, hβ]

/-- Zero-trial normalization `inferenceLoss A α β 0 = A` for `0 < α` and `0 < β`. -/
@[simp]
theorem inferenceLoss_zero {A α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    inferenceLoss A α β 0 = A := by
  simp [inferenceLoss_def, hα, hβ]

/-- Pochhammer product formula for natural-number moments `betaMoment α β k` when `0 < α` and
`0 < β`. -/
theorem betaMoment_natCast_eq_prod {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    betaMoment α β k = ∏ j ∈ Finset.range k, (α + j) / (α + β + j) := by
  induction k with
  | zero => simp [hα, hβ]
  | @succ k ih =>
    have hk_bound : -α < ((k + 1 : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
    have hk_prev : -α < (k : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [betaMoment_eq_gamma_ratio hα hβ hk_bound]
    have h1 : ((k + 1 : ℕ) : ℝ) + α = ((k : ℝ) + α) + 1 := by push_cast; ring
    have h2 : (((k : ℝ) + α) + 1) + β = ((k : ℝ) + α + β) + 1 := by ring
    have hkα_pos : 0 < (k : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hkαβ_pos : 0 < (k : ℝ) + α + β := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [h1, h2, Real.Gamma_add_one hkα_pos.ne', Real.Gamma_add_one hkαβ_pos.ne']
    have hprev := betaMoment_eq_gamma_ratio hα hβ hk_prev
    rw [Finset.prod_range_succ, ← ih, hprev]
    have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hΓαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
    have hΓkα : Real.Gamma ((k : ℝ) + α) ≠ 0 := (Real.Gamma_pos_of_pos hkα_pos).ne'
    have hΓkαβ : Real.Gamma ((k : ℝ) + α + β) ≠ 0 := (Real.Gamma_pos_of_pos hkαβ_pos).ne'
    field_simp
    ring

/-- Exact Gamma-ratio identity for `betaPassAtK A α β k` when `0 < α`, `0 < β`, and `-α < k`. -/
theorem betaPassAtK_eq_gamma {A α β k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : -α < k) :
    betaPassAtK A α β k =
      A * (1 - (Real.Gamma β * Real.Gamma (k + α)) /
        (ProbabilityTheory.beta α β * Real.Gamma (k + α + β))) := by
  rw [betaPassAtK_def, betaMoment_eq_gamma hα hβ hk]

/-- Exact Gamma-ratio identity for `inferenceLoss A α β k` when `0 < α`, `0 < β`, and
`-α < k`. -/
theorem inferenceLoss_eq_gamma {A α β k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : -α < k) :
    inferenceLoss A α β k =
      A * (Real.Gamma β * Real.Gamma (k + α)) /
        (ProbabilityTheory.beta α β * Real.Gamma (k + α + β)) := by
  rw [inferenceLoss_def, betaMoment_eq_gamma hα hβ hk, mul_div_assoc']

/-- Conservation law `betaPassAtK A α β k + inferenceLoss A α β k = A`. -/
theorem betaPassAtK_add_inferenceLoss (A α β k : ℝ) :
    betaPassAtK A α β k + inferenceLoss A α β k = A := by
  rw [betaPassAtK_def, inferenceLoss_def]
  ring

/-! ### Large-`k` Asymptotic Scaling Laws -/

/-- Real shifted Gamma ratio limit:
`Real.Gamma (x + a) / (Real.Gamma (x + b) * x ^ (a - b)) → 1` as `x → ∞`. -/
theorem tendsto_Gamma_add_div_Gamma_add_mul_rpow (a b : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.Gamma (x + a) / (Real.Gamma (x + b) * x ^ (a - b)))
      atTop (𝓝 1) := by
  obtain ⟨R, _, C, _, hbound⟩ :=
    Complex.exists_norm_Gamma_add_div_Gamma_add_mul_cpow_sub_one_le
      (δ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) (a : ℂ) (b : ℂ)
  have hlim_err :
      Tendsto (fun x : ℝ ↦ Real.Gamma (x + a) / (Real.Gamma (x + b) * x ^ (a - b)) - 1)
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hC_lim : Tendsto (fun x : ℝ ↦ C / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (max R 1)] with x hx
    have hxR : R ≤ x := (le_max_left R 1).trans hx
    have hx1 : 1 ≤ x := (le_max_right R 1).trans hx
    have hx_pos : 0 < x := by linarith
    have harg : |(x : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
      rw [Complex.arg_ofReal_of_nonneg hx_pos.le, abs_zero]
      linarith [Real.pi_pos]
    have hnorm : R ≤ ‖(x : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_of_nonneg hx_pos.le] using hxR
    have hbx := hbound (x : ℂ) harg hnorm
    have heq : Complex.Gamma ((x : ℂ) + (a : ℂ)) /
          (Complex.Gamma ((x : ℂ) + (b : ℂ)) * (x : ℂ) ^ ((a : ℂ) - (b : ℂ))) - 1 =
        ((Real.Gamma (x + a) / (Real.Gamma (x + b) * x ^ (a - b)) - 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_sub,
        Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_cpow hx_pos.le]
      push_cast
      rfl
    rw [heq, Complex.norm_real] at hbx
    simpa [Complex.norm_real, Real.norm_of_nonneg hx_pos.le] using hbx
  simpa using hlim_err.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- Asymptotic equivalence `Real.Gamma (x + a) / Real.Gamma (x + b) ~[atTop] x ^ (a - b)` for
real shifts `a, b : ℝ`. -/
theorem isEquivalent_Gamma_add_div_Gamma_add_rpow (a b : ℝ) :
    (fun x : ℝ ↦ Real.Gamma (x + a) / Real.Gamma (x + b)) ~[atTop] (fun x : ℝ ↦ x ^ (a - b)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine (tendsto_Gamma_add_div_Gamma_add_mul_rpow a b).congr fun x ↦ ?_
  rw [Pi.div_apply, div_div]

/-- Power-law asymptotic equivalence `inferenceLoss A α β k ~[atTop] asympInferenceLoss A α β k`
over `k : ℝ` for `A ≠ 0`, `0 < α`, and `0 < β`. -/
theorem inferenceLoss_isEquivalent_atTop {A α β : ℝ} (hA : A ≠ 0) (hα : 0 < α) (hβ : 0 < β) :
    (fun k : ℝ ↦ inferenceLoss A α β k) ~[atTop] (fun k : ℝ ↦ asympInferenceLoss A α β k) := by
  have hB_ne : ProbabilityTheory.beta α β ≠ 0 := (ProbabilityTheory.beta_pos hα hβ).ne'
  have hΓ_ne : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    rw [asympInferenceLoss_def]
    exact mul_ne_zero (mul_ne_zero hA (div_ne_zero hΓ_ne hB_ne))
      (Real.rpow_pos_of_pos hk (-β)).ne'
  · refine (tendsto_Gamma_add_div_Gamma_add_mul_rpow α (α + β)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [Pi.div_apply, inferenceLoss_eq_gamma hα hβ (by linarith), asympInferenceLoss_def,
      show α - (α + β) = -β by ring, add_assoc]
    have hΓk_ne : Real.Gamma (k + (α + β)) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hrpow_ne : k ^ (-β) ≠ 0 := (Real.rpow_pos_of_pos hk (-β)).ne'
    field_simp

/-- Power-law asymptotic equivalence `inferenceLoss A α β k ~[atTop] asympInferenceLoss A α β k`
over `k : ℕ` for `A ≠ 0`, `0 < α`, and `0 < β`. -/
theorem inferenceLoss_nat_isEquivalent_atTop {A α β : ℝ} (hA : A ≠ 0) (hα : 0 < α) (hβ : 0 < β) :
    (fun k : ℕ ↦ inferenceLoss A α β k) ~[atTop] (fun k : ℕ ↦ asympInferenceLoss A α β k) :=
  (inferenceLoss_isEquivalent_atTop hA hα hβ).comp_tendsto tendsto_natCast_atTop_atTop

/-- Vanishing of `inferenceLoss A α β k` as `k : ℝ → ∞` for `0 < α` and `0 < β`. -/
theorem tendsto_inferenceLoss_atTop {A α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun k : ℝ ↦ inferenceLoss A α β k) atTop (𝓝 0) := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · have hasymp : Tendsto (fun k : ℝ ↦ asympInferenceLoss A α β k) atTop (𝓝 0) := by
      have hrpow : Tendsto (fun k : ℝ ↦ k ^ (-β)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hβ
      simpa [asympInferenceLoss_def] using
        hrpow.const_mul (A * (Real.Gamma β / ProbabilityTheory.beta α β))
    exact (inferenceLoss_isEquivalent_atTop hA hα hβ).symm.tendsto_nhds hasymp

/-- Vanishing of `inferenceLoss A α β k` as `k : ℕ → ∞` for `0 < α` and `0 < β`. -/
theorem tendsto_inferenceLoss_nat_atTop {A α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun k : ℕ ↦ inferenceLoss A α β k) atTop (𝓝 0) :=
  (tendsto_inferenceLoss_atTop hα hβ).comp tendsto_natCast_atTop_atTop

/-- Convergence of `betaPassAtK A α β k` to `A` as `k : ℝ → ∞` for `0 < α` and `0 < β`. -/
theorem tendsto_betaPassAtK_atTop {A α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun k : ℝ ↦ betaPassAtK A α β k) atTop (𝓝 A) := by
  have heq : (fun k : ℝ ↦ betaPassAtK A α β k) = fun k : ℝ ↦ A - inferenceLoss A α β k := by
    ext k
    rw [betaPassAtK_def, inferenceLoss_def]
    ring
  rw [heq]
  simpa using tendsto_const_nhds.sub (tendsto_inferenceLoss_atTop hα hβ)

/-- Convergence of `betaPassAtK A α β k` to `A` as `k : ℕ → ∞` for `0 < α` and `0 < β`. -/
theorem tendsto_betaPassAtK_nat_atTop {A α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun k : ℕ ↦ betaPassAtK A α β k) atTop (𝓝 A) :=
  (tendsto_betaPassAtK_atTop hα hβ).comp tendsto_natCast_atTop_atTop

/-- Log--log scaling exponent `-β`:
`Real.log (inferenceLoss A α β k) / Real.log k → -β` as `k : ℕ → ∞` for `0 < A`, `0 < α`,
and `0 < β`. -/
theorem tendsto_log_inferenceLoss_div_log_atTop {A α β : ℝ}
    (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun k : ℕ ↦ Real.log (inferenceLoss A α β k) / Real.log k) atTop (𝓝 (-β)) := by
  set c : ℝ := A * (Real.Gamma β / ProbabilityTheory.beta α β)
  have hc_pos : 0 < c := mul_pos hA (div_pos (Real.Gamma_pos_of_pos hβ)
    (ProbabilityTheory.beta_pos hα hβ))
  have hratio_lim :
      Tendsto (fun k : ℝ ↦ inferenceLoss A α β k / asympInferenceLoss A α β k) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp
      (inferenceLoss_isEquivalent_atTop hA.ne' hα hβ)
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [asympInferenceLoss_def]
    exact mul_ne_zero hc_pos.ne' (Real.rpow_pos_of_pos hk (-β)).ne'
  have hlog_ratio :
      Tendsto
        (fun k : ℝ ↦ Real.log (inferenceLoss A α β k / asympInferenceLoss A α β k) / Real.log k)
        atTop (𝓝 0) := by
    have hnum :
        Tendsto (fun k : ℝ ↦ Real.log (inferenceLoss A α β k / asympInferenceLoss A α β k))
          atTop (𝓝 0) := by
      simpa only [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_lim
    exact hnum.div_atTop Real.tendsto_log_atTop
  have hlog_const : Tendsto (fun k : ℝ ↦ Real.log c / Real.log k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hreal :
      Tendsto (fun k : ℝ ↦ Real.log (inferenceLoss A α β k) / Real.log k) atTop (𝓝 (-β)) := by
    have hsum :
        Tendsto (fun k : ℝ ↦
          Real.log (inferenceLoss A α β k / asympInferenceLoss A α β k) / Real.log k +
            Real.log c / Real.log k + (-β)) atTop (𝓝 (0 + 0 + (-β))) :=
      (hlog_ratio.add hlog_const).add tendsto_const_nhds
    rw [zero_add, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with k hk
    have hk_pos : 0 < k := by linarith
    have hlogk_ne : Real.log k ≠ 0 := (Real.log_pos hk).ne'
    have hasymp_pos : 0 < asympInferenceLoss A α β k := by
      rw [asympInferenceLoss_def]
      exact mul_pos hc_pos (Real.rpow_pos_of_pos hk_pos (-β))
    have hloss_pos : 0 < inferenceLoss A α β k := by
      rw [inferenceLoss_eq_gamma hα hβ (by linarith)]
      exact div_pos (mul_pos hA (mul_pos (Real.Gamma_pos_of_pos hβ)
        (Real.Gamma_pos_of_pos (by linarith))))
        (mul_pos (ProbabilityTheory.beta_pos hα hβ) (Real.Gamma_pos_of_pos (by linarith)))
    have hdecomp : inferenceLoss A α β k =
        (inferenceLoss A α β k / asympInferenceLoss A α β k) * asympInferenceLoss A α β k :=
      (div_mul_cancel₀ _ hasymp_pos.ne').symm
    rw [hdecomp, Real.log_mul (div_pos hloss_pos hasymp_pos).ne' hasymp_pos.ne',
      asympInferenceLoss_def, Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos hk_pos (-β)).ne',
      Real.log_rpow hk_pos (-β)]
    dsimp only [c]
    field_simp [hlogk_ne]
    ring
  exact hreal.comp tendsto_natCast_atTop_atTop

/-! ### Monotonicity in Trial Count `k` and Exponent `β` -/

/-- Strict decrease of `inferenceLoss A α β k` with respect to trial count `k ≥ 0` when
`0 < A`, `0 < α`, and `0 < β`. -/
theorem strictAntiOn_inferenceLoss_in_k {A α β : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) :
    StrictAntiOn (fun k : ℝ ↦ inferenceLoss A α β k) (Set.Ici 0) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  rw [mem_Ici] at hk₁ hk₂
  have hk₁' : -α < k₁ := by linarith
  have hk₂' : -α < k₂ := by linarith
  have hint₁ := integrableOn_rpow_mul_betaPDFReal hα hβ hk₁'
  have hint₂ := integrableOn_rpow_mul_betaPDFReal hα hβ hk₂'
  let g : ℝ → ℝ := fun p ↦ (p ^ k₁ - p ^ k₂) * ProbabilityTheory.betaPDFReal α β p
  have hg_int : IntegrableOn g (Set.Ioo 0 1) :=
    (hint₁.sub hint₂).congr_fun (fun p _ ↦ by dsimp [g]; ring) measurableSet_Ioo
  have hg_pos : ∀ p ∈ Set.Ioo (0 : ℝ) 1, 0 < g p := by
    rintro p ⟨hp0, hp1⟩
    exact mul_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_gt hp0 hp1 hk₁₂))
      (ProbabilityTheory.betaPDFReal_pos hp0 hp1 hα hβ)
  have hg_int_pos : 0 < ∫ p in Set.Ioo (0 : ℝ) 1, g p := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g :=
      (ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦ (hg_pos p hp).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hg_int]
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support g ∩ Set.Ioo 0 1 := fun p hp ↦
      ⟨Function.mem_support.mpr (hg_pos p hp).ne', hp⟩
    have hvol : 0 < volume (Set.Ioo (0 : ℝ) 1) := by simp
    exact hvol.trans_le (measure_mono hsub)
  have hmoment_lt : betaMoment α β k₂ < betaMoment α β k₁ := by
    have hsub : ∫ p in Set.Ioo (0 : ℝ) 1, g p = betaMoment α β k₁ - betaMoment α β k₂ := by
      rw [betaMoment_def, betaMoment_def, ← integral_sub hint₁ hint₂]
      exact setIntegral_congr_fun measurableSet_Ioo fun p _ ↦ by dsimp [g]; ring
    linarith
  dsimp only
  rw [inferenceLoss_def, inferenceLoss_def]
  exact mul_lt_mul_of_pos_left hmoment_lt hA

/-- Strict increase of `betaPassAtK A α β k` with respect to trial count `k ≥ 0` when
`0 < A`, `0 < α`, and `0 < β`. -/
theorem strictMonoOn_betaPassAtK_in_k {A α β : ℝ} (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (fun k : ℝ ↦ betaPassAtK A α β k) (Set.Ici 0) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  have hlt := strictAntiOn_inferenceLoss_in_k hA hα hβ hk₁ hk₂ hk₁₂
  dsimp only at hlt ⊢
  rw [betaPassAtK_def, betaPassAtK_def]
  rw [inferenceLoss_def, inferenceLoss_def] at hlt
  linarith

/-- Strict decrease of `inferenceLoss A α β k` with respect to tail exponent `β > 0` when
`0 < A`, `0 < α`, and `0 < k`. -/
theorem strictAntiOn_inferenceLoss_in_beta {A α k : ℝ} (hA : 0 < A) (hα : 0 < α) (hk : 0 < k) :
    StrictAntiOn (fun β : ℝ ↦ inferenceLoss A α β k) (Set.Ioi 0) := by
  let h : ℝ → ℝ := fun β ↦ Real.log (Real.Gamma (α + β)) - Real.log (Real.Gamma (k + α + β))
  have hderiv : ∀ β ∈ Set.Ioi (0 : ℝ),
      HasDerivAt h (Real.digamma (α + β) - Real.digamma (k + α + β)) β := by
    intro β hβ
    rw [mem_Ioi] at hβ
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.Gamma (α + x)))
        (Real.digamma (α + β)) β := by
      have hg : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma (α + β)) (α + β) :=
        Real.hasDerivAt_log_Gamma fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (hg.comp β ((hasDerivAt_id β).const_add α)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (Real.Gamma (k + α + x)))
        (Real.digamma (k + α + β)) β := by
      have hg : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma (k + α + β)) (k + α + β) :=
        Real.hasDerivAt_log_Gamma fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (hg.comp β ((hasDerivAt_id β).const_add (k + α))).congr_deriv (mul_one _)
    exact h1.sub h2
  have hh_anti : StrictAntiOn h (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun β hβ ↦ (hderiv β hβ).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioi]
    intro β hβ
    rw [(hderiv β hβ).deriv]
    rw [mem_Ioi] at hβ
    exact sub_neg.mpr
      (Real.strictMonoOn_digamma_Ioi (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith))
        (by linarith))
  intro β₁ hβ₁ β₂ hβ₂ hβ₁₂
  have hh_lt : h β₂ < h β₁ := hh_anti hβ₁ hβ₂ hβ₁₂
  rw [mem_Ioi] at hβ₁ hβ₂
  have hlog_lt : Real.log (Real.Gamma (α + β₂) / Real.Gamma (k + α + β₂)) <
      Real.log (Real.Gamma (α + β₁) / Real.Gamma (k + α + β₁)) := by
    rw [Real.log_div (Real.Gamma_pos_of_pos (by linarith)).ne'
        (Real.Gamma_pos_of_pos (by linarith)).ne',
      Real.log_div (Real.Gamma_pos_of_pos (by linarith)).ne'
        (Real.Gamma_pos_of_pos (by linarith)).ne']
    exact hh_lt
  have hratio_lt : Real.Gamma (α + β₂) / Real.Gamma (k + α + β₂) <
      Real.Gamma (α + β₁) / Real.Gamma (k + α + β₁) :=
    (Real.log_lt_log_iff
      (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
      (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))).mp
      hlog_lt
  have hpref_pos : 0 < A * (Real.Gamma (k + α) / Real.Gamma α) :=
    mul_pos hA (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hα))
  have hmul_lt := mul_lt_mul_of_pos_left hratio_lt hpref_pos
  have heq₁ : inferenceLoss A α β₁ k =
      A * (Real.Gamma (k + α) / Real.Gamma α) *
        (Real.Gamma (α + β₁) / Real.Gamma (k + α + β₁)) := by
    rw [inferenceLoss_def, betaMoment_eq_gamma_ratio hα hβ₁ (by linarith)]
    ring
  have heq₂ : inferenceLoss A α β₂ k =
      A * (Real.Gamma (k + α) / Real.Gamma α) *
        (Real.Gamma (α + β₂) / Real.Gamma (k + α + β₂)) := by
    rw [inferenceLoss_def, betaMoment_eq_gamma_ratio hα hβ₂ (by linarith)]
    ring
  dsimp only
  rw [heq₁, heq₂]
  exact hmul_lt

/-- Strict increase of `betaPassAtK A α β k` with respect to tail exponent `β > 0` when
`0 < A`, `0 < α`, and `0 < k`. -/
theorem strictMonoOn_betaPassAtK_in_beta {A α k : ℝ} (hA : 0 < A) (hα : 0 < α) (hk : 0 < k) :
    StrictMonoOn (fun β : ℝ ↦ betaPassAtK A α β k) (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hβ₁₂
  have hlt := strictAntiOn_inferenceLoss_in_beta hA hα hk hβ₁ hβ₂ hβ₁₂
  dsimp only at hlt ⊢
  rw [betaPassAtK_def, betaPassAtK_def]
  rw [inferenceLoss_def, inferenceLoss_def] at hlt
  linarith

/-! ### Interpretability: Mean, Variance, and Laplace Difficulty Transform -/

/-- First raw moment equals the Beta mean `betaMean α β = α / (α + β)` for `0 < α` and `0 < β`.
-/
theorem betaMoment_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaMoment α β 1 = betaMean α β := by
  have h := betaMoment_natCast_eq_prod hα hβ 1
  simpa [betaMean_def] using h

/-- High-difficulty regime equivalence: `betaMean α β > 1 / 2 ↔ β < α` for `0 < α` and `0 < β`. -/
theorem betaMean_gt_half_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaMean α β > 1 / 2 ↔ β < α := by
  rw [betaMean_def, gt_iff_lt, div_lt_div_iff₀ two_pos (add_pos hα hβ)]
  constructor <;> intro h <;> linarith

/-- Low-difficulty regime equivalence: `betaMean α β < 1 / 2 ↔ α < β` for `0 < α` and `0 < β`. -/
theorem betaMean_lt_half_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaMean α β < 1 / 2 ↔ α < β := by
  rw [betaMean_def, div_lt_div_iff₀ (add_pos hα hβ) two_pos]
  constructor <;> intro h <;> linarith

/-- Variance identity `betaVariance α β = betaMoment α β 2 - (betaMoment α β 1) ^ 2` for `0 < α`
and `0 < β`. -/
theorem betaVariance_eq_moment {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaVariance α β = betaMoment α β 2 - (betaMoment α β 1) ^ 2 := by
  have hm1 : betaMoment α β 1 = α / (α + β) := by
    simpa [betaMean_def] using betaMoment_one hα hβ
  have hm2 : betaMoment α β 2 = (α / (α + β)) * ((α + 1) / (α + β + 1)) := by
    have h := betaMoment_natCast_eq_prod hα hβ 2
    rw [Nat.cast_ofNat, Finset.prod_range_succ, Finset.prod_range_one] at h
    simpa [Nat.cast_one] using h
  rw [hm1, hm2, betaVariance_def]
  have h1 : α + β ≠ 0 := (add_pos hα hβ).ne'
  have h2 : α + β + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Mean--concentration variance parameterization: for `0 < α` and `0 < β`, with
`μ = betaMean α β` and `ν = α + β`, `betaVariance α β = μ * (1 - μ) / (ν + 1)`. -/
theorem betaVariance_eq_mean_concentration {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaVariance α β = betaMean α β * (1 - betaMean α β) / (α + β + 1) := by
  rw [betaVariance_def, betaMean_def]
  have h1 : α + β ≠ 0 := (add_pos hα hβ).ne'
  have h2 : α + β + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- For fixed mean `μ ∈ (0, 1)`, the Beta variance `μ * (1 - μ) / (ν + 1)` is strictly decreasing
in the concentration parameter `ν > 0`. -/
theorem strictAntiOn_betaVariance_concentration {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun ν : ℝ ↦ μ * (1 - μ) / (ν + 1)) (Set.Ioi 0) := by
  intro ν₁ hν₁ ν₂ hν₂ hν₁₂
  rw [mem_Ioi] at hν₁ hν₂
  exact div_lt_div_of_pos_left (mul_pos hμ.1 (sub_pos.mpr hμ.2)) (by linarith) (by linarith)

private lemma exp_neg_image_Ioi : (fun σ : ℝ ↦ Real.exp (-σ)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext p
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hσ)⟩
  · rintro ⟨hp0, hp1⟩
    exact ⟨-Real.log p, neg_pos.mpr (Real.log_neg hp0 hp1), by rw [neg_neg, Real.exp_log hp0]⟩

private lemma hasDerivWithinAt_exp_neg_Ioi :
    ∀ σ ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun σ : ℝ ↦ Real.exp (-σ)) (-Real.exp (-σ)) (Set.Ioi 0) σ :=
  fun σ _ ↦ by simpa using ((hasDerivAt_neg σ).exp).hasDerivWithinAt

private lemma injOn_exp_neg_Ioi : Set.InjOn (fun σ : ℝ ↦ Real.exp (-σ)) (Set.Ioi 0) :=
  fun _ _ _ _ h ↦ neg_inj.mp (Real.exp_injective h)

private lemma laplace_subst_integrand_eq {α β k σ : ℝ} (hσ : 0 < σ) :
    |(-Real.exp (-σ))| •
        ((Real.exp (-σ)) ^ k * ProbabilityTheory.betaPDFReal α β (Real.exp (-σ))) =
      Real.exp (-σ * k) * difficultyDensity α β σ := by
  have hp0 : 0 < Real.exp (-σ) := Real.exp_pos (-σ)
  have hp1 : Real.exp (-σ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hσ)
  rw [abs_neg, abs_of_pos hp0, smul_eq_mul, betaPDFReal_of_pos_lt_one hp0 hp1,
    difficultyDensity_of_pos hσ, ← Real.exp_mul, ← Real.exp_mul]
  have hexp : Real.exp (-σ) * (Real.exp (-σ * k) * Real.exp (-σ * (α - 1))) =
      Real.exp (-σ * k) * Real.exp (-α * σ) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc Real.exp (-σ) *
        (Real.exp (-σ * k) * ((1 / ProbabilityTheory.beta α β) *
          Real.exp (-σ * (α - 1)) * (1 - Real.exp (-σ)) ^ (β - 1)))
      = (Real.exp (-σ) * (Real.exp (-σ * k) * Real.exp (-σ * (α - 1)))) *
          (1 - Real.exp (-σ)) ^ (β - 1) / ProbabilityTheory.beta α β := by ring
    _ = Real.exp (-σ * k) *
          (Real.exp (-α * σ) * (1 - Real.exp (-σ)) ^ (β - 1) / ProbabilityTheory.beta α β) := by
        rw [hexp]; ring

private lemma integrableOn_and_laplace_eq_betaMoment {α β k : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : -α < k) :
    IntegrableOn (fun σ : ℝ ↦ Real.exp (-σ * k) * difficultyDensity α β σ) (Set.Ioi 0) ∧
      laplaceDifficultyTransform α β k = betaMoment α β k := by
  constructor
  · have hint := integrableOn_rpow_mul_betaPDFReal hα hβ hk
    rw [← exp_neg_image_Ioi,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi] at hint
    exact hint.congr_fun (fun σ hσ ↦ laplace_subst_integrand_eq hσ) measurableSet_Ioi
  · rw [laplaceDifficultyTransform_def, betaMoment_def, ← exp_neg_image_Ioi,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        hasDerivWithinAt_exp_neg_Ioi injOn_exp_neg_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ (laplace_subst_integrand_eq hσ).symm

/-- Integrability on `(0, ∞)` of the exponentially weighted difficulty density
`σ ↦ Real.exp (-σ * k) * difficultyDensity α β σ` for `0 < α`, `0 < β`, and `-α < k`. -/
theorem integrableOn_exp_neg_mul_difficultyDensity {α β k : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : -α < k) :
    IntegrableOn (fun σ : ℝ ↦ Real.exp (-σ * k) * difficultyDensity α β σ) (Set.Ioi 0) :=
  (integrableOn_and_laplace_eq_betaMoment hα hβ hk).1

/-- Laplace transform identity `laplaceDifficultyTransform α β k = betaMoment α β k` under the
logarithmic difficulty substitution `σ = -Real.log p` for `0 < α`, `0 < β`, and `-α < k`. -/
theorem laplaceDifficultyTransform_eq_betaMoment {α β k : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : -α < k) :
    laplaceDifficultyTransform α β k = betaMoment α β k :=
  (integrableOn_and_laplace_eq_betaMoment hα hβ hk).2

/-- Zero-frequency normalization `laplaceDifficultyTransform α β 0 = 1` for `0 < α` and `0 < β`.
-/
@[simp]
theorem laplaceDifficultyTransform_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    laplaceDifficultyTransform α β 0 = 1 := by
  rw [laplaceDifficultyTransform_eq_betaMoment hα hβ (by linarith), betaMoment_zero hα hβ]

/-- Representation of `betaPassAtK A α β k` in terms of `laplaceDifficultyTransform α β k` for
`0 < α`, `0 < β`, and `-α < k`. -/
theorem betaPassAtK_eq_laplace {A α β k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : -α < k) :
    betaPassAtK A α β k = A * (1 - laplaceDifficultyTransform α β k) := by
  rw [betaPassAtK_def, laplaceDifficultyTransform_eq_betaMoment hα hβ hk]

/-- Uniqueness of continuous logarithmic-difficulty densities on `(0, ∞)` determined by their
`pass@k` sequence for `k ≥ 1` (`A ≠ 0`), via Lerch's Laplace-transform uniqueness theorem. -/
theorem difficultyDensity_unique_of_betaPassAtK_eq {f g : ℝ → ℝ} {A : ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hf_int : IntegrableOn (fun σ : ℝ ↦ Real.exp (-σ) * f σ) (Set.Ioi 0))
    (hg_int : IntegrableOn (fun σ : ℝ ↦ Real.exp (-σ) * g σ) (Set.Ioi 0))
    (hA : A ≠ 0)
    (hpass : ∀ k : ℕ, 1 ≤ k →
      A * (1 - ∫ σ in Set.Ioi 0, Real.exp (-σ * k) * f σ) =
        A * (1 - ∫ σ in Set.Ioi 0, Real.exp (-σ * k) * g σ)) :
    Set.EqOn f g (Set.Ioi 0) := by
  let h : ℝ → ℝ := fun σ ↦ f σ - g σ
  have hcont : ContinuousOn h (Set.Ioi 0) := hf_cont.sub hg_cont
  have hf_int1 : IntegrableOn (fun σ : ℝ ↦ Real.exp (-(1 * σ)) * f σ) (Set.Ioi 0) :=
    hf_int.congr_fun (fun σ _ ↦ by ring_nf) measurableSet_Ioi
  have hg_int1 : IntegrableOn (fun σ : ℝ ↦ Real.exp (-(1 * σ)) * g σ) (Set.Ioi 0) :=
    hg_int.congr_fun (fun σ _ ↦ by ring_nf) measurableSet_Ioi
  have hint : IntegrableOn (fun σ : ℝ ↦ Real.exp (-(1 * σ)) * h σ) (Set.Ioi 0) :=
    (hf_int1.sub hg_int1).congr_fun (fun σ _ ↦ by dsimp [h]; ring) measurableSet_Ioi
  have hlap : ∀ n : ℕ, ∫ σ in Set.Ioi 0, Real.exp (-((1 + n) * σ)) * h σ = 0 := by
    intro n
    have hk_eq := hpass (n + 1) (by omega)
    have hI_eq : ∫ σ in Set.Ioi 0, Real.exp (-σ * ((n + 1 : ℕ) : ℝ)) * f σ =
        ∫ σ in Set.Ioi 0, Real.exp (-σ * ((n + 1 : ℕ) : ℝ)) * g σ := by
      have hsub := mul_left_cancel₀ hA hk_eq
      linarith
    have hn_le : (1 : ℝ) ≤ 1 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hfn := integrableOn_exp_neg_mul_of_le hf_int1 hn_le
    have hgn := integrableOn_exp_neg_mul_of_le hg_int1 hn_le
    have hcongr : ∫ σ in Set.Ioi 0, Real.exp (-((1 + n) * σ)) * h σ =
        (∫ σ in Set.Ioi 0, Real.exp (-((1 + n) * σ)) * f σ) -
          ∫ σ in Set.Ioi 0, Real.exp (-((1 + n) * σ)) * g σ := by
      rw [← integral_sub hfn hgn]
      exact setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ by dsimp [h]; ring
    have hf_congr : ∫ σ in Set.Ioi 0, Real.exp (-((1 + n) * σ)) * f σ =
        ∫ σ in Set.Ioi 0, Real.exp (-σ * ((n + 1 : ℕ) : ℝ)) * f σ :=
      setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ by
        congr 1; push_cast; ring_nf
    have hg_congr : ∫ σ in Set.Ioi 0, Real.exp (-((1 + n) * σ)) * g σ =
        ∫ σ in Set.Ioi 0, Real.exp (-σ * ((n + 1 : ℕ) : ℝ)) * g σ :=
      setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ by
        congr 1; push_cast; ring_nf
    rw [hcongr, hf_congr, hg_congr, hI_eq, sub_self]
  intro σ hσ
  have hzero := eq_zero_of_laplace_eq_zero_of_continuousOn_nat hcont hint hlap σ hσ
  exact sub_eq_zero.mp hzero

/-- Identification of `difficultyDensity α β` on `(0, ∞)` from `betaPassAtK A α β k` for `k ≥ 1`
when `0 < α`, `0 < β`, and `A ≠ 0`. -/
theorem difficultyDensity_eq_of_betaPassAtK_eq {α β A : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : A ≠ 0) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_int : IntegrableOn (fun σ : ℝ ↦ Real.exp (-σ) * g σ) (Set.Ioi 0))
    (hpass : ∀ k : ℕ, 1 ≤ k →
      betaPassAtK A α β k = A * (1 - ∫ σ in Set.Ioi 0, Real.exp (-σ * k) * g σ)) :
    Set.EqOn (difficultyDensity α β) g (Set.Ioi 0) := by
  have hf_cont : ContinuousOn (difficultyDensity α β) (Set.Ioi 0) := by
    refine ContinuousOn.congr ?_ (fun σ hσ ↦ difficultyDensity_of_pos hσ)
    refine ContinuousOn.div ?_ continuousOn_const (fun _ _ ↦ (ProbabilityTheory.beta_pos hα hβ).ne')
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    exact ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop))
      (fun σ hσ ↦ Or.inl (sub_pos.mpr
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mem_Ioi.mp hσ)))).ne')
  have hf_int : IntegrableOn (fun σ : ℝ ↦ Real.exp (-σ) * difficultyDensity α β σ) (Set.Ioi 0) := by
    simpa [neg_mul, mul_one] using
      integrableOn_exp_neg_mul_difficultyDensity (k := 1) hα hβ (by linarith)
  refine difficultyDensity_unique_of_betaPassAtK_eq hf_cont hg_cont hf_int hg_int hA ?_
  intro k hk
  have hk_bound : -α < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [← laplaceDifficultyTransform_def, ← betaPassAtK_eq_laplace hα hβ hk_bound]
  exact hpass k hk

/-! ### Concrete LLM Benchmark Witnesses -/

private lemma beta_benchmark_summary {α β A μ p₁ l₁ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hA : 0 < A) (hA1 : A ≤ 1) (hβα : β < α)
    (hmean : betaMean α β = μ) (hpass1 : A * (1 - μ) = p₁) (hloss1 : A * μ = l₁) :
    (0 < α ∧ 0 < β ∧ 0 < A ∧ A ≤ 1) ∧
      betaMean α β = μ ∧
      1 / 2 < betaMean α β ∧
      betaPassAtK A α β 1 = p₁ ∧
      inferenceLoss A α β 1 = l₁ ∧
      betaPassAtK A α β 1 + inferenceLoss A α β 1 = A ∧
      ((fun k : ℕ ↦ inferenceLoss A α β k) ~[atTop] (fun k : ℕ ↦ asympInferenceLoss A α β k)) ∧
      Tendsto (fun k : ℕ ↦ Real.log (inferenceLoss A α β k) / Real.log k) atTop (𝓝 (-β)) := by
  have hm1 : betaMoment α β 1 = μ := by rw [betaMoment_one hα hβ, hmean]
  refine ⟨⟨hα, hβ, hA, hA1⟩, hmean, (betaMean_gt_half_iff hα hβ).mpr hβα, ?_, ?_,
    betaPassAtK_add_inferenceLoss A α β 1,
    inferenceLoss_nat_isEquivalent_atTop hA.ne' hα hβ,
    tendsto_log_inferenceLoss_div_log_atTop hA hα hβ⟩
  · rw [betaPassAtK_def, hm1, hpass1]
  · rw [inferenceLoss_def, hm1, hloss1]

/-- Concrete parameter witness for Llama-3-8B (`α = 24 / 10`, `β = 34 / 100`, `A = 1`): joint
positivity, mean failure probability `120 / 137 > 1 / 2`, single-trial values, and power-law
asymptotic decay with exponent `-(34 / 100)`. -/
theorem llama3_8B_beta_witness :
    let α : ℝ := 24 / 10
    let β : ℝ := 34 / 100
    let A : ℝ := 1
    (0 < α ∧ 0 < β ∧ 0 < A ∧ A ≤ 1) ∧
      betaMean α β = 120 / 137 ∧
      1 / 2 < betaMean α β ∧
      betaPassAtK A α β 1 = 17 / 137 ∧
      inferenceLoss A α β 1 = 120 / 137 ∧
      betaPassAtK A α β 1 + inferenceLoss A α β 1 = A ∧
      ((fun k : ℕ ↦ inferenceLoss A α β k) ~[atTop] (fun k : ℕ ↦ asympInferenceLoss A α β k)) ∧
      Tendsto (fun k : ℕ ↦ Real.log (inferenceLoss A α β k) / Real.log k) atTop (𝓝 (-β)) :=
  beta_benchmark_summary (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by rw [betaMean_def]; norm_num) (by norm_num) (by norm_num)

/-- Concrete parameter witness for Gemma-2B (`α = 55 / 10`, `β = 38 / 100`, `A = 98 / 100`): joint
positivity, mean failure probability `275 / 294 > 1 / 2`, single-trial values, and power-law
asymptotic decay with exponent `-(38 / 100)`. -/
theorem gemma_2B_beta_witness :
    let α : ℝ := 55 / 10
    let β : ℝ := 38 / 100
    let A : ℝ := 98 / 100
    (0 < α ∧ 0 < β ∧ 0 < A ∧ A ≤ 1) ∧
      betaMean α β = 275 / 294 ∧
      1 / 2 < betaMean α β ∧
      betaPassAtK A α β 1 = 19 / 300 ∧
      inferenceLoss A α β 1 = 11 / 12 ∧
      betaPassAtK A α β 1 + inferenceLoss A α β 1 = A ∧
      ((fun k : ℕ ↦ inferenceLoss A α β k) ~[atTop] (fun k : ℕ ↦ asympInferenceLoss A α β k)) ∧
      Tendsto (fun k : ℕ ↦ Real.log (inferenceLoss A α β k) / Real.log k) atTop (𝓝 (-β)) :=
  beta_benchmark_summary (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [betaMean_def]; norm_num) (by norm_num) (by norm_num)

/-- Concrete parameter witness for Pythia-2.8B (`α = 18`, `β = 32 / 100`, `A = 93 / 100`): joint
positivity, mean failure probability `225 / 229 > 1 / 2`, single-trial values, and power-law
asymptotic decay with exponent `-(32 / 100)`. -/
theorem pythia_2_8B_beta_witness :
    let α : ℝ := 18
    let β : ℝ := 32 / 100
    let A : ℝ := 93 / 100
    (0 < α ∧ 0 < β ∧ 0 < A ∧ A ≤ 1) ∧
      betaMean α β = 225 / 229 ∧
      1 / 2 < betaMean α β ∧
      betaPassAtK A α β 1 = 93 / 5725 ∧
      inferenceLoss A α β 1 = 837 / 916 ∧
      betaPassAtK A α β 1 + inferenceLoss A α β 1 = A ∧
      ((fun k : ℕ ↦ inferenceLoss A α β k) ~[atTop] (fun k : ℕ ↦ asympInferenceLoss A α β k)) ∧
      Tendsto (fun k : ℕ ↦ Real.log (inferenceLoss A α β k) / Real.log k) atTop (𝓝 (-β)) :=
  beta_benchmark_summary (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [betaMean_def]; norm_num) (by norm_num) (by norm_num)

/-- Ordering of mean failure probabilities across the three fitted LLM benchmarks:
`1 / 2 < μ(Llama-3-8B) < μ(Gemma-2B) < μ(Pythia-2.8B) < 1`. -/
theorem llmBenchmarks_betaMean_ordering :
    1 / 2 < betaMean (24 / 10) (34 / 100) ∧
      betaMean (24 / 10) (34 / 100) < betaMean (55 / 10) (38 / 100) ∧
      betaMean (55 / 10) (38 / 100) < betaMean 18 (32 / 100) ∧
      betaMean 18 (32 / 100) < 1 := by
  rw [betaMean_def, betaMean_def, betaMean_def]
  norm_num

/-- Asymptotic dominance between Gemma-2B (`β = 38 / 100`) and Llama-3-8B (`β = 34 / 100`):
because Gemma-2B has a larger tail exponent `β`, the ratio of its asymptotic inference loss to
Llama-3-8B's asymptotic inference loss converges to `0` as `k → ∞`. -/
theorem gemma_2B_asymp_ratio_llama3_8B :
    Tendsto (fun k : ℝ ↦
      asympInferenceLoss (98 / 100) (55 / 10) (38 / 100) k /
        asympInferenceLoss 1 (24 / 10) (34 / 100) k) atTop (𝓝 0) := by
  let cG : ℝ := (98 / 100) * (Real.Gamma (38 / 100) / ProbabilityTheory.beta (55 / 10) (38 / 100))
  let cL : ℝ := 1 * (Real.Gamma (34 / 100) / ProbabilityTheory.beta (24 / 10) (34 / 100))
  have hrpow : Tendsto (fun k : ℝ ↦ k ^ (-(4 / 100 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hscaled : Tendsto (fun k : ℝ ↦ (cG / cL) * k ^ (-(4 / 100 : ℝ))) atTop (𝓝 0) := by
    simpa using hrpow.const_mul (cG / cL)
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [asympInferenceLoss_def, asympInferenceLoss_def]
  have hsub : k ^ (-(38 / 100 : ℝ)) / k ^ (-(34 / 100 : ℝ)) = k ^ (-(4 / 100 : ℝ)) := by
    rw [← Real.rpow_sub hk]
    congr 1
    norm_num
  dsimp only [cG, cL]
  calc ((98 / 100) * (Real.Gamma (38 / 100) / ProbabilityTheory.beta (55 / 10) (38 / 100)) /
          (1 * (Real.Gamma (34 / 100) / ProbabilityTheory.beta (24 / 10) (34 / 100)))) *
        k ^ (-(4 / 100 : ℝ))
      = ((98 / 100) * (Real.Gamma (38 / 100) / ProbabilityTheory.beta (55 / 10) (38 / 100)) /
          (1 * (Real.Gamma (34 / 100) / ProbabilityTheory.beta (24 / 10) (34 / 100)))) *
        (k ^ (-(38 / 100 : ℝ)) / k ^ (-(34 / 100 : ℝ))) := by rw [hsub]
    _ = (98 / 100) * (Real.Gamma (38 / 100) / ProbabilityTheory.beta (55 / 10) (38 / 100)) *
          k ^ (-(38 / 100 : ℝ)) /
        (1 * (Real.Gamma (34 / 100) / ProbabilityTheory.beta (24 / 10) (34 / 100)) *
          k ^ (-(34 / 100 : ℝ))) := by ring

end Papers.arxiv_2410_16377
