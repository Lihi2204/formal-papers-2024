module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Li Tuobang, "Robust estimations from distribution
structures: II. Central Moments", arXiv:2403.14570v4 (2024-09-11),
https://arxiv.org/abs/2403.14570. Original paper copyright (c) 2024 Li Tuobang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Statistics.Estimation.QuantileCongruence
public import TauCeti.Probability.Distributions.GeneralizedNormal.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Probability.Distributions.GeneralizedNormal.Affine
import TauCeti.Probability.Distributions.GeneralizedNormal.Cdf
import TauCeti.Probability.Distributions.LogNormal.Quantile
import TauCeti.Probability.Distributions.Pareto.Quantile
import TauCeti.Probability.Distributions.Weibull.Quantile
import TauCeti.Probability.StochasticOrder

/-!
# Congruent Distributions and Parametric Families

This module formalizes the parametric distribution congruence criteria and concrete family analyses
from the "Congruent Distribution" section of Li Tuobang, *Robust estimations from distribution
structures: II. Central Moments* (`arXiv:2403.14570v4`), on canonical `TauCeti` and `PaperLib`
probability-measure carriers:

1. **Symmetry congruence, positive-definite location-scale congruence, and monotonicity**:
   paper-coordinate congruence and $U$-congruence of reflection-symmetric families
   (`symmetric_congruent_and_uCongruent_of_eventually`, `symmetric_congruent_and_uCongruent`),
   paper-coordinate location-scale $\gamma$-congruence and $\gamma$-$U$-congruence (`0 ≤ γ`) for
   nonnegative-support base laws pushed forward along $x \mapsto \lambda x + \mu$
   (`posDef_locationScale_gammaCongruent`), and stochastic-antitonicity inheritance across
   $k$-tuple Hodges–Lehmann sample-mean laws (`quantile_symmKTupleMeanLaw_le`,
   `isGammaUCongruentAt_of_quantile_antitoneOn`).
2. **Weibull shape-scale analysis and shape non-congruence**:
   closed-form median and mean formulas on `TauCeti.Probability.weibullMeasure`, specializations at
   $\alpha = 1$ and $\alpha = 1 / 2$, the opposite-direction shift between the median and the mean
   (`weibullMeasure_median_lt_and_mean_gt`), increase of the left-of-median average probability
   density (`weibullMeasure_left_median_avg_density_lt`), and refutation of shape congruence and
   $U$-congruence at every $\alpha_0 > 0$ and $\lambda > 0$
   (`not_isCongruentAt_weibullMeasure_shape`, `not_isUCongruentAt_weibullMeasure_shape`).
3. **Pareto distribution**:
   exact negative interior shape derivative of `(paretoMeasure xm α).quantile p`
   (`hasDerivAt_quantile_paretoMeasure_shape`, `deriv_quantile_paretoMeasure_shape_neg`),
   $\gamma$-congruence and $\gamma$-$U$-congruence (`0 ≤ γ`) in the shape parameter across all
   $k \ge 1$ and $\varepsilon \in [0, 1 / (1 + \gamma)]$ (`isGammaCongruentAt_paretoMeasure_shape`,
   `isGammaUCongruentAt_paretoMeasure_shape`), and heavy-tailed infinite-mean witnesses for
   $0 < \alpha_0 \le 1$ (`paretoMeasure_infinite_mean_and_gammaUCongruent`).
4. **Generalized Gaussian distribution**:
   congruence and $U$-congruence of `TauCeti.Probability.generalizedNormalMeasure` with respect to
   location $m$, scale $s > 0$, and shape $p > 0$.
5. **Lognormal distribution**:
   the log-standard-deviation parameterization `logNormalStdMeasure`, exact $\sigma$-derivative of
   $\mathrm{QA}$ (`hasDerivAt_quantileAverage_logNormalStdMeasure_scale`), symmetric congruence at
   $\gamma = 1$ (`isCongruentAt_logNormalStdMeasure_scale`), and refutation of $\gamma$-congruence
   for all $0 \le \gamma < 1$ (`not_isGammaCongruentAt_logNormalStdMeasure_scale`,
   `isGammaCongruentAt_logNormalStdMeasure_scale_iff_of_Icc`).

## Main declarations

* `symmetric_congruent_and_uCongruent_of_eventually`, `symmetric_congruent_and_uCongruent`.
* `quantileAverage_map_mul_add_pos`, `quantileHLMean_map_mul_add_pos`,
  `isGammaCongruentAt_posDef_locationScale_loc`, `isGammaUCongruentAt_posDef_locationScale_loc`,
  `isGammaCongruentAt_posDef_locationScale_scale`, `isGammaUCongruentAt_posDef_locationScale_scale`,
  `posDef_locationScale_gammaCongruent`.
* `cdf_symmKTupleMeanLaw_lt_one`, `quantile_symmKTupleMeanLaw_le`,
  `quantileHLMean_le_of_quantile_le`, `isGammaUCongruentAt_of_quantile_antitoneOn`.
* `weibullMeasure_median`, `weibullMeasure_mean`, `weibullMeasure_one_median`,
  `weibullMeasure_one_mean`, `weibullMeasure_half_median`, `weibullMeasure_half_mean`,
  `weibullMeasure_median_lt_and_mean_gt`, `weibullMeasure_left_median_avg_density_lt`,
  `hasDerivAt_quantile_weibullMeasure_shape`, `not_isCongruentAt_weibullMeasure_shape`,
  `not_isUCongruentAt_weibullMeasure_shape`.
* `hasDerivAt_quantile_paretoMeasure_shape`, `deriv_quantile_paretoMeasure_shape_neg`,
  `hasDerivAt_quantileAverage_paretoMeasure_shape`, `isGammaUCongruentAt_paretoMeasure_shape`,
  `isGammaCongruentAt_paretoMeasure_shape`, `paretoMeasure_infinite_mean_and_gammaUCongruent`.
* `isCongruentAt_generalizedNormalMeasure_loc`, `isUCongruentAt_generalizedNormalMeasure_loc`,
  `isCongruentAt_generalizedNormalMeasure_scale`, `isUCongruentAt_generalizedNormalMeasure_scale`,
  `isCongruentAt_generalizedNormalMeasure_shape`, `isUCongruentAt_generalizedNormalMeasure_shape`.
* `logNormalStdMeasure`, `logNormalStdMeasure_def`, `logNormalStdMeasure_eq_mk`,
  `quantile_logNormalStdMeasure_of_pos`, `erfc_neg_erfInv_two_mul_sub_one`,
  `hasDerivAt_quantileAverage_logNormalStdMeasure_scale`, `isCongruentAt_logNormalStdMeasure_scale`,
  `not_isGammaCongruentAt_logNormalStdMeasure_scale`,
  `isGammaCongruentAt_logNormalStdMeasure_scale_iff_of_Icc`.

## Source correspondence

* `PNAS-template-main.tex`:
  - Section "Congruent Distribution" (lines 240 and 248):
    `weibullMeasure_median`, `weibullMeasure_mean`, `weibullMeasure_one_median`,
    `weibullMeasure_one_mean`, `weibullMeasure_half_median`, `weibullMeasure_half_mean`,
    `weibullMeasure_median_lt_and_mean_gt`, `weibullMeasure_left_median_avg_density_lt`,
    `not_isCongruentAt_weibullMeasure_shape`, `hasDerivAt_quantile_paretoMeasure_shape`,
    `isGammaCongruentAt_paretoMeasure_shape`, `isGammaUCongruentAt_paretoMeasure_shape`,
    `paretoMeasure_infinite_mean_and_gammaUCongruent`,
    `isCongruentAt_generalizedNormalMeasure_loc`, `isUCongruentAt_generalizedNormalMeasure_loc`,
    `isCongruentAt_generalizedNormalMeasure_scale`, `isUCongruentAt_generalizedNormalMeasure_scale`,
    `isCongruentAt_generalizedNormalMeasure_shape`, `isUCongruentAt_generalizedNormalMeasure_shape`,
    `logNormalStdMeasure`, `hasDerivAt_quantileAverage_logNormalStdMeasure_scale`,
    `isCongruentAt_logNormalStdMeasure_scale`, `not_isGammaCongruentAt_logNormalStdMeasure_scale`,
    `isGammaCongruentAt_logNormalStdMeasure_scale_iff_of_Icc`.
  - Theorem 0.4 (line 244):
    `symmetric_congruent_and_uCongruent_of_eventually`, `symmetric_congruent_and_uCongruent`.
  - Theorem 0.5 (line 246):
    `quantileAverage_map_mul_add_pos`, `quantileHLMean_map_mul_add_pos`,
    `isGammaCongruentAt_posDef_locationScale_loc`, `isGammaUCongruentAt_posDef_locationScale_loc`,
    `isGammaCongruentAt_posDef_locationScale_scale`,
    `isGammaUCongruentAt_posDef_locationScale_scale`, `posDef_locationScale_gammaCongruent`.

## Formalization Notes

* **Lognormal $\gamma$-congruence range in Section "Congruent Distribution" (line 248)**:
  In the lognormal discussion of Section "Congruent Distribution", the source text states that for
  $0 \le \gamma \le 1$ one has $\partial \mathrm{QA} / \partial \sigma > 0$ on
  $0 \le \varepsilon \le 1 / (1 + \gamma)$
  and concludes that the lognormal distribution is $\gamma$-congruent for $0 \le \gamma \le 1$. That
  argument implicitly assumes $2 (1 - \varepsilon) \le 1$ (i.e., $\varepsilon \le 1 / 2$) throughout
  $[0, 1 / (1 + \gamma)]$. At $\gamma = 1$, the breakdown interval is $[0, 1 / 2]$ and congruence in
  $\sigma$ holds (`isCongruentAt_logNormalStdMeasure_scale`). When $0 \le \gamma < 1$, however,
  $1 / (1 + \gamma) > 1 / 2$: near $1 / (1 + \gamma)$ both quantile levels $\gamma \varepsilon$ and
  $1 - \varepsilon$ lie strictly below $1 / 2$ so $\partial \mathrm{QA} / \partial \sigma < 0$,
  whereas for sufficiently small $\varepsilon > 0$ the upper tail dominates so
  $\partial \mathrm{QA} / \partial \sigma > 0$. Among $\gamma \in [0, 1]$,
  `logNormalStdMeasure μ` is $\gamma$-congruent at $\sigma_0 > 0$ if and only if $\gamma = 1$
  (`not_isGammaCongruentAt_logNormalStdMeasure_scale`,
  `isGammaCongruentAt_logNormalStdMeasure_scale_iff_of_Icc`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology ProbabilityTheory PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2403_14570

/-! ### 1. Symmetry Congruence, Positive-Definite Location-Scale Congruence, and Monotonicity -/

section GeneralCriteria

/-- **Local symmetry congruence and $U$-congruence.** If on a neighborhood of `α₀ : ℝ` each measure
`fam α` is a Borel probability measure invariant under reflection `x ↦ 2 * c α - x` with strictly
increasing cumulative distribution function, then `fam` is both congruent and $U$-congruent at
`α₀`. -/
theorem symmetric_congruent_and_uCongruent_of_eventually {fam : ℝ → Measure ℝ} {c : ℝ → ℝ}
    {α₀ : ℝ} (hprob : ∀ᶠ α in 𝓝 α₀, IsProbabilityMeasure (fam α))
    (hsym : ∀ᶠ α in 𝓝 α₀, (fam α).map (fun x ↦ 2 * c α - x) = fam α)
    (hmono : ∀ᶠ α in 𝓝 α₀, StrictMono (cdf (fam α))) :
    IsCongruentAt fam α₀ ∧ IsUCongruentAt fam α₀ := by
  classical
  let S : Set ℝ :=
    {α | IsProbabilityMeasure (fam α) ∧ (fam α).map (fun x ↦ 2 * c α - x) = fam α ∧
      StrictMono (cdf (fam α))}
  have hS : S ∈ 𝓝 α₀ := hprob.and (hsym.and hmono)
  let fam' : ℝ → Measure ℝ := fun α ↦ if α ∈ S then fam α else gaussianReal (c α) 1
  have hprob' : ∀ α, IsProbabilityMeasure (fam' α) := by
    intro α
    dsimp only [fam']
    split_ifs with hα
    · exact hα.1
    · infer_instance
  have hsym' : ∀ α, (fam' α).map (fun x ↦ 2 * c α - x) = fam' α := by
    intro α
    dsimp only [fam']
    split_ifs with hα
    · exact hα.2.1
    · exact gaussianReal_map_reflect (c α) 1
  have hmono' : ∀ α, StrictMono (cdf (fam' α)) := by
    intro α
    dsimp only [fam']
    split_ifs with hα
    · exact hα.2.2
    · exact TauCeti.Probability.strictMono_cdf_gaussianReal (c α) one_ne_zero
  have hev : fam' =ᶠ[𝓝 α₀] fam := by
    filter_upwards [hS] with α hα
    simp [fam', hα]
  exact ⟨(isCongruentAt_of_symmetric hsym' hmono' α₀).congr_nhds hev,
    (isUCongruentAt_of_symmetric hsym' hmono' α₀).congr_nhds hev⟩

/-- **Symmetry congruence and $U$-congruence.** Every family `fam : ℝ → Measure ℝ` of Borel
probability measures invariant under reflection `x ↦ 2 * c α - x` with strictly increasing
cumulative distribution functions is both congruent and $U$-congruent at every parameter point
`α₀ : ℝ`. -/
theorem symmetric_congruent_and_uCongruent {fam : ℝ → Measure ℝ} {c : ℝ → ℝ}
    [∀ α, IsProbabilityMeasure (fam α)]
    (hsym : ∀ α, (fam α).map (fun x ↦ 2 * c α - x) = fam α)
    (hmono : ∀ α, StrictMono (cdf (fam α))) (α₀ : ℝ) :
    IsCongruentAt fam α₀ ∧ IsUCongruentAt fam α₀ :=
  ⟨isCongruentAt_of_symmetric hsym hmono α₀, isUCongruentAt_of_symmetric hsym hmono α₀⟩

private lemma map_mul_add_eq (ν : Measure ℝ) (lam mu : ℝ) :
    ν.map (fun x ↦ lam * x + mu) = ν.map (fun x ↦ mu + lam * x) := by
  congr 1; ext x; ring

/-- **Positive affine equivariance of `quantileAverage` in `x ↦ lam * x + mu` coordinates.** For a
Borel probability measure `ν`, positive scale `0 < lam`, positive weight `0 < γ`, and
`ε ∈ (0, 1 / (1 + γ)]`, pushing `ν` forward by `x ↦ lam * x + mu` transforms its $\gamma$-quantile
average to `lam * quantileAverage ν ε γ + mu`. -/
theorem quantileAverage_map_mul_add_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {lam mu ε γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ) (hε : ε ∈ Ioc 0 (1 / (1 + γ))) :
    quantileAverage (ν.map fun x ↦ lam * x + mu) ε γ =
      lam * quantileAverage ν ε γ + mu := by
  rw [map_mul_add_eq, quantileAverage_map_affine_pos hlam hγ hε, add_comm]

/-- **Positive affine equivariance of `quantileHLMean` in `x ↦ lam * x + mu` coordinates.** For a
Borel probability measure `ν`, tuple size `1 ≤ k`, positive scale `0 < lam`, `0 < γ`, and
`ε ∈ (0, 1 / (1 + γ)]`, pushing `ν` forward by `x ↦ lam * x + mu` transforms its $k$-tuple
Hodges–Lehmann quantile mean to `lam * quantileHLMean ν k ε γ + mu`. -/
theorem quantileHLMean_map_mul_add_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {k : ℕ} (hk : 1 ≤ k) {lam mu ε γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hε : ε ∈ Ioc 0 (1 / (1 + γ))) :
    quantileHLMean (ν.map fun x ↦ lam * x + mu) k ε γ =
      lam * quantileHLMean ν k ε γ + mu := by
  rw [map_mul_add_eq, quantileHLMean_map_affine_pos hk hlam hγ hε, add_comm]

private lemma quantile_one_map_affine_pos_of_nonempty {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hb : 0 < b) (hne : {y : ℝ | 1 ≤ cdf μ y}.Nonempty) :
    (μ.map fun x ↦ a + b * x).quantile 1 = a + b * μ.quantile 1 := by
  rw [Measure.quantile_def, Measure.quantile_def]
  have hset : {x : ℝ | 1 ≤ cdf (μ.map fun y ↦ a + b * y) x} =
      (fun y ↦ a + b * y) '' {y : ℝ | 1 ≤ cdf μ y} := by
    ext x
    simp only [mem_ofPred_eq, TauCeti.Probability.cdf_map_affine_of_pos hb, mem_image]
    refine ⟨fun hx ↦ ⟨(x - a) / b, hx, by field_simp; ring⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    have : (a + b * y - a) / b = y := by field_simp; ring
    rwa [this]
  rw [hset]
  obtain ⟨m₀, hm₀⟩ := Measure.bddBelow_setOf_le_cdf μ zero_lt_one
  have hbdd : BddBelow ((fun y ↦ a + b * y) '' {y : ℝ | 1 ≤ cdf μ y}) := by
    refine ⟨a + b * m₀, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    linarith [mul_le_mul_of_nonneg_left (hm₀ hy) hb.le]
  refine le_antisymm ?_ ?_
  · have hle : ∀ y ∈ {y : ℝ | 1 ≤ cdf μ y},
        sInf ((fun z ↦ a + b * z) '' {z : ℝ | 1 ≤ cdf μ z}) ≤ a + b * y :=
      fun y hy ↦ csInf_le hbdd ⟨y, hy, rfl⟩
    have hle' : (sInf ((fun z ↦ a + b * z) '' {z : ℝ | 1 ≤ cdf μ z}) - a) / b ≤
        sInf {y : ℝ | 1 ≤ cdf μ y} :=
      le_csInf hne fun y hy ↦ (div_le_iff₀ hb).mpr (by linarith [hle y hy])
    linarith [(div_le_iff₀ hb).mp hle', mul_comm b (sInf {y : ℝ | 1 ≤ cdf μ y})]
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    linarith [mul_le_mul_of_nonneg_left (csInf_le ⟨m₀, hm₀⟩ hy) hb.le]

private lemma quantile_one_map_affine_pos_of_not_nonempty {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (hb : 0 < b) (hne : ¬ {y : ℝ | 1 ≤ cdf μ y}.Nonempty) :
    (μ.map fun x ↦ a + b * x).quantile 1 = 0 := by
  apply quantile_one_of_cdf_lt_one
  intro x
  rw [TauCeti.Probability.cdf_map_affine_of_pos hb]
  by_contra! hge
  exact hne ⟨(x - a) / b, hge⟩

private lemma quantileAverage_zero_gamma_map_affine_pos_of_mem_Ioo {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {a b ε : ℝ} (hb : 0 < b) (hε : ε ∈ Ioo 0 1) :
    quantileAverage (μ.map fun x ↦ a + b * x) ε 0 = (a + b * μ.quantile (1 - ε)) / 2 := by
  have h1ε : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  rw [quantileAverage_def, zero_mul, Measure.quantile_of_nonpos _ le_rfl, zero_add,
    TauCeti.Probability.quantile_map_affine_pos hb h1ε.1 h1ε.2]

private lemma deriv_nonneg_locationScale_shift_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {s : ℝ} (hs : 0 < s) (m₀ : ℝ) :
    ∀ ε ∈ Icc (0 : ℝ) (1 / (1 + 0)), ∀ d : ℝ,
      HasDerivAt (fun m ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) ε 0) d m₀ → 0 ≤ d := by
  intro ε hε d hd
  have hε_le1 : ε ≤ 1 := by simpa using hε.2
  rcases eq_or_lt_of_le hε.1 with rfl | hε0
  · by_cases hne : {y : ℝ | 1 ≤ cdf ν y}.Nonempty
    · have hfun : (fun m ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) 0 0) =
          fun m ↦ (m + s * ν.quantile 1) / 2 := by
        ext m
        rw [quantileAverage_zero_left, quantile_one_map_affine_pos_of_nonempty hs hne]
      rw [hfun] at hd
      have hd₀ : HasDerivAt (fun m ↦ (m + s * ν.quantile 1) / 2) (1 / 2) m₀ :=
        ((hasDerivAt_id m₀).add_const (s * ν.quantile 1)).div_const 2
      have heq := hd.unique hd₀
      linarith
    · have hfun : (fun m ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) 0 0) = fun _ ↦ 0 := by
        ext m
        rw [quantileAverage_zero_left, quantile_one_map_affine_pos_of_not_nonempty hs hne,
          zero_div]
      rw [hfun] at hd
      exact hd.unique (hasDerivAt_const m₀ 0) ▸ le_rfl
  · rcases eq_or_lt_of_le hε_le1 with rfl | hε1
    · have hfun : (fun m ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) 1 0) = fun _ ↦ 0 := by
        ext m
        simp [quantileAverage_def]
      rw [hfun] at hd
      exact hd.unique (hasDerivAt_const m₀ 0) ▸ le_rfl
    · have hfun : (fun m ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) ε 0) =
          fun m ↦ (m + s * ν.quantile (1 - ε)) / 2 :=
        funext fun m ↦ quantileAverage_zero_gamma_map_affine_pos_of_mem_Ioo hs ⟨hε0, hε1⟩
      rw [hfun] at hd
      have hd₀ : HasDerivAt (fun m ↦ (m + s * ν.quantile (1 - ε)) / 2) (1 / 2) m₀ :=
        ((hasDerivAt_id m₀).add_const (s * ν.quantile (1 - ε))).div_const 2
      have heq := hd.unique hd₀
      linarith

private lemma deriv_nonneg_locationScale_scale_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (m : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∀ ε ∈ Icc (0 : ℝ) (1 / (1 + 0)), ∀ d : ℝ,
      HasDerivAt (fun s ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) ε 0) d s₀ → 0 ≤ d := by
  intro ε hε d hd
  have hnhds : Ioi (0 : ℝ) ∈ 𝓝 s₀ := Ioi_mem_nhds hs₀
  have hε_le1 : ε ≤ 1 := by simpa using hε.2
  rcases eq_or_lt_of_le hε.1 with rfl | hε0
  · by_cases hne : {y : ℝ | 1 ≤ cdf ν y}.Nonempty
    · have hev : (fun s ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) 0 0) =ᶠ[𝓝 s₀]
          fun s ↦ (m + ν.quantile 1 * s) / 2 := by
        filter_upwards [hnhds] with s hs
        rw [quantileAverage_zero_left, quantile_one_map_affine_pos_of_nonempty hs hne, mul_comm]
      have hd₀ : HasDerivAt (fun s ↦ (m + ν.quantile 1 * s) / 2) (ν.quantile 1 / 2) s₀ := by
        simpa [mul_one] using
          (((hasDerivAt_id s₀).const_mul (ν.quantile 1)).const_add m).div_const 2
      have heq := (hd.congr_of_eventuallyEq hev.symm).unique hd₀
      have hq_nonneg := quantile_nonneg_of_measure_Iio_zero hν 1
      linarith
    · have hev : (fun s ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) 0 0) =ᶠ[𝓝 s₀]
          fun _ ↦ 0 := by
        filter_upwards [hnhds] with s hs
        rw [quantileAverage_zero_left, quantile_one_map_affine_pos_of_not_nonempty hs hne,
          zero_div]
      exact (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const s₀ 0) ▸ le_rfl
  · rcases eq_or_lt_of_le hε_le1 with rfl | hε1
    · have hfun : (fun s ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) 1 0) = fun _ ↦ 0 := by
        ext s
        simp [quantileAverage_def]
      rw [hfun] at hd
      exact hd.unique (hasDerivAt_const s₀ 0) ▸ le_rfl
    · have hev : (fun s ↦ quantileAverage (ν.map (fun x ↦ m + s * x)) ε 0) =ᶠ[𝓝 s₀]
          fun s ↦ (m + ν.quantile (1 - ε) * s) / 2 := by
        filter_upwards [hnhds] with s hs
        rw [quantileAverage_zero_gamma_map_affine_pos_of_mem_Ioo hs ⟨hε0, hε1⟩, mul_comm]
      have hd₀ : HasDerivAt (fun s ↦ (m + ν.quantile (1 - ε) * s) / 2)
          (ν.quantile (1 - ε) / 2) s₀ := by
        simpa [mul_one] using
          (((hasDerivAt_id s₀).const_mul (ν.quantile (1 - ε))).const_add m).div_const 2
      have heq := (hd.congr_of_eventuallyEq hev.symm).unique hd₀
      have hq_nonneg := quantile_nonneg_of_measure_Iio_zero hν (1 - ε)
      linarith

/-- **Location $\gamma$-congruence in `x ↦ lam₀ * x + mu` coordinates.** For any Borel probability
measure `ν`, `0 < lam₀`, and `0 ≤ γ`, the location family `mu ↦ ν.map (fun x ↦ lam₀ * x + mu)` is
$\gamma$-congruent at every `mu₀ : ℝ`. -/
theorem isGammaCongruentAt_posDef_locationScale_loc (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam₀ γ : ℝ} (hlam₀ : 0 < lam₀) (hγ : 0 ≤ γ) (mu₀ : ℝ) :
    IsGammaCongruentAt (fun mu ↦ ν.map (fun x ↦ lam₀ * x + mu)) mu₀ γ := by
  simp_rw [map_mul_add_eq]
  rcases eq_or_lt_of_le hγ with rfl | hγ0
  · rw [isGammaCongruentAt_iff, hasConstantDerivSignOn_iff]
    exact Or.inl (deriv_nonneg_locationScale_shift_zero ν hlam₀ mu₀)
  · exact isGammaCongruentAt_locationScale_shift ν hlam₀ hγ0 mu₀

/-- **Location $\gamma$-$U$-congruence in `x ↦ lam₀ * x + mu` coordinates.** For any Borel
probability measure `ν`, `0 < lam₀`, and `0 ≤ γ`, the location family
`mu ↦ ν.map (fun x ↦ lam₀ * x + mu)` is $\gamma$-$U$-congruent at every `mu₀ : ℝ`. -/
theorem isGammaUCongruentAt_posDef_locationScale_loc (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam₀ γ : ℝ} (hlam₀ : 0 < lam₀) (hγ : 0 ≤ γ) (mu₀ : ℝ) :
    IsGammaUCongruentAt (fun mu ↦ ν.map (fun x ↦ lam₀ * x + mu)) mu₀ γ := by
  simp_rw [map_mul_add_eq]
  rcases eq_or_lt_of_le hγ with rfl | hγ0
  · rw [isGammaUCongruentAt_iff]
    refine Or.inl fun k hk ε hε d hd ↦ ?_
    have hfun : (fun mu ↦ quantileHLMean (ν.map (fun x ↦ mu + lam₀ * x)) k ε 0) =
        fun mu ↦ quantileAverage ((symmKTupleMeanLaw ν k).map (fun x ↦ mu + lam₀ * x)) ε 0 :=
      funext fun mu ↦ by rw [quantileHLMean_def, symmKTupleMeanLaw_map_affine hk]
    rw [hfun] at hd
    exact deriv_nonneg_locationScale_shift_zero (symmKTupleMeanLaw ν k) hlam₀ mu₀ ε hε d hd
  · exact isGammaUCongruentAt_locationScale_shift ν hlam₀ hγ0 mu₀

/-- **Positive-definite scale $\gamma$-congruence in `x ↦ lam * x + mu₀` coordinates.** For any
Borel probability measure `ν` with `ν (Iio 0) = 0`, `mu₀ : ℝ`, `0 < lam₀`, and `0 ≤ γ`, the scale
family `lam ↦ ν.map (fun x ↦ lam * x + mu₀)` is $\gamma$-congruent at `lam₀`. -/
theorem isGammaCongruentAt_posDef_locationScale_scale {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (mu₀ : ℝ) {lam₀ γ : ℝ} (hlam₀ : 0 < lam₀) (hγ : 0 ≤ γ) :
    IsGammaCongruentAt (fun lam ↦ ν.map (fun x ↦ lam * x + mu₀)) lam₀ γ := by
  simp_rw [map_mul_add_eq]
  rcases eq_or_lt_of_le hγ with rfl | hγ0
  · rw [isGammaCongruentAt_iff, hasConstantDerivSignOn_iff]
    exact Or.inl (deriv_nonneg_locationScale_scale_zero hν mu₀ hlam₀)
  · exact isGammaCongruentAt_locationScale_scale hν mu₀ hlam₀ hγ0

/-- **Positive-definite scale $\gamma$-$U$-congruence in `x ↦ lam * x + mu₀` coordinates.** For any
Borel probability measure `ν` with `ν (Iio 0) = 0`, `mu₀ : ℝ`, `0 < lam₀`, and `0 ≤ γ`, the scale
family `lam ↦ ν.map (fun x ↦ lam * x + mu₀)` is $\gamma$-$U$-congruent at `lam₀`. -/
theorem isGammaUCongruentAt_posDef_locationScale_scale {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (mu₀ : ℝ) {lam₀ γ : ℝ} (hlam₀ : 0 < lam₀) (hγ : 0 ≤ γ) :
    IsGammaUCongruentAt (fun lam ↦ ν.map (fun x ↦ lam * x + mu₀)) lam₀ γ := by
  simp_rw [map_mul_add_eq]
  rcases eq_or_lt_of_le hγ with rfl | hγ0
  · rw [isGammaUCongruentAt_iff]
    refine Or.inl fun k hk ε hε d hd ↦ ?_
    have hfun : (fun lam ↦ quantileHLMean (ν.map (fun x ↦ mu₀ + lam * x)) k ε 0) =
        fun lam ↦ quantileAverage ((symmKTupleMeanLaw ν k).map (fun x ↦ mu₀ + lam * x)) ε 0 :=
      funext fun lam ↦ by rw [quantileHLMean_def, symmKTupleMeanLaw_map_affine hk]
    rw [hfun] at hd
    exact deriv_nonneg_locationScale_scale_zero (symmKTupleMeanLaw_measure_Iio_zero hν k) mu₀
      hlam₀ ε hε d hd
  · exact isGammaUCongruentAt_locationScale_scale hν mu₀ hlam₀ hγ0

/-- **Positive-definite location-scale $\gamma$-congruence and $\gamma$-$U$-congruence.** For any
Borel probability measure `ν` supported on `[0, ∞)` (`ν (Iio 0) = 0`), `0 ≤ γ`, `0 < lam₀`, and
`mu₀ : ℝ`, the location-scale family `ν.map (fun x ↦ lam * x + mu)` satisfies affine quantile
equivariance on `(0, 1 / (1 + γ)]` (whenever `0 < γ`) and is both $\gamma$-congruent and
$\gamma$-$U$-congruent in location `mu` at `mu₀` and in scale `lam` at `lam₀`. -/
theorem posDef_locationScale_gammaCongruent {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) {γ lam₀ : ℝ} (hγ : 0 ≤ γ) (hlam₀ : 0 < lam₀) (mu₀ : ℝ) :
    (0 < γ → ∀ ε ∈ Ioc 0 (1 / (1 + γ)),
        quantileAverage (ν.map fun x ↦ lam₀ * x + mu₀) ε γ =
          lam₀ * quantileAverage ν ε γ + mu₀) ∧
      IsGammaCongruentAt (fun mu ↦ ν.map (fun x ↦ lam₀ * x + mu)) mu₀ γ ∧
      IsGammaUCongruentAt (fun mu ↦ ν.map (fun x ↦ lam₀ * x + mu)) mu₀ γ ∧
      IsGammaCongruentAt (fun lam ↦ ν.map (fun x ↦ lam * x + mu₀)) lam₀ γ ∧
      IsGammaUCongruentAt (fun lam ↦ ν.map (fun x ↦ lam * x + mu₀)) lam₀ γ :=
  ⟨fun hγ0 _ hε ↦ quantileAverage_map_mul_add_pos hlam₀ hγ0 hε,
    isGammaCongruentAt_posDef_locationScale_loc ν hlam₀ hγ mu₀,
    isGammaUCongruentAt_posDef_locationScale_loc ν hlam₀ hγ mu₀,
    isGammaCongruentAt_posDef_locationScale_scale hν mu₀ hlam₀ hγ,
    isGammaUCongruentAt_posDef_locationScale_scale hν mu₀ hlam₀ hγ⟩

/-- **Unbounded upper support inheritance for `symmKTupleMeanLaw`.** If a Borel probability measure
`μ` satisfies `cdf μ x < 1` for every `x : ℝ` and `1 ≤ k`, then `cdf (symmKTupleMeanLaw μ k) x < 1`
for every `x : ℝ`. -/
theorem cdf_symmKTupleMeanLaw_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {k : ℕ}
    (hk : 1 ≤ k) (hμ : ∀ x, cdf μ x < 1) (x : ℝ) :
    cdf (symmKTupleMeanLaw μ k) x < 1 := by
  have hIoi_pos : 0 < μ (Ioi x) := by
    by_contra! hzero
    have hzero' : μ (Ioi x) = 0 := nonpos_iff_eq_zero.mp hzero
    have hone : cdf μ x = 1 := by
      rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
        measureReal_def, hzero', ENNReal.toReal_zero, sub_zero]
    exact (hμ x).ne hone
  have hk_ne : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hk_ne⟩, Finset.mem_univ _⟩
  have hcube : (Set.pi univ fun _ : Fin k ↦ Ioi x) ⊆
      (fun z : Fin k → ℝ ↦ (∑ i : Fin k, z i) / (k : ℝ)) ⁻¹' Ioi x := by
    intro z hz
    simp only [mem_univ_pi, mem_Ioi] at hz
    simp only [mem_preimage, mem_Ioi, lt_div_iff₀ hk_pos]
    have hlt_sum : ∑ _i : Fin k, x < ∑ i : Fin k, z i :=
      Finset.sum_lt_sum_of_nonempty hne_fin fun i _ ↦ hz i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt_sum
    linarith
  set ν := symmKTupleMeanLaw μ k
  have hν_pos : 0 < ν (Ioi x) := by
    dsimp only [ν]
    rw [symmKTupleMeanLaw_def, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    calc 0 < μ (Ioi x) ^ k := pos_iff_ne_zero.mpr (pow_ne_zero k hIoi_pos.ne')
      _ = (Measure.pi fun _ : Fin k ↦ μ) (Set.pi univ fun _ : Fin k ↦ Ioi x) := by
          rw [Measure.pi_pi]; simp
      _ ≤ (Measure.pi fun _ : Fin k ↦ μ)
          ((fun z : Fin k → ℝ ↦ (∑ i : Fin k, z i) / (k : ℝ)) ⁻¹' Ioi x) :=
          measure_mono hcube
  have hreal_pos : 0 < ν.real (Ioi x) := ENNReal.toReal_pos hν_pos.ne' (measure_ne_top _ _)
  have hcdf_eq : cdf ν x = 1 - ν.real (Ioi x) := by
    rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
  linarith

/-- **Stochastic monotonicity of `symmKTupleMeanLaw`.** If two Borel probability measures `μ` and
`ν` satisfy `μ.quantile u ≤ ν.quantile u` at every interior level `u ∈ (0, 1)`, then for every
tuple size `k : ℕ` and interior level `u ∈ (0, 1)`,
`(symmKTupleMeanLaw μ k).quantile u ≤ (symmKTupleMeanLaw ν k).quantile u`. -/
theorem quantile_symmKTupleMeanLaw_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hq : ∀ u ∈ Ioo 0 1, μ.quantile u ≤ ν.quantile u)
    (k : ℕ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (symmKTupleMeanLaw μ k).quantile u ≤ (symmKTupleMeanLaw ν k).quantile u := by
  let U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let _ : IsProbabilityMeasure U := ⟨by simp [U]⟩
  let P : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ U
  let avg : (Fin k → ℝ) → ℝ := fun z ↦ (∑ i : Fin k, z i) / (k : ℝ)
  have havg_meas : Measurable avg := by fun_prop
  have hX_map : P.map (fun ω ↦ avg (fun i ↦ μ.quantile (ω i))) = symmKTupleMeanLaw μ k := by
    rw [symmKTupleMeanLaw_def]
    have hpi : (P.map fun ω i ↦ μ.quantile (ω i)) = Measure.pi fun _ : Fin k ↦ μ := by
      have h1 := Measure.pi_map_pi
        (μ := fun _ : Fin k ↦ U) (f := fun _ : Fin k ↦ μ.quantile)
        (fun _ ↦ (Measure.measurable_quantile μ).aemeasurable)
      simpa only [P, U, Measure.map_quantile_volume_Ioo] using h1
    rw [← hpi, Measure.map_map havg_meas (by fun_prop)]
    rfl
  have hY_map : P.map (fun ω ↦ avg (fun i ↦ ν.quantile (ω i))) = symmKTupleMeanLaw ν k := by
    rw [symmKTupleMeanLaw_def]
    have hpi : (P.map fun ω i ↦ ν.quantile (ω i)) = Measure.pi fun _ : Fin k ↦ ν := by
      have h1 := Measure.pi_map_pi
        (μ := fun _ : Fin k ↦ U) (f := fun _ : Fin k ↦ ν.quantile)
        (fun _ ↦ (Measure.measurable_quantile ν).aemeasurable)
      simpa only [P, U, Measure.map_quantile_volume_Ioo] using h1
    rw [← hpi, Measure.map_map havg_meas (by fun_prop)]
    rfl
  have hX : HasLaw (fun ω ↦ avg (fun i ↦ μ.quantile (ω i))) (symmKTupleMeanLaw μ k) P :=
    ⟨(havg_meas.comp (Measurable.of_eval fun i ↦
      (Measure.measurable_quantile μ).comp (measurable_pi_apply i))).aemeasurable, hX_map⟩
  have hY : HasLaw (fun ω ↦ avg (fun i ↦ ν.quantile (ω i))) (symmKTupleMeanLaw ν k) P :=
    ⟨(havg_meas.comp (Measurable.of_eval fun i ↦
      (Measure.measurable_quantile ν).comp (measurable_pi_apply i))).aemeasurable, hY_map⟩
  have hae_mem : ∀ᵐ ω ∂P, ∀ i : Fin k, ω i ∈ Ioo (0 : ℝ) 1 := by
    rw [eventually_all]
    intro i
    have hU_mem : ∀ᵐ t ∂U, t ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ U) i).quasiMeasurePreserving.ae
      hU_mem
  have hae_le : ∀ᵐ ω ∂P,
      avg (fun i ↦ μ.quantile (ω i)) ≤ avg (fun i ↦ ν.quantile (ω i)) := by
    filter_upwards [hae_mem] with ω hω
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ hq (ω i) (hω i)) (Nat.cast_nonneg k)
  exact (Measure.cdf_le_iff_quantile_le (symmKTupleMeanLaw μ k) (symmKTupleMeanLaw ν k)).mp
    (fun x ↦ hX.cdf_le_of_ae_le hY hae_le x) u hu.1 hu.2

/-- **Monotonicity of `quantileHLMean` under pointwise quantile comparison.** If `μ` and `ν` are
Borel probability measures with `μ.quantile u ≤ ν.quantile u` for all `u ∈ (0, 1)`, then
`quantileHLMean μ k ε γ ≤ quantileHLMean ν k ε γ` for every `k : ℕ`, `0 < γ`, and
`ε ∈ (0, 1 / (1 + γ)]`. -/
theorem quantileHLMean_le_of_quantile_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hq : ∀ u ∈ Ioo 0 1, μ.quantile u ≤ ν.quantile u)
    (k : ℕ) {ε γ : ℝ} (hγ : 0 < γ) (hε : ε ∈ Ioc 0 (1 / (1 + γ))) :
    quantileHLMean μ k ε γ ≤ quantileHLMean ν k ε γ := by
  rw [quantileHLMean_def, quantileHLMean_def, quantileAverage_def, quantileAverage_def]
  have h1 := quantile_symmKTupleMeanLaw_le hq k (gamma_mul_mem_Ioo_of_mem_Ioc hγ hε)
  have h2 := quantile_symmKTupleMeanLaw_le hq k (one_sub_mem_Ioo_of_mem_Ioc hγ hε)
  linarith

/-- Any derivative at `α₀` of a real function that is antitone on a neighborhood of `α₀` is
nonpositive. -/
private lemma hasDerivAt_nonpos_of_antitoneOn {g : ℝ → ℝ} {s : Set ℝ} {α₀ d : ℝ}
    (hs : s ∈ 𝓝 α₀) (hanti : AntitoneOn g s) (hd : HasDerivAt g d α₀) : d ≤ 0 := by
  have hα₀ : α₀ ∈ s := mem_of_mem_nhds hs
  have hcont : ContinuousAt (fun t : ℝ ↦ α₀ + t) 0 := by fun_prop
  have hadd_mem : ∀ᶠ t in 𝓝 (0 : ℝ), α₀ + t ∈ s :=
    hcont (by simpa only [add_zero] using hs)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (α₀ + t) - g α₀)) (𝓝[>] 0) (𝓝 d) := by
    have hsub : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun _ ht ↦ mem_compl_singleton_iff.mpr (ne_of_gt ht)
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    simpa only [smul_eq_mul] using h1
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hadd_mem]
    with t ht_pos ht_mem
  have ht_pos' : 0 < t := ht_pos
  have hg_le : g (α₀ + t) ≤ g α₀ := hanti hα₀ ht_mem (by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos'.le) (sub_nonpos.mpr hg_le)

/-- **Stochastic-antitonicity criterion for $\gamma$-$U$-congruence.** If on a neighborhood
`s ∈ 𝓝 α₀` each `fam α` is a Borel probability measure with `cdf (fam α) x < 1` everywhere and
interior quantiles `(fam α).quantile u` (`u ∈ (0, 1)`) are antitone in `α ∈ s`, then `fam` is
$\gamma$-$U$-congruent at `α₀` for every `0 ≤ γ` (with nonpositive derivatives across all `k ≥ 1`
and `ε ∈ [0, 1 / (1 + γ)]`). -/
theorem isGammaUCongruentAt_of_quantile_antitoneOn {fam : ℝ → Measure ℝ} {s : Set ℝ}
    {α₀ γ : ℝ} (hs : s ∈ 𝓝 α₀) (hγ : 0 ≤ γ)
    (hprob : ∀ α ∈ s, IsProbabilityMeasure (fam α))
    (htop : ∀ α ∈ s, ∀ x, cdf (fam α) x < 1)
    (hanti : ∀ α₁ ∈ s, ∀ α₂ ∈ s, α₁ ≤ α₂ →
      ∀ u ∈ Ioo 0 1, (fam α₂).quantile u ≤ (fam α₁).quantile u) :
    IsGammaUCongruentAt fam α₀ γ := by
  rw [isGammaUCongruentAt_iff]
  refine Or.inr fun k hk ε hε d hd ↦ ?_
  refine hasDerivAt_nonpos_of_antitoneOn hs (fun α₁ hα₁ α₂ hα₂ hle ↦ ?_) hd
  let _ : IsProbabilityMeasure (fam α₁) := hprob α₁ hα₁
  let _ : IsProbabilityMeasure (fam α₂) := hprob α₂ hα₂
  rcases eq_or_lt_of_le hε.1 with rfl | hε0
  · rw [quantileHLMean_def, quantileHLMean_def,
      quantileAverage_zero_left_of_cdf_lt_one (cdf_symmKTupleMeanLaw_lt_one hk (htop α₂ hα₂)),
      quantileAverage_zero_left_of_cdf_lt_one (cdf_symmKTupleMeanLaw_lt_one hk (htop α₁ hα₁))]
  · rcases eq_or_lt_of_le hγ with rfl | hγ0
    · have hε_le1 : ε ≤ 1 := by simpa using hε.2
      rcases eq_or_lt_of_le hε_le1 with rfl | hε1
      · simp [quantileHLMean_def, quantileAverage_def]
      · rw [quantileHLMean_def, quantileHLMean_def, quantileAverage_def, quantileAverage_def,
          zero_mul, Measure.quantile_of_nonpos _ le_rfl, Measure.quantile_of_nonpos _ le_rfl,
          zero_add, zero_add]
        exact div_le_div_of_nonneg_right
          (quantile_symmKTupleMeanLaw_le (hanti α₁ hα₁ α₂ hα₂ hle) k ⟨by linarith, by linarith⟩)
          zero_le_two
    · exact quantileHLMean_le_of_quantile_le (hanti α₁ hα₁ α₂ hα₂ hle) k hγ0 ⟨hε0, hε.2⟩

end GeneralCriteria

/-! ### 2. Weibull Shape-Scale Analysis and Non-Congruence -/

section Weibull

/-- `0 < Real.log 2` and `Real.log 2 < 1`. -/
private lemma log_two_pos_and_lt_one : 0 < Real.log 2 ∧ Real.log 2 < 1 := by
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hlt : Real.log 2 < 1 := by
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2_lt_e
      _ = 1 := Real.log_exp 1
  exact ⟨hpos, hlt⟩

/-- Derivative of `α ↦ c ^ (1 / α)` at `α₀ > 0` for a positive base `c > 0`. -/
private lemma hasDerivAt_const_rpow_one_div {c α₀ : ℝ} (hc : 0 < c) (hα₀ : 0 < α₀) :
    HasDerivAt (fun α : ℝ ↦ c ^ (1 / α)) (-c ^ (1 / α₀) * Real.log c / α₀ ^ 2) α₀ := by
  have hfun : (fun α : ℝ ↦ c ^ (1 / α)) = fun α ↦ Real.exp (Real.log c * α⁻¹) := by
    ext α
    rw [Real.rpow_def_of_pos hc, one_div]
  rw [hfun]
  have hd := ((hasDerivAt_inv hα₀.ne').const_mul (Real.log c)).exp
  refine hd.congr_deriv ?_
  rw [← one_div, ← Real.rpow_def_of_pos hc]
  ring

/-- **Weibull median formula.** For positive shape `0 < α` and scale `0 < lam`, the median of
`TauCeti.Probability.weibullMeasure α lam` is `lam * (Real.log 2) ^ (1 / α)`. -/
theorem weibullMeasure_median {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    (TauCeti.Probability.weibullMeasure α lam).quantile (1 / 2) =
      lam * (Real.log 2) ^ (1 / α) := by
  rw [TauCeti.Probability.quantile_weibullMeasure hα hlam (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)]
  have hsub : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  rw [hsub, Real.log_inv, neg_neg]

/-- **Weibull mean formula.** For positive shape `0 < α` and scale `0 < lam`, the expectation of
`TauCeti.Probability.weibullMeasure α lam` is `lam * Real.Gamma (1 + 1 / α)`. -/
theorem weibullMeasure_mean {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∫ x, x ∂TauCeti.Probability.weibullMeasure α lam = lam * Real.Gamma (1 + 1 / α) :=
  TauCeti.Probability.integral_id_weibullMeasure hα hlam

/-- At shape `α = 1` and positive scale `0 < lam`, the Weibull median is `lam * Real.log 2`. -/
theorem weibullMeasure_one_median {lam : ℝ} (hlam : 0 < lam) :
    (TauCeti.Probability.weibullMeasure 1 lam).quantile (1 / 2) = lam * Real.log 2 := by
  rw [weibullMeasure_median one_pos hlam, div_one, Real.rpow_one]

/-- At shape `α = 1` and positive scale `0 < lam`, the Weibull mean is `lam`. -/
theorem weibullMeasure_one_mean {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, x ∂TauCeti.Probability.weibullMeasure 1 lam = lam := by
  rw [weibullMeasure_mean one_pos hlam]
  have h2 : (1 : ℝ) + 1 / 1 = ((1 : ℕ) + 1 : ℝ) := by norm_num
  rw [h2, Real.Gamma_nat_eq_factorial]
  simp

/-- At shape `α = 1 / 2` and positive scale `0 < lam`, the Weibull median is
`lam * (Real.log 2) ^ 2`. -/
theorem weibullMeasure_half_median {lam : ℝ} (hlam : 0 < lam) :
    (TauCeti.Probability.weibullMeasure (1 / 2) lam).quantile (1 / 2) =
      lam * (Real.log 2) ^ 2 := by
  rw [weibullMeasure_median (by norm_num) hlam]
  have hexp : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  rw [hexp, Real.rpow_two]

/-- At shape `α = 1 / 2` and positive scale `0 < lam`, the Weibull mean is `2 * lam`. -/
theorem weibullMeasure_half_mean {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, x ∂TauCeti.Probability.weibullMeasure (1 / 2) lam = 2 * lam := by
  rw [weibullMeasure_mean (by norm_num) hlam]
  have h3 : (1 : ℝ) + 1 / (1 / 2) = ((2 : ℕ) + 1 : ℝ) := by norm_num
  rw [h3, Real.Gamma_nat_eq_factorial, Nat.factorial_two]
  push_cast
  ring

/-- **Opposite-direction shift of Weibull median and mean.** For every `0 < lam`, changing the
Weibull shape parameter from `α = 1` to `α = 1 / 2` strictly decreases the median while strictly
increasing the population mean. -/
theorem weibullMeasure_median_lt_and_mean_gt {lam : ℝ} (hlam : 0 < lam) :
    (TauCeti.Probability.weibullMeasure (1 / 2) lam).quantile (1 / 2) <
        (TauCeti.Probability.weibullMeasure 1 lam).quantile (1 / 2) ∧
      ∫ x, x ∂TauCeti.Probability.weibullMeasure 1 lam <
        ∫ x, x ∂TauCeti.Probability.weibullMeasure (1 / 2) lam := by
  obtain ⟨hlog_pos, hlog_lt⟩ := log_two_pos_and_lt_one
  rw [weibullMeasure_half_median hlam, weibullMeasure_one_median hlam,
    weibullMeasure_one_mean hlam, weibullMeasure_half_mean hlam]
  refine ⟨mul_lt_mul_of_pos_left (by nlinarith) hlam, by linarith⟩

/-- **Increase of Weibull average probability density below the median.** For every `0 < lam`, the
average density over `[0, median]` increases strictly when the Weibull shape changes from `α = 1`
to `α = 1 / 2`: `(1 / 2) / (lam * Real.log 2) < (1 / 2) / (lam * (Real.log 2) ^ 2)`. -/
theorem weibullMeasure_left_median_avg_density_lt {lam : ℝ} (hlam : 0 < lam) :
    (1 / 2 : ℝ) / (lam * Real.log 2) < (1 / 2 : ℝ) / (lam * (Real.log 2) ^ 2) := by
  obtain ⟨hlog_pos, hlog_lt⟩ := log_two_pos_and_lt_one
  exact div_lt_div_of_pos_left (by norm_num) (by positivity)
    (mul_lt_mul_of_pos_left (by nlinarith) hlam)

/-- **Interior quantile derivative of the Weibull law in shape `α`.** For `0 < lam`, `0 < α₀`, and
`p ∈ (0, 1)`, `α ↦ (weibullMeasure α lam).quantile p` has derivative
`-lam * (-Real.log (1 - p)) ^ (1 / α₀) * Real.log (-Real.log (1 - p)) / α₀ ^ 2` at `α₀`. -/
theorem hasDerivAt_quantile_weibullMeasure_shape {lam α₀ p : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α₀)
    (hp : p ∈ Ioo 0 1) :
    HasDerivAt (fun α ↦ (TauCeti.Probability.weibullMeasure α lam).quantile p)
      (-lam * (-Real.log (1 - p)) ^ (1 / α₀) * Real.log (-Real.log (1 - p)) / α₀ ^ 2) α₀ := by
  have hc : 0 < -Real.log (1 - p) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hp.2) (by linarith [hp.1]))
  have hev : (fun α : ℝ ↦ (TauCeti.Probability.weibullMeasure α lam).quantile p) =ᶠ[𝓝 α₀]
      fun α ↦ lam * (-Real.log (1 - p)) ^ (1 / α) := by
    filter_upwards [Ioi_mem_nhds hα₀] with α hα
    exact TauCeti.Probability.quantile_weibullMeasure hα hlam hp
  exact (((hasDerivAt_const_rpow_one_div hc hα₀).const_mul lam).congr_of_eventuallyEq
    hev).congr_deriv (by simp only [one_div]; ring)

/-- **Non-congruence of the Weibull distribution in its shape parameter.** For every positive scale
`0 < lam` and positive shape `0 < α₀`, the shape family `α ↦ weibullMeasure α lam` is not
congruent at `α₀`: its median (`ε = 1 / 2`) has strictly positive shape derivative at `α₀`, whereas
for sufficiently small tail breakdown level `ε₁ ∈ (0, 1 / 2)` its symmetric quantile average has
strictly negative shape derivative at `α₀`. -/
theorem not_isCongruentAt_weibullMeasure_shape {lam α₀ : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α₀) :
    ¬ IsCongruentAt (fun α ↦ TauCeti.Probability.weibullMeasure α lam) α₀ := by
  rw [isCongruentAt_iff, isGammaCongruentAt_iff]
  let f : ℝ → ℝ → ℝ :=
    fun ε α ↦ quantileAverage (TauCeti.Probability.weibullMeasure α lam) ε 1
  have hderiv_qa : ∀ ε ∈ Ioc (0 : ℝ) (1 / 2),
      HasDerivAt (fun α ↦ f ε α)
        (lam / (2 * α₀ ^ 2) *
          (-(-Real.log (1 - ε)) ^ (1 / α₀) * Real.log (-Real.log (1 - ε)) -
            (-Real.log ε) ^ (1 / α₀) * Real.log (-Real.log ε))) α₀ := by
    intro ε hε
    have hε_Ioo : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
    have h1ε_Ioo : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have hd1 := hasDerivAt_quantile_weibullMeasure_shape hlam hα₀ hε_Ioo
    have hd2 := hasDerivAt_quantile_weibullMeasure_shape hlam hα₀ h1ε_Ioo
    have hsub : 1 - (1 - ε) = ε := by ring
    rw [hsub] at hd2
    exact (((hd1.add hd2).div_const 2).congr_of_eventuallyEq
      (Eventually.of_forall fun α ↦ by
        simp only [f, Pi.add_apply, quantileAverage_one])).congr_deriv
      (by simp only [one_div]; ring)
  -- At the median `ε₂ = 1 / 2`, the shape derivative at `α₀` is strictly positive.
  let ε₂ : ℝ := 1 / 2
  have hε₂_Ioc : ε₂ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hε₂_mem : ε₂ ∈ Icc (0 : ℝ) (1 / (1 + 1)) := ⟨by norm_num, by norm_num⟩
  obtain ⟨hlog2_pos, hlog2_lt⟩ := log_two_pos_and_lt_one
  have hlog_log2_neg : Real.log (Real.log 2) < 0 := Real.log_neg hlog2_pos hlog2_lt
  have hhalf_log : -Real.log ((1 : ℝ) - ε₂) = Real.log 2 := by
    have hsub : (1 : ℝ) - ε₂ = 2⁻¹ := by norm_num [ε₂]
    rw [hsub, Real.log_inv, neg_neg]
  have hhalf_log' : -Real.log ε₂ = Real.log 2 := by
    have heq : ε₂ = 2⁻¹ := by norm_num [ε₂]
    rw [heq, Real.log_inv, neg_neg]
  have hd₂_pos :
      0 < lam / (2 * α₀ ^ 2) *
        (-(-Real.log (1 - ε₂)) ^ (1 / α₀) * Real.log (-Real.log (1 - ε₂)) -
          (-Real.log ε₂) ^ (1 / α₀) * Real.log (-Real.log ε₂)) := by
    rw [hhalf_log, hhalf_log']
    have hrpow_pos : 0 < (Real.log 2) ^ (1 / α₀) := Real.rpow_pos_of_pos hlog2_pos _
    have hinner_pos :
        0 < -(Real.log 2) ^ (1 / α₀) * Real.log (Real.log 2) -
          (Real.log 2) ^ (1 / α₀) * Real.log (Real.log 2) := by
      nlinarith
    exact mul_pos (by positivity) hinner_pos
  -- At the extreme tail `ε₁ = exp (-exp M)` with `M = max 2 (2 * α₀ + 1)`, the derivative is `< 0`.
  let M : ℝ := max 2 (2 * α₀ + 1)
  have hM_ge2 : 2 ≤ M := le_max_left _ _
  have hM_ge_α : 2 * α₀ + 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  have hexpM_ge3 : 3 ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
  have hexp_expM_ge4 : 4 ≤ Real.exp (Real.exp M) := by linarith [Real.add_one_le_exp (Real.exp M)]
  let ε₁ : ℝ := Real.exp (-Real.exp M)
  have hε₁_pos : 0 < ε₁ := Real.exp_pos _
  have hε₁_lt_half : ε₁ < 1 / 2 := by
    rw [show ε₁ = (Real.exp (Real.exp M))⁻¹ from Real.exp_neg _, one_div]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  have hε₁_Ioc : ε₁ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hε₁_pos, hε₁_lt_half.le⟩
  have hε₁_mem : ε₁ ∈ Icc (0 : ℝ) (1 / (1 + 1)) := ⟨hε₁_pos.le, by linarith⟩
  -- Lower bound on the upper-tail term `b ^ (1 / α₀) * log b` with `b = -log ε₁ = exp M`.
  have hb_eq : -Real.log ε₁ = Real.exp M := by
    simp [ε₁]
  have hb_gt1 : 1 < Real.exp M := by linarith
  have hb_rpow_ge1 : 1 ≤ (Real.exp M) ^ (1 / α₀) :=
    Real.one_le_rpow hb_gt1.le (by positivity)
  have hb_term_ge : 2 * α₀ + 1 ≤ (-Real.log ε₁) ^ (1 / α₀) * Real.log (-Real.log ε₁) := by
    rw [hb_eq, Real.log_exp]
    nlinarith
  -- Upper bound on `-a ^ (1 / α₀) * log a` with `a = -log (1 - ε₁) ∈ (0, 1)`.
  set a : ℝ := -Real.log (1 - ε₁)
  have ha_pos : 0 < a :=
    neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have ha_lt1 : a < 1 := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_neg1_lt : Real.exp (-1) < 1 - ε₁ := by
      have hinv : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h2_lt_e
      rw [Real.exp_neg]
      linarith
    have hlog_gt : -1 < Real.log (1 - ε₁) := by
      calc -1 = Real.log (Real.exp (-1)) := (Real.log_exp (-1)).symm
        _ < Real.log (1 - ε₁) := Real.log_lt_log (Real.exp_pos _) hexp_neg1_lt
    dsimp only [a]
    linarith
  have ha_term_le : -a ^ (1 / α₀) * Real.log a ≤ 2 * α₀ := by
    set t : ℝ := -Real.log a / (2 * α₀)
    have hlog_a_neg : Real.log a < 0 := Real.log_neg ha_pos ha_lt1
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hlog_a_neg) (by positivity)
    have hlog_eq : Real.log a = -(2 * α₀ * t) := by
      dsimp only [t]
      field_simp
    have hrpow_eq : a ^ (1 / α₀) = (Real.exp (2 * t))⁻¹ := by
      rw [Real.rpow_def_of_pos ha_pos, hlog_eq]
      have hexp_arg : -(2 * α₀ * t) * (1 / α₀) = -(2 * t) := by
        field_simp
      rw [hexp_arg, Real.exp_neg]
    have hexp_ge : t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    have hdiv_le : t * (Real.exp (2 * t))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr hexp_ge
    calc -a ^ (1 / α₀) * Real.log a
        = 2 * α₀ * (t * (Real.exp (2 * t))⁻¹) := by rw [hrpow_eq, hlog_eq]; ring
      _ ≤ 2 * α₀ * 1 := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = 2 * α₀ := mul_one _
  have hd₁_neg :
      lam / (2 * α₀ ^ 2) *
        (-(-Real.log (1 - ε₁)) ^ (1 / α₀) * Real.log (-Real.log (1 - ε₁)) -
          (-Real.log ε₁) ^ (1 / α₀) * Real.log (-Real.log ε₁)) < 0 := by
    have hinner_neg :
        -a ^ (1 / α₀) * Real.log a -
          (-Real.log ε₁) ^ (1 / α₀) * Real.log (-Real.log ε₁) < 0 := by
      linarith
    exact mul_neg_of_pos_of_neg (by positivity) hinner_neg
  exact not_hasConstantDerivSignOn_of_pos_of_neg hε₂_mem hε₁_mem
    (hderiv_qa ε₂ hε₂_Ioc) (hderiv_qa ε₁ hε₁_Ioc) hd₂_pos hd₁_neg

/-- **Non-$U$-congruence of the Weibull distribution in its shape parameter.** For every `0 < lam`
and `0 < α₀`, the shape family `α ↦ weibullMeasure α lam` is not $U$-congruent at `α₀`. -/
theorem not_isUCongruentAt_weibullMeasure_shape {lam α₀ : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α₀) :
    ¬ IsUCongruentAt (fun α ↦ TauCeti.Probability.weibullMeasure α lam) α₀ := by
  intro hU
  let fam' : ℝ → Measure ℝ :=
    fun α ↦ TauCeti.Probability.weibullMeasure (max α (α₀ / 2)) lam
  have _ : ∀ α, IsProbabilityMeasure (fam' α) := fun α ↦
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure
      (lt_of_lt_of_le (half_pos hα₀) (le_max_right α (α₀ / 2))) hlam
  have hev : (fun α ↦ TauCeti.Probability.weibullMeasure α lam) =ᶠ[𝓝 α₀] fam' := by
    filter_upwards [Ioi_mem_nhds (half_lt_self hα₀)] with α hα
    simp [fam', max_eq_left (mem_Ioi.mp hα).le]
  have hC : IsCongruentAt fam' α₀ := (hU.congr_nhds hev).isCongruentAt
  exact not_isCongruentAt_weibullMeasure_shape hlam hα₀ (hC.congr_nhds hev.symm)

end Weibull

/-! ### 3. Pareto Distribution: Quantile Derivative, $\gamma$-Congruence, and Infinite Mean -/

section Pareto

/-- A valid Pareto measure (`0 < xm`, `0 < α`) satisfies `cdf (paretoMeasure xm α) x < 1` at every
`x : ℝ`. -/
private lemma cdf_paretoMeasure_lt_one {xm α : ℝ} (hxm : 0 < xm) (hα : 0 < α) (x : ℝ) :
    cdf (paretoMeasure xm α) x < 1 := by
  rw [TauCeti.Probability.cdf_paretoMeasure_eq hxm hα]
  split_ifs with hx
  · norm_num
  · have hx_pos : 0 < x := hxm.trans_le (not_lt.mp hx)
    linarith [Real.rpow_pos_of_pos (div_pos hxm hx_pos) α]

/-- **Exact interior quantile derivative of the Pareto distribution.** For `0 < xm`, `0 < α₀`, and
`p ∈ (0, 1)`, `α ↦ (paretoMeasure xm α).quantile p` has derivative
`xm * (1 - p) ^ (-1 / α₀) * Real.log (1 - p) / α₀ ^ 2` at `α₀`. -/
theorem hasDerivAt_quantile_paretoMeasure_shape {xm α₀ p : ℝ} (hxm : 0 < xm) (hα₀ : 0 < α₀)
    (hp : p ∈ Ioo 0 1) :
    HasDerivAt (fun α ↦ (paretoMeasure xm α).quantile p)
      (xm * (1 - p) ^ (-1 / α₀) * Real.log (1 - p) / α₀ ^ 2) α₀ := by
  have hc : 0 < 1 - p := sub_pos.mpr hp.2
  have hev : (fun α : ℝ ↦ (paretoMeasure xm α).quantile p) =ᶠ[𝓝 α₀]
      fun α ↦ xm * Real.exp (-Real.log (1 - p) * α⁻¹) := by
    filter_upwards [Ioi_mem_nhds hα₀] with α hα
    rw [TauCeti.Probability.quantile_paretoMeasure hxm hα hp, Real.rpow_def_of_pos hc]
    congr 2
    ring
  have hrpow : Real.exp (-Real.log (1 - p) * α₀⁻¹) = (1 - p) ^ (-1 / α₀) := by
    rw [Real.rpow_def_of_pos hc]
    congr 1
    ring
  exact ((((hasDerivAt_inv hα₀.ne').const_mul (-Real.log (1 - p))).exp.const_mul
    xm).congr_of_eventuallyEq hev).congr_deriv (by rw [hrpow]; field_simp)

/-- **Strict negativity of the Pareto quantile shape derivative.** For `0 < xm`, `0 < α₀`, and
`p ∈ (0, 1)`, the shape derivative of `(paretoMeasure xm α).quantile p` at `α₀` is strictly
negative. -/
theorem deriv_quantile_paretoMeasure_shape_neg {xm α₀ p : ℝ} (hxm : 0 < xm) (hα₀ : 0 < α₀)
    (hp : p ∈ Ioo 0 1) :
    xm * (1 - p) ^ (-1 / α₀) * Real.log (1 - p) / α₀ ^ 2 < 0 ∧
      deriv (fun α ↦ (paretoMeasure xm α).quantile p) α₀ < 0 := by
  have hc : 0 < 1 - p := sub_pos.mpr hp.2
  have hlog_neg : Real.log (1 - p) < 0 := Real.log_neg hc (by linarith [hp.1])
  have hrpow_pos : 0 < (1 - p) ^ (-1 / α₀) := Real.rpow_pos_of_pos hc _
  have hneg : xm * (1 - p) ^ (-1 / α₀) * Real.log (1 - p) / α₀ ^ 2 < 0 :=
    div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hxm hrpow_pos) hlog_neg) (sq_pos_of_pos hα₀)
  exact ⟨hneg, (hasDerivAt_quantile_paretoMeasure_shape hxm hα₀ hp).deriv ▸ hneg⟩

/-- **Exact quantile-average derivative of the Pareto distribution in shape `α`.** For `0 < xm`,
`0 < α₀`, `0 < γ`, and `ε ∈ (0, 1 / (1 + γ)]`, `α ↦ quantileAverage (paretoMeasure xm α) ε γ` is
differentiable at `α₀` with strictly negative derivative. -/
theorem hasDerivAt_quantileAverage_paretoMeasure_shape {xm α₀ ε γ : ℝ} (hxm : 0 < xm)
    (hα₀ : 0 < α₀) (hγ : 0 < γ) (hε : ε ∈ Ioc 0 (1 / (1 + γ))) :
    HasDerivAt (fun α ↦ quantileAverage (paretoMeasure xm α) ε γ)
        ((xm * (1 - γ * ε) ^ (-1 / α₀) * Real.log (1 - γ * ε) / α₀ ^ 2 +
            xm * ε ^ (-1 / α₀) * Real.log ε / α₀ ^ 2) / 2) α₀ ∧
      (xm * (1 - γ * ε) ^ (-1 / α₀) * Real.log (1 - γ * ε) / α₀ ^ 2 +
          xm * ε ^ (-1 / α₀) * Real.log ε / α₀ ^ 2) / 2 < 0 := by
  have hp1 := gamma_mul_mem_Ioo_of_mem_Ioc hγ hε
  have hp2 := one_sub_mem_Ioo_of_mem_Ioc hγ hε
  have hd1 := hasDerivAt_quantile_paretoMeasure_shape hxm hα₀ hp1
  have hd2 := hasDerivAt_quantile_paretoMeasure_shape hxm hα₀ hp2
  have hsub : 1 - (1 - ε) = ε := by ring
  rw [hsub] at hd2
  have hd := (hd1.add hd2).div_const 2
  have hd_qa : HasDerivAt (fun α ↦ quantileAverage (paretoMeasure xm α) ε γ)
      ((xm * (1 - γ * ε) ^ (-1 / α₀) * Real.log (1 - γ * ε) / α₀ ^ 2 +
          xm * ε ^ (-1 / α₀) * Real.log ε / α₀ ^ 2) / 2) α₀ :=
    hd.congr_of_eventuallyEq (Eventually.of_forall fun α ↦ by
      simp only [Pi.add_apply, quantileAverage_def])
  have hneg1 := (deriv_quantile_paretoMeasure_shape_neg hxm hα₀ hp1).1
  have hneg2 := (deriv_quantile_paretoMeasure_shape_neg hxm hα₀ hp2).1
  rw [hsub] at hneg2
  exact ⟨hd_qa, by linarith⟩

/-- **Pareto $\gamma$-$U$-congruence in shape `α`.** For every threshold `0 < xm`, shape `0 < α₀`,
and asymmetry weight `0 ≤ γ`, the Pareto family `α ↦ paretoMeasure xm α` is $\gamma$-$U$-congruent
at `α₀`. -/
theorem isGammaUCongruentAt_paretoMeasure_shape {xm α₀ γ : ℝ} (hxm : 0 < xm) (hα₀ : 0 < α₀)
    (hγ : 0 ≤ γ) :
    IsGammaUCongruentAt (fun α ↦ paretoMeasure xm α) α₀ γ := by
  refine isGammaUCongruentAt_of_quantile_antitoneOn (Ioi_mem_nhds hα₀) hγ
    (fun α hα ↦ isProbabilityMeasure_paretoMeasure hxm hα)
    (fun α hα ↦ cdf_paretoMeasure_lt_one hxm hα) ?_
  intro α₁ hα₁ α₂ hα₂ hle u hu
  have hα₁' : 0 < α₁ := hα₁
  have hα₂' : 0 < α₂ := hα₂
  rw [TauCeti.Probability.quantile_paretoMeasure hxm hα₂' hu,
    TauCeti.Probability.quantile_paretoMeasure hxm hα₁' hu]
  have hexp_le : -1 / α₁ ≤ -1 / α₂ := by
    have hinv_le : 1 / α₂ ≤ 1 / α₁ := one_div_le_one_div_of_le hα₁' hle
    linarith [show -1 / α₁ = -(1 / α₁) by ring, show -1 / α₂ = -(1 / α₂) by ring]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hu.2) (by linarith [hu.1]) hexp_le) hxm.le

/-- **Pareto $\gamma$-congruence in shape `α`.** For every `0 < xm`, `0 < α₀`, and `0 ≤ γ`, the
Pareto family `α ↦ paretoMeasure xm α` is $\gamma$-congruent at `α₀`. -/
theorem isGammaCongruentAt_paretoMeasure_shape {xm α₀ γ : ℝ} (hxm : 0 < xm) (hα₀ : 0 < α₀)
    (hγ : 0 ≤ γ) :
    IsGammaCongruentAt (fun α ↦ paretoMeasure xm α) α₀ γ := by
  let fam' : ℝ → Measure ℝ := fun α ↦ paretoMeasure xm (max α (α₀ / 2))
  have _ : ∀ α, IsProbabilityMeasure (fam' α) := fun α ↦
    isProbabilityMeasure_paretoMeasure hxm
      (lt_of_lt_of_le (half_pos hα₀) (le_max_right α (α₀ / 2)))
  have hev : (fun α ↦ paretoMeasure xm α) =ᶠ[𝓝 α₀] fam' := by
    filter_upwards [Ioi_mem_nhds (half_lt_self hα₀)] with α hα
    simp [fam', max_eq_left (mem_Ioi.mp hα).le]
  exact (((isGammaUCongruentAt_paretoMeasure_shape hxm hα₀ hγ).congr_nhds
    hev).isGammaCongruentAt).congr_nhds hev.symm

/-- **Infinite-mean heavy-tailed Pareto laws remain $\gamma$-congruent and $\gamma$-$U$-congruent.**
For `0 < xm`, `0 < α₀ ≤ 1`, and `0 ≤ γ`, `paretoMeasure xm α₀` has no finite first moment while the
shape family `α ↦ paretoMeasure xm α` is both $\gamma$-congruent and $\gamma$-$U$-congruent at
`α₀`. -/
theorem paretoMeasure_infinite_mean_and_gammaUCongruent {xm α₀ γ : ℝ} (hxm : 0 < xm)
    (hα₀ : 0 < α₀) (hα₀_le : α₀ ≤ 1) (hγ : 0 ≤ γ) :
    ¬ Integrable id (paretoMeasure xm α₀) ∧
      IsGammaCongruentAt (fun α ↦ paretoMeasure xm α) α₀ γ ∧
      IsGammaUCongruentAt (fun α ↦ paretoMeasure xm α) α₀ γ :=
  ⟨TauCeti.Probability.not_integrable_id_paretoMeasure hxm hα₀ hα₀_le,
    isGammaCongruentAt_paretoMeasure_shape hxm hα₀ hγ,
    isGammaUCongruentAt_paretoMeasure_shape hxm hα₀ hγ⟩

end Pareto

/-! ### 4. Generalized Gaussian Distribution: Congruence and $U$-Congruence -/

section GeneralizedGaussian

private lemma generalizedNormalMeasure_loc_both {s p : ℝ} (hs : 0 < s) (hp : 0 < p) (m₀ : ℝ) :
    IsCongruentAt (fun m ↦ TauCeti.Probability.generalizedNormalMeasure m s p) m₀ ∧
      IsUCongruentAt (fun m ↦ TauCeti.Probability.generalizedNormalMeasure m s p) m₀ :=
  symmetric_congruent_and_uCongruent_of_eventually (c := fun m ↦ m)
    (Eventually.of_forall fun m ↦
      TauCeti.Probability.isProbabilityMeasure_generalizedNormalMeasure hs hp m)
    (Eventually.of_forall fun m ↦
      TauCeti.Probability.generalizedNormalMeasure_map_two_mul_sub m s p)
    (Eventually.of_forall fun _ ↦
      TauCeti.Probability.strictMono_cdf_generalizedNormalMeasure hs hp)

private lemma generalizedNormalMeasure_scale_both (m : ℝ) {s₀ p : ℝ} (hs₀ : 0 < s₀) (hp : 0 < p) :
    IsCongruentAt (fun s ↦ TauCeti.Probability.generalizedNormalMeasure m s p) s₀ ∧
      IsUCongruentAt (fun s ↦ TauCeti.Probability.generalizedNormalMeasure m s p) s₀ :=
  symmetric_congruent_and_uCongruent_of_eventually (c := fun _ ↦ m)
    (Filter.Eventually.mono (Ioi_mem_nhds hs₀) fun _ hs ↦
      TauCeti.Probability.isProbabilityMeasure_generalizedNormalMeasure hs hp m)
    (Eventually.of_forall fun s ↦
      TauCeti.Probability.generalizedNormalMeasure_map_two_mul_sub m s p)
    (Filter.Eventually.mono (Ioi_mem_nhds hs₀) fun _ hs ↦
      TauCeti.Probability.strictMono_cdf_generalizedNormalMeasure hs hp)

private lemma generalizedNormalMeasure_shape_both (m : ℝ) {s p₀ : ℝ} (hs : 0 < s) (hp₀ : 0 < p₀) :
    IsCongruentAt (fun p ↦ TauCeti.Probability.generalizedNormalMeasure m s p) p₀ ∧
      IsUCongruentAt (fun p ↦ TauCeti.Probability.generalizedNormalMeasure m s p) p₀ :=
  symmetric_congruent_and_uCongruent_of_eventually (c := fun _ ↦ m)
    (Filter.Eventually.mono (Ioi_mem_nhds hp₀) fun _ hp ↦
      TauCeti.Probability.isProbabilityMeasure_generalizedNormalMeasure hs hp m)
    (Eventually.of_forall fun p ↦
      TauCeti.Probability.generalizedNormalMeasure_map_two_mul_sub m s p)
    (Filter.Eventually.mono (Ioi_mem_nhds hp₀) fun _ hp ↦
      TauCeti.Probability.strictMono_cdf_generalizedNormalMeasure hs hp)

/-- **Generalized Gaussian location $U$-congruence.** For `0 < s`, `0 < p`, and every `m₀ : ℝ`, the
location family `m ↦ generalizedNormalMeasure m s p` is $U$-congruent at `m₀`. -/
theorem isUCongruentAt_generalizedNormalMeasure_loc {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (m₀ : ℝ) :
    IsUCongruentAt (fun m ↦ TauCeti.Probability.generalizedNormalMeasure m s p) m₀ :=
  (generalizedNormalMeasure_loc_both hs hp m₀).2

/-- **Generalized Gaussian location congruence.** For `0 < s`, `0 < p`, and every `m₀ : ℝ`, the
location family `m ↦ generalizedNormalMeasure m s p` is congruent at `m₀`. -/
theorem isCongruentAt_generalizedNormalMeasure_loc {s p : ℝ} (hs : 0 < s) (hp : 0 < p)
    (m₀ : ℝ) :
    IsCongruentAt (fun m ↦ TauCeti.Probability.generalizedNormalMeasure m s p) m₀ :=
  (generalizedNormalMeasure_loc_both hs hp m₀).1

/-- **Generalized Gaussian scale $U$-congruence.** For `m : ℝ`, `0 < p`, and `0 < s₀`, the scale
family `s ↦ generalizedNormalMeasure m s p` is $U$-congruent at `s₀`. -/
theorem isUCongruentAt_generalizedNormalMeasure_scale (m : ℝ) {s₀ p : ℝ} (hs₀ : 0 < s₀)
    (hp : 0 < p) :
    IsUCongruentAt (fun s ↦ TauCeti.Probability.generalizedNormalMeasure m s p) s₀ :=
  (generalizedNormalMeasure_scale_both m hs₀ hp).2

/-- **Generalized Gaussian scale congruence.** For `m : ℝ`, `0 < p`, and `0 < s₀`, the scale family
`s ↦ generalizedNormalMeasure m s p` is congruent at `s₀`. -/
theorem isCongruentAt_generalizedNormalMeasure_scale (m : ℝ) {s₀ p : ℝ} (hs₀ : 0 < s₀)
    (hp : 0 < p) :
    IsCongruentAt (fun s ↦ TauCeti.Probability.generalizedNormalMeasure m s p) s₀ :=
  (generalizedNormalMeasure_scale_both m hs₀ hp).1

/-- **Generalized Gaussian shape $U$-congruence.** For `m : ℝ`, `0 < s`, and `0 < p₀`, the shape
family `p ↦ generalizedNormalMeasure m s p` is $U$-congruent at `p₀`. -/
theorem isUCongruentAt_generalizedNormalMeasure_shape (m : ℝ) {s p₀ : ℝ} (hs : 0 < s)
    (hp₀ : 0 < p₀) :
    IsUCongruentAt (fun p ↦ TauCeti.Probability.generalizedNormalMeasure m s p) p₀ :=
  (generalizedNormalMeasure_shape_both m hs hp₀).2

/-- **Generalized Gaussian shape congruence.** For `m : ℝ`, `0 < s`, and `0 < p₀`, the shape family
`p ↦ generalizedNormalMeasure m s p` is congruent at `p₀`. -/
theorem isCongruentAt_generalizedNormalMeasure_shape (m : ℝ) {s p₀ : ℝ} (hs : 0 < s)
    (hp₀ : 0 < p₀) :
    IsCongruentAt (fun p ↦ TauCeti.Probability.generalizedNormalMeasure m s p) p₀ :=
  (generalizedNormalMeasure_shape_both m hs hp₀).1

end GeneralizedGaussian

/-! ### 5. Lognormal Distribution: Exact Derivative, Congruence at $\gamma = 1$, and Disproof -/

section LogNormal

/-- The **lognormal probability measure** on `ℝ` parameterized by log-mean `μ : ℝ` and
log-standard-deviation `σ : ℝ`, defined as
`TauCeti.Probability.logNormalMeasure μ (σ ^ 2).toNNReal`. -/
def logNormalStdMeasure (μ σ : ℝ) : Measure ℝ :=
  TauCeti.Probability.logNormalMeasure μ (σ ^ 2).toNNReal

/-- Definitional unfolding of `ProbabilityTheory.logNormalStdMeasure`. -/
theorem logNormalStdMeasure_def (μ σ : ℝ) :
    logNormalStdMeasure μ σ = TauCeti.Probability.logNormalMeasure μ (σ ^ 2).toNNReal := by rfl

/-- Presentation of `ProbabilityTheory.logNormalStdMeasure` using `⟨σ ^ 2, sq_nonneg σ⟩`. -/
theorem logNormalStdMeasure_eq_mk (μ σ : ℝ) :
    logNormalStdMeasure μ σ =
      TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ := by
  rw [logNormalStdMeasure_def, Real.toNNReal_of_nonneg (sq_nonneg σ)]
  rfl

/-- Every `logNormalStdMeasure μ σ` is a Borel probability measure. -/
scoped instance isProbabilityMeasure_logNormalStdMeasure (μ σ : ℝ) :
    IsProbabilityMeasure (logNormalStdMeasure μ σ) :=
  TauCeti.Probability.isProbabilityMeasure_logNormalMeasure μ (σ ^ 2).toNNReal

/-- At zero log-standard-deviation `σ = 0`, `logNormalStdMeasure μ 0` is the Dirac mass at
`Real.exp μ`. -/
@[simp, grind =]
theorem logNormalStdMeasure_zero_scale (μ : ℝ) :
    logNormalStdMeasure μ 0 = Measure.dirac (Real.exp μ) := by
  rw [logNormalStdMeasure_def]
  simp

/-- For nonzero log-standard-deviation `σ ≠ 0`, `cdf (logNormalStdMeasure μ σ) x < 1` at every
`x : ℝ`. -/
theorem cdf_logNormalStdMeasure_lt_one (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    cdf (logNormalStdMeasure μ σ) x < 1 := by
  rw [logNormalStdMeasure_def]
  exact TauCeti.Probability.cdf_logNormalMeasure_lt_one μ
    (Real.toNNReal_pos.mpr (sq_pos_of_ne_zero hσ)).ne' x

/-- **Interior quantile formula for `logNormalStdMeasure`.** For `0 < σ` and `u ∈ (0, 1)`,
`(logNormalStdMeasure μ σ).quantile u = Real.exp (μ + √2 * σ * Real.erfInv (2 * u - 1))`. -/
theorem quantile_logNormalStdMeasure_of_pos (μ : ℝ) {σ u : ℝ} (hσ : 0 < σ) (hu : u ∈ Ioo 0 1) :
    (logNormalStdMeasure μ σ).quantile u =
      Real.exp (μ + √2 * σ * Real.erfInv (2 * u - 1)) := by
  rw [logNormalStdMeasure_def,
    TauCeti.Probability.quantile_logNormalMeasure μ (σ ^ 2).toNNReal hu,
    Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ), Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]

/-- Bridge between `-Real.erfInv (2 * u - 1)` and the inverse complementary error function value
$\mathrm{erfc}^{-1}(2u)$: for every `u ∈ (0, 1)`,
`TauCeti.Real.erfc (-Real.erfInv (2 * u - 1)) = 2 * u`. -/
theorem erfc_neg_erfInv_two_mul_sub_one {u : ℝ} (hu : u ∈ Ioo 0 1) :
    TauCeti.Real.erfc (-Real.erfInv (2 * u - 1)) = 2 * u := by
  have hy : 2 * u - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [TauCeti.Real.erfc_def, TauCeti.Real.erf_neg, Real.erf_erfInv hy]
  ring

/-- Derivative of `σ ↦ (logNormalStdMeasure μ σ).quantile u` at `σ₀ > 0` for `u ∈ (0, 1)`. -/
private lemma hasDerivAt_quantile_logNormalStdMeasure_scale (μ : ℝ) {σ₀ u : ℝ} (hσ₀ : 0 < σ₀)
    (hu : u ∈ Ioo 0 1) :
    HasDerivAt (fun σ ↦ (logNormalStdMeasure μ σ).quantile u)
      (√2 * Real.erfInv (2 * u - 1) * Real.exp (μ + √2 * σ₀ * Real.erfInv (2 * u - 1))) σ₀ := by
  set z : ℝ := √2 * Real.erfInv (2 * u - 1)
  have hev : (fun σ : ℝ ↦ (logNormalStdMeasure μ σ).quantile u) =ᶠ[𝓝 σ₀]
      fun σ ↦ Real.exp (μ + z * σ) := by
    filter_upwards [Ioi_mem_nhds hσ₀] with σ hσ
    rw [quantile_logNormalStdMeasure_of_pos μ hσ hu]
    dsimp only [z]
    ring_nf
  exact ((((hasDerivAt_id σ₀).const_mul z).const_add μ).exp.congr_of_eventuallyEq hev).congr_deriv
    (by dsimp only [z, id_eq]; ring_nf)

/-- **Exact $\sigma$-derivative of the lognormal $\gamma$-quantile average.** For `μ : ℝ`, `0 < σ₀`,
`0 < γ`, and `ε ∈ (0, 1 / (1 + γ)]`, `σ ↦ quantileAverage (logNormalStdMeasure μ σ) ε γ` has
derivative
`((√2 * erfInv (2 * (γ * ε) - 1) * exp (μ + √2 * σ₀ * erfInv (2 * (γ * ε) - 1)) +
  √2 * erfInv (2 * (1 - ε) - 1) * exp (μ + √2 * σ₀ * erfInv (2 * (1 - ε) - 1))) / 2)`
at `σ₀`. -/
theorem hasDerivAt_quantileAverage_logNormalStdMeasure_scale (μ : ℝ) {σ₀ ε γ : ℝ} (hσ₀ : 0 < σ₀)
    (hγ : 0 < γ) (hε : ε ∈ Ioc 0 (1 / (1 + γ))) :
    HasDerivAt (fun σ ↦ quantileAverage (logNormalStdMeasure μ σ) ε γ)
      ((√2 * Real.erfInv (2 * (γ * ε) - 1) *
            Real.exp (μ + √2 * σ₀ * Real.erfInv (2 * (γ * ε) - 1)) +
          √2 * Real.erfInv (2 * (1 - ε) - 1) *
            Real.exp (μ + √2 * σ₀ * Real.erfInv (2 * (1 - ε) - 1))) / 2) σ₀ := by
  have h1 := hasDerivAt_quantile_logNormalStdMeasure_scale μ hσ₀
    (gamma_mul_mem_Ioo_of_mem_Ioc hγ hε)
  have h2 := hasDerivAt_quantile_logNormalStdMeasure_scale μ hσ₀
    (one_sub_mem_Ioo_of_mem_Ioc hγ hε)
  exact ((h1.add h2).div_const 2).congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ by
    simp only [Pi.add_apply, quantileAverage_def])

/-- **Lognormal congruence in $\sigma$ at $\gamma = 1$.** For every log-mean `μ : ℝ` and positive
log-standard-deviation `0 < σ₀`, the family `σ ↦ logNormalStdMeasure μ σ` is congruent at `σ₀`. -/
theorem isCongruentAt_logNormalStdMeasure_scale (μ : ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    IsCongruentAt (logNormalStdMeasure μ) σ₀ := by
  rw [isCongruentAt_iff, isGammaCongruentAt_iff, hasConstantDerivSignOn_iff]
  refine Or.inl fun ε hε d hd ↦ ?_
  rcases eq_or_lt_of_le hε.1 with rfl | hε0
  · have hev : (fun σ : ℝ ↦ quantileAverage (logNormalStdMeasure μ σ) 0 1) =ᶠ[𝓝 σ₀]
        fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hσ₀] with σ hσ
      exact quantileAverage_zero_left_of_cdf_lt_one (cdf_logNormalStdMeasure_lt_one μ hσ.ne') 1
    exact (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const σ₀ 0) ▸ le_rfl
  · have hd₀ := hasDerivAt_quantileAverage_logNormalStdMeasure_scale μ hσ₀ one_pos ⟨hε0, hε.2⟩
    rw [hd.unique hd₀]
    have hε_le_half : ε ≤ 1 / 2 := by linarith [hε.2]
    rcases eq_or_lt_of_le hε_le_half with rfl | hε_lt
    · norm_num [Real.erfInv_zero]
    · set z : ℝ := √2 * Real.erfInv (2 * (1 - ε) - 1)
      have hy_pos : 2 * (1 - ε) - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hz_pos : 0 < z := mul_pos (Real.sqrt_pos.mpr two_pos) (Real.erfInv_pos_iff.mpr hy_pos)
      have hneg_arg : 2 * ((1 : ℝ) * ε) - 1 = -(2 * (1 - ε) - 1) := by ring
      have hexp_lt : Real.exp (μ + σ₀ * (-z)) < Real.exp (μ + σ₀ * z) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      have hsum_pos :
          0 < (-z * Real.exp (μ + σ₀ * (-z)) + z * Real.exp (μ + σ₀ * z)) / 2 := by
        have hdiff : 0 < z * (Real.exp (μ + σ₀ * z) - Real.exp (μ + σ₀ * (-z))) :=
          mul_pos hz_pos (sub_pos.mpr hexp_lt)
        linarith
      rw [hneg_arg, Real.erfInv_neg]
      convert hsum_pos.le using 2
      dsimp only [z]
      ring_nf

/-- Refutation of lognormal `0`-congruence in `σ` at `σ₀ > 0`. -/
private lemma not_isGammaCongruentAt_logNormalStdMeasure_scale_zero (μ : ℝ) {σ₀ : ℝ}
    (hσ₀ : 0 < σ₀) : ¬ IsGammaCongruentAt (logNormalStdMeasure μ) σ₀ 0 := by
  rw [isGammaCongruentAt_iff]
  let f : ℝ → ℝ → ℝ := fun ε σ ↦ quantileAverage (logNormalStdMeasure μ σ) ε 0
  have hderiv0 : ∀ ε ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun σ ↦ f ε σ)
        (√2 * Real.erfInv (1 - 2 * ε) *
          Real.exp (μ + √2 * σ₀ * Real.erfInv (1 - 2 * ε)) / 2) σ₀ := by
    intro ε hε
    have h1ε : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
    have hd := (hasDerivAt_quantile_logNormalStdMeasure_scale μ hσ₀ h1ε).div_const 2
    rw [show 2 * (1 - ε) - 1 = 1 - 2 * ε by ring] at hd
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun σ ↦ ?_)
    dsimp only [f]
    rw [quantileAverage_def, zero_mul, Measure.quantile_of_nonpos _ le_rfl, zero_add]
  have hmem1 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / (1 + 0)) := ⟨by norm_num, by norm_num⟩
  have hmem2 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / (1 + 0)) := ⟨by norm_num, by norm_num⟩
  have herf_half_pos : 0 < Real.erfInv (1 / 2) :=
    Real.erfInv_pos_iff.mpr ⟨by norm_num, by norm_num⟩
  have hpos1 :
      0 < √2 * Real.erfInv (1 - 2 * (1 / 4 : ℝ)) *
        Real.exp (μ + √2 * σ₀ * Real.erfInv (1 - 2 * (1 / 4 : ℝ))) / 2 := by
    rw [show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num]
    positivity
  have hneg2 :
      √2 * Real.erfInv (1 - 2 * (3 / 4 : ℝ)) *
        Real.exp (μ + √2 * σ₀ * Real.erfInv (1 - 2 * (3 / 4 : ℝ))) / 2 < 0 := by
    rw [show (1 : ℝ) - 2 * (3 / 4) = -(1 / 2) by norm_num, Real.erfInv_neg]
    have hmul_neg : √2 * -Real.erfInv (1 / 2) < 0 :=
      mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr two_pos) (neg_neg_of_pos herf_half_pos)
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hmul_neg (Real.exp_pos _)) two_pos
  exact not_hasConstantDerivSignOn_of_pos_of_neg hmem1 hmem2
    (hderiv0 (1 / 4) ⟨by norm_num, by norm_num⟩) (hderiv0 (3 / 4) ⟨by norm_num, by norm_num⟩)
    hpos1 hneg2

/-- **Refutation of lognormal $\gamma$-congruence in $\sigma$ for $0 \le \gamma < 1$.** For every
log-mean `μ : ℝ`, every positive log-standard-deviation `0 < σ₀`, and every asymmetry weight
`γ ∈ [0, 1)`, the family `σ ↦ logNormalStdMeasure μ σ` is *not* $\gamma$-congruent at `σ₀`. -/
theorem not_isGammaCongruentAt_logNormalStdMeasure_scale (μ : ℝ) {σ₀ γ : ℝ} (hσ₀ : 0 < σ₀)
    (hγ : γ ∈ Ico 0 1) :
    ¬ IsGammaCongruentAt (logNormalStdMeasure μ) σ₀ γ := by
  rcases eq_or_lt_of_le hγ.1 with rfl | hγ_pos
  · exact not_isGammaCongruentAt_logNormalStdMeasure_scale_zero μ hσ₀
  · rw [isGammaCongruentAt_iff]
    have hγ_lt1 : γ < 1 := hγ.2
    have h1γ_pos : 0 < 1 + γ := by linarith
    -- Witness `ε₂ = 1 / (1 + γ)` has strictly negative `σ`-derivative since `γ / (1 + γ) < 1 / 2`.
    let ε₂ : ℝ := 1 / (1 + γ)
    have hε₂_Ioc : ε₂ ∈ Ioc (0 : ℝ) (1 / (1 + γ)) := ⟨by positivity, le_rfl⟩
    have hε₂_mem : ε₂ ∈ Icc (0 : ℝ) (1 / (1 + γ)) := ⟨by positivity, le_rfl⟩
    have hd₂ := hasDerivAt_quantileAverage_logNormalStdMeasure_scale μ hσ₀ hγ_pos hε₂_Ioc
    have harg_eq1 : 2 * (γ * ε₂) - 1 = -((1 - γ) / (1 + γ)) := by dsimp only [ε₂]; field_simp; ring
    have harg_eq2 : 2 * (1 - ε₂) - 1 = -((1 - γ) / (1 + γ)) := by dsimp only [ε₂]; field_simp; ring
    have hfrac_Ioo : (1 - γ) / (1 + γ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) h1γ_pos, (div_lt_one h1γ_pos).mpr (by linarith)⟩
    have herf_pos : 0 < Real.erfInv ((1 - γ) / (1 + γ)) := Real.erfInv_pos_iff.mpr hfrac_Ioo
    have hd₂_neg :
        (√2 * Real.erfInv (2 * (γ * ε₂) - 1) *
              Real.exp (μ + √2 * σ₀ * Real.erfInv (2 * (γ * ε₂) - 1)) +
            √2 * Real.erfInv (2 * (1 - ε₂) - 1) *
              Real.exp (μ + √2 * σ₀ * Real.erfInv (2 * (1 - ε₂) - 1))) / 2 < 0 := by
      rw [harg_eq1, harg_eq2, Real.erfInv_neg]
      have hterm_neg :
          √2 * -Real.erfInv ((1 - γ) / (1 + γ)) *
            Real.exp (μ + √2 * σ₀ * -Real.erfInv ((1 - γ) / (1 + γ))) < 0 :=
        mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr two_pos) (neg_neg_of_pos herf_pos))
          (Real.exp_pos _)
      linarith
    -- Witness `ε₁ = (1 - erf (σ₀⁻¹ + 1)) / 2` has strictly positive `σ`-derivative.
    let x₀ : ℝ := σ₀⁻¹ + 1
    have hx₀_pos : 0 < x₀ := by positivity
    let y₀ : ℝ := TauCeti.Real.erf x₀
    have hy₀_pos : 0 < y₀ := TauCeti.Real.erf_pos hx₀_pos
    have hy₀_lt1 : y₀ < 1 := TauCeti.Real.erf_lt_one x₀
    let ε₁ : ℝ := (1 - y₀) / 2
    have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; linarith
    have hε₁_lt_half : ε₁ < 1 / 2 := by dsimp only [ε₁]; linarith
    have hhalf_lt_end : (1 / 2 : ℝ) < 1 / (1 + γ) :=
      one_div_lt_one_div_of_lt h1γ_pos (by linarith)
    have hε₁_Ioc : ε₁ ∈ Ioc (0 : ℝ) (1 / (1 + γ)) := ⟨hε₁_pos, (hε₁_lt_half.trans hhalf_lt_end).le⟩
    have hε₁_mem : ε₁ ∈ Icc (0 : ℝ) (1 / (1 + γ)) := ⟨hε₁_pos.le, hε₁_Ioc.2⟩
    have hd₁ := hasDerivAt_quantileAverage_logNormalStdMeasure_scale μ hσ₀ hγ_pos hε₁_Ioc
    have hb_erf : Real.erfInv (2 * (1 - ε₁) - 1) = x₀ := by
      rw [show 2 * (1 - ε₁) - 1 = TauCeti.Real.erf x₀ by dsimp only [ε₁, y₀]; ring, Real.erfInv_erf]
    set b : ℝ := √2 * x₀
    have hsqrt2_ge1 : (1 : ℝ) ≤ √2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    have hb_gt_inv : σ₀⁻¹ < b := by
      have h1 : x₀ ≤ b := le_mul_of_one_le_left hx₀_pos.le hsqrt2_ge1
      dsimp only [x₀] at h1; linarith
    have hb_pos : 0 < b := lt_trans (inv_pos.mpr hσ₀) hb_gt_inv
    have hb_term_gt : σ₀⁻¹ < b * Real.exp (σ₀ * b) := by
      calc σ₀⁻¹ < b := hb_gt_inv
        _ = b * 1 := (mul_one b).symm
        _ ≤ b * Real.exp (σ₀ * b) :=
            mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_pos hσ₀ hb_pos).le) hb_pos.le
    -- Upper bound `a * exp (-σ₀ * a) ≤ σ₀⁻¹` on the lower-tail magnitude.
    have hγε₁_lt_half : γ * ε₁ < 1 / 2 := by nlinarith
    have ha_arg_Ioo : 1 - 2 * (γ * ε₁) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by nlinarith⟩
    set a : ℝ := √2 * Real.erfInv (1 - 2 * (γ * ε₁))
    have ha_pos : 0 < a :=
      mul_pos (Real.sqrt_pos.mpr two_pos) (Real.erfInv_pos_iff.mpr ha_arg_Ioo)
    have ha_term_le : a * Real.exp (-(σ₀ * a)) ≤ σ₀⁻¹ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hle : σ₀ * a ≤ Real.exp (σ₀ * a) := by linarith [Real.add_one_le_exp (σ₀ * a)]
      calc a = σ₀⁻¹ * (σ₀ * a) := by field_simp
        _ ≤ σ₀⁻¹ * Real.exp (σ₀ * a) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hσ₀.le)
    have ha_neg_eq : √2 * Real.erfInv (2 * (γ * ε₁) - 1) = -a := by
      rw [show 2 * (γ * ε₁) - 1 = -(1 - 2 * (γ * ε₁)) by ring, Real.erfInv_neg]
      dsimp only [a]; ring
    have hd₁_pos :
        0 < (√2 * Real.erfInv (2 * (γ * ε₁) - 1) *
              Real.exp (μ + √2 * σ₀ * Real.erfInv (2 * (γ * ε₁) - 1)) +
            √2 * Real.erfInv (2 * (1 - ε₁) - 1) *
              Real.exp (μ + √2 * σ₀ * Real.erfInv (2 * (1 - ε₁) - 1))) / 2 := by
      rw [hb_erf]
      have h1 : √2 * σ₀ * Real.erfInv (2 * (γ * ε₁) - 1) = -(σ₀ * a) := by
        calc √2 * σ₀ * Real.erfInv (2 * (γ * ε₁) - 1)
            = σ₀ * (√2 * Real.erfInv (2 * (γ * ε₁) - 1)) := by ring
          _ = σ₀ * (-a) := by rw [ha_neg_eq]
          _ = -(σ₀ * a) := by ring
      have h2 : √2 * σ₀ * x₀ = σ₀ * b := by dsimp only [b]; ring
      rw [h1, ha_neg_eq, h2]
      have hfactor :
          (-a * Real.exp (μ + -(σ₀ * a)) + √2 * x₀ * Real.exp (μ + σ₀ * b)) / 2 =
            Real.exp μ / 2 * (b * Real.exp (σ₀ * b) - a * Real.exp (-(σ₀ * a))) := by
        rw [Real.exp_add, Real.exp_add]; dsimp only [b]; ring
      rw [hfactor]
      exact mul_pos (by positivity) (by linarith)
    exact not_hasConstantDerivSignOn_of_pos_of_neg hε₁_mem hε₂_mem hd₁ hd₂ hd₁_pos hd₂_neg

/-- **Sharp characterization of lognormal $\gamma$-congruence on $[0, 1]$.** For every log-mean
`μ : ℝ`, positive log-standard-deviation `0 < σ₀`, and `γ ∈ [0, 1]`, the scale family
`σ ↦ logNormalStdMeasure μ σ` is $\gamma$-congruent at `σ₀` if and only if `γ = 1`. -/
theorem isGammaCongruentAt_logNormalStdMeasure_scale_iff_of_Icc (μ : ℝ) {σ₀ γ : ℝ} (hσ₀ : 0 < σ₀)
    (hγ : γ ∈ Icc 0 1) :
    IsGammaCongruentAt (logNormalStdMeasure μ) σ₀ γ ↔ γ = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hne
    exact not_isGammaCongruentAt_logNormalStdMeasure_scale μ hσ₀
      ⟨hγ.1, lt_of_le_of_ne hγ.2 hne⟩ h
  · rintro rfl
    exact isCongruentAt_iff.mp (isCongruentAt_logNormalStdMeasure_scale μ hσ₀)

end LogNormal

end Papers.arxiv_2403_14570
