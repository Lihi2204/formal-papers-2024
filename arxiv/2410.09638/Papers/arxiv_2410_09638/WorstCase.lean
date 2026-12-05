module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mahdi El-Mhamdi, Lê-Nguyên Hoang, "On
   Goodhart's law, with an application to value alignment", arXiv:2410.09638 (v1),
   https://arxiv.org/abs/2410.09638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2410_09638.Model
public import TauCeti.Probability.Distributions.AtomMixture
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Pareto.Measurability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Pareto.Support

/-!
# Worst-Case Goodhart's Law with Goal-Dependent Heavy-Tailed Discrepancy

This module formalizes Section 3.6 (`results.tex`, `\label{sec:worst_case}`) and Appendix F
(`appendix.tex`, `\label{app:worst_case}`) of El-Mahdi El-Mhamdi and Lê-Nguyên Hoang,
*"On Goodhart's law, with an application to value alignment"* (`arXiv:2410.09638v1`), under
standard Lean axioms.

When the independence assumption between the true goal $G$ and the discrepancy $\xi = M - G$ is
relaxed while preserving exact conditional centering $\mathbb{E}[\xi \mid G = g] = 0$ and
constant conditional variance $\mathrm{Var}(\xi \mid G = g) = \varepsilon^2$, over-optimizing
$M$ can drive the expected goal $\mathbb{E}_\alpha[G]$ to $-\infty$ as $\alpha \to 0^+$.

## Main declarations

* `Papers.«arxiv-2410.09638».worstCaseGoalMeasure`: the goal law $(-G) \sim \mathrm{Exp}(1)$ on
  $(-\infty, 0]$ with density $p^G(g) = e^g$ for $g \le 0$ and $\mathrm{Var}(G) = 1$.
* `Papers.«arxiv-2410.09638».worstCaseBeta`, `Papers.«arxiv-2410.09638».worstCaseEta`,
  `Papers.«arxiv-2410.09638».worstCaseAtom`: the $g$-dependent Pareto exponent
  $\beta_g = 4 + \frac{1}{1 - g} \in (4, 5]$, scale $\eta_g \in [\varepsilon/2, \varepsilon)$,
  and compensating atom $x_g = -\frac{\beta_g - 1}{\beta_g - 2}\eta_g < 0$.
* `Papers.«arxiv-2410.09638».worstCaseKernel`: the Markov kernel
  $\kappa(g) = \frac{1}{2}\delta_{x_g} + \frac{1}{2}\mathrm{Pareto}(\eta_g, \beta_g - 1)$
  having mean $0$ and variance $\varepsilon^2$ for every $g \in \mathbb{R}$.
* `Papers.«arxiv-2410.09638».worstCaseJointMeasure`: the joint probability measure
  $P = \mu_G \otimes \kappa$ on $\mathbb{R} \times \mathbb{R}$, for which `canonicalGoal` has
  variance $1$ and the regular conditional distribution of `canonicalNoise` given `canonicalGoal`
  equals `worstCaseKernel ε` almost surely.
* `Papers.«arxiv-2410.09638».condExpAbove_worstCase_le`: explicit saddle-point upper bound
  $\mathbb{E}[G \mid G + \xi \ge m] \le -c(\varepsilon)(\sqrt{\ln m}/5 - 1)$ for large $m$.
* `Papers.«arxiv-2410.09638».exists_worstCase_threshold`: existence of top-$\alpha$ quantile
  thresholds $m(\alpha)$ for all sufficiently small $\alpha > 0$.
* `Papers.«arxiv-2410.09638».theorem_worst_case`: for any top-$\alpha$ threshold family
  $m(\alpha)$, $m(\alpha) \to +\infty$ and $\mathbb{E}_\alpha[G] \to -\infty$ as $\alpha \to 0^+$.
* `Papers.«arxiv-2410.09638».theorem_worst_case_exists`: existential statement of Section 3.6
  exhibiting `(P, m)` with $\mathrm{Var}(G) = 1$, conditional mean $0$ and conditional variance
  $\varepsilon^2$, top-$\alpha$ thresholds $m(\alpha) \to +\infty$, and $\mathbb{E}_\alpha[G] \to
  -\infty$.

## Source correspondence

* `\label{sec:worst_case}` (`results.tex`, lines 183–190) in `arXiv:2410.09638v1`:
  `theorem_worst_case_exists`, `theorem_worst_case`, and `exists_worstCase_threshold`.
* `\label{app:worst_case}` (`appendix.tex`, lines 1026–1071) in `arXiv:2410.09638v1`:
  `worstCaseGoalMeasure`, `worstCaseKernel`, `worstCaseJointMeasure`,
  `integral_id_worstCaseKernel`, `variance_id_worstCaseKernel`,
  `condDistrib_canonicalNoise_canonicalGoal_worstCase`, `worstCaseTailProb_le`,
  `le_worstCaseTailProb`, `worstCaseSaddle_I_le`, `ge_worstCaseSaddle_J`,
  `worstCaseSaddle_K_le`, and `condExpAbove_worstCase_le` (noting that lines 1050, 1065, and 1070
  write $\mathbb{E}[G \mid M = m]$ as shorthand for the upper-tail conditional expectation
  $\mathbb{E}[G \mid M \ge m]$; see `README.md#formalization-notes` for mixture normalization
  and atom location details).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal Interval unitInterval

namespace Papers.arxiv_2410_09638

/-! ### 1. State-Dependent Parameters and Bounds -/

/-- The state-dependent Pareto exponent $\beta_g = 4 + \frac{1}{1 - \min(g, 0)}$, which equals
$4 + \frac{1}{1 - g} \in (4, 5]$ for $g \le 0$ and remains globally bounded in $(4, 5]$. -/
def worstCaseBeta (g : ℝ) : ℝ :=
  4 + 1 / (1 - min g 0)

/-- For $g \le 0$, `worstCaseBeta g` simplifies to $4 + \frac{1}{1 - g}$. -/
theorem worstCaseBeta_of_nonpos {g : ℝ} (hg : g ≤ 0) :
    worstCaseBeta g = 4 + 1 / (1 - g) := by
  simp [worstCaseBeta, min_eq_left hg]

/-- `worstCaseBeta` is continuous and hence measurable. -/
theorem measurable_worstCaseBeta : Measurable worstCaseBeta := by
  have hcont : Continuous worstCaseBeta := by
    unfold worstCaseBeta
    refine continuous_const.add (continuous_const.div ?_ fun g ↦ ?_)
    · exact continuous_const.sub (continuous_id.min continuous_const)
    · have : min g 0 ≤ 0 := min_le_right g 0
      linarith
  exact hcont.measurable

/-- Globally, $4 < \beta_g \le 5$. -/
theorem four_lt_worstCaseBeta (g : ℝ) : 4 < worstCaseBeta g := by
  have hmin : min g 0 ≤ 0 := min_le_right g 0
  have hden : 0 < 1 - min g 0 := by linarith
  have hpos : 0 < 1 / (1 - min g 0) := div_pos one_pos hden
  unfold worstCaseBeta
  linarith

/-- Globally, $\beta_g \le 5$. -/
theorem worstCaseBeta_le_five (g : ℝ) : worstCaseBeta g ≤ 5 := by
  have hmin : min g 0 ≤ 0 := min_le_right g 0
  have hden : 1 ≤ 1 - min g 0 := by linarith
  have hle : 1 / (1 - min g 0) ≤ 1 := div_le_one_of_le₀ hden (by linarith)
  unfold worstCaseBeta
  linarith

/-- The denominator factor
$D(\beta) = \left(\frac{\beta - 1}{\beta - 2}\right)^2 + \frac{\beta - 1}{\beta - 3}$
determining the Pareto scale $\eta_g$. -/
def worstCaseScaleDenom (β : ℝ) : ℝ :=
  ((β - 1) / (β - 2)) ^ 2 + (β - 1) / (β - 3)

/-- On $\beta \in (4, 5]$, `worstCaseScaleDenom β` lies strictly between $5/2$ and $8$. -/
theorem worstCaseScaleDenom_bounds {β : ℝ} (h4 : 4 < β) (h5 : β ≤ 5) :
    5 / 2 < worstCaseScaleDenom β ∧ worstCaseScaleDenom β < 8 := by
  have hb2 : 0 < β - 2 := by linarith
  have hb3 : 0 < β - 3 := by linarith
  have hq1_gt : 1 < (β - 1) / (β - 2) := (one_lt_div hb2).2 (by linarith)
  have hq2_ge : 2 ≤ (β - 1) / (β - 3) := (le_div_iff₀ hb3).2 (by linarith)
  have hq1_lt : (β - 1) / (β - 2) < 3 / 2 := (div_lt_div_iff₀ hb2 (by norm_num)).2 (by linarith)
  have hq2_lt : (β - 1) / (β - 3) < 3 := (div_lt_iff₀ hb3).2 (by linarith)
  have hsq_gt : 1 < ((β - 1) / (β - 2)) ^ 2 := by nlinarith
  have hsq_lt : ((β - 1) / (β - 2)) ^ 2 < 9 / 4 := by nlinarith
  unfold worstCaseScaleDenom
  constructor <;> linarith

/-- The state-dependent Pareto scale
$\eta_g = \varepsilon \sqrt{2 / D(\beta_g)}$ calibrated to achieve conditional variance
$\varepsilon^2$. -/
def worstCaseEta (ε g : ℝ) : ℝ :=
  ε * √(2 / worstCaseScaleDenom (worstCaseBeta g))

/-- `worstCaseEta ε` is measurable in `g`. -/
theorem measurable_worstCaseEta (ε : ℝ) : Measurable (worstCaseEta ε) := by
  have hb : Measurable worstCaseBeta := measurable_worstCaseBeta
  have hd : Measurable fun g : ℝ ↦ worstCaseScaleDenom (worstCaseBeta g) := by
    unfold worstCaseScaleDenom
    exact (((hb.sub measurable_const).div (hb.sub measurable_const)).pow_const 2).add
      ((hb.sub measurable_const).div (hb.sub measurable_const))
  unfold worstCaseEta
  exact measurable_const.mul (measurable_const.div hd).sqrt

/-- Positivity of `worstCaseEta ε g` for $\varepsilon > 0$. -/
theorem worstCaseEta_pos {ε : ℝ} (hε : 0 < ε) (g : ℝ) : 0 < worstCaseEta ε g := by
  have hd := (worstCaseScaleDenom_bounds (four_lt_worstCaseBeta g) (worstCaseBeta_le_five g)).1
  exact mul_pos hε (Real.sqrt_pos.2 (div_pos two_pos (by linarith)))

/-- Lower bound $\varepsilon / 2 \le \eta_g$ for $\varepsilon > 0$. -/
theorem half_mul_le_worstCaseEta {ε : ℝ} (hε : 0 < ε) (g : ℝ) :
    ε / 2 ≤ worstCaseEta ε g := by
  have hd := (worstCaseScaleDenom_bounds (four_lt_worstCaseBeta g) (worstCaseBeta_le_five g)).2
  have hd_pos : 0 < worstCaseScaleDenom (worstCaseBeta g) := by
    have := (worstCaseScaleDenom_bounds (four_lt_worstCaseBeta g) (worstCaseBeta_le_five g)).1
    linarith
  have hq : 1 / 4 ≤ 2 / worstCaseScaleDenom (worstCaseBeta g) := by
    rw [div_le_div_iff₀ (by norm_num) hd_pos]
    linarith
  have hsqrt : 1 / 2 ≤ √(2 / worstCaseScaleDenom (worstCaseBeta g)) := by
    calc
      (1 / 2 : ℝ) = √((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = √(1 / 4) := by norm_num
      _ ≤ √(2 / worstCaseScaleDenom (worstCaseBeta g)) := Real.sqrt_le_sqrt hq
  calc
    ε / 2 = ε * (1 / 2) := by ring
    _ ≤ ε * √(2 / worstCaseScaleDenom (worstCaseBeta g)) :=
      mul_le_mul_of_nonneg_left hsqrt hε.le

/-- Upper bound $\eta_g \le 2\varepsilon / \sqrt{5}$ for $\varepsilon > 0$. -/
theorem worstCaseEta_le_two_div_sqrt_five {ε : ℝ} (hε : 0 < ε) (g : ℝ) :
    worstCaseEta ε g ≤ 2 * ε / √5 := by
  have hd := (worstCaseScaleDenom_bounds (four_lt_worstCaseBeta g) (worstCaseBeta_le_five g)).1
  have hq : 2 / worstCaseScaleDenom (worstCaseBeta g) ≤ 4 / 5 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hsqrt : √(2 / worstCaseScaleDenom (worstCaseBeta g)) ≤ 2 / √5 := by
    calc
      √(2 / worstCaseScaleDenom (worstCaseBeta g)) ≤ √(4 / 5) := Real.sqrt_le_sqrt hq
      _ = 2 / √5 := by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  calc
    ε * √(2 / worstCaseScaleDenom (worstCaseBeta g)) ≤ ε * (2 / √5) :=
      mul_le_mul_of_nonneg_left hsqrt hε.le
    _ = 2 * ε / √5 := by ring

/-- Strict upper bound $\eta_g < \varepsilon$ for $\varepsilon > 0$. -/
theorem worstCaseEta_lt {ε : ℝ} (hε : 0 < ε) (g : ℝ) : worstCaseEta ε g < ε := by
  have hle := worstCaseEta_le_two_div_sqrt_five hε g
  have hsqrt5 : (2 : ℝ) < √5 := by
    calc
      (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = √4 := by norm_num
      _ < √5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfrac : 2 * ε / √5 < ε := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  exact hle.trans_lt hfrac

/-- The compensating point-mass location
$x_g = -\frac{\beta_g - 1}{\beta_g - 2}\eta_g$ that centers the $\frac{1}{2}:\frac{1}{2}$
atom-Pareto mixture at mean $0$. -/
def worstCaseAtom (ε g : ℝ) : ℝ :=
  -((worstCaseBeta g - 1) * worstCaseEta ε g / (worstCaseBeta g - 2))

/-- `worstCaseAtom ε` is measurable in `g`. -/
theorem measurable_worstCaseAtom (ε : ℝ) : Measurable (worstCaseAtom ε) := by
  have hb := measurable_worstCaseBeta
  have hη := measurable_worstCaseEta ε
  unfold worstCaseAtom
  exact (((hb.sub measurable_const).mul hη).div (hb.sub measurable_const)).neg

/-- For $\varepsilon > 0$, the compensating atom $x_g$ is strictly negative. -/
theorem worstCaseAtom_neg {ε : ℝ} (hε : 0 < ε) (g : ℝ) : worstCaseAtom ε g < 0 := by
  have hb := four_lt_worstCaseBeta g
  have hη := worstCaseEta_pos hε g
  have hpos : 0 < (worstCaseBeta g - 1) * worstCaseEta ε g / (worstCaseBeta g - 2) :=
    div_pos (mul_pos (by linarith) hη) (by linarith)
  unfold worstCaseAtom
  linarith

/-! ### 2. Conditional Kernel, Goal Law, and Joint Measure -/

/-- Equal mixture weight $w = 1/2 \in [0, 1]$ between the point mass and the Pareto tail. -/
def worstCaseWeight : unitInterval :=
  ⟨1 / 2, by norm_num⟩

/-- Measurability of the state-dependent atom-Pareto mixture family defining `worstCaseKernel`. -/
theorem measurable_worstCaseKernel_aux (ε : ℝ) :
    Measurable fun g : ℝ ↦
      (paretoMeasure (worstCaseEta ε g) (worstCaseBeta g - 1)).atomMixture
        (worstCaseAtom ε g) worstCaseWeight := by
  let pair : ℝ → ℝ × ℝ := fun g ↦ (worstCaseEta ε g, worstCaseBeta g - 1)
  have hpair : Measurable pair :=
    (measurable_worstCaseEta ε).prodMk (measurable_worstCaseBeta.sub measurable_const)
  have hp : Measurable fun g : ℝ ↦ paretoMeasure (pair g).1 (pair g).2 :=
    TauCeti.Probability.measurable_paretoMeasure.comp hpair
  have hc : Measurable (worstCaseAtom ε) := measurable_worstCaseAtom ε
  have hw : Measurable (fun _ : ℝ ↦ worstCaseWeight) := measurable_const
  exact Measure.measurable_atomMixture hp hc hw

/-- The state-dependent conditional law $\kappa(g) = \frac{1}{2}\delta_{x_g} +
\frac{1}{2}\mathrm{Pareto}(\eta_g, \beta_g - 1)$ of the discrepancy $\xi$ given $G = g$. -/
def worstCaseKernel (ε : ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  Kernel.mk
    (fun g ↦
      (paretoMeasure (worstCaseEta ε g) (worstCaseBeta g - 1)).atomMixture
        (worstCaseAtom ε g) worstCaseWeight)
    (measurable_worstCaseKernel_aux ε)

/-- For $\varepsilon > 0$, `worstCaseKernel ε` is a Markov kernel. -/
instance isMarkovKernel_worstCaseKernel (ε : ℝ) [Fact (0 < ε)] :
    IsMarkovKernel (worstCaseKernel ε) := by
  refine ⟨fun g ↦ ?_⟩
  have hη : 0 < worstCaseEta ε g := worstCaseEta_pos Fact.out g
  have hr : 0 < worstCaseBeta g - 1 := by linarith [four_lt_worstCaseBeta g]
  have : IsProbabilityMeasure (paretoMeasure (worstCaseEta ε g) (worstCaseBeta g - 1)) :=
    isProbabilityMeasure_paretoMeasure hη hr
  change IsProbabilityMeasure
    ((paretoMeasure (worstCaseEta ε g) (worstCaseBeta g - 1)).atomMixture
      (worstCaseAtom ε g) worstCaseWeight)
  infer_instance

/-- Unbundled `IsMarkovKernel` constructor for `worstCaseKernel ε` given `hε : 0 < ε`. -/
theorem isMarkovKernel_worstCaseKernel_of_pos {ε : ℝ} (hε : 0 < ε) :
    IsMarkovKernel (worstCaseKernel ε) := by
  have : Fact (0 < ε) := ⟨hε⟩
  infer_instance

/-- For every $\varepsilon > 0$ and $g \in \mathbb{R}$, the conditional expectation of $\xi$ under
`worstCaseKernel ε g` vanishes: $\mathbb{E}[\xi \mid G = g] = 0$. -/
theorem integral_id_worstCaseKernel {ε : ℝ} (hε : 0 < ε) (g : ℝ) :
    ∫ x, x ∂(worstCaseKernel ε g) = 0 := by
  have hη : 0 < worstCaseEta ε g := worstCaseEta_pos hε g
  have hr : 1 < worstCaseBeta g - 1 := by linarith [four_lt_worstCaseBeta g]
  have hint : Integrable id (paretoMeasure (worstCaseEta ε g) (worstCaseBeta g - 1)) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff hη (by linarith)).2 hr
  have hw : (worstCaseWeight : ℝ) = 1 / 2 := rfl
  change ∫ x, x ∂((paretoMeasure (worstCaseEta ε g) (worstCaseBeta g - 1)).atomMixture
    (worstCaseAtom ε g) worstCaseWeight) = 0
  rw [Measure.integral_id_atomMixture _ _ _ hint,
    TauCeti.Probability.integral_id_paretoMeasure hη hr, hw]
  simp only [worstCaseAtom]
  have hb2 : worstCaseBeta g - 2 ≠ 0 := by linarith [four_lt_worstCaseBeta g]
  have hsub : worstCaseBeta g - 1 - 1 = worstCaseBeta g - 2 := by ring
  rw [hsub]
  field_simp [hb2]
  ring

/-- For every $\varepsilon > 0$ and $g \in \mathbb{R}$, the conditional variance of $\xi$ under
`worstCaseKernel ε g` equals $\varepsilon^2$: $\mathrm{Var}(\xi \mid G = g) = \varepsilon^2$. -/
theorem variance_id_worstCaseKernel {ε : ℝ} (hε : 0 < ε) (g : ℝ) :
    variance id (worstCaseKernel ε g) = ε ^ 2 := by
  have hη : 0 < worstCaseEta ε g := worstCaseEta_pos hε g
  have hb := four_lt_worstCaseBeta g
  have hr : 2 < worstCaseBeta g - 1 := by linarith
  have : IsProbabilityMeasure (paretoMeasure (worstCaseEta ε g) (worstCaseBeta g - 1)) :=
    isProbabilityMeasure_paretoMeasure hη (by linarith)
  have hmem : MemLp id 2 (paretoMeasure (worstCaseEta ε g) (worstCaseBeta g - 1)) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    simpa [id_eq] using
      (TauCeti.Probability.integrable_sq_paretoMeasure_iff hη (by linarith)).2 hr
  have hw : (worstCaseWeight : ℝ) = 1 / 2 := rfl
  change variance id
    ((paretoMeasure (worstCaseEta ε g) (worstCaseBeta g - 1)).atomMixture
      (worstCaseAtom ε g) worstCaseWeight) = ε ^ 2
  rw [Measure.variance_id_atomMixture _ _ _ hmem,
    TauCeti.Probability.variance_id_paretoMeasure hη hr,
    TauCeti.Probability.integral_id_paretoMeasure hη (by linarith), hw]
  simp only [worstCaseAtom, worstCaseEta, worstCaseScaleDenom]
  have hd_pos : 0 < ((worstCaseBeta g - 1) / (worstCaseBeta g - 2)) ^ 2 +
      (worstCaseBeta g - 1) / (worstCaseBeta g - 3) := by
    have := (worstCaseScaleDenom_bounds hb (worstCaseBeta_le_five g)).1
    unfold worstCaseScaleDenom at this
    linarith
  have hsq :
      (ε * √(2 / (((worstCaseBeta g - 1) / (worstCaseBeta g - 2)) ^ 2 +
        (worstCaseBeta g - 1) / (worstCaseBeta g - 3)))) ^ 2 =
      ε ^ 2 * (2 / (((worstCaseBeta g - 1) / (worstCaseBeta g - 2)) ^ 2 +
        (worstCaseBeta g - 1) / (worstCaseBeta g - 3))) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg two_pos.le hd_pos.le)]
  have hb1 : worstCaseBeta g - 1 ≠ 0 := by linarith
  have hb2 : worstCaseBeta g - 2 ≠ 0 := by linarith
  have hb3 : worstCaseBeta g - 3 ≠ 0 := by linarith
  have hsub1 : worstCaseBeta g - 1 - 1 = worstCaseBeta g - 2 := by ring
  have hsub2 : worstCaseBeta g - 1 - 2 = worstCaseBeta g - 3 := by ring
  rw [hsub1, hsub2]
  have halg :
      (1 - (1 : ℝ) / 2) *
          ((worstCaseBeta g - 1) * (worstCaseEta ε g) ^ 2 /
            ((worstCaseBeta g - 2) ^ 2 * (worstCaseBeta g - 3))) +
        (1 / 2) * (1 - 1 / 2) *
          (-((worstCaseBeta g - 1) * worstCaseEta ε g / (worstCaseBeta g - 2)) -
            (worstCaseBeta g - 1) * worstCaseEta ε g / (worstCaseBeta g - 2)) ^ 2 =
      (worstCaseEta ε g) ^ 2 / 2 *
        (((worstCaseBeta g - 1) / (worstCaseBeta g - 2)) ^ 2 +
          (worstCaseBeta g - 1) / (worstCaseBeta g - 3)) := by
    field_simp [hb1, hb2, hb3]
    ring
  change (1 - (1 : ℝ) / 2) *
      ((worstCaseBeta g - 1) * (worstCaseEta ε g) ^ 2 /
        ((worstCaseBeta g - 2) ^ 2 * (worstCaseBeta g - 3))) +
    (1 / 2) * (1 - 1 / 2) *
      (-((worstCaseBeta g - 1) * worstCaseEta ε g / (worstCaseBeta g - 2)) -
        (worstCaseBeta g - 1) * worstCaseEta ε g / (worstCaseBeta g - 2)) ^ 2 = ε ^ 2
  rw [halg]
  change (ε * √(2 / (((worstCaseBeta g - 1) / (worstCaseBeta g - 2)) ^ 2 +
    (worstCaseBeta g - 1) / (worstCaseBeta g - 3)))) ^ 2 / 2 *
    (((worstCaseBeta g - 1) / (worstCaseBeta g - 2)) ^ 2 +
      (worstCaseBeta g - 1) / (worstCaseBeta g - 3)) = ε ^ 2
  rw [hsq]
  set D : ℝ := ((worstCaseBeta g - 1) / (worstCaseBeta g - 2)) ^ 2 +
    (worstCaseBeta g - 1) / (worstCaseBeta g - 3)
  have hD : D ≠ 0 := hd_pos.ne'
  field_simp [hD]

/-- The goal distribution $\mu_G$, defined as the pushforward of $\mathrm{Exp}(1)$ under
$h \mapsto -h$, so $-G \sim \mathrm{Exp}(1)$ and $p^G(g) = e^g$ on $(-\infty, 0]$. -/
def worstCaseGoalMeasure : Measure ℝ :=
  (expMeasure 1).map Neg.neg

instance isProbabilityMeasure_worstCaseGoalMeasure :
    IsProbabilityMeasure worstCaseGoalMeasure := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  unfold worstCaseGoalMeasure
  exact (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance

/-- Under `worstCaseGoalMeasure`, $G$ is almost surely strictly negative. -/
theorem ae_neg_worstCaseGoalMeasure : ∀ᵐ g ∂worstCaseGoalMeasure, g < 0 := by
  unfold worstCaseGoalMeasure
  rw [ae_map_iff measurable_neg.aemeasurable measurableSet_Iio]
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with h hh
  simpa using hh

/-- Under `worstCaseGoalMeasure`, $G$ is almost surely nonpositive. -/
theorem ae_nonpos_worstCaseGoalMeasure : ∀ᵐ g ∂worstCaseGoalMeasure, g ≤ 0 := by
  filter_upwards [ae_neg_worstCaseGoalMeasure] with g hg using hg.le

/-- The goal $G$ is square-integrable under `worstCaseGoalMeasure`. -/
theorem memLp_id_worstCaseGoalMeasure : MemLp id 2 worstCaseGoalMeasure := by
  unfold worstCaseGoalMeasure
  rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable measurable_neg.aemeasurable]
  change MemLp (-id) 2 (expMeasure 1)
  exact (TauCeti.Probability.memLp_id_expMeasure one_pos).neg

/-- Under `worstCaseGoalMeasure`, $\mathrm{Var}(G) = 1$. -/
theorem variance_id_worstCaseGoalMeasure : Var[id; worstCaseGoalMeasure] = 1 := by
  have hlaw : HasLaw Neg.neg worstCaseGoalMeasure (expMeasure 1) :=
    ⟨measurable_neg.aemeasurable, rfl⟩
  rw [← hlaw.variance_eq]
  change Var[-id; expMeasure 1] = 1
  rw [variance_neg, TauCeti.Probability.variance_id_expMeasure one_pos]
  norm_num

/-- The joint distribution $P = \mu_G \otimes \kappa$ on $\mathbb{R} \times \mathbb{R}$ for the
worst-case Goodhart construction. -/
def worstCaseJointMeasure (ε : ℝ) : Measure (ℝ × ℝ) :=
  worstCaseGoalMeasure ⊗ₘ worstCaseKernel ε

/-- For $\varepsilon > 0$, `worstCaseJointMeasure ε` is a probability measure. -/
theorem isProbabilityMeasure_worstCaseJointMeasure {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (worstCaseJointMeasure ε) := by
  have : IsMarkovKernel (worstCaseKernel ε) := isMarkovKernel_worstCaseKernel_of_pos hε
  unfold worstCaseJointMeasure
  infer_instance

instance isProbabilityMeasure_worstCaseJointMeasure_fact (ε : ℝ) [Fact (0 < ε)] :
    IsProbabilityMeasure (worstCaseJointMeasure ε) :=
  isProbabilityMeasure_worstCaseJointMeasure Fact.out

/-- Under `worstCaseJointMeasure ε`, `canonicalGoal` has law `worstCaseGoalMeasure`. -/
theorem hasLaw_canonicalGoal_worstCase {ε : ℝ} (hε : 0 < ε) :
    HasLaw canonicalGoal worstCaseGoalMeasure (worstCaseJointMeasure ε) := by
  have : IsMarkovKernel (worstCaseKernel ε) := isMarkovKernel_worstCaseKernel_of_pos hε
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  change (worstCaseGoalMeasure ⊗ₘ worstCaseKernel ε).fst = worstCaseGoalMeasure
  exact Measure.fst_compProd worstCaseGoalMeasure (worstCaseKernel ε)

/-- Under `worstCaseJointMeasure ε`, `canonicalGoal` is square-integrable. -/
theorem memLp_canonicalGoal_worstCase {ε : ℝ} (hε : 0 < ε) :
    MemLp canonicalGoal 2 (worstCaseJointMeasure ε) := by
  have h := memLp_id_worstCaseGoalMeasure
  rw [← (hasLaw_canonicalGoal_worstCase hε).map_eq] at h
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    measurable_fst.aemeasurable).1 h

/-- Under `worstCaseJointMeasure ε`, $\mathrm{Var}(G) = 1$. -/
theorem variance_canonicalGoal_worstCase {ε : ℝ} (hε : 0 < ε) :
    Var[canonicalGoal; worstCaseJointMeasure ε] = 1 := by
  rw [(hasLaw_canonicalGoal_worstCase hε).variance_eq, variance_id_worstCaseGoalMeasure]

/-- Under `worstCaseJointMeasure ε`, the regular conditional distribution of `canonicalNoise`
given `canonicalGoal` agrees almost surely with `worstCaseKernel ε`. -/
theorem condDistrib_canonicalNoise_canonicalGoal_worstCase {ε : ℝ} [Fact (0 < ε)] :
    condDistrib canonicalNoise canonicalGoal (worstCaseJointMeasure ε) =ᵐ[
      (worstCaseJointMeasure ε).map canonicalGoal] worstCaseKernel ε := by
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    measurable_fst measurable_snd ?_
  have hid : (fun x : ℝ × ℝ ↦ (x.1, x.2)) = id := by ext x <;> rfl
  rw [hid, Measure.map_id]
  change worstCaseJointMeasure ε = (worstCaseJointMeasure ε).map canonicalGoal ⊗ₘ worstCaseKernel ε
  rw [(hasLaw_canonicalGoal_worstCase Fact.out).map_eq]
  rfl

/-- Almost surely under the law of $G$, the regular conditional distribution of $\xi$ given $G$
has mean $0$ and variance $\varepsilon^2$. -/
theorem ae_condDistrib_mean_zero_and_variance_eq {ε : ℝ} [Fact (0 < ε)] :
    ∀ᵐ g ∂(worstCaseJointMeasure ε).map canonicalGoal,
      (∫ x, x ∂(condDistrib canonicalNoise canonicalGoal (worstCaseJointMeasure ε) g) = 0) ∧
      (variance id (condDistrib canonicalNoise canonicalGoal (worstCaseJointMeasure ε) g) =
        ε ^ 2) := by
  filter_upwards [condDistrib_canonicalNoise_canonicalGoal_worstCase] with g hg
  rw [hg]
  exact ⟨integral_id_worstCaseKernel Fact.out g, variance_id_worstCaseKernel Fact.out g⟩

/-! ### 3. Conditional Tail Probability and Integral Representations -/

/-- The conditional upper-tail probability
$P(m, g) = \mathbb{P}[\xi \ge m - g \mid G = g]$ under `worstCaseKernel ε g`. -/
def worstCaseTailProb (ε m g : ℝ) : ℝ :=
  (worstCaseKernel ε g).real (Set.Ici (m - g))

/-- `worstCaseTailProb ε m` is measurable in `g`. -/
theorem measurable_worstCaseTailProb {ε : ℝ} (hε : 0 < ε) (m : ℝ) :
    Measurable (worstCaseTailProb ε m) := by
  have : IsMarkovKernel (worstCaseKernel ε) := isMarkovKernel_worstCaseKernel_of_pos hε
  have h1 : Measurable fun g : ℝ ↦ (worstCaseKernel ε g) (Set.Ici (m - g)) := by
    have hs : MeasurableSet {p : ℝ × ℝ | m - p.1 ≤ p.2} :=
      measurableSet_le (measurable_const.sub measurable_fst) measurable_snd
    have heq : (fun g : ℝ ↦ (worstCaseKernel ε g) (Set.Ici (m - g))) =
        fun g : ℝ ↦ (worstCaseKernel ε g) (Prod.mk g ⁻¹' {p : ℝ × ℝ | m - p.1 ≤ p.2}) := by
      ext g
      congr 1
    rw [heq]
    exact Kernel.measurable_kernel_prodMk_left (κ := worstCaseKernel ε) hs
  exact h1.ennreal_toReal

theorem worstCaseTailProb_nonneg {ε : ℝ} (hε : 0 < ε) (m g : ℝ) :
    0 ≤ worstCaseTailProb ε m g := by
  have : IsMarkovKernel (worstCaseKernel ε) := isMarkovKernel_worstCaseKernel_of_pos hε
  exact measureReal_nonneg

theorem worstCaseTailProb_le_one {ε : ℝ} (hε : 0 < ε) (m g : ℝ) :
    worstCaseTailProb ε m g ≤ 1 := by
  have : IsMarkovKernel (worstCaseKernel ε) := isMarkovKernel_worstCaseKernel_of_pos hε
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- `worstCaseTailProb ε m g` is antitone in the threshold $m$. -/
theorem worstCaseTailProb_antitone {ε : ℝ} (hε : 0 < ε) (g : ℝ) :
    Antitone (fun m ↦ worstCaseTailProb ε m g) := by
  intro m₁ m₂ hm
  have : IsMarkovKernel (worstCaseKernel ε) := isMarkovKernel_worstCaseKernel_of_pos hε
  exact measureReal_mono (Set.Ici_subset_Ici.2 (by linarith))

private theorem paretoMeasure_real_Ici {η r a : ℝ} (hη : 0 < η) (hr : 0 < r) :
    (paretoMeasure η r).real (Set.Ici a) = if a < η then 1 else (η / a) ^ r := by
  have : IsProbabilityMeasure (paretoMeasure η r) := isProbabilityMeasure_paretoMeasure hη hr
  have hnull : NullSingletonClass (paretoMeasure η r) := by
    rw [paretoMeasure]
    infer_instance
  have hcompl : (Set.Ici a : Set ℝ) = (Set.Iic a)ᶜ ∪ {a} := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_compl_iff, Set.mem_Iic, not_le,
      Set.mem_singleton_iff]
    rw [le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint ((Set.Iic a)ᶜ : Set ℝ) {a} := by
    rw [Set.disjoint_singleton_right]
    simp
  have hsing : (paretoMeasure η r).real {a} = 0 := by
    simp [Measure.real, measure_singleton]
  have hcompl_eq :
      (paretoMeasure η r).real (Set.Iic a)ᶜ = 1 - (paretoMeasure η r).real (Set.Iic a) := by
    have huniv :
        (paretoMeasure η r).real (Set.Iic a) + (paretoMeasure η r).real (Set.Iic a)ᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right measurableSet_Iic.compl,
        Set.union_compl_self, probReal_univ]
    linarith
  rw [hcompl, measureReal_union hdisj (measurableSet_singleton _), hsing,
    add_zero, hcompl_eq, ← cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq hη hr]
  split_ifs <;> ring

/-- Exact closed form of $P(m, g)$ whenever $m - g \ge \eta_g$:
$P(m, g) = \frac{1}{2} \left(\frac{\eta_g}{m - g}\right)^{\beta_g - 1}$. -/
theorem worstCaseTailProb_eq_of_eta_le {ε m g : ℝ} (hε : 0 < ε) (hmg : worstCaseEta ε g ≤ m - g) :
    worstCaseTailProb ε m g =
      (1 / 2) * (worstCaseEta ε g / (m - g)) ^ (worstCaseBeta g - 1) := by
  have hη : 0 < worstCaseEta ε g := worstCaseEta_pos hε g
  have hb := four_lt_worstCaseBeta g
  have hr : 0 < worstCaseBeta g - 1 := by linarith
  have hatom_not : worstCaseAtom ε g ∉ Set.Ici (m - g) := by
    simp only [Set.mem_Ici, not_le]
    linarith [worstCaseAtom_neg hε g]
  have : IsProbabilityMeasure (paretoMeasure (worstCaseEta ε g) (worstCaseBeta g - 1)) :=
    isProbabilityMeasure_paretoMeasure hη hr
  have hw : (worstCaseWeight : ℝ) = 1 / 2 := rfl
  change ((paretoMeasure (worstCaseEta ε g) (worstCaseBeta g - 1)).atomMixture
    (worstCaseAtom ε g) worstCaseWeight).real (Set.Ici (m - g)) = _
  rw [Measure.atomMixture_real_apply _ _ _ measurableSet_Ici,
    Set.indicator_of_notMem hatom_not, mul_zero, zero_add, paretoMeasure_real_Ici hη hr,
    ite_eq_right (not_lt.2 hmg), hw]
  ring

/-- General formula for $P(m, g)$ for any $m \ge 0$ and $g < 0$:
$P(m, g) = \frac{1}{2}\min\left(1, \left(\frac{\eta_g}{m - g}\right)^{\beta_g - 1}\right)$. -/
theorem worstCaseTailProb_of_nonneg_of_neg {ε m g : ℝ} (hε : 0 < ε) (hm : 0 ≤ m) (hg : g < 0) :
    worstCaseTailProb ε m g =
      (1 / 2) * min 1 ((worstCaseEta ε g / (m - g)) ^ (worstCaseBeta g - 1)) := by
  have hη : 0 < worstCaseEta ε g := worstCaseEta_pos hε g
  have hb := four_lt_worstCaseBeta g
  have hr : 0 < worstCaseBeta g - 1 := by linarith
  have hmg_pos : 0 < m - g := by linarith
  by_cases hmg : worstCaseEta ε g ≤ m - g
  · rw [worstCaseTailProb_eq_of_eta_le hε hmg]
    have hdiv_le : worstCaseEta ε g / (m - g) ≤ 1 := (div_le_one hmg_pos).2 hmg
    have hpow_le : (worstCaseEta ε g / (m - g)) ^ (worstCaseBeta g - 1) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hη.le hmg_pos.le) hdiv_le hr.le
    rw [min_eq_right hpow_le]
  · push Not at hmg
    have hatom_not : worstCaseAtom ε g ∉ Set.Ici (m - g) := by
      simp only [Set.mem_Ici, not_le]
      linarith [worstCaseAtom_neg hε g]
    have : IsProbabilityMeasure (paretoMeasure (worstCaseEta ε g) (worstCaseBeta g - 1)) :=
      isProbabilityMeasure_paretoMeasure hη hr
    have hdiv_ge : 1 ≤ worstCaseEta ε g / (m - g) := (one_le_div hmg_pos).2 hmg.le
    have hpow_ge : 1 ≤ (worstCaseEta ε g / (m - g)) ^ (worstCaseBeta g - 1) :=
      Real.one_le_rpow hdiv_ge hr.le
    have hw : (worstCaseWeight : ℝ) = 1 / 2 := rfl
    change ((paretoMeasure (worstCaseEta ε g) (worstCaseBeta g - 1)).atomMixture
      (worstCaseAtom ε g) worstCaseWeight).real (Set.Ici (m - g)) = _
    rw [Measure.atomMixture_real_apply _ _ _ measurableSet_Ici,
      Set.indicator_of_notMem hatom_not, mul_zero, zero_add, paretoMeasure_real_Ici hη hr,
      ite_eq_left hmg, min_eq_left hpow_ge, hw]
    ring

/-- Exact closed form of $P(m, g)$ for $m \ge \varepsilon$ and $g \le 0$:
$P(m, g) = \frac{1}{2} \left(\frac{\eta_g}{m - g}\right)^{3 + \frac{1}{1 - g}}$. -/
theorem worstCaseTailProb_eq {ε m g : ℝ} (hε : 0 < ε) (hm : ε ≤ m) (hg : g ≤ 0) :
    worstCaseTailProb ε m g =
      (1 / 2) * (worstCaseEta ε g / (m - g)) ^ (3 + 1 / (1 - g)) := by
  have hmg : worstCaseEta ε g ≤ m - g := by linarith [worstCaseEta_lt hε g]
  rw [worstCaseTailProb_eq_of_eta_le hε hmg, worstCaseBeta_of_nonpos hg]
  have hexp : 4 + 1 / (1 - g) - 1 = 3 + 1 / (1 - g) := by ring
  rw [hexp]

/-- Scale-dependent upper constant
$C_{\mathrm{high}}(\varepsilon) = \frac{1}{2}\max(\varepsilon^3, \varepsilon^4)$. -/
def worstCaseHighConst (ε : ℝ) : ℝ :=
  (1 / 2) * max (ε ^ 3) (ε ^ 4)

/-- Scale-dependent lower constant
$C_{\mathrm{low}}(\varepsilon) = \frac{1}{2}\min((\varepsilon/4)^3, (\varepsilon/4)^4)$. -/
def worstCaseLowConst (ε : ℝ) : ℝ :=
  (1 / 2) * min ((ε / 4) ^ 3) ((ε / 4) ^ 4)

theorem worstCaseHighConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < worstCaseHighConst ε :=
  mul_pos (by norm_num) (lt_max_of_lt_left (pow_pos hε 3))

theorem worstCaseLowConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < worstCaseLowConst ε :=
  mul_pos (by norm_num) (lt_min (pow_pos (by positivity) 3) (pow_pos (by positivity) 4))

/-- Upper bound $P(m, g) \le C_{\mathrm{high}}(\varepsilon) m^{-3} \exp(-\frac{\ln m}{1 - g})$
for $m \ge \max(1, \varepsilon)$ and $g \le 0$. -/
theorem worstCaseTailProb_le {ε m g : ℝ} (hε : 0 < ε) (hm1 : 1 ≤ m) (hmε : ε ≤ m) (hg : g ≤ 0) :
    worstCaseTailProb ε m g ≤
      worstCaseHighConst ε * m ^ (-3 : ℝ) * Real.exp (-(Real.log m / (1 - g))) := by
  rw [worstCaseTailProb_eq hε hmε hg]
  have hm_pos : 0 < m := by linarith
  have hden_ge : 1 ≤ 1 - g := by linarith
  have hden_pos : 0 < 1 - g := by linarith
  have hexp_ge : 3 ≤ 3 + 1 / (1 - g) := by linarith [div_nonneg zero_le_one hden_pos.le]
  have hexp_le : 3 + 1 / (1 - g) ≤ 4 := by
    have : 1 / (1 - g) ≤ 1 := div_le_one_of_le₀ hden_ge hden_pos.le
    linarith
  have hη_le : worstCaseEta ε g ≤ ε := (worstCaseEta_lt hε g).le
  have hmg_ge : m ≤ m - g := by linarith
  have hbase_le : worstCaseEta ε g / (m - g) ≤ ε / m := by
    calc
      worstCaseEta ε g / (m - g) ≤ ε / (m - g) :=
        div_le_div_of_nonneg_right hη_le (by linarith)
      _ ≤ ε / m := div_le_div_of_nonneg_left hε.le hm_pos hmg_ge
  have hpow1 : (worstCaseEta ε g / (m - g)) ^ (3 + 1 / (1 - g)) ≤
      (ε / m) ^ (3 + 1 / (1 - g)) :=
    Real.rpow_le_rpow (div_nonneg (worstCaseEta_pos hε g).le (by linarith)) hbase_le
      (by linarith)
  have hdiv : (ε / m) ^ (3 + 1 / (1 - g)) =
      ε ^ (3 + 1 / (1 - g)) * m ^ (-(3 + 1 / (1 - g))) := by
    rw [Real.div_rpow hε.le hm_pos.le, div_eq_mul_inv, Real.rpow_neg hm_pos.le]
  have hε_pow : ε ^ (3 + 1 / (1 - g)) ≤ max (ε ^ 3) (ε ^ 4) := by
    rcases le_or_gt ε 1 with hε1 | hε1
    · have : ε ^ (3 + 1 / (1 - g)) ≤ ε ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hε hε1 hexp_ge
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      exact this.trans (le_max_left _ _)
    · have : ε ^ (3 + 1 / (1 - g)) ≤ ε ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hε1.le hexp_le
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      exact this.trans (le_max_right _ _)
  have hm_pow : m ^ (-(3 + 1 / (1 - g))) = m ^ (-3 : ℝ) * Real.exp (-(Real.log m / (1 - g))) := by
    rw [show -(3 + 1 / (1 - g)) = (-3 : ℝ) + -(1 / (1 - g)) by ring, Real.rpow_add hm_pos,
      Real.rpow_def_of_pos hm_pos (y := -(1 / (1 - g))), mul_neg, mul_one_div]
  calc
    (1 / 2) * (worstCaseEta ε g / (m - g)) ^ (3 + 1 / (1 - g))
        ≤ (1 / 2) * (ε / m) ^ (3 + 1 / (1 - g)) := by gcongr
    _ = (1 / 2) * (ε ^ (3 + 1 / (1 - g)) * m ^ (-(3 + 1 / (1 - g)))) := by rw [hdiv]
    _ ≤ (1 / 2) * (max (ε ^ 3) (ε ^ 4) * m ^ (-(3 + 1 / (1 - g)))) := by gcongr
    _ = worstCaseHighConst ε * m ^ (-3 : ℝ) * Real.exp (-(Real.log m / (1 - g))) := by
      rw [hm_pow, worstCaseHighConst]
      ring

/-- Lower bound $C_{\mathrm{low}}(\varepsilon) m^{-3} \exp(-\frac{\ln m}{1 - g}) \le P(m, g)$
for $m \ge \max(1, \varepsilon)$ and $-m \le g \le 0$. -/
theorem le_worstCaseTailProb {ε m g : ℝ} (hε : 0 < ε) (hm1 : 1 ≤ m) (hmε : ε ≤ m)
    (hgm : -m ≤ g) (hg : g ≤ 0) :
    worstCaseLowConst ε * m ^ (-3 : ℝ) * Real.exp (-(Real.log m / (1 - g))) ≤
      worstCaseTailProb ε m g := by
  rw [worstCaseTailProb_eq hε hmε hg]
  have hm_pos : 0 < m := by linarith
  have hden_ge : 1 ≤ 1 - g := by linarith
  have hden_pos : 0 < 1 - g := by linarith
  have hexp_ge : 3 ≤ 3 + 1 / (1 - g) := by linarith [div_nonneg zero_le_one hden_pos.le]
  have hexp_le : 3 + 1 / (1 - g) ≤ 4 := by
    have : 1 / (1 - g) ≤ 1 := div_le_one_of_le₀ hden_ge hden_pos.le
    linarith
  have hη_ge : ε / 2 ≤ worstCaseEta ε g := half_mul_le_worstCaseEta hε g
  have hmg_pos : 0 < m - g := by linarith
  have hmg_le : m - g ≤ 2 * m := by linarith
  have hbase_ge : (ε / 4) / m ≤ worstCaseEta ε g / (m - g) := by
    calc
      (ε / 4) / m = (ε / 2) / (2 * m) := by ring
      _ ≤ worstCaseEta ε g / (2 * m) := div_le_div_of_nonneg_right hη_ge (by positivity)
      _ ≤ worstCaseEta ε g / (m - g) :=
        div_le_div_of_nonneg_left (worstCaseEta_pos hε g).le hmg_pos hmg_le
  have hpow1 : ((ε / 4) / m) ^ (3 + 1 / (1 - g)) ≤
      (worstCaseEta ε g / (m - g)) ^ (3 + 1 / (1 - g)) :=
    Real.rpow_le_rpow (by positivity) hbase_ge (by linarith)
  have hdiv : ((ε / 4) / m) ^ (3 + 1 / (1 - g)) =
      (ε / 4) ^ (3 + 1 / (1 - g)) * m ^ (-(3 + 1 / (1 - g))) := by
    rw [Real.div_rpow (by positivity) hm_pos.le, div_eq_mul_inv, Real.rpow_neg hm_pos.le]
  have hε_pow : min ((ε / 4) ^ 3) ((ε / 4) ^ 4) ≤ (ε / 4) ^ (3 + 1 / (1 - g)) := by
    rcases le_or_gt (ε / 4) 1 with hε1 | hε1
    · have : (ε / 4) ^ (4 : ℝ) ≤ (ε / 4) ^ (3 + 1 / (1 - g)) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hε1 hexp_le
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      exact (min_le_right _ _).trans this
    · have : (ε / 4) ^ (3 : ℝ) ≤ (ε / 4) ^ (3 + 1 / (1 - g)) :=
        Real.rpow_le_rpow_of_exponent_le hε1.le hexp_ge
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      exact (min_le_left _ _).trans this
  have hm_pow : m ^ (-(3 + 1 / (1 - g))) = m ^ (-3 : ℝ) * Real.exp (-(Real.log m / (1 - g))) := by
    rw [show -(3 + 1 / (1 - g)) = (-3 : ℝ) + -(1 / (1 - g)) by ring, Real.rpow_add hm_pos,
      Real.rpow_def_of_pos hm_pos (y := -(1 / (1 - g))), mul_neg, mul_one_div]
  calc
    worstCaseLowConst ε * m ^ (-3 : ℝ) * Real.exp (-(Real.log m / (1 - g)))
        = (1 / 2) * (min ((ε / 4) ^ 3) ((ε / 4) ^ 4) * m ^ (-(3 + 1 / (1 - g)))) := by
          rw [hm_pow, worstCaseLowConst]
          ring
    _ ≤ (1 / 2) * ((ε / 4) ^ (3 + 1 / (1 - g)) * m ^ (-(3 + 1 / (1 - g)))) := by gcongr
    _ = (1 / 2) * ((ε / 4) / m) ^ (3 + 1 / (1 - g)) := by rw [hdiv]
    _ ≤ (1 / 2) * (worstCaseEta ε g / (m - g)) ^ (3 + 1 / (1 - g)) := by gcongr

/-- Exact integral formula for the top-$m$ proxy probability under `worstCaseJointMeasure ε`:
$P[G + \xi \ge m] = \int_0^\infty e^{-h} P(m, -h)\,dh$. -/
theorem worstCase_tail_prob_eq_integral {ε : ℝ} (hε : 0 < ε) (m : ℝ) :
    (worstCaseJointMeasure ε).real
      (topQuantileEvent (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z) m) =
      ∫ h in Set.Ioi (0 : ℝ), Real.exp (-h) * worstCaseTailProb ε m (-h) := by
  have : IsMarkovKernel (worstCaseKernel ε) := isMarkovKernel_worstCaseKernel_of_pos hε
  have : IsProbabilityMeasure (worstCaseJointMeasure ε) :=
    isProbabilityMeasure_worstCaseJointMeasure hε
  let M : ℝ × ℝ → ℝ := fun z ↦ canonicalGoal z + canonicalNoise z
  let s : Set (ℝ × ℝ) := topQuantileEvent M m
  have hs : MeasurableSet s := measurableSet_topQuantileEvent (by fun_prop) m
  have hint_ind : Integrable (s.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ))) (worstCaseJointMeasure ε) :=
    (integrable_const (1 : ℝ)).indicator hs
  have h1 : (worstCaseJointMeasure ε).real s =
      ∫ g, worstCaseTailProb ε m g ∂worstCaseGoalMeasure := by
    rw [← integral_indicator_one hs]
    change ∫ z, s.indicator (fun _ ↦ (1 : ℝ)) z ∂(worstCaseGoalMeasure ⊗ₘ worstCaseKernel ε) = _
    rw [Measure.integral_compProd hint_ind]
    congr 1
    funext g
    have hsec : (fun x : ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ)) (g, x)) =
        (Set.Ici (m - g)).indicator (fun _ ↦ (1 : ℝ)) := by
      funext x
      by_cases hx : m - g ≤ x
      · have hmem : (g, x) ∈ s := by simp [s, M]; linarith
        simp [hmem, hx]
      · have hmem : (g, x) ∉ s := by simp [s, M]; linarith
        simp [hmem, hx]
    rw [hsec, integral_indicator measurableSet_Ici, MeasureTheory.setIntegral_const, smul_eq_mul,
      mul_one]
    rfl
  rw [h1, worstCaseGoalMeasure,
    integral_map measurable_neg.aemeasurable
      (measurable_worstCaseTailProb hε m).aestronglyMeasurable,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
  simp [smul_eq_mul]

/-- Exact integral formula for the unnormalized conditioned goal integral under
`worstCaseJointMeasure ε`:
$\int_{G + \xi \ge m} G\,dP = -\int_0^\infty e^{-h} h P(m, -h)\,dh$. -/
theorem worstCase_setIntegral_goal_eq {ε : ℝ} (hε : 0 < ε) (m : ℝ) :
    ∫ z in topQuantileEvent (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z) m,
      canonicalGoal z ∂(worstCaseJointMeasure ε) =
      -(∫ h in Set.Ioi (0 : ℝ), Real.exp (-h) * (h * worstCaseTailProb ε m (-h))) := by
  have : IsMarkovKernel (worstCaseKernel ε) := isMarkovKernel_worstCaseKernel_of_pos hε
  have : IsProbabilityMeasure (worstCaseJointMeasure ε) :=
    isProbabilityMeasure_worstCaseJointMeasure hε
  let M : ℝ × ℝ → ℝ := fun z ↦ canonicalGoal z + canonicalNoise z
  let s : Set (ℝ × ℝ) := topQuantileEvent M m
  have hs : MeasurableSet s := measurableSet_topQuantileEvent (by fun_prop) m
  have hint_G : Integrable canonicalGoal (worstCaseJointMeasure ε) :=
    (memLp_canonicalGoal_worstCase hε).integrable one_le_two
  have hint_ind : Integrable (s.indicator canonicalGoal) (worstCaseJointMeasure ε) :=
    hint_G.indicator hs
  have h1 : ∫ z in s, canonicalGoal z ∂(worstCaseJointMeasure ε) =
      ∫ g, g * worstCaseTailProb ε m g ∂worstCaseGoalMeasure := by
    rw [← integral_indicator hs]
    change ∫ z, s.indicator canonicalGoal z ∂(worstCaseGoalMeasure ⊗ₘ worstCaseKernel ε) = _
    rw [Measure.integral_compProd hint_ind]
    congr 1
    funext g
    have hsec : (fun x : ℝ ↦ s.indicator canonicalGoal (g, x)) =
        (Set.Ici (m - g)).indicator (fun _ ↦ g) := by
      funext x
      by_cases hx : m - g ≤ x
      · have hmem : (g, x) ∈ s := by simp [s, M]; linarith
        simp [hmem, hx]
      · have hmem : (g, x) ∉ s := by simp [s, M]; linarith
        simp [hmem, hx]
    rw [hsec, integral_indicator measurableSet_Ici, MeasureTheory.setIntegral_const, smul_eq_mul,
      mul_comm]
    rfl
  have hmeas_prod : AEStronglyMeasurable (fun g : ℝ ↦ g * worstCaseTailProb ε m g)
      worstCaseGoalMeasure :=
    (measurable_id.mul (measurable_worstCaseTailProb hε m)).aestronglyMeasurable
  rw [h1, worstCaseGoalMeasure, integral_map measurable_neg.aemeasurable hmeas_prod,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ ?_
  simp only [one_mul, smul_eq_mul]
  ring

/-! ### 4. Saddle-Point Integral Bounds -/

/-- The saddle-point integrand $f_\ell(h) = \exp\left(-\frac{\ell^2}{1 + h} - h\right)$. -/
def worstCaseSaddleIntegrand (ℓ h : ℝ) : ℝ :=
  Real.exp (-(ℓ ^ 2 / (1 + h)) - h)

theorem worstCaseSaddleIntegrand_pos (ℓ h : ℝ) : 0 < worstCaseSaddleIntegrand ℓ h :=
  Real.exp_pos _

theorem measurable_worstCaseSaddleIntegrand (ℓ : ℝ) :
    Measurable (worstCaseSaddleIntegrand ℓ) := by
  unfold worstCaseSaddleIntegrand
  exact ((measurable_const.div (measurable_const.add measurable_id)).neg.sub measurable_id).exp

theorem worstCaseSaddleIntegrand_le_exp_neg {ℓ h : ℝ} (hh : 0 ≤ h) :
    worstCaseSaddleIntegrand ℓ h ≤ Real.exp (-h) := by
  unfold worstCaseSaddleIntegrand
  refine Real.exp_le_exp.2 ?_
  have : 0 ≤ ℓ ^ 2 / (1 + h) := div_nonneg (sq_nonneg ℓ) (by linarith)
  linarith

theorem integrableOn_worstCaseSaddleIntegrand (ℓ : ℝ) :
    IntegrableOn (worstCaseSaddleIntegrand ℓ) (Set.Ioi (0 : ℝ)) := by
  refine (integrableOn_exp_neg_Ioi 0).mono'
    (measurable_worstCaseSaddleIntegrand ℓ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
  rw [Real.norm_of_nonneg (worstCaseSaddleIntegrand_pos ℓ h).le]
  exact worstCaseSaddleIntegrand_le_exp_neg (Set.mem_Ioi.1 hh).le

theorem intervalIntegrable_worstCaseSaddleIntegrand (ℓ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (worstCaseSaddleIntegrand ℓ) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (integrableOn_worstCaseSaddleIntegrand ℓ).mono_set fun x hx ↦ ha.trans_lt hx.1

/-- Decomposition of the saddle-point integral on $(0, \infty)$ into $I(\ell) + J(\ell) + K(\ell)$
for $\ell \ge 10$. -/
theorem worstCaseSaddle_split {ℓ : ℝ} (hℓ : 10 ≤ ℓ) :
    ∫ h in Set.Ioi (0 : ℝ), worstCaseSaddleIntegrand ℓ h =
      (∫ h in (0 : ℝ)..(ℓ / 5 - 1), worstCaseSaddleIntegrand ℓ h) +
      (∫ h in (ℓ / 5 - 1)..(5 * ℓ), worstCaseSaddleIntegrand ℓ h) +
      (∫ h in Set.Ioi (5 * ℓ), worstCaseSaddleIntegrand ℓ h) := by
  have ha0 : (0 : ℝ) ≤ ℓ / 5 - 1 := by linarith
  have hab : ℓ / 5 - 1 ≤ 5 * ℓ := by linarith
  have hb0 : (0 : ℝ) ≤ 5 * ℓ := by linarith
  have hint := integrableOn_worstCaseSaddleIntegrand ℓ
  have h1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 (5 * ℓ) ∪ Set.Ioi (5 * ℓ) :=
    (Set.Ioc_union_Ioi_eq_Ioi hb0).symm
  have h2 : Set.Ioc (0 : ℝ) (5 * ℓ) = Set.Ioc 0 (ℓ / 5 - 1) ∪ Set.Ioc (ℓ / 5 - 1) (5 * ℓ) :=
    (Set.Ioc_union_Ioc_eq_Ioc ha0 hab).symm
  have hdisj1 : Disjoint (Set.Ioc (0 : ℝ) (5 * ℓ)) (Set.Ioi (5 * ℓ)) :=
    Set.Ioc_disjoint_Ioi_same
  have hdisj2 : Disjoint (Set.Ioc (0 : ℝ) (ℓ / 5 - 1)) (Set.Ioc (ℓ / 5 - 1) (5 * ℓ)) :=
    Set.disjoint_iff.2 fun x hx ↦ not_lt.2 hx.1.2 hx.2.1
  rw [h1, setIntegral_union hdisj1 measurableSet_Ioi
    (hint.mono_set (Set.Ioc_subset_Ioi_self)) (hint.mono_set (Set.Ioi_subset_Ioi hb0))]
  rw [h2, setIntegral_union hdisj2 measurableSet_Ioc
    (hint.mono_set (Set.Ioc_subset_Ioi_self))
    (hint.mono_set fun x hx ↦ ha0.trans_lt hx.1)]
  rw [intervalIntegral.integral_of_le ha0, intervalIntegral.integral_of_le hab]

/-- Lower-tail saddle integral bound $I(\ell) \le (\ell / 5 - 1) e^{-5\ell}$ for $\ell \ge 10$. -/
theorem worstCaseSaddle_I_le {ℓ : ℝ} (hℓ : 10 ≤ ℓ) :
    ∫ h in (0 : ℝ)..(ℓ / 5 - 1), worstCaseSaddleIntegrand ℓ h ≤
      (ℓ / 5 - 1) * Real.exp (-5 * ℓ) := by
  have ha0 : (0 : ℝ) ≤ ℓ / 5 - 1 := by linarith
  have hmono := intervalIntegral.integral_mono_on ha0
    (intervalIntegrable_worstCaseSaddleIntegrand ℓ le_rfl ha0)
    (intervalIntegrable_const (c := Real.exp (-5 * ℓ))) fun h hh ↦ by
      have hh0 : 0 ≤ h := hh.1
      have hh1 : 1 + h ≤ ℓ / 5 := by linarith [hh.2]
      have hpos : 0 < 1 + h := by linarith
      have hquot : 5 * ℓ ≤ ℓ ^ 2 / (1 + h) := by
        rw [le_div_iff₀ hpos]
        nlinarith
      unfold worstCaseSaddleIntegrand
      refine Real.exp_le_exp.2 ?_
      calc
        -(ℓ ^ 2 / (1 + h)) - h ≤ -(5 * ℓ) - 0 := sub_le_sub (neg_le_neg hquot) hh0
        _ = -5 * ℓ := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  exact hmono

/-- Central saddle integral lower bound $J(\ell) \ge \ell e^{-4\ell}$ for $\ell \ge 10$. -/
theorem ge_worstCaseSaddle_J {ℓ : ℝ} (hℓ : 10 ≤ ℓ) :
    ℓ * Real.exp (-4 * ℓ) ≤ ∫ h in (ℓ / 5 - 1)..(5 * ℓ), worstCaseSaddleIntegrand ℓ h := by
  have ha : ℓ / 5 - 1 ≤ ℓ / 2 - 1 := by linarith
  have hm : ℓ / 2 - 1 ≤ 2 * ℓ := by linarith
  have hb : 2 * ℓ ≤ 5 * ℓ := by linarith
  have ha0 : 0 ≤ ℓ / 5 - 1 := by linarith
  have hm0 : 0 ≤ ℓ / 2 - 1 := by linarith
  have hint_sub : IntervalIntegrable (worstCaseSaddleIntegrand ℓ) volume (ℓ / 2 - 1) (2 * ℓ) :=
    intervalIntegrable_worstCaseSaddleIntegrand ℓ hm0 hm
  have h1 : ∫ _ in (ℓ / 2 - 1)..(2 * ℓ), Real.exp (-4 * ℓ) ≤
      ∫ h in (ℓ / 2 - 1)..(2 * ℓ), worstCaseSaddleIntegrand ℓ h := by
    refine intervalIntegral.integral_mono_on hm intervalIntegrable_const hint_sub fun h hh ↦ ?_
    have h1h : ℓ / 2 ≤ 1 + h := by linarith [hh.1]
    have hquot : ℓ ^ 2 / (1 + h) ≤ 2 * ℓ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    unfold worstCaseSaddleIntegrand
    exact Real.exp_le_exp.2 (by linarith [hh.2])
  have h2 : ∫ h in (ℓ / 2 - 1)..(2 * ℓ), worstCaseSaddleIntegrand ℓ h ≤
      ∫ h in (ℓ / 5 - 1)..(5 * ℓ), worstCaseSaddleIntegrand ℓ h := by
    rw [intervalIntegral.integral_of_le hm,
      intervalIntegral.integral_of_le (ha.trans (hm.trans hb))]
    have hsub : Set.Ioc (ℓ / 2 - 1) (2 * ℓ) ⊆ Set.Ioc (ℓ / 5 - 1) (5 * ℓ) :=
      Set.Ioc_subset_Ioc ha hb
    refine setIntegral_mono_set
      ((integrableOn_worstCaseSaddleIntegrand ℓ).mono_set fun x hx ↦ ha0.trans_lt hx.1)
      (ae_of_all _ fun x ↦ (worstCaseSaddleIntegrand_pos ℓ x).le)
      (Eventually.of_forall hsub)
  have hlen : ℓ * Real.exp (-4 * ℓ) ≤ ∫ _ in (ℓ / 2 - 1)..(2 * ℓ), Real.exp (-4 * ℓ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : ℓ ≤ 2 * ℓ - (ℓ / 2 - 1) := by linarith
    exact mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)
  exact hlen.trans (h1.trans h2)

/-- Upper-tail saddle integral bound $K(\ell) \le e^{-5\ell}$ for $\ell \ge 10$. -/
theorem worstCaseSaddle_K_le {ℓ : ℝ} (hℓ : 10 ≤ ℓ) :
    ∫ h in Set.Ioi (5 * ℓ), worstCaseSaddleIntegrand ℓ h ≤ Real.exp (-5 * ℓ) := by
  have hb0 : 0 ≤ 5 * ℓ := by linarith
  have hmono : ∫ h in Set.Ioi (5 * ℓ), worstCaseSaddleIntegrand ℓ h ≤
      ∫ h in Set.Ioi (5 * ℓ), Real.exp (-h) := by
    refine setIntegral_mono_on
      ((integrableOn_worstCaseSaddleIntegrand ℓ).mono_set (Set.Ioi_subset_Ioi hb0))
      (integrableOn_exp_neg_Ioi (5 * ℓ)) measurableSet_Ioi fun h hh ↦ ?_
    exact worstCaseSaddleIntegrand_le_exp_neg (hb0.trans (Set.mem_Ioi.1 hh).le)
  rw [integral_exp_neg_Ioi (5 * ℓ)] at hmono
  simpa [neg_mul] using hmono

/-- Combined saddle-point denominator bound
$\int_0^\infty f_\ell(h)\,dh \le 2 J(\ell)$ for $\ell \ge 10$. -/
theorem worstCaseSaddle_total_le_two_J {ℓ : ℝ} (hℓ : 10 ≤ ℓ) :
    ∫ h in Set.Ioi (0 : ℝ), worstCaseSaddleIntegrand ℓ h ≤
      2 * ∫ h in (ℓ / 5 - 1)..(5 * ℓ), worstCaseSaddleIntegrand ℓ h := by
  have hI := worstCaseSaddle_I_le hℓ
  have hJ := ge_worstCaseSaddle_J hℓ
  have hK := worstCaseSaddle_K_le hℓ
  have hIK : (ℓ / 5 - 1) * Real.exp (-5 * ℓ) + Real.exp (-5 * ℓ) ≤ ℓ * Real.exp (-4 * ℓ) := by
    have h1 : (ℓ / 5 - 1) * Real.exp (-5 * ℓ) + Real.exp (-5 * ℓ) =
        (ℓ / 5) * Real.exp (-5 * ℓ) := by ring
    have hexp : Real.exp (-5 * ℓ) ≤ Real.exp (-4 * ℓ) := Real.exp_le_exp.2 (by linarith)
    rw [h1]
    calc
      (ℓ / 5) * Real.exp (-5 * ℓ) ≤ ℓ * Real.exp (-5 * ℓ) := by nlinarith [Real.exp_pos (-5 * ℓ)]
      _ ≤ ℓ * Real.exp (-4 * ℓ) := mul_le_mul_of_nonneg_left hexp (by linarith)
  rw [worstCaseSaddle_split hℓ]
  linarith

/-! ### 5. Divergence of Conditioned Goal Expectation and Main Theorem -/

/-- Explicit upper bound on $\mathbb{E}[G \mid G + \xi \ge m]$ for large thresholds
$m \ge \max(\varepsilon, e^{100})$:
$$\mathbb{E}[G \mid G + \xi \ge m] \le
  -\frac{C_{\mathrm{low}}(\varepsilon)}{2 C_{\mathrm{high}}(\varepsilon)}
  \left(\frac{\sqrt{\ln m}}{5} - 1\right).$$ -/
theorem condExpAbove_worstCase_le {ε m : ℝ} (hε : 0 < ε) (hmε : ε ≤ m) (hm100 : Real.exp 100 ≤ m) :
    condExpAbove canonicalGoal (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z)
      (worstCaseJointMeasure ε) m ≤
      -(worstCaseLowConst ε / (2 * worstCaseHighConst ε)) * (√(Real.log m) / 5 - 1) := by
  have hm_pos : 0 < m := (Real.exp_pos 100).trans_le hm100
  have hm1 : 1 ≤ m := (Real.one_le_exp (by norm_num)).trans hm100
  have hlog : 100 ≤ Real.log m := (Real.le_log_iff_exp_le hm_pos).2 hm100
  set ℓ : ℝ := √(Real.log m)
  have hℓ : 10 ≤ ℓ := by
    calc
      (10 : ℝ) = √(10 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = √100 := by norm_num
      _ ≤ √(Real.log m) := Real.sqrt_le_sqrt hlog
  have hℓ_sq : ℓ ^ 2 = Real.log m := Real.sq_sqrt (by linarith)
  have h5ℓ_le_m : 5 * ℓ ≤ m := by
    have hlog_lt : Real.log m < m := (Real.log_le_sub_one_of_pos hm_pos).trans_lt (by linarith)
    nlinarith
  have ha0 : 0 ≤ ℓ / 5 - 1 := by linarith
  have hab : ℓ / 5 - 1 ≤ 5 * ℓ := by linarith
  have hJ_pos : 0 < ∫ h in (ℓ / 5 - 1)..(5 * ℓ), worstCaseSaddleIntegrand ℓ h := by
    have := ge_worstCaseSaddle_J hℓ
    have hpos : 0 < ℓ * Real.exp (-4 * ℓ) := mul_pos (by linarith) (Real.exp_pos _)
    linarith
  have hint_exp : IntegrableOn (fun h : ℝ ↦ Real.exp (-h)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_Ioi 0
  have hint_hexp : IntegrableOn (fun h : ℝ ↦ h * Real.exp (-h)) (Set.Ioi (0 : ℝ)) := by
    have hid : Integrable id (expMeasure (1 : ℝ)) :=
      (TauCeti.Probability.integrable_pow_expMeasure one_pos 1).congr
        (ae_of_all _ fun x ↦ by simp)
    have h1 := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi one_pos id).1 hid
    simpa [mul_comm] using h1
  have hmeas_den : Measurable fun h : ℝ ↦ Real.exp (-h) * worstCaseTailProb ε m (-h) :=
    (measurable_exp.comp measurable_neg).mul
      ((measurable_worstCaseTailProb hε m).comp measurable_neg)
  have hint_den : IntegrableOn (fun h : ℝ ↦ Real.exp (-h) * worstCaseTailProb ε m (-h))
      (Set.Ioi (0 : ℝ)) := by
    refine hint_exp.mono' hmeas_den.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (worstCaseTailProb_nonneg hε m (-h)))]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (worstCaseTailProb_le_one hε m (-h))
  have hmeas_num : Measurable fun h : ℝ ↦ Real.exp (-h) * (h * worstCaseTailProb ε m (-h)) :=
    (measurable_exp.comp measurable_neg).mul
      (measurable_id.mul ((measurable_worstCaseTailProb hε m).comp measurable_neg))
  have hint_num : IntegrableOn (fun h : ℝ ↦ Real.exp (-h) * (h * worstCaseTailProb ε m (-h)))
      (Set.Ioi (0 : ℝ)) := by
    refine hint_hexp.mono' hmeas_num.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    have hh0 : 0 ≤ h := (Set.mem_Ioi.1 hh).le
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.exp_nonneg _) (mul_nonneg hh0 (worstCaseTailProb_nonneg hε m (-h))))]
    calc
      Real.exp (-h) * (h * worstCaseTailProb ε m (-h))
          ≤ Real.exp (-h) * (h * 1) := by
            gcongr
            exact worstCaseTailProb_le_one hε m (-h)
      _ = h * Real.exp (-h) := by ring
  -- Lower bound on the denominator integral
  have hden_ge : worstCaseLowConst ε * m ^ (-3 : ℝ) *
      (∫ h in (ℓ / 5 - 1)..(5 * ℓ), worstCaseSaddleIntegrand ℓ h) ≤
      ∫ h in Set.Ioi (0 : ℝ), Real.exp (-h) * worstCaseTailProb ε m (-h) := by
    have hsub : Set.Ioc (ℓ / 5 - 1) (5 * ℓ) ⊆ Set.Ioi (0 : ℝ) :=
      fun x hx ↦ ha0.trans_lt hx.1
    have h1 : ∫ h in Set.Ioc (ℓ / 5 - 1) (5 * ℓ),
        Real.exp (-h) * worstCaseTailProb ε m (-h) ≤
        ∫ h in Set.Ioi (0 : ℝ), Real.exp (-h) * worstCaseTailProb ε m (-h) :=
      setIntegral_mono_set hint_den
        (ae_of_all _ fun h ↦ mul_nonneg (Real.exp_nonneg _) (worstCaseTailProb_nonneg hε m (-h)))
        (Eventually.of_forall hsub)
    have h2 : ∫ h in (ℓ / 5 - 1)..(5 * ℓ),
        (worstCaseLowConst ε * m ^ (-3 : ℝ)) * worstCaseSaddleIntegrand ℓ h ≤
        ∫ h in (ℓ / 5 - 1)..(5 * ℓ), Real.exp (-h) * worstCaseTailProb ε m (-h) := by
      refine intervalIntegral.integral_mono_on hab
        ((intervalIntegrable_worstCaseSaddleIntegrand ℓ ha0 hab).const_mul _)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hint_den.mono_set hsub))
        fun h hh ↦ ?_
      have hgm : -m ≤ -h := by linarith [hh.2]
      have hg0 : -h ≤ 0 := by linarith [hh.1]
      have htail := le_worstCaseTailProb hε hm1 hmε hgm hg0
      have hexp_eq : Real.exp (-h) * Real.exp (-(Real.log m / (1 - -h))) =
          worstCaseSaddleIntegrand ℓ h := by
        unfold worstCaseSaddleIntegrand
        rw [← Real.exp_add, hℓ_sq]
        congr 1
        ring
      calc
        (worstCaseLowConst ε * m ^ (-3 : ℝ)) * worstCaseSaddleIntegrand ℓ h
            = Real.exp (-h) *
                (worstCaseLowConst ε * m ^ (-3 : ℝ) * Real.exp (-(Real.log m / (1 - -h)))) := by
              rw [← hexp_eq]
              ring
        _ ≤ Real.exp (-h) * worstCaseTailProb ε m (-h) :=
          mul_le_mul_of_nonneg_left htail (Real.exp_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h2
    rw [← intervalIntegral.integral_of_le hab] at h1
    exact h2.trans h1
  -- Upper bound on the denominator integral
  have hden_le : ∫ h in Set.Ioi (0 : ℝ), Real.exp (-h) * worstCaseTailProb ε m (-h) ≤
      (worstCaseHighConst ε * m ^ (-3 : ℝ)) *
        (2 * ∫ h in (ℓ / 5 - 1)..(5 * ℓ), worstCaseSaddleIntegrand ℓ h) := by
    have h1 : ∫ h in Set.Ioi (0 : ℝ), Real.exp (-h) * worstCaseTailProb ε m (-h) ≤
        ∫ h in Set.Ioi (0 : ℝ), (worstCaseHighConst ε * m ^ (-3 : ℝ)) *
          worstCaseSaddleIntegrand ℓ h := by
      refine setIntegral_mono_on hint_den
        ((integrableOn_worstCaseSaddleIntegrand ℓ).const_mul _) measurableSet_Ioi fun h hh ↦ ?_
      have hg0 : -h ≤ 0 := by linarith [(Set.mem_Ioi.1 hh).le]
      have htail := worstCaseTailProb_le hε hm1 hmε hg0
      have hexp_eq : Real.exp (-h) * Real.exp (-(Real.log m / (1 - -h))) =
          worstCaseSaddleIntegrand ℓ h := by
        unfold worstCaseSaddleIntegrand
        rw [← Real.exp_add, hℓ_sq]
        congr 1
        ring
      calc
        Real.exp (-h) * worstCaseTailProb ε m (-h)
            ≤ Real.exp (-h) *
                (worstCaseHighConst ε * m ^ (-3 : ℝ) * Real.exp (-(Real.log m / (1 - -h)))) :=
              mul_le_mul_of_nonneg_left htail (Real.exp_nonneg _)
        _ = (worstCaseHighConst ε * m ^ (-3 : ℝ)) * worstCaseSaddleIntegrand ℓ h := by
              rw [← hexp_eq]
              ring
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (worstCaseSaddle_total_le_two_J hℓ)
      (mul_nonneg (worstCaseHighConst_pos hε).le (Real.rpow_nonneg hm_pos.le _)))
  -- Lower bound on the positive numerator integral
  have hnum_ge : (worstCaseLowConst ε * m ^ (-3 : ℝ) * (ℓ / 5 - 1)) *
      (∫ h in (ℓ / 5 - 1)..(5 * ℓ), worstCaseSaddleIntegrand ℓ h) ≤
      ∫ h in Set.Ioi (0 : ℝ), Real.exp (-h) * (h * worstCaseTailProb ε m (-h)) := by
    have hsub : Set.Ioc (ℓ / 5 - 1) (5 * ℓ) ⊆ Set.Ioi (0 : ℝ) :=
      fun x hx ↦ ha0.trans_lt hx.1
    have hnn : 0 ≤ᶠ[ae (volume.restrict (Set.Ioi (0 : ℝ)))]
        fun h : ℝ ↦ Real.exp (-h) * (h * worstCaseTailProb ε m (-h)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
      exact mul_nonneg (Real.exp_nonneg _)
        (mul_nonneg (Set.mem_Ioi.1 hh).le (worstCaseTailProb_nonneg hε m (-h)))
    have h1 : ∫ h in Set.Ioc (ℓ / 5 - 1) (5 * ℓ),
        Real.exp (-h) * (h * worstCaseTailProb ε m (-h)) ≤
        ∫ h in Set.Ioi (0 : ℝ), Real.exp (-h) * (h * worstCaseTailProb ε m (-h)) :=
      setIntegral_mono_set hint_num hnn (Eventually.of_forall hsub)
    have h2 : ∫ h in (ℓ / 5 - 1)..(5 * ℓ),
        (worstCaseLowConst ε * m ^ (-3 : ℝ) * (ℓ / 5 - 1)) * worstCaseSaddleIntegrand ℓ h ≤
        ∫ h in (ℓ / 5 - 1)..(5 * ℓ), Real.exp (-h) * (h * worstCaseTailProb ε m (-h)) := by
      refine intervalIntegral.integral_mono_on hab
        ((intervalIntegrable_worstCaseSaddleIntegrand ℓ ha0 hab).const_mul _)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hint_num.mono_set hsub))
        fun h hh ↦ ?_
      have hgm : -m ≤ -h := by linarith [hh.2]
      have hg0 : -h ≤ 0 := by linarith [hh.1]
      have htail := le_worstCaseTailProb hε hm1 hmε hgm hg0
      have htail_nn : 0 ≤ worstCaseTailProb ε m (-h) := worstCaseTailProb_nonneg hε m (-h)
      have hlow_nn : 0 ≤ worstCaseLowConst ε * m ^ (-3 : ℝ) * Real.exp (-(Real.log m / (1 - -h))) :=
        mul_nonneg (mul_nonneg (worstCaseLowConst_pos hε).le (Real.rpow_nonneg hm_pos.le _))
          (Real.exp_nonneg _)
      have hexp_eq : Real.exp (-h) * Real.exp (-(Real.log m / (1 - -h))) =
          worstCaseSaddleIntegrand ℓ h := by
        unfold worstCaseSaddleIntegrand
        rw [← Real.exp_add, hℓ_sq]
        congr 1
        ring
      calc
        (worstCaseLowConst ε * m ^ (-3 : ℝ) * (ℓ / 5 - 1)) * worstCaseSaddleIntegrand ℓ h
            = Real.exp (-h) * ((ℓ / 5 - 1) *
                (worstCaseLowConst ε * m ^ (-3 : ℝ) * Real.exp (-(Real.log m / (1 - -h))))) := by
              rw [← hexp_eq]
              ring
        _ ≤ Real.exp (-h) * (h * worstCaseTailProb ε m (-h)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hh.1 htail hlow_nn (ha0.trans hh.1))
                (Real.exp_nonneg _)
    rw [intervalIntegral.integral_const_mul] at h2
    rw [← intervalIntegral.integral_of_le hab] at h1
    exact h2.trans h1
  -- Combine into condExpAbove upper bound
  let M : ℝ × ℝ → ℝ := fun z ↦ canonicalGoal z + canonicalNoise z
  let P : Measure (ℝ × ℝ) := worstCaseJointMeasure ε
  have hp_pos : 0 < P.real (topQuantileEvent M m) := by
    rw [worstCase_tail_prob_eq_integral hε m]
    have hlow_pos : 0 < worstCaseLowConst ε * m ^ (-3 : ℝ) *
        (∫ h in (ℓ / 5 - 1)..(5 * ℓ), worstCaseSaddleIntegrand ℓ h) :=
      mul_pos (mul_pos (worstCaseLowConst_pos hε) (Real.rpow_pos_of_pos hm_pos _)) hJ_pos
    exact hlow_pos.trans_le hden_ge
  have hp_le : P.real (topQuantileEvent M m) ≤
      (worstCaseHighConst ε * m ^ (-3 : ℝ)) *
        (2 * ∫ h in (ℓ / 5 - 1)..(5 * ℓ), worstCaseSaddleIntegrand ℓ h) := by
    rw [worstCase_tail_prob_eq_integral hε m]
    exact hden_le
  have hgoal_le : ∫ z in topQuantileEvent M m, canonicalGoal z ∂P ≤
      -((worstCaseLowConst ε * m ^ (-3 : ℝ) * (ℓ / 5 - 1)) *
        (∫ h in (ℓ / 5 - 1)..(5 * ℓ), worstCaseSaddleIntegrand ℓ h)) := by
    rw [worstCase_setIntegral_goal_eq hε m]
    exact neg_le_neg hnum_ge
  have hcond_eq : condExpAbove canonicalGoal M P m =
      (∫ z in topQuantileEvent M m, canonicalGoal z ∂P) / P.real (topQuantileEvent M m) :=
    condExpAbove_eq_div canonicalGoal M P m
  rw [hcond_eq, div_le_iff₀ hp_pos]
  calc
    ∫ z in topQuantileEvent M m, canonicalGoal z ∂P
        ≤ -((worstCaseLowConst ε * m ^ (-3 : ℝ) * (ℓ / 5 - 1)) *
            (∫ h in (ℓ / 5 - 1)..(5 * ℓ), worstCaseSaddleIntegrand ℓ h)) := hgoal_le
    _ = -(worstCaseLowConst ε / (2 * worstCaseHighConst ε)) * (ℓ / 5 - 1) *
          ((worstCaseHighConst ε * m ^ (-3 : ℝ)) *
            (2 * ∫ h in (ℓ / 5 - 1)..(5 * ℓ), worstCaseSaddleIntegrand ℓ h)) := by
          have hhi : worstCaseHighConst ε ≠ 0 := (worstCaseHighConst_pos hε).ne'
          have hm3 : m ^ (-3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
          field_simp [hhi, hm3]
    _ ≤ -(worstCaseLowConst ε / (2 * worstCaseHighConst ε)) * (ℓ / 5 - 1) *
          P.real (topQuantileEvent M m) := by
          have hneg : -(worstCaseLowConst ε / (2 * worstCaseHighConst ε)) * (ℓ / 5 - 1) ≤ 0 := by
            have : 0 ≤ worstCaseLowConst ε / (2 * worstCaseHighConst ε) :=
              div_nonneg (worstCaseLowConst_pos hε).le
                (mul_nonneg two_pos.le (worstCaseHighConst_pos hε).le)
            nlinarith
          exact mul_le_mul_of_nonpos_left hp_le hneg

/-- For every threshold $B \in \mathbb{R}$, the upper-tail probability
$P[G + \xi \ge B]$ is strictly positive. -/
theorem worstCase_tail_prob_pos {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    0 < (worstCaseJointMeasure ε).real
      (topQuantileEvent (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z) B) := by
  let B' : ℝ := max B (ε + 1)
  have hBB' : B ≤ B' := le_max_left _ _
  have hB'1 : 1 ≤ B' := by linarith [le_max_right B (ε + 1)]
  have hB'ε : ε ≤ B' := by linarith [le_max_right B (ε + 1)]
  have hB'_pos : 0 < B' := by positivity
  let c : ℝ := worstCaseLowConst ε * B' ^ (-3 : ℝ) * Real.exp (-Real.log B')
  have hc_pos : 0 < c :=
    mul_pos (mul_pos (worstCaseLowConst_pos hε) (Real.rpow_pos_of_pos hB'_pos _)) (Real.exp_pos _)
  have hint_exp : IntegrableOn (fun h : ℝ ↦ Real.exp (-h)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_Ioi 0
  have hmeas_den : Measurable fun h : ℝ ↦ Real.exp (-h) * worstCaseTailProb ε B (-h) :=
    (measurable_exp.comp measurable_neg).mul
      ((measurable_worstCaseTailProb hε B).comp measurable_neg)
  have hint_den : IntegrableOn (fun h : ℝ ↦ Real.exp (-h) * worstCaseTailProb ε B (-h))
      (Set.Ioi (0 : ℝ)) := by
    refine hint_exp.mono' hmeas_den.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (worstCaseTailProb_nonneg hε B (-h)))]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (worstCaseTailProb_le_one hε B (-h))
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := Set.Ioc_subset_Ioi_self
  have h1 : ∫ h in Set.Ioc (0 : ℝ) 1, Real.exp (-h) * worstCaseTailProb ε B (-h) ≤
      ∫ h in Set.Ioi (0 : ℝ), Real.exp (-h) * worstCaseTailProb ε B (-h) :=
    setIntegral_mono_set hint_den
      (ae_of_all _ fun h ↦ mul_nonneg (Real.exp_nonneg _) (worstCaseTailProb_nonneg hε B (-h)))
      (Eventually.of_forall hsub)
  have h2 : ∫ h in (0 : ℝ)..1, Real.exp (-h) * c ≤
      ∫ h in (0 : ℝ)..1, Real.exp (-h) * worstCaseTailProb ε B (-h) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        ((hint_exp.mono_set hsub).mul_const c))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hint_den.mono_set hsub))
      fun h hh ↦ ?_
    have hgm : -B' ≤ -h := by linarith [hh.2]
    have hg0 : -h ≤ 0 := by linarith [hh.1]
    have hlow := le_worstCaseTailProb hε hB'1 hB'ε hgm hg0
    have hexp_mono : Real.exp (-Real.log B') ≤ Real.exp (-(Real.log B' / (1 - -h))) := by
      refine Real.exp_le_exp.2 ?_
      have hlog_nn : 0 ≤ Real.log B' := Real.log_nonneg hB'1
      have hden_ge : 1 ≤ 1 - -h := by linarith [hh.1]
      have : Real.log B' / (1 - -h) ≤ Real.log B' := div_le_self hlog_nn hden_ge
      linarith
    have hc_le : c ≤ worstCaseTailProb ε B' (-h) := by
      calc
        c = worstCaseLowConst ε * B' ^ (-3 : ℝ) * Real.exp (-Real.log B') := rfl
        _ ≤ worstCaseLowConst ε * B' ^ (-3 : ℝ) * Real.exp (-(Real.log B' / (1 - -h))) :=
          mul_le_mul_of_nonneg_left hexp_mono
            (mul_nonneg (worstCaseLowConst_pos hε).le (Real.rpow_nonneg hB'_pos.le _))
        _ ≤ worstCaseTailProb ε B' (-h) := hlow
    have hant : worstCaseTailProb ε B' (-h) ≤ worstCaseTailProb ε B (-h) :=
      worstCaseTailProb_antitone hε (-h) hBB'
    exact mul_le_mul_of_nonneg_left (hc_le.trans hant) (Real.exp_nonneg _)
  have hint_pos : 0 < ∫ h in (0 : ℝ)..1, Real.exp (-h) * c := by
    have hlow : (0 : ℝ) < ∫ _ in (0 : ℝ)..1, Real.exp (-1) * c := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      positivity
    refine hlow.trans_le (intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        ((hint_exp.mono_set hsub).mul_const c)) fun h hh ↦ ?_)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hh.2])) hc_pos.le
  rw [worstCase_tail_prob_eq_integral hε B]
  rw [← intervalIntegral.integral_of_le zero_le_one] at h1
  exact hint_pos.trans_le (h2.trans h1)

/-- Continuity of the tail probability function $t \mapsto P[G + \xi \ge t]$ on $[0, \infty)$. -/
theorem continuousOn_worstCase_tail_prob {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn
      (fun t : ℝ ↦ (worstCaseJointMeasure ε).real
        (topQuantileEvent (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z) t))
      (Set.Ici (0 : ℝ)) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hrew : ∀ t : ℝ,
      (worstCaseJointMeasure ε).real
        (topQuantileEvent (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z) t) =
      ∫ h, worstCaseTailProb ε t (-h) ∂(expMeasure 1) := by
    intro t
    rw [worstCase_tail_prob_eq_integral hε t,
      TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
    simp [smul_eq_mul]
  simp_rw [hrew]
  intro t₀ ht₀
  refine tendsto_integral_filter_of_norm_le_const ?_ ⟨1, ?_⟩ ?_
  · refine Eventually.of_forall fun t ↦ ?_
    exact ((measurable_worstCaseTailProb hε t).comp measurable_neg).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ae_of_all _ fun h ↦ ?_
    rw [Real.norm_of_nonneg (worstCaseTailProb_nonneg hε t (-h))]
    exact worstCaseTailProb_le_one hε t (-h)
  · filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with h hh_pos
    have hneg : -h < 0 := neg_lt_zero.2 hh_pos
    have heq_on : Set.EqOn (fun t : ℝ ↦ worstCaseTailProb ε t (-h))
        (fun t : ℝ ↦
          (1 / 2) * min 1 ((worstCaseEta ε (-h) / (t - -h)) ^ (worstCaseBeta (-h) - 1)))
        (Set.Ici (0 : ℝ)) := by
      intro t ht
      exact worstCaseTailProb_of_nonneg_of_neg hε (Set.mem_Ici.1 ht) hneg
    have houter : Continuous fun y : ℝ ↦ (1 / 2 : ℝ) * min 1 y :=
      continuous_const.mul (continuous_const.min continuous_id)
    have hinner : ContinuousWithinAt
        (fun t : ℝ ↦ (worstCaseEta ε (-h) / (t - -h)) ^ (worstCaseBeta (-h) - 1))
        (Set.Ici (0 : ℝ)) t₀ := by
      refine ContinuousWithinAt.rpow_const ?_ (Or.inr ?_)
      · refine ContinuousWithinAt.div continuousWithinAt_const
          (continuousWithinAt_id.sub continuousWithinAt_const) fun hzero ↦ ?_
        have ht₀_nn : 0 ≤ t₀ := Set.mem_Ici.1 ht₀
        linarith
      · have := four_lt_worstCaseBeta (-h)
        linarith
    have hcont_rhs : ContinuousWithinAt
        (fun t : ℝ ↦
          (1 / 2) * min 1 ((worstCaseEta ε (-h) / (t - -h)) ^ (worstCaseBeta (-h) - 1)))
        (Set.Ici (0 : ℝ)) t₀ :=
      houter.continuousAt.comp_continuousWithinAt hinner
    exact (hcont_rhs.congr heq_on (heq_on ht₀)).tendsto

/-- Existence of top-$\alpha$ quantile thresholds $m(\alpha)$ for all sufficiently small
$\alpha > 0$ under `worstCaseJointMeasure ε`. -/
theorem exists_worstCase_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℝ → ℝ, ∀ᶠ α in 𝓝[>] (0 : ℝ),
      IsTopQuantileThreshold
        (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z)
        (worstCaseJointMeasure ε) α (m α) := by
  let M : ℝ × ℝ → ℝ := fun z ↦ canonicalGoal z + canonicalNoise z
  let F : ℝ → ℝ := fun t ↦ (worstCaseJointMeasure ε).real (topQuantileEvent M t)
  have hF0 : 0 < F 0 := worstCase_tail_prob_pos hε 0
  have hcont : ContinuousOn F (Set.Ici (0 : ℝ)) := continuousOn_worstCase_tail_prob hε
  have hchoose : ∀ α : ℝ,
      ∃ t : ℝ, (0 < α ∧ α < F 0 → IsTopQuantileThreshold M (worstCaseJointMeasure ε) α t) := by
    intro α
    by_cases hα : 0 < α ∧ α < F 0
    · obtain ⟨hα0, hαF0⟩ := hα
      let R : ℝ := max (max 1 ε) ((worstCaseHighConst ε / α) ^ ((1 : ℝ) / 3) + 1)
      have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
      have hRε : ε ≤ R := (le_max_right _ _).trans (le_max_left _ _)
      have hR_pos : 0 < R := by positivity
      have hratio_nn : 0 ≤ worstCaseHighConst ε / α :=
        div_nonneg (worstCaseHighConst_pos hε).le hα0.le
      have hR_gt : (worstCaseHighConst ε / α) ^ ((1 : ℝ) / 3) < R := by
        have : (worstCaseHighConst ε / α) ^ ((1 : ℝ) / 3) <
            (worstCaseHighConst ε / α) ^ ((1 : ℝ) / 3) + 1 := lt_add_one _
        exact this.trans_le (le_max_right _ _)
      have hFR_lt : F R < α := by
        have h1 : F R ≤ worstCaseHighConst ε * R ^ (-3 : ℝ) := by
          rw [show F R = ∫ h in Set.Ioi (0 : ℝ), Real.exp (-h) * worstCaseTailProb ε R (-h) from
            worstCase_tail_prob_eq_integral hε R]
          have hint_exp : IntegrableOn (fun h : ℝ ↦ Real.exp (-h)) (Set.Ioi (0 : ℝ)) :=
            integrableOn_exp_neg_Ioi 0
          have hmeas_den : Measurable fun h : ℝ ↦ Real.exp (-h) * worstCaseTailProb ε R (-h) :=
            (measurable_exp.comp measurable_neg).mul
              ((measurable_worstCaseTailProb hε R).comp measurable_neg)
          have hint_den : IntegrableOn (fun h : ℝ ↦ Real.exp (-h) * worstCaseTailProb ε R (-h))
              (Set.Ioi (0 : ℝ)) := by
            refine hint_exp.mono' hmeas_den.aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with h _
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
              (worstCaseTailProb_nonneg hε R (-h)))]
            exact mul_le_of_le_one_right (Real.exp_nonneg _) (worstCaseTailProb_le_one hε R (-h))
          have hmono : ∫ h in Set.Ioi (0 : ℝ), Real.exp (-h) * worstCaseTailProb ε R (-h) ≤
              ∫ h in Set.Ioi (0 : ℝ), Real.exp (-h) * (worstCaseHighConst ε * R ^ (-3 : ℝ)) := by
            refine setIntegral_mono_on hint_den (hint_exp.mul_const _) measurableSet_Ioi
              fun h hh ↦ ?_
            have hg0 : -h ≤ 0 := by linarith [(Set.mem_Ioi.1 hh).le]
            have htail := worstCaseTailProb_le hε hR1 hRε hg0
            have hexp_le : Real.exp (-(Real.log R / (1 - -h))) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have : 0 ≤ Real.log R / (1 - -h) :=
                div_nonneg (Real.log_nonneg hR1) (by linarith [(Set.mem_Ioi.1 hh).le])
              linarith
            have hconst_nn : 0 ≤ worstCaseHighConst ε * R ^ (-3 : ℝ) :=
              mul_nonneg (worstCaseHighConst_pos hε).le (Real.rpow_nonneg hR_pos.le _)
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
            calc
              worstCaseTailProb ε R (-h)
                  ≤ worstCaseHighConst ε * R ^ (-3 : ℝ) * Real.exp (-(Real.log R / (1 - -h))) :=
                    htail
              _ ≤ worstCaseHighConst ε * R ^ (-3 : ℝ) * 1 :=
                    mul_le_mul_of_nonneg_left hexp_le hconst_nn
              _ = worstCaseHighConst ε * R ^ (-3 : ℝ) := mul_one _
          rw [integral_mul_const, integral_exp_neg_Ioi 0] at hmono
          simpa using hmono
        have h2 : worstCaseHighConst ε * R ^ (-3 : ℝ) < α := by
          have hpow3 : worstCaseHighConst ε / α < R ^ (3 : ℝ) := by
            calc
              worstCaseHighConst ε / α
                  = ((worstCaseHighConst ε / α) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by
                    rw [← Real.rpow_mul hratio_nn]
                    norm_num
              _ < R ^ (3 : ℝ) :=
                    Real.rpow_lt_rpow (Real.rpow_nonneg hratio_nn _) hR_gt (by norm_num)
          rw [div_lt_iff₀ hα0, mul_comm, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast] at hpow3
          rw [Real.rpow_neg hR_pos.le,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            mul_inv_lt_iff₀ (pow_pos hR_pos 3)]
          exact hpow3
        exact h1.trans_lt h2
      have hmem : α ∈ Set.Icc (F R) (F 0) := ⟨hFR_lt.le, hαF0.le⟩
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ R by positivity)
        (hcont.mono Set.Icc_subset_Ici_self) hmem
      exact ⟨t, fun _ ↦ ht⟩
    · exact ⟨0, fun h ↦ absurd h hα⟩
  refine ⟨fun α ↦ (hchoose α).choose, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hF0] with α hα
  exact (hchoose α).choose_spec hα

/-- **Worst-Case Goodhart's Law**: under `worstCaseJointMeasure ε`, where
$G$ has variance $1$ and $\xi$ has conditional mean $0$ and conditional variance $\varepsilon^2$
given $G = g$ for every $g$, for any top-$\alpha$ quantile threshold family $m(\alpha)$ as
$\alpha \to 0^+$, the threshold diverges ($m(\alpha) \to +\infty$) and the conditioned goal
expectation diverges to $-\infty$ ($\mathbb{E}_\alpha[G] \to -\infty$). -/
theorem theorem_worst_case {ε : ℝ} (hε : 0 < ε) (m : ℝ → ℝ)
    (hm : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      IsTopQuantileThreshold
        (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z)
        (worstCaseJointMeasure ε) α (m α)) :
    Tendsto m (𝓝[>] (0 : ℝ)) atTop ∧
      Tendsto
        (fun α ↦ condExpAbove canonicalGoal
          (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z)
          (worstCaseJointMeasure ε) (m α))
        (𝓝[>] (0 : ℝ)) atBot := by
  let M : ℝ × ℝ → ℝ := fun z ↦ canonicalGoal z + canonicalNoise z
  let P : Measure (ℝ × ℝ) := worstCaseJointMeasure ε
  have : IsProbabilityMeasure P := isProbabilityMeasure_worstCaseJointMeasure hε
  have hm_top : Tendsto m (𝓝[>] (0 : ℝ)) atTop := by
    rw [tendsto_atTop]
    intro B
    have hδ : 0 < P.real (topQuantileEvent M B) := worstCase_tail_prob_pos hε B
    filter_upwards [hm, Ioo_mem_nhdsGT hδ] with α hα hα_lt
    by_contra hlt
    push Not at hlt
    have hsub : topQuantileEvent M B ⊆ topQuantileEvent M (m α) :=
      fun z hz ↦ hlt.le.trans hz
    have hmono : P.real (topQuantileEvent M B) ≤ P.real (topQuantileEvent M (m α)) :=
      measureReal_mono hsub
    rw [hα.measureReal_eq] at hmono
    linarith [hα_lt.2]
  refine ⟨hm_top, ?_⟩
  have hconst_pos : 0 < worstCaseLowConst ε / (2 * worstCaseHighConst ε) :=
    div_pos (worstCaseLowConst_pos hε) (mul_pos two_pos (worstCaseHighConst_pos hε))
  rw [tendsto_atBot]
  intro B
  let c : ℝ := worstCaseLowConst ε / (2 * worstCaseHighConst ε)
  let K : ℝ := 5 * max 0 (1 - B / c)
  have hK_nn : 0 ≤ K := by positivity
  have hM_ev : ∀ᶠ x : ℝ in atTop, K ^ 2 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (K ^ 2))
  have hx_ev : ∀ᶠ x : ℝ in atTop,
      -(worstCaseLowConst ε / (2 * worstCaseHighConst ε)) * (√(Real.log x) / 5 - 1) ≤ B := by
    filter_upwards [hM_ev] with x hx
    have hsqrt : K ≤ √(Real.log x) := Real.le_sqrt_of_sq_le hx
    have h1 : 1 - B / c ≤ √(Real.log x) / 5 := by
      have : 5 * (1 - B / c) ≤ 5 * max 0 (1 - B / c) :=
        mul_le_mul_of_nonneg_left (le_max_right 0 (1 - B / c)) (by norm_num)
      linarith
    have h2 : 1 - √(Real.log x) / 5 ≤ B / c := by linarith
    have h3 : (1 - √(Real.log x) / 5) * c ≤ B := (le_div_iff₀ hconst_pos).1 h2
    calc
      -(worstCaseLowConst ε / (2 * worstCaseHighConst ε)) * (√(Real.log x) / 5 - 1)
          = (1 - √(Real.log x) / 5) * c := by ring
      _ ≤ B := h3
  filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop (max ε (Real.exp 100))),
    hm_top.eventually hx_ev] with α hα1 hα2
  exact (condExpAbove_worstCase_le hε ((le_max_left _ _).trans hα1)
    ((le_max_right _ _).trans hα1)).trans hα2

/-- **Existential Worst-Case Goodhart's Law (`results.tex`, Section 3.6, lines 183–185)**: for
every $\varepsilon > 0$, there exists a joint probability measure $P$ on $\mathbb{R} \times
\mathbb{R}$ and a top-$\alpha$ threshold family $m(\alpha)$ such that $\mathrm{Var}(G) = 1$,
the regular conditional distribution of $\xi$ given $G = g$ has mean $0$ and variance
$\varepsilon^2$ almost surely (indeed, for every $g \in \mathbb{R}$ under `worstCaseKernel ε`),
$m(\alpha) \to +\infty$, and $\mathbb{E}_\alpha[G] \to -\infty$ as $\alpha \to 0^+$. -/
theorem theorem_worst_case_exists {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Measure (ℝ × ℝ)) (hP : IsProbabilityMeasure P) (m : ℝ → ℝ),
      let _ : IsProbabilityMeasure P := hP
      Var[canonicalGoal; P] = 1 ∧
      (∀ᵐ g ∂(P.map canonicalGoal),
        (∫ x, x ∂(condDistrib canonicalNoise canonicalGoal P g) = 0) ∧
        variance id (condDistrib canonicalNoise canonicalGoal P g) = ε ^ 2) ∧
      (∀ᶠ α in 𝓝[>] (0 : ℝ),
        IsTopQuantileThreshold (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z)
          P α (m α)) ∧
      Tendsto m (𝓝[>] (0 : ℝ)) atTop ∧
      Tendsto
        (fun α ↦ condExpAbove canonicalGoal
          (fun z : ℝ × ℝ ↦ canonicalGoal z + canonicalNoise z) P (m α))
        (𝓝[>] (0 : ℝ)) atBot := by
  have : Fact (0 < ε) := ⟨hε⟩
  obtain ⟨m, hm⟩ := exists_worstCase_threshold hε
  obtain ⟨hm_top, hG_bot⟩ := theorem_worst_case hε m hm
  exact ⟨worstCaseJointMeasure ε, isProbabilityMeasure_worstCaseJointMeasure hε, m,
    variance_canonicalGoal_worstCase hε, ae_condDistrib_mean_zero_and_variance_eq, hm, hm_top,
    hG_bot⟩

end Papers.arxiv_2410_09638
