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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2410_09638.Model
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded Goal and Exponential Discrepancy: Exact Formulas and Weak Goodhart Plateau

This module formalizes Section 3.1 (`results.tex`, `\label{th:uniform_exp}`) and Appendix B
(`appendix.tex`, `\label{app:uniform_exponential}`, Lemmas 2–4 and Proof of Theorem 1) of
El-Mahdi El-Mhamdi and Lê-Nguyên Hoang, *"On Goodhart's law, with an application to value
alignment"* (`arXiv:2410.09638v1`), under standard Lean axioms.

When the true goal $G$ is uniformly distributed on $[0, 1]$ and the discrepancy $\xi$ is
independent of $G$ with an exponential distribution $\mathrm{Exp}(\lambda)$ ($\lambda > 0$),
the memoryless property of the exponential tail produces a phase transition at threshold $m = 1$:

1. **Integrability and noise-to-signal calibration**: $G, \xi \in L^2(P)$ with
   $\mathrm{Var}(G) = 1/12$, $\mathrm{Var}(\xi) = \lambda^{-2}$, and
   $\varepsilon^2 = \mathrm{Var}(\xi) / \mathrm{Var}(G) = 12 / \lambda^2$.
2. **Exact tail probability and conditioned expectation**: for any threshold $m \in \mathbb{R}$
   with $h = \max(0, \min(m, 1))$,
   $$\mathbb{P}[G + \xi \ge m] =
     \frac{e^{-\lambda m}(e^{\lambda h} - 1) + \lambda(1 - h)}{\lambda},$$
   and whenever $\alpha = \mathbb{P}[G + \xi \ge m] > 0$,
   $$\mathbb{E}_\alpha[G] = \frac{1}{2\lambda}
     \frac{\lambda^2(1 - h^2)e^{\lambda m} + 2\lambda h e^{\lambda h} - 2e^{\lambda h} + 2}
       {\lambda(1 - h)e^{\lambda m} + e^{\lambda h} - 1}.$$
3. **Threshold lower bound and weak Goodhart plateau**: whenever
   $\alpha \le \frac{1}{\lambda}(1 - e^{-\lambda})$, the top-$\alpha$ threshold satisfies $m \ge 1$,
   the conditioned proxy expectation is $\mathbb{E}_\alpha[G + \xi] = m + 1/\lambda$,
   $\mathrm{Cov}_\alpha(G, G + \xi) = 0$, $\rho_\alpha = 0$, and $\mathbb{E}_\alpha[G]$ reaches
   the constant plateau
   $$\mathbb{E}_\alpha[G] =
     \frac{1}{\lambda} \frac{\lambda e^\lambda - e^\lambda + 1}{e^\lambda - 1}
     = 1 - \frac{1}{\lambda} + \frac{1}{e^\lambda - 1}.$$
   With $\lambda = 1 / (\varepsilon \sqrt{12})$, this yields
   $\mathbb{E}_\alpha[G] = 1 - \varepsilon \sqrt{12} + \mathcal{O}(\varepsilon^2)$ as
   $\varepsilon \to 0^+$.

## Main declarations

* `Papers.«arxiv-2410.09638».memLp_two_of_hasLaw_uniformMeasure`,
  `Papers.«arxiv-2410.09638».memLp_two_of_hasLaw_expMeasure`: $L^2$ integrability of uniform and
  exponential random variables.
* `Papers.«arxiv-2410.09638».uniformExp_variance_goal`,
  `Papers.«arxiv-2410.09638».uniformExp_variance_noise`,
  `Papers.«arxiv-2410.09638».uniformExp_noiseToSignalSq_eq`,
  `Papers.«arxiv-2410.09638».uniformExp_noiseToSignalSq_eq_sq`,
  `Papers.«arxiv-2410.09638».uniformExp_noiseToSignalSq_of_paper_rate`: variance and
  noise-to-signal ratio calibration identities.
* `Papers.«arxiv-2410.09638».setIntegral_Ici_exponentialPDFReal`,
  `Papers.«arxiv-2410.09638».setIntegral_Ici_exponentialPDFReal_of_nonpos`,
  `Papers.«arxiv-2410.09638».setIntegral_Ici_mul_exponentialPDFReal`: upper-tail probability and
  first-moment integrals for the exponential density.
* `Papers.«arxiv-2410.09638».uniformExp_tail_prob_general`,
  `Papers.«arxiv-2410.09638».uniformExp_tail_formula`,
  `Papers.«arxiv-2410.09638».uniformExp_tail_formula_of_lt_one`: exact tail probability formulas
  for $G + \xi \ge m$.
* `Papers.«arxiv-2410.09638».one_le_threshold_of_le_bound`,
  `Papers.«arxiv-2410.09638».one_le_threshold_of_le_eps_bound`,
  `Papers.«arxiv-2410.09638».exists_threshold_of_le_bound`: threshold lower bound $m \ge 1$ and
  closed-form threshold existence for $\alpha \le \lambda^{-1}(1 - e^{-\lambda})$.
* `Papers.«arxiv-2410.09638».condExpAbove_uniformExp_general`,
  `Papers.«arxiv-2410.09638».condExpAbove_uniformExp_eq`: exact conditioned expectation
  $\mathbb{E}_\alpha[G]$ across all threshold regimes.
* `Papers.«arxiv-2410.09638».condCovAbove_uniformExp_eq_zero`,
  `Papers.«arxiv-2410.09638».condCorrAbove_uniformExp_eq_zero`,
  `Papers.«arxiv-2410.09638».condExpAbove_uniformExp_of_one_le`,
  `Papers.«arxiv-2410.09638».condExpAbove_uniformExp_of_one_le_eq_sub_add`: vanishing conditioned
  covariance/correlation and plateau formula for $m \ge 1$.
* `Papers.«arxiv-2410.09638».theorem_uniform_exp`,
  `Papers.«arxiv-2410.09638».theorem_uniform_exp_asymptotic`,
  `Papers.«arxiv-2410.09638».theorem_uniform_exp_calibrated`,
  `Papers.«arxiv-2410.09638».theorem_uniform_exp_asymptotic_calibrated`: exact plateau and
  small-noise $\mathcal{O}(\varepsilon^2)$ asymptotic expansion.
* `Papers.«arxiv-2410.09638».canonical_uniformExp_instantiation`,
  `Papers.«arxiv-2410.09638».canonical_uniformExp_asymptotic_witness`: canonical product-measure
  realizations witnessing joint non-vacuity.

## Source correspondence

* `\label{th:uniform_exp}` (`results.tex`, lines 10–13) in `arXiv:2410.09638v1`:
  `theorem_uniform_exp` and `theorem_uniform_exp_asymptotic`.
* `\label{app:uniform_exponential}` (`appendix.tex`, lines 42–98) in `arXiv:2410.09638v1`:
  * Lemma 2 (`appendix.tex`, lines 45–57): `one_le_threshold_of_le_bound` and
    `one_le_threshold_of_le_eps_bound`.
  * Lemma 3 (`appendix.tex`, lines 60–73): `uniformExp_tail_prob_general`,
    `uniformExp_tail_formula`, and `uniformExp_tail_formula_of_lt_one`.
  * Lemma 4 (`appendix.tex`, lines 75–90): `condExpAbove_uniformExp_general` and
    `condExpAbove_uniformExp_eq`.
  * Proof of Theorem 1 (`appendix.tex`, lines 94–98): `condCovAbove_uniformExp_eq_zero`,
    `condCorrAbove_uniformExp_eq_zero`, `condExpAbove_uniformExp_of_one_le`,
    `condExpAbove_uniformExp_of_one_le_eq_sub_add`, `theorem_uniform_exp`, and
    `theorem_uniform_exp_asymptotic` (see `README.md#formalization-notes` for variance
    calibration details).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped MeasureTheory ProbabilityTheory ENNReal Topology

namespace Papers.arxiv_2410_09638

/-! ### 1. L² Integrability and Noise-to-Signal Calibration -/

section IntegrabilityAndCalibration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A random variable distributed uniformly on `[0, 1]` belongs to `L²(P)`. -/
theorem memLp_two_of_hasLaw_uniformMeasure {G : Ω → ℝ}
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P) :
    MemLp G 2 P := by
  refine hG.memLp (MemLp.of_bound aestronglyMeasurable_id 1 ?_)
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_pos hx.1]
  exact hx.2

/-- An exponentially distributed random variable with positive rate `r` belongs to `L²(P)`. -/
theorem memLp_two_of_hasLaw_expMeasure {ξ : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P) :
    MemLp ξ 2 P :=
  hξ.memLp (TauCeti.Probability.memLp_id_expMeasure hr)

/-- The variance of a random variable with law `uniformMeasure 0 1` equals `1 / 12`. -/
theorem uniformExp_variance_goal {G : Ω → ℝ}
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P) :
    Var[G; P] = 1 / 12 := by
  rw [hG.variance_eq, TauCeti.Probability.variance_id_uniformMeasure zero_lt_one]
  norm_num

/-- The variance of a random variable with law `expMeasure r` (`r > 0`) equals `(r ^ 2)⁻¹`. -/
theorem uniformExp_variance_noise {ξ : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P) :
    Var[ξ; P] = (r ^ 2)⁻¹ := by
  rw [hξ.variance_eq, TauCeti.Probability.variance_id_expMeasure hr]

/-- For `G ~ Uniform(0, 1)` and `ξ ~ Exp(r)` (`r > 0`), the squared noise-to-signal ratio
`Var(ξ) / Var(G)` equals `12 / r ^ 2`. -/
theorem uniformExp_noiseToSignalSq_eq {G ξ : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P) :
    noiseToSignalSq G ξ P = 12 / r ^ 2 := by
  rw [noiseToSignalSq_def, uniformExp_variance_noise hr hξ, uniformExp_variance_goal hG]
  ring

/-- For `G ~ Uniform(0, 1)` and `ξ ~ Exp(r)` (`r > 0`, `ε > 0`), the squared noise-to-signal
ratio equals `ε ^ 2` if and only if `r = √12 / ε`. -/
theorem uniformExp_noiseToSignalSq_eq_sq_iff {G ξ : Ω → ℝ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P) :
    noiseToSignalSq G ξ P = ε ^ 2 ↔ r = √12 / ε := by
  rw [uniformExp_noiseToSignalSq_eq hr hG hξ]
  have h12 : (0 : ℝ) < √12 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : √12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have hmul : (r * ε) ^ 2 = √12 ^ 2 := by
      rw [hsq, mul_pow]
      have hr2 : r ^ 2 ≠ 0 := (pow_pos hr 2).ne'
      field_simp [hr2] at h
      linarith
    have heq : r * ε = √12 := (sq_eq_sq₀ (mul_pos hr hε).le h12.le).mp hmul
    exact (eq_div_iff hε.ne').mpr heq
  · intro h
    rw [h, div_pow, hsq]
    have hε2 : ε ^ 2 ≠ 0 := (pow_pos hε 2).ne'
    field_simp [hε2]

/-- Under the variance-calibrated exponential rate `r = √12 / ε` (`ε > 0`), the squared
noise-to-signal ratio `noiseToSignalSq G ξ P` equals `ε ^ 2`. -/
theorem uniformExp_noiseToSignalSq_eq_sq {G ξ : Ω → ℝ} {ε r : ℝ} (hε : 0 < ε)
    (hr : r = √12 / ε)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P) :
    noiseToSignalSq G ξ P = ε ^ 2 := by
  have hr_pos : 0 < r := by rw [hr]; positivity
  exact (uniformExp_noiseToSignalSq_eq_sq_iff hε hr_pos hG hξ).mpr hr

/-- Under the rate `r = 1 / (ε * √12)` (`ε > 0`), `Var[ξ; P] = 12 * ε ^ 2` and
`noiseToSignalSq G ξ P = 144 * ε ^ 2`. -/
theorem uniformExp_noiseToSignalSq_of_paper_rate {G ξ : Ω → ℝ} {ε r : ℝ} (hε : 0 < ε)
    (hr : r = 1 / (ε * √12))
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P) :
    Var[ξ; P] = 12 * ε ^ 2 ∧ noiseToSignalSq G ξ P = 144 * ε ^ 2 := by
  have hr_pos : 0 < r := by rw [hr]; positivity
  have hsq : √12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hvar : Var[ξ; P] = 12 * ε ^ 2 := by
    rw [uniformExp_variance_noise hr_pos hξ, hr, one_div, inv_pow, inv_inv, mul_pow, hsq]
    ring
  refine ⟨hvar, ?_⟩
  rw [noiseToSignalSq_def, hvar, uniformExp_variance_goal hG]
  ring

end IntegrabilityAndCalibration

/-! ### 2. Exponential Tail and First-Moment Integrals -/

section ExponentialIntegrals

private lemma exponentialPDFReal_eq_ite (r x : ℝ) :
    ProbabilityTheory.exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

private lemma exponentialPDFReal_of_nonneg {r x : ℝ} (hx : 0 ≤ x) :
    ProbabilityTheory.exponentialPDFReal r x = r * Real.exp (-r * x) := by
  rw [exponentialPDFReal_eq_ite, ite_eq_left hx, neg_mul]

private lemma exponentialPDFReal_of_neg {r x : ℝ} (hx : x < 0) :
    ProbabilityTheory.exponentialPDFReal r x = 0 := by
  rw [exponentialPDFReal_eq_ite, ite_eq_right (not_le.mpr hx)]

private lemma integrable_exponentialPDFReal {r : ℝ} (hr : 0 < r) :
    Integrable (ProbabilityTheory.exponentialPDFReal r) volume := by
  have hP : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (ProbabilityTheory.expMeasure r) := integrable_const 1
  simpa using (TauCeti.Probability.integrable_expMeasure_iff hr).mp h1

private lemma integrable_mul_exponentialPDFReal {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ x * ProbabilityTheory.exponentialPDFReal r x) volume := by
  have h1 := (TauCeti.Probability.integrable_expMeasure_iff hr).mp
    (TauCeti.Probability.integrable_pow_expMeasure hr 1)
  refine h1.congr (.of_forall fun x ↦ ?_)
  simp [mul_comm]

private lemma hasDerivAt_neg_add_inv_mul_exp {r : ℝ} (hr : 0 < r) (x : ℝ) :
    HasDerivAt (fun t ↦ -(t + 1 / r) * Real.exp (-r * t))
      (x * (r * Real.exp (-r * x))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1 / r)) (-1) x :=
    ((hasDerivAt_id x).add_const (1 / r)).fun_neg
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-r * t)) (Real.exp (-r * x) * (-r)) x := by
    simpa using ((hasDerivAt_id x).const_mul (-r)).exp
  convert h1.mul h2 using 1
  have hrne : r ≠ 0 := hr.ne'
  field_simp [hrne]
  ring

private lemma tendsto_neg_add_inv_mul_exp_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ -(t + 1 / r) * Real.exp (-r * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-r * t)) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 r hr).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_one]
  have h2 : Tendsto (fun t : ℝ ↦ (1 / r) * Real.exp (-r * t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-r * t)) atTop (𝓝 0) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)).congr ?_
      intro t
      simp [neg_mul]
    simpa using hexp.const_mul (1 / r)
  have heq : (fun t : ℝ ↦ -(t + 1 / r) * Real.exp (-r * t)) =
      fun t ↦ -(t * Real.exp (-r * t)) - (1 / r) * Real.exp (-r * t) := by
    ext t
    ring
  rw [heq]
  simpa using h1.neg.sub h2

/-- Upper-tail probability integral of the exponential density `exponentialPDFReal r` on `[c, ∞)`
for `r > 0` and `c ≥ 0`: `∫ x in Set.Ici c, exponentialPDFReal r x = exp (-r * c)`. -/
theorem setIntegral_Ici_exponentialPDFReal {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ∫ x in Set.Ici c, ProbabilityTheory.exponentialPDFReal r x = Real.exp (-r * c) := by
  rw [integral_Ici_eq_integral_Ioi]
  have hcongr : Set.EqOn (ProbabilityTheory.exponentialPDFReal r)
      (fun x ↦ r * Real.exp (-r * x)) (Set.Ioi c) :=
    fun x hx ↦ exponentialPDFReal_of_nonneg (hc.trans (Set.mem_Ioi.mp hx).le)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hr) c]
  have hrne : r ≠ 0 := hr.ne'
  field_simp [hrne]

/-- Upper-tail probability integral of the exponential density `exponentialPDFReal r` on `[c, ∞)`
for `r > 0` and `c ≤ 0`: `∫ x in Set.Ici c, exponentialPDFReal r x = 1`. -/
theorem setIntegral_Ici_exponentialPDFReal_of_nonpos {r c : ℝ} (hr : 0 < r) (hc : c ≤ 0) :
    ∫ x in Set.Ici c, ProbabilityTheory.exponentialPDFReal r x = 1 := by
  have hunion : Set.Ici c = Set.Ico c 0 ∪ Set.Ici 0 := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]
    constructor
    · intro hcx
      rcases lt_or_ge x 0 with hx0 | hx0
      · exact Or.inl ⟨hcx, hx0⟩
      · exact Or.inr hx0
    · rintro (⟨hcx, _⟩ | hx0)
      · exact hcx
      · exact hc.trans hx0
  have hdisj : Disjoint (Set.Ico c 0) (Set.Ici 0) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2 hx1.2
  have hint_l : IntegrableOn (ProbabilityTheory.exponentialPDFReal r) (Set.Ico c 0) :=
    (integrable_exponentialPDFReal hr).integrableOn
  have hint_r : IntegrableOn (ProbabilityTheory.exponentialPDFReal r) (Set.Ici 0) :=
    (integrable_exponentialPDFReal hr).integrableOn
  have hzero : ∫ x in Set.Ico c 0, ProbabilityTheory.exponentialPDFReal r x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun _ hx ↦ exponentialPDFReal_of_neg hx.2
  rw [hunion, setIntegral_union hdisj measurableSet_Ici hint_l hint_r,
    hzero, zero_add, setIntegral_Ici_exponentialPDFReal hr le_rfl]
  simp

/-- Piecewise evaluation of `∫ x in Set.Ici c, exponentialPDFReal r x` for all `c : ℝ`. -/
theorem setIntegral_Ici_exponentialPDFReal_eq {r c : ℝ} (hr : 0 < r) :
    ∫ x in Set.Ici c, ProbabilityTheory.exponentialPDFReal r x =
      if 0 ≤ c then Real.exp (-r * c) else 1 := by
  split_ifs with hc
  · exact setIntegral_Ici_exponentialPDFReal hr hc
  · exact setIntegral_Ici_exponentialPDFReal_of_nonpos hr (not_le.mp hc).le

/-- Upper-tail first-moment integral of the exponential density `exponentialPDFReal r` on
`[c, ∞)` for `r > 0` and `c ≥ 0`:
`∫ x in Set.Ici c, x * exponentialPDFReal r x = (c + 1 / r) * exp (-r * c)`. -/
theorem setIntegral_Ici_mul_exponentialPDFReal {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ∫ x in Set.Ici c, x * ProbabilityTheory.exponentialPDFReal r x =
      (c + 1 / r) * Real.exp (-r * c) := by
  rw [integral_Ici_eq_integral_Ioi]
  have hcongr : Set.EqOn (fun x ↦ x * ProbabilityTheory.exponentialPDFReal r x)
      (fun x ↦ x * (r * Real.exp (-r * x))) (Set.Ioi c) := fun x hx ↦ by
    dsimp only
    rw [exponentialPDFReal_of_nonneg (hc.trans (Set.mem_Ioi.mp hx).le)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun x _ ↦ hasDerivAt_neg_add_inv_mul_exp hr x)
      (fun x hx ↦ mul_nonneg (hc.trans (Set.mem_Ioi.mp hx).le)
        (mul_nonneg hr.le (Real.exp_nonneg _)))
      (tendsto_neg_add_inv_mul_exp_atTop hr)]
  ring

end ExponentialIntegrals

/-! ### 3. Tail Probability Formula, Threshold Bound, and Conditioned Expectation -/

section TailAndConditionedExpectation

private lemma uniformMeasure_zero_one_eq_withDensity :
    TauCeti.Probability.uniformMeasure 0 1 =
      volume.withDensity (fun g ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 1 g)) := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  congr 1 with g
  exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal g

private lemma uniformPDFReal_zero_one_nonneg (g : ℝ) :
    0 ≤ TauCeti.Probability.uniformPDFReal 0 1 g := by
  by_cases hg : g ∈ Set.Ioc (0 : ℝ) 1
  · rw [TauCeti.Probability.uniformPDFReal_of_mem hg]
    norm_num
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem hg]

private lemma integral_mul_uniformPDFReal_zero_one (F : ℝ → ℝ) :
    ∫ g, F g * TauCeti.Probability.uniformPDFReal 0 1 g = ∫ g in (0 : ℝ)..1, F g := by
  have hpoint : (fun g ↦ F g * TauCeti.Probability.uniformPDFReal 0 1 g) =
      (Set.Ioc (0 : ℝ) 1).indicator F := by
    ext g
    by_cases hg : g ∈ Set.Ioc (0 : ℝ) 1
    · simp [TauCeti.Probability.uniformPDFReal_of_mem hg, Set.indicator_of_mem hg]
    · simp [TauCeti.Probability.uniformPDFReal_of_notMem hg, Set.indicator_of_notMem hg]
  rw [hpoint, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private lemma hasLaw_uniformPDFReal_of_uniformMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {G : Ω → ℝ}
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw G
      (volume.withDensity (fun g ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal 0 1 g)))
      P := by
  rwa [uniformMeasure_zero_one_eq_withDensity] at hG

private lemma hasLaw_exponentialPDFReal_of_expMeasure {Ω : Type*} {_ : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : Ω → ℝ} {r : ℝ}
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P) :
    HasLaw ξ
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal r x)))
      P :=
  hξ

private lemma uniformExp_tail_eq_intervalIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (m : ℝ) :
    P.real {ω | m ≤ G ω + ξ ω} =
      ∫ g in (0 : ℝ)..1, ∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x := by
  rw [isTopQuantileThreshold_eq_integral_tail hIndep
    (hasLaw_uniformPDFReal_of_uniformMeasure hG)
    (hasLaw_exponentialPDFReal_of_expMeasure hξ)
    TauCeti.Probability.measurable_uniformPDFReal
    (ProbabilityTheory.measurable_exponentialPDFReal r)
    uniformPDFReal_zero_one_nonneg
    (ProbabilityTheory.exponentialPDFReal_nonneg hr) m,
    integral_mul_uniformPDFReal_zero_one]

private lemma uniformExp_condExpAbove_goal_eq_intervalIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    condExpAbove G (fun ω ↦ G ω + ξ ω) P m =
      (1 / α) * ∫ g in (0 : ℝ)..1,
        (∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x) * g := by
  have hG_int : Integrable G P :=
    (memLp_two_of_hasLaw_uniformMeasure hG).integrable one_le_two
  rw [condExpAbove_goal_integral hIndep
    (hasLaw_uniformPDFReal_of_uniformMeasure hG)
    (hasLaw_exponentialPDFReal_of_expMeasure hξ)
    TauCeti.Probability.measurable_uniformPDFReal
    (ProbabilityTheory.measurable_exponentialPDFReal r)
    uniformPDFReal_zero_one_nonneg
    (ProbabilityTheory.exponentialPDFReal_nonneg hr) hα_pos hα hG_int,
    integral_mul_uniformPDFReal_zero_one]

private lemma intervalIntegrable_and_integral_tail_left {r m : ℝ} (hr : 0 < r) :
    let h := max 0 (min m 1)
    IntervalIntegrable
        (fun g ↦ ∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x) volume 0 h ∧
      (∫ g in (0 : ℝ)..h, ∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x) =
        Real.exp (-r * m) * (Real.exp (r * h) - 1) / r := by
  intro h
  rcases le_or_gt m 0 with hm | hm
  · have hh0 : h = 0 := by simp [h, hm]
    rw [hh0]
    exact ⟨IntervalIntegrable.refl, by simp⟩
  · have hh_eq : h = min m 1 := by simp [h, hm.le]
    have hh0 : 0 ≤ h := by rw [hh_eq]; exact le_min hm.le zero_le_one
    have hhm : h ≤ m := by rw [hh_eq]; exact min_le_left m 1
    have hcongr : Set.EqOn
        (fun g ↦ ∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x)
        (fun g ↦ Real.exp (-r * m) * Real.exp (r * g)) (Set.uIcc 0 h) := by
      intro g hg
      rw [Set.uIcc_of_le hh0] at hg
      have hmg : 0 ≤ m - g := by linarith [hg.2]
      dsimp only
      rw [setIntegral_Ici_exponentialPDFReal hr hmg, ← Real.exp_add]
      congr 1
      ring
    have hcont : Continuous (fun g ↦ Real.exp (-r * m) * Real.exp (r * g)) := by fun_prop
    have hint_exp : IntervalIntegrable (fun g ↦ Real.exp (r * g)) volume 0 h := by
      have hc : Continuous (fun g ↦ Real.exp (r * g)) := by fun_prop
      exact hc.intervalIntegrable 0 h
    have hderiv_exp : ∀ t ∈ Set.uIcc 0 h,
        HasDerivAt (fun s ↦ Real.exp (r * s) / r) (Real.exp (r * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (r * s)) (Real.exp (r * t) * r) t := by
        simpa using ((hasDerivAt_id t).const_mul r).exp
      convert h1.div_const r using 1
      have hrne : r ≠ 0 := hr.ne'
      field_simp [hrne]
    refine ⟨(hcont.intervalIntegrable 0 h).congr (hcongr.symm.mono Set.uIoc_subset_uIcc), ?_⟩
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_exp hint_exp]
    simp only [mul_zero, Real.exp_zero]
    ring

private lemma intervalIntegrable_and_integral_tail_right {r m : ℝ} (hr : 0 < r) :
    let h := max 0 (min m 1)
    IntervalIntegrable
        (fun g ↦ ∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x) volume h 1 ∧
      (∫ g in h..1, ∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x) = 1 - h := by
  intro h
  rcases le_or_gt 1 m with hm | hm
  · have hh1 : h = 1 := by simp [h, hm]
    rw [hh1]
    exact ⟨IntervalIntegrable.refl, by simp⟩
  · have hh_eq : h = max 0 m := by simp [h, hm.le]
    have hh1 : h ≤ 1 := by rw [hh_eq]; exact max_le zero_le_one hm.le
    have hmh : m ≤ h := by rw [hh_eq]; exact le_max_right 0 m
    have hcongr : Set.EqOn
        (fun g ↦ ∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x)
        (fun _ ↦ (1 : ℝ)) (Set.uIcc h 1) := by
      intro g hg
      rw [Set.uIcc_of_le hh1] at hg
      exact setIntegral_Ici_exponentialPDFReal_of_nonpos hr (by linarith [hg.1])
    refine ⟨intervalIntegrable_const.congr (hcongr.symm.mono Set.uIoc_subset_uIcc), ?_⟩
    rw [intervalIntegral.integral_congr hcongr]
    simp

private lemma hasDerivAt_mul_exp_div {r : ℝ} (hr : 0 < r) (g : ℝ) :
    HasDerivAt (fun t ↦ ((r * t - 1) * Real.exp (r * t)) / r ^ 2) (g * Real.exp (r * g)) g := by
  have h1 : HasDerivAt (fun t : ℝ ↦ r * t - 1) r g := by
    simpa using ((hasDerivAt_id g).const_mul r).sub_const 1
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (r * t)) (Real.exp (r * g) * r) g := by
    simpa using ((hasDerivAt_id g).const_mul r).exp
  convert (h1.mul h2).div_const (r ^ 2) using 1
  have hrne : r ≠ 0 := hr.ne'
  field_simp [hrne]
  ring

private lemma intervalIntegrable_and_integral_goal_left {r m : ℝ} (hr : 0 < r) :
    let h := max 0 (min m 1)
    IntervalIntegrable
        (fun g ↦ (∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x) * g)
        volume 0 h ∧
      (∫ g in (0 : ℝ)..h,
          (∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x) * g) =
        Real.exp (-r * m) * (r * h * Real.exp (r * h) - Real.exp (r * h) + 1) / r ^ 2 := by
  intro h
  rcases le_or_gt m 0 with hm | hm
  · have hh0 : h = 0 := by simp [h, hm]
    rw [hh0]
    exact ⟨IntervalIntegrable.refl, by simp⟩
  · have hh_eq : h = min m 1 := by simp [h, hm.le]
    have hh0 : 0 ≤ h := by rw [hh_eq]; exact le_min hm.le zero_le_one
    have hhm : h ≤ m := by rw [hh_eq]; exact min_le_left m 1
    have hcongr : Set.EqOn
        (fun g ↦ (∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x) * g)
        (fun g ↦ Real.exp (-r * m) * (g * Real.exp (r * g))) (Set.uIcc 0 h) := by
      intro g hg
      rw [Set.uIcc_of_le hh0] at hg
      have hmg : 0 ≤ m - g := by linarith [hg.2]
      dsimp only
      rw [setIntegral_Ici_exponentialPDFReal hr hmg,
        show -r * (m - g) = -r * m + r * g by ring, Real.exp_add]
      ring
    have hcont : Continuous (fun g ↦ Real.exp (-r * m) * (g * Real.exp (r * g))) := by fun_prop
    have hint_gexp : IntervalIntegrable (fun g ↦ g * Real.exp (r * g)) volume 0 h := by
      have hc : Continuous (fun g ↦ g * Real.exp (r * g)) := by fun_prop
      exact hc.intervalIntegrable 0 h
    refine ⟨(hcont.intervalIntegrable 0 h).congr (hcongr.symm.mono Set.uIoc_subset_uIcc), ?_⟩
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun g _ ↦ hasDerivAt_mul_exp_div hr g) hint_gexp]
    simp only [mul_zero, zero_sub, Real.exp_zero, mul_one, neg_div]
    ring

private lemma intervalIntegrable_and_integral_goal_right {r m : ℝ} (hr : 0 < r) :
    let h := max 0 (min m 1)
    IntervalIntegrable
        (fun g ↦ (∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x) * g)
        volume h 1 ∧
      (∫ g in h..1,
          (∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x) * g) =
        (1 - h ^ 2) / 2 := by
  intro h
  rcases le_or_gt 1 m with hm | hm
  · have hh1 : h = 1 := by simp [h, hm]
    rw [hh1]
    exact ⟨IntervalIntegrable.refl, by simp⟩
  · have hh_eq : h = max 0 m := by simp [h, hm.le]
    have hh1 : h ≤ 1 := by rw [hh_eq]; exact max_le zero_le_one hm.le
    have hmh : m ≤ h := by rw [hh_eq]; exact le_max_right 0 m
    have hcongr : Set.EqOn
        (fun g ↦ (∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x) * g)
        (fun g ↦ g) (Set.uIcc h 1) := by
      intro g hg
      rw [Set.uIcc_of_le hh1] at hg
      dsimp only
      rw [setIntegral_Ici_exponentialPDFReal_of_nonpos hr (by linarith [hg.1]), one_mul]
    refine ⟨(continuous_id.intervalIntegrable h 1).congr
      (hcongr.symm.mono Set.uIoc_subset_uIcc), ?_⟩
    rw [intervalIntegral.integral_congr hcongr, integral_id]
    ring

/-- **General tail probability formula** for `G ~ Uniform(0, 1)` and independent `ξ ~ Exp(r)`:
for any threshold `m : ℝ` with `h = max 0 (min m 1)`,
`P.real {ω | m ≤ G ω + ξ ω} = (exp (-r * m) * (exp (r * h) - 1) + r * (1 - h)) / r`. -/
theorem uniformExp_tail_prob_general {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (m : ℝ) :
    let h := max 0 (min m 1)
    P.real {ω | m ≤ G ω + ξ ω} =
      (Real.exp (-r * m) * (Real.exp (r * h) - 1) + r * (1 - h)) / r := by
  dsimp only
  generalize hh : max 0 (min m 1) = h
  have hleft := intervalIntegrable_and_integral_tail_left (m := m) hr
  have hright := intervalIntegrable_and_integral_tail_right (m := m) hr
  dsimp only at hleft hright
  rw [hh] at hleft hright
  rw [uniformExp_tail_eq_intervalIntegral hr hG hξ hIndep m,
    ← intervalIntegral.integral_add_adjacent_intervals hleft.1 hright.1,
    hleft.2, hright.2, eq_div_iff hr.ne']
  have hrne : r ≠ 0 := hr.ne'
  field_simp [hrne]

/-- **Tail probability formula for nonnegative thresholds**: for `0 ≤ m`,
`P.real {ω | m ≤ G ω + ξ ω} = (exp (-r * m) * (exp (r * min m 1) - 1) + r * (1 - min m 1)) / r`. -/
theorem uniformExp_tail_prob {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hm : 0 ≤ m) :
    let h := min m 1
    P.real {ω | m ≤ G ω + ξ ω} =
      (Real.exp (-r * m) * (Real.exp (r * h) - 1) + r * (1 - h)) / r := by
  have hmax : max 0 (min m 1) = min m 1 := max_eq_right (le_min hm zero_le_one)
  simpa only [hmax] using uniformExp_tail_prob_general hr hG hξ hIndep m

/-- **Quantile threshold identity for nonnegative thresholds**: when `0 ≤ m` and `m` is a
top-`α` quantile threshold for `G + ξ`, `r * α = exp (-r * m) * (exp (r * h) - 1) + r * (1 - h)`
with `h = min m 1`. -/
theorem uniformExp_tail_formula {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hm : 0 ≤ m)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    let h := min m 1
    r * α = Real.exp (-r * m) * (Real.exp (r * h) - 1) + r * (1 - h) := by
  have hprob := uniformExp_tail_prob hr hG hξ hIndep hm
  rw [hα] at hprob
  dsimp only at hprob ⊢
  generalize hh : min m 1 = h at hprob ⊢
  have hrne : r ≠ 0 := hr.ne'
  rw [hprob]
  field_simp [hrne]

/-- Any top-`α` quantile threshold `m` for `G + ξ` with `α < 1` is strictly positive. -/
theorem pos_threshold_of_lt_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_lt : α < 1)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    0 < m := by
  by_contra! hm
  have hprob := uniformExp_tail_prob_general hr hG hξ hIndep m
  have hmax : max 0 (min m 1) = 0 := by simp [hm]
  rw [hmax, hα] at hprob
  have hrne : r ≠ 0 := hr.ne'
  have h1 : α = 1 := by
    rw [hprob]
    simp [div_self hrne]
  linarith

/-- **Quantile threshold identity for `α < 1`**: when `α < 1` and `m` is a top-`α` quantile
threshold for `G + ξ`, `r * α = exp (-r * m) * (exp (r * h) - 1) + r * (1 - h)` with
`h = min m 1`. -/
theorem uniformExp_tail_formula_of_lt_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_lt : α < 1)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    let h := min m 1
    r * α = Real.exp (-r * m) * (Real.exp (r * h) - 1) + r * (1 - h) :=
  uniformExp_tail_formula hr hG hξ hIndep
    (pos_threshold_of_lt_one hr hG hξ hIndep hα_lt hα).le hα

/-- At threshold `m = 1`, the upper-tail probability of `G + ξ` equals
`(1 / r) * (1 - exp (-r))`. -/
theorem uniformExp_tail_prob_at_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) :
    P.real {ω | 1 ≤ G ω + ξ ω} = (1 / r) * (1 - Real.exp (-r)) := by
  have hprob := uniformExp_tail_prob hr hG hξ hIndep zero_le_one
  simp only [min_self, mul_one, sub_self, mul_zero, add_zero] at hprob
  rw [hprob, mul_sub, mul_one, ← Real.exp_add]
  have hsum : -r + r = 0 := by ring
  rw [hsum, Real.exp_zero]
  ring

private lemma strictAntiOn_tail_profile {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (fun x : ℝ ↦ (1 - Real.exp (-r * x)) / r + (1 - x)) (Set.Icc 0 1) := by
  let φ : ℝ → ℝ := fun x ↦ (1 - Real.exp (-r * x)) / r + (1 - x)
  have hderiv : ∀ x : ℝ, HasDerivAt φ (Real.exp (-r * x) - 1) x := by
    intro x
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-r * t)) (Real.exp (-r * x) * (-r)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-r)).exp
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-r * t)) (r * Real.exp (-r * x)) x := by
      convert h0.const_sub (1 : ℝ) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-r * t)) / r) (Real.exp (-r * x)) x := by
      convert h1.div_const r using 1
      have hrne : r ≠ 0 := hr.ne'
      field_simp [hrne]
    have h3 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    exact h2.add h3
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hderiv x).deriv, sub_neg, Real.exp_lt_one_iff]
  nlinarith [hx.1]

/-- For any threshold `m < 1`, the upper-tail probability `P.real {ω | m ≤ G ω + ξ ω}` strictly
exceeds `(1 / r) * (1 - exp (-r))`. -/
theorem lt_tail_prob_of_lt_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hm : m < 1) :
    (1 / r) * (1 - Real.exp (-r)) < P.real {ω | m ≤ G ω + ξ ω} := by
  let φ : ℝ → ℝ := fun x ↦ (1 - Real.exp (-r * x)) / r + (1 - x)
  have hanti : StrictAntiOn φ (Set.Icc 0 1) := strictAntiOn_tail_profile hr
  have hφ0 : φ 0 = 1 := by simp [φ]
  have hφ1 : φ 1 = (1 / r) * (1 - Real.exp (-r)) := by
    dsimp only [φ]
    rw [mul_one, sub_self, add_zero, one_div, inv_mul_eq_div]
  have hrne : r ≠ 0 := hr.ne'
  rcases le_or_gt m 0 with hm0 | hm0
  · have hprob := uniformExp_tail_prob_general hr hG hξ hIndep m
    have hmax : max 0 (min m 1) = 0 := by simp [hm0]
    rw [hmax] at hprob
    have h1 : P.real {ω | m ≤ G ω + ξ ω} = 1 := by
      rw [hprob]
      simp [div_self hrne]
    calc
      (1 / r) * (1 - Real.exp (-r)) = φ 1 := hφ1.symm
      _ < φ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
      _ = 1 := hφ0
      _ = P.real {ω | m ≤ G ω + ξ ω} := h1.symm
  · have hprob := uniformExp_tail_prob hr hG hξ hIndep hm0.le
    have hmin : min m 1 = m := min_eq_left hm.le
    rw [hmin] at hprob
    have hφm : P.real {ω | m ≤ G ω + ξ ω} = φ m := by
      dsimp only [φ]
      rw [hprob, mul_sub, mul_one, ← Real.exp_add]
      have hexp : -r * m + r * m = 0 := by ring
      rw [hexp, Real.exp_zero]
      field_simp [hrne]
    calc
      (1 / r) * (1 - Real.exp (-r)) = φ 1 := hφ1.symm
      _ < φ m := hanti ⟨hm0.le, hm.le⟩ ⟨zero_le_one, le_rfl⟩ hm
      _ = P.real {ω | m ≤ G ω + ξ ω} := hφm.symm

/-- **Threshold lower bound**: if `m` is a top-`α` quantile threshold for `G + ξ` with
`α ≤ (1 / r) * (1 - exp (-r))`, then `1 ≤ m`. -/
theorem one_le_threshold_of_le_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P)
    (hα_le : α ≤ (1 / r) * (1 - Real.exp (-r)))
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    1 ≤ m := by
  by_contra! hm
  have hlt := lt_tail_prob_of_lt_one hr hG hξ hIndep hm
  rw [hα] at hlt
  linarith

/-- **Threshold lower bound in `ε` parameterization**: when `0 < ε`, `r = 1 / (ε * √12)`, and
`α ≤ ε * √12 * (1 - exp (-1 / (ε * √12)))`, any top-`α` quantile threshold `m` satisfies `1 ≤ m`. -/
theorem one_le_threshold_of_le_eps_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {ε r α m : ℝ} (hε : 0 < ε)
    (hr : r = 1 / (ε * √12))
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P)
    (hα_le : α ≤ ε * √12 * (1 - Real.exp (-1 / (ε * √12))))
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    1 ≤ m := by
  have hr_pos : 0 < r := by rw [hr]; positivity
  have hinv : 1 / r = ε * √12 := by rw [hr, one_div_one_div]
  have hneg : -r = -1 / (ε * √12) := by rw [hr]; ring
  apply one_le_threshold_of_le_bound hr_pos hG hξ hIndep _ hα
  rwa [hinv, hneg]

/-- **Threshold lower bound under variance-calibrated rate**: when `0 < ε`, `r = √12 / ε`, and
`α ≤ (ε / √12) * (1 - exp (-√12 / ε))`, any top-`α` quantile threshold `m` satisfies `1 ≤ m`. -/
theorem one_le_threshold_of_le_calibrated_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {ε r α m : ℝ} (hε : 0 < ε)
    (hr : r = √12 / ε)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P)
    (hα_le : α ≤ (ε / √12) * (1 - Real.exp (-√12 / ε)))
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    1 ≤ m := by
  have hr_pos : 0 < r := by rw [hr]; positivity
  have hinv : 1 / r = ε / √12 := by rw [hr, one_div_div]
  have hneg : -r = -√12 / ε := by rw [hr]; ring
  apply one_le_threshold_of_le_bound hr_pos hG hξ hIndep _ hα
  rwa [hinv, hneg]

/-- **Explicit closed-form threshold existence** in the plateau regime: for every
`0 < α ≤ (1 / r) * (1 - exp (-r))`, `m = (1 / r) * log ((exp r - 1) / (r * α))` satisfies
`1 ≤ m` and `IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m`. -/
theorem exists_threshold_of_le_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_pos : 0 < α)
    (hα_le : α ≤ (1 / r) * (1 - Real.exp (-r))) :
    ∃ m : ℝ, 1 ≤ m ∧ IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m := by
  let m : ℝ := (1 / r) * Real.log ((Real.exp r - 1) / (r * α))
  have hexp_gt : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
  have hexp_sub_pos : 0 < Real.exp r - 1 := sub_pos.mpr hexp_gt
  have hrα_pos : 0 < r * α := mul_pos hr hα_pos
  have hratio_ge : Real.exp r ≤ (Real.exp r - 1) / (r * α) := by
    rw [le_div_iff₀ hrα_pos]
    have h1 : r * α ≤ 1 - Real.exp (-r) := by
      have := mul_le_mul_of_nonneg_left hα_le hr.le
      rwa [← mul_assoc, mul_one_div_cancel hr.ne', one_mul] at this
    have h3 : Real.exp r * (1 - Real.exp (-r)) = Real.exp r - 1 := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      Real.exp r * (r * α) ≤ Real.exp r * (1 - Real.exp (-r)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos r).le
      _ = Real.exp r - 1 := h3
  have hm_ge : 1 ≤ m := by
    have hlog : r ≤ Real.log ((Real.exp r - 1) / (r * α)) := by
      have h := Real.log_le_log (Real.exp_pos r) hratio_ge
      rwa [Real.log_exp] at h
    calc
      (1 : ℝ) = (1 / r) * r := (one_div_mul_cancel hr.ne').symm
      _ ≤ (1 / r) * Real.log ((Real.exp r - 1) / (r * α)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
  refine ⟨m, hm_ge, ?_⟩
  rw [isTopQuantileThreshold_iff]
  have hprob := uniformExp_tail_prob hr hG hξ hIndep (zero_le_one.trans hm_ge)
  have hmin : min m 1 = 1 := min_eq_right hm_ge
  rw [hmin] at hprob
  have hratio_pos : 0 < (Real.exp r - 1) / (r * α) := div_pos hexp_sub_pos hrα_pos
  have hexp_m : Real.exp (-r * m) = (r * α) / (Real.exp r - 1) := by
    have harg : -r * m = -Real.log ((Real.exp r - 1) / (r * α)) := by
      dsimp only [m]
      have hrne : r ≠ 0 := hr.ne'
      field_simp [hrne]
    rw [harg, Real.exp_neg, Real.exp_log hratio_pos, inv_div]
  rw [hprob, mul_one, sub_self, mul_zero, add_zero, hexp_m]
  have hrne : r ≠ 0 := hr.ne'
  have hsubne : Real.exp r - 1 ≠ 0 := hexp_sub_pos.ne'
  field_simp [hrne, hsubne]

/-- **General conditioned expectation formula** for `G ~ Uniform(0, 1)` and independent
`ξ ~ Exp(r)`: for any threshold `m : ℝ` with `α = P.real {ω | m ≤ G ω + ξ ω} > 0` and
`h = max 0 (min m 1)`, `condExpAbove G (fun ω ↦ G ω + ξ ω) P m` equals
`(1 / (2 * r)) * ((r ^ 2 * (1 - h ^ 2) * exp (r * m) + 2 * r * h * exp (r * h)`
`- 2 * exp (r * h) + 2) / (r * (1 - h) * exp (r * m) + exp (r * h) - 1))`. -/
theorem condExpAbove_uniformExp_general {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    let h := max 0 (min m 1)
    condExpAbove G (fun ω ↦ G ω + ξ ω) P m =
      (1 / (2 * r)) *
        ((r ^ 2 * (1 - h ^ 2) * Real.exp (r * m) +
            2 * r * h * Real.exp (r * h) - 2 * Real.exp (r * h) + 2) /
          (r * (1 - h) * Real.exp (r * m) + Real.exp (r * h) - 1)) := by
  dsimp only
  generalize hh : max 0 (min m 1) = h
  have hleft := intervalIntegrable_and_integral_goal_left (m := m) hr
  have hright := intervalIntegrable_and_integral_goal_right (m := m) hr
  dsimp only at hleft hright
  rw [hh] at hleft hright
  have htail := uniformExp_tail_prob_general hr hG hξ hIndep m
  rw [hα] at htail
  dsimp only at htail
  rw [hh] at htail
  have hrne : r ≠ 0 := hr.ne'
  have hexp_prod : Real.exp (-r * m) * Real.exp (r * m) = 1 := by
    rw [← Real.exp_add]
    simp
  have hα_denom :
      r * (1 - h) * Real.exp (r * m) + Real.exp (r * h) - 1 =
        α * r * Real.exp (r * m) := by
    have h1 : α * r = Real.exp (-r * m) * (Real.exp (r * h) - 1) + r * (1 - h) := by
      rw [htail]
      field_simp [hrne]
    calc
      r * (1 - h) * Real.exp (r * m) + Real.exp (r * h) - 1
          = (Real.exp (-r * m) * Real.exp (r * m)) * (Real.exp (r * h) - 1) +
              r * (1 - h) * Real.exp (r * m) := by
            rw [hexp_prod, one_mul]
            ring
      _ = (Real.exp (-r * m) * (Real.exp (r * h) - 1) + r * (1 - h)) * Real.exp (r * m) := by
            ring
      _ = α * r * Real.exp (r * m) := by rw [← h1]
  have hdenom_ne : r * (1 - h) * Real.exp (r * m) + Real.exp (r * h) - 1 ≠ 0 := by
    rw [hα_denom]
    exact mul_ne_zero (mul_ne_zero hα_pos.ne' hrne) (Real.exp_ne_zero _)
  rw [uniformExp_condExpAbove_goal_eq_intervalIntegral hr hG hξ hIndep hα_pos hα,
    ← intervalIntegral.integral_add_adjacent_intervals hleft.1 hright.1,
    hleft.2, hright.2, hα_denom]
  have hαne : α ≠ 0 := hα_pos.ne'
  have hexp_ne : Real.exp (r * m) ≠ 0 := Real.exp_ne_zero _
  field_simp [hαne, hrne, hexp_ne]
  rw [show -(r * m) = -r * m by ring]
  calc
    (Real.exp (-r * m) * (Real.exp (r * h) * (r * h - 1) + 1) * 2 +
        r ^ 2 * (1 - h ^ 2)) * Real.exp (r * m)
      = 2 * (Real.exp (-r * m) * Real.exp (r * m)) *
          (r * h * Real.exp (r * h) - Real.exp (r * h) + 1) +
        r ^ 2 * (1 - h ^ 2) * Real.exp (r * m) := by ring
    _ = 2 * 1 * (r * h * Real.exp (r * h) - Real.exp (r * h) + 1) +
        r ^ 2 * (1 - h ^ 2) * Real.exp (r * m) := by rw [hexp_prod]
    _ = _ := by ring

/-- **Conditioned expectation formula for nonnegative thresholds**: when `0 ≤ m` and `α > 0`,
`condExpAbove G (fun ω ↦ G ω + ξ ω) P m` equals the closed-form expression with `h = min m 1`. -/
theorem condExpAbove_uniformExp_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_pos : 0 < α) (hm : 0 ≤ m)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    let h := min m 1
    condExpAbove G (fun ω ↦ G ω + ξ ω) P m =
      (1 / (2 * r)) *
        ((r ^ 2 * (1 - h ^ 2) * Real.exp (r * m) +
            2 * r * h * Real.exp (r * h) - 2 * Real.exp (r * h) + 2) /
          (r * (1 - h) * Real.exp (r * m) + Real.exp (r * h) - 1)) := by
  have hmax : max 0 (min m 1) = min m 1 := max_eq_right (le_min hm zero_le_one)
  simpa only [hmax] using condExpAbove_uniformExp_general hr hG hξ hIndep hα_pos hα

/-- **Conditioned expectation formula for `α < 1`**: when `0 < α < 1`, `condExpAbove G` equals
the closed-form expression with `h = min m 1`. -/
theorem condExpAbove_uniformExp_eq_of_lt_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_pos : 0 < α) (hα_lt : α < 1)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    let h := min m 1
    condExpAbove G (fun ω ↦ G ω + ξ ω) P m =
      (1 / (2 * r)) *
        ((r ^ 2 * (1 - h ^ 2) * Real.exp (r * m) +
            2 * r * h * Real.exp (r * h) - 2 * Real.exp (r * h) + 2) /
          (r * (1 - h) * Real.exp (r * m) + Real.exp (r * h) - 1)) :=
  condExpAbove_uniformExp_eq hr hG hξ hIndep hα_pos
    (pos_threshold_of_lt_one hr hG hξ hIndep hα_lt hα).le hα

end TailAndConditionedExpectation

/-! ### 4. Plateau Regime (`1 ≤ m`) and Main Theorems -/

section MainTheorems

private lemma inner_sum_exponentialPDFReal_of_nonneg {r c g : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    (∫ x in Set.Ici c, (g + x) * ProbabilityTheory.exponentialPDFReal r x) =
      (g + c + 1 / r) * ∫ x in Set.Ici c, ProbabilityTheory.exponentialPDFReal r x := by
  have hint0 : IntegrableOn (ProbabilityTheory.exponentialPDFReal r) (Set.Ici c) :=
    (integrable_exponentialPDFReal hr).integrableOn
  have hint1 : IntegrableOn (fun x ↦ x * ProbabilityTheory.exponentialPDFReal r x) (Set.Ici c) :=
    (integrable_mul_exponentialPDFReal hr).integrableOn
  have hfun : (fun x ↦ (g + x) * ProbabilityTheory.exponentialPDFReal r x) =
      fun x ↦ g * ProbabilityTheory.exponentialPDFReal r x +
        x * ProbabilityTheory.exponentialPDFReal r x := by
    ext x
    ring
  rw [hfun, integral_add (hint0.const_mul g) hint1, integral_const_mul,
    setIntegral_Ici_exponentialPDFReal hr hc, setIntegral_Ici_mul_exponentialPDFReal hr hc]
  ring

private lemma inner_mul_sum_exponentialPDFReal_of_nonneg {r c g : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    (∫ x in Set.Ici c, g * (g + x) * ProbabilityTheory.exponentialPDFReal r x) =
      (g + c + 1 / r) * ((∫ x in Set.Ici c, ProbabilityTheory.exponentialPDFReal r x) * g) := by
  have hfun : (fun x ↦ g * (g + x) * ProbabilityTheory.exponentialPDFReal r x) =
      fun x ↦ g * ((g + x) * ProbabilityTheory.exponentialPDFReal r x) := by
    ext x
    ring
  rw [hfun, integral_const_mul, inner_sum_exponentialPDFReal_of_nonneg hr hc]
  ring

/-- In the plateau regime `1 ≤ m`, the conditioned expectation of the proxy measure `G + ξ`
given `G + ξ ≥ m` equals `m + 1 / r` by the memoryless property of the exponential tail. -/
theorem condExpAbove_proxy_uniformExp_of_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) (hm : 1 ≤ m) :
    condExpAbove (fun ω ↦ G ω + ξ ω) (fun ω ↦ G ω + ξ ω) P m = m + 1 / r := by
  have hG' := hasLaw_uniformPDFReal_of_uniformMeasure hG
  have hξ' := hasLaw_exponentialPDFReal_of_expMeasure hξ
  have hG_Lp := memLp_two_of_hasLaw_uniformMeasure hG
  have hξ_Lp := memLp_two_of_hasLaw_expMeasure hr hξ
  have hM_int : Integrable (fun ω ↦ G ω + ξ ω) P := (hG_Lp.add hξ_Lp).integrable one_le_two
  rw [condExpAbove_fubini_formula (f := fun z : ℝ × ℝ ↦ z.1 + z.2) hIndep hG' hξ'
    TauCeti.Probability.measurable_uniformPDFReal
    (ProbabilityTheory.measurable_exponentialPDFReal r)
    uniformPDFReal_zero_one_nonneg
    (ProbabilityTheory.exponentialPDFReal_nonneg hr) hα_pos hα
    (measurable_fst.add measurable_snd).aestronglyMeasurable hM_int]
  dsimp only
  have hpt : (fun g ↦
        (∫ x in Set.Ici (m - g), (g + x) * ProbabilityTheory.exponentialPDFReal r x) *
          TauCeti.Probability.uniformPDFReal 0 1 g) =
      fun g ↦ (m + 1 / r) *
        ((∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x) *
          TauCeti.Probability.uniformPDFReal 0 1 g) := by
    ext g
    by_cases hg : g ∈ Set.Ioc (0 : ℝ) 1
    · have hmg : 0 ≤ m - g := by linarith [hg.2]
      rw [inner_sum_exponentialPDFReal_of_nonneg hr hmg]
      have hsimp : g + (m - g) + 1 / r = m + 1 / r := by ring
      rw [hsimp, mul_assoc]
    · simp [TauCeti.Probability.uniformPDFReal_of_notMem hg]
  rw [hpt, integral_const_mul,
    ← isTopQuantileThreshold_eq_integral_tail hIndep hG' hξ'
      TauCeti.Probability.measurable_uniformPDFReal
      (ProbabilityTheory.measurable_exponentialPDFReal r)
      uniformPDFReal_zero_one_nonneg
      (ProbabilityTheory.exponentialPDFReal_nonneg hr) m,
    hα]
  have hαne : α ≠ 0 := hα_pos.ne'
  field_simp [hαne]

/-- In the plateau regime `1 ≤ m`, `𝔼_α[G(G + ξ)] = 𝔼_α[G] · 𝔼_α[G + ξ]`. -/
theorem condExpAbove_prod_uniformExp_of_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) (hm : 1 ≤ m) :
    condExpAbove (fun ω ↦ G ω * (G ω + ξ ω)) (fun ω ↦ G ω + ξ ω) P m =
      condExpAbove G (fun ω ↦ G ω + ξ ω) P m *
        condExpAbove (fun ω ↦ G ω + ξ ω) (fun ω ↦ G ω + ξ ω) P m := by
  have hG' := hasLaw_uniformPDFReal_of_uniformMeasure hG
  have hξ' := hasLaw_exponentialPDFReal_of_expMeasure hξ
  have hG_Lp := memLp_two_of_hasLaw_uniformMeasure hG
  have hξ_Lp := memLp_two_of_hasLaw_expMeasure hr hξ
  have hG_int : Integrable G P := hG_Lp.integrable one_le_two
  have hGM_int : Integrable (fun ω ↦ G ω * (G ω + ξ ω)) P :=
    hG_Lp.integrable_mul (hG_Lp.add hξ_Lp)
  rw [condExpAbove_fubini_formula (f := fun z : ℝ × ℝ ↦ z.1 * (z.1 + z.2)) hIndep hG' hξ'
    TauCeti.Probability.measurable_uniformPDFReal
    (ProbabilityTheory.measurable_exponentialPDFReal r)
    uniformPDFReal_zero_one_nonneg
    (ProbabilityTheory.exponentialPDFReal_nonneg hr) hα_pos hα
    (measurable_fst.mul (measurable_fst.add measurable_snd)).aestronglyMeasurable hGM_int]
  dsimp only
  have hpt : (fun g ↦
        (∫ x in Set.Ici (m - g), g * (g + x) * ProbabilityTheory.exponentialPDFReal r x) *
          TauCeti.Probability.uniformPDFReal 0 1 g) =
      fun g ↦ (m + 1 / r) *
        ((∫ x in Set.Ici (m - g), ProbabilityTheory.exponentialPDFReal r x) * g *
          TauCeti.Probability.uniformPDFReal 0 1 g) := by
    ext g
    by_cases hg : g ∈ Set.Ioc (0 : ℝ) 1
    · have hmg : 0 ≤ m - g := by linarith [hg.2]
      rw [inner_mul_sum_exponentialPDFReal_of_nonneg hr hmg]
      have hsimp : g + (m - g) + 1 / r = m + 1 / r := by ring
      rw [hsimp, mul_assoc]
    · simp [TauCeti.Probability.uniformPDFReal_of_notMem hg]
  rw [hpt, integral_const_mul, ← mul_assoc, mul_comm (1 / α) (m + 1 / r), mul_assoc,
    ← condExpAbove_goal_integral hIndep hG' hξ'
      TauCeti.Probability.measurable_uniformPDFReal
      (ProbabilityTheory.measurable_exponentialPDFReal r)
      uniformPDFReal_zero_one_nonneg
      (ProbabilityTheory.exponentialPDFReal_nonneg hr) hα_pos hα hG_int,
    condExpAbove_proxy_uniformExp_of_one_le hr hG hξ hIndep hα_pos hα hm]
  ring

/-- In the plateau regime `1 ≤ m`, the conditioned covariance `Cov_α(G, G + ξ)` vanishes. -/
theorem condCovAbove_uniformExp_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) (hm : 1 ≤ m) :
    condCovAbove G (fun ω ↦ G ω + ξ ω) (fun ω ↦ G ω + ξ ω) P m = 0 := by
  have hG_Lp := memLp_two_of_hasLaw_uniformMeasure hG
  have hξ_Lp := memLp_two_of_hasLaw_expMeasure hr hξ
  have hM_Lp : MemLp (fun ω ↦ G ω + ξ ω) 2 P := hG_Lp.add hξ_Lp
  rw [condCovAbove_eq_sub (hα.measure_ne_zero hα_pos) hG_Lp hM_Lp,
    condExpAbove_prod_uniformExp_of_one_le hr hG hξ hIndep hα_pos hα hm, sub_self]

/-- In the plateau regime `1 ≤ m`, the conditioned correlation `ρ_α = Corr_α(G, G + ξ)` vanishes. -/
theorem condCorrAbove_uniformExp_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) (hm : 1 ≤ m) :
    condCorrAbove G (fun ω ↦ G ω + ξ ω) P m = 0 := by
  rw [condCorrAbove_eq, condCovAbove_uniformExp_eq_zero hr hG hξ hIndep hα_pos hα hm, zero_div]

/-- In the plateau regime `1 ≤ m`, the conditioned goal expectation equals
`(1 / r) * ((r * exp r - exp r + 1) / (exp r - 1))`. -/
theorem condExpAbove_uniformExp_of_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) (hm : 1 ≤ m) :
    condExpAbove G (fun ω ↦ G ω + ξ ω) P m =
      (1 / r) * ((r * Real.exp r - Real.exp r + 1) / (Real.exp r - 1)) := by
  have heq := condExpAbove_uniformExp_eq hr hG hξ hIndep hα_pos (zero_le_one.trans hm) hα
  have hmin : min m 1 = 1 := min_eq_right hm
  dsimp only at heq
  rw [hmin] at heq
  rw [heq]
  have hrne : r ≠ 0 := hr.ne'
  have hexpne : Real.exp r - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)).ne'
  field_simp [hrne, hexpne]
  ring

/-- Equivalent decomposed form `1 - 1 / r + 1 / (exp r - 1)` of `condExpAbove G` for `1 ≤ m`. -/
theorem condExpAbove_uniformExp_of_one_le_eq_sub_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {r α m : ℝ} (hr : 0 < r)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_pos : 0 < α)
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) (hm : 1 ≤ m) :
    condExpAbove G (fun ω ↦ G ω + ξ ω) P m =
      1 - 1 / r + 1 / (Real.exp r - 1) := by
  rw [condExpAbove_uniformExp_of_one_le hr hG hξ hIndep hα_pos hα hm]
  have hrne : r ≠ 0 := hr.ne'
  have hexpne : Real.exp r - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)).ne'
  field_simp [hrne, hexpne]
  ring

/-- **Uniform-exponential Goodhart plateau**: for `G ~ Uniform(0, 1)`, independent
`ξ ~ Exp(r)` with `r = 1 / (ε * √12)` (`ε > 0`), and `0 < α ≤ ε * √12 * (1 - exp (-1 / (ε * √12)))`,
the conditioned correlation `ρ_α` vanishes and
`𝔼_α[G] = (1 / r) * ((r * exp r - exp r + 1) / (exp r - 1))`. -/
theorem theorem_uniform_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {ε r α m : ℝ} (hε : 0 < ε)
    (hr : r = 1 / (ε * √12))
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_pos : 0 < α)
    (hα_le : α ≤ ε * √12 * (1 - Real.exp (-1 / (ε * √12))))
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    condCorrAbove G (fun ω ↦ G ω + ξ ω) P m = 0 ∧
      condExpAbove G (fun ω ↦ G ω + ξ ω) P m =
        (1 / r) * ((r * Real.exp r - Real.exp r + 1) / (Real.exp r - 1)) := by
  have hr_pos : 0 < r := by rw [hr]; positivity
  have hm : 1 ≤ m := one_le_threshold_of_le_eps_bound hε hr hG hξ hIndep hα_le hα
  exact ⟨condCorrAbove_uniformExp_eq_zero hr_pos hG hξ hIndep hα_pos hα hm,
    condExpAbove_uniformExp_of_one_le hr_pos hG hξ hIndep hα_pos hα hm⟩

private lemma inv_exp_sub_one_le_two_div_sq {r : ℝ} (hr : 0 < r) :
    0 ≤ 1 / (Real.exp r - 1) ∧ 1 / (Real.exp r - 1) ≤ 2 / r ^ 2 := by
  have hquad := Real.quadratic_le_exp_of_nonneg hr.le
  have hr2 : 0 < r ^ 2 / 2 := by positivity
  have hsub : r ^ 2 / 2 ≤ Real.exp r - 1 := by linarith
  have hexp_pos : 0 < Real.exp r - 1 := lt_of_lt_of_le hr2 hsub
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ hexp_pos (pow_pos hr 2)]
  nlinarith

private lemma isBigO_sq_and_tendsto_of_bound {f : ℝ → ℝ} (c₀ C : ℝ)
    (hbound : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ f ε - (1 - c₀ * ε) ∧ f ε - (1 - c₀ * ε) ≤ C * ε ^ 2) :
    ((fun ε ↦ f ε - (1 - c₀ * ε)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2)) ∧
      Tendsto f (𝓝[>] 0) (𝓝 1) := by
  have hO : (fun ε ↦ f ε - (1 - c₀ * ε)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [hbound] with ε ⟨h0, hle⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (sq_nonneg ε)]
    exact hle
  refine ⟨hO, ?_⟩
  have hrem : Tendsto (fun ε ↦ f ε - (1 - c₀ * ε)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2) ?_
    have hcont : Continuous (fun ε : ℝ ↦ C * ε ^ 2) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmain : Tendsto (fun ε : ℝ ↦ 1 - c₀ * ε) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun ε : ℝ ↦ 1 - c₀ * ε) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using hmain.add hrem

/-- **Asymptotic expansion of `𝔼_α[G]` as `ε → 0⁺`** (for a family of probability spaces
indexed by `ε`): for any threshold family in the plateau regime
`α ε ≤ ε * √12 * (1 - exp (-1 / (ε * √12)))`,
`𝔼_α[G] - (1 - ε * √12) = O(ε ^ 2)` and `𝔼_α[G] → 1` as `ε → 0⁺`. -/
theorem theorem_uniform_exp_asymptotic_family {Ω : ℝ → Type*}
    {mΩ : ∀ ε, MeasurableSpace (Ω ε)} {P : ∀ ε, Measure (Ω ε)}
    [∀ ε, IsFiniteMeasure (P ε)] {G ξ : ∀ ε, Ω ε → ℝ} {α m : ℝ → ℝ}
    (hG : ∀ᶠ ε in 𝓝[>] 0, HasLaw (G ε) (TauCeti.Probability.uniformMeasure 0 1) (P ε))
    (hξ : ∀ᶠ ε in 𝓝[>] 0,
      HasLaw (ξ ε) (ProbabilityTheory.expMeasure (1 / (ε * √12))) (P ε))
    (hIndep : ∀ᶠ ε in 𝓝[>] 0, IndepFun (G ε) (ξ ε) (P ε))
    (hα : ∀ᶠ ε in 𝓝[>] 0,
      0 < α ε ∧ α ε ≤ ε * √12 * (1 - Real.exp (-1 / (ε * √12))) ∧
        IsTopQuantileThreshold (fun ω ↦ G ε ω + ξ ε ω) (P ε) (α ε) (m ε)) :
    ((fun ε ↦ condExpAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (m ε) - (1 - ε * √12))
        =O[𝓝[>] 0] (fun ε ↦ ε ^ 2)) ∧
      Tendsto (fun ε ↦ condExpAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (m ε))
        (𝓝[>] 0) (𝓝 1) := by
  have hbound : ∀ᶠ ε in 𝓝[>] 0,
      0 ≤ condExpAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (m ε) - (1 - √12 * ε) ∧
        condExpAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (m ε) - (1 - √12 * ε) ≤
          24 * ε ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, hG, hξ, hIndep, hα] with
      ε (hε : 0 < ε) hGε hξε hIndepε ⟨hα_pos, hα_le, hαε⟩
    set r : ℝ := 1 / (ε * √12)
    have hr_pos : 0 < r := by positivity
    have hm : 1 ≤ m ε := one_le_threshold_of_le_eps_bound hε rfl hGε hξε hIndepε hα_le hαε
    have hexp_eq :=
      condExpAbove_uniformExp_of_one_le_eq_sub_add hr_pos hGε hξε hIndepε hα_pos hαε hm
    have hinv : 1 / r = ε * √12 := one_div_one_div (ε * √12)
    have hdiff : condExpAbove (G ε) (fun ω ↦ G ε ω + ξ ε ω) (P ε) (m ε) - (1 - √12 * ε) =
        1 / (Real.exp r - 1) := by
      rw [hexp_eq, hinv]
      ring
    obtain ⟨h0, hle⟩ := inv_exp_sub_one_le_two_div_sq hr_pos
    have hsq12 : √12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
    have h24 : 2 / r ^ 2 = 24 * ε ^ 2 := by
      dsimp only [r]
      rw [one_div, inv_pow, div_inv_eq_mul, mul_pow, hsq12]
      ring
    rw [hdiff]
    exact ⟨h0, hle.trans_eq h24⟩
  simpa only [mul_comm √12] using isBigO_sq_and_tendsto_of_bound √12 24 hbound

/-- **Asymptotic expansion of `𝔼_α[G]` as `ε → 0⁺`** on a shared probability space:
`𝔼_α[G] - (1 - ε * √12) = O(ε ^ 2)` and `𝔼_α[G] → 1` as `ε → 0⁺`. -/
theorem theorem_uniform_exp_asymptotic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G : Ω → ℝ} {ξ : ℝ → Ω → ℝ} {α m : ℝ → ℝ}
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : ∀ᶠ ε in 𝓝[>] 0,
      HasLaw (ξ ε) (ProbabilityTheory.expMeasure (1 / (ε * √12))) P)
    (hIndep : ∀ᶠ ε in 𝓝[>] 0, IndepFun G (ξ ε) P)
    (hα : ∀ᶠ ε in 𝓝[>] 0,
      0 < α ε ∧ α ε ≤ ε * √12 * (1 - Real.exp (-1 / (ε * √12))) ∧
        IsTopQuantileThreshold (fun ω ↦ G ω + ξ ε ω) P (α ε) (m ε)) :
    ((fun ε ↦ condExpAbove G (fun ω ↦ G ω + ξ ε ω) P (m ε) - (1 - ε * √12))
        =O[𝓝[>] 0] (fun ε ↦ ε ^ 2)) ∧
      Tendsto (fun ε ↦ condExpAbove G (fun ω ↦ G ω + ξ ε ω) P (m ε)) (𝓝[>] 0) (𝓝 1) :=
  theorem_uniform_exp_asymptotic_family (Ω := fun _ ↦ Ω) (P := fun _ ↦ P)
    (G := fun _ ↦ G) (.of_forall fun _ ↦ hG) hξ hIndep hα

/-- **Variance-calibrated uniform-exponential plateau**: when `r = √12 / ε` (`ε > 0`) so that
`noiseToSignalSq G ξ P = ε ^ 2`, for `0 < α ≤ (ε / √12) * (1 - exp (-√12 / ε))` we have
`ρ_α = 0` and `𝔼_α[G] = (1 / r) * ((r * exp r - exp r + 1) / (exp r - 1))`. -/
theorem theorem_uniform_exp_calibrated {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G ξ : Ω → ℝ} {ε r α m : ℝ} (hε : 0 < ε)
    (hr : r = √12 / ε)
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : HasLaw ξ (ProbabilityTheory.expMeasure r) P)
    (hIndep : IndepFun G ξ P) (hα_pos : 0 < α)
    (hα_le : α ≤ (ε / √12) * (1 - Real.exp (-√12 / ε)))
    (hα : IsTopQuantileThreshold (fun ω ↦ G ω + ξ ω) P α m) :
    noiseToSignalSq G ξ P = ε ^ 2 ∧
      condCorrAbove G (fun ω ↦ G ω + ξ ω) P m = 0 ∧
      condExpAbove G (fun ω ↦ G ω + ξ ω) P m =
        (1 / r) * ((r * Real.exp r - Real.exp r + 1) / (Real.exp r - 1)) := by
  have hr_pos : 0 < r := by rw [hr]; positivity
  have hm : 1 ≤ m := one_le_threshold_of_le_calibrated_bound hε hr hG hξ hIndep hα_le hα
  exact ⟨uniformExp_noiseToSignalSq_eq_sq hε hr hG hξ,
    condCorrAbove_uniformExp_eq_zero hr_pos hG hξ hIndep hα_pos hα hm,
    condExpAbove_uniformExp_of_one_le hr_pos hG hξ hIndep hα_pos hα hm⟩

/-- **Variance-calibrated asymptotic expansion of `𝔼_α[G]` as `ε → 0⁺`**: when
`ξ ε ~ Exp(√12 / ε)` so that `noiseToSignalSq G (ξ ε) P = ε ^ 2`, we have
`𝔼_α[G] - (1 - ε / √12) = O(ε ^ 2)` and `𝔼_α[G] → 1` as `ε → 0⁺`. -/
theorem theorem_uniform_exp_asymptotic_calibrated {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {G : Ω → ℝ} {ξ : ℝ → Ω → ℝ} {α m : ℝ → ℝ}
    (hG : HasLaw G (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξ : ∀ᶠ ε in 𝓝[>] 0,
      HasLaw (ξ ε) (ProbabilityTheory.expMeasure (√12 / ε)) P)
    (hIndep : ∀ᶠ ε in 𝓝[>] 0, IndepFun G (ξ ε) P)
    (hα : ∀ᶠ ε in 𝓝[>] 0,
      0 < α ε ∧ α ε ≤ (ε / √12) * (1 - Real.exp (-√12 / ε)) ∧
        IsTopQuantileThreshold (fun ω ↦ G ω + ξ ε ω) P (α ε) (m ε)) :
    ((fun ε ↦ condExpAbove G (fun ω ↦ G ω + ξ ε ω) P (m ε) - (1 - ε / √12))
        =O[𝓝[>] 0] (fun ε ↦ ε ^ 2)) ∧
      Tendsto (fun ε ↦ condExpAbove G (fun ω ↦ G ω + ξ ε ω) P (m ε)) (𝓝[>] 0) (𝓝 1) := by
  have hbound : ∀ᶠ ε in 𝓝[>] 0,
      0 ≤ condExpAbove G (fun ω ↦ G ω + ξ ε ω) P (m ε) - (1 - (√12)⁻¹ * ε) ∧
        condExpAbove G (fun ω ↦ G ω + ξ ε ω) P (m ε) - (1 - (√12)⁻¹ * ε) ≤
          (1 / 6) * ε ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, hξ, hIndep, hα] with
      ε (hε : 0 < ε) hξε hIndepε ⟨hα_pos, hα_le, hαε⟩
    set r : ℝ := √12 / ε
    have hr_pos : 0 < r := by positivity
    have hm : 1 ≤ m ε := one_le_threshold_of_le_calibrated_bound hε rfl hG hξε hIndepε hα_le hαε
    have hexp_eq :=
      condExpAbove_uniformExp_of_one_le_eq_sub_add hr_pos hG hξε hIndepε hα_pos hαε hm
    have hinv : 1 / r = ε / √12 := one_div_div √12 ε
    have hdiff : condExpAbove G (fun ω ↦ G ω + ξ ε ω) P (m ε) - (1 - (√12)⁻¹ * ε) =
        1 / (Real.exp r - 1) := by
      rw [hexp_eq, hinv]
      ring
    obtain ⟨h0, hle⟩ := inv_exp_sub_one_le_two_div_sq hr_pos
    have hsq12 : √12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
    have hεne : ε ≠ 0 := hε.ne'
    have h16 : 2 / r ^ 2 = (1 / 6) * ε ^ 2 := by
      dsimp only [r]
      rw [div_pow, hsq12]
      field_simp [hεne]
      ring
    rw [hdiff]
    exact ⟨h0, hle.trans_eq h16⟩
  simpa only [div_eq_inv_mul] using isBigO_sq_and_tendsto_of_bound (√12)⁻¹ (1 / 6) hbound

end MainTheorems

/-! ### 5. Canonical Product-Space Instantiation (Joint Non-Vacuity) -/

section CanonicalInstantiation

/-- **Canonical product-measure instantiation**: on `ℝ × ℝ` equipped with
`P = canonicalModelMeasure (uniformMeasure 0 1) (expMeasure r)` (`r = 1 / (ε * √12)`), for
every `ε > 0` and every `0 < α ≤ ε * √12 * (1 - exp (-1 / (ε * √12)))`, `P` is a probability
measure, `canonicalGoal` and `canonicalNoise` are independent with the prescribed uniform and
exponential laws, and there exists an explicit threshold `m ≥ 1` realizing the top-`α` quantile
and satisfying the plateau identities. -/
theorem canonical_uniformExp_instantiation {ε r α : ℝ} (hε : 0 < ε)
    (hr : r = 1 / (ε * √12)) (hα_pos : 0 < α)
    (hα_le : α ≤ ε * √12 * (1 - Real.exp (-1 / (ε * √12)))) :
    let P := canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1)
      (ProbabilityTheory.expMeasure r)
    IsProbabilityMeasure P ∧
      ∃ m : ℝ, 1 ≤ m ∧
        HasLaw canonicalGoal (TauCeti.Probability.uniformMeasure 0 1) P ∧
        HasLaw canonicalNoise (ProbabilityTheory.expMeasure r) P ∧
        IndepFun canonicalGoal canonicalNoise P ∧
        IsTopQuantileThreshold (fun ω ↦ canonicalGoal ω + canonicalNoise ω) P α m ∧
        condCorrAbove canonicalGoal (fun ω ↦ canonicalGoal ω + canonicalNoise ω) P m = 0 ∧
        condExpAbove canonicalGoal (fun ω ↦ canonicalGoal ω + canonicalNoise ω) P m =
          (1 / r) * ((r * Real.exp r - Real.exp r + 1) / (Real.exp r - 1)) := by
  intro P
  have hr_pos : 0 < r := by rw [hr]; positivity
  have hExpProb : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr_pos
  have hProb : IsProbabilityMeasure P := inferInstance
  have hG : HasLaw canonicalGoal (TauCeti.Probability.uniformMeasure 0 1) P :=
    hasLaw_canonicalGoal _ _
  have hξ : HasLaw canonicalNoise (ProbabilityTheory.expMeasure r) P :=
    hasLaw_canonicalNoise _ _
  have hIndep : IndepFun canonicalGoal canonicalNoise P :=
    indepFun_canonicalGoal_canonicalNoise _ _
  have hinv : 1 / r = ε * √12 := by rw [hr, one_div_one_div]
  have hneg : -r = -1 / (ε * √12) := by rw [hr]; ring
  have hα_le' : α ≤ (1 / r) * (1 - Real.exp (-r)) := by rwa [hinv, hneg]
  obtain ⟨m, hm, hα⟩ := exists_threshold_of_le_bound hr_pos hG hξ hIndep hα_pos hα_le'
  obtain ⟨hcorr, hexp⟩ := theorem_uniform_exp hε hr hG hξ hIndep hα_pos hα_le hα
  exact ⟨hProb, m, hm, hG, hξ, hIndep, hα, hcorr, hexp⟩

/-- **Canonical product-measure asymptotic witness**: on `ℝ × ℝ` equipped with
`P = canonicalModelMeasure (uniformMeasure 0 1) (expMeasure 1)`, the scaled discrepancy family
`ξ ε (g, x) = (ε * √12) * x`, threshold probability `α ε = ε * √12 * (1 - exp (-1 / (ε * √12)))`,
and threshold `m ε = 1` jointly inhabit all hypotheses of `theorem_uniform_exp_asymptotic`. -/
theorem canonical_uniformExp_asymptotic_witness :
    let P := canonicalModelMeasure (TauCeti.Probability.uniformMeasure 0 1)
      (ProbabilityTheory.expMeasure 1)
    let ξ : ℝ → ℝ × ℝ → ℝ := fun ε z ↦ (ε * √12) * canonicalNoise z
    let α : ℝ → ℝ := fun ε ↦ ε * √12 * (1 - Real.exp (-1 / (ε * √12)))
    let m : ℝ → ℝ := fun _ ↦ 1
    IsProbabilityMeasure P ∧
      HasLaw canonicalGoal (TauCeti.Probability.uniformMeasure 0 1) P ∧
      (∀ᶠ ε in 𝓝[>] 0, HasLaw (ξ ε) (ProbabilityTheory.expMeasure (1 / (ε * √12))) P) ∧
      (∀ᶠ ε in 𝓝[>] 0, IndepFun canonicalGoal (ξ ε) P) ∧
      (∀ᶠ ε in 𝓝[>] 0,
        0 < α ε ∧ α ε ≤ ε * √12 * (1 - Real.exp (-1 / (ε * √12))) ∧
          IsTopQuantileThreshold (fun ω ↦ canonicalGoal ω + ξ ε ω) P (α ε) (m ε)) := by
  intro P ξ α m
  have hExp1 : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hProb : IsProbabilityMeasure P := inferInstance
  have hG : HasLaw canonicalGoal (TauCeti.Probability.uniformMeasure 0 1) P :=
    hasLaw_canonicalGoal _ _
  have hNoise1 : HasLaw canonicalNoise (ProbabilityTheory.expMeasure 1) P :=
    hasLaw_canonicalNoise _ _
  have hIndep0 : IndepFun canonicalGoal canonicalNoise P :=
    indepFun_canonicalGoal_canonicalNoise _ _
  have hξ_ev : ∀ᶠ ε in 𝓝[>] 0,
      HasLaw (ξ ε) (ProbabilityTheory.expMeasure (1 / (ε * √12))) P := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hc : 0 < ε * √12 := by positivity
    have hmap : HasLaw ((fun x : ℝ ↦ (ε * √12) * x) ∘ canonicalNoise)
        ((ProbabilityTheory.expMeasure 1).map (fun x : ℝ ↦ (ε * √12) * x)) P :=
      (hasLaw_map (measurable_const_mul (ε * √12)).aemeasurable).comp hNoise1
    simpa only [Function.comp_def, TauCeti.Probability.expMeasure_map_const_mul hc] using hmap
  have hIndep_ev : ∀ᶠ ε in 𝓝[>] 0, IndepFun canonicalGoal (ξ ε) P := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    exact hIndep0.comp measurable_id (measurable_const_mul (ε * √12))
  have hα_ev : ∀ᶠ ε in 𝓝[>] 0,
      0 < α ε ∧ α ε ≤ ε * √12 * (1 - Real.exp (-1 / (ε * √12))) ∧
        IsTopQuantileThreshold (fun ω ↦ canonicalGoal ω + ξ ε ω) P (α ε) (m ε) := by
    filter_upwards [self_mem_nhdsWithin, hξ_ev, hIndep_ev] with
      ε (hε : 0 < ε) hξε hIndepε
    have hc : 0 < ε * √12 := by positivity
    have hr_pos : 0 < 1 / (ε * √12) := by positivity
    have hexp_lt : Real.exp (-1 / (ε * √12)) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by norm_num) hc
    have hα_pos : 0 < α ε := mul_pos hc (sub_pos.mpr hexp_lt)
    have hthresh : IsTopQuantileThreshold (fun ω ↦ canonicalGoal ω + ξ ε ω) P (α ε) (m ε) := by
      rw [isTopQuantileThreshold_iff]
      have hprob := uniformExp_tail_prob_at_one hr_pos hG hξε hIndepε
      have hinv : 1 / (1 / (ε * √12)) = ε * √12 := one_div_one_div _
      have hneg : -(1 / (ε * √12)) = -1 / (ε * √12) := by ring
      simpa only [m, α, hinv, hneg] using hprob
    exact ⟨hα_pos, le_rfl, hthresh⟩
  exact ⟨hProb, hG, hξ_ev, hIndep_ev, hα_ev⟩

end CanonicalInstantiation

end Papers.arxiv_2410_09638
