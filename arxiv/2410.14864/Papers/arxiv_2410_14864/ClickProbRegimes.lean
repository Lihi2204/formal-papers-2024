module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanlin Qu, Ravi Kant, Yan Chen, Brendan
   Kitts, San Gultekin, Aaron Flores, Jose Blanchet, "Double Distributionally Robust Bid Shading
   for First Price Auctions", arXiv:2410.14864 (v1), https://arxiv.org/abs/2410.14864. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14864.ComparativeStatics
public import TauCeti.Probability.Distributions.Affine

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Double Distributionally Robust Bid Shading: Click-Probability Regime Sharpness & Counterexamples

This module establishes concrete measure-theoretic sharpness and counterexample theorems on
genuine probability distributions (`Measure ℝ`) for Proposition 1 (`\label{prop}`, Section 2.2 and
Section 6 of `arXiv:2410.14864v1`), demonstrating the necessity of each of the three domain
conditions made explicit in `Papers.«arxiv-2410.14864».drbs_prop_large_and_small_pbar`:

1. **Positive support threshold (`cdfPosThreshold Qbar = 0` omitted)**:
   `Papers.«arxiv-2410.14864».shiftedSqExpMeasure` (with globally continuous density
   `Papers.«arxiv-2410.14864».shiftedSqExpPDF`) is the Borel probability law on $[1, \infty)$ with
   CDF $F(x) = (1 - e^{-(x - 1)})^2 \mathbf{1}_{1 < x}$, continuous density
   $f(x) = 2(1 - e^{-(x - 1)}) e^{-(x - 1)} \mathbf{1}_{1 < x}$, log-concave $F$, $F(0) = 0$, and
   `cdfPosThreshold shiftedSqExpMeasure = 1 > 0`. Theorem
   `Papers.«arxiv-2410.14864».prop1_small_pbar_counterexample_pos_threshold` verifies that at
   $(a, \bar{p}_0, \delta_V, \delta_X) = (3/2, 9/10, 1/50, 1/50)$ all standing assumptions of
   Theorem 1 hold at $\bar{p}_0$ (as well as $F(a) < 1 / 2$ and $\delta_X < -\log(1 - F(a))$),
   yet for every $\bar{p} \in (0, 2/3]$, the baseline surplus is maximized on $[0, \infty)$ at
   $b = 0$ (and is strictly negative for every $b > 1$) with
   `baselineOptimalBid shiftedSqExpMeasure shiftedSqExpPDF (a * pbar) = 0`, and for every
   $\bar{p} \in (0, 1 - e^{-1/50}]$, both `baselineOptimalBid` and `drbsOptimalBid` vanish and
   both policies attain their maximum expected surplus $0$ at $b = 0$ — refuting strict
   underbidding `∀ᶠ pbar in 𝓝[>] 0, drbsOptimalBid < baselineOptimalBid`.
2. **Large competitor radius at the $\bar{p} \to 1^-$ limit
   ($\delta_X < -\log(1 - F(a))$ omitted)**:
   `Papers.«arxiv-2410.14864».prop1_large_pbar_counterexample_large_deltaX` shows on the standard
   exponential law `expMeasure 1` with $(a, \delta_V, \delta_X) = (1/2, 1/20, 1)$ that all
   measure/density/log-concavity hypotheses, $\mathrm{cdfPosThreshold} = 0$, $F(a) < 1 / 2$, and
   $\delta_V < -\log(1 - \bar{p})$ near $\bar{p} = 1^-$ hold, while
   $\delta_X = 1 > 1 / 2 = -\log(1 - F(a))$; for every $\bar{p} \in (0, 1)$, the worst-case DRBS
   surplus is globally maximized on $[0, \infty)$ at $b = 0$ (identically $0$ on $[0, \bar{v}]$ and
   strictly negative on $(\bar{v}, \infty)$, with no root of $g(b) = \delta_X$ on $[0, \bar{v}]$),
   whereas the baseline policy bids strictly positively (`0 < baselineOptimalBid`).
3. **Median-valuation condition at the $\bar{p} \to 1^-$ limit ($F(a) < 1 / 2$ sharpness)**:
   `Papers.«arxiv-2410.14864».prop1_large_pbar_sharpness_cdf_ge_half` shows on `expMeasure 1` with
   $(a, \bar{p}_0, \delta_V, \delta_X) = (2, 1/5, 1/50, 1/50)$ that all standing hypotheses of
   Theorem 1 hold at $\bar{p}_0 = 1/5$ (including $F(\bar{v}(\bar{p}_0)) < 1 / 2$), yet
   $F(\bar{v}(\bar{p})) > 1 / 2$ for all $\bar{p}$ sufficiently close to $1^-$, demonstrating that
   the standing assumptions at a fixed ad opportunity $\bar{p}_0 \in (0, 1)$ do not entail
   $F(\bar{v}) < 1 / 2$ in the $\bar{p} \to 1^-$ limit invoked by Proposition 1's proof.

## Source correspondence

* Section 2.2 (`\label{prop}`, Proposition 1) and Section 6 (`Proof of Proposition 1`,
  `drbs_arxiv.tex:247–250, 499–512`) of Qu et al., *Double Distributionally Robust Bid Shading for
  First Price Auctions* (`arXiv:2410.14864v1`).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_14864

/-! ### Shifted exponential distribution with positive support threshold $c = 1$ -/

/-- Shifted exponential probability measure
$\bar{Q} = (\mathrm{expMeasure}\ 1).\mathrm{map}(y \mapsto 1 + 1 \cdot y)$ supported on
$[1, \infty)$. -/
@[expose] def shiftedExpMeasure : Measure ℝ :=
  (expMeasure 1).map fun y ↦ 1 + 1 * y

/-- Defining formula for `shiftedExpMeasure`. -/
theorem shiftedExpMeasure_def :
    shiftedExpMeasure = (expMeasure 1).map fun y ↦ 1 + 1 * y := rfl

/-- Density $f(x) = e^{-(x - 1)} \mathbf{1}_{1 < x}$ of `shiftedExpMeasure` on $\mathbb{R}$. -/
@[expose] def shiftedExpPDF (x : ℝ) : ℝ :=
  if 1 < x then Real.exp (-(x - 1)) else 0

/-- Defining formula for `shiftedExpPDF`. -/
theorem shiftedExpPDF_def (x : ℝ) :
    shiftedExpPDF x = if 1 < x then Real.exp (-(x - 1)) else 0 := rfl

/-- `shiftedExpMeasure` is a Borel probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureShiftedExpMeasure :
    IsProbabilityMeasure shiftedExpMeasure := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [shiftedExpMeasure_def, Measure.isProbabilityMeasure_map_iff (by fun_prop)]
  exact this

/-- Closed-form CDF of `shiftedExpMeasure`:
$F(x) = (1 - e^{-(x - 1)}) \mathbf{1}_{1 < x}$. -/
theorem cdf_shiftedExpMeasure_eq (x : ℝ) :
    cdf shiftedExpMeasure x = if 1 < x then 1 - Real.exp (-(x - 1)) else 0 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [shiftedExpMeasure_def, TauCeti.Probability.cdf_map_affine_of_pos zero_lt_one, div_one,
    cdf_expMeasure_eq' zero_lt_one]
  simp [sub_pos]

/-- Shift identity $\mathrm{cdf}\ \mathrm{shiftedExpMeasure}\ x =
\mathrm{cdf}\ (\mathrm{expMeasure}\ 1)\ (x - 1)$. -/
theorem cdf_shiftedExpMeasure_eq_sub_one (x : ℝ) :
    cdf shiftedExpMeasure x = cdf (expMeasure 1) (x - 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [shiftedExpMeasure_def, TauCeti.Probability.cdf_map_affine_of_pos zero_lt_one, div_one]

/-- `shiftedExpMeasure` has cumulative distribution $0$ at the origin. -/
theorem cdf_shiftedExpMeasure_zero : cdf shiftedExpMeasure 0 = 0 := by
  rw [cdf_shiftedExpMeasure_eq]
  norm_num

/-- Lebesgue density presentation `shiftedExpMeasure = volume.withDensity (ENNReal.ofReal ∘
shiftedExpPDF)`. -/
theorem shiftedExpMeasure_eq_withDensity :
    shiftedExpMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal (shiftedExpPDF x)) := by
  rw [shiftedExpMeasure_def, expMeasure_eq_withDensity_ite 1,
    TauCeti.Probability.map_affine_withDensity_volume _ one_ne_zero]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [TauCeti.Probability.affineDensity_apply]
  simp [shiftedExpPDF_def, sub_pos]

/-- Almost-everywhere measurability of `shiftedExpPDF`. -/
theorem aemeasurable_shiftedExpPDF : AEMeasurable shiftedExpPDF := by
  rw [funext shiftedExpPDF_def]
  exact (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).aemeasurable

/-- Log-concavity of the cumulative distribution function of `shiftedExpMeasure`. -/
theorem logConcave_cdf_shiftedExpMeasure :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf shiftedExpMeasure x)) := by
  have hlc := logConcave_cdf_expMeasure zero_lt_one
  rw [TauCeti.logConcave_def] at hlc ⊢
  intro x y a b ha hb hab
  simp only [cdf_shiftedExpMeasure_eq_sub_one]
  have hlin : a • x + b • y - 1 = a • (x - 1) + b • (y - 1) := by
    simp only [smul_eq_mul]
    linarith
  rw [hlin]
  exact @hlc (x - 1) (y - 1) a b ha hb hab

/-- The positivity threshold of `shiftedExpMeasure` is strictly positive and equal to $1$. -/
theorem cdfPosThreshold_shiftedExpMeasure : cdfPosThreshold shiftedExpMeasure = 1 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hpos : 0 < cdf shiftedExpMeasure (1 + ε) := by
      rw [cdf_shiftedExpMeasure_eq, ite_eq_left (by linarith)]
      have hexp : Real.exp (-(1 + ε - 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    exact csInf_le ⟨0, fun y hy ↦ by
      by_contra! hy0
      have h0 : cdf shiftedExpMeasure y = 0 := by
        rw [cdf_shiftedExpMeasure_eq, ite_eq_right (by linarith)]
      linarith [Set.mem_ofPred_eq.mp hy]⟩ (Set.mem_ofPred_eq.mpr hpos)
  · refine le_csInf ⟨2, by
      rw [Set.mem_ofPred_eq, cdf_shiftedExpMeasure_eq, ite_eq_left (by norm_num)]
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(2 - 1 : ℝ) < 0)]⟩ fun x hx ↦ ?_
    by_contra! hx1
    have h0 : cdf shiftedExpMeasure x = 0 := by
      rw [cdf_shiftedExpMeasure_eq, ite_eq_right (not_lt.mpr hx1.le)]
    linarith [Set.mem_ofPred_eq.mp hx]

/-! ### Smooth shifted-square exponential distribution with continuous density on $(0, \infty)$ -/

/-- Smooth shifted-square exponential density
$f(x) = 2(1 - e^{-(x - 1)}) e^{-(x - 1)} \mathbf{1}_{1 < x}$, which vanishes continuously across
$x = 1$ and is continuous on all of $\mathbb{R}$ (hence on $(0, \infty)$). -/
@[expose] def shiftedSqExpPDF (x : ℝ) : ℝ :=
  if 1 < x then 2 * (1 - Real.exp (-(x - 1))) * Real.exp (-(x - 1)) else 0

/-- Defining formula for `shiftedSqExpPDF`. -/
theorem shiftedSqExpPDF_def (x : ℝ) :
    shiftedSqExpPDF x =
      if 1 < x then 2 * (1 - Real.exp (-(x - 1))) * Real.exp (-(x - 1)) else 0 := rfl

/-- Shifted-square exponential measure
$\bar{Q} = \mathrm{volume.withDensity}(\mathrm{ofReal} \circ \mathrm{shiftedSqExpPDF})$ on
$\mathbb{R}$, whose CDF is $(1 - e^{-(x - 1)})^2 \mathbf{1}_{1 < x}$. -/
@[expose] def shiftedSqExpMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (shiftedSqExpPDF x))

/-- Defining formula for `shiftedSqExpMeasure`. -/
theorem shiftedSqExpMeasure_def :
    shiftedSqExpMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal (shiftedSqExpPDF x)) := rfl

/-- Nonnegativity of `shiftedSqExpPDF` on $\mathbb{R}$. -/
theorem shiftedSqExpPDF_nonneg (x : ℝ) : 0 ≤ shiftedSqExpPDF x := by
  rw [shiftedSqExpPDF_def]
  split_ifs with hx
  · have h1 : Real.exp (-(x - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr h1)) (Real.exp_pos _).le
  · exact le_rfl

/-- `shiftedSqExpPDF` is globally continuous on $\mathbb{R}$. -/
theorem continuous_shiftedSqExpPDF : Continuous shiftedSqExpPDF := by
  have heq : shiftedSqExpPDF = fun x ↦
      2 * (1 - Real.exp (-max (x - 1) 0)) * Real.exp (-max (x - 1) 0) := by
    funext x
    rw [shiftedSqExpPDF_def]
    rcases lt_or_ge 1 x with hx | hx
    · rw [ite_eq_left hx, max_eq_left (by linarith)]
    · rw [ite_eq_right (not_lt.mpr hx), max_eq_right (by linarith), neg_zero, Real.exp_zero,
        sub_self, mul_zero, zero_mul]
  rw [heq]
  fun_prop

/-- Continuity of `shiftedSqExpPDF` on $(0, \infty)$. -/
theorem continuousOn_shiftedSqExpPDF : ContinuousOn shiftedSqExpPDF (Set.Ioi 0) :=
  continuous_shiftedSqExpPDF.continuousOn

/-- Almost-everywhere measurability of `shiftedSqExpPDF`. -/
theorem aemeasurable_shiftedSqExpPDF : AEMeasurable shiftedSqExpPDF :=
  continuous_shiftedSqExpPDF.measurable.aemeasurable

private lemma hasDerivAt_shiftedSqAntideriv (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-(u - 1))) ^ 2)
      (2 * (1 - Real.exp (-(t - 1))) * Real.exp (-(t - 1))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(u - 1)) (-1) t :=
    ((hasDerivAt_id' t).sub_const 1).fun_neg
  have h2 : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-(u - 1))) (Real.exp (-(t - 1))) t := by
    simpa using (h1.exp.const_sub 1)
  have h3 := h2.pow 2
  refine h3.congr_deriv ?_
  ring

private lemma integral_Ioi_one_shiftedSqExpPDF :
    ∫ t in Set.Ioi (1 : ℝ), shiftedSqExpPDF t = 1 := by
  let g : ℝ → ℝ := fun t ↦ 2 * (1 - Real.exp (-(t - 1))) * Real.exp (-(t - 1))
  let G : ℝ → ℝ := fun u ↦ (1 - Real.exp (-(u - 1))) ^ 2
  have hEqOn : Set.EqOn shiftedSqExpPDF g (Set.Ioi 1) :=
    fun t (ht : 1 < t) ↦ by rw [shiftedSqExpPDF_def, ite_eq_left ht]
  rw [setIntegral_congr_fun measurableSet_Ioi hEqOn]
  have hnn : ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ g t := fun t (ht : 1 < t) ↦ by
    have h1 : Real.exp (-(t - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr h1)) (Real.exp_pos _).le
  have htend : Tendsto G atTop (𝓝 1) := by
    have hsub : Tendsto (fun u : ℝ ↦ -(u - 1)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    have hexp : Tendsto (fun u : ℝ ↦ 1 - Real.exp (-(u - 1))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hsub)
    simpa only [sub_zero, one_pow] using hexp.pow 2
  have heval := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 1)
    (fun t _ ↦ hasDerivAt_shiftedSqAntideriv t) hnn htend
  have hG1 : G 1 = 0 := by simp [G]
  linarith

private lemma integrable_shiftedSqExpPDF : Integrable shiftedSqExpPDF volume := by
  have hon_Ioi : IntegrableOn shiftedSqExpPDF (Set.Ioi 1) volume := by
    let g : ℝ → ℝ := fun t ↦ 2 * (1 - Real.exp (-(t - 1))) * Real.exp (-(t - 1))
    let G : ℝ → ℝ := fun u ↦ (1 - Real.exp (-(u - 1))) ^ 2
    have hEqOn : Set.EqOn g shiftedSqExpPDF (Set.Ioi 1) :=
      fun t (ht : 1 < t) ↦ by rw [shiftedSqExpPDF_def, ite_eq_left ht]
    have hnn : ∀ t ∈ Set.Ioi (1 : ℝ), 0 ≤ g t := fun t (ht : 1 < t) ↦ by
      have h1 : Real.exp (-(t - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr h1)) (Real.exp_pos _).le
    have htend : Tendsto G atTop (𝓝 1) := by
      have hsub : Tendsto (fun u : ℝ ↦ -(u - 1)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
      have hexp : Tendsto (fun u : ℝ ↦ 1 - Real.exp (-(u - 1))) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hsub)
      simpa only [sub_zero, one_pow] using hexp.pow 2
    exact (integrableOn_Ioi_deriv_of_nonneg' (a := 1)
      (fun t _ ↦ hasDerivAt_shiftedSqAntideriv t) hnn htend).congr_fun hEqOn measurableSet_Ioi
  have hon_Iic : IntegrableOn shiftedSqExpPDF (Set.Iic 1) volume := by
    refine (integrableOn_zero (s := Set.Iic (1 : ℝ)) (μ := volume)).congr_fun ?_ measurableSet_Iic
    intro t (ht : t ≤ 1)
    dsimp only
    rw [shiftedSqExpPDF_def, ite_eq_right (not_lt.mpr ht)]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (1 : ℝ))]
  exact hon_Iic.union hon_Ioi

/-- `shiftedSqExpMeasure` is a Borel probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureShiftedSqExpMeasure :
    IsProbabilityMeasure shiftedSqExpMeasure := by
  constructor
  rw [shiftedSqExpMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_shiftedSqExpPDF
      (ae_of_all _ shiftedSqExpPDF_nonneg)]
  have hsplit : ∫ t, shiftedSqExpPDF t =
      (∫ t in Set.Iic (1 : ℝ), shiftedSqExpPDF t) +
        ∫ t in Set.Ioi (1 : ℝ), shiftedSqExpPDF t := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      integrable_shiftedSqExpPDF.integrableOn integrable_shiftedSqExpPDF.integrableOn,
      Set.Iic_union_Ioi, Measure.restrict_univ]
  have hzero : ∫ t in Set.Iic (1 : ℝ), shiftedSqExpPDF t = 0 := by
    have hEq : Set.EqOn shiftedSqExpPDF (fun _ ↦ 0) (Set.Iic 1) := fun t (ht : t ≤ 1) ↦ by
      rw [shiftedSqExpPDF_def, ite_eq_right (not_lt.mpr ht)]
    rw [setIntegral_congr_fun measurableSet_Iic hEq, integral_zero]
  rw [hsplit, hzero, zero_add, integral_Ioi_one_shiftedSqExpPDF, ENNReal.ofReal_one]

/-- Closed-form CDF of `shiftedSqExpMeasure`:
$F(x) = (\mathrm{cdf}\ \mathrm{shiftedExpMeasure}\ x)^2 = (1 - e^{-(x - 1)})^2 \mathbf{1}_{1 < x}$.
-/
theorem cdf_shiftedSqExpMeasure_eq (x : ℝ) :
    cdf shiftedSqExpMeasure x = (cdf shiftedExpMeasure x) ^ 2 := by
  rw [cdf_eq_real, shiftedSqExpMeasure_def,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ shiftedSqExpPDF_nonneg) measurableSet_Iic
      aemeasurable_shiftedSqExpPDF.restrict]
  rcases le_or_gt x 1 with hx | hx
  · have hEq : Set.EqOn shiftedSqExpPDF (fun _ ↦ 0) (Set.Iic x) := fun t (ht : t ≤ x) ↦ by
      rw [shiftedSqExpPDF_def, ite_eq_right (not_lt.mpr (ht.trans hx))]
    rw [setIntegral_congr_fun measurableSet_Iic hEq, integral_zero,
      cdf_shiftedExpMeasure_eq, ite_eq_right (not_lt.mpr hx), zero_pow two_ne_zero]
  · have hunion : Set.Iic x = Set.Iic 1 ∪ Set.Ioc 1 x := (Set.Iic_union_Ioc_eq_Iic hx.le).symm
    have hdisj : Disjoint (Set.Iic (1 : ℝ)) (Set.Ioc 1 x) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ ht2.1.not_ge ht1
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      integrable_shiftedSqExpPDF.integrableOn integrable_shiftedSqExpPDF.integrableOn]
    have hzero : ∫ t in Set.Iic (1 : ℝ), shiftedSqExpPDF t = 0 := by
      have hEq : Set.EqOn shiftedSqExpPDF (fun _ ↦ 0) (Set.Iic 1) := fun t (ht : t ≤ 1) ↦ by
        rw [shiftedSqExpPDF_def, ite_eq_right (not_lt.mpr ht)]
      rw [setIntegral_congr_fun measurableSet_Iic hEq, integral_zero]
    rw [hzero, zero_add, ← intervalIntegral.integral_of_le hx.le]
    let g : ℝ → ℝ := fun t ↦ 2 * (1 - Real.exp (-(t - 1))) * Real.exp (-(t - 1))
    have hcongr : ∫ t in (1 : ℝ)..x, shiftedSqExpPDF t = ∫ t in (1 : ℝ)..x, g t := by
      rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [shiftedSqExpPDF_def, ite_eq_left ht.1]
    have hftc : ∫ t in (1 : ℝ)..x, g t = (1 - Real.exp (-(x - 1))) ^ 2 -
        (1 - Real.exp (-((1 : ℝ) - 1))) ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_shiftedSqAntideriv t)
        ((by fun_prop : Continuous g).intervalIntegrable 1 x)
    rw [hcongr, hftc, cdf_shiftedExpMeasure_eq, ite_eq_left hx]
    simp

/-- `shiftedSqExpMeasure` assigns mass $0$ to $(-\infty, 0]$. -/
theorem cdf_shiftedSqExpMeasure_zero : cdf shiftedSqExpMeasure 0 = 0 := by
  rw [cdf_shiftedSqExpMeasure_eq, cdf_shiftedExpMeasure_zero, zero_pow two_ne_zero]

/-- Log-concavity of the cumulative distribution function of `shiftedSqExpMeasure`. -/
theorem logConcave_cdf_shiftedSqExpMeasure :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf shiftedSqExpMeasure x)) := by
  have hlc := logConcave_cdf_shiftedExpMeasure
  rw [TauCeti.logConcave_def] at hlc ⊢
  intro x y a b ha hb hab
  simp only [cdf_shiftedSqExpMeasure_eq]
  have hstep := @hlc x y a b ha hb hab
  have hpow := ENNReal.rpow_le_rpow hstep (zero_le_two : (0 : ℝ) ≤ 2)
  have hfx := cdf_nonneg shiftedExpMeasure x
  have hfy := cdf_nonneg shiftedExpMeasure y
  have hfxy := cdf_nonneg shiftedExpMeasure (a • x + b • y)
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_comm a 2, mul_comm b 2, ENNReal.rpow_mul, ENNReal.rpow_mul,
    ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow hfx, ← ENNReal.ofReal_pow hfy, ← ENNReal.ofReal_pow hfxy] at hpow
  exact hpow

/-- The positivity threshold of `shiftedSqExpMeasure` equals $1 > 0$. -/
theorem cdfPosThreshold_shiftedSqExpMeasure : cdfPosThreshold shiftedSqExpMeasure = 1 := by
  rw [cdfPosThreshold_def, ← cdfPosThreshold_shiftedExpMeasure, cdfPosThreshold_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, cdf_shiftedSqExpMeasure_eq]
  exact ⟨fun h ↦ by
    have hnn := cdf_nonneg shiftedExpMeasure x
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, zero_pow two_ne_zero] at h
      exact absurd h (lt_irrefl 0)
    · exact hpos, fun h ↦ pow_pos h 2⟩

/-! ### Proposition 1 counterexamples and sharpness theorems -/

/-- **Counterexample to unguarded small-$\bar{p}$ strict underbidding when
`cdfPosThreshold Qbar > 0`**: on the smooth log-concave distribution `shiftedSqExpMeasure` with
continuous density `shiftedSqExpPDF` and support threshold $c = 1 > 0$, at parameters
$(a, \bar{p}_0, \delta_V, \delta_X) = (3/2, 9/10, 1/50, 1/50)$:
1. All standing assumptions of Theorem 1 hold at $\bar{p}_0 = 9/10$ (including
   $0 < \delta_V < -\log(1 - \bar{p}_0)$, $0 < \delta_X < -\log(1 - F(\bar{v}(\bar{p}_0)))$, and
   $F(\bar{v}(\bar{p}_0)) < 1 / 2$), and the $\bar{p} \to 1^-$ limit assumptions $F(a) < 1 / 2$ and
   $\delta_X < -\log(1 - F(a))$ also hold.
2. Yet for every click probability $\bar{p} \in (0, 2/3]$, the baseline surplus is maximized on
   $[0, \infty)$ at $b = 0$ (and is strictly negative for every $b > 1$) with
   `baselineOptimalBid shiftedSqExpMeasure shiftedSqExpPDF (a * pbar) = 0`, and for every
   $\bar{p} \in (0, 1 - e^{-1/50}]$, both `baselineOptimalBid` and `drbsOptimalBid` vanish and
   $b = 0$ maximizes both baseline and DRBS worst-case surplus on $[0, \infty)$.
3. Consequently, `¬ (∀ᶠ pbar in 𝓝[>] 0, drbsOptimalBid < baselineOptimalBid)`. -/
theorem prop1_small_pbar_counterexample_pos_threshold :
    let Qbar : Measure ℝ := shiftedSqExpMeasure
    let f : ℝ → ℝ := shiftedSqExpPDF
    let a : ℝ := 3 / 2
    let pbar₀ : ℝ := 9 / 10
    let deltaV : ℝ := 1 / 50
    let deltaX : ℝ := 1 / 50
    IsProbabilityMeasure Qbar ∧ Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      AEMeasurable f ∧ ContinuousOn f (Set.Ioi 0) ∧
      TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)) ∧
      cdf Qbar 0 = 0 ∧ cdfPosThreshold Qbar = 1 ∧
      0 < a ∧ 0 < pbar₀ ∧ pbar₀ < 1 ∧
      0 < deltaV ∧ deltaV < -Real.log (1 - pbar₀) ∧
      0 < deltaX ∧ deltaX < -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar₀ deltaV)) ∧
      cdf Qbar (drbsWorstCaseValue a pbar₀ deltaV) < 1 / 2 ∧
      cdf Qbar a < 1 / 2 ∧
      deltaX < -Real.log (1 - cdf Qbar a) ∧
      (∀ pbar ∈ Set.Ioc (0 : ℝ) (2 / 3),
        IsMaxOn (baselineSurplus Qbar (a * pbar)) (Set.Ici 0) 0 ∧
          (∀ b : ℝ, 1 < b → baselineSurplus Qbar (a * pbar) b < 0) ∧
          baselineOptimalBid Qbar f (a * pbar) = 0) ∧
      (∀ pbar ∈ Set.Ioc (0 : ℝ) (1 - Real.exp (-deltaV)),
        IsMaxOn (drbsWorstCaseSurplus Qbar a pbar deltaV deltaX) (Set.Ici 0) 0 ∧
          drbsOptimalBid Qbar f a pbar deltaV deltaX = 0 ∧
          baselineOptimalBid Qbar f (a * pbar) = 0) ∧
      ¬ (∀ᶠ pbar in 𝓝[>] (0 : ℝ),
        drbsOptimalBid Qbar f a pbar deltaV deltaX < baselineOptimalBid Qbar f (a * pbar)) := by
  dsimp only
  have hprob : IsProbabilityMeasure shiftedSqExpMeasure := inferInstance
  have hQbar := shiftedSqExpMeasure_def
  have hf_meas := aemeasurable_shiftedSqExpPDF
  have hf_cont := continuousOn_shiftedSqExpPDF
  have hF_lc := logConcave_cdf_shiftedSqExpMeasure
  have hF0 := cdf_shiftedSqExpMeasure_zero
  have hc1 := cdfPosThreshold_shiftedSqExpMeasure
  have ha : (0 : ℝ) < 3 / 2 := by norm_num
  have hp0 : (0 : ℝ) < 9 / 10 := by norm_num
  have hp1 : (9 / 10 : ℝ) < 1 := by norm_num
  have hδV0 : (0 : ℝ) < 1 / 50 := by norm_num
  have hδX0 : (0 : ℝ) < 1 / 50 := by norm_num
  have hδV_lt : (1 / 50 : ℝ) < -Real.log (1 - 9 / 10) := by
    have h1 : 1 - (10 : ℝ)⁻¹ ≤ Real.log 10 := Real.one_sub_inv_le_log_of_pos (by norm_num)
    have h2 : -Real.log (1 - 9 / 10 : ℝ) = Real.log 10 := by
      rw [show (1 - 9 / 10 : ℝ) = 10⁻¹ by norm_num, Real.log_inv, neg_neg]
    linarith
  have hrate_gt : (1 / 50 : ℝ) < valueKLRate (9 / 10) (4 / 5) := by
    have hcalc : valueKLRate (9 / 10) (4 / 5) = (1 / 5 : ℝ) * Real.log (8192 / 6561) := by
      rw [valueKLRate_def, show ((4 / 5 : ℝ) / (9 / 10)) = 8 / 9 by norm_num,
        show ((1 - (4 / 5 : ℝ)) / (1 - 9 / 10)) = 2 by norm_num]
      have hpow : 4 * Real.log (8 / 9) = Real.log ((8 / 9) ^ 4) := by simp [Real.log_pow]
      have hmul := (Real.log_mul (by norm_num : (8 / 9 : ℝ) ^ 4 ≠ 0)
        (by norm_num : (2 : ℝ) ≠ 0)).symm
      calc (4 / 5 : ℝ) * Real.log (8 / 9) + (1 - 4 / 5) * Real.log 2
          = (1 / 5 : ℝ) * (4 * Real.log (8 / 9) + Real.log 2) := by ring
        _ = (1 / 5 : ℝ) * Real.log (8192 / 6561) := by
          rw [hpow, hmul, show (8 / 9 : ℝ) ^ 4 * 2 = 8192 / 6561 by norm_num]
    have hlb := Real.one_sub_inv_le_log_of_pos (x := (8192 / 6561 : ℝ)) (by norm_num)
    linarith
  have hprob_gt : (4 / 5 : ℝ) < drbsWorstCaseClickProb (9 / 10) (1 / 50) := by
    rw [← valueKLRate_drbsWorstCaseClickProb_eq hp0 hp1 hδV0.le hδV_lt] at hrate_gt
    by_contra! hle
    have hle_r := (strictAntiOn_valueKLRate hp0 hp1).antitoneOn
      ⟨drbsWorstCaseClickProb_nonneg _ _, drbsWorstCaseClickProb_le_self hp0.le hp1.le⟩
      ⟨by norm_num, by norm_num⟩ hle
    linarith
  set vbar₀ := drbsWorstCaseValue (3 / 2) (9 / 10) (1 / 50)
  have hvbar₀_gt : (6 / 5 : ℝ) < vbar₀ := by
    rw [show vbar₀ = (3 / 2 : ℝ) * drbsWorstCaseClickProb (9 / 10) (1 / 50) from rfl]
    linarith
  have hvbar₀_le : vbar₀ ≤ 3 / 2 := by
    have hle := drbsWorstCaseValue_le_self (deltaV := 1 / 50) ha.le hp0.le hp1.le
    linarith
  have hFa_half : cdf shiftedSqExpMeasure (3 / 2) < 1 / 2 := by
    rw [cdf_shiftedSqExpMeasure_eq, cdf_shiftedExpMeasure_eq, ite_eq_left (by norm_num),
      show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]
    have hexp_lb : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp_lt1 : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    nlinarith
  have hFv₀_half : cdf shiftedSqExpMeasure vbar₀ < 1 / 2 :=
    (monotone_cdf shiftedSqExpMeasure hvbar₀_le).trans_lt hFa_half
  have hδX_lt_v₀ : (1 / 50 : ℝ) < -Real.log (1 - cdf shiftedSqExpMeasure vbar₀) := by
    have h65_le : cdf shiftedSqExpMeasure (6 / 5) ≤ cdf shiftedSqExpMeasure vbar₀ :=
      monotone_cdf shiftedSqExpMeasure hvbar₀_gt.le
    have h65_gt : (1 / 40 : ℝ) < cdf shiftedSqExpMeasure (6 / 5) := by
      rw [cdf_shiftedSqExpMeasure_eq, cdf_shiftedExpMeasure_eq, ite_eq_left (by norm_num),
        show (6 / 5 - 1 : ℝ) = 1 / 5 by norm_num]
      have hexp_ub : Real.exp (-(1 / 5 : ℝ)) ≤ 5 / 6 := by
        have h1 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
        have h2 : Real.exp (-(1 / 5 : ℝ)) * Real.exp (1 / 5) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith [Real.exp_pos (-(1 / 5 : ℝ))]
      have hexp_lt1 : Real.exp (-(1 / 5 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith
    have hFv₀_gt : (1 / 40 : ℝ) < cdf shiftedSqExpMeasure vbar₀ := h65_gt.trans_le h65_le
    have h1F_pos : 0 < 1 - cdf shiftedSqExpMeasure vbar₀ := by linarith
    have hlog_ub : Real.log (1 - cdf shiftedSqExpMeasure vbar₀) ≤
        (1 - cdf shiftedSqExpMeasure vbar₀) - 1 := Real.log_le_sub_one_of_pos h1F_pos
    linarith
  have hδX_lt_a : (1 / 50 : ℝ) < -Real.log (1 - cdf shiftedSqExpMeasure (3 / 2)) := by
    have h1F_pos : 0 < 1 - cdf shiftedSqExpMeasure (3 / 2) := by linarith
    have h1F_le : 1 - cdf shiftedSqExpMeasure (3 / 2) ≤ 1 - cdf shiftedSqExpMeasure vbar₀ :=
      sub_le_sub_left (monotone_cdf shiftedSqExpMeasure hvbar₀_le) 1
    exact hδX_lt_v₀.trans_le (neg_le_neg (Real.log_le_log h1F_pos h1F_le))
  have hsmall_base : ∀ pbar ∈ Set.Ioc (0 : ℝ) (2 / 3),
      IsMaxOn (baselineSurplus shiftedSqExpMeasure ((3 / 2) * pbar)) (Set.Ici 0) 0 ∧
        (∀ b : ℝ, 1 < b → baselineSurplus shiftedSqExpMeasure ((3 / 2) * pbar) b < 0) ∧
        baselineOptimalBid shiftedSqExpMeasure shiftedSqExpPDF ((3 / 2) * pbar) = 0 := by
    intro pbar ⟨_, hp_le⟩
    have hap_le1 : (3 / 2 : ℝ) * pbar ≤ 1 := by linarith
    have hsurp0 : baselineSurplus shiftedSqExpMeasure ((3 / 2) * pbar) 0 = 0 := by
      rw [baselineSurplus_def, hF0, mul_zero]
    have hmax0 : IsMaxOn (baselineSurplus shiftedSqExpMeasure ((3 / 2) * pbar)) (Set.Ici 0) 0 := by
      intro b _
      change baselineSurplus shiftedSqExpMeasure ((3 / 2) * pbar) b ≤
        baselineSurplus shiftedSqExpMeasure ((3 / 2) * pbar) 0
      rw [hsurp0, baselineSurplus_def]
      rcases le_or_gt b 1 with hb1 | hb1
      · rw [cdf_shiftedSqExpMeasure_eq, cdf_shiftedExpMeasure_eq, ite_eq_right (not_lt.mpr hb1),
          zero_pow two_ne_zero, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (cdf_nonneg _ b)
    have hneg_gt1 : ∀ b : ℝ, 1 < b →
        baselineSurplus shiftedSqExpMeasure ((3 / 2) * pbar) b < 0 := by
      intro b hb1
      rw [baselineSurplus_def]
      have hFb_pos : 0 < cdf shiftedSqExpMeasure b :=
        cdf_pos_of_gt_cdfPosThreshold (hc1.symm ▸ hb1)
      exact mul_neg_of_neg_of_pos (by linarith) hFb_pos
    have hbase0 : baselineOptimalBid shiftedSqExpMeasure shiftedSqExpPDF ((3 / 2) * pbar) = 0 :=
      baselineOptimalBid_of_le (hc1.symm ▸ hap_le1)
    exact ⟨hmax0, hneg_gt1, hbase0⟩
  have hthr_le : 1 - Real.exp (-(1 / 50 : ℝ)) ≤ 2 / 3 := by
    linarith [Real.add_one_le_exp (-(1 / 50 : ℝ))]
  have hsmall_both : ∀ pbar ∈ Set.Ioc (0 : ℝ) (1 - Real.exp (-(1 / 50 : ℝ))),
      IsMaxOn (drbsWorstCaseSurplus shiftedSqExpMeasure (3 / 2) pbar (1 / 50) (1 / 50))
        (Set.Ici 0) 0 ∧
        drbsOptimalBid shiftedSqExpMeasure shiftedSqExpPDF (3 / 2) pbar (1 / 50) (1 / 50) = 0 ∧
        baselineOptimalBid shiftedSqExpMeasure shiftedSqExpPDF ((3 / 2) * pbar) = 0 := by
    intro pbar ⟨hp_pos, hp_le⟩
    have hp_lt1 : pbar < 1 := hp_le.trans_lt (sub_lt_self 1 (Real.exp_pos _))
    have hlog : -Real.log (1 - pbar) ≤ 1 / 50 := by
      have hexp : Real.exp (-(1 / 50 : ℝ)) ≤ 1 - pbar := by linarith
      have h := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at h
      linarith
    have hv0 : drbsWorstCaseValue (3 / 2) pbar (1 / 50) = 0 :=
      drbsWorstCaseValue_eq_zero_of_le hp_pos.le hp_lt1 hlog
    have hmax_drbs : IsMaxOn
        (drbsWorstCaseSurplus shiftedSqExpMeasure (3 / 2) pbar (1 / 50) (1 / 50))
        (Set.Ici 0) 0 := by
      have hsurp0 :
          drbsWorstCaseSurplus shiftedSqExpMeasure (3 / 2) pbar (1 / 50) (1 / 50) 0 = 0 := by
        rw [drbsWorstCaseSurplus_eq_of_le_vbar ha hp_pos hp_lt1 hδV0.le hδX0.le (by rw [hv0]),
          hF0, InformationTheory.binaryKLMin_eq_zero_of_le_zero le_rfl, mul_zero]
      intro b (hb : 0 ≤ b)
      change drbsWorstCaseSurplus shiftedSqExpMeasure (3 / 2) pbar (1 / 50) (1 / 50) b ≤
        drbsWorstCaseSurplus shiftedSqExpMeasure (3 / 2) pbar (1 / 50) (1 / 50) 0
      rw [hsurp0]
      exact drbsWorstCaseSurplus_nonpos_of_vbar_le ha hp_pos hp_lt1 hδV0.le hb
        (by rw [hv0]; exact hb)
    exact ⟨hmax_drbs,
      drbsOptimalBid_eq_zero_of_le_one_sub_exp hF0 (3 / 2) hp_pos.le hp_le (1 / 50),
      (hsmall_base pbar ⟨hp_pos, hp_le.trans hthr_le⟩).2.2⟩
  have hnot_ev : ¬ (∀ᶠ pbar in 𝓝[>] (0 : ℝ),
      drbsOptimalBid shiftedSqExpMeasure shiftedSqExpPDF (3 / 2) pbar (1 / 50) (1 / 50) <
        baselineOptimalBid shiftedSqExpMeasure shiftedSqExpPDF ((3 / 2) * pbar)) := by
    intro hev
    have hthr_pos : 0 < 1 - Real.exp (-(1 / 50 : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    obtain ⟨pbar, hlt, hp_ioo⟩ := (hev.and (Ioo_mem_nhdsGT hthr_pos)).exists
    obtain ⟨_, hdrbs0, hbase0⟩ := hsmall_both pbar ⟨hp_ioo.1, hp_ioo.2.le⟩
    rw [hdrbs0, hbase0] at hlt
    exact lt_irrefl 0 hlt
  exact ⟨hprob, hQbar, hf_meas, hf_cont, hF_lc, hF0, hc1, ha, hp0, hp1, hδV0, hδV_lt,
    hδX0, hδX_lt_v₀, hFv₀_half, hFa_half, hδX_lt_a, hsmall_base, hsmall_both, hnot_ev⟩

private lemma expMeasure_one_regularity :
    let Qbar : Measure ℝ := expMeasure 1
    let f : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
    IsProbabilityMeasure Qbar ∧ Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      AEMeasurable f ∧ ContinuousOn f (Set.Ioi 0) ∧
      TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)) ∧
      cdf Qbar 0 = 0 ∧ cdfPosThreshold Qbar = 0 := by
  dsimp only
  refine ⟨isProbabilityMeasure_expMeasure zero_lt_one, ?_,
    (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).aemeasurable, ?_,
    logConcave_cdf_expMeasure zero_lt_one, cdf_expMeasure_zero zero_lt_one,
    cdfPosThreshold_expMeasure zero_lt_one⟩
  · simpa using expMeasure_eq_withDensity_ite 1
  · simpa using continuousOn_exponentialPDFReal 1

/-- **Counterexample to unguarded large-$\bar{p}$ overbidding when
$\delta_X < -\log(1 - F(a))$ is omitted**: on the standard exponential law `expMeasure 1` with
density $f(x) = e^{-x}\mathbf{1}_{0 < x}$ and parameters $(a, \delta_V, \delta_X) =
(1/2, 1/20, 1)$, all measure, density, log-concavity, zero-threshold (`cdfPosThreshold = 0`),
median (`F(a) < 1 / 2`), and $\bar{p} \to 1^-$ valuation-radius hypotheses hold, while
$\delta_X = 1 > 1 / 2 = -\log(1 - F(a))$. Consequently, for every click probability
$\bar{p} \in (0, 1)$:
1. The worst-case DRBS expected surplus is identically $0$ on $[0, \bar{v}]$ and strictly negative
   on $(\bar{v}, \infty)$, so $b = 0$ is a global maximizer on $[0, \infty)$ (with no root of
   $g(b) = \delta_X$ on $[0, \bar{v}]$).
2. Meanwhile, the non-robust baseline policy bids strictly positively
   (`0 < baselineOptimalBid (expMeasure 1) f (a * pbar)`). -/
theorem prop1_large_pbar_counterexample_large_deltaX :
    let Qbar : Measure ℝ := expMeasure 1
    let f : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
    let a : ℝ := 1 / 2
    let deltaV : ℝ := 1 / 20
    let deltaX : ℝ := 1
    IsProbabilityMeasure Qbar ∧ Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      AEMeasurable f ∧ ContinuousOn f (Set.Ioi 0) ∧
      TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)) ∧
      cdf Qbar 0 = 0 ∧ cdfPosThreshold Qbar = 0 ∧
      cdf Qbar a < 1 / 2 ∧ -Real.log (1 - cdf Qbar a) < deltaX ∧
      (∀ᶠ pbar in 𝓝[<] (1 : ℝ), deltaV < -Real.log (1 - pbar)) ∧
      ∀ pbar ∈ Set.Ioo (0 : ℝ) 1,
        (∀ b ∈ Set.Icc (0 : ℝ) (drbsWorstCaseValue a pbar deltaV),
          drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b = 0) ∧
        (∀ b : ℝ, drbsWorstCaseValue a pbar deltaV < b →
          drbsWorstCaseSurplus Qbar a pbar deltaV deltaX b < 0) ∧
        IsMaxOn (drbsWorstCaseSurplus Qbar a pbar deltaV deltaX) (Set.Ici 0) 0 ∧
        (∀ b ∈ Set.Icc (0 : ℝ) (drbsWorstCaseValue a pbar deltaV),
          drbsCharG Qbar f (drbsWorstCaseValue a pbar deltaV) b ≠ deltaX) ∧
        0 < baselineOptimalBid Qbar f (a * pbar) := by
  dsimp only
  obtain ⟨hprob, hQbar, hf_meas, hf_cont, hF_lc, hF0, hc0⟩ := expMeasure_one_regularity
  set Qbar : Measure ℝ := expMeasure 1
  set f : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hδV0 : (0 : ℝ) < 1 / 20 := by norm_num
  have hδX0 : (0 : ℝ) < 1 := zero_lt_one
  have hFa_eq : cdf Qbar (1 / 2) = 1 - Real.exp (-(1 / 2 : ℝ)) := by
    rw [cdf_expMeasure_eq' zero_lt_one, ite_eq_left ha, neg_one_mul]
  have hFa_half : cdf Qbar (1 / 2) < 1 / 2 := by
    rw [hFa_eq]
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]
        norm_num
      have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hmul : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
  have hneg_log_lt : -Real.log (1 - cdf Qbar (1 / 2)) < 1 := by
    rw [hFa_eq, sub_sub_cancel, Real.log_exp, neg_neg]
    norm_num
  have hev_δV : ∀ᶠ pbar in 𝓝[<] (1 : ℝ), (1 / 20 : ℝ) < -Real.log (1 - pbar) := by
    have hthr : 1 - Real.exp (-(1 / 20 : ℝ)) < 1 := sub_lt_self 1 (Real.exp_pos _)
    filter_upwards [Ioo_mem_nhdsLT hthr] with pbar hp
    have hlog : Real.log (1 - pbar) < -(1 / 20 : ℝ) := by
      rw [← Real.log_exp (-(1 / 20 : ℝ))]
      exact Real.log_lt_log (sub_pos.mpr hp.2) (by linarith [hp.1])
    linarith
  refine ⟨hprob, hQbar, hf_meas, hf_cont, hF_lc, hF0, hc0, hFa_half, hneg_log_lt, hev_δV, ?_⟩
  intro pbar ⟨hp0, hp1⟩
  set vbar := drbsWorstCaseValue (1 / 2) pbar (1 / 20)
  have hv_nn : 0 ≤ vbar := drbsWorstCaseValue_nonneg ha.le pbar (1 / 20)
  have hv_le_a : vbar ≤ 1 / 2 := by
    have h1 := drbsWorstCaseValue_le_self (deltaV := 1 / 20) ha.le hp0.le hp1.le
    linarith
  have hzero_on : ∀ b ∈ Set.Icc (0 : ℝ) vbar,
      drbsWorstCaseSurplus Qbar (1 / 2) pbar (1 / 20) 1 b = 0 := by
    intro b ⟨_, hbv⟩
    rw [drbsWorstCaseSurplus_eq_of_le_vbar ha hp0 hp1 hδV0.le hδX0.le hbv]
    have hb_le_a : b ≤ 1 / 2 := hbv.trans hv_le_a
    have hFb_lt1 : cdf Qbar b < 1 :=
      (monotone_cdf Qbar hb_le_a).trans_lt (hFa_half.trans (by norm_num))
    have hlog_le : -Real.log (1 - cdf Qbar b) ≤ 1 := by
      have h1F_pos : 0 < 1 - cdf Qbar (1 / 2) := by linarith
      have h1F_le : 1 - cdf Qbar (1 / 2) ≤ 1 - cdf Qbar b :=
        sub_le_sub_left (monotone_cdf Qbar hb_le_a) 1
      have hlog : Real.log (1 - cdf Qbar (1 / 2)) ≤ Real.log (1 - cdf Qbar b) :=
        Real.log_le_log h1F_pos h1F_le
      linarith
    rw [InformationTheory.binaryKLMin_eq_zero_of_neg_log_le (cdf_nonneg Qbar b) hFb_lt1 hlog_le,
      mul_zero]
  have hneg_gt : ∀ b : ℝ, vbar < b →
      drbsWorstCaseSurplus Qbar (1 / 2) pbar (1 / 20) 1 b < 0 := by
    intro b hvb
    have hb_pos : 0 < b := hv_nn.trans_lt hvb
    have hle := drbsWorstCaseSurplus_le_of_vbar_le (Qbar := Qbar) (deltaX := 1)
      ha hp0 hp1 hδV0.le hb_pos.le
    have hFb_pos : 0 < cdf Qbar b := cdf_pos_of_gt_cdfPosThreshold (hc0.symm ▸ hb_pos)
    exact hle.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hvb) hFb_pos)
  have hmax0 : IsMaxOn (drbsWorstCaseSurplus Qbar (1 / 2) pbar (1 / 20) 1) (Set.Ici 0) 0 := by
    intro b (hb : 0 ≤ b)
    change drbsWorstCaseSurplus Qbar (1 / 2) pbar (1 / 20) 1 b ≤
      drbsWorstCaseSurplus Qbar (1 / 2) pbar (1 / 20) 1 0
    rw [hzero_on 0 ⟨le_rfl, hv_nn⟩]
    rcases le_or_gt b vbar with hbv | hvb
    · rw [hzero_on b ⟨hb, hbv⟩]
    · exact (hneg_gt b hvb).le
  have hno_root : ∀ b ∈ Set.Icc (0 : ℝ) vbar, drbsCharG Qbar f vbar b ≠ 1 := by
    intro b ⟨hb0, hbv⟩
    rcases eq_or_lt_of_le hbv with rfl | hbv_lt
    · have hg0 : drbsCharG Qbar f vbar vbar = 0 := by
        rw [drbsCharG_eq_kernelG, drbsEta_def, baselineShadeRatio_self,
          Real.logMeanOneInv_of_le_one zero_le_one, drbsKernelG_one]
      rw [hg0]
      norm_num
    · have hv_pos : 0 < vbar := hb0.trans_lt hbv_lt
      have hFv_pos : 0 < cdf Qbar vbar := cdf_pos_of_gt_cdfPosThreshold (hc0.symm ▸ hv_pos)
      have hFv_half : cdf Qbar vbar < 1 / 2 := (monotone_cdf Qbar hv_le_a).trans_lt hFa_half
      have hFv_lt1 : cdf Qbar vbar < 1 := hFv_half.trans (by norm_num)
      rcases le_or_gt b (baselineOptimalBid Qbar f vbar) with hbu | hub
      · have hL_le : baselineShadeRatio Qbar f vbar b ≤ 1 := by
          rcases eq_or_lt_of_le hb0 with rfl | hb_pos
          · rw [baselineShadeRatio_def, hF0, zero_div]
            exact zero_le_one
          · have hu_mem := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
              hv_pos hFv_pos hFv_lt1
            rw [← baselineShadeRatio_baselineOptimalBid hQbar hf_meas hf_cont hF_lc hF0
              hv_pos hFv_pos hFv_lt1]
            exact (strictMonoOn_baselineShadeRatio hQbar hf_meas hf_cont hF_lc hF0
              hFv_lt1).monotoneOn ⟨hc0.symm ▸ hb_pos, hbv_lt⟩ hu_mem hbu
        have hg0 : drbsCharG Qbar f vbar b = 0 := by
          rw [drbsCharG_eq_kernelG, drbsEta_def, Real.logMeanOneInv_of_le_one hL_le,
            drbsKernelG_one]
        rw [hg0]
        norm_num
      · have hlim := tendsto_drbsCharG_nhdsLT hQbar hf_meas hf_cont hF_lc hF0
          hv_pos hFv_pos hFv_lt1
        have hmono := strictMonoOn_drbsCharG hQbar hf_meas hf_cont hF_lc hF0
          hv_pos hFv_pos hFv_half
        have hg_le : drbsCharG Qbar f vbar b ≤ -Real.log (1 - cdf Qbar vbar) := by
          refine ge_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT hbv_lt] with x hx
          exact hmono.monotoneOn ⟨hub.le, hbv_lt⟩ ⟨hub.le.trans hx.1.le, hx.2⟩ hx.1.le
        have hneg_v_lt : -Real.log (1 - cdf Qbar vbar) < 1 := by
          have h1F_pos : 0 < 1 - cdf Qbar (1 / 2) := by linarith
          have h1F_le : 1 - cdf Qbar (1 / 2) ≤ 1 - cdf Qbar vbar :=
            sub_le_sub_left (monotone_cdf Qbar hv_le_a) 1
          have hlog : Real.log (1 - cdf Qbar (1 / 2)) ≤ Real.log (1 - cdf Qbar vbar) :=
            Real.log_le_log h1F_pos h1F_le
          linarith
        exact (hg_le.trans_lt hneg_v_lt).ne
  have hbase_pos : 0 < baselineOptimalBid Qbar f ((1 / 2) * pbar) := by
    have hap_pos : 0 < (1 / 2 : ℝ) * pbar := mul_pos ha hp0
    have hFap_pos : 0 < cdf Qbar ((1 / 2) * pbar) :=
      cdf_pos_of_gt_cdfPosThreshold (hc0.symm ▸ hap_pos)
    have hFap_lt1 : cdf Qbar ((1 / 2) * pbar) < 1 :=
      (monotone_cdf Qbar (by linarith)).trans_lt (hFa_half.trans (by norm_num))
    have hmem := baselineOptimalBid_mem_Ioo hQbar hf_meas hf_cont hF_lc hF0
      hap_pos hFap_pos hFap_lt1
    exact (cdfPosThreshold_nonneg hF0).trans_lt hmem.1
  exact ⟨hzero_on, hneg_gt, hmax0, hno_root, hbase_pos⟩

/-- **Sharpness of the $\bar{p} \to 1^-$ median condition $F(a) < 1 / 2$**: on `expMeasure 1`
with $(a, \bar{p}_0, \delta_V, \delta_X) = (2, 1/5, 1/50, 1/50)$, all standing hypotheses of
Theorem 1 hold at the fixed ad opportunity $\bar{p}_0 = 1/5$ (including
$F(\bar{v}(\bar{p}_0)) < 1 / 2$ and $\delta_X < -\log(1 - F(\bar{v}(\bar{p}_0)))$), yet
$1 / 2 < F(a)$ and $1 / 2 < F(\bar{v}(\bar{p}))$ for all $\bar{p}$ sufficiently close to $1^-$,
showing that satisfying the standing assumptions at a fixed $\bar{p}_0 \in (0, 1)$ does not entail
$F(\bar{v}) < 1 / 2$ in the $\bar{p} \to 1^-$ limit. -/
theorem prop1_large_pbar_sharpness_cdf_ge_half :
    let Qbar : Measure ℝ := expMeasure 1
    let f : ℝ → ℝ := fun x ↦ if 0 < x then Real.exp (-x) else 0
    let a : ℝ := 2
    let pbar₀ : ℝ := 1 / 5
    let deltaV : ℝ := 1 / 50
    let deltaX : ℝ := 1 / 50
    IsProbabilityMeasure Qbar ∧ Qbar = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      AEMeasurable f ∧ ContinuousOn f (Set.Ioi 0) ∧
      TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (cdf Qbar x)) ∧
      cdf Qbar 0 = 0 ∧ cdfPosThreshold Qbar = 0 ∧
      0 < a ∧ 0 < pbar₀ ∧ pbar₀ < 1 ∧ 0 < deltaV ∧ deltaV < -Real.log (1 - pbar₀) ∧
      0 < deltaX ∧ deltaX < -Real.log (1 - cdf Qbar (drbsWorstCaseValue a pbar₀ deltaV)) ∧
      cdf Qbar (drbsWorstCaseValue a pbar₀ deltaV) < 1 / 2 ∧ 1 / 2 < cdf Qbar a ∧
      ∀ᶠ pbar in 𝓝[<] (1 : ℝ), 1 / 2 < cdf Qbar (drbsWorstCaseValue a pbar deltaV) := by
  dsimp only
  obtain ⟨hprob, hQbar, hf_meas, hf_cont, hF_lc, hF0, hc0⟩ := expMeasure_one_regularity
  set Qbar : Measure ℝ := expMeasure 1
  have ha : (0 : ℝ) < 2 := zero_lt_two
  have hp0 : (0 : ℝ) < 1 / 5 := by norm_num
  have hp1 : (1 / 5 : ℝ) < 1 := by norm_num
  have hδV0 : (0 : ℝ) < 1 / 50 := by norm_num
  have hδX0 : (0 : ℝ) < 1 / 50 := by norm_num
  have hδV_lt : (1 / 50 : ℝ) < -Real.log (1 - 1 / 5) := by
    have h1 : 1 - (5 / 4 : ℝ)⁻¹ ≤ Real.log (5 / 4) := Real.one_sub_inv_le_log_of_pos (by norm_num)
    have h2 : -Real.log (1 - 1 / 5 : ℝ) = Real.log (5 / 4) := by
      rw [show (1 - 1 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num, Real.log_inv, neg_neg]
    linarith
  set vbar₀ := drbsWorstCaseValue 2 (1 / 5) (1 / 50)
  have hvbar₀_pos : 0 < vbar₀ := drbsWorstCaseValue_pos ha hp0 hp1 hδV0.le hδV_lt
  have hvbar₀_le : vbar₀ ≤ 2 / 5 := by
    have h1 := drbsWorstCaseValue_le_self (deltaV := 1 / 50) ha.le hp0.le hp1.le
    linarith
  have hFv₀_eq : cdf Qbar vbar₀ = 1 - Real.exp (-vbar₀) := by
    rw [cdf_expMeasure_eq' zero_lt_one, ite_eq_left hvbar₀_pos, neg_one_mul]
  have hFv₀_half : cdf Qbar vbar₀ < 1 / 2 := by
    rw [hFv₀_eq]
    have h1 : (-2 / 5 : ℝ) + 1 ≤ Real.exp (-2 / 5) := Real.add_one_le_exp (-2 / 5)
    have h2 : Real.exp (-2 / 5) ≤ Real.exp (-vbar₀) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hrate_gt : (1 / 50 : ℝ) < valueKLRate (1 / 5) (1 / 20) := by
    have hcalc : valueKLRate (1 / 5) (1 / 20) =
        (1 / 20 : ℝ) * (Real.log (1 / 4) + 19 * Real.log (19 / 16)) := by
      rw [valueKLRate_def, show ((1 / 20 : ℝ) / (1 / 5)) = 1 / 4 by norm_num,
        show ((1 - (1 / 20 : ℝ)) / (1 - 1 / 5)) = 19 / 16 by norm_num]
      ring
    have h1 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      ring
    have h2 : Real.log 2 ≤ 3 / 4 := by
      linarith [Real.log_two_lt_d9]
    have h3 : 1 - (19 / 16 : ℝ)⁻¹ ≤ Real.log (19 / 16) :=
      Real.one_sub_inv_le_log_of_pos (by norm_num)
    linarith
  have hprob_gt : (1 / 20 : ℝ) < drbsWorstCaseClickProb (1 / 5) (1 / 50) := by
    rw [← valueKLRate_drbsWorstCaseClickProb_eq hp0 hp1 hδV0.le hδV_lt] at hrate_gt
    by_contra! hle
    have hle_r := (strictAntiOn_valueKLRate hp0 hp1).antitoneOn
      ⟨drbsWorstCaseClickProb_nonneg _ _, drbsWorstCaseClickProb_le_self hp0.le hp1.le⟩
      ⟨by norm_num, by norm_num⟩ hle
    linarith
  have hδX_lt_v₀ : (1 / 50 : ℝ) < -Real.log (1 - cdf Qbar vbar₀) := by
    have hneg_log_eq : -Real.log (1 - cdf Qbar vbar₀) = vbar₀ := by
      rw [hFv₀_eq, sub_sub_cancel, Real.log_exp, neg_neg]
    have hvbar₀_gt : (1 / 10 : ℝ) < vbar₀ := by
      rw [show vbar₀ = (2 : ℝ) * drbsWorstCaseClickProb (1 / 5) (1 / 50) from rfl]
      linarith
    linarith
  have hFa_gt_half : (1 / 2 : ℝ) < cdf Qbar 2 := by
    rw [cdf_expMeasure_eq' zero_lt_one, ite_eq_left ha, neg_one_mul]
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h2 : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-2 : ℝ)]
  have hev_gt : ∀ᶠ pbar in 𝓝[<] (1 : ℝ),
      1 / 2 < cdf Qbar (drbsWorstCaseValue 2 pbar (1 / 50)) := by
    have hlim_v : Tendsto (fun pbar : ℝ ↦ drbsWorstCaseValue 2 pbar (1 / 50)) (𝓝[<] 1) (𝓝 2) := by
      simpa [drbsWorstCaseValue_def] using
        tendsto_const_nhds.mul (tendsto_drbsWorstCaseClickProb_nhdsLT_one hδV0.le)
    have hcont_cdf : Continuous (cdf Qbar) := by
      have : NullSingletonClass Qbar := by rw [hQbar]; infer_instance
      exact Measure.continuous_cdf_of_noAtoms Qbar
    exact (hcont_cdf.continuousAt.tendsto.comp hlim_v).eventually (eventually_gt_nhds hFa_gt_half)
  exact ⟨hprob, hQbar, hf_meas, hf_cont, hF_lc, hF0, hc0, ha, hp0, hp1, hδV0, hδV_lt,
    hδX0, hδX_lt_v₀, hFv₀_half, hFa_gt_half, hev_gt⟩

end Papers.arxiv_2410_14864

end
