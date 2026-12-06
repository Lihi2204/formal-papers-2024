module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v1),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Statistics.LinearModel.StudentTCritical
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2401_08622.DiscreteDistributions
public import Papers.arxiv_2401_08622.LimitTheorems
public import Papers.arxiv_2401_08622.PointEstimation

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Quantile

/-!
# Interval Estimation and Hypothesis Testing

Formalization of `statm.tex` (lines 1045–1432, Sections
"Interval estimation" and "Hypothesis testing", skipping commented-out blocks) under standard
Lean axioms:

1. Standard normal CDF $\Phi(z)$, Theorem `thm:ci-01` ($100(1 - \alpha)\%$ confidence intervals),
   Slutsky plug-in and CLT asymptotic coverage, and rational enclosures for $z_{0.975}$ (`1.96`)
   and $z_{0.995}$ (`2.576`), plus the `statm.tex:1057` (`\phi^{-1}(a - \alpha/2)`) and
   `statm.tex:1078` (`1 - P \ge 1 - \alpha`) typo checks.
2. Poisson CI (moments, MLE/MoM, true-variance and Wald plug-in asymptotic CLT).
3. Bernoulli $n = 400$, $\sum x_i = 136$, $99\%$ CI (plug-in `[0.28, 0.40]`, sharp worst-case
   bound `ε ≥ 0.0644` giving `[0.2756, 0.4044]`, and counterexample refuting the
   `statm.tex:1197–1199` factor-of-4 slip `20ε·4 ≥ 2.576` / `ε = 0.032`).
4. Polling sample size $n \ge 9604$ within $\pm 0.01$ at $95\%$ (sharp universal equivalence over
   $p \in (0, 1)$, Chebyshev bound $n \ge 50000$, and counterexample refuting the
   `statm.tex:1231–1232` formula `(1.96 / 0.01 · 1/4)^2 = 2401 ≠ 9604`).
5. Hypothesis testing (`HypothesisDecision`, p-values, Type I error control), Magician's fair
   coin (`101 / 2^100 < 10^(-28)`), two-sided fair-coin rule, and the 2024 poll
   ($n = 137, \sum x_i = 131, H_0: p = 0.75, \alpha = 0.01$): exact $z$-statistic
   `113 / √411 > 5.57`, Hoeffding tail `< 10^(-5) < 0.01` vs Chebyshev `≤ 411 / 12769`, and
   counterexample refuting the `statm.tex:1424–1425` denominator `√((0.37)^2)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2401_08622

/-! ### 1. Standard Normal CDF, Critical Quantiles, and `thm:ci-01` -/

section ConfidenceIntervalTheory

/-- Cumulative distribution function $\Phi(z) = P(Z \le z)$ of the standard normal distribution
$\mathcal{N}(0, 1)$. -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ := cdf (gaussianReal 0 1) z

/-- Definitional unfolding of `stdNormalCDF`. -/
theorem stdNormalCDF_def : stdNormalCDF = fun z ↦ cdf (gaussianReal 0 1) z := by rfl

/-- Pointwise evaluation of `stdNormalCDF`. -/
@[simp] theorem stdNormalCDF_apply (z : ℝ) : stdNormalCDF z = cdf (gaussianReal 0 1) z := by rfl

/-- Symmetry of the standard normal CDF: $\Phi(-z) = 1 - \Phi(z)$. -/
theorem stdNormalCDF_neg (z : ℝ) : stdNormalCDF (-z) = 1 - stdNormalCDF z :=
  cdf_gaussianReal_zero_one_neg z

/-- `stdNormalCDF` is strictly increasing on `ℝ`. -/
theorem stdNormalCDF_strictMono : StrictMono stdNormalCDF :=
  strictMono_cdf_gaussianReal 0 one_ne_zero

/-- `stdNormalCDF` is continuous on `ℝ`. -/
theorem stdNormalCDF_continuous : Continuous stdNormalCDF :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

/-- For `α ∈ (0, 2)`, $\Phi(z_{1 - \alpha / 2}) = 1 - \alpha / 2$. -/
theorem stdNormalCDF_normalCritical {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2) :
    stdNormalCDF (normalCritical α) = 1 - α / 2 := by
  rw [stdNormalCDF_apply, normalCritical_apply]
  exact Measure.cdf_quantile (gaussianReal 0 1) stdNormalCDF_continuous
    (by linarith [hα.2]) (by linarith [hα.1])

/-- Equivalence $|\hat{\theta} - \theta| \le \varepsilon \iff
\hat{\theta} \in [\theta - \varepsilon, \theta + \varepsilon]$. -/
theorem abs_sub_le_iff_mem_Icc (θ θhat ε : ℝ) :
    |θhat - θ| ≤ ε ↔ θhat ∈ Icc (θ - ε) (θ + ε) := by
  rw [abs_le, mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Confidence-interval inversion equivalence:
$\hat{\theta} \in [\theta - \varepsilon, \theta + \varepsilon] \iff
\theta \in [\hat{\theta} - \varepsilon, \hat{\theta} + \varepsilon]$. -/
theorem mem_Icc_symm_iff (θ θhat ε : ℝ) :
    θhat ∈ Icc (θ - ε) (θ + ε) ↔ θ ∈ Icc (θhat - ε) (θhat + ε) := by
  simp only [mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Symmetric standard normal interval probability: $P(|Z| \le z) = 2 \Phi(z) - 1$ for $z \ge 0$. -/
theorem gaussianReal_abs_le_eq {z : ℝ} (hz : 0 ≤ z) :
    (gaussianReal 0 1).real {x : ℝ | |x| ≤ z} = 2 * stdNormalCDF z - 1 := by
  have hset : {x : ℝ | |x| ≤ z} = Icc (-z) z := by ext x; simp [abs_le]
  rw [hset, measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero (by linarith)
    Ioo_subset_Icc_self Subset.rfl]
  simp [stdNormalCDF_apply, cdf_gaussianReal_zero_one_neg]
  ring

/-- Two-sided standard normal tail probability: $P(|Z| > z) = 2 (1 - \Phi(z)) = 2 Q(z)$ for
$z \ge 0$. -/
theorem gaussianReal_abs_gt_eq {z : ℝ} (hz : 0 ≤ z) :
    (gaussianReal 0 1).real {x : ℝ | z < |x|} = 2 * (1 - stdNormalCDF z) ∧
      (gaussianReal 0 1).real {x : ℝ | z < |x|} = 2 * gaussianQ z := by
  have hcompl : {x : ℝ | z < |x|} = {x : ℝ | |x| ≤ z}ᶜ := by ext x; simp
  have hmeas : MeasurableSet {x : ℝ | |x| ≤ z} :=
    measurableSet_Iic.preimage continuous_abs.measurable
  rw [hcompl, probReal_compl_eq_one_sub hmeas, gaussianReal_abs_le_eq hz]
  refine ⟨by ring, ?_⟩
  rw [gaussianQ_eq_one_sub_cdf, stdNormalCDF_apply]; ring

/-- Equivalences in Theorem `thm:ci-01` (`statm.tex:1050–1083`) for a standard normal pivot:
$P(|Z| > \varepsilon / \sigma) \le \alpha \iff P(|Z| \le \varepsilon / \sigma) \ge 1 - \alpha \iff
\Phi(\varepsilon / \sigma) \ge 1 - \alpha / 2 \iff \varepsilon / \sigma \ge z_{1 - \alpha / 2} \iff
\varepsilon \ge z_{1 - \alpha / 2} \sigma$. -/
theorem thm_ci_01_normal_pivot_iff {α sd ε : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hsd : 0 < sd)
    (hε : 0 ≤ ε) :
    ((gaussianReal 0 1).real {z : ℝ | ε / sd < |z|} ≤ α ↔
        1 - α ≤ (gaussianReal 0 1).real {z : ℝ | |z| ≤ ε / sd}) ∧
      ((gaussianReal 0 1).real {z : ℝ | ε / sd < |z|} ≤ α ↔
        1 - α / 2 ≤ stdNormalCDF (ε / sd)) ∧
      ((gaussianReal 0 1).real {z : ℝ | ε / sd < |z|} ≤ α ↔
        normalCritical α ≤ ε / sd) ∧
      ((gaussianReal 0 1).real {z : ℝ | ε / sd < |z|} ≤ α ↔
        normalCritical α * sd ≤ ε) := by
  have hdiv : 0 ≤ ε / sd := div_nonneg hε hsd.le
  have hcompl : {z : ℝ | ε / sd < |z|} = {z : ℝ | |z| ≤ ε / sd}ᶜ := by ext z; simp
  have hmeas : MeasurableSet {z : ℝ | |z| ≤ ε / sd} :=
    measurableSet_Iic.preimage continuous_abs.measurable
  have h1 : (gaussianReal 0 1).real {z : ℝ | ε / sd < |z|} ≤ α ↔
      1 - α ≤ (gaussianReal 0 1).real {z : ℝ | |z| ≤ ε / sd} := by
    rw [hcompl, probReal_compl_eq_one_sub hmeas]; constructor <;> intro h <;> linarith
  have h2 : (gaussianReal 0 1).real {z : ℝ | ε / sd < |z|} ≤ α ↔
      1 - α / 2 ≤ stdNormalCDF (ε / sd) := by
    rw [(gaussianReal_abs_gt_eq hdiv).1]; constructor <;> intro h <;> linarith
  have h3 : 1 - α / 2 ≤ stdNormalCDF (ε / sd) ↔ normalCritical α ≤ ε / sd := by
    rw [stdNormalCDF_apply, normalCritical_apply]
    exact (Measure.quantile_le_iff (gaussianReal 0 1)
      (by linarith [hα.2]) (by linarith [hα.1])).symm
  have h4 : normalCritical α ≤ ε / sd ↔ normalCritical α * sd ≤ ε := le_div_iff₀ hsd
  exact ⟨h1, h2, h2.trans h3, (h2.trans h3).trans h4⟩

/-- Source typo check (`statm.tex:1057, 1102, 1172`): $\Phi^{-1}(a - \alpha / 2)$ matches
$z_{1 - \alpha / 2}$ iff $a = 1$. -/
theorem ci_quantile_level_typo_iff {α a : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).quantile (a - α / 2) = normalCritical α ↔ a = 1 := by
  constructor
  · intro heq
    have hpos : 0 < normalCritical α := normalCritical_pos hα
    by_cases hle0 : a - α / 2 ≤ 0
    · rw [Measure.quantile_of_nonpos _ hle0] at heq; linarith
    · by_cases hge1 : 1 ≤ a - α / 2
      · rcases hge1.eq_or_lt with h1 | hgt1
        · have hq1 : (gaussianReal 0 1).quantile 1 = 0 := by
            rw [Measure.quantile_def]
            have hem : {x : ℝ | (1 : ℝ) ≤ cdf (gaussianReal 0 1) x} = ∅ :=
              eq_empty_of_forall_notMem fun x hx ↦
                (cdf_gaussianReal_lt_one 0 one_ne_zero x).not_ge hx
            rw [hem, Real.sInf_empty]
          rw [← h1, hq1] at heq; linarith
        · rw [Measure.quantile_of_one_lt _ hgt1] at heq; linarith
      · push Not at hle0 hge1
        have hmem1 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
        have hsub : a - α / 2 = 1 - α / 2 :=
          (Measure.strictMonoOn_quantile (gaussianReal 0 1) stdNormalCDF_continuous).injOn
            ⟨hle0, hge1⟩ hmem1 (by simpa [normalCritical_apply] using heq)
        linarith
  · rintro rfl; rw [normalCritical_apply]

/-- Source inequality typo check (`statm.tex:1078`): at $c = z_{1 - \alpha / 2}$ with
$\alpha \in (0, 1 / 2)$, $1 - P(|Z| \le c) = \alpha < 1 - \alpha$, refuting the printed step
$1 - P(|Z| \le c) \ge 1 - \alpha$. -/
theorem ci_complement_inequality_typo_counterexample {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 / 2)) :
    1 - (gaussianReal 0 1).real {z : ℝ | |z| ≤ normalCritical α} = α ∧
      1 - (gaussianReal 0 1).real {z : ℝ | |z| ≤ normalCritical α} < 1 - α := by
  rw [measureReal_abs_le_normalCritical ⟨hα.1, hα.2.trans (by norm_num)⟩]
  exact ⟨by ring, by linarith [hα.2]⟩

private lemma nullSingletonClass_map_abs_sub (z : ℝ) :
    NullSingletonClass ((gaussianReal 0 1).map fun x : ℝ ↦ |x| - z) := by
  refine ⟨fun c ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
  have hsub : (fun x : ℝ ↦ |x| - z) ⁻¹' {c} ⊆ {c + z, -(c + z)} := by
    intro x (hx : |x| - z = c)
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases abs_cases x with ⟨hax, _⟩ | ⟨hax, _⟩ <;> [left; right] <;> linarith
  refine measure_mono_null hsub ?_
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← Set.singleton_union]
  exact measure_union_null (measure_singleton _) (measure_singleton _)

/-- **Slutsky Plug-In Confidence Interval Coverage**: if `X` is i.i.d. $L^2$ with variance
$\sigma^2 > 0$ and `S n` converges in probability to $\sigma$, then the studentized confidence
interval $\bar{X}_n \pm z S_n / \sqrt{n}$ has asymptotic coverage $2 \Phi(z) - 1$ for every
$z \ge 0$, and $1 - \alpha$ at $z = z_{1 - \alpha / 2}$. -/
theorem clt_confidence_interval_plug_in {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X S : ℕ → Ω → ℝ} (hL2 : MemLp (X 0) 2 P)
    (hvar : 0 < Var[X 0; P]) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hS_m : ∀ n, AEMeasurable (S n) P)
    (hS_lim : TendstoInMeasure P S atTop (fun _ ↦ √Var[X 0; P])) {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n ↦ P.real {ω | |sampleMean (fun i : Fin n ↦ X i.1 ω) - P[X 0]| ≤
        z * S n ω / √(n : ℝ)}) atTop (𝓝 (2 * stdNormalCDF z - 1)) ∧
      Tendsto (fun n ↦ P.real {ω | P[X 0] ∈
          Icc (sampleMean (fun i : Fin n ↦ X i.1 ω) - z * S n ω / √(n : ℝ))
              (sampleMean (fun i : Fin n ↦ X i.1 ω) + z * S n ω / √(n : ℝ))})
        atTop (𝓝 (2 * stdNormalCDF z - 1)) := by
  have hclt := central_limit_theorem (P' := gaussianReal 0 1) (Z := id) HasLaw.id
    hL2 hvar hind hident
  set sd : ℝ := √Var[X 0; P]
  have hsd : 0 < sd := Real.sqrt_pos.mpr hvar
  let Zbar : ℕ → Ω → ℝ := fun n ω ↦
    (sd * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0])
  let g : ℝ × ℝ → ℝ := fun p ↦ |p.1| - z * (p.2 / sd)
  have hg : Continuous g := by fun_prop
  have hslutsky := hclt.2.1.continuous_comp_prodMk_of_tendstoInMeasure_const hg hS_lim hS_m
  let W : ℝ → ℝ := fun x ↦ |x| - z
  have hW_eq : (fun x : ℝ ↦ g (id x, sd)) = W := by
    ext x; simp [g, W, div_self hsd.ne']
  rw [hW_eq] at hslutsky
  have : NullSingletonClass ((gaussianReal 0 1).map W) := nullSingletonClass_map_abs_sub z
  have hcdf0 := hslutsky.tendsto_cdf 0
  have hlim_val : cdf ((gaussianReal 0 1).map W) 0 = 2 * stdNormalCDF z - 1 := by
    rw [Measure.cdf_map _ _ (by fun_prop)]
    have hpre : W ⁻¹' Iic 0 = {x : ℝ | |x| ≤ z} := by ext x; simp [W]
    rw [hpre, gaussianReal_abs_le_eq hz]
  rw [hlim_val] at hcdf0
  have hcov : Tendsto (fun n ↦ P.real {ω | |sampleMean (fun i : Fin n ↦ X i.1 ω) - P[X 0]| ≤
      z * S n ω / √(n : ℝ)}) atTop (𝓝 (2 * stdNormalCDF z - 1)) := by
    refine hcdf0.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hmeas_n : AEMeasurable (fun ω ↦ g (Zbar n ω, S n ω)) P :=
      hg.measurable.comp_aemeasurable ((hclt.2.1.forall_aemeasurable n).prodMk (hS_m n))
    rw [Measure.cdf_map _ _ hmeas_n]
    congr 1; ext ω
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, g, sub_nonpos]
    rw [show Zbar n ω = √(n : ℝ) * (sampleMean (fun i : Fin n ↦ X i.1 ω) - P[X 0]) / sd from
      hclt.1 n hn ω, abs_div, abs_mul, abs_of_pos hn_pos, abs_of_pos hsd,
      ← mul_div_assoc z, div_le_div_iff_of_pos_right hsd]
    exact (le_div_iff₀' hn_pos).symm
  have hIcc : (fun n ↦ P.real {ω | P[X 0] ∈
        Icc (sampleMean (fun i : Fin n ↦ X i.1 ω) - z * S n ω / √(n : ℝ))
            (sampleMean (fun i : Fin n ↦ X i.1 ω) + z * S n ω / √(n : ℝ))}) =
      fun n ↦ P.real {ω | |sampleMean (fun i : Fin n ↦ X i.1 ω) - P[X 0]| ≤
        z * S n ω / √(n : ℝ)} := by
    ext n; congr 1; ext ω; simp only [mem_ofPred_eq]
    rw [abs_sub_le_iff_mem_Icc, mem_Icc_symm_iff]
  exact ⟨hcov, hIcc ▸ hcov⟩

/-- **CLT Asymptotic Confidence Interval** (`thm:ci-01`): for i.i.d. $L^2$ samples with positive
variance $\sigma^2 = \mathrm{Var}(X_0) > 0$,
$P(\theta \in [\bar{X}_n - z \sigma / \sqrt{n}, \bar{X}_n + z \sigma / \sqrt{n}]) \to
2\Phi(z) - 1$, which equals $1 - \alpha$ when $z = z_{1 - \alpha / 2}$. -/
theorem clt_confidence_interval_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hL2 : MemLp (X 0) 2 P)
    (hvar : 0 < Var[X 0; P]) (hind : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let sd : ℝ := √Var[X 0; P]
    let z : ℝ := normalCritical α
    Tendsto (fun n ↦ P.real {ω | P[X 0] ∈
        Icc (sampleMean (fun i : Fin n ↦ X i.1 ω) - z * sd / √(n : ℝ))
            (sampleMean (fun i : Fin n ↦ X i.1 ω) + z * sd / √(n : ℝ))})
      atTop (𝓝 (1 - α)) := by
  dsimp only
  have hplug := (clt_confidence_interval_plug_in hL2 hvar hind hident
    (S := fun _ _ ↦ √Var[X 0; P]) (fun _ ↦ aemeasurable_const)
    (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (ae_of_all _ fun _ ↦ tendsto_const_nhds)) (normalCritical_pos hα).le).2
  rwa [stdNormalCDF_normalCritical ⟨hα.1, hα.2.trans one_lt_two⟩,
    show 2 * (1 - α / 2) - 1 = 1 - α by ring] at hplug

/-! #### Rational Critical-Value Enclosures (`1.96` and `2.576`) -/

private noncomputable def expNegTaylor (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-u) ^ k / (k.factorial : ℝ)

private lemma hasDerivAt_expNegTaylor_succ (n : ℕ) (u : ℝ) :
    HasDerivAt (expNegTaylor (n + 1)) (-expNegTaylor n u) u := by
  have hsum : expNegTaylor (n + 1) = ((fun _ : ℝ ↦ (1 : ℝ)) +
      ∑ k ∈ Finset.range (n + 1), fun x : ℝ ↦ (-x) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    funext x; rw [expNegTaylor, Finset.sum_range_succ']
    simp only [Pi.add_apply, Finset.sum_apply]; norm_num; ring
  rw [hsum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt (fun x : ℝ ↦ (-x) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (-((-u) ^ k / (k.factorial : ℝ))) u := by
    intro k _
    refine ((((hasDerivAt_id' u).neg).pow (k + 1)).div_const
      ((k + 1).factorial : ℝ)).congr_deriv ?_
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [Pi.neg_apply, add_tsub_cancel_right, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hk1, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℝ) ≠ 0)]
  refine ((hasDerivAt_const u (1 : ℝ)).add (HasDerivAt.sum hterm)).congr_deriv ?_
  rw [zero_add, Finset.sum_neg_distrib, expNegTaylor]

private lemma mul_expNegTaylor_sub_exp_neg_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (-1 : ℝ) ^ n * (expNegTaylor n u - Real.exp (-u)) := by
  induction n generalizing u with
  | zero => rw [pow_zero, one_mul, expNegTaylor]; norm_num; exact hu
  | succ n ih =>
    have hmono : MonotoneOn
        (fun x ↦ (-1 : ℝ) ^ (n + 1) * (expNegTaylor (n + 1) x - Real.exp (-x))) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (((hasDerivAt_expNegTaylor_succ n x).sub
          (by simpa using (hasDerivAt_id' x).neg.exp)).const_mul _).continuousAt
          |>.continuousWithinAt)
        (fun x _ ↦ (((hasDerivAt_expNegTaylor_succ n x).sub
          (by simpa using (hasDerivAt_id' x).neg.exp)).const_mul _).differentiableAt
          |>.differentiableWithinAt)
        (fun x hx ↦ by
          have hd : HasDerivAt
              (fun y ↦ (-1 : ℝ) ^ (n + 1) * (expNegTaylor (n + 1) y - Real.exp (-y)))
              ((-1 : ℝ) ^ n * (expNegTaylor n x - Real.exp (-x))) x :=
            (((hasDerivAt_expNegTaylor_succ n x).sub
              (by simpa using (hasDerivAt_id' x).neg.exp)).const_mul
              ((-1 : ℝ) ^ (n + 1))).congr_deriv (by rw [pow_succ]; ring)
          rw [hd.deriv]; exact ih (interior_subset hx))
    have hle := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
    simpa [expNegTaylor, Finset.sum_range_succ'] using hle

private noncomputable def gaussTaylorIntegral (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 / 2 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * (k : ℝ) + 1)) * y ^ (2 * k + 1)

private lemma integral_expNegTaylor_half_sq (n : ℕ) (y : ℝ) :
    (∫ t in (0 : ℝ)..y, expNegTaylor n (t ^ 2 / 2)) = gaussTaylorIntegral n y := by
  simp only [expNegTaylor, gaussTaylorIntegral]
  have hfun : (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ)) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        ((-1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ (2 * k) := by
    funext t; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show -(t ^ 2 / 2) = (-1 / 2 : ℝ) * t ^ 2 by ring, mul_pow, ← pow_mul]; ring
  rw [hfun, intervalIntegral.integral_finsetSum
    (fun k _ ↦ (by fun_prop : Continuous fun t : ℝ ↦
      ((-1 / 2 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ (2 * k)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by positivity), sub_zero]
  push_cast
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℝ) ≠ 0),
    (by positivity : (2 * (k : ℝ) + 1) ≠ 0)]

private lemma cdf_gaussianReal_zero_one_eq_half_add_integral (y : ℝ) :
    cdf (gaussianReal 0 1) y =
      1 / 2 + (√(2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2 / 2)) := by
  have hint := intervalIntegral_gaussianPDFReal 0 (v := 1) 0 y
  simp only [NNReal.coe_one, mul_one, sub_zero, zero_div, TauCeti.Real.erf_zero] at hint
  simp_rw [gaussianPDFReal_zero_one] at hint
  rw [intervalIntegral.integral_const_mul] at hint
  rw [cdf_gaussianReal_zero_one]; linarith

private lemma sqrt_two_pi_bounds :
    (2506628 / 1000000 : ℝ) < √(2 * Real.pi) ∧ √(2 * Real.pi) < (2506629 / 1000000 : ℝ) :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_d20]),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_d20])⟩

/-- Tight rational enclosure for the $95\%$ normal critical threshold `z_{0.975} ≈ 1.96`:
`1.959 < normalCritical (1 / 20) < 1.961`, so `|z_{0.975} - 1.96| < 0.001`. -/
theorem normalCritical_005_bounds :
    normalCritical (1 / 20) ∈ Ioo (1959 / 1000) (1961 / 1000) ∧
      |normalCritical (1 / 20) - 196 / 100| < 1 / 1000 ∧
      stdNormalCDF (1959 / 1000) < 39 / 40 ∧
      39 / 40 < stdNormalCDF (1961 / 1000) := by
  have hm := normalCritical_one_twentieth_mem_Ioo
  refine ⟨hm, abs_lt.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩, ?_, ?_⟩
  · have hm1 : (1959 / 1000 : ℝ) < (gaussianReal 0 1).quantile (39 / 40) := by
      rw [show (39 / 40 : ℝ) = 1 - (1 / 20 : ℝ) / 2 by norm_num, ← normalCritical_apply]
      exact hm.1
    have hlt := (Measure.lt_quantile_iff (gaussianReal 0 1) (by norm_num) (by norm_num)).mp hm1
    rw [stdNormalCDF_apply]; exact hlt
  · have hm2 : (gaussianReal 0 1).quantile (39 / 40) < (1961 / 1000 : ℝ) := by
      rw [show (39 / 40 : ℝ) = 1 - (1 / 20 : ℝ) / 2 by norm_num, ← normalCritical_apply]
      exact hm.2
    have hlt := (Measure.quantile_lt_iff (gaussianReal 0 1) stdNormalCDF_continuous
      (stdNormalCDF_strictMono.strictMonoOn _) (by norm_num) (by norm_num)).mp hm2
    rw [stdNormalCDF_apply]; exact hlt

/-- Tight rational enclosure for the $99\%$ normal critical threshold `z_{0.995} ≈ 2.576`:
`2.575 < normalCritical (1 / 100) < 2.576`, so `|z_{0.995} - 2.576| < 0.001` and
`2 * Φ(2.576) - 1 > 0.99`. -/
theorem normalCritical_001_bounds :
    normalCritical (1 / 100) ∈ Ioo (2575 / 1000) (2576 / 1000) ∧
      |normalCritical (1 / 100) - 2576 / 1000| < 1 / 1000 ∧
      stdNormalCDF (2575 / 1000) < 199 / 200 ∧
      199 / 200 < stdNormalCDF (2576 / 1000) ∧
      99 / 100 < 2 * stdNormalCDF (2576 / 1000) - 1 := by
  have hs2pi_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have heven : ∀ (m : ℕ) {y : ℝ}, 0 ≤ y →
      (∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2 / 2))) ≤ gaussTaylorIntegral (2 * m) y := by
    intro m y hy
    rw [← integral_expNegTaylor_half_sq (2 * m) y]
    refine intervalIntegral.integral_mono_on hy
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)))
        0 y)
      (Continuous.intervalIntegrable
        (by simp only [expNegTaylor]; fun_prop :
          Continuous fun t : ℝ ↦ expNegTaylor (2 * m) (t ^ 2 / 2)) 0 y)
      fun t _ ↦ ?_
    have h := mul_expNegTaylor_sub_exp_neg_nonneg (2 * m) (by positivity : 0 ≤ t ^ 2 / 2)
    rwa [Even.neg_one_pow ⟨m, by ring⟩, one_mul, sub_nonneg] at h
  have hodd : ∀ (m : ℕ) {y : ℝ}, 0 ≤ y →
      gaussTaylorIntegral (2 * m + 1) y ≤ ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2 / 2)) := by
    intro m y hy
    rw [← integral_expNegTaylor_half_sq (2 * m + 1) y]
    refine intervalIntegral.integral_mono_on hy
      (Continuous.intervalIntegrable
        (by simp only [expNegTaylor]; fun_prop :
          Continuous fun t : ℝ ↦ expNegTaylor (2 * m + 1) (t ^ 2 / 2)) 0 y)
      (Continuous.intervalIntegrable (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)))
        0 y)
      fun t _ ↦ ?_
    have h := mul_expNegTaylor_sub_exp_neg_nonneg (2 * m + 1) (by positivity : 0 ≤ t ^ 2 / 2)
    rwa [Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul, neg_nonneg, sub_nonpos] at h
  have hlow_cdf : stdNormalCDF (2575 / 1000) < 199 / 200 := by
    rw [stdNormalCDF_apply, cdf_gaussianReal_zero_one_eq_half_add_integral]
    have hub := heven 7 (y := 2575 / 1000) (by norm_num)
    have hpoly : gaussTaylorIntegral 14 (2575 / 1000) < (99 / 200) * (2506628 / 1000000) := by
      simp only [gaussTaylorIntegral]; norm_num [Finset.sum_range_succ, Nat.factorial]
    have hdiv : (√(2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..(2575 / 1000), Real.exp (-(t ^ 2 / 2)) <
        99 / 200 := by
      rw [inv_mul_lt_iff₀ hs2pi_pos, mul_comm]
      exact hub.trans_lt (hpoly.trans (by linarith [sqrt_two_pi_bounds.1]))
    linarith
  have hhi_cdf : 199 / 200 < stdNormalCDF (2576 / 1000) := by
    rw [stdNormalCDF_apply, cdf_gaussianReal_zero_one_eq_half_add_integral]
    have hlb := hodd 7 (y := 2576 / 1000) (by norm_num)
    have hpoly : (99 / 200) * (2506629 / 1000000) < gaussTaylorIntegral 15 (2576 / 1000) := by
      simp only [gaussTaylorIntegral]; norm_num [Finset.sum_range_succ, Nat.factorial]
    have hdiv : (99 / 200 : ℝ) <
        (√(2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..(2576 / 1000), Real.exp (-(t ^ 2 / 2)) := by
      rw [lt_inv_mul_iff₀ hs2pi_pos, mul_comm]
      exact (by linarith [sqrt_two_pi_bounds.2] :
        (99 / 200) * √(2 * Real.pi) < (99 / 200) * (2506629 / 1000000)).trans
        (hpoly.trans_le hlb)
    linarith
  have hlow_q : 2575 / 1000 < normalCritical (1 / 100) := by
    rw [normalCritical_apply, show (1 : ℝ) - (1 / 100) / 2 = 199 / 200 by norm_num,
      Measure.lt_quantile_iff (gaussianReal 0 1) (by norm_num) (by norm_num)]
    exact hlow_cdf
  have hhi_q : normalCritical (1 / 100) < 2576 / 1000 := by
    rw [normalCritical_apply, show (1 : ℝ) - (1 / 100) / 2 = 199 / 200 by norm_num,
      Measure.quantile_lt_iff (gaussianReal 0 1) stdNormalCDF_continuous
        (stdNormalCDF_strictMono.strictMonoOn _) (by norm_num) (by norm_num)]
    exact hhi_cdf
  exact ⟨⟨hlow_q, hhi_q⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, hlow_cdf, hhi_cdf, by linarith⟩

end ConfidenceIntervalTheory

/-! ### 2. Poisson Confidence Interval (`statm.tex:1086–1110`) -/

section PoissonCI

/-- Poisson confidence interval (`statm.tex:1086–1110`): for i.i.d. $X_i \sim \mathrm{Pois}(\theta)$
($\theta > 0$), $\mathbb{E}[\bar{X}_n] = \theta$, $\mathrm{Var}(\bar{X}_n) = \theta / n$, and both
the exact-variance CI and the Wald plug-in CI $\bar{X}_n \pm z \sqrt{\bar{X}_n / n}$ achieve
asymptotic coverage $2 \Phi(z) - 1$ for every $z \ge 0$. -/
theorem poisson_sampleMean_moments_and_ci {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : ℝ≥0} (hθ : 0 < θ) {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (h_law : ∀ i, HasLaw (X i) Po(ℝ, θ) P) :
    (P[X 0] = (θ : ℝ) ∧ Var[X 0; P] = (θ : ℝ)) ∧
    (∀ n, 1 ≤ n →
      P[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω)] = (θ : ℝ) ∧
      Var[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω); P] = (θ : ℝ) / (n : ℝ)) ∧
    (∀ z : ℝ, 0 ≤ z →
      Tendsto (fun n ↦ P.real {ω | (θ : ℝ) ∈
          Icc (sampleMean (fun i : Fin n ↦ X i.1 ω) - z * √((θ : ℝ) / (n : ℝ)))
              (sampleMean (fun i : Fin n ↦ X i.1 ω) + z * √((θ : ℝ) / (n : ℝ)))})
        atTop (𝓝 (2 * stdNormalCDF z - 1))) ∧
    (∀ z : ℝ, 0 ≤ z →
      Tendsto (fun n ↦ P.real {ω | (θ : ℝ) ∈
          Icc (sampleMean (fun i : Fin n ↦ X i.1 ω) -
                z * √(sampleMean (fun i : Fin n ↦ X i.1 ω) / (n : ℝ)))
              (sampleMean (fun i : Fin n ↦ X i.1 ω) +
                z * √(sampleMean (fun i : Fin n ↦ X i.1 ω) / (n : ℝ)))})
        atTop (𝓝 (2 * stdNormalCDF z - 1))) := by
  have hθR : 0 < (θ : ℝ) := by exact_mod_cast hθ
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(h_law i).aemeasurable, (h_law 0).aemeasurable, (h_law i).map_eq.trans (h_law 0).map_eq.symm⟩
  have hL2 : MemLp (X 0) 2 P :=
    (h_law 0).memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure θ 2)
  have hmean0 : P[X 0] = (θ : ℝ) :=
    TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure (h_law 0)
  have hvar0 : Var[X 0; P] = (θ : ℝ) :=
    TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure (h_law 0)
  have hstats : ∀ n, 1 ≤ n →
      P[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω)] = (θ : ℝ) ∧
      Var[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω); P] = (θ : ℝ) / (n : ℝ) := fun n hn ↦ by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ⟨by rw [integral_sampleMean_of_identDistrib (⟨0, hn⟩ : Fin n) (fun i ↦ hident i.1)
        (hL2.integrable one_le_two), hmean0],
      by rw [variance_sampleMean_eq_div (⟨0, hn⟩ : Fin n) (hind.precomp Fin.val_injective)
        (fun i ↦ hident i.1) hL2, hvar0, Fintype.card_fin]⟩
  have hwlln : TendstoInMeasure P (fun n ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω))
      atTop (fun _ ↦ (θ : ℝ)) := by
    have hsw := (strong_and_weak_law_sampleMean (hL2.integrable one_le_two) hind hident).2.1
    rw [hmean0] at hsw
    have h_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleMean (fun i : Fin n ↦ X i.1 ω))
        atTop (𝓝 (θ : ℝ)) := by
      filter_upwards [hsw] with ω hω
      exact (tendsto_add_atTop_iff_nat 1).mp hω
    exact tendstoInMeasure_of_tendsto_ae (fun n ↦ (memLp_sampleMean_two fun i : Fin n ↦
      (hident i.1).symm.memLp_snd hL2).aestronglyMeasurable) h_ae
  have hS_lim : TendstoInMeasure P
      (fun n ω ↦ √(sampleMean (fun i : Fin n ↦ X i.1 ω))) atTop (fun _ ↦ √(θ : ℝ)) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have hsub := (tendstoInMeasure_iff_measureReal_norm (μ := P)
      (f := fun n ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω)) (l := atTop)
      (g := fun _ ↦ (θ : ℝ))).mp hwlln (ε * √(θ : ℝ)) (mul_pos hε (Real.sqrt_pos.mpr hθR))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsub
      (fun _ ↦ measureReal_nonneg) fun n ↦ measureReal_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
    by_cases hneg : sampleMean (fun i : Fin n ↦ X i.1 ω) < 0
    · rw [Real.sqrt_eq_zero_of_nonpos hneg.le, zero_sub, abs_neg,
        abs_of_pos (Real.sqrt_pos.mpr hθR)] at hω
      have hsq : (θ : ℝ) < |sampleMean (fun i : Fin n ↦ X i.1 ω) - (θ : ℝ)| := by
        rw [abs_of_neg (by linarith)]; linarith
      have hmul := mul_le_mul_of_nonneg_right hω (Real.sqrt_nonneg (θ : ℝ))
      rw [Real.mul_self_sqrt hθR.le] at hmul; linarith
    · push Not at hneg
      have hmul := mul_le_mul_of_nonneg_right hω
        (add_nonneg (Real.sqrt_nonneg (sampleMean (fun i : Fin n ↦ X i.1 ω)))
          (Real.sqrt_nonneg (θ : ℝ)))
      have hdiff : |√(sampleMean (fun i : Fin n ↦ X i.1 ω)) - √(θ : ℝ)| *
          (√(sampleMean (fun i : Fin n ↦ X i.1 ω)) + √(θ : ℝ)) =
          |sampleMean (fun i : Fin n ↦ X i.1 ω) - (θ : ℝ)| := by
        rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg (θ : ℝ))),
          ← abs_mul, mul_comm (√(sampleMean (fun i : Fin n ↦ X i.1 ω)) - √(θ : ℝ)),
          ← sq_sub_sq, Real.sq_sqrt hneg, Real.sq_sqrt hθR.le]
      have hle_sum : √(θ : ℝ) ≤ √(sampleMean (fun i : Fin n ↦ X i.1 ω)) + √(θ : ℝ) :=
        le_add_of_nonneg_left (Real.sqrt_nonneg _)
      rw [hdiff] at hmul
      exact (mul_le_mul_of_nonneg_left hle_sum hε.le).trans hmul
  have hS_m : ∀ n, AEMeasurable (fun ω ↦ √(sampleMean (fun i : Fin n ↦ X i.1 ω))) P :=
    fun n ↦ Real.continuous_sqrt.measurable.comp_aemeasurable
      (memLp_sampleMean_two fun i : Fin n ↦ (hident i.1).symm.memLp_snd hL2).aemeasurable
  refine ⟨⟨hmean0, hvar0⟩, hstats, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hplug := (clt_confidence_interval_plug_in hL2 (by rw [hvar0]; exact hθR) hind hident
      (S := fun _ _ ↦ √Var[X 0; P]) (fun _ ↦ aemeasurable_const)
      (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
        (ae_of_all _ fun _ ↦ tendsto_const_nhds)) hz).2
    refine hplug.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1; ext ω; simp only [mem_ofPred_eq, mem_Icc, hmean0, hvar0]
    rw [Real.sqrt_div hθR.le, mul_div_assoc]
  · have hplug := (clt_confidence_interval_plug_in hL2 (by rw [hvar0]; exact hθR) hind hident
      hS_m (by simpa [hvar0] using hS_lim) hz).2
    refine hplug.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    congr 1; ext ω; simp only [mem_ofPred_eq, mem_Icc, hmean0]
    rw [Real.sqrt_div' _ (Nat.cast_nonneg n), mul_div_assoc]

/-- On any nonzero integer Poisson realization, MLE and MoM coincide at the sample mean. -/
theorem poisson_sampleMean_mle_and_mom {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → ℕ} (hx : 0 < ∑ i : ι, x i) (θ : ℝ) :
    IsMLE poissonPMF x (Ioi 0) (sampleMean (fun i ↦ (x i : ℝ))) ∧
      (θ = kthSampleMoment 1 (fun i ↦ (x i : ℝ)) ↔ θ = sampleMean (fun i ↦ (x i : ℝ))) :=
  ⟨isMLE_poisson hx, poisson_mom_eq_iff _ θ⟩

end PoissonCI

/-! ### 3. Bernoulli `n = 400`, `∑ x_i = 136`, `99%` CI, and Erratum (`statm.tex:1157–1202`) -/

section BernoulliCI

/-- General Bernoulli CLT and Wald plug-in confidence intervals: for i.i.d.
$X_i \sim \mathrm{Ber}(p)$ with $p \in (0, 1)$, $\mathrm{Var}(\bar{X}_n) = p(1 - p) / n \le 1/(4n)$,
and the Wald interval $\bar{X}_n \pm z \sqrt{\bar{X}_n(1 - \bar{X}_n) / n}$ has asymptotic
coverage $2 \Phi(z) - 1$ for every $z \ge 0$. -/
theorem bernoulli_wald_ci_asymptotic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (h_law : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P) :
    (∀ n, 1 ≤ n →
      P[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω)] = (p : ℝ) ∧
      Var[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω); P] = (p : ℝ) * (1 - p) / (n : ℝ) ∧
      Var[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω); P] ≤ 1 / (4 * (n : ℝ))) ∧
    (∀ z : ℝ, 0 ≤ z →
      Tendsto (fun n ↦ P.real {ω | (p : ℝ) ∈
          Icc (sampleMean (fun i : Fin n ↦ X i.1 ω) -
                z * √(sampleMean (fun i : Fin n ↦ X i.1 ω) *
                  (1 - sampleMean (fun i : Fin n ↦ X i.1 ω)) / (n : ℝ)))
              (sampleMean (fun i : Fin n ↦ X i.1 ω) +
                z * √(sampleMean (fun i : Fin n ↦ X i.1 ω) *
                  (1 - sampleMean (fun i : Fin n ↦ X i.1 ω)) / (n : ℝ)))})
        atTop (𝓝 (2 * stdNormalCDF z - 1))) := by
  have hb := bernoulli_lln hind h_law
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(h_law i).aemeasurable, (h_law 0).aemeasurable, (h_law i).map_eq.trans (h_law 0).map_eq.symm⟩
  have hL2 : MemLp (X 0) 2 P := (h_law 0).memLp ((memLp_two_iff_integrable_sq
    aestronglyMeasurable_id).mpr (integrable_bernoulliMeasure _ _ _ _))
  have hmean0 : P[X 0] = (p : ℝ) :=
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (h_law 0)
  have hvar0 : Var[X 0; P] = (p : ℝ) * (1 - p) :=
    TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (h_law 0)
  have hvar_pos : 0 < Var[X 0; P] := by rw [hvar0]; exact mul_pos hp0 (sub_pos.mpr hp1)
  have hp_var : (p : ℝ) * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg ((p : ℝ) - 1 / 2)]
  have hstats : ∀ n, 1 ≤ n →
      P[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω)] = (p : ℝ) ∧
      Var[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω); P] = (p : ℝ) * (1 - p) / (n : ℝ) ∧
      Var[fun ω ↦ sampleMean (fun i : Fin n ↦ X i.1 ω); P] ≤ 1 / (4 * (n : ℝ)) := by
    intro n hn
    have h1 := hb.1 n hn
    refine ⟨h1.1, h1.2.1, ?_⟩
    rw [h1.2.1]
    exact (div_le_div_of_nonneg_right hp_var (Nat.cast_nonneg n)).trans_eq (by ring)
  have hS_m : ∀ n, AEMeasurable
      (fun ω ↦ √(sampleMean (fun i : Fin n ↦ X i.1 ω) *
        (1 - sampleMean (fun i : Fin n ↦ X i.1 ω)))) P := fun n ↦
    (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).measurable
      |>.comp_aemeasurable (memLp_sampleMean_two fun i : Fin n ↦
        (hident i.1).symm.memLp_snd hL2).aemeasurable
  have hS_lim : TendstoInMeasure P
      (fun n ω ↦ √(sampleMean (fun i : Fin n ↦ X i.1 ω) *
        (1 - sampleMean (fun i : Fin n ↦ X i.1 ω))))
      atTop (fun _ ↦ √((p : ℝ) * (1 - p))) := by
    have h_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ √(sampleMean (fun i : Fin n ↦ X i.1 ω) *
        (1 - sampleMean (fun i : Fin n ↦ X i.1 ω))))
        atTop (𝓝 (√((p : ℝ) * (1 - p)))) := by
      filter_upwards [hb.2.2.2] with ω hω
      have hω' : Tendsto (fun n ↦ sampleMean (fun i : Fin n ↦ X i.1 ω)) atTop (𝓝 (p : ℝ)) :=
        (tendsto_add_atTop_iff_nat 1).mp hω
      exact ((Real.continuous_sqrt.tendsto _).comp
        (hω'.mul (tendsto_const_nhds.sub hω'))).congr (fun _ ↦ rfl)
    exact tendstoInMeasure_of_tendsto_ae (fun n ↦ (hS_m n).aestronglyMeasurable) h_ae
  refine ⟨hstats, fun z hz ↦ ?_⟩
  have hplug := (clt_confidence_interval_plug_in hL2 hvar_pos hind hident hS_m
    (by simpa [hvar0] using hS_lim) hz).2
  refine hplug.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 1; ext ω; simp only [mem_ofPred_eq, mem_Icc, hmean0]
  rw [Real.sqrt_div' _ (Nat.cast_nonneg n), mul_div_assoc]

/-- Bernoulli $n = 400$, $\sum x_i = 136$, $99\%$ confidence interval (`statm.tex:1157–1181`):
$\bar{x} = 0.34$ (the Bernoulli MLE), plug-in half-width
$\Delta = 2.576 \sqrt{0.34 \cdot 0.66 / 400} \in (0.0609, 0.0611)$, endpoints in
$(0.2789, 0.2791)$ and $(0.4009, 0.4011)$ (rounding to $[0.28, 0.40]$), and verification that
`statm.tex:1178` omits the factor `(1 - θ)` on the left-hand side. -/
theorem bernoulli_400_136_plugin_ci {x : Fin 400 → ℕ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hsum : ∑ i : Fin 400, x i = 136) :
    let xbar : ℝ := sampleMean (fun i : Fin 400 ↦ (x i : ℝ))
    let delta : ℝ := (2576 / 1000 : ℝ) * √(xbar * (1 - xbar) / 400)
    xbar = 34 / 100 ∧
      IsMLE bernoulliPMF x (Icc 0 1) (34 / 100) ∧
      delta ∈ Ioo (609 / 10000) (611 / 10000) ∧
      (xbar - delta ∈ Ioo (2789 / 10000) (2791 / 10000) ∧
       xbar + delta ∈ Ioo (4009 / 10000) (4011 / 10000)) ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ, 1 ≤ n →
        θ / (n : ℝ) ≠ θ * (1 - θ) / (n : ℝ)) := by
  have hxbar : sampleMean (fun i : Fin 400 ↦ (x i : ℝ)) = 34 / 100 := by
    rw [sampleMean_apply, Fintype.card_fin]
    have hcast : ∑ i : Fin 400, (x i : ℝ) = 136 := by exact_mod_cast hsum
    rw [hcast]; norm_num
  have hmle : IsMLE bernoulliPMF x (Icc 0 1) (34 / 100) := by
    rw [← hxbar]; exact isMLE_bernoulli hx
  have hrad : (2576 / 1000 : ℝ) ^ 2 * ((34 / 100 : ℝ) * (1 - 34 / 100) / 400) ∈
      Ioo ((609 / 10000 : ℝ) ^ 2) ((611 / 10000 : ℝ) ^ 2) := ⟨by norm_num, by norm_num⟩
  have hdelta_lo : (609 / 10000 : ℝ) <
      (2576 / 1000 : ℝ) * √((34 / 100 : ℝ) * (1 - 34 / 100) / 400) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2576 / 1000),
      ← Real.sqrt_mul (sq_nonneg _), Real.lt_sqrt (by norm_num)]
    exact hrad.1
  have hdelta_hi : (2576 / 1000 : ℝ) * √((34 / 100 : ℝ) * (1 - 34 / 100) / 400) <
      (611 / 10000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2576 / 1000),
      ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_lt' (by norm_num)]
    exact hrad.2
  refine ⟨hxbar, hmle, ?_, ?_, fun θ ⟨hθ0, hθ1⟩ n hn heq ↦ ?_⟩
  · simpa only [hxbar] using show _ ∈ Ioo _ _ from ⟨hdelta_lo, hdelta_hi⟩
  · rw [hxbar]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmul := congrArg (· * (n : ℝ)) heq
    rw [div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne'] at hmul
    have h1sub : 1 - θ = 1 := mul_left_cancel₀ hθ0.ne' (by linarith)
    linarith

/-- Sharp repair for Approach 2 of the $n = 400$, $99\%$ Bernoulli CI (`statm.tex:1197–1199`):
$\varepsilon / \sqrt{\theta(1 - \theta)/400} \ge 2.576$ for all $\theta \in (0, 1)$ iff
$40 \varepsilon \ge 2.576 \iff \varepsilon \ge 0.0644$, giving the worst-case interval
$[0.2756, 0.4044]$ around $\bar{x} = 0.34$. -/
theorem bernoulli_400_worst_case_sharp_ci (ε : ℝ) :
    ((∀ θ ∈ Ioo (0 : ℝ) 1, (2576 / 1000 : ℝ) ≤ ε / √(θ * (1 - θ) / 400)) ↔
        (2576 / 1000 : ℝ) ≤ 40 * ε) ∧
      ((2576 / 1000 : ℝ) ≤ 40 * ε ↔ 644 / 10000 ≤ ε) ∧
      ((34 / 100 : ℝ) - 644 / 10000 = 2756 / 10000 ∧
       (34 / 100 : ℝ) + 644 / 10000 = 4044 / 10000) := by
  have hhalf : ε / √((1 / 2 : ℝ) * (1 - 1 / 2) / 400) = 40 * ε := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) / 400 = (1 / 40 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), one_div, div_inv_eq_mul]
    ring
  have h1 : (∀ θ ∈ Ioo (0 : ℝ) 1, (2576 / 1000 : ℝ) ≤ ε / √(θ * (1 - θ) / 400)) ↔
      (2576 / 1000 : ℝ) ≤ 40 * ε := by
    refine ⟨fun h ↦ ?_, fun h θ ⟨hθ0, hθ1⟩ ↦ ?_⟩
    · have h2 := h (1 / 2) (by norm_num)
      rwa [hhalf] at h2
    · have hprod_pos : 0 < θ * (1 - θ) / 400 :=
        div_pos (mul_pos hθ0 (sub_pos.mpr hθ1)) (by norm_num)
      have hprod_le : θ * (1 - θ) / 400 ≤ (1 / 40 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (θ - 1 / 2)]
      have hsqrt_le : √(θ * (1 - θ) / 400) ≤ 1 / 40 :=
        (Real.sqrt_le_iff).mpr ⟨by norm_num, hprod_le⟩
      have hcmp : 40 * ε ≤ ε / √(θ * (1 - θ) / 400) := by
        rw [show (40 : ℝ) * ε = ε / (1 / 40) by ring]
        exact div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.mpr hprod_pos) hsqrt_le
      exact h.trans hcmp
  exact ⟨h1, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, ⟨by norm_num, by norm_num⟩⟩

/-- **Erratum** (`statm.tex:1197–1199`): forgetting $\sqrt{4} = 2$ in $\sqrt{1 / (4 \cdot 400)}$
turns $40 \varepsilon \ge 2.576$ into $20 \varepsilon \cdot 4 \ge 2.576$, giving
$\varepsilon = 0.0322$ (printed `0.032` and `[0.307, 0.372]`). At $\theta = 1/2$, both `0.0322`
and `0.032` yield $z$-values `< 1.29 < 2.576` with normal coverage strictly below $0.99$. -/
theorem erratum_bernoulli_400_worst_case_ci :
    let θ : ℝ := 1 / 2
    let ε₁ : ℝ := 322 / 10000
    let ε₂ : ℝ := 32 / 1000
    1 / √(θ * (1 - θ) / 400) = 40 ∧ (40 : ℝ) ≠ 20 * 4 ∧
      ε₁ / √(θ * (1 - θ) / 400) = 1288 / 1000 ∧ (1288 / 1000 : ℝ) < 2576 / 1000 ∧
      (gaussianReal 0 1).real {z : ℝ | |z| ≤ ε₁ / √(θ * (1 - θ) / 400)} < 99 / 100 ∧
      ε₂ / √(θ * (1 - θ) / 400) = 128 / 100 ∧ (128 / 100 : ℝ) < 2576 / 1000 ∧
      (gaussianReal 0 1).real {z : ℝ | |z| ≤ ε₂ / √(θ * (1 - θ) / 400)} < 99 / 100 ∧
      ((34 / 100 : ℝ) - ε₂ = 308 / 1000 ∧ (308 / 1000 : ℝ) ≠ 307 / 1000) := by
  dsimp only
  have hden : √((1 / 2 : ℝ) * (1 - 1 / 2) / 400) = 1 / 40 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) / 400 = (1 / 40 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hcdf_1959 := normalCritical_005_bounds.2.2.1
  have hcov_1 :
      (gaussianReal 0 1).real {z : ℝ | |z| ≤ (322 / 10000 : ℝ) / (1 / 40)} < 99 / 100 := by
    rw [show (322 / 10000 : ℝ) / (1 / 40) = 1288 / 1000 by norm_num,
      gaussianReal_abs_le_eq (by norm_num)]
    have hlt := stdNormalCDF_strictMono (by norm_num : (1288 / 1000 : ℝ) < 1959 / 1000)
    linarith
  have hcov_2 :
      (gaussianReal 0 1).real {z : ℝ | |z| ≤ (32 / 1000 : ℝ) / (1 / 40)} < 99 / 100 := by
    rw [show (32 / 1000 : ℝ) / (1 / 40) = 128 / 100 by norm_num,
      gaussianReal_abs_le_eq (by norm_num)]
    have hlt := stdNormalCDF_strictMono (by norm_num : (128 / 100 : ℝ) < 1959 / 1000)
    linarith
  rw [hden]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hcov_1,
    by norm_num, by norm_num, hcov_2, ⟨by norm_num, by norm_num⟩⟩

end BernoulliCI

/-! ### 4. Polling Sample Size `n` and Erratum (`statm.tex:1204–1235`) -/

section PollingSampleSize

/-- Sharp polling sample-size equivalence (`statm.tex:1204–1235`): for $n \ge 1$, requiring
$0.01 / \sqrt{p(1 - p) / n} \ge 1.96$ for all $p \in (0, 1)$ is equivalent to
$0.01 \cdot (2 \sqrt{n}) \ge 1.96 \iff n \ge (1.96 / (2 \cdot 0.01))^2 = 98^2 = 9604$, while
Chebyshev's inequality requires $n \ge 1 / (4 \cdot 0.01^2 \cdot 0.05) = 50000$. -/
theorem polling_sample_size_sharp_iff (n : ℕ) (hn : 1 ≤ n) :
    ((∀ p ∈ Ioo (0 : ℝ) 1, (196 / 100 : ℝ) ≤ (1 / 100 : ℝ) / √(p * (1 - p) / (n : ℝ))) ↔
        (196 / 100 : ℝ) ≤ (1 / 100 : ℝ) * (2 * √(n : ℝ))) ∧
      ((196 / 100 : ℝ) ≤ (1 / 100 : ℝ) * (2 * √(n : ℝ)) ↔
        ((196 / 100 : ℝ) / (2 * (1 / 100))) ^ 2 ≤ (n : ℝ)) ∧
      ((196 / 100 : ℝ) / (2 * (1 / 100))) ^ 2 = (98 : ℝ) ^ 2 ∧
      (98 : ℝ) ^ 2 = 9604 ∧
      (((196 / 100 : ℝ) / (2 * (1 / 100))) ^ 2 ≤ (n : ℝ) ↔ 9604 ≤ n) ∧
      (1 / (4 * (n : ℝ) * (1 / 100) ^ 2) ≤ 1 / 20 ↔ 50000 ≤ n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hhalf : √((1 / 2 : ℝ) * (1 - 1 / 2) / (n : ℝ)) = 1 / (2 * √(n : ℝ)) := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) / (n : ℝ) = 1 / (4 * (n : ℝ)) by ring,
      Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : (∀ p ∈ Ioo (0 : ℝ) 1, (196 / 100 : ℝ) ≤ (1 / 100 : ℝ) / √(p * (1 - p) / (n : ℝ))) ↔
      (196 / 100 : ℝ) ≤ (1 / 100 : ℝ) * (2 * √(n : ℝ)) := by
    refine ⟨fun h ↦ ?_, fun h p ⟨hp0, hp1⟩ ↦ ?_⟩
    · have h2 := h (1 / 2) (by norm_num)
      rw [hhalf, div_div_eq_mul_div, div_one] at h2
      exact h2
    · have hprod_pos : 0 < p * (1 - p) / (n : ℝ) :=
        div_pos (mul_pos hp0 (sub_pos.mpr hp1)) hn_pos
      have hprod_le : p * (1 - p) / (n : ℝ) ≤ 1 / (4 * (n : ℝ)) := by
        have hp_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
        rw [div_le_div_iff₀ hn_pos (by positivity)]
        nlinarith
      have hsqrt_le : √(p * (1 - p) / (n : ℝ)) ≤ 1 / (2 * √(n : ℝ)) := by
        rw [← hhalf]
        exact Real.sqrt_le_sqrt (hprod_le.trans_eq (by ring))
      have hcmp : (1 / 100 : ℝ) * (2 * √(n : ℝ)) ≤ (1 / 100 : ℝ) / √(p * (1 - p) / (n : ℝ)) := by
        rw [show (1 / 100 : ℝ) * (2 * √(n : ℝ)) = (1 / 100 : ℝ) / (1 / (2 * √(n : ℝ))) by
          rw [div_div_eq_mul_div, div_one]]
        exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hprod_pos) hsqrt_le
      exact h.trans hcmp
  have h2 : (196 / 100 : ℝ) ≤ (1 / 100 : ℝ) * (2 * √(n : ℝ)) ↔
      ((196 / 100 : ℝ) / (2 * (1 / 100))) ^ 2 ≤ (n : ℝ) := by
    rw [show (1 / 100 : ℝ) * (2 * √(n : ℝ)) = (2 * (1 / 100)) * √(n : ℝ) by ring,
      ← div_le_iff₀' (by norm_num : (0 : ℝ) < 2 * (1 / 100)),
      Real.le_sqrt' (by norm_num)]
  have h3 : ((196 / 100 : ℝ) / (2 * (1 / 100))) ^ 2 ≤ (n : ℝ) ↔ 9604 ≤ n := by
    rw [show ((196 / 100 : ℝ) / (2 * (1 / 100))) ^ 2 = ((9604 : ℕ) : ℝ) by norm_num, Nat.cast_le]
  have hcheb : 1 / (4 * (n : ℝ) * (1 / 100) ^ 2) ≤ 1 / 20 ↔ 50000 ≤ n := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    constructor <;> intro h
    · norm_num at h; exact_mod_cast (by linarith : (50000 : ℝ) ≤ (n : ℝ))
    · have : (50000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      norm_num; linarith
  exact ⟨h1, h2, by norm_num, by norm_num, h3, hcheb⟩

/-- **Erratum** (`statm.tex:1231–1232`): the paper drops $\sqrt{\cdot}$ on $1/4$ in the
intermediate formula, writing $(1.96 / 0.01 \cdot 1/4)^2 = 9604$, which actually equals
$49^2 = 2401 \ne 9604$; moreover $n = 2401$ fails the $95\%$ margin condition at $p = 1/2$,
giving $z = 0.98 < 1.96$ and normal coverage strictly below $0.95$. -/
theorem erratum_polling_sample_size_formula :
    ((196 / 100 : ℝ) / (1 / 100) * (1 / 4)) ^ 2 = 2401 ∧
      ((196 / 100 : ℝ) / (1 / 100) * (1 / 4)) ^ 2 ≠ 9604 ∧
      (1 / 100 : ℝ) / √((1 / 2 : ℝ) * (1 - 1 / 2) / (2401 : ℝ)) = 98 / 100 ∧
      (98 / 100 : ℝ) < 196 / 100 ∧
      (gaussianReal 0 1).real {z : ℝ | |z| ≤ 98 / 100} < 95 / 100 := by
  have hsqrt : √((1 / 2 : ℝ) * (1 - 1 / 2) / (2401 : ℝ)) = 1 / 98 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) / (2401 : ℝ) = (1 / 98 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hcov : (gaussianReal 0 1).real {z : ℝ | |z| ≤ 98 / 100} < 95 / 100 := by
    rw [gaussianReal_abs_le_eq (by norm_num)]
    have hlt := stdNormalCDF_strictMono (by norm_num : (98 / 100 : ℝ) < 1959 / 1000)
    linarith [normalCritical_005_bounds.2.2.1]
  rw [hsqrt]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hcov⟩

end PollingSampleSize

/-! ### 5. Hypothesis Testing, Type I Error, Magician's Coin, and 2024 Poll -/

section HypothesisTesting

/-- Outcome of a frequentist hypothesis test (`statm.tex:1285, 1322, 1390–1395`):
either reject the null hypothesis $H_0$ or fail to reject $H_0$. -/
inductive HypothesisDecision : Type
  | rejectNull
  | failToRejectNull
  deriving DecidableEq, Repr

/-- Decision rule comparing a `p`-value against significance level `α` (`statm.tex:1392–1393`):
reject $H_0$ when `pValue < α`, and fail to reject $H_0$ otherwise. -/
noncomputable def pValueDecision (pValue α : ℝ) : HypothesisDecision :=
  if pValue < α then .rejectNull else .failToRejectNull

/-- Definitional unfolding of `pValueDecision`. -/
theorem pValueDecision_def : pValueDecision = fun pValue α ↦
    if pValue < α then HypothesisDecision.rejectNull else HypothesisDecision.failToRejectNull :=
  by rfl

/-- Pointwise evaluation of `pValueDecision`. -/
@[simp] theorem pValueDecision_apply (pValue α : ℝ) :
    pValueDecision pValue α =
      if pValue < α then HypothesisDecision.rejectNull else HypothesisDecision.failToRejectNull :=
  by rfl

/-- Equivalence characterizing rejection of $H_0$. -/
theorem pValueDecision_eq_rejectNull_iff (pValue α : ℝ) :
    pValueDecision pValue α = .rejectNull ↔ pValue < α := by
  rw [pValueDecision_apply]; split_ifs <;> simp [*]

/-- Equivalence characterizing failure to reject $H_0$. -/
theorem pValueDecision_eq_failToRejectNull_iff (pValue α : ℝ) :
    pValueDecision pValue α = .failToRejectNull ↔ α ≤ pValue := by
  rw [pValueDecision_apply]; split_ifs with h
  · simp [not_le.mpr h]
  · simp [not_lt.mp h]

/-- Right-tailed $p$-value $P_0(T \ge t)$ under null probability measure `P₀`. -/
noncomputable def rightTailedPValue {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (T : Ω → ℝ) (t : ℝ) : ℝ :=
  P₀.real {ω | t ≤ T ω}

/-- Definitional unfolding of `rightTailedPValue`. -/
theorem rightTailedPValue_def {Ω : Type*} [MeasurableSpace Ω] :
    (rightTailedPValue : Measure Ω → (Ω → ℝ) → ℝ → ℝ) =
      fun P₀ T t ↦ P₀.real {ω | t ≤ T ω} := by rfl

/-- Pointwise evaluation of `rightTailedPValue`. -/
@[simp] theorem rightTailedPValue_apply {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (T : Ω → ℝ) (t : ℝ) :
    rightTailedPValue P₀ T t = P₀.real {ω | t ≤ T ω} := by rfl

/-- Left-tailed $p$-value $P_0(T \le t)$ under null probability measure `P₀`. -/
noncomputable def leftTailedPValue {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (T : Ω → ℝ) (t : ℝ) : ℝ :=
  P₀.real {ω | T ω ≤ t}

/-- Definitional unfolding of `leftTailedPValue`. -/
theorem leftTailedPValue_def {Ω : Type*} [MeasurableSpace Ω] :
    (leftTailedPValue : Measure Ω → (Ω → ℝ) → ℝ → ℝ) =
      fun P₀ T t ↦ P₀.real {ω | T ω ≤ t} := by rfl

/-- Pointwise evaluation of `leftTailedPValue`. -/
@[simp] theorem leftTailedPValue_apply {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (T : Ω → ℝ) (t : ℝ) :
    leftTailedPValue P₀ T t = P₀.real {ω | T ω ≤ t} := by rfl

/-- Two-tailed $p$-value $P_0(|T| \ge |t|)$ under null probability measure `P₀`. -/
noncomputable def twoTailedPValue {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (T : Ω → ℝ) (t : ℝ) : ℝ :=
  P₀.real {ω | |t| ≤ |T ω|}

/-- Definitional unfolding of `twoTailedPValue`. -/
theorem twoTailedPValue_def {Ω : Type*} [MeasurableSpace Ω] :
    (twoTailedPValue : Measure Ω → (Ω → ℝ) → ℝ → ℝ) =
      fun P₀ T t ↦ P₀.real {ω | |t| ≤ |T ω|} := by rfl

/-- Pointwise evaluation of `twoTailedPValue`. -/
@[simp] theorem twoTailedPValue_apply {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) (T : Ω → ℝ) (t : ℝ) :
    twoTailedPValue P₀ T t = P₀.real {ω | |t| ≤ |T ω|} := by rfl

/-- Right-tailed standard normal $p$-value $P(Z \ge z) = Q(z) = 1 - \Phi(z)$. -/
noncomputable def normalRightPValue (z : ℝ) : ℝ := gaussianQ z

/-- Definitional unfolding of `normalRightPValue`. -/
theorem normalRightPValue_def : normalRightPValue = gaussianQ := by rfl

/-- Pointwise evaluation of `normalRightPValue`. -/
@[simp] theorem normalRightPValue_apply (z : ℝ) : normalRightPValue z = gaussianQ z := by rfl

/-- Two-tailed standard normal $p$-value $P(|Z| \ge |z|) = 2 Q(|z|)$. -/
noncomputable def normalTwoTailedPValue (z : ℝ) : ℝ := 2 * gaussianQ |z|

/-- Definitional unfolding of `normalTwoTailedPValue`. -/
theorem normalTwoTailedPValue_def : normalTwoTailedPValue = fun z ↦ 2 * gaussianQ |z| := by rfl

/-- Pointwise evaluation of `normalTwoTailedPValue`. -/
@[simp] theorem normalTwoTailedPValue_apply (z : ℝ) :
    normalTwoTailedPValue z = 2 * gaussianQ |z| := by rfl

/-- Under `gaussianReal 0 1`, `rightTailedPValue` equals `normalRightPValue`, and `twoTailedPValue`
equals `normalTwoTailedPValue`. -/
theorem gaussianReal_pValue_eq (z : ℝ) :
    rightTailedPValue (gaussianReal 0 1) id z = normalRightPValue z ∧
      twoTailedPValue (gaussianReal 0 1) id z = normalTwoTailedPValue z := by
  have hsing : (gaussianReal 0 1) {z} = 0 := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton z
  have hright : (gaussianReal 0 1).real (Ici z) = gaussianQ z := by
    rw [← Ioi_union_left,
      measureReal_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton z),
      measureReal_def (s := {z}), hsing, ENNReal.toReal_zero, add_zero,
      gaussianQ_eq_measureReal_Ioi]
  have htwo : (gaussianReal 0 1).real {x : ℝ | |z| ≤ |x|} = 2 * gaussianQ |z| := by
    have hsing_abs : (gaussianReal 0 1) {x : ℝ | |x| = |z|} = 0 := by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      have hsub : {x : ℝ | |x| = |z|} ⊆ {|z|, -|z|} := by
        intro x (hx : |x| = |z|)
        simp only [mem_insert_iff, mem_singleton_iff]
        rcases abs_cases x with ⟨hax, _⟩ | ⟨hax, _⟩ <;> [left; right] <;> linarith
      refine measure_mono_null hsub ?_
      rw [← Set.singleton_union]
      exact measure_union_null (measure_singleton _) (measure_singleton _)
    have heq : {x : ℝ | |z| ≤ |x|} = {x : ℝ | |z| < |x|} ∪ {x : ℝ | |x| = |z|} := by
      ext x; simp [le_iff_lt_or_eq, eq_comm]
    have hdisj : Disjoint {x : ℝ | |z| < |x|} {x : ℝ | |x| = |z|} :=
      Set.disjoint_left.mpr fun x (h1 : |z| < |x|) (h2 : |x| = |z|) ↦ h1.ne' h2
    have hm : MeasurableSet {x : ℝ | |x| = |z|} :=
      (measurableSet_singleton |z|).preimage continuous_abs.measurable
    rw [heq, measureReal_union hdisj hm, measureReal_def (s := {x : ℝ | |x| = |z|}), hsing_abs,
      ENNReal.toReal_zero, add_zero, (gaussianReal_abs_gt_eq (abs_nonneg z)).2]
  exact ⟨hright, htwo⟩

/-- **Type I error control for right-tailed p-values**: for ANY probability measure `P₀`, any
measurable statistic `T : Ω → ℝ`, and any significance level `α ≥ 0`,
$P_0(\text{rightTailedPValue}(P_0, T, T(\omega)) < \alpha) \le \alpha$. -/
theorem rightTailedPValue_typeI_error_le {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    [IsProbabilityMeasure P₀] {T : Ω → ℝ} (hT : AEMeasurable T P₀) {α : ℝ} (hα : 0 ≤ α) :
    P₀.real {ω | rightTailedPValue P₀ T (T ω) < α} ≤ α := by
  let μ : Measure ℝ := P₀.map T
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hT).mpr ‹_›
  let F : ℝ → ℝ := fun t ↦ μ.real (Ici t)
  have hF_anti : Antitone F := fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)
  have hF_eq : ∀ t : ℝ, rightTailedPValue P₀ T t = F t := fun t ↦ by
    rw [rightTailedPValue_apply, show {ω | t ≤ T ω} = T ⁻¹' Ici t from rfl,
      ← map_measureReal_apply_of_aemeasurable hT measurableSet_Ici]
  simp_rw [hF_eq]
  let S : Set ℝ := {t : ℝ | F t < α}
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · have hpre : {ω | F (T ω) < α} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hmem; have hmemS : T ω ∈ S := hmem; rw [hS_empty] at hmemS; exact notMem_empty _ hmemS
    rw [hpre, measureReal_empty]; exact hα
  · by_cases hα1 : 1 ≤ α
    · exact measureReal_le_one.trans hα1
    · push Not at hα1
      have hlim_Ici : Tendsto (fun n : ℕ ↦ F (-(n : ℝ))) atTop (𝓝 1) := by
        have hinc : Monotone (fun n : ℕ ↦ Ici (-(n : ℝ))) := fun a b hab ↦
          Ici_subset_Ici.mpr (neg_le_neg (Nat.cast_le.mpr hab))
        have hu : ⋃ n : ℕ, Ici (-(n : ℝ)) = univ := by
          ext x; simp only [mem_iUnion, mem_Ici, mem_univ, iff_true]
          obtain ⟨n, hn⟩ := exists_nat_ge (-x)
          exact ⟨n, by linarith⟩
        have ht := tendsto_measure_iUnion_atTop (μ := μ) hinc
        rw [hu, measure_univ] at ht
        simpa [F, measureReal_def, Function.comp_def] using
          (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
      obtain ⟨N, hN⟩ := (hlim_Ici.eventually (Ioi_mem_nhds hα1)).exists
      have hbdd : BddBelow S := ⟨-(N : ℝ), fun t (ht : F t < α) ↦ by
        by_contra hlt; push Not at hlt
        exact absurd ((hF_anti hlt.le).trans_lt ht) (not_lt.mpr hN.le)⟩
      set c : ℝ := sInf S
      have hS_upper : ∀ {x y}, x ∈ S → x ≤ y → y ∈ S := fun hx hxy ↦ (hF_anti hxy).trans_lt hx
      have hS_sub : S = Ici c ∨ S = Ioi c := by
        by_cases hc : c ∈ S
        · left; ext x
          exact ⟨fun hx ↦ csInf_le hbdd hx, fun hx ↦ hS_upper hc hx⟩
        · right; ext x
          refine ⟨fun hx ↦ lt_of_le_of_ne (csInf_le hbdd hx) (fun hxc ↦ hc (hxc ▸ hx)),
            fun hx ↦ ?_⟩
          obtain ⟨y, hyS, hyx⟩ := exists_lt_of_csInf_lt hS_ne hx
          exact hS_upper hyS hyx.le
      have hS_meas : MeasurableSet S := by
        rcases hS_sub with h | h <;> rw [h] <;> [exact measurableSet_Ici; exact measurableSet_Ioi]
      rw [show {ω | F (T ω) < α} = T ⁻¹' S from rfl,
        ← map_measureReal_apply_of_aemeasurable hT hS_meas]
      rcases hS_sub with h | h
      · rw [h]; exact (show c ∈ S from by rw [h]; exact Set.self_mem_Ici).le
      · rw [h]
        have hu : Ioi c = ⋃ n : ℕ, Ici (c + 1 / ((n : ℝ) + 1)) := by
          ext x; simp only [mem_Ioi, mem_iUnion, mem_Ici]
          refine ⟨fun hx ↦ ?_,
            fun ⟨n, hn⟩ ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
          exact ⟨n, by linarith⟩
        have hinc : Monotone (fun n : ℕ ↦ Ici (c + 1 / ((n : ℝ) + 1))) := by
          intro a b hab
          refine Ici_subset_Ici.mpr (add_le_add_right (one_div_le_one_div_of_le
            (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)) c)
        have ht := tendsto_measure_iUnion_atTop (μ := μ) hinc
        rw [← hu] at ht
        refine le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ (Ioi c))).comp ht)
          (Eventually.of_forall fun n ↦ ?_)
        have hmem : c + 1 / ((n : ℝ) + 1) ∈ S := by
          rw [h]; simp only [mem_Ioi]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        exact hmem.le

/-- **Type I error control for left-tailed p-values**. -/
theorem leftTailedPValue_typeI_error_le {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    [IsProbabilityMeasure P₀] {T : Ω → ℝ} (hT : AEMeasurable T P₀) {α : ℝ} (hα : 0 ≤ α) :
    P₀.real {ω | leftTailedPValue P₀ T (T ω) < α} ≤ α := by
  have hset : {ω | leftTailedPValue P₀ T (T ω) < α} =
      {ω | rightTailedPValue P₀ (-T) ((-T) ω) < α} := by
    ext ω; simp only [mem_ofPred_eq, leftTailedPValue_apply, rightTailedPValue_apply,
      Pi.neg_apply, neg_le_neg_iff]
  rw [hset]
  exact rightTailedPValue_typeI_error_le P₀ hT.neg hα

/-- **Type I error control for two-tailed p-values**. -/
theorem twoTailedPValue_typeI_error_le {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    [IsProbabilityMeasure P₀] {T : Ω → ℝ} (hT : AEMeasurable T P₀) {α : ℝ} (hα : 0 ≤ α) :
    P₀.real {ω | twoTailedPValue P₀ T (T ω) < α} ≤ α := by
  have hset : {ω | twoTailedPValue P₀ T (T ω) < α} =
      {ω | rightTailedPValue P₀ (abs ∘ T) ((abs ∘ T) ω) < α} := by
    ext ω; simp only [mem_ofPred_eq, twoTailedPValue_apply, rightTailedPValue_apply,
      Function.comp_apply]
  rw [hset]
  exact rightTailedPValue_typeI_error_le P₀ (continuous_abs.measurable.comp_aemeasurable hT) hα

/-- Exact Type I error `α` for normal right-tailed and two-tailed p-values when `Z ~ N(0, 1)`
and `α ∈ (0, 1)`. -/
theorem normal_pValue_typeI_error_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    P.real {ω | normalRightPValue (Z ω) < α} = α ∧
      P.real {ω | normalTwoTailedPValue (Z ω) < α} = α := by
  have h1 : P.real {ω | normalRightPValue (Z ω) < α} = α := by
    let q : ℝ := (gaussianReal 0 1).quantile (1 - α)
    have hset : {ω | normalRightPValue (Z ω) < α} = {ω | q < Z ω} := by
      ext ω
      simp only [mem_ofPred_eq, normalRightPValue_apply, gaussianQ_eq_one_sub_cdf]
      rw [Measure.quantile_lt_iff (gaussianReal 0 1) stdNormalCDF_continuous
        (stdNormalCDF_strictMono.strictMonoOn _) (by linarith [hα.2]) (by linarith [hα.1])]
      constructor <;> intro h <;> linarith
    rw [hset, show {ω | q < Z ω} = Z ⁻¹' Ioi q from rfl,
      ← map_measureReal_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioi,
      hZ.map_eq, ← gaussianQ_eq_measureReal_Ioi, gaussianQ_eq_one_sub_cdf,
      Measure.cdf_quantile (gaussianReal 0 1) stdNormalCDF_continuous
        (by linarith [hα.2]) (by linarith [hα.1])]
    ring
  have h2 : P.real {ω | normalTwoTailedPValue (Z ω) < α} = α := by
    have hset : {ω | normalTwoTailedPValue (Z ω) < α} = {ω | normalCritical α < |Z ω|} := by
      ext ω
      simp only [mem_ofPred_eq, normalTwoTailedPValue_apply, gaussianQ_eq_one_sub_cdf,
        normalCritical_apply]
      rw [Measure.quantile_lt_iff (gaussianReal 0 1) stdNormalCDF_continuous
        (stdNormalCDF_strictMono.strictMonoOn _) (by linarith [hα.2]) (by linarith [hα.1])]
      constructor <;> intro h <;> linarith
    rw [hset]
    exact hZ.measureReal_normalCritical_lt_abs hα
  exact ⟨h1, h2⟩

/-- Magician's fair coin example (`statm.tex:1288–1314`): for $X \sim \mathrm{Bin}(100, 1/2)$,
$P(X \ge 99) = \binom{100}{99}(1/2)^{100} + \binom{100}{100}(1/2)^{100} = 101 / 2^{100} < 10^{-28}$,
leading to rejection of $H_0: p = 1/2$ at $\alpha = 0.01$ and $\alpha = 0.05$. -/
theorem magician_fair_coin_test :
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    Bin(100, half).real {k : ℕ | 99 ≤ k} =
        ((100 : ℕ).choose 99 : ℝ) * (1 / 2 : ℝ) ^ 99 * (1 / 2 : ℝ) ^ 1 +
        ((100 : ℕ).choose 100 : ℝ) * (1 / 2 : ℝ) ^ 100 * (1 / 2 : ℝ) ^ 0 ∧
      Bin(100, half).real {k : ℕ | 99 ≤ k} = 101 / (2 : ℝ) ^ 100 ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ},
        HasLaw X Bin(ℝ, 100, half) P → rightTailedPValue P X 99 = 101 / (2 : ℝ) ^ 100) ∧
      (101 : ℝ) / (2 : ℝ) ^ 100 < (10 : ℝ) ^ (-28 : ℤ) ∧
      (101 : ℝ) / (2 : ℝ) ^ 100 < 1 / 100 ∧
      pValueDecision (101 / (2 : ℝ) ^ 100) (1 / 100) = .rejectNull ∧
      pValueDecision (101 / (2 : ℝ) ^ 100) (1 / 20) = .rejectNull := by
  intro half
  have h100 : Bin(100, half).real {k : ℕ | 99 ≤ k} =
      Bin(100, half).real {99} + Bin(100, half).real {100} := by
    have hsplit : {k : ℕ | 99 ≤ k} = ({99} ∪ {100}) ∪ {k : ℕ | 101 ≤ k} := by
      ext k; simp only [mem_ofPred_eq, mem_union, mem_singleton_iff]; omega
    have hnull : Bin(100, half) {k : ℕ | 101 ≤ k} = 0 := by
      rw [show {k : ℕ | 101 ≤ k} = {k : ℕ | ¬(k ≤ 100)} from by
        ext k; simp only [mem_ofPred_eq]; omega, ← ae_iff]
      filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(100, half)))] with k hk
      exact hk
    have hdisj1 : Disjoint ({99} ∪ {100} : Set ℕ) {k : ℕ | 101 ≤ k} :=
      Set.disjoint_left.mpr fun k hk1 (hk2 : 101 ≤ k) ↦ by rcases hk1 with rfl | rfl <;> omega
    have hdisj2 : Disjoint ({99} : Set ℕ) {100} := by simp
    rw [hsplit, measureReal_union hdisj1 (measurableSet_Ici (a := (101 : ℕ))),
      measureReal_union hdisj2 (measurableSet_singleton 100),
      measureReal_def (s := {k : ℕ | 101 ≤ k}), hnull, ENNReal.toReal_zero, add_zero]
  have h99 : Bin(100, half).real {99} =
      ((100 : ℕ).choose 99 : ℝ) * (1 / 2 : ℝ) ^ 99 * (1 / 2 : ℝ) ^ 1 := by
    rw [(binomial_pmf_eq 100 99 half).1]; norm_num [half]
  have h100_mass : Bin(100, half).real {100} =
      ((100 : ℕ).choose 100 : ℝ) * (1 / 2 : ℝ) ^ 100 * (1 / 2 : ℝ) ^ 0 := by
    rw [(binomial_pmf_eq 100 100 half).1]; norm_num [half]
  have hcomb : ((100 : ℕ).choose 99 : ℝ) * (1 / 2 : ℝ) ^ 99 * (1 / 2 : ℝ) ^ 1 +
      ((100 : ℕ).choose 100 : ℝ) * (1 / 2 : ℝ) ^ 100 * (1 / 2 : ℝ) ^ 0 = 101 / (2 : ℝ) ^ 100 := by
    norm_num [Nat.choose_symm (by norm_num : 99 ≤ 100)]
  have hlt28 : (101 : ℝ) / (2 : ℝ) ^ 100 < (10 : ℝ) ^ (-28 : ℤ) := by norm_num
  have hlt01 : (101 : ℝ) / (2 : ℝ) ^ 100 < 1 / 100 := by norm_num
  refine ⟨by rw [h100, h99, h100_mass], by rw [h100, h99, h100_mass, hcomb],
    fun {Ω} _ P X hX ↦ ?_, hlt28, hlt01, (pValueDecision_eq_rejectNull_iff _ _).mpr hlt01,
    (pValueDecision_eq_rejectNull_iff _ _).mpr (hlt01.trans (by norm_num))⟩
  rw [rightTailedPValue_apply, show {ω | (99 : ℝ) ≤ X ω} = X ⁻¹' Ici 99 from rfl,
    ← map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici, hX.map_eq,
    show Bin(ℝ, 100, half) = Bin(100, half).map (Nat.cast : ℕ → ℝ) from rfl,
    map_measureReal_apply Measurable.of_discrete measurableSet_Ici]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Ici 99 = {k : ℕ | 99 ≤ k} := by
    ext k; simp only [mem_preimage, mem_Ici, mem_ofPred_eq]; exact_mod_cast Iff.rfl
  rw [hpre, h100, h99, h100_mass, hcomb]

/-- Two-sided fair-coin test $H_0: p = 1 / 2$ vs $H_a: p \ne 1 / 2$ (`statm.tex:1316–1323`):
Type I error of $|X - n / 2|$ is controlled at level $\alpha \ge 0$, and the test rejects iff
`twoTailedPValue < α`. -/
theorem fair_coin_two_sided_test (n x : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let T : ℕ → ℝ := fun k ↦ (k : ℝ) - (n : ℝ) / 2
    twoTailedPValue Bin(n, half) T (T x) =
        Bin(n, half).real {k : ℕ | |(x : ℝ) - (n : ℝ) / 2| ≤ |(k : ℝ) - (n : ℝ) / 2|} ∧
      Bin(n, half).real {k : ℕ | twoTailedPValue Bin(n, half) T (T k) < α} ≤ α ∧
      (pValueDecision (twoTailedPValue Bin(n, half) T (T x)) α = .rejectNull ↔
        twoTailedPValue Bin(n, half) T (T x) < α) ∧
      (α ≤ twoTailedPValue Bin(n, half) T (T x) →
        pValueDecision (twoTailedPValue Bin(n, half) T (T x)) α = .failToRejectNull) := by
  intro half T
  refine ⟨by rfl,
    twoTailedPValue_typeI_error_le Bin(n, half) Measurable.of_discrete.aemeasurable hα,
    pValueDecision_eq_rejectNull_iff _ _, fun h ↦
    (pValueDecision_eq_failToRejectNull_iff _ _).mpr h⟩

/-- 2024 Poll example (`n = 137`, `∑ x_i = 131`, $H_0: p = 3/4$, $\alpha = 0.01$,
`statm.tex:1397–1430`): sample mean $\bar{x} = 131 / 137 \in (0.956, 0.957)$, null mean $3/4$,
null variance $3 / 2192$, standard error $\sqrt{411} / 548 \in (0.03699, 0.03701)$,
exact $z$-statistic $113 / \sqrt{411} \in (5.573, 5.574) > 5.57$, and normal $p$-value
$< 10^{-5} < 0.01$ confirming rejection of $H_0$. -/
theorem poll_2024_sample_and_null_stats {x : Fin 137 → ℕ} (hsum : ∑ i : Fin 137, x i = 131) :
    let threeFourths : I := ⟨3 / 4, by norm_num, by norm_num⟩
    let xbar : ℝ := sampleMean (fun i : Fin 137 ↦ (x i : ℝ))
    let se : ℝ := √((3 / 4 : ℝ) * (1 - 3 / 4) / 137)
    let z : ℝ := (xbar - 3 / 4) / se
    xbar = 131 / 137 ∧ xbar ∈ Ioo (956 / 1000 : ℝ) (957 / 1000) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {X : Fin 137 → Ω → ℝ}, iIndepFun X P →
        (∀ i, HasLaw (X i) Ber((1 : ℝ), 0, threeFourths) P) →
          P[fun ω ↦ sampleMean (fun i ↦ X i ω)] = 3 / 4 ∧
          Var[fun ω ↦ sampleMean (fun i ↦ X i ω); P] = 3 / 2192) ∧
      se = √411 / 548 ∧ se ∈ Ioo (3699 / 100000 : ℝ) (3701 / 100000) ∧
      z = 113 / √411 ∧ z ∈ Ioo (5573 / 1000 : ℝ) (5574 / 1000) ∧ (557 / 100 : ℝ) < z ∧
      normalRightPValue z < (10 : ℝ) ^ (-5 : ℤ) ∧ normalRightPValue z < 1 / 100 ∧
      pValueDecision (normalRightPValue z) (1 / 100) = .rejectNull := by
  intro threeFourths xbar se z
  have hxbar : xbar = 131 / 137 := by
    simp only [xbar, sampleMean_apply, Fintype.card_fin]
    have hcast : ∑ i : Fin 137, (x i : ℝ) = 131 := by exact_mod_cast hsum
    rw [hcast]; norm_num
  have hse_eq : se = √411 / 548 := by
    simp only [se]
    rw [show (3 / 4 : ℝ) * (1 - 3 / 4) / 137 = 411 / 548 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hse_lo : (3699 / 100000 : ℝ) < se := by
    rw [hse_eq, lt_div_iff₀ (by norm_num : (0 : ℝ) < 548), Real.lt_sqrt (by norm_num)]; norm_num
  have hse_hi : se < (3701 / 100000 : ℝ) := by
    rw [hse_eq, div_lt_iff₀ (by norm_num : (0 : ℝ) < 548), Real.sqrt_lt' (by norm_num)]; norm_num
  have hz_eq : z = 113 / √411 := by
    simp only [z, hxbar, hse_eq]
    rw [show (131 / 137 : ℝ) - 3 / 4 = 113 / 548 by norm_num]
    field_simp
  have hz_lo : (5573 / 1000 : ℝ) < z := by
    rw [hz_eq, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)),
      ← lt_div_iff₀' (by norm_num : (0 : ℝ) < 5573 / 1000), Real.sqrt_lt' (by norm_num)]
    norm_num
  have hz_hi : z < (5574 / 1000 : ℝ) := by
    rw [hz_eq, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num)),
      ← div_lt_iff₀' (by norm_num : (0 : ℝ) < 5574 / 1000), Real.lt_sqrt (by norm_num)]
    norm_num
  have hpv_lt5 : normalRightPValue z < (10 : ℝ) ^ (-5 : ℤ) := by
    have hexp_lt : Real.exp (-z ^ 2 / 2) < Real.exp (-15) := by
      refine Real.exp_lt_exp.mpr ?_
      rw [hz_eq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hexp3 : (10 : ℝ) < Real.exp 3 := by
      have h := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hexp15 : (50000 : ℝ) < Real.exp 15 := by
      rw [show (15 : ℝ) = (5 : ℕ) * 3 by norm_num, Real.exp_nat_mul]
      exact lt_trans (by norm_num) (pow_lt_pow_left₀ hexp3 (by norm_num) (by norm_num))
    have hinv : Real.exp (-15) < 1 / 50000 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hexp15
    calc
      normalRightPValue z = gaussianQ z := rfl
      _ < 1 / 2 * Real.exp (-z ^ 2 / 2) :=
        gaussianQ_lt_half_mul_exp_neg_sq_div_two (lt_trans (by norm_num) hz_lo)
      _ < 1 / 2 * Real.exp (-15) := by gcongr
      _ < 1 / 2 * (1 / 50000) := by gcongr
      _ = (10 : ℝ) ^ (-5 : ℤ) := by norm_num
  have hpv_lt01 : normalRightPValue z < 1 / 100 := hpv_lt5.trans (by norm_num)
  refine ⟨hxbar, ⟨by rw [hxbar]; norm_num, by rw [hxbar]; norm_num⟩,
    fun {Ω} _ P _ X hind h_law ↦ ?_, hse_eq, ⟨hse_lo, hse_hi⟩, hz_eq, ⟨hz_lo, hz_hi⟩,
    lt_trans (by norm_num) hz_lo, hpv_lt5, hpv_lt01,
    (pValueDecision_eq_rejectNull_iff _ _).mpr hpv_lt01⟩
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨(h_law i).aemeasurable, (h_law 0).aemeasurable, (h_law i).map_eq.trans (h_law 0).map_eq.symm⟩
  have hL2 : MemLp (X 0) 2 P := (h_law 0).memLp ((memLp_two_iff_integrable_sq
    aestronglyMeasurable_id).mpr (integrable_bernoulliMeasure _ _ _ _))
  have hm := integral_sampleMean_of_identDistrib 0 hident (hL2.integrable one_le_two)
  rw [TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (h_law 0)] at hm
  have hv := variance_sampleMean_eq_div 0 hind hident hL2
  rw [TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (h_law 0), Fintype.card_fin] at hv
  refine ⟨by simpa [threeFourths] using hm, ?_⟩
  rw [hv]; norm_num [threeFourths]

/-- Exact finite-sample Binomial tail bound for the 2024 poll (`statm.tex:1397–1430`):
under $H_0: X \sim \mathrm{Bin}(137, 3/4)$, Hoeffding's inequality proves
$P(X \ge 131) \le e^{-12769 / 1096} < 10^{-5} < 0.01$ (rejecting $H_0$ at $\alpha = 0.01$),
whereas Chebyshev only gives $P(X \ge 131) \le 411 / 12769 \approx 0.0322 > 0.01$. -/
theorem poll_2024_exact_binomial_tail_and_chebyshev :
    let threeFourths : I := ⟨3 / 4, by norm_num, by norm_num⟩
    Bin(137, threeFourths).real {k : ℕ | 131 ≤ k} ≤ Real.exp (-12769 / 1096) ∧
      Bin(137, threeFourths).real {k : ℕ | 131 ≤ k} < (10 : ℝ) ^ (-5 : ℤ) ∧
      Bin(137, threeFourths).real {k : ℕ | 131 ≤ k} < 1 / 100 ∧
      pValueDecision (Bin(137, threeFourths).real {k : ℕ | 131 ≤ k}) (1 / 100) = .rejectNull ∧
      Bin(137, threeFourths).real {k : ℕ | 131 ≤ k} ≤ 411 / 12769 ∧
      (411 / 12769 : ℝ) < 33 / 1000 ∧ (1 / 100 : ℝ) < 411 / 12769 := by
  intro threeFourths
  let Ppi : Measure (Fin 137 → ℕ) := Measure.pi (fun _ ↦ Ber((1 : ℕ), 0, threeFourths))
  have : IsProbabilityMeasure Ppi := inferInstance
  let Xnat : Fin 137 → (Fin 137 → ℕ) → ℕ := fun i ω ↦ ω i
  have hind_nat : iIndepFun Xnat Ppi := iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hX_law : ∀ i, HasLaw (Xnat i) Ber((1 : ℕ), 0, threeFourths) Ppi := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hbin : HasLaw (fun ω ↦ ∑ i : Fin 137, Xnat i ω) Bin(137, threeFourths) Ppi := by
    simpa [Fintype.card_fin] using binomial_eq_sum_iIndep_bernoulli hind_nat hX_law
  have hX_real : ∀ i, HasLaw (fun ω : Fin 137 → ℕ ↦ (Xnat i ω : ℝ))
      Ber((1 : ℝ), 0, threeFourths) Ppi :=
    fun i ↦ TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ ↦ threeFourths) i
  have h01 : ∀ i, ∀ᵐ ω ∂Ppi, (Xnat i ω : ℝ) ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    have hber : ∀ᵐ x ∂Ber((1 : ℝ), 0, threeFourths), x ∈ Icc (0 : ℝ) 1 := ae_iff.mpr
      (bernoulliMeasure_apply_of_notMem_of_notMem threeFourths measurableSet_Icc.compl
        (by simp) (by simp))
    rw [← (hX_real i).map_eq] at hber
    exact (ae_map_iff (hX_real i).aemeasurable measurableSet_Icc).mp hber
  have hmean : ∀ i, Ppi[fun ω ↦ (Xnat i ω : ℝ)] = 3 / 4 := fun i ↦ by
    rw [TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hX_real i)]
  have hsubG : ∀ i, HasSubgaussianMGF (fun ω ↦ (Xnat i ω : ℝ) - 3 / 4) (1 / 4 : ℝ≥0) Ppi :=
    fun i ↦ by
      have hsg := hasSubgaussianMGF_of_mem_Icc (hX_real i).aemeasurable (h01 i)
      rw [hmean i] at hsg
      have hc : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by ext; norm_num
      rwa [hc] at hsg
  have hind_sub : iIndepFun (fun i ω ↦ (Xnat i ω : ℝ) - 3 / 4) Ppi :=
    hind_nat.comp (fun _ k ↦ (k : ℝ) - 3 / 4) fun _ ↦ measurable_from_top
  have hsum_sg : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin 137, ((Xnat i ω : ℝ) - 3 / 4))
      (137 * (1 / 4 : ℝ≥0)) Ppi := by
    have hs := HasSubgaussianMGF.sum_of_iIndepFun hind_sub (s := Finset.univ)
      (c := fun _ ↦ (1 / 4 : ℝ≥0)) fun i _ ↦ hsubG i
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hs
  have htail_eq : Bin(137, threeFourths).real {k : ℕ | 131 ≤ k} =
      Ppi.real {ω | 113 / 4 ≤ ∑ i : Fin 137, ((Xnat i ω : ℝ) - 3 / 4)} := by
    rw [← hbin.map_eq, show {k : ℕ | 131 ≤ k} = Ici (131 : ℕ) from rfl,
      map_measureReal_apply_of_aemeasurable hbin.aemeasurable (measurableSet_Ici (a := (131 : ℕ)))]
    congr 1; ext ω
    simp only [mem_preimage, mem_Ici, mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    have hcast : (131 : ℝ) ≤ ∑ i : Fin 137, (Xnat i ω : ℝ) ↔ 131 ≤ ∑ i : Fin 137, Xnat i ω := by
      norm_cast
    rw [← hcast]; constructor <;> intro h <;> linarith
  have hhoef : Bin(137, threeFourths).real {k : ℕ | 131 ≤ k} ≤ Real.exp (-12769 / 1096) := by
    rw [htail_eq]
    refine (hsum_sg.measure_ge_le (ε := 113 / 4) (by norm_num)).trans_eq ?_
    congr 1; push_cast; norm_num
  have hexp_lt : Real.exp (-12769 / 1096) < (10 : ℝ) ^ (-5 : ℤ) := by
    have hexp29 : (18 : ℝ) < Real.exp (29 / 10) := by
      have h := Real.sum_le_exp_of_nonneg (x := (29 / 10 : ℝ)) (by norm_num) 9
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hexp4 : (100000 : ℝ) < Real.exp (116 / 10) := by
      rw [show (116 / 10 : ℝ) = (4 : ℕ) * (29 / 10) by norm_num, Real.exp_nat_mul]
      exact lt_trans (by norm_num) (pow_lt_pow_left₀ hexp29 (by norm_num) (by norm_num))
    have hpoly : (100000 : ℝ) < Real.exp (12769 / 1096) :=
      hexp4.trans (Real.exp_lt_exp.mpr (by norm_num))
    rw [show (-12769 / 1096 : ℝ) = -(12769 / 1096) by ring, Real.exp_neg, inv_eq_one_div,
      show (10 : ℝ) ^ (-5 : ℤ) = 1 / 100000 by norm_num]
    exact one_div_lt_one_div_of_lt (by norm_num) hpoly
  have hlt5 : Bin(137, threeFourths).real {k : ℕ | 131 ≤ k} < (10 : ℝ) ^ (-5 : ℤ) :=
    hhoef.trans_lt hexp_lt
  have hlt01 : Bin(137, threeFourths).real {k : ℕ | 131 ≤ k} < 1 / 100 := hlt5.trans (by norm_num)
  have hcheb : Bin(137, threeFourths).real {k : ℕ | 131 ≤ k} ≤ 411 / 12769 := by
    let Y : (Fin 137 → ℕ) → ℝ := fun ω ↦ ∑ i : Fin 137, (Xnat i ω : ℝ)
    have hY_eq : Y = (Nat.cast : ℕ → ℝ) ∘ fun ω ↦ ∑ i : Fin 137, Xnat i ω := by
      ext ω; simp only [Function.comp_apply, Nat.cast_sum, Y]
    have hY_law : HasLaw Y Bin(ℝ, 137, threeFourths) Ppi := by
      rw [hY_eq]
      exact (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
        HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, 137, threeFourths) Bin(137, threeFourths)).comp hbin
    have hY_L2 : MemLp Y 2 Ppi := hY_law.memLp
      ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_map_cast_binomial _))
    have hY_mean : Ppi[Y] = 137 * (3 / 4 : ℝ) := by
      rw [integral_of_hasLaw_binomial hY_law]; norm_num [threeFourths]
    have hY_var : Var[Y; Ppi] = 137 * (3 / 4 : ℝ) * (1 - 3 / 4) := by
      rw [TauCeti.Probability.variance_of_hasLaw_binomial hY_law]; norm_num [threeFourths]
    have hc := (chebyshev_inequality hY_L2 (ε := 113 / 4) (by norm_num)).1
    rw [hY_mean, hY_var] at hc
    have hmono : Ppi.real {ω | 113 / 4 ≤ ∑ i : Fin 137, ((Xnat i ω : ℝ) - 3 / 4)} ≤
        Ppi.real {ω | 113 / 4 ≤ |Y ω - 137 * (3 / 4)|} := by
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul] at hω ⊢
      exact hω.trans (le_abs_self _)
    rw [htail_eq]
    exact hmono.trans (hc.trans_eq (by norm_num))
  exact ⟨hhoef, hlt5, hlt01, (pValueDecision_eq_rejectNull_iff _ _).mpr hlt01, hcheb,
    by norm_num, by norm_num⟩

/-- **Erratum** (`statm.tex:1424–1425`): in the 2024 poll example, the paper writes
$\sqrt{(0.37)^2}$ in the denominator of the standardized test statistic (off by a factor of $10$
from $\sqrt{3 / 2192} \approx 0.0370$) and obtains $z \approx 5.42643$. Evaluating with the
printed $\sqrt{(0.37)^2} = 0.37$ instead gives `2825 / 5069 < 0.56` and normal $p$-value
$> 1 / 40 > 0.01$, which would fail to reject $H_0$. -/
theorem erratum_poll_2024_denominator_and_z :
    ((3 : ℝ) / 2192 ≠ (37 / 100 : ℝ) ^ 2) ∧
      ((3 : ℝ) / 2192 < (37 / 100 : ℝ) ^ 2 / 99) ∧
      ((131 / 137 - 3 / 4 : ℝ) / √((37 / 100 : ℝ) ^ 2) = 2825 / 5069) ∧
      ((2825 / 5069 : ℝ) < 56 / 100) ∧
      ((2825 / 5069 : ℝ) ≠ 542643 / 100000) ∧
      1 / 40 < normalRightPValue (2825 / 5069) ∧
      1 / 100 < normalRightPValue (2825 / 5069) ∧
      pValueDecision (normalRightPValue (2825 / 5069)) (1 / 100) = .failToRejectNull := by
  have hsqrt : √((37 / 100 : ℝ) ^ 2) = 37 / 100 := Real.sqrt_sq (by norm_num)
  have hpv_gt : 1 / 40 < normalRightPValue (2825 / 5069) := by
    rw [normalRightPValue_apply, gaussianQ_eq_one_sub_cdf, ← stdNormalCDF_apply]
    have hlt := stdNormalCDF_strictMono (by norm_num : (2825 / 5069 : ℝ) < 1959 / 1000)
    linarith [normalCritical_005_bounds.2.2.1]
  have hpv_gt01 : 1 / 100 < normalRightPValue (2825 / 5069) := by linarith
  rw [hsqrt]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hpv_gt, hpv_gt01,
    (pValueDecision_eq_failToRejectNull_iff _ _).mpr hpv_gt01.le⟩

end HypothesisTesting

end Papers.arxiv_2401_08622
