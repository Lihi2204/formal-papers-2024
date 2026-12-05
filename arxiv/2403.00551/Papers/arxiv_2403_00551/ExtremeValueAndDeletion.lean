module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Markovich, Maksim Ryzhov, Marijus
   Vaičiulis, "Inferences for Random Graphs Evolved by Clustering Attachment", arXiv:2403.00551
   (v1), https://arxiv.org/abs/2403.00551. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/
public import PaperLib.Probability.ExtremeValue.BetaScaling
public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Basic
public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.ReversedWeibull
public import PaperLib.Probability.ExtremeValue.ExtremalIndex
public import PaperLib.Probability.ExtremeValue.GumbelScaling
public import PaperLib.Probability.ExtremeValue.MaxStability
public import PaperLib.Probability.ExtremeValue.MeanResidualLife
public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.BetaConcentration
public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Disintegration
public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Smirnov
public import PaperLib.Probability.ExtremeValue.Phantom
public import PaperLib.Probability.ExtremeValue.PhantomExtremal
public import PaperLib.Probability.ExtremeValue.PoissonOrderStat
public import PaperLib.Probability.ExtremeValue.RecordPointProcess.BoxContinuity
public import PaperLib.Probability.ExtremeValue.RecordPointProcess.CoxRecords
public import PaperLib.Probability.ExtremeValue.RecordPointProcess.FiniteBoxPGF
public import PaperLib.Probability.ExtremeValue.RecordPointProcess.PlanarProjection
public import PaperLib.Probability.ExtremeValue.RecordPointProcess.PoissonRecords
public import PaperLib.Probability.ExtremeValue.RecordPointProcess.PoissonRecordsMain
public import PaperLib.Probability.ExtremeValue.RecordPointProcess.RenyiRecords
public import PaperLib.Probability.ExtremeValue.RecordPointProcess.StripInduction
public import PaperLib.Probability.ExtremeValue.RecordPointProcess.StripTransform
public import PaperLib.Probability.ExtremeValue.TailClass
public import PaperLib.Probability.ExtremeValue.TailEquivalence
public import PaperLib.Probability.ExtremeValue.ThresholdExcess
public import PaperLib.Probability.ExtremeValue.VonMises
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2403_00551.GraphEvolution
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Kernel.PMF
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Poisson.Tail
import TauCeti.Probability.Distributions.Uniform.Quantile
/-!
# Extreme Value Index, Semi-Parametric Estimators, Graph Deletion, and Benchmarks

Formalization under standard Lean axioms of four components from `arXiv:2403.00551v1`
(Markovich, Ryzhov, and Vaičiulis, *Inferences for Random Graphs Evolved by Clustering
Attachment*):

1. **Extreme value index (EVI) and extended regular variation**: upper-tail quantile function
   `tailQuantileU`, extended regular variation `HasExtendedRegularVariation`, EVI uniqueness
   `eq_of_hasExtendedRegularVariation`, closed-form evaluations and maximum-domain-of-attraction
   links for Fréchet ($\gamma = \alpha^{-1} > 0$), exponential ($\gamma = 0$), and continuous
   uniform ($\gamma = -1 < 0$) distributions, and a proof that no Poisson distribution lies in
   any extended regular variation class (`not_hasExtendedRegularVariation_poissonMeasure`).
2. **Semi-parametric EVI estimators**: finite-sample Hill (`hillEstimatorSample`), moment
   (`momentEstimatorSample`), UH (`uhEstimatorSample`), and mixed-moment
   (`mixedMomentEstimatorSample`) estimators built on `TauCeti.orderStatistic`, positive scale
   invariance, the Cauchy–Schwarz inequality $(\hat{\gamma}^H_{n,k})^2 \le S_{n,k}$,
   unit-interval bounds $0 \le L_n^{(1)}(k) < 1$, and degree-positivity filtering monotonicity
   for triangle counts.
3. **Uniform node and edge deletion rules**: single-node removal `deleteNode` with exact edge and
   total-triangle conservation laws and pushforward distribution `uniformNodeDeletePMF`, and
   single-edge removal `deleteSingleEdge` with exact edge count, triangle monotonicity, and
   uniform edge-deletion distribution `uniformEdgeDeletePMF`.
4. **Benchmark initial graphs and 20-sample empirical means**: complete-graph initial configurations
   $G'_0 = K_3$ (`benchmarkTriangleG0`) and $G''_0 = K_{12}$ (`benchmarkIcosahedronCompleteG0`)
   with exact vertex, edge, degree, triangle, clustering, and active-vertex counts, plus
   20-sample empirical averages (`sampleMeanClusteringIncrement`, `sampleMeanDegree`,
   `sampleMeanNodeTriangleCount`) and monotonicity under node-attachment trajectories.

## Source correspondence

- `Sec2ANOR.tex` (`arXiv:2403.00551v1`, Section 2.2):
  - Tail quantile $U(t)$, extended regular variation, EVI uniqueness, Fréchet, exponential,
    uniform, and Poisson examples.
- `Sec4ANOR.tex` (`arXiv:2403.00551v1`, Sections 4.3 & 4.4):
  - Hill, moment, UH, and mixed-moment EVI estimators; data filtering $\{\Delta_{i,t} > 0\}
    \subseteq \{k_{i,t} > 0\}$; initial graphs $G'_0$, $G''_0$; 20-sample means
    $\bar{\delta}_t(G_0)$, $\bar{k}_{i,t}(G_0)$, $\bar{\Delta}_{i,t}(G_0)$.
- `Sec1.tex` (`arXiv:2403.00551v1`, Section 1):
  - Uniform node deletion rule (iii) and uniform edge deletion rule (iv).

## Formalization Notes

None.
-/
@[expose] public section
open Filter Finset MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal NNReal Nat Topology
namespace Papers.arxiv_2403_00551
/-! ### 1. Extreme Value Index (EVI) and Extended Regular Variation -/
section ExtremeValueIndex
/-- Tail quantile function $U(t)$ associated with a cumulative distribution function $F$: equal to
`0` for `t ≤ 1` and `sInf {x | 1 - t⁻¹ ≤ F x}` for `t > 1`. -/
noncomputable def tailQuantileU (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else sInf {x : ℝ | 1 - t⁻¹ ≤ F x}
/-- Definitional unfolding of `tailQuantileU`. -/
theorem tailQuantileU_def (F : ℝ → ℝ) (t : ℝ) :
    tailQuantileU F t = if t ≤ 1 then 0 else sInf {x : ℝ | 1 - t⁻¹ ≤ F x} := rfl
/-- For `t ≤ 1`, `tailQuantileU F t` vanishes. -/
@[simp, grind =]
theorem tailQuantileU_of_le_one (F : ℝ → ℝ) {t : ℝ} (ht : t ≤ 1) :
    tailQuantileU F t = 0 := by
  rw [tailQuantileU_def, ite_eq_left ht]
/-- For `1 < t`, `tailQuantileU F t` equals `sInf {x | 1 - t⁻¹ ≤ F x}`. -/
theorem tailQuantileU_of_one_lt (F : ℝ → ℝ) {t : ℝ} (ht : 1 < t) :
    tailQuantileU F t = sInf {x : ℝ | 1 - t⁻¹ ≤ F x} := by
  rw [tailQuantileU_def, ite_eq_right (not_le.mpr ht)]
/-- For any measure `μ` on `ℝ` and `1 < t`, `tailQuantileU (cdf μ) t` agrees with
`μ.quantile (1 - t⁻¹)`. -/
theorem tailQuantileU_cdf_eq_quantile (μ : Measure ℝ) {t : ℝ} (ht : 1 < t) :
    tailQuantileU (cdf μ) t = μ.quantile (1 - t⁻¹) := by
  rw [tailQuantileU_of_one_lt _ ht, Measure.quantile_def]
/-- Limit kernel `(x ^ γ - 1) / γ` (and `Real.log x` at `γ = 0`) in extended regular variation. -/
noncomputable def ervLimitFun (γ x : ℝ) : ℝ :=
  if γ = 0 then Real.log x else (x ^ γ - 1) / γ
/-- Definitional unfolding of `ervLimitFun`. -/
theorem ervLimitFun_def (γ x : ℝ) :
    ervLimitFun γ x = if γ = 0 then Real.log x else (x ^ γ - 1) / γ := rfl
/-- At `γ = 0`, `ervLimitFun 0 x = Real.log x`. -/
@[simp, grind =]
theorem ervLimitFun_zero (x : ℝ) : ervLimitFun 0 x = Real.log x := by
  rw [ervLimitFun_def, ite_eq_left rfl]
/-- For `γ ≠ 0`, `ervLimitFun γ x = (x ^ γ - 1) / γ`. -/
theorem ervLimitFun_of_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    ervLimitFun γ x = (x ^ γ - 1) / γ := by
  rw [ervLimitFun_def, ite_eq_right hγ]
/-- Extended regular variation of `U : ℝ → ℝ` with extreme value index `γ : ℝ` and eventually
positive auxiliary scale function `a : ℝ → ℝ`: `(U (t * x) - U t) / a t → ervLimitFun γ x` as
`t → ∞` for every `x > 0`. -/
def HasExtendedRegularVariation (U : ℝ → ℝ) (γ : ℝ) (a : ℝ → ℝ) : Prop :=
  (∀ᶠ t in atTop, 0 < a t) ∧
    ∀ x > 0, Tendsto (fun t ↦ (U (t * x) - U t) / a t) atTop (nhds (ervLimitFun γ x))
/-- Definitional unfolding of `HasExtendedRegularVariation`. -/
theorem hasExtendedRegularVariation_def (U : ℝ → ℝ) (γ : ℝ) (a : ℝ → ℝ) :
    HasExtendedRegularVariation U γ a ↔
      (∀ᶠ t in atTop, 0 < a t) ∧
        ∀ x > 0, Tendsto (fun t ↦ (U (t * x) - U t) / a t) atTop (nhds (ervLimitFun γ x)) :=
  Iff.rfl
/-- Equivalence characterization of `HasExtendedRegularVariation`. -/
@[simp, grind =]
theorem hasExtendedRegularVariation_iff {U : ℝ → ℝ} {γ : ℝ} {a : ℝ → ℝ} :
    HasExtendedRegularVariation U γ a ↔
      (∀ᶠ t in atTop, 0 < a t) ∧
        ∀ x > 0, Tendsto (fun t ↦ (U (t * x) - U t) / a t) atTop (nhds (ervLimitFun γ x)) :=
  Iff.rfl
private lemma ervLimitFun_two_ne_zero (γ : ℝ) : ervLimitFun γ 2 ≠ 0 := by
  by_cases hγ : γ = 0
  · subst hγ
    rw [ervLimitFun_zero]
    exact (Real.log_pos one_lt_two).ne'
  · rw [ervLimitFun_of_ne_zero hγ]
    refine div_ne_zero (sub_ne_zero.mpr ?_) hγ
    intro hpow
    have h2 : (2 : ℝ) ^ γ = (2 : ℝ) ^ (0 : ℝ) := by simpa using hpow
    exact hγ ((Real.strictMono_rpow_of_base_gt_one one_lt_two).injective h2)
private lemma ervLimitFun_four_div_two (γ : ℝ) :
    ervLimitFun γ 4 / ervLimitFun γ 2 = (2 : ℝ) ^ γ + 1 := by
  by_cases hγ : γ = 0
  · subst hγ
    rw [ervLimitFun_zero, ervLimitFun_zero, Real.rpow_zero]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have hsq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hsq, Real.log_pow]
      norm_num
    rw [hlog4]
    field_simp [(Real.log_pos one_lt_two).ne']
    ring
  · rw [ervLimitFun_of_ne_zero hγ, ervLimitFun_of_ne_zero hγ]
    have h4 : (4 : ℝ) ^ γ = ((2 : ℝ) ^ γ) ^ 2 := by
      have h22 : (4 : ℝ) = 2 * 2 := by norm_num
      rw [h22, Real.mul_rpow (by norm_num) (by norm_num), sq]
    have hsub : (2 : ℝ) ^ γ - 1 ≠ 0 := by
      intro h0
      have h2 : (2 : ℝ) ^ γ = (2 : ℝ) ^ (0 : ℝ) := by simpa using sub_eq_zero.mp h0
      exact hγ ((Real.strictMono_rpow_of_base_gt_one one_lt_two).injective h2)
    rw [h4]
    field_simp [hγ, hsub]
    ring
/-- **Uniqueness of the extreme value index (EVI)**: if `U` satisfies extended regular variation
with indices `γ₁` and `γ₂`, then `γ₁ = γ₂`. -/
theorem eq_of_hasExtendedRegularVariation {U : ℝ → ℝ} {γ₁ γ₂ : ℝ} {a₁ a₂ : ℝ → ℝ}
    (h₁ : HasExtendedRegularVariation U γ₁ a₁) (h₂ : HasExtendedRegularVariation U γ₂ a₂) :
    γ₁ = γ₂ := by
  obtain ⟨ha₁, hlim₁⟩ := hasExtendedRegularVariation_iff.mp h₁
  obtain ⟨ha₂, hlim₂⟩ := hasExtendedRegularVariation_iff.mp h₂
  have hdiv₁ := (hlim₁ 4 (by norm_num)).div (hlim₁ 2 (by norm_num)) (ervLimitFun_two_ne_zero γ₁)
  have hdiv₂ := (hlim₂ 4 (by norm_num)).div (hlim₂ 2 (by norm_num)) (ervLimitFun_two_ne_zero γ₂)
  have heq : (fun t ↦ ((U (t * 4) - U t) / a₁ t) / ((U (t * 2) - U t) / a₁ t)) =ᶠ[atTop]
      fun t ↦ ((U (t * 4) - U t) / a₂ t) / ((U (t * 2) - U t) / a₂ t) := by
    filter_upwards [ha₁, ha₂] with t ht₁ ht₂
    field_simp [ht₁.ne', ht₂.ne']
  have hlim_eq := tendsto_nhds_unique hdiv₁ (hdiv₂.congr' heq.symm)
  rw [ervLimitFun_four_div_two γ₁, ervLimitFun_four_div_two γ₂] at hlim_eq
  exact (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective (by linarith)

/-- Tail quantile function of the canonical Fréchet distribution `frechetMeasure α` (`0 < α`) for
`1 < t`: `(-Real.log (1 - t⁻¹)) ^ (-α⁻¹)`. -/
theorem tailQuantileU_frechetMeasure {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 1 < t) :
    tailQuantileU (cdf (ProbabilityTheory.frechetMeasure α)) t =
      (-Real.log (1 - t⁻¹)) ^ (-α⁻¹) := by
  rw [tailQuantileU_of_one_lt _ ht]
  have ht0 : 0 < t := zero_lt_one.trans ht
  have h1t_pos : 0 < 1 - t⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
  have h1t_lt : 1 - t⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr ht0)
  have hL_pos : 0 < -Real.log (1 - t⁻¹) := neg_pos.mpr (Real.log_neg h1t_pos h1t_lt)
  set q : ℝ := (-Real.log (1 - t⁻¹)) ^ (-α⁻¹)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hL_pos (-α⁻¹)
  have hset : {x : ℝ | 1 - t⁻¹ ≤ cdf (ProbabilityTheory.frechetMeasure α) x} = Set.Ici q := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    rw [ProbabilityTheory.cdf_frechetMeasure hα x]
    split_ifs with hx
    · rw [← Real.log_le_iff_le_exp h1t_pos, le_neg]
      have hαi : 0 < α⁻¹ := inv_pos.mpr hα
      rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hx.le (-α)) hL_pos.le hαi]
      have hcancel : (x ^ (-α)) ^ α⁻¹ = x⁻¹ := by
        rw [← Real.rpow_mul hx.le, neg_mul, mul_inv_cancel₀ hα.ne', Real.rpow_neg_one]
      have hqinv : (-Real.log (1 - t⁻¹)) ^ α⁻¹ = q⁻¹ := by
        dsimp [q]
        rw [Real.rpow_neg hL_pos.le, inv_inv]
      rw [hcancel, hqinv]
      simpa using inv_le_comm₀ hx (inv_pos.mpr hq_pos)
    · constructor
      · intro hle; exact False.elim (not_le_of_gt h1t_pos hle)
      · intro hqx; exact False.elim (hx (hq_pos.trans_le hqx))
  rw [hset, csInf_Ici]

private lemma tendsto_neg_log_one_sub_div_nhdsGT :
    Tendsto (fun u : ℝ ↦ (-Real.log (1 - u)) / u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hhi : Tendsto (fun u : ℝ ↦ (1 - u)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ (1 - u)⁻¹) 0 := by fun_prop (disch := norm_num)
    have hwithin :
        Tendsto (fun u : ℝ ↦ (1 - u)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - (0 : ℝ))⁻¹)) :=
      hcont.continuousWithinAt
    simpa using hwithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
    have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr hu.2)
    exact (one_le_div hu.1).mpr (by linarith)
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hlog := Real.one_sub_inv_le_log_of_pos h1u
    have hle : -Real.log (1 - u) ≤ u * (1 - u)⁻¹ := by
      have hsub : (1 - u)⁻¹ - 1 = u * (1 - u)⁻¹ := by field_simp [h1u.ne']; ring
      linarith
    exact (div_le_iff₀ hu.1).mpr (by simpa [mul_comm] using hle)

/-- The canonical Fréchet distribution `frechetMeasure α` (`0 < α`) satisfies extended regular
variation with EVI `γ = α⁻¹ > 0` and auxiliary function `a t = α⁻¹ * U t`. -/
theorem hasExtendedRegularVariation_frechetMeasure {α : ℝ} (hα : 0 < α) :
    HasExtendedRegularVariation
      (tailQuantileU (cdf (ProbabilityTheory.frechetMeasure α)))
      α⁻¹
      (fun t ↦ α⁻¹ * tailQuantileU (cdf (ProbabilityTheory.frechetMeasure α)) t) := by
  set U := tailQuantileU (cdf (ProbabilityTheory.frechetMeasure α))
  have hU_pos : ∀ t > 1, 0 < U t := by
    intro t ht
    dsimp [U]
    rw [tailQuantileU_frechetMeasure hα ht]
    have h1t_pos : 0 < 1 - t⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
    have h1t_lt : 1 - t⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans ht))
    exact Real.rpow_pos_of_pos (neg_pos.mpr (Real.log_neg h1t_pos h1t_lt)) (-α⁻¹)
  refine hasExtendedRegularVariation_iff.mpr ⟨?_, fun x hx ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact mul_pos (inv_pos.mpr hα) (hU_pos t ht)
  · have hinv0 : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
        (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ inv_pos.mpr ht⟩
    have hinvx0 : Tendsto (fun t : ℝ ↦ (t * x)⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_const hx),
          (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ inv_pos.mpr (mul_pos ht hx)⟩
    have hlog_ratio : Tendsto
        (fun t : ℝ ↦ (-Real.log (1 - (t * x)⁻¹)) / (-Real.log (1 - t⁻¹)))
        atTop (nhds x⁻¹) := by
      have hmul : Tendsto (fun t : ℝ ↦
          ((-Real.log (1 - (t * x)⁻¹)) / (t * x)⁻¹) / ((-Real.log (1 - t⁻¹)) / t⁻¹) * x⁻¹)
          atTop (nhds ((1 / 1) * x⁻¹)) :=
        ((tendsto_neg_log_one_sub_div_nhdsGT.comp hinvx0).div
          (tendsto_neg_log_one_sub_div_nhdsGT.comp hinv0) one_ne_zero).mul tendsto_const_nhds
      rw [div_one, one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop x⁻¹] with t ht _
      have h1t_pos : 0 < 1 - t⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
      have h1t_lt : 1 - t⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans ht))
      have hlog_ne : -Real.log (1 - t⁻¹) ≠ 0 := (neg_pos.mpr (Real.log_neg h1t_pos h1t_lt)).ne'
      field_simp [(zero_lt_one.trans ht).ne', hx.ne', hlog_ne]
    have hcont_pow : ContinuousAt (fun z : ℝ ↦ z ^ (-α⁻¹)) x⁻¹ :=
      ContinuousAt.rpow_const continuousAt_id (Or.inl (inv_pos.mpr hx).ne')
    have hU_ratio : Tendsto (fun t : ℝ ↦ U (t * x) / U t) atTop (nhds (x ^ α⁻¹)) := by
      have hlim := hcont_pow.tendsto.comp hlog_ratio
      have hxpow : (x⁻¹) ^ (-α⁻¹) = x ^ α⁻¹ := by
        rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
      rw [hxpow] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop x⁻¹] with t ht htx
      have htx1 : 1 < t * x := (inv_lt_iff_one_lt_mul₀ hx).mp htx
      have h1t_pos : 0 < 1 - t⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
      have h1tx_pos : 0 < 1 - (t * x)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ htx1)
      have hL1 : 0 ≤ -Real.log (1 - t⁻¹) :=
        neg_nonneg.mpr (Real.log_nonpos h1t_pos.le (sub_le_self _ (by positivity)))
      have hL2 : 0 ≤ -Real.log (1 - (t * x)⁻¹) :=
        neg_nonneg.mpr (Real.log_nonpos h1tx_pos.le (sub_le_self _ (by positivity)))
      dsimp [U]
      rw [tailQuantileU_frechetMeasure hα ht, tailQuantileU_frechetMeasure hα htx1,
        Real.div_rpow hL2 hL1]
    have hfinal : Tendsto (fun t : ℝ ↦ α * (U (t * x) / U t - 1))
        atTop (nhds (α * (x ^ α⁻¹ - 1))) :=
      (hU_ratio.sub tendsto_const_nhds).const_mul α
    have herv : α * (x ^ α⁻¹ - 1) = ervLimitFun α⁻¹ x := by
      rw [ervLimitFun_of_ne_zero (inv_pos.mpr hα).ne']
      field_simp [hα.ne']
    rw [herv] at hfinal
    refine hfinal.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    field_simp [hα.ne', (hU_pos t ht).ne']

/-- The canonical Fréchet law `frechetMeasure α` (`0 < α`) is max-stable and lies in its own
maximum domain of attraction. -/
theorem isMaxStable_frechetMeasure_witness {α : ℝ} (hα : 0 < α) :
    ProbabilityTheory.IsMaxStable (ProbabilityTheory.frechetMeasure α) ∧
      ProbabilityTheory.InMaxDomainOfAttraction
        (ProbabilityTheory.frechetMeasure α) (ProbabilityTheory.frechetMeasure α) :=
  ⟨ProbabilityTheory.isMaxStable_frechetMeasure hα,
    (ProbabilityTheory.isMaxStable_frechetMeasure hα).inMaxDomainOfAttraction_self⟩

/-- Tail quantile function of the exponential distribution `expMeasure r` (`0 < r`) for `1 < t`:
`r⁻¹ * Real.log t`. -/
theorem tailQuantileU_expMeasure {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 1 < t) :
    tailQuantileU (cdf (ProbabilityTheory.expMeasure r)) t = r⁻¹ * Real.log t := by
  rw [tailQuantileU_cdf_eq_quantile _ ht]
  have hu : 1 - t⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ ht), sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans ht))⟩
  rw [TauCeti.Probability.quantile_expMeasure hr hu]
  have h1sub : 1 - (1 - t⁻¹) = t⁻¹ := by ring
  rw [h1sub, Real.log_inv, neg_neg, div_eq_inv_mul]

/-- The exponential distribution `expMeasure r` (`0 < r`) satisfies extended regular variation
with EVI `γ = 0` and constant auxiliary function `a _ = r⁻¹`. -/
theorem hasExtendedRegularVariation_expMeasure {r : ℝ} (hr : 0 < r) :
    HasExtendedRegularVariation
      (tailQuantileU (cdf (ProbabilityTheory.expMeasure r))) 0 (fun _ ↦ r⁻¹) := by
  refine hasExtendedRegularVariation_iff.mpr
    ⟨Eventually.of_forall fun _ ↦ inv_pos.mpr hr, fun x hx ↦ ?_⟩
  rw [ervLimitFun_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop x⁻¹] with t ht htx
  have htx1 : 1 < t * x := (inv_lt_iff_one_lt_mul₀ hx).mp htx
  rw [tailQuantileU_expMeasure hr ht, tailQuantileU_expMeasure hr htx1,
    Real.log_mul (zero_lt_one.trans ht).ne' hx.ne']
  field_simp [hr.ne']
  ring

/-- The exponential distribution `expMeasure r` (`0 < r`) belongs to the Gumbel maximum domain of
attraction. -/
theorem inMaxDomainOfAttraction_expMeasure_gumbel {r : ℝ} (hr : 0 < r) :
    ProbabilityTheory.InMaxDomainOfAttraction
      (ProbabilityTheory.expMeasure r) (TauCeti.Probability.gumbelMeasure 0 1) :=
  ProbabilityTheory.inMaxDomainOfAttraction_expMeasure hr

/-- Tail quantile function of the continuous uniform distribution `uniformMeasure a b` (`a < b`)
for `1 < t`: `b - (b - a) * t⁻¹`. -/
theorem tailQuantileU_uniformMeasure {a b : ℝ} (hab : a < b) {t : ℝ} (ht : 1 < t) :
    tailQuantileU (cdf (TauCeti.Probability.uniformMeasure a b)) t = b - (b - a) * t⁻¹ := by
  rw [tailQuantileU_cdf_eq_quantile _ ht]
  have hu : 1 - t⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ ht), sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans ht))⟩
  rw [TauCeti.Probability.quantile_uniformMeasure hab hu]
  ring

/-- The continuous uniform distribution `uniformMeasure a b` (`a < b`) satisfies extended regular
variation with EVI `γ = -1 < 0` and auxiliary function `a t = (b - a) * t⁻¹`. -/
theorem hasExtendedRegularVariation_uniformMeasure {a b : ℝ} (hab : a < b) :
    HasExtendedRegularVariation
      (tailQuantileU (cdf (TauCeti.Probability.uniformMeasure a b)))
      (-1)
      (fun t ↦ (b - a) * t⁻¹) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine hasExtendedRegularVariation_iff.mpr ⟨?_, fun x hx ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_pos hba (inv_pos.mpr ht)
  · rw [ervLimitFun_of_ne_zero (by norm_num)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop x⁻¹] with t ht htx
    have htx1 : 1 < t * x := (inv_lt_iff_one_lt_mul₀ hx).mp htx
    rw [tailQuantileU_uniformMeasure hab ht, tailQuantileU_uniformMeasure hab htx1,
      Real.rpow_neg_one]
    field_simp [hba.ne', (zero_lt_one.trans ht).ne', hx.ne']
    ring

/-- The continuous uniform distribution `uniformMeasure a b` (`a < b`) belongs to the reversed
Weibull maximum domain of attraction. -/
theorem inMaxDomainOfAttraction_uniformMeasure_reversedWeibull {a b : ℝ} (hab : a < b) :
    ProbabilityTheory.InMaxDomainOfAttraction
      (TauCeti.Probability.uniformMeasure a b) (ProbabilityTheory.reversedWeibullMeasure 1) :=
  ProbabilityTheory.inMaxDomainOfAttraction_uniformMeasure hab

private lemma poisson_one_sub_cdf_nat {r : ℝ≥0} (m : ℕ) :
    1 - cdf ((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (m : ℝ) =
      (ProbabilityTheory.poissonMeasure r).real {k | m < k} := by
  rw [TauCeti.Probability.cdf_map_cast_poissonMeasure r (Nat.cast_nonneg m), Nat.floor_natCast,
    TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma]
  ring

private lemma poisson_one_sub_cdf_pos {r : ℝ≥0} (hr : 0 < r) (m : ℕ) :
    0 < 1 - cdf ((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (m : ℝ) := by
  rw [poisson_one_sub_cdf_nat]
  have hsub : ({m + 1} : Set ℕ) ⊆ {k | m < k} := by
    intro k hk
    rw [Set.mem_singleton_iff] at hk
    subst hk
    exact Nat.lt_succ_self m
  have hle := measureReal_mono (μ := ProbabilityTheory.poissonMeasure r) hsub
  rw [ProbabilityTheory.poissonMeasure_real_singleton] at hle
  have hrpos : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  exact lt_of_lt_of_le (by positivity) hle

private lemma poisson_tail_ratio_bound {r : ℝ≥0} (hr : 0 < r) {n : ℕ}
    (hn1 : 1 ≤ n) (hnr : 6 * (r : ℝ) ≤ (n : ℝ) + 1) :
    1 - cdf ((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (n : ℝ) <
      (1 / 5 : ℝ) *
        (1 - cdf ((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ))
          ((n - 1 : ℕ) : ℝ)) := by
  rw [poisson_one_sub_cdf_nat n, poisson_one_sub_cdf_nat (n - 1)]
  have hsub1 : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
  have hsucc := TauCeti.Probability.poissonMeasure_real_tail_succ r (n - 1)
  rw [hsub1] at hsucc
  set p : ℕ → ℝ := fun k ↦ (ProbabilityTheory.poissonMeasure r).real {k}
  have hp_eq : ∀ k : ℕ, p k = Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) :=
    fun k ↦ ProbabilityTheory.poissonMeasure_real_singleton r k
  have hp_hasSum : HasSum p 1 := by
    simpa [p, hp_eq] using ProbabilityTheory.hasSum_one_poissonMeasure r
  have hp_step : ∀ k : ℕ, p (k + 1) = p k * ((r : ℝ) / ((k : ℝ) + 1)) := by
    intro k
    rw [hp_eq (k + 1), hp_eq k, Nat.factorial_succ]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    ring
  have hratio : (r : ℝ) / ((n : ℝ) + 1) ≤ 1 / 6 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp_geom : ∀ j : ℕ, p (n + 1 + j) ≤ ((1 / 6 : ℝ) * p n) * (1 / 6 : ℝ) ^ j := by
    intro j
    induction j with
    | zero =>
      rw [add_zero, pow_zero, mul_one, hp_step n, mul_comm]
      exact mul_le_mul_of_nonneg_right hratio measureReal_nonneg
    | succ j ih =>
      rw [← Nat.add_assoc, hp_step (n + 1 + j)]
      have hstep_le : (r : ℝ) / (((n + 1 + j : ℕ) : ℝ) + 1) ≤ 1 / 6 := by
        have hden_le : (n : ℝ) + 1 ≤ ((n + 1 + j : ℕ) : ℝ) + 1 := by push_cast; linarith
        exact (div_le_div_of_nonneg_left r.coe_nonneg (by positivity) hden_le).trans hratio
      calc
        p (n + 1 + j) * ((r : ℝ) / (((n + 1 + j : ℕ) : ℝ) + 1))
            ≤ (((1 / 6 : ℝ) * p n) * (1 / 6 : ℝ) ^ j) * (1 / 6) :=
          mul_le_mul ih hstep_le (by positivity) (by positivity)
        _ = ((1 / 6 : ℝ) * p n) * (1 / 6 : ℝ) ^ (j + 1) := by ring
  have hsplit := hp_hasSum.summable.sum_add_tsum_nat_add (n + 1)
  rw [hp_hasSum.tsum_eq,
    TauCeti.Probability.sum_range_poissonMeasure_real_singleton r n,
    ← TauCeti.Probability.poissonMeasure_tail_eq_regularizedGamma] at hsplit
  have htail_eq : (ProbabilityTheory.poissonMeasure r).real {k | n < k} =
      ∑' j : ℕ, p (n + 1 + j) := by
    have hcomm : (∑' j : ℕ, p (j + (n + 1))) = ∑' j : ℕ, p (n + 1 + j) :=
      tsum_congr fun j ↦ by rw [add_comm]
    linarith
  have hsumm_tail : Summable (fun j : ℕ ↦ p (n + 1 + j)) :=
    ((summable_nat_add_iff (n + 1)).mpr hp_hasSum.summable).congr fun j ↦ by rw [add_comm]
  have htsum_le : ∑' j : ℕ, p (n + 1 + j) ≤
      ∑' j : ℕ, ((1 / 6 : ℝ) * p n) * (1 / 6 : ℝ) ^ j :=
    Summable.tsum_le_tsum hp_geom hsumm_tail
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hgeom_val : (∑' j : ℕ, ((1 / 6 : ℝ) * p n) * (1 / 6 : ℝ) ^ j) = (1 / 5 : ℝ) * p n := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have htail_pos : 0 < (ProbabilityTheory.poissonMeasure r).real {k | n < k} := by
    rw [← poisson_one_sub_cdf_nat n]
    exact poisson_one_sub_cdf_pos hr n
  have hsucc' : (ProbabilityTheory.poissonMeasure r).real {k | n < k} =
      (ProbabilityTheory.poissonMeasure r).real {k | n - 1 < k} - p n := by
    rw [hp_eq n]
    exact hsucc
  have hpn_lt : p n < (ProbabilityTheory.poissonMeasure r).real {k | n - 1 < k} := by linarith
  calc
    (ProbabilityTheory.poissonMeasure r).real {k | n < k}
        = ∑' j : ℕ, p (n + 1 + j) := htail_eq
    _ ≤ (1 / 5 : ℝ) * p n := htsum_le.trans_eq hgeom_val
    _ < (1 / 5 : ℝ) * (ProbabilityTheory.poissonMeasure r).real {k | n - 1 < k} :=
        mul_lt_mul_of_pos_left hpn_lt (by norm_num)

private lemma tailQuantileU_poisson_eq_nat {r : ℝ≥0} (hr : 0 < r) {n : ℕ} (hn1 : 1 ≤ n)
    {t : ℝ}
    (ht_lo : (1 - cdf ((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ))
      ((n - 1 : ℕ) : ℝ))⁻¹ < t)
    (ht_hi : t < (1 - cdf ((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ))
      (n : ℝ))⁻¹) :
    tailQuantileU (cdf ((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ))) t =
      (n : ℝ) := by
  set μ := (ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ)
  set F := cdf μ
  have hq0_pos : 0 < 1 - F ((n - 1 : ℕ) : ℝ) := poisson_one_sub_cdf_pos hr (n - 1)
  have hq0_le1 : 1 - F ((n - 1 : ℕ) : ℝ) ≤ 1 := sub_le_self 1 (cdf_nonneg μ _)
  have ht1 : 1 < t := (one_le_inv₀ hq0_pos).mpr hq0_le1 |>.trans_lt ht_lo
  have hinv_lo : t⁻¹ < 1 - F ((n - 1 : ℕ) : ℝ) := inv_lt_of_inv_lt₀ hq0_pos ht_lo
  have hinv_hi : 1 - F (n : ℝ) < t⁻¹ := lt_inv_of_lt_inv₀ (zero_lt_one.trans ht1) ht_hi
  rw [tailQuantileU_of_one_lt _ ht1]
  have hset : {x : ℝ | 1 - t⁻¹ ≤ F x} = Set.Ici (n : ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro hle
      by_contra! hxn
      have hFx_le : F x ≤ F ((n - 1 : ℕ) : ℝ) := by
        rcases lt_or_ge x 0 with hx0 | hx0
        · rw [TauCeti.Probability.cdf_map_cast_poissonMeasure_of_neg r hx0]
          exact cdf_nonneg μ _
        · have hfl : ⌊x⌋₊ < n := (Nat.floor_lt hx0).mpr hxn
          have hfl_le : ((⌊x⌋₊ : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have hfx_eq : F x = F ((⌊x⌋₊ : ℕ) : ℝ) := by
            dsimp [F, μ]
            rw [TauCeti.Probability.cdf_map_cast_poissonMeasure r hx0,
              TauCeti.Probability.cdf_map_cast_poissonMeasure r (Nat.cast_nonneg _),
              Nat.floor_natCast]
          rw [hfx_eq]
          exact monotone_cdf μ hfl_le
      linarith
    · intro hnx
      have hFn : F (n : ℝ) ≤ F x := monotone_cdf μ hnx
      linarith
  rw [hset, csInf_Ici]

/-- **Non-membership of Poisson distributions in extended regular variation**: for any positive
rate `r : ℝ≥0`, the tail quantile function of `poissonMeasure r` does not satisfy
`HasExtendedRegularVariation` for any `γ : ℝ` or `a : ℝ → ℝ`. -/
theorem not_hasExtendedRegularVariation_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    ∀ γ : ℝ, ∀ a : ℝ → ℝ,
      ¬ HasExtendedRegularVariation
        (tailQuantileU (cdf ((ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ))))
        γ a := by
  intro γ a h
  obtain ⟨ha_pos, hlim⟩ := hasExtendedRegularVariation_iff.mp h
  set μ := (ProbabilityTheory.poissonMeasure r).map (Nat.cast : ℕ → ℝ)
  set F := cdf μ
  let _ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply measurable_from_top MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  set u : ℕ → ℝ := fun n ↦ 2 * (1 - F ((n - 1 : ℕ) : ℝ))⁻¹
  have hu_top : Tendsto u atTop atTop := by
    have hidx : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
    have hF1 : Tendsto (fun n : ℕ ↦ F ((n - 1 : ℕ) : ℝ)) atTop (nhds 1) :=
      (tendsto_cdf_atTop μ).comp hidx
    have h1F0 : Tendsto (fun n : ℕ ↦ 1 - F ((n - 1 : ℕ) : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hF1,
          Eventually.of_forall fun n ↦ poisson_one_sub_cdf_pos hr (n - 1)⟩
    exact (tendsto_inv_nhdsGT_zero.comp h1F0).const_mul_atTop (by norm_num)
  have hlim2 := (hlim 2 (by norm_num)).comp hu_top
  have ha_ev := hu_top.eventually ha_pos
  have hzero : Tendsto
      (fun n : ℕ ↦ (tailQuantileU F (u n * 2) - tailQuantileU F (u n)) / a (u n))
      atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha_ev, eventually_ge_atTop (max 1 ⌈6 * (r : ℝ)⌉₊)] with n _ hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnr : 6 * (r : ℝ) ≤ (n : ℝ) + 1 := by
      have hceil : 6 * (r : ℝ) ≤ (⌈6 * (r : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hle : (⌈6 * (r : ℝ)⌉₊ : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
      linarith
    have hratio := poisson_tail_ratio_bound hr hn1 hnr
    have hq0_pos : 0 < 1 - F ((n - 1 : ℕ) : ℝ) := poisson_one_sub_cdf_pos hr (n - 1)
    have hq1_pos : 0 < 1 - F (n : ℝ) := poisson_one_sub_cdf_pos hr n
    have hinv_five : 5 * (1 - F ((n - 1 : ℕ) : ℝ))⁻¹ < (1 - F (n : ℝ))⁻¹ := by
      have hlt : (1 - F (n : ℝ)) * 5 < 1 - F ((n - 1 : ℕ) : ℝ) := by linarith
      rw [← div_eq_mul_inv, ← one_div (1 - F (n : ℝ)), div_lt_div_iff₀ hq0_pos hq1_pos]
      linarith
    have hinv0_pos : 0 < (1 - F ((n - 1 : ℕ) : ℝ))⁻¹ := inv_pos.mpr hq0_pos
    have hu_lo : (1 - F ((n - 1 : ℕ) : ℝ))⁻¹ < u n := by dsimp [u]; linarith
    have hu_hi : u n < (1 - F (n : ℝ))⁻¹ := by dsimp [u]; linarith
    have hu2_lo : (1 - F ((n - 1 : ℕ) : ℝ))⁻¹ < u n * 2 := by dsimp [u]; linarith
    have hu2_hi : u n * 2 < (1 - F (n : ℝ))⁻¹ := by dsimp [u]; linarith
    rw [tailQuantileU_poisson_eq_nat hr hn1 hu_lo hu_hi,
      tailQuantileU_poisson_eq_nat hr hn1 hu2_lo hu2_hi, sub_self, zero_div]
  exact ervLimitFun_two_ne_zero γ (tendsto_nhds_unique hlim2 hzero)

end ExtremeValueIndex

/-! ### 2. Semi-Parametric EVI Estimators -/

section SemiParametricEstimators

/-- 1-indexed ascending order statistic $X_{(m)}$ (`1 ≤ m ≤ n`) of a sample `X : Fin n → ℝ`,
totalized to `0` outside `[1, n]`. -/
noncomputable def orderStat1 {n : ℕ} (X : Fin n → ℝ) (m : ℕ) : ℝ :=
  if h : 1 ≤ m ∧ m ≤ n then TauCeti.orderStatistic ⟨m - 1, by omega⟩ X else 0
/-- Definitional unfolding of `orderStat1`. -/
theorem orderStat1_def {n : ℕ} (X : Fin n → ℝ) (m : ℕ) :
    orderStat1 X m =
      if h : 1 ≤ m ∧ m ≤ n then TauCeti.orderStatistic ⟨m - 1, by omega⟩ X else 0 := rfl

/-- On valid indices `1 ≤ m ≤ n`, `orderStat1 X m` equals `TauCeti.orderStatistic ⟨m - 1, _⟩ X`. -/
theorem orderStat1_of_mem {n : ℕ} (X : Fin n → ℝ) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    orderStat1 X m = TauCeti.orderStatistic ⟨m - 1, by omega⟩ X := by
  rw [orderStat1_def, dite_eq_left ⟨hm1, hmn⟩]

private lemma orderStatistic_le_orderStatistic {n : ℕ} (X : Fin n → ℝ) {i j : Fin n}
    (hij : i ≤ j) :
    TauCeti.orderStatistic i X ≤ TauCeti.orderStatistic j X := by
  have hj := (TauCeti.orderStatistic_le_iff j X (TauCeti.orderStatistic j X)).mp le_rfl
  exact (TauCeti.orderStatistic_le_iff i X (TauCeti.orderStatistic j X)).mpr
    (lt_of_le_of_lt hij hj)

/-- Monotonicity of `orderStat1 X` on `[1, n]`: if `1 ≤ m₁ ≤ m₂ ≤ n`, then
`orderStat1 X m₁ ≤ orderStat1 X m₂`. -/
theorem orderStat1_mono {n : ℕ} (X : Fin n → ℝ) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ n) :
    orderStat1 X m₁ ≤ orderStat1 X m₂ := by
  rw [orderStat1_of_mem X hm₁ (hm₁₂.trans hm₂), orderStat1_of_mem X (hm₁.trans hm₁₂) hm₂]
  exact orderStatistic_le_orderStatistic X (Fin.mk_le_mk.mpr (by omega))

/-- Positivity of `orderStat1 X m` for `1 ≤ m ≤ n` when all entries of `X` are positive. -/
theorem orderStat1_pos {n : ℕ} (X : Fin n → ℝ) (hX : ∀ j, 0 < X j)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    0 < orderStat1 X m := by
  rw [orderStat1_of_mem X hm1 hmn]
  have h0 : 0 < TauCeti.orderStatistic ⟨0, by omega⟩ X := by
    by_contra! hle
    obtain ⟨j, hj⟩ := Finset.card_pos.mp ((TauCeti.orderStatistic_le_iff ⟨0, by omega⟩ X 0).mp hle)
    rw [Finset.mem_filter] at hj
    exact (hX j).not_ge hj.2
  exact lt_of_lt_of_le h0 (orderStatistic_le_orderStatistic X (Fin.mk_le_mk.mpr (Nat.zero_le _)))

/-- Positive scaling commutes with `orderStat1`: for `0 ≤ c`,
`orderStat1 (fun j ↦ c * X j) m = c * orderStat1 X m`. -/
theorem orderStat1_const_mul {n : ℕ} (X : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    orderStat1 (fun j ↦ c * X j) m = c * orderStat1 X m := by
  by_cases hm : 1 ≤ m ∧ m ≤ n
  · rw [orderStat1_of_mem _ hm.1 hm.2, orderStat1_of_mem _ hm.1 hm.2]
    exact TauCeti.orderStatistic_comp_of_monotone (fun x : ℝ ↦ c * x)
      (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc) ⟨m - 1, by omega⟩ X
  · rw [orderStat1_def, dite_eq_right hm, orderStat1_def, dite_eq_right hm, mul_zero]

/-- Hill's semi-parametric EVI estimator $\hat{\gamma}^H(n, k) =
\frac{1}{k} \sum_{i=1}^k \ln(X_{(n-i+1)} / X_{(n-k)})$. -/
noncomputable def hillEstimatorSample {n : ℕ} (X : Fin n → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
    Real.log (orderStat1 X (n - i + 1) / orderStat1 X (n - k))

/-- Definitional unfolding of `hillEstimatorSample`. -/
theorem hillEstimatorSample_def {n : ℕ} (X : Fin n → ℝ) (k : ℕ) :
    hillEstimatorSample X k =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
        Real.log (orderStat1 X (n - i + 1) / orderStat1 X (n - k)) := rfl

/-- Explicit `TauCeti.orderStatistic` form of `hillEstimatorSample` for `1 ≤ k` and `k + 1 ≤ n`. -/
theorem hillEstimatorSample_apply {n : ℕ} (X : Fin n → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n) :
    hillEstimatorSample X k =
      (k : ℝ)⁻¹ * ∑ i ∈ (Finset.Icc 1 k).attach,
        Real.log (TauCeti.orderStatistic
          ⟨n - i.1, by have := (Finset.mem_Icc.mp i.2).1; omega⟩ X /
          TauCeti.orderStatistic ⟨n - k - 1, by omega⟩ X) := by
  rw [hillEstimatorSample_def, ← Finset.sum_attach (Finset.Icc 1 k)]
  refine congrArg ((k : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp i.2
  rw [orderStat1_of_mem X (by omega) (by omega), orderStat1_of_mem X (by omega) (by omega),
    show (⟨n - i.1 + 1 - 1, by omega⟩ : Fin n) = ⟨n - i.1, by omega⟩ from
      Fin.ext (by dsimp only; omega)]

/-- Second log-moment statistic $S_{n,k} = \frac{1}{k} \sum_{i=1}^k
(\ln X_{(n-i+1)} - \ln X_{(n-k)})^2$. -/
noncomputable def secondLogMomentSample {n : ℕ} (X : Fin n → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
    (Real.log (orderStat1 X (n - i + 1)) - Real.log (orderStat1 X (n - k))) ^ 2

/-- Definitional unfolding of `secondLogMomentSample`. -/
theorem secondLogMomentSample_def {n : ℕ} (X : Fin n → ℝ) (k : ℕ) :
    secondLogMomentSample X k =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
        (Real.log (orderStat1 X (n - i + 1)) - Real.log (orderStat1 X (n - k))) ^ 2 := rfl

/-- Dekkers–Einmahl–de Haan moment EVI estimator $\hat{\gamma}^M_{n,k} =
\hat{\gamma}^H(n,k) + 1 - \frac{1}{2}(1 - (\hat{\gamma}^H(n,k))^2 / S_{n,k})^{-1}$. -/
noncomputable def momentEstimatorSample {n : ℕ} (X : Fin n → ℝ) (k : ℕ) : ℝ :=
  hillEstimatorSample X k + 1 -
    (1 / 2 : ℝ) * (1 - (hillEstimatorSample X k) ^ 2 / secondLogMomentSample X k)⁻¹

/-- Definitional unfolding of `momentEstimatorSample`. -/
theorem momentEstimatorSample_def {n : ℕ} (X : Fin n → ℝ) (k : ℕ) :
    momentEstimatorSample X k = hillEstimatorSample X k + 1 -
      (1 / 2 : ℝ) * (1 - (hillEstimatorSample X k) ^ 2 / secondLogMomentSample X k)⁻¹ := rfl

/-- Auxiliary statistic $UH_i = X_{(n-i)} \hat{\gamma}^H(n, i)$ for the UH estimator. -/
noncomputable def uhAuxStat {n : ℕ} (X : Fin n → ℝ) (i : ℕ) : ℝ :=
  orderStat1 X (n - i) * hillEstimatorSample X i

/-- Definitional unfolding of `uhAuxStat`. -/
theorem uhAuxStat_def {n : ℕ} (X : Fin n → ℝ) (i : ℕ) :
    uhAuxStat X i = orderStat1 X (n - i) * hillEstimatorSample X i := rfl

/-- Beirlant–Vynckier–Teugels UH estimator $\hat{\gamma}^{UH}_{n,k} =
\frac{1}{k} \sum_{i=1}^k \ln UH_i - \ln UH_{k+1}$. -/
noncomputable def uhEstimatorSample {n : ℕ} (X : Fin n → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, Real.log (uhAuxStat X i) -
    Real.log (uhAuxStat X (k + 1))

/-- Definitional unfolding of `uhEstimatorSample`. -/
theorem uhEstimatorSample_def {n : ℕ} (X : Fin n → ℝ) (k : ℕ) :
    uhEstimatorSample X k = (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, Real.log (uhAuxStat X i) -
      Real.log (uhAuxStat X (k + 1)) := rfl

/-- Auxiliary statistic $L_n^{(1)}(k) = 1 - \frac{1}{k} \sum_{i=1}^k
\frac{X_{(n-k)}}{X_{(n-i+1)}}$ for the mixed-moment estimator. -/
noncomputable def mixedMomentL1 {n : ℕ} (X : Fin n → ℝ) (k : ℕ) : ℝ :=
  1 - (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, orderStat1 X (n - k) / orderStat1 X (n - i + 1)

/-- Definitional unfolding of `mixedMomentL1`. -/
theorem mixedMomentL1_def {n : ℕ} (X : Fin n → ℝ) (k : ℕ) :
    mixedMomentL1 X k = 1 - (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
      orderStat1 X (n - k) / orderStat1 X (n - i + 1) := rfl

/-- Auxiliary ratio $\widehat{\varphi}_n(k) = \frac{\hat{\gamma}^H(n,k) - L_n^{(1)}(k)}
{(L_n^{(1)}(k))^2}$ for the mixed-moment estimator. -/
noncomputable def mixedMomentPhi {n : ℕ} (X : Fin n → ℝ) (k : ℕ) : ℝ :=
  (hillEstimatorSample X k - mixedMomentL1 X k) / (mixedMomentL1 X k) ^ 2

/-- Definitional unfolding of `mixedMomentPhi`. -/
theorem mixedMomentPhi_def {n : ℕ} (X : Fin n → ℝ) (k : ℕ) :
    mixedMomentPhi X k =
      (hillEstimatorSample X k - mixedMomentL1 X k) / (mixedMomentL1 X k) ^ 2 := rfl

/-- Fraga Alves–Gomes–de Haan–Neves mixed-moment EVI estimator $\widehat{\gamma}_n^{MM}(k) =
\frac{\widehat{\varphi}_n(k) - 1}{1 + 2 \min(\widehat{\varphi}_n(k) - 1, 0)}$. -/
noncomputable def mixedMomentEstimatorSample {n : ℕ} (X : Fin n → ℝ) (k : ℕ) : ℝ :=
  (mixedMomentPhi X k - 1) / (1 + 2 * min (mixedMomentPhi X k - 1) 0)

/-- Definitional unfolding of `mixedMomentEstimatorSample`. -/
theorem mixedMomentEstimatorSample_def {n : ℕ} (X : Fin n → ℝ) (k : ℕ) :
    mixedMomentEstimatorSample X k =
      (mixedMomentPhi X k - 1) / (1 + 2 * min (mixedMomentPhi X k - 1) 0) := rfl

/-- Positive scale invariance of `hillEstimatorSample`. -/
theorem hillEstimatorSample_const_mul {n : ℕ} (X : Fin n → ℝ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    hillEstimatorSample (fun j ↦ c * X j) k = hillEstimatorSample X k := by
  rw [hillEstimatorSample_def, hillEstimatorSample_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [orderStat1_const_mul X hc.le (n - i + 1), orderStat1_const_mul X hc.le (n - k),
    mul_div_mul_left _ _ hc.ne']

/-- Positive scale invariance of `secondLogMomentSample` on positive samples. -/
theorem secondLogMomentSample_const_mul {n : ℕ} (X : Fin n → ℝ) (hX : ∀ j, 0 < X j)
    {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k + 1 ≤ n) :
    secondLogMomentSample (fun j ↦ c * X j) k = secondLogMomentSample X k := by
  rw [secondLogMomentSample_def, secondLogMomentSample_def]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
  have hpos1 : 0 < orderStat1 X (n - i + 1) := orderStat1_pos X hX (by omega) (by omega)
  have hpos2 : 0 < orderStat1 X (n - k) := orderStat1_pos X hX (by omega) (by omega)
  rw [orderStat1_const_mul X hc.le (n - i + 1), orderStat1_const_mul X hc.le (n - k),
    Real.log_mul hc.ne' hpos1.ne', Real.log_mul hc.ne' hpos2.ne']
  ring

/-- Positive scale invariance of `momentEstimatorSample` on positive samples. -/
theorem momentEstimatorSample_const_mul {n : ℕ} (X : Fin n → ℝ) (hX : ∀ j, 0 < X j)
    {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k + 1 ≤ n) :
    momentEstimatorSample (fun j ↦ c * X j) k = momentEstimatorSample X k := by
  rw [momentEstimatorSample_def, momentEstimatorSample_def,
    hillEstimatorSample_const_mul X hc k, secondLogMomentSample_const_mul X hX hc hk]

/-- Positive scaling of `uhAuxStat`: `uhAuxStat (fun j ↦ c * X j) i = c * uhAuxStat X i`. -/
theorem uhAuxStat_const_mul {n : ℕ} (X : Fin n → ℝ) {c : ℝ} (hc : 0 < c) (i : ℕ) :
    uhAuxStat (fun j ↦ c * X j) i = c * uhAuxStat X i := by
  rw [uhAuxStat_def, uhAuxStat_def, orderStat1_const_mul X hc.le (n - i),
    hillEstimatorSample_const_mul X hc i, mul_assoc]

/-- Positive scale invariance of `uhEstimatorSample` when `uhAuxStat X i` is nonzero for
`1 ≤ i ≤ k + 1`. -/
theorem uhEstimatorSample_const_mul {n : ℕ} (X : Fin n → ℝ) {c : ℝ} (hc : 0 < c)
    {k : ℕ} (hk : 1 ≤ k) (huh : ∀ i ∈ Finset.Icc 1 (k + 1), uhAuxStat X i ≠ 0) :
    uhEstimatorSample (fun j ↦ c * X j) k = uhEstimatorSample X k := by
  rw [uhEstimatorSample_def, uhEstimatorSample_def]
  have hsum : ∑ i ∈ Finset.Icc 1 k, Real.log (uhAuxStat (fun j ↦ c * X j) i) =
      (k : ℝ) * Real.log c + ∑ i ∈ Finset.Icc 1 k, Real.log (uhAuxStat X i) := by
    have hpt : ∀ i ∈ Finset.Icc 1 k,
        Real.log (uhAuxStat (fun j ↦ c * X j) i) = Real.log c + Real.log (uhAuxStat X i) := by
      intro i hi
      obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
      have hi' : i ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨hi1, by omega⟩
      rw [uhAuxStat_const_mul X hc i, Real.log_mul hc.ne' (huh i hi')]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      show k + 1 - 1 = k by omega, nsmul_eq_mul]
  have hk1_mem : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  rw [hsum, uhAuxStat_const_mul X hc (k + 1), Real.log_mul hc.ne' (huh (k + 1) hk1_mem)]
  field_simp [Nat.cast_ne_zero.mpr (by omega : k ≠ 0)]
  ring

/-- Positive scale invariance of `uhEstimatorSample` on positive samples with distinct top two
order statistics `orderStat1 X (n - 1) < orderStat1 X n` (`1 ≤ k`, `k + 2 ≤ n`). -/
theorem uhEstimatorSample_const_mul_of_pos {n : ℕ} (X : Fin n → ℝ) (hX : ∀ j, 0 < X j)
    {c : ℝ} (hc : 0 < c) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ n)
    (hstrict : orderStat1 X (n - 1) < orderStat1 X n) :
    uhEstimatorSample (fun j ↦ c * X j) k = uhEstimatorSample X k := by
  refine uhEstimatorSample_const_mul X hc hk1 fun i hi ↦ ?_
  obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
  rw [uhAuxStat_def]
  have hord_pos : 0 < orderStat1 X (n - i) := orderStat1_pos X hX (by omega) (by omega)
  have hhill_pos : 0 < hillEstimatorSample X i := by
    rw [hillEstimatorSample_def]
    refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) ?_
    refine Finset.sum_pos' (fun m hm ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hi1⟩, ?_⟩
    · obtain ⟨hm1, hmi⟩ := Finset.mem_Icc.mp hm
      have hm1_pos : 0 < orderStat1 X (n - i) := orderStat1_pos X hX (by omega) (by omega)
      exact Real.log_nonneg ((one_le_div hm1_pos).mpr
        (orderStat1_mono X (by omega) (by omega) (by omega)))
    · rw [Nat.sub_one_add_one (by omega)]
      have hm1_pos : 0 < orderStat1 X (n - i) := orderStat1_pos X hX (by omega) (by omega)
      have hm_le : orderStat1 X (n - i) ≤ orderStat1 X (n - 1) :=
        orderStat1_mono X (by omega) (by omega) (by omega)
      exact Real.log_pos ((one_lt_div hm1_pos).mpr (lt_of_le_of_lt hm_le hstrict))
  exact (mul_pos hord_pos hhill_pos).ne'

/-- Positive scale invariance of `mixedMomentL1`. -/
theorem mixedMomentL1_const_mul {n : ℕ} (X : Fin n → ℝ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    mixedMomentL1 (fun j ↦ c * X j) k = mixedMomentL1 X k := by
  rw [mixedMomentL1_def, mixedMomentL1_def]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [orderStat1_const_mul X hc.le (n - k), orderStat1_const_mul X hc.le (n - i + 1),
    mul_div_mul_left _ _ hc.ne']

/-- Positive scale invariance of `mixedMomentPhi`. -/
theorem mixedMomentPhi_const_mul {n : ℕ} (X : Fin n → ℝ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    mixedMomentPhi (fun j ↦ c * X j) k = mixedMomentPhi X k := by
  rw [mixedMomentPhi_def, mixedMomentPhi_def, hillEstimatorSample_const_mul X hc k,
    mixedMomentL1_const_mul X hc k]

/-- Positive scale invariance of `mixedMomentEstimatorSample`. -/
theorem mixedMomentEstimatorSample_const_mul {n : ℕ} (X : Fin n → ℝ) {c : ℝ} (hc : 0 < c)
    (k : ℕ) :
    mixedMomentEstimatorSample (fun j ↦ c * X j) k = mixedMomentEstimatorSample X k := by
  rw [mixedMomentEstimatorSample_def, mixedMomentEstimatorSample_def,
    mixedMomentPhi_const_mul X hc k]

/-- **Cauchy–Schwarz bound** between Hill's estimator and the second log-moment:
$(\hat{\gamma}^H(n,k))^2 \le S_{n,k}$ for any positive sample `X` and `1 ≤ k`, `k + 1 ≤ n`. -/
theorem hillEstimatorSample_sq_le_secondLogMomentSample {n : ℕ} (X : Fin n → ℝ)
    (hX : ∀ j, 0 < X j) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n) :
    (hillEstimatorSample X k) ^ 2 ≤ secondLogMomentSample X k := by
  let f : ℕ → ℝ := fun i ↦
    Real.log (orderStat1 X (n - i + 1)) - Real.log (orderStat1 X (n - k))
  have hhill_eq : hillEstimatorSample X k = (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, f i := by
    rw [hillEstimatorSample_def]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    exact Real.log_div (orderStat1_pos X hX (by omega) (by omega)).ne'
      (orderStat1_pos X hX (by omega) (by omega)).ne'
  have hsec_eq : secondLogMomentSample X k = (k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, (f i) ^ 2 := rfl
  rw [hhill_eq, hsec_eq]
  have hcs := sum_div_card_sq_le_sum_sq_div_card (s := Finset.Icc 1 k) (f := f)
  have hcard : ((Finset.Icc 1 k).card : ℝ) = k := by
    rw [Nat.card_Icc, show k + 1 - 1 = k by omega]
  rw [hcard] at hcs
  simpa only [div_eq_inv_mul] using hcs

/-- Nonnegativity of $L_n^{(1)}(k)$ (`0 ≤ mixedMomentL1 X k`) on positive samples for `1 ≤ k`,
`k + 1 ≤ n`. -/
theorem mixedMomentL1_nonneg {n : ℕ} (X : Fin n → ℝ) (hX : ∀ j, 0 < X j)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n) :
    0 ≤ mixedMomentL1 X k := by
  rw [mixedMomentL1_def, sub_nonneg]
  have hsum_le : ∑ i ∈ Finset.Icc 1 k, orderStat1 X (n - k) / orderStat1 X (n - i + 1) ≤
      ∑ _i ∈ Finset.Icc 1 k, (1 : ℝ) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    exact (div_le_one (orderStat1_pos X hX (by omega) (by omega))).mpr
      (orderStat1_mono X (by omega) (by omega) (by omega))
  have hconst : (∑ _i ∈ Finset.Icc 1 k, (1 : ℝ)) = k := by
    rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul, mul_one]
  rw [hconst] at hsum_le
  exact (inv_mul_le_one₀ (Nat.cast_pos.mpr (by omega))).mpr hsum_le

/-- Strict upper bound $L_n^{(1)}(k) < 1$ (`mixedMomentL1 X k < 1`) on positive samples for `1 ≤ k`,
`k + 1 ≤ n`. -/
theorem mixedMomentL1_lt_one {n : ℕ} (X : Fin n → ℝ) (hX : ∀ j, 0 < X j)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n) :
    mixedMomentL1 X k < 1 := by
  rw [mixedMomentL1_def, sub_lt_self_iff]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) ?_
  refine Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩⟩
  obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
  exact div_pos (orderStat1_pos X hX (by omega) (by omega))
    (orderStat1_pos X hX (by omega) (by omega))

/-- Every vertex with a positive node triangle count has degree at least `2`. -/
theorem two_le_degree_of_nodeTriangleCount_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} (hv : 0 < nodeTriangleCount G v) :
    2 ≤ G.degree v := by
  have hle := two_mul_nodeTriangleCount_le G v
  by_contra! hdeg
  have hzero : G.degree v * (G.degree v - 1) = 0 := by
    simp [Nat.sub_eq_zero_of_le (by omega : G.degree v ≤ 1)]
  omega

/-- **Data-filtering monotonicity**: the number of vertices involved in at least one triangle
(`0 < nodeTriangleCount G v`) is at most the number of non-isolated vertices (`0 < G.degree v`). -/
theorem card_filter_nodeTriangleCount_pos_le_degree_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun v ↦ 0 < nodeTriangleCount G v).card ≤
      (Finset.univ.filter fun v ↦ 0 < G.degree v).card := by
  refine Finset.card_le_card fun v hv ↦ ?_
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, Nat.lt_of_lt_of_le (by norm_num) (two_le_degree_of_nodeTriangleCount_pos G hv.2)⟩

end SemiParametricEstimators

/-! ### 3. Uniform Node Deletion Rule (iii) and Uniform Edge Deletion Rule (iv) -/

section GraphDeletionRules

/-- Rule (iii) single-node deletion: removes vertex `v : Fin (n + 1)` and all edges incident to `v`
from `G : SimpleGraph (Fin (n + 1))` via `v.succAboveEmb`. -/
def deleteNode {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) :
    SimpleGraph (Fin n) :=
  G.comap v.succAboveEmb

/-- Definitional unfolding of `deleteNode`. -/
theorem deleteNode_def {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) :
    deleteNode G v = G.comap v.succAboveEmb := rfl

/-- Adjacency characterization in `deleteNode G v`. -/
@[simp, grind =]
theorem deleteNode_adj {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1))
    (x y : Fin n) :
    (deleteNode G v).Adj x y ↔ G.Adj (v.succAbove x) (v.succAbove y) := Iff.rfl

instance instDecidableRelDeleteNodeAdj {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] (v : Fin (n + 1)) :
    DecidableRel (deleteNode G v).Adj := fun x y ↦ by
  rw [deleteNode_adj]
  infer_instance

/-- Edge count conservation under node deletion: deleting `v` removes exactly `G.degree v`
edges. -/
theorem card_edgeFinset_deleteNode {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (v : Fin (n + 1)) :
    (deleteNode G v).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := G.edgeFinset) (fun e : Sym2 (Fin (n + 1)) ↦ v ∈ e)
  have hinc : (G.edgeFinset.filter fun e ↦ v ∈ e).card = G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree]
    congr 1
    ext e
    simp only [Finset.mem_filter, mem_edgeFinset, SimpleGraph.mem_incidenceFinset]
    rfl
  have hnon : (G.edgeFinset.filter fun e ↦ ¬ (v ∈ e)).card = (deleteNode G v).edgeFinset.card := by
    symm
    refine Finset.card_bij (fun e _ ↦ e.map v.succAbove) ?_ ?_ ?_
    · intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        rw [Finset.mem_filter, mem_edgeFinset]
        exact ⟨he, by simp [Sym2.mem_iff]⟩
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective v.succAboveEmb.injective heq
    · intro e he
      rw [Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨hadj, hnot⟩ := he
        have hav : a ≠ v := fun h ↦ hnot (by simp [h])
        have hbv : b ≠ v := fun h ↦ hnot (by simp [h])
        obtain ⟨x, rfl⟩ : a ∈ Set.range v.succAbove := by rw [Fin.range_succAbove]; exact hav
        obtain ⟨y, rfl⟩ : b ∈ Set.range v.succAbove := by rw [Fin.range_succAbove]; exact hbv
        exact ⟨s(x, y), mem_edgeFinset.mpr hadj, rfl⟩
  omega

/-- Total triangle count conservation under node deletion: deleting `v` reduces
`totalTriangleCountReal G` by `nodeTriangleCount G v`. -/
theorem totalTriangleCountReal_deleteNode {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    [DecidableRel G.Adj] (v : Fin (n + 1)) :
    totalTriangleCountReal (deleteNode G v) + (nodeTriangleCount G v : ℝ) =
      totalTriangleCountReal G := by
  classical
  rw [totalTriangleCountReal_eq_card_cliqueFinset, totalTriangleCountReal_eq_card_cliqueFinset,
    nodeTriangleCount_eq_card_cliqueFinset]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := G.cliqueFinset 3) (fun T : Finset (Fin (n + 1)) ↦ v ∈ T)
  have hnon : ((G.cliqueFinset 3).filter fun T ↦ ¬ (v ∈ T)).card =
      ((deleteNode G v).cliqueFinset 3).card := by
    symm
    refine Finset.card_bij (fun T _ ↦ T.map v.succAboveEmb) ?_ ?_ ?_
    · intro T hT
      rw [mem_cliqueFinset_iff, isNClique_iff] at hT
      obtain ⟨hpairwise, hcard⟩ := hT
      rw [Finset.mem_filter, mem_cliqueFinset_iff, isNClique_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
        obtain ⟨x, hx, rfl⟩ := ha
        obtain ⟨y, hy, rfl⟩ := hb
        exact hpairwise hx hy (fun h ↦ hab (by rw [h]))
      · rw [Finset.card_map, hcard]
      · simp [Fin.succAbove_ne]
    · intro T₁ _ T₂ _ heq
      exact Finset.map_injective v.succAboveEmb heq
    · intro S hS
      rw [Finset.mem_filter, mem_cliqueFinset_iff, isNClique_iff] at hS
      obtain ⟨⟨hpairwise, hcard⟩, hvS⟩ := hS
      let T : Finset (Fin n) := Finset.univ.filter fun x ↦ v.succAbove x ∈ S
      have hmap : T.map v.succAboveEmb = S := by
        ext a
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, T]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro haS
          have hav : a ≠ v := fun h ↦ hvS (h ▸ haS)
          obtain ⟨x, rfl⟩ : a ∈ Set.range v.succAbove := by rw [Fin.range_succAbove]; exact hav
          exact ⟨x, haS, rfl⟩
      refine ⟨T, ?_, hmap⟩
      rw [mem_cliqueFinset_iff, isNClique_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, T] at hx hy
        exact hpairwise hx hy (v.succAboveEmb.injective.ne hxy)
      · rw [← Finset.card_map v.succAboveEmb, hmap, hcard]
  have hnat : ((deleteNode G v).cliqueFinset 3).card +
      ((G.cliqueFinset 3).filter (v ∈ ·)).card = (G.cliqueFinset 3).card := by omega
  exact_mod_cast hnat

/-- Uniform node deletion transition distribution `uniformNodeDeletePMF G` on `SimpleGraph (Fin n)`
induced by choosing `v : Fin (n + 1)` uniformly at random and deleting `v`. -/
noncomputable def uniformNodeDeletePMF {n : ℕ} (G : SimpleGraph (Fin (n + 1))) :
    PMF (SimpleGraph (Fin n)) :=
  (PMF.ofFintype (fun _ : Fin (n + 1) ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _))).map
    (deleteNode G)

/-- Definitional unfolding of `uniformNodeDeletePMF`. -/
theorem uniformNodeDeletePMF_def {n : ℕ} (G : SimpleGraph (Fin (n + 1))) :
    uniformNodeDeletePMF G =
      (PMF.ofFintype (fun _ : Fin (n + 1) ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
        (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _))).map
        (deleteNode G) := rfl

/-- Pointwise mass formula for `uniformNodeDeletePMF G`. -/
theorem uniformNodeDeletePMF_apply {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (H : SimpleGraph (Fin n)) [DecidablePred fun v : Fin (n + 1) ↦ deleteNode G v = H] :
    uniformNodeDeletePMF G H =
      ((Finset.univ.filter fun v : Fin (n + 1) ↦ deleteNode G v = H).card : ℝ≥0∞) *
        ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [uniformNodeDeletePMF_def, PMF.map_apply, tsum_fintype]
  trans ∑ v : Fin (n + 1), if deleteNode G v = H then ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [PMF.ofFintype_apply]
    by_cases hv : deleteNode G v = H
    · rw [ite_eq_left hv.symm, ite_eq_left hv]
    · rw [ite_eq_right (Ne.symm hv), ite_eq_right hv]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Support characterization of `uniformNodeDeletePMF G`. -/
theorem mem_support_uniformNodeDeletePMF_iff {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (H : SimpleGraph (Fin n)) :
    H ∈ (uniformNodeDeletePMF G).support ↔ ∃ v : Fin (n + 1), deleteNode G v = H := by
  rw [uniformNodeDeletePMF_def, PMF.mem_support_map_iff]
  simp [ENNReal.inv_eq_zero]

/-- Rule (iv) single-edge deletion: removes edge `e : Sym2 (Fin n)` from
`G : SimpleGraph (Fin n)`. -/
def deleteSingleEdge {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    SimpleGraph (Fin n) :=
  G.deleteEdges {e}

/-- Definitional unfolding of `deleteSingleEdge`. -/
theorem deleteSingleEdge_def {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    deleteSingleEdge G e = G.deleteEdges {e} := rfl

/-- Adjacency characterization in `deleteSingleEdge G e`. -/
@[simp, grind =]
theorem deleteSingleEdge_adj {n : ℕ} (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n))
    (x y : Fin n) :
    (deleteSingleEdge G e).Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ e := by
  rw [deleteSingleEdge_def, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]

instance instDecidableRelDeleteSingleEdgeAdj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Sym2 (Fin n)) :
    DecidableRel (deleteSingleEdge G e).Adj := fun x y ↦ by
  rw [deleteSingleEdge_adj]
  infer_instance

/-- Deleting an existing edge `e ∈ G.edgeFinset` reduces the edge count by `1`. -/
theorem card_edgeFinset_deleteSingleEdge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) :
    (deleteSingleEdge G e).edgeFinset.card + 1 = G.edgeFinset.card := by
  have herase : (deleteSingleEdge G e).edgeFinset = G.edgeFinset.erase e := by
    ext e'
    induction e' using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, deleteSingleEdge_adj, Finset.mem_erase, ne_eq]
      tauto
  rw [herase]
  exact Finset.card_erase_add_one he

/-- Node triangle counts are nonincreasing under single-edge deletion. -/
theorem nodeTriangleCount_deleteSingleEdge_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Sym2 (Fin n)) (v : Fin n) :
    nodeTriangleCount (deleteSingleEdge G e) v ≤ nodeTriangleCount G v := by
  rw [nodeTriangleCount_eq_card_cliqueFinset, nodeTriangleCount_eq_card_cliqueFinset]
  refine Finset.card_le_card fun T hT ↦ ?_
  rw [Finset.mem_filter, mem_cliqueFinset_iff, isNClique_iff] at hT ⊢
  exact ⟨⟨fun x hx y hy hxy ↦ (hT.1.1 hx hy hxy).1, hT.1.2⟩, hT.2⟩

/-- Total triangle count is nonincreasing under single-edge deletion. -/
theorem totalTriangleCountReal_deleteSingleEdge_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Sym2 (Fin n)) :
    totalTriangleCountReal (deleteSingleEdge G e) ≤ totalTriangleCountReal G := by
  rw [totalTriangleCountReal_def, totalTriangleCountReal_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ ↦ ?_) (by norm_num)
  exact_mod_cast nodeTriangleCount_deleteSingleEdge_le G e v

/-- Uniform edge deletion transition distribution `uniformEdgeDeletePMF G` on `SimpleGraph (Fin n)`:
uniform over `G.edgeFinset` when `G` has at least one edge, and `PMF.pure G` otherwise. -/
noncomputable def uniformEdgeDeletePMF {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : PMF (SimpleGraph (Fin n)) :=
  if h : G.edgeFinset.Nonempty then
    (PMF.ofFinset
      (fun e : Sym2 (Fin n) ↦ if e ∈ G.edgeFinset then (G.edgeFinset.card : ℝ≥0∞)⁻¹ else 0)
      G.edgeFinset
      (by
        rw [Finset.sum_congr rfl fun e he ↦ ite_eq_left he, Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h.card_pos.ne')
          (ENNReal.natCast_ne_top _))
      (fun _ he ↦ ite_eq_right he)).map (deleteSingleEdge G)
  else
    PMF.pure G

/-- Definitional unfolding of `uniformEdgeDeletePMF`. -/
theorem uniformEdgeDeletePMF_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    uniformEdgeDeletePMF G =
      if h : G.edgeFinset.Nonempty then
        (PMF.ofFinset
          (fun e : Sym2 (Fin n) ↦ if e ∈ G.edgeFinset then (G.edgeFinset.card : ℝ≥0∞)⁻¹ else 0)
          G.edgeFinset
          (by
            rw [Finset.sum_congr rfl fun e he ↦ ite_eq_left he, Finset.sum_const, nsmul_eq_mul]
            exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h.card_pos.ne')
              (ENNReal.natCast_ne_top _))
          (fun _ he ↦ ite_eq_right he)).map (deleteSingleEdge G)
      else
        PMF.pure G := rfl

/-- When `G.edgeFinset` is empty, `uniformEdgeDeletePMF G` equals `PMF.pure G`. -/
theorem uniformEdgeDeletePMF_of_empty {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.edgeFinset = ∅) :
    uniformEdgeDeletePMF G = PMF.pure G := by
  rw [uniformEdgeDeletePMF_def, dite_eq_right (by simp [h])]

/-- Every edge-deleted graph `deleteSingleEdge G e` (`e ∈ G.edgeFinset`) has probability mass
`(G.edgeFinset.card : ℝ≥0∞)⁻¹` under `uniformEdgeDeletePMF G`. -/
theorem uniformEdgeDeletePMF_apply_deleteSingleEdge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) :
    uniformEdgeDeletePMF G (deleteSingleEdge G e) = (G.edgeFinset.card : ℝ≥0∞)⁻¹ := by
  have hne : G.edgeFinset.Nonempty := ⟨e, he⟩
  rw [uniformEdgeDeletePMF_def, dite_eq_left hne, PMF.map_apply, tsum_fintype]
  have hinj : ∀ e' ∈ G.edgeFinset, deleteSingleEdge G e = deleteSingleEdge G e' → e' = e := by
    intro e' _ heq
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := mem_edgeFinset.mp he
      have hnot : ¬ (deleteSingleEdge G s(x, y)).Adj x y := by simp
      rw [heq, deleteSingleEdge_adj] at hnot
      have hxy : s(x, y) = e' := by tauto
      exact hxy.symm
  trans ∑ e' : Sym2 (Fin n), if e' = e then (G.edgeFinset.card : ℝ≥0∞)⁻¹ else 0
  · refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [PMF.ofFinset_apply]
    by_cases he' : e' ∈ G.edgeFinset
    · by_cases hsame : e' = e
      · subst hsame
        rw [ite_eq_left rfl, ite_eq_left he, ite_eq_left rfl]
      · have hneq : deleteSingleEdge G e ≠ deleteSingleEdge G e' :=
          fun h ↦ hsame (hinj e' he' h)
        rw [ite_eq_right hneq, ite_eq_right hsame]
    · by_cases hsame : e' = e
      · exact False.elim (he' (hsame ▸ he))
      · rw [ite_eq_right he', ite_self, ite_eq_right hsame]
  · rw [Finset.sum_ite_eq' Finset.univ e]
    simp

end GraphDeletionRules

/-! ### 4. Benchmark Initial Graphs $G'_0 = K_3$, $G''_0 = K_{12}$, and 20-Sample Means -/

section BenchmarkGraphsAndSampleMeans

private lemma card_edgeFinset_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  subst h
  exact Finset.card_bij (fun x _ ↦ x) (fun _ hx ↦ by simpa using hx)
    (fun _ _ _ _ h ↦ h) (fun x hx ↦ ⟨x, by simpa using hx, rfl⟩)

private lemma degree_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (u : V) :
    G₁.degree u = G₂.degree u := by
  subst h
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun x _ ↦ x) (fun _ hx ↦ by simpa using hx)
    (fun _ _ _ _ h ↦ h) (fun x hx ↦ ⟨x, by simpa using hx, rfl⟩)

private lemma nodeTriangleCount_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (u : V) :
    nodeTriangleCount G₁ u = nodeTriangleCount G₂ u := by
  subst h; congr 1

private lemma vertexClusteringCoeff_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (u : V) :
    G₁.vertexClusteringCoeff u = G₂.vertexClusteringCoeff u := by
  subst h; congr 1

private lemma localClusteringCoeff_eq_of_eq {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.localClusteringCoeff = G₂.localClusteringCoeff := by
  subst h; congr 1

/-- First benchmark initial graph $G'_0 = K_3$ (complete graph on `3` vertices). -/
def benchmarkTriangleG0 : SimpleGraph (Fin 3) := ⊤

/-- Definitional unfolding of `benchmarkTriangleG0`. -/
theorem benchmarkTriangleG0_def : benchmarkTriangleG0 = (⊤ : SimpleGraph (Fin 3)) := rfl

instance instDecidableRelBenchmarkTriangleG0Adj : DecidableRel benchmarkTriangleG0.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 3)).Adj)

/-- Second benchmark initial graph $G''_0 = K_{12}$ (icosahedron with all diagonals, i.e. complete
graph on `12` vertices). -/
def benchmarkIcosahedronCompleteG0 : SimpleGraph (Fin 12) := ⊤

/-- Definitional unfolding of `benchmarkIcosahedronCompleteG0`. -/
theorem benchmarkIcosahedronCompleteG0_def :
    benchmarkIcosahedronCompleteG0 = (⊤ : SimpleGraph (Fin 12)) := rfl

instance instDecidableRelBenchmarkIcosahedronCompleteG0Adj :
    DecidableRel benchmarkIcosahedronCompleteG0.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 12)).Adj)

/-- Edge count of $G'_0 = K_3$ is `3`. -/
theorem card_edgeFinset_benchmarkTriangleG0 : benchmarkTriangleG0.edgeFinset.card = 3 := by
  rw [card_edgeFinset_eq_of_eq benchmarkTriangleG0_def,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- Vertex and edge counts of $G'_0 = K_3$ are `3` and `3`. -/
theorem card_vertex_and_edge_benchmarkTriangleG0 :
    Fintype.card (Fin 3) = 3 ∧ benchmarkTriangleG0.edgeFinset.card = 3 :=
  ⟨Fintype.card_fin 3, card_edgeFinset_benchmarkTriangleG0⟩

/-- Every vertex of $G'_0 = K_3$ has degree `2`. -/
theorem degree_benchmarkTriangleG0 (v : Fin 3) : benchmarkTriangleG0.degree v = 2 := by
  rw [degree_eq_of_eq benchmarkTriangleG0_def v,
    (SimpleGraph.degree_eq_card_sub_one (G := (⊤ : SimpleGraph (Fin 3))) v).mpr fun _ h ↦ h,
    Fintype.card_fin]

/-- Every vertex of $G'_0 = K_3$ has node triangle count `1`. -/
theorem nodeTriangleCount_benchmarkTriangleG0 (v : Fin 3) :
    nodeTriangleCount benchmarkTriangleG0 v = 1 := by
  rw [nodeTriangleCount_eq_of_eq benchmarkTriangleG0_def v]
  have h2 := two_mul_nodeTriangleCount (⊤ : SimpleGraph (Fin 3)) v
  rw [SimpleGraph.triangleCountAt_top_fin] at h2
  omega

/-- Every vertex of $G'_0 = K_3$ has local clustering coefficient `1`. -/
theorem vertexClusteringCoeff_benchmarkTriangleG0 (v : Fin 3) :
    benchmarkTriangleG0.vertexClusteringCoeff v = 1 := by
  rw [vertexClusteringCoeff_eq_of_eq benchmarkTriangleG0_def v]
  exact SimpleGraph.vertexClusteringCoeff_top_fin (by norm_num) v

/-- The average local clustering coefficient of $G'_0 = K_3$ is `1`. -/
theorem localClusteringCoeff_benchmarkTriangleG0 :
    benchmarkTriangleG0.localClusteringCoeff = 1 := by
  rw [localClusteringCoeff_eq_of_eq benchmarkTriangleG0_def]
  exact SimpleGraph.localClusteringCoeff_top_fin (by norm_num)

/-- All `3` vertices of $G'_0 = K_3$ belong to `activeClusteringVertices benchmarkTriangleG0`. -/
theorem activeClusteringVertices_benchmarkTriangleG0 :
    activeClusteringVertices benchmarkTriangleG0 = Finset.univ := by
  ext v; simp [mem_activeClusteringVertices, vertexClusteringCoeff_benchmarkTriangleG0 v]

/-- Cardinality of `activeClusteringVertices benchmarkTriangleG0` is `3` (and at least `2`). -/
theorem card_activeClusteringVertices_benchmarkTriangleG0 :
    (activeClusteringVertices benchmarkTriangleG0).card = 3 ∧
      2 ≤ (activeClusteringVertices benchmarkTriangleG0).card := by
  rw [activeClusteringVertices_benchmarkTriangleG0, Finset.card_univ, Fintype.card_fin]; omega

/-- Edge count of $G''_0 = K_{12}$ is `66`. -/
theorem card_edgeFinset_benchmarkIcosahedronCompleteG0 :
    benchmarkIcosahedronCompleteG0.edgeFinset.card = 66 := by
  rw [card_edgeFinset_eq_of_eq benchmarkIcosahedronCompleteG0_def,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- Vertex and edge counts of $G''_0 = K_{12}$ are `12` and `66`. -/
theorem card_vertex_and_edge_benchmarkIcosahedronCompleteG0 :
    Fintype.card (Fin 12) = 12 ∧ benchmarkIcosahedronCompleteG0.edgeFinset.card = 66 :=
  ⟨Fintype.card_fin 12, card_edgeFinset_benchmarkIcosahedronCompleteG0⟩

/-- Every vertex of $G''_0 = K_{12}$ has degree `11`. -/
theorem degree_benchmarkIcosahedronCompleteG0 (v : Fin 12) :
    benchmarkIcosahedronCompleteG0.degree v = 11 := by
  rw [degree_eq_of_eq benchmarkIcosahedronCompleteG0_def v,
    (SimpleGraph.degree_eq_card_sub_one (G := (⊤ : SimpleGraph (Fin 12))) v).mpr fun _ h ↦ h,
    Fintype.card_fin]

/-- Every vertex of $G''_0 = K_{12}$ has node triangle count `55`. -/
theorem nodeTriangleCount_benchmarkIcosahedronCompleteG0 (v : Fin 12) :
    nodeTriangleCount benchmarkIcosahedronCompleteG0 v = 55 := by
  rw [nodeTriangleCount_eq_of_eq benchmarkIcosahedronCompleteG0_def v]
  have h2 := two_mul_nodeTriangleCount (⊤ : SimpleGraph (Fin 12)) v
  rw [SimpleGraph.triangleCountAt_top_fin] at h2
  omega

/-- Every vertex of $G''_0 = K_{12}$ has local clustering coefficient `1`. -/
theorem vertexClusteringCoeff_benchmarkIcosahedronCompleteG0 (v : Fin 12) :
    benchmarkIcosahedronCompleteG0.vertexClusteringCoeff v = 1 := by
  rw [vertexClusteringCoeff_eq_of_eq benchmarkIcosahedronCompleteG0_def v]
  exact SimpleGraph.vertexClusteringCoeff_top_fin (by norm_num) v

/-- The average local clustering coefficient of $G''_0 = K_{12}$ is `1`. -/
theorem localClusteringCoeff_benchmarkIcosahedronCompleteG0 :
    benchmarkIcosahedronCompleteG0.localClusteringCoeff = 1 := by
  rw [localClusteringCoeff_eq_of_eq benchmarkIcosahedronCompleteG0_def]
  exact SimpleGraph.localClusteringCoeff_top_fin (by norm_num)

/-- All `12` vertices of $G''_0 = K_{12}$ belong to
`activeClusteringVertices benchmarkIcosahedronCompleteG0`. -/
theorem activeClusteringVertices_benchmarkIcosahedronCompleteG0 :
    activeClusteringVertices benchmarkIcosahedronCompleteG0 = Finset.univ := by
  ext v
  simp [mem_activeClusteringVertices, vertexClusteringCoeff_benchmarkIcosahedronCompleteG0 v]

/-- Cardinality of `activeClusteringVertices benchmarkIcosahedronCompleteG0` is `12`
(and at least `2`). -/
theorem card_activeClusteringVertices_benchmarkIcosahedronCompleteG0 :
    (activeClusteringVertices benchmarkIcosahedronCompleteG0).card = 12 ∧
      2 ≤ (activeClusteringVertices benchmarkIcosahedronCompleteG0).card := by
  rw [activeClusteringVertices_benchmarkIcosahedronCompleteG0, Finset.card_univ, Fintype.card_fin]
  omega

/-- 20-sample empirical mean of consecutive average clustering coefficient increments
$\bar{\delta}_t(G_0) = \frac{1}{20} \sum_{j=1}^{20} (\bar{C}_t^{(j)} - \bar{C}_{t+1}^{(j)})$. -/
noncomputable def sampleMeanClusteringIncrement {n₀ : ℕ}
    (G : Fin 20 → (t : ℕ) → SimpleGraph (Fin (n₀ + t)))
    [∀ j t, DecidableRel (G j t).Adj] (t : ℕ) : ℝ :=
  (1 / 20 : ℝ) * ∑ j : Fin 20, ((G j t).localClusteringCoeff - (G j (t + 1)).localClusteringCoeff)

/-- Definitional unfolding of `sampleMeanClusteringIncrement`. -/
theorem sampleMeanClusteringIncrement_def {n₀ : ℕ}
    (G : Fin 20 → (t : ℕ) → SimpleGraph (Fin (n₀ + t)))
    [∀ j t, DecidableRel (G j t).Adj] (t : ℕ) :
    sampleMeanClusteringIncrement G t =
      (1 / 20 : ℝ) *
        ∑ j : Fin 20, ((G j t).localClusteringCoeff - (G j (t + 1)).localClusteringCoeff) := rfl

/-- 20-sample empirical mean of the degree of initial node `i : Fin n₀` at step `t`:
$\bar{k}_{i,t}(G_0) = \frac{1}{20} \sum_{j=1}^{20} k_{i,t}^{(j)}$. -/
noncomputable def sampleMeanDegree {n₀ : ℕ}
    (G : Fin 20 → (t : ℕ) → SimpleGraph (Fin (n₀ + t)))
    [∀ j t, DecidableRel (G j t).Adj] (i : Fin n₀) (t : ℕ) : ℝ :=
  (1 / 20 : ℝ) * ∑ j : Fin 20, ((G j t).degree (Fin.castAdd t i) : ℝ)

/-- Definitional unfolding of `sampleMeanDegree`. -/
theorem sampleMeanDegree_def {n₀ : ℕ}
    (G : Fin 20 → (t : ℕ) → SimpleGraph (Fin (n₀ + t)))
    [∀ j t, DecidableRel (G j t).Adj] (i : Fin n₀) (t : ℕ) :
    sampleMeanDegree G i t =
      (1 / 20 : ℝ) * ∑ j : Fin 20, ((G j t).degree (Fin.castAdd t i) : ℝ) := rfl

/-- 20-sample empirical mean of the node triangle count of initial node `i : Fin n₀` at step `t`:
$\bar{\Delta}_{i,t}(G_0) = \frac{1}{20} \sum_{j=1}^{20} \Delta_{i,t}^{(j)}$. -/
noncomputable def sampleMeanNodeTriangleCount {n₀ : ℕ}
    (G : Fin 20 → (t : ℕ) → SimpleGraph (Fin (n₀ + t)))
    [∀ j t, DecidableRel (G j t).Adj] (i : Fin n₀) (t : ℕ) : ℝ :=
  (1 / 20 : ℝ) * ∑ j : Fin 20, (nodeTriangleCount (G j t) (Fin.castAdd t i) : ℝ)

/-- Definitional unfolding of `sampleMeanNodeTriangleCount`. -/
theorem sampleMeanNodeTriangleCount_def {n₀ : ℕ}
    (G : Fin 20 → (t : ℕ) → SimpleGraph (Fin (n₀ + t)))
    [∀ j t, DecidableRel (G j t).Adj] (i : Fin n₀) (t : ℕ) :
    sampleMeanNodeTriangleCount G i t =
      (1 / 20 : ℝ) * ∑ j : Fin 20, (nodeTriangleCount (G j t) (Fin.castAdd t i) : ℝ) := rfl

/-- One-step nondecreasingness of `sampleMeanDegree` when each trajectory evolves by
`appendNode`. -/
theorem sampleMeanDegree_le_succ {n₀ : ℕ}
    (G : Fin 20 → (t : ℕ) → SimpleGraph (Fin (n₀ + t)))
    [∀ j t, DecidableRel (G j t).Adj]
    (hstep : ∀ j t, ∃ W : Finset (Fin (n₀ + t)), G j (t + 1) = appendNode (G j t) W)
    (i : Fin n₀) (t : ℕ) :
    sampleMeanDegree G i t ≤ sampleMeanDegree G i (t + 1) := by
  rw [sampleMeanDegree_def, sampleMeanDegree_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
  obtain ⟨W, hW⟩ := hstep j t
  have hle := degree_le_degree_appendNode (G j t) W (Fin.castAdd t i)
  have hcast : (Fin.castAdd t i).castSucc = Fin.castAdd (t + 1) i := Fin.ext rfl
  rw [hcast] at hle
  exact_mod_cast hle.trans_eq (degree_eq_of_eq hW.symm (Fin.castAdd (t + 1) i))

/-- Nondecreasingness in `t` of `sampleMeanDegree` along any 20-sample ensemble evolving by
`appendNode`. -/
theorem monotone_sampleMeanDegree {n₀ : ℕ}
    (G : Fin 20 → (t : ℕ) → SimpleGraph (Fin (n₀ + t)))
    [∀ j t, DecidableRel (G j t).Adj]
    (hstep : ∀ j t, ∃ W : Finset (Fin (n₀ + t)), G j (t + 1) = appendNode (G j t) W)
    (i : Fin n₀) :
    Monotone (sampleMeanDegree G i) :=
  monotone_nat_of_le_succ (sampleMeanDegree_le_succ G hstep i)

/-- Specialization of `monotone_sampleMeanDegree` to deterministic attachment sequences
`caDeterministicSeq G₀ (W j)`. -/
theorem monotone_sampleMeanDegree_caDeterministicSeq {n₀ : ℕ}
    (G₀ : SimpleGraph (Fin n₀)) [DecidableRel G₀.Adj]
    (W : Fin 20 → (t : ℕ) → Finset (Fin (n₀ + t))) (i : Fin n₀) :
    Monotone (sampleMeanDegree (fun j ↦ caDeterministicSeq G₀ (W j)) i) :=
  monotone_sampleMeanDegree _ (fun j t ↦ ⟨W j t, caDeterministicSeq_succ G₀ (W j) t⟩) i

/-- One-step nondecreasingness of `sampleMeanNodeTriangleCount` when each trajectory evolves by
`appendNode`. -/
theorem sampleMeanNodeTriangleCount_le_succ {n₀ : ℕ}
    (G : Fin 20 → (t : ℕ) → SimpleGraph (Fin (n₀ + t)))
    [∀ j t, DecidableRel (G j t).Adj]
    (hstep : ∀ j t, ∃ W : Finset (Fin (n₀ + t)), G j (t + 1) = appendNode (G j t) W)
    (i : Fin n₀) (t : ℕ) :
    sampleMeanNodeTriangleCount G i t ≤ sampleMeanNodeTriangleCount G i (t + 1) := by
  rw [sampleMeanNodeTriangleCount_def, sampleMeanNodeTriangleCount_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
  obtain ⟨W, hW⟩ := hstep j t
  have hle := nodeTriangleCount_le_nodeTriangleCount_appendNode (G j t) W (Fin.castAdd t i)
  have hcast : (Fin.castAdd t i).castSucc = Fin.castAdd (t + 1) i := Fin.ext rfl
  rw [hcast] at hle
  exact_mod_cast hle.trans_eq (nodeTriangleCount_eq_of_eq hW.symm (Fin.castAdd (t + 1) i))

/-- Nondecreasingness in `t` of `sampleMeanNodeTriangleCount` along any 20-sample ensemble evolving
by `appendNode`. -/
theorem monotone_sampleMeanNodeTriangleCount {n₀ : ℕ}
    (G : Fin 20 → (t : ℕ) → SimpleGraph (Fin (n₀ + t)))
    [∀ j t, DecidableRel (G j t).Adj]
    (hstep : ∀ j t, ∃ W : Finset (Fin (n₀ + t)), G j (t + 1) = appendNode (G j t) W)
    (i : Fin n₀) :
    Monotone (sampleMeanNodeTriangleCount G i) :=
  monotone_nat_of_le_succ (sampleMeanNodeTriangleCount_le_succ G hstep i)

/-- Specialization of `monotone_sampleMeanNodeTriangleCount` to deterministic attachment sequences
`caDeterministicSeq G₀ (W j)`. -/
theorem monotone_sampleMeanNodeTriangleCount_caDeterministicSeq {n₀ : ℕ}
    (G₀ : SimpleGraph (Fin n₀)) [DecidableRel G₀.Adj]
    (W : Fin 20 → (t : ℕ) → Finset (Fin (n₀ + t))) (i : Fin n₀) :
    Monotone (sampleMeanNodeTriangleCount (fun j ↦ caDeterministicSeq G₀ (W j)) i) :=
  monotone_sampleMeanNodeTriangleCount _
    (fun j t ↦ ⟨W j t, caDeterministicSeq_succ G₀ (W j) t⟩) i

end BenchmarkGraphsAndSampleMeans

end Papers.arxiv_2403_00551
