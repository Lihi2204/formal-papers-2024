module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tino Werner, "Robust Statistics meets
   elicitability: When fair model validation breaks down", arXiv:2405.09943,
   https://arxiv.org/abs/2405.09943v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09943.MeasureElicitability
public import PaperLib.Statistics.Robust.Contamination
public import Mathlib.Data.Fin.Rev
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.StrongLaw

/-!
# Statement Discrepancies and Repaired Theorems for `arXiv:2405.09943v1`

Formal counterexamples on genuine probability-measure and permutation carriers satisfying every
standing assumption of Tino Werner, *Robust Statistics meets elicitability: When fair model
validation breaks down* (`arXiv:2405.09943v1`, `arXiv:2405.09943`), with sharp repaired theorems:

1. **Sec. 3.3 Oracle Cleaning (`RobElic.tex`, line 255)**: `n⁻¹ ∑_{i < n} w_i (Y_i - μ)² →`
   `(1 - t) ∫ (y - μ)² dF` a.s. (`1/2 ≠ 1` on `N(0, 1) + Cauchy(0, 1)`, `t = 1/2`); normalizing by
   `∑ w_i` or `n (1 - t)` recovers `∫ (y - μ)² dF`, and scaling by `1 - t > 0` keeps strict
   consistency.
2. **Sec. 3.4 Breakdown Upper Bound (`RobElic.tex`, line 293)**: Under `TauCeti.wassersteinEDist 1`
   on `{N(μ, 1)}`, `|x - y|` breaks down at `1` (`r = 2, k = 1`) while `E[|t - Y|] ≤ 6`
   (`infSupScoreSet = ∅`), refuting `=`. Under `tvL2EDist`, `(x - y)²` has
   `fullStrictConsBreakdownSet = ∅` at `r = 1` while `1 ∈ infSupScoreSet`, refuting `≤`.
   Single-tuple non-integrability gives a sharp `≤`.
3. **Sec. 5.3.1 Hard Ranking Loss (`RobElic.tex`, line 432)**: Concordant counts give
   `L_raw(π, π) = 1/2` and `L_raw(π, π̂_rev) = 0 < 1/2` (`K ≥ 2`); discordant counts vanish iff
   `π̂ = π` and are strictly consistent for Condorcet rankings.

## Main declarations
* Sec. 3.3: `oracleMixtureLaw`, `oracleCleanedSqAvg`, `oracleSelfNormSqAvg`,
  `oracleRescaledSqAvg`, `oracleCleanedSqAvg_tendsto_ae`,
  `oracleCleanedSqAvg_discrepancy_benchmark`, `oracleSelfNormSqAvg_tendsto_ae`,
  `oracleRescaledSqAvg_tendsto_ae`, `scaled_squaredLoss_isMeasureStrictlyConsistent_mean`.
* Sec. 3.4: `contBall`, `IsContaminatedTuple`, `strictConsBreakdownSet`,
  `fullStrictConsBreakdownSet`, `infSupScoreSet`, `singleTupleNonIntegrableSet`,
  `tvL2EDist`, `prop_fsbdpLE_equality_counterexample`, `prop_fsbdpLE_upper_bound_counterexample`,
  `sInf_fullStrictConsBreakdownSet_le_sInf_singleTupleNonIntegrableSet`.
* Sec. 5.3.1: `hardRankingLossRaw`, `hardRankingLoss`, `hardRankingLossRaw_self_eq_half`,
  `hardRankingLossRaw_rev_lt_self`, `hardRankingLossRaw_not_isMeasureConsistent_condorcet`,
  `hardRankingLoss_eq_zero_iff`, `hardRankingLoss_isMeasureStrictlyConsistent_condorcet`.

## Source correspondence
* `RobElic.tex` Sec. 3.3 (line 255): oracle cleaning counterexample and normalization repairs.
* `RobElic.tex` Sec. 3.4 (`\label{bdpcons}`, line 293):
  breakdown upper bound counterexamples and single-tuple non-integrability bound.
* `RobElic.tex` Sec. 5.3.1 (line 432): hard ranking loss concordant-vs-discordant repair.

## Formalization Notes

All three items document verified compiled-source discrepancies in
`RobElic.tex` (`arXiv:2405.09943`) with counterexamples on
genuine probability-measure and permutation carriers and sharp repaired theorems.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_09943

/-! ### 1. Oracle Cleaning Example: Scaling Discrepancy and Normalization Repairs -/
section OracleCleaning

/-- Paired mixture law on `Bool × ℝ` with weights `1 - t` on `F` (`true`) and `t` on `G`. -/
@[expose] noncomputable def oracleMixtureLaw (t : ℝ) (F G : Measure ℝ) : Measure (Bool × ℝ) :=
  ENNReal.ofReal (1 - t) • (Measure.dirac true).prod F +
    ENNReal.ofReal t • (Measure.dirac false).prod G

theorem oracleMixtureLaw_def (t : ℝ) (F G : Measure ℝ) : oracleMixtureLaw t F G =
    ENNReal.ofReal (1 - t) • (Measure.dirac true).prod F +
      ENNReal.ofReal t • (Measure.dirac false).prod G := rfl

/-- Unnormalized oracle-cleaned average squared loss `n⁻¹ ∑_{i < n} w_i (Y_i - μ)^2`. -/
@[expose] noncomputable def oracleCleanedSqAvg (μ : ℝ) (n : ℕ) (ω : ℕ → Bool × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if (ω i).1 then ((ω i).2 - μ) ^ 2 else 0

theorem oracleCleanedSqAvg_def (μ : ℝ) (n : ℕ) (ω : ℕ → Bool × ℝ) : oracleCleanedSqAvg μ n ω =
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if (ω i).1 then ((ω i).2 - μ) ^ 2 else 0 := rfl

/-- Self-normalized oracle-cleaned average squared loss dividing by `∑_{i < n} w_i`. -/
@[expose] noncomputable def oracleSelfNormSqAvg (μ : ℝ) (n : ℕ) (ω : ℕ → Bool × ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, if (ω i).1 then (1 : ℝ) else 0)⁻¹ *
    ∑ i ∈ Finset.range n, if (ω i).1 then ((ω i).2 - μ) ^ 2 else 0

theorem oracleSelfNormSqAvg_def (μ : ℝ) (n : ℕ) (ω : ℕ → Bool × ℝ) : oracleSelfNormSqAvg μ n ω =
    (∑ i ∈ Finset.range n, if (ω i).1 then (1 : ℝ) else 0)⁻¹ *
      ∑ i ∈ Finset.range n, if (ω i).1 then ((ω i).2 - μ) ^ 2 else 0 := rfl

/-- Proportion-rescaled oracle-cleaned average squared loss dividing by `n (1 - t)`. -/
@[expose] noncomputable def oracleRescaledSqAvg (t μ : ℝ) (n : ℕ) (ω : ℕ → Bool × ℝ) : ℝ :=
  ((n : ℝ) * (1 - t))⁻¹ * ∑ i ∈ Finset.range n, if (ω i).1 then ((ω i).2 - μ) ^ 2 else 0

theorem oracleRescaledSqAvg_def (t μ : ℝ) (n : ℕ) (ω : ℕ → Bool × ℝ) :
    oracleRescaledSqAvg t μ n ω = ((n : ℝ) * (1 - t))⁻¹ *
      ∑ i ∈ Finset.range n, if (ω i).1 then ((ω i).2 - μ) ^ 2 else 0 := rfl

/-- For `t ∈ [0, 1]`, `oracleMixtureLaw t F G` is a probability measure. -/
theorem isProbabilityMeasure_oracleMixtureLaw {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    IsProbabilityMeasure (oracleMixtureLaw t F G) :=
  TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
    (by rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one])
    ((Measure.dirac true).prod F) ((Measure.dirac false).prod G)

/-- Marginal distribution of the second coordinate under `oracleMixtureLaw t F G`. -/
theorem map_snd_oracleMixtureLaw (t : ℝ) (F G : Measure ℝ) [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] :
    (oracleMixtureLaw t F G).map Prod.snd = ENNReal.ofReal (1 - t) • F + ENNReal.ofReal t • G := by
  rw [oracleMixtureLaw_def, Measure.map_add _ _ measurable_snd,
    Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.dirac_prod, Measure.dirac_prod, Measure.map_map measurable_snd measurable_prodMk_left,
    Measure.map_map measurable_snd measurable_prodMk_left]; simp

/-- Marginal distribution of the indicator coordinate under `oracleMixtureLaw t F G`. -/
theorem map_fst_oracleMixtureLaw (t : ℝ) (F G : Measure ℝ) [IsProbabilityMeasure F]
    [IsProbabilityMeasure G] : (oracleMixtureLaw t F G).map Prod.fst =
      ENNReal.ofReal (1 - t) • Measure.dirac true + ENNReal.ofReal t • Measure.dirac false := by
  rw [oracleMixtureLaw_def, Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.dirac_prod, Measure.dirac_prod, Measure.map_map measurable_fst measurable_prodMk_left,
    Measure.map_map measurable_fst measurable_prodMk_left]; simp [Function.comp_def]

private lemma integrable_sub_sq_of_integrable_sq {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF : Integrable (fun y : ℝ ↦ y ^ 2) F) (μ : ℝ) : Integrable (fun y : ℝ ↦ (y - μ) ^ 2) F := by
  have hF1 : Integrable (fun y : ℝ ↦ y) F :=
    ((integrable_const (1 : ℝ)).add hF).mono' (by fun_prop) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; change |y| ≤ 1 + y ^ 2; rcases le_total |y| 1 with hy | hy
      · linarith [sq_nonneg y]
      · have hsq : |y| ≤ |y| ^ 2 := le_self_pow₀ hy (by norm_num); rw [sq_abs] at hsq; linarith)
  rw [show (fun y : ℝ ↦ (y - μ) ^ 2) = fun y ↦ y ^ 2 - 2 * μ * y + μ ^ 2 by ext y; ring]
  exact (hF.sub (hF1.const_mul (2 * μ))).add (integrable_const (μ ^ 2))

private lemma oracleZeroFun_integrable_and_integral {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G] (h : ℝ → ℝ)
    (hh : Measurable h) (hhF : Integrable h F) :
    Integrable (fun p : Bool × ℝ ↦ if p.1 then h p.2 else 0) (oracleMixtureLaw t F G) ∧
      ∫ p : Bool × ℝ, (if p.1 then h p.2 else 0) ∂(oracleMixtureLaw t F G) =
        (1 - t) * ∫ y, h y ∂F := by
  let g : Bool × ℝ → ℝ := fun p ↦ if p.1 then h p.2 else 0
  have hg : Measurable g := Measurable.ite (measurable_fst (measurableSet_singleton true))
    (hh.comp measurable_snd) measurable_const
  have h1 : Integrable g ((Measure.dirac true).prod F) := by
    rw [Measure.dirac_prod]; exact (integrable_map_measure hg.aestronglyMeasurable
      measurable_prodMk_left.aemeasurable).mpr (by change Integrable h F; exact hhF)
  have h2 : Integrable g ((Measure.dirac false).prod G) := by
    rw [Measure.dirac_prod]; exact (integrable_map_measure hg.aestronglyMeasurable
      measurable_prodMk_left.aemeasurable).mpr (by
        change Integrable (0 : ℝ → ℝ) G; exact integrable_zero ℝ ℝ G)
  refine ⟨(h1.smul_measure ENNReal.ofReal_ne_top).add_measure
    (h2.smul_measure ENNReal.ofReal_ne_top), ?_⟩
  change ∫ p, g p ∂(oracleMixtureLaw t F G) = _
  rw [oracleMixtureLaw_def, integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
      (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2),
    ENNReal.toReal_ofReal ht.1, Measure.dirac_prod, Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable hg.aestronglyMeasurable,
    integral_map measurable_prodMk_left.aemeasurable hg.aestronglyMeasurable]; simp [g]

/-- Standing-hypothesis verification for the Gaussian–Cauchy oracle benchmark. -/
theorem oracleBenchmark_hypotheses :
    IsProbabilityMeasure (gaussianReal 0 1) ∧ Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) ∧
      IsProbabilityMeasure (cauchyMeasure 0 1) ∧
      ¬ Integrable (fun y : ℝ ↦ y ^ 2) (cauchyMeasure 0 1) ∧
      ¬ Integrable (fun y : ℝ ↦ y ^ 2) (ENNReal.ofReal (1 - 1 / 2) • gaussianReal 0 1 +
        ENNReal.ofReal (1 / 2) • cauchyMeasure 0 1) := by
  refine ⟨inferInstance, (memLp_id_gaussianReal 2).integrable_sq, inferInstance, ?_, ?_⟩
  · simpa using Statistics.not_integrable_sq_cauchyMeasure 0 one_ne_zero 0
  · simpa using Statistics.not_integrable_sq_sub_convexMix_cauchyMeasure
      (gaussianReal 0 1) (by norm_num : (0 : ℝ) < 1 / 2) 0 one_ne_zero 0

/-- Under `(oracleMixtureLaw t F G)^{⊗ℕ}`, `oracleCleanedSqAvg → (1 - t) ∫ (y - μ)² dF` a.s. -/
theorem oracleCleanedSqAvg_tendsto_ae {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (F G : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Integrable (fun y : ℝ ↦ y ^ 2) F)
    (μ : ℝ) : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ oracleMixtureLaw t F G),
      Tendsto (fun n : ℕ ↦ oracleCleanedSqAvg μ n ω) atTop
        (𝓝 ((1 - t) * ∫ y, (y - μ) ^ 2 ∂F)) := by
  have hprob := isProbabilityMeasure_oracleMixtureLaw ht F G
  have hpair := oracleZeroFun_integrable_and_integral ht F G (fun y : ℝ ↦ (y - μ) ^ 2)
    (by fun_prop) (integrable_sub_sq_of_integrable_sq hF μ)
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi (oracleMixtureLaw t F G) hpair.1
  rw [hpair.2] at hsl; simpa only [oracleCleanedSqAvg_def, smul_eq_mul] using hsl

/-- Counterexample on `N(0, 1)` + `Cauchy(0, 1)` (`t = 1/2`, `μ = 0`): limit is `1/2 ≠ 1`. -/
theorem oracleCleanedSqAvg_discrepancy_benchmark :
    ∫ y, (y - 0) ^ 2 ∂gaussianReal 0 1 = 1 ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦
          oracleMixtureLaw (1 / 2) (gaussianReal 0 1) (cauchyMeasure 0 1)),
        Tendsto (fun n : ℕ ↦ oracleCleanedSqAvg 0 n ω) atTop (𝓝 (1 / 2)) ∧
          ¬ Tendsto (fun n : ℕ ↦ oracleCleanedSqAvg 0 n ω) atTop
            (𝓝 (∫ y, (y - 0) ^ 2 ∂gaussianReal 0 1)) := by
  have hgauss : ∫ y, (y - 0) ^ 2 ∂gaussianReal 0 1 = 1 := by
    simp [TauCeti.Probability.integral_sq_gaussianReal]
  have hlim := oracleCleanedSqAvg_tendsto_ae (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    (gaussianReal 0 1) (cauchyMeasure 0 1) (memLp_id_gaussianReal 2).integrable_sq 0
  rw [hgauss] at hlim; norm_num at hlim
  exact ⟨hgauss, hlim.mono fun ω hω ↦ ⟨hω, fun hbad ↦ by
    rw [hgauss] at hbad
    have heq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique hω hbad
    norm_num at heq⟩⟩

/-- **Sharp repair (self-normalized)**: for `t ∈ [0, 1)`, `oracleSelfNormSqAvg → ∫(y - μ)² dF`
almost surely. -/
theorem oracleSelfNormSqAvg_tendsto_ae {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (F G : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Integrable (fun y : ℝ ↦ y ^ 2) F)
    (μ : ℝ) : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ oracleMixtureLaw t F G),
      (∀ᶠ n : ℕ in atTop, 0 < ∑ i ∈ Finset.range n, if (ω i).1 then (1 : ℝ) else 0) ∧
        Tendsto (fun n : ℕ ↦ oracleSelfNormSqAvg μ n ω) atTop (𝓝 (∫ y, (y - μ) ^ 2 ∂F)) := by
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hprob := isProbabilityMeasure_oracleMixtureLaw ht_icc F G
  have hw := oracleZeroFun_integrable_and_integral ht_icc F G (fun _ : ℝ ↦ (1 : ℝ))
    measurable_const (integrable_const (1 : ℝ))
  have h2 := TauCeti.Probability.strong_law_ae_infinitePi (oracleMixtureLaw t F G) hw.1
  rw [hw.2, integral_const, probReal_univ, one_smul, mul_one] at h2
  filter_upwards [oracleCleanedSqAvg_tendsto_ae ht_icc F G hF μ, h2] with ω hω1 hω2
  have hpos : 0 < 1 - t := sub_pos.mpr ht.2
  have h2' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      if (ω i).1 then (1 : ℝ) else 0) atTop (𝓝 (1 - t)) := by simpa only [smul_eq_mul] using hω2
  refine ⟨?_, ?_⟩
  · filter_upwards [h2'.eventually (Ioi_mem_nhds hpos), eventually_ge_atTop (1 : ℕ)]
      with n hn_pos hn1
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr (Nat.cast_pos.mpr hn1))).mp hn_pos
  · have hratio := (h2'.inv₀ hpos.ne').mul hω1
    rw [show (1 - t)⁻¹ * ((1 - t) * ∫ y, (y - μ) ^ 2 ∂F) = ∫ y, (y - μ) ^ 2 ∂F by
      field_simp [hpos.ne']] at hratio
    refine hratio.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn1).ne'
      rw [oracleSelfNormSqAvg_def, oracleCleanedSqAvg_def, mul_inv, inv_inv]; field_simp [hn_ne])

/-- **Sharp repair (known-`t` rescaled)**: for `t ∈ [0, 1)`, `oracleRescaledSqAvg → ∫(y - μ)² dF`
almost surely. -/
theorem oracleRescaledSqAvg_tendsto_ae {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (F G : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Integrable (fun y : ℝ ↦ y ^ 2) F)
    (μ : ℝ) : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ oracleMixtureLaw t F G),
      Tendsto (fun n : ℕ ↦ oracleRescaledSqAvg t μ n ω) atTop (𝓝 (∫ y, (y - μ) ^ 2 ∂F)) := by
  have hpos : 0 < 1 - t := sub_pos.mpr ht.2
  filter_upwards [oracleCleanedSqAvg_tendsto_ae ⟨ht.1, ht.2.le⟩ F G hF μ] with ω hω
  have hscaled := hω.const_mul (1 - t)⁻¹
  rw [show (1 - t)⁻¹ * ((1 - t) * ∫ y, (y - μ) ^ 2 ∂F) = ∫ y, (y - μ) ^ 2 ∂F by
    field_simp [hpos.ne']] at hscaled
  exact hscaled.congr fun n ↦ by rw [oracleRescaledSqAvg_def, oracleCleanedSqAvg_def, mul_inv]; ring

/-- Positive scalar rescaling preserves strict measure-level consistency of a scoring function. -/
theorem isMeasureStrictlyConsistent_const_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ℱ : Set (Measure α)} {T : Measure α → Set β} {s : β × α → ℝ}
    (hs : Statistics.IsMeasureStrictlyConsistent ℱ T s) {c : ℝ} (hc : 0 < c) :
    Statistics.IsMeasureStrictlyConsistent ℱ T (fun p ↦ c * s p) := by
  have hs' := Statistics.isMeasureStrictlyConsistent_iff.mp hs
  refine Statistics.isMeasureStrictlyConsistent_iff.mpr
    ⟨measurable_const.mul hs'.1, fun P hP x ↦ ⟨(hs'.2 P hP x).1.const_mul c, fun t ht ↦ ?_⟩⟩
  rw [integral_const_mul, integral_const_mul]
  exact ⟨mul_le_mul_of_nonneg_left ((hs'.2 P hP x).2 t ht).1 hc.le,
    fun heq ↦ ((hs'.2 P hP x).2 t ht).2 (mul_left_cancel₀ hc.ne' heq)⟩

/-- `(x, y) ↦ (1 - t) (x - y)²` (`t < 1`) is strictly consistent for `meanMeasureSet`. -/
theorem scaled_squaredLoss_isMeasureStrictlyConsistent_mean {t : ℝ} (ht : t < 1) :
    let ℱ₂ : Set (Measure ℝ) := {P | IsProbabilityMeasure P ∧ Integrable (fun y : ℝ ↦ y ^ 2) P}
    Statistics.IsMeasureStrictlyConsistent ℱ₂ Statistics.meanMeasureSet
      (fun p : ℝ × ℝ ↦ (1 - t) * (p.1 - p.2) ^ 2) :=
  isMeasureStrictlyConsistent_const_mul Statistics.squaredLoss_isMeasureStrictlyConsistent_mean
    (sub_pos.mpr ht)

end OracleCleaning

/-! ### 2. Breakdown Point Upper Bound: Counterexamples and Single-Tuple Repair -/
section BreakdownUpperBound

/-- Radius-`r` contamination ball around `ℱ` under extended distance `d`. -/
@[expose] def contBall {𝒴 : Type*} [MeasurableSpace 𝒴]
    (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴)) (r : ℝ≥0∞) : Set (Measure 𝒴) :=
  {Q | IsProbabilityMeasure Q ∧ ∃ F₀ ∈ ℱ, d F₀ Q ≤ r}

theorem contBall_def {𝒴 : Type*} [MeasurableSpace 𝒴] (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞)
    (ℱ : Set (Measure 𝒴)) (r : ℝ≥0∞) :
    contBall d ℱ r = {Q | IsProbabilityMeasure Q ∧ ∃ F₀ ∈ ℱ, d F₀ Q ≤ r} := rfl

/-- Marginal family `marg : Fin k → Measure 𝒴` with `m` entries in `contBall d ℱ r` and
`k - m` entries in `ℱ`. -/
@[expose] def IsContaminatedTuple {𝒴 : Type*} [MeasurableSpace 𝒴]
    (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴)) (r : ℝ≥0∞) (k m : ℕ)
    (marg : Fin k → Measure 𝒴) : Prop :=
  ∃ S : Finset (Fin k), S.card = m ∧ (∀ i ∈ S, marg i ∈ contBall d ℱ r) ∧
    (∀ i ∉ S, marg i ∈ ℱ ∧ IsProbabilityMeasure (marg i))

theorem isContaminatedTuple_def {𝒴 : Type*} [MeasurableSpace 𝒴]
    (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴)) (r : ℝ≥0∞) (k m : ℕ)
    (marg : Fin k → Measure 𝒴) :
    IsContaminatedTuple d ℱ r k m marg ↔
      ∃ S : Finset (Fin k), S.card = m ∧ (∀ i ∈ S, marg i ∈ contBall d ℱ r) ∧
        (∀ i ∉ S, marg i ∈ ℱ ∧ IsProbabilityMeasure (marg i)) := Iff.rfl

/-- Literal inequality-reversal breakdown set for `k`-tuple observations. -/
@[expose] def strictConsBreakdownSet {𝒴 A : Type*} [MeasurableSpace 𝒴] (k : ℕ)
    (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴))
    (T : Measure (Fin k → 𝒴) → Set A) (L : A × (Fin k → 𝒴) → ℝ) (r : ℝ≥0∞) : Set ℝ :=
  {q : ℝ | ∃ m ≤ k, q = (m : ℝ) / k ∧ ∃ marg : Fin k → Measure 𝒴,
    IsContaminatedTuple d ℱ r k m marg ∧ ∃ t ∈ T (Measure.pi marg), ∃ x ∉ T (Measure.pi marg),
      Integrable (fun y ↦ L (t, y)) (Measure.pi marg) ∧
      Integrable (fun y ↦ L (x, y)) (Measure.pi marg) ∧
      ∫ y, L (x, y) ∂(Measure.pi marg) ≤ ∫ y, L (t, y) ∂(Measure.pi marg)}

theorem strictConsBreakdownSet_def {𝒴 A : Type*} [MeasurableSpace 𝒴] (k : ℕ)
    (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴))
    (T : Measure (Fin k → 𝒴) → Set A) (L : A × (Fin k → 𝒴) → ℝ) (r : ℝ≥0∞) :
    strictConsBreakdownSet k d ℱ T L r =
      {q : ℝ | ∃ m ≤ k, q = (m : ℝ) / k ∧ ∃ marg : Fin k → Measure 𝒴,
        IsContaminatedTuple d ℱ r k m marg ∧ ∃ t ∈ T (Measure.pi marg),
          ∃ x ∉ T (Measure.pi marg),
            Integrable (fun y ↦ L (t, y)) (Measure.pi marg) ∧
            Integrable (fun y ↦ L (x, y)) (Measure.pi marg) ∧
            ∫ y, L (x, y) ∂(Measure.pi marg) ≤ ∫ y, L (t, y) ∂(Measure.pi marg)} := rfl

/-- Full strict-consistency breakdown set (including loss of integrability). -/
@[expose] def fullStrictConsBreakdownSet {𝒴 A : Type*} [MeasurableSpace 𝒴] (k : ℕ)
    (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴))
    (T : Measure (Fin k → 𝒴) → Set A) (L : A × (Fin k → 𝒴) → ℝ) (r : ℝ≥0∞) : Set ℝ :=
  {q : ℝ | ∃ m ≤ k, q = (m : ℝ) / k ∧ ∃ marg : Fin k → Measure 𝒴,
    IsContaminatedTuple d ℱ r k m marg ∧
      (¬ (∀ x : A, Integrable (fun y ↦ L (x, y)) (Measure.pi marg)) ∨
        ∃ t ∈ T (Measure.pi marg), ∃ x ∉ T (Measure.pi marg),
          ∫ y, L (x, y) ∂(Measure.pi marg) ≤ ∫ y, L (t, y) ∂(Measure.pi marg))}

theorem fullStrictConsBreakdownSet_def {𝒴 A : Type*} [MeasurableSpace 𝒴] (k : ℕ)
    (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴))
    (T : Measure (Fin k → 𝒴) → Set A) (L : A × (Fin k → 𝒴) → ℝ) (r : ℝ≥0∞) :
    fullStrictConsBreakdownSet k d ℱ T L r =
      {q : ℝ | ∃ m ≤ k, q = (m : ℝ) / k ∧ ∃ marg : Fin k → Measure 𝒴,
        IsContaminatedTuple d ℱ r k m marg ∧
          (¬ (∀ x : A, Integrable (fun y ↦ L (x, y)) (Measure.pi marg)) ∨
            ∃ t ∈ T (Measure.pi marg), ∃ x ∉ T (Measure.pi marg),
              ∫ y, L (x, y) ∂(Measure.pi marg) ≤ ∫ y, L (t, y) ∂(Measure.pi marg))} := rfl

/-- Supremum-divergence set from the breakdown upper-bound formula (`sup E[L(t, Y)] = ∞`). -/
@[expose] def infSupScoreSet {𝒴 A : Type*} [MeasurableSpace 𝒴] (k : ℕ)
    (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴))
    (T : Measure (Fin k → 𝒴) → Set A) (L : A × (Fin k → 𝒴) → ℝ) (r : ℝ≥0∞) : Set ℝ :=
  {q : ℝ | ∃ m ≤ k, q = (m : ℝ) / k ∧ ∃ S : Finset (Fin k), S.card = m ∧
    (contBall d ℱ r).Nonempty ∧ ℱ.Nonempty ∧
    ∀ M : ℝ, ∃ marg : Fin k → Measure 𝒴, (∀ i ∈ S, marg i ∈ contBall d ℱ r) ∧
      (∀ i ∉ S, marg i ∈ ℱ ∧ IsProbabilityMeasure (marg i)) ∧
      ∃ t ∈ T (Measure.pi marg), (¬ Integrable (fun y ↦ L (t, y)) (Measure.pi marg) ∨
        M < ∫ y, L (t, y) ∂(Measure.pi marg))}

theorem infSupScoreSet_def {𝒴 A : Type*} [MeasurableSpace 𝒴] (k : ℕ)
    (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴))
    (T : Measure (Fin k → 𝒴) → Set A) (L : A × (Fin k → 𝒴) → ℝ) (r : ℝ≥0∞) :
    infSupScoreSet k d ℱ T L r =
      {q : ℝ | ∃ m ≤ k, q = (m : ℝ) / k ∧ ∃ S : Finset (Fin k), S.card = m ∧
        (contBall d ℱ r).Nonempty ∧ ℱ.Nonempty ∧
        ∀ M : ℝ, ∃ marg : Fin k → Measure 𝒴, (∀ i ∈ S, marg i ∈ contBall d ℱ r) ∧
          (∀ i ∉ S, marg i ∈ ℱ ∧ IsProbabilityMeasure (marg i)) ∧
          ∃ t ∈ T (Measure.pi marg), (¬ Integrable (fun y ↦ L (t, y)) (Measure.pi marg) ∨
            M < ∫ y, L (t, y) ∂(Measure.pi marg))} := rfl

/-- Repaired single-tuple non-integrability set for `L(t, ·)`. -/
@[expose] def singleTupleNonIntegrableSet {𝒴 A : Type*} [MeasurableSpace 𝒴] (k : ℕ)
    (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴))
    (T : Measure (Fin k → 𝒴) → Set A) (L : A × (Fin k → 𝒴) → ℝ) (r : ℝ≥0∞) : Set ℝ :=
  {q : ℝ | ∃ m ≤ k, q = (m : ℝ) / k ∧ ∃ marg : Fin k → Measure 𝒴,
    IsContaminatedTuple d ℱ r k m marg ∧ ∃ t ∈ T (Measure.pi marg),
      ¬ Integrable (fun y ↦ L (t, y)) (Measure.pi marg)}

theorem singleTupleNonIntegrableSet_def {𝒴 A : Type*} [MeasurableSpace 𝒴] (k : ℕ)
    (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴))
    (T : Measure (Fin k → 𝒴) → Set A) (L : A × (Fin k → 𝒴) → ℝ) (r : ℝ≥0∞) :
    singleTupleNonIntegrableSet k d ℱ T L r =
      {q : ℝ | ∃ m ≤ k, q = (m : ℝ) / k ∧ ∃ marg : Fin k → Measure 𝒴,
        IsContaminatedTuple d ℱ r k m marg ∧ ∃ t ∈ T (Measure.pi marg),
          ¬ Integrable (fun y ↦ L (t, y)) (Measure.pi marg)} := rfl

/-- Single-tuple non-integrability implies full strict-consistency breakdown. -/
theorem singleTupleNonIntegrableSet_subset_fullStrictConsBreakdownSet
    {𝒴 A : Type*} [MeasurableSpace 𝒴] (k : ℕ) (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞)
    (ℱ : Set (Measure 𝒴)) (T : Measure (Fin k → 𝒴) → Set A) (L : A × (Fin k → 𝒴) → ℝ)
    (r : ℝ≥0∞) : singleTupleNonIntegrableSet k d ℱ T L r ⊆ fullStrictConsBreakdownSet k d ℱ T L r :=
  fun _ ⟨m, hm, hq, marg, hmarg, t, _, ht_not⟩ ↦
    ⟨m, hm, hq, marg, hmarg, Or.inl fun hall ↦ ht_not (hall t)⟩

/-- Sharp repaired upper bound on the breakdown point via single-tuple non-integrability. -/
theorem sInf_fullStrictConsBreakdownSet_le_sInf_singleTupleNonIntegrableSet
    {𝒴 A : Type*} [MeasurableSpace 𝒴] (k : ℕ) (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞)
    (ℱ : Set (Measure 𝒴)) (T : Measure (Fin k → 𝒴) → Set A) (L : A × (Fin k → 𝒴) → ℝ)
    (r : ℝ≥0∞) (hne : (singleTupleNonIntegrableSet k d ℱ T L r).Nonempty) :
    sInf (fullStrictConsBreakdownSet k d ℱ T L r) ≤
      sInf (singleTupleNonIntegrableSet k d ℱ T L r) :=
  csInf_le_csInf ⟨0, fun q ⟨m, _, hq, _⟩ ↦ by subst hq; positivity⟩ hne
    (singleTupleNonIntegrableSet_subset_fullStrictConsBreakdownSet k d ℱ T L r)

private lemma wassersteinEDist_one_eq_lintegral_abs_cdf (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    TauCeti.wassersteinEDist 1 P Q =
      ∫⁻ x : ℝ, ENNReal.ofReal |cdf P x - cdf Q x| ∂volume := by
  rw [TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, Real.norm_eq_abs]

private lemma lintegral_abs_sub_eq_cdf_split (P : Measure ℝ) [IsProbabilityMeasure P] (μ : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal |μ - y| ∂P =
      ∫⁻ x : ℝ, (if x < μ then ENNReal.ofReal (cdf P x) else ENNReal.ofReal (1 - cdf P x))
        ∂volume := by
  let S : Set (ℝ × ℝ) := {p | (p.1 ≤ p.2 ∧ p.2 < μ) ∨ (μ ≤ p.2 ∧ p.2 < p.1)}
  have hS_meas : MeasurableSet S := ((measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_const)).union
    ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst))
  let g : ℝ × ℝ → ℝ≥0∞ := S.indicator 1
  have hlhs : (∫⁻ y, ∫⁻ x, g (y, x) ∂volume ∂P) = ∫⁻ y, ENNReal.ofReal |μ - y| ∂P := by
    refine lintegral_congr fun y ↦ ?_; rcases lt_or_ge y μ with hy | hy
    · have hs : (fun x ↦ g (y, x)) = (Set.Ico y μ).indicator 1 := by
        ext x; by_cases h1 : y ≤ x <;> by_cases h2 : x < μ <;> simp [g, S, h1, h2]; linarith
      rw [hs, lintegral_indicator measurableSet_Ico]
      change ∫⁻ _ in Set.Ico y μ, (1 : ℝ≥0∞) ∂volume = _
      rw [setLIntegral_const, one_mul, Real.volume_Ico, abs_of_pos (sub_pos.mpr hy)]
    · have hs : (fun x ↦ g (y, x)) = (Set.Ico μ y).indicator 1 := by
        ext x; by_cases h1 : μ ≤ x <;> by_cases h2 : x < y <;> simp [g, S, h1, h2]; linarith
      rw [hs, lintegral_indicator measurableSet_Ico]
      change ∫⁻ _ in Set.Ico μ y, (1 : ℝ≥0∞) ∂volume = _
      rw [setLIntegral_const, one_mul, Real.volume_Ico, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hy)]
  have hrhs : (∫⁻ x, ∫⁻ y, g (y, x) ∂P ∂volume) =
      ∫⁻ x, (if x < μ then ENNReal.ofReal (cdf P x) else ENNReal.ofReal (1 - cdf P x)) ∂volume := by
    refine lintegral_congr fun x ↦ ?_; by_cases hx : x < μ
    · have hs : (fun y ↦ g (y, x)) = (Set.Iic x).indicator 1 := by
        ext y; by_cases h1 : y ≤ x <;> simp [g, S, hx, h1]
      rw [hs, lintegral_indicator measurableSet_Iic]
      change ∫⁻ _ in Set.Iic x, (1 : ℝ≥0∞) ∂P = _
      rw [setLIntegral_const, one_mul, ProbabilityTheory.ofReal_cdf P x]; split_ifs; rfl
    · have hs : (fun y ↦ g (y, x)) = (Set.Ioi x).indicator 1 := by
        ext y; by_cases h1 : x < y <;> simp [g, S, not_lt.mp hx, hx, h1]
      rw [hs, lintegral_indicator measurableSet_Ioi]
      change ∫⁻ _ in Set.Ioi x, (1 : ℝ≥0∞) ∂P = _
      rw [setLIntegral_const, one_mul, ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
        ← ProbabilityTheory.ofReal_cdf P x, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (cdf_nonneg P x)]; split_ifs; rfl
  rw [← hlhs, ← hrhs, ← lintegral_prod g (measurable_const.indicator hS_meas).aemeasurable,
    lintegral_prod_symm g (measurable_const.indicator hS_meas).aemeasurable]

private lemma lintegral_abs_sub_le_add_wassersteinEDist (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (μ : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal |μ - y| ∂Q ≤
      (∫⁻ y : ℝ, ENNReal.ofReal |μ - y| ∂P) + TauCeti.wassersteinEDist 1 P Q := by
  rw [lintegral_abs_sub_eq_cdf_split Q μ, lintegral_abs_sub_eq_cdf_split P μ,
    wassersteinEDist_one_eq_lintegral_abs_cdf P Q, ← lintegral_add_left]
  · refine lintegral_mono fun x ↦ ?_; by_cases hx : x < μ
    · simp only [hx, ↓reduceIte]; rw [← ENNReal.ofReal_add (cdf_nonneg P x) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        have hsub : cdf Q x - cdf P x ≤ |cdf P x - cdf Q x| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith)
    · simp only [hx, ↓reduceIte]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (cdf_le_one P x)) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (cdf P x - cdf Q x)])
  · exact Measurable.ite measurableSet_Iio (cdf P).mono.measurable.ennreal_ofReal
      (measurable_const.sub (cdf P).mono.measurable).ennreal_ofReal

private lemma wassersteinEDist_one_dirac_eq_lintegral (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (μ : ℝ) :
    TauCeti.wassersteinEDist 1 (Measure.dirac μ) Q = ∫⁻ y : ℝ, ENNReal.ofReal |μ - y| ∂Q := by
  rw [wassersteinEDist_one_eq_lintegral_abs_cdf (Measure.dirac μ) Q,
    lintegral_abs_sub_eq_cdf_split Q μ]
  refine lintegral_congr fun x ↦ ?_; rw [TauCeti.Probability.cdf_dirac]
  by_cases hx : x < μ
  · simp only [hx, not_le.mpr hx, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg (cdf_nonneg Q x)]
  · simp only [hx, not_lt.mp hx, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one Q x))]

private lemma pi_one_map_zero (marg : Fin 1 → Measure ℝ) (hm0 : IsProbabilityMeasure (marg 0)) :
    (Measure.pi marg).map (fun y : Fin 1 → ℝ ↦ y 0) = marg 0 := by
  have hfin : IsProbabilityMeasure (marg 0) := hm0
  have hsfin : ∀ i : Fin 1, SigmaFinite (marg i) := fun i ↦ by rw [Fin.eq_zero i]; infer_instance
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply 0) hs, show (fun y : Fin 1 → ℝ ↦ y 0) ⁻¹' s =
    Set.univ.pi (fun _ : Fin 1 ↦ s) by ext y; simp [Fin.forall_fin_one], Measure.pi_pi]; simp

private lemma integrable_pi_one (marg : Fin 1 → Measure ℝ) (hm0 : IsProbabilityMeasure (marg 0))
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (marg 0)) (hf : Integrable f (marg 0)) :
    Integrable (fun y : Fin 1 → ℝ ↦ f (y 0)) (Measure.pi marg) := by
  rw [← pi_one_map_zero marg hm0] at hf_meas hf
  exact (integrable_map_measure hf_meas (measurable_pi_apply 0).aemeasurable).mp hf

private lemma integral_pi_one (marg : Fin 1 → Measure ℝ) (hm0 : IsProbabilityMeasure (marg 0))
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (marg 0)) :
    ∫ y : Fin 1 → ℝ, f (y 0) ∂Measure.pi marg = ∫ z : ℝ, f z ∂marg 0 := by
  have hf' : AEStronglyMeasurable f ((Measure.pi marg).map fun y : Fin 1 → ℝ ↦ y 0) := by
    rw [pi_one_map_zero marg hm0]; exact hf_meas
  rw [← pi_one_map_zero marg hm0, integral_map (measurable_pi_apply 0).aemeasurable hf']

private lemma integrable_twoDirac {a b x y : ℝ} {f : ℝ → ℝ} :
    Integrable f (ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y) :=
  ((integrable_dirac (by simp) : Integrable f (Measure.dirac x)).smul_measure
    ENNReal.ofReal_ne_top).add_measure ((integrable_dirac (by simp) :
      Integrable f (Measure.dirac y)).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_twoDirac {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) (f : ℝ → ℝ) :
    ∫ z : ℝ, f z ∂(ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y) =
      a * f x + b * f y := by
  rw [integral_add_measure
      ((integrable_dirac (by simp) : Integrable f (Measure.dirac x)).smul_measure
        ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp) : Integrable f (Measure.dirac y)).smul_measure
        ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, integral_dirac, integral_dirac]

private lemma lintegral_abs_sub_gaussianReal (μ : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal |μ - y| ∂gaussianReal μ 1 = ENNReal.ofReal √(2 / Real.pi) := by
  have hmap_sub : (gaussianReal μ 1).map (fun y ↦ y - μ) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_sub_const (μ := μ) (v := 1) μ
  have hlin : ∫⁻ y : ℝ, ENNReal.ofReal |μ - y| ∂gaussianReal μ 1 =
      ∫⁻ u : ℝ, ENNReal.ofReal |u| ∂(gaussianReal μ 1).map (fun y ↦ y - μ) := by
    rw [lintegral_map (by fun_prop) (by fun_prop)]; congr with y; simp [abs_sub_comm]
  rw [hlin, hmap_sub, ← ofReal_integral_eq_lintegral_ofReal
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1) (ae_of_all _ fun _ ↦ abs_nonneg _),
    TauCeti.Probability.integral_abs_gaussianReal 1]; simp

private lemma integral_half_gauss_mix {G : Measure ℝ} {f : ℝ → ℝ}
    (hfG0 : Integrable f (gaussianReal 0 1)) (hfG : Integrable f G) :
    ∫ y : ℝ, f y ∂(ENNReal.ofReal (1 - 1 / 2) • gaussianReal 0 1 + ENNReal.ofReal (1 / 2) • G) =
      (1 / 2 : ℝ) * ∫ y, f y ∂gaussianReal 0 1 + (1 / 2 : ℝ) * ∫ y, f y ∂G := by
  rw [integral_add_measure (hfG0.smul_measure ENNReal.ofReal_ne_top)
      (hfG.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]; ring

/-- Unboundedness of `L₁(x, y) = |x - y 0|`. -/
theorem absLoss_unbounded : ∀ M : ℝ, ∃ x : ℝ, ∃ y : Fin 1 → ℝ, M < |x - y 0| := fun M ↦
  ⟨|M| + 1, fun _ ↦ 0, by rw [sub_zero, abs_of_nonneg (by positivity)]; linarith [le_abs_self M]⟩

/-- Strict consistency of `|x - y|` for `meanMeasureSet` on `{N(μ, 1) | μ ∈ ℝ}`. -/
theorem absLoss_isMeasureStrictlyConsistent_gauss :
    let ℱ_gauss : Set (Measure ℝ) := {P | ∃ μ : ℝ, P = gaussianReal μ 1}
    Statistics.IsMeasureStrictlyConsistent ℱ_gauss Statistics.meanMeasureSet
      (fun p : ℝ × ℝ ↦ |p.1 - p.2|) := by
  intro ℱ_gauss; refine Statistics.isMeasureStrictlyConsistent_iff.mpr ⟨by fun_prop, ?_⟩
  rintro P ⟨μ, rfl⟩ x
  have hint : ∀ z : ℝ, Integrable (fun y : ℝ ↦ |z - y|) (gaussianReal μ 1) := fun z ↦
    ((integrable_const |z|).add (TauCeti.Probability.integrable_abs_gaussianReal μ 1)).mono'
      (by fun_prop) (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact abs_sub z y)
  refine ⟨hint x, fun t ht ↦ ?_⟩
  rw [Statistics.mem_meanMeasureSet_iff, integral_id_gaussianReal] at ht
  have ht_eq : t = μ := ht; let a : ℝ := x - μ
  have hmap_sub : (gaussianReal μ 1).map (fun y ↦ y - μ) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_sub_const (μ := μ) (v := 1) μ
  have hshift : ∀ z : ℝ, ∫ y, |z - y| ∂gaussianReal μ 1 =
      ∫ u, |(z - μ) - u| ∂gaussianReal 0 1 := fun z ↦ by
    rw [show (fun y : ℝ ↦ |z - y|) = fun y ↦ |(z - μ) - (y - μ)| by ext y; ring_nf,
      ← hmap_sub, integral_map (by fun_prop) (by fun_prop)]
  have hsym_neg : (gaussianReal 0 1).map (fun u : ℝ ↦ -u) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg_eq : ∫ u, |a - u| ∂gaussianReal 0 1 = ∫ u, |a + u| ∂gaussianReal 0 1 := by
    conv_lhs => rw [← hsym_neg]
    rw [integral_map (by fun_prop) (by fun_prop)]; congr with u; simp [sub_neg_eq_add]
  have hint_a : Integrable (fun u : ℝ ↦ |a - u|) (gaussianReal 0 1) :=
    (⟨by fun_prop, hmap_sub⟩ : MeasurePreserving _ _ _).integrable_comp_emb
      (MeasurableEquiv.subRight μ).measurableEmbedding |>.mp
      (by simpa [a, Function.comp_def, sub_sub_sub_cancel_right] using hint x)
  have hint_aplus : Integrable (fun u : ℝ ↦ |a + u|) (gaussianReal 0 1) :=
    (⟨by fun_prop, hsym_neg⟩ : MeasurePreserving _ _ _).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hint_a |>
      fun h ↦ by simpa [Function.comp_def, sub_neg_eq_add] using h
  have hint_z := TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have hgap_fun : ∀ u : ℝ, 0 ≤ |a - u| + |a + u| - 2 * |u| := fun u ↦ by
    have hle : |2 * u| ≤ |a + u| + |a - u| := by
      rw [show |2 * u| = |(a + u) - (a - u)| by ring_nf]; exact abs_sub _ _
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hle; linarith
  have hint_gap := (hint_a.add hint_aplus).sub (hint_z.const_mul 2)
  have hdiff_id : 2 * (∫ y, |x - y| ∂gaussianReal μ 1 - ∫ y, |t - y| ∂gaussianReal μ 1) =
      ∫ u, (|a - u| + |a + u| - 2 * |u|) ∂gaussianReal 0 1 := by
    rw [ht_eq, hshift x, hshift μ, sub_self]; simp only [zero_sub, abs_neg]
    have hsub_int := integral_sub (hint_a.add hint_aplus) (hint_z.const_mul 2)
    have hadd_int := integral_add hint_a hint_aplus
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub_int hadd_int
    change 2 * (∫ u, |a - u| ∂gaussianReal 0 1 - ∫ u, |u| ∂gaussianReal 0 1) = _
    rw [hsub_int, hadd_int, integral_const_mul, ← hneg_eq]; ring
  have hnonneg : 0 ≤ ∫ u, (|a - u| + |a + u| - 2 * |u|) ∂gaussianReal 0 1 :=
    integral_nonneg hgap_fun
  refine ⟨by dsimp only; linarith, fun heq ↦ ?_⟩; dsimp only at heq
  have hzero_int : ∫ u, (|a - u| + |a + u| - 2 * |u|) ∂gaussianReal 0 1 = 0 := by linarith
  by_contra hne
  have hapos : 0 < |a| := abs_pos.mpr (sub_ne_zero.mpr (by
    simpa [Statistics.mem_meanMeasureSet_iff, integral_id_gaussianReal] using hne))
  have hs_bound : ∀ u ∈ Set.Ioc (-|a| / 4) (|a| / 4), |a| ≤ |a - u| + |a + u| - 2 * |u| :=
    fun u hu ↦ by
      have hu_abs : |u| ≤ |a| / 4 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hle : 2 * |a| ≤ |a - u| + |a + u| := by
        calc 2 * |a| = |2 * a| := by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        _ = |(a - u) + (a + u)| := by ring_nf
        _ ≤ |a - u| + |a + u| := abs_add_le _ _
      linarith
  have hmeas_pos : 0 < (gaussianReal 0 1).real (Set.Ioc (-|a| / 4) (|a| / 4)) := by
    rw [← show Set.Iic (|a| / 4) \ Set.Iic (-|a| / 4) = Set.Ioc (-|a| / 4) (|a| / 4) by
        ext y; simp [Set.mem_Ioc],
      measureReal_sdiff (Set.Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
      ← cdf_eq_real, ← cdf_eq_real]
    exact sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by linarith))
  have hpos_int : 0 < ∫ _ in Set.Ioc (-|a| / 4) (|a| / 4), |a| ∂gaussianReal 0 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]; exact mul_pos hapos hmeas_pos
  have hle0 := (setIntegral_mono_on integrableOn_const hint_gap.integrableOn measurableSet_Ioc
    hs_bound).trans ((setIntegral_le_integral (s := Set.Ioc (-|a| / 4) (|a| / 4)) hint_gap
    (ae_of_all _ hgap_fun)).trans hzero_int.le)
  linarith

private lemma abs_sub_integral_le_six_of_wassersteinEDist {P : Measure ℝ} [IsProbabilityMeasure P]
    {μ₀ : ℝ} (hdist : TauCeti.wassersteinEDist 1 (gaussianReal μ₀ 1) P ≤ 2) {t : ℝ}
    (ht : t = ∫ y : ℝ, y ∂P) :
    Integrable (fun y : ℝ ↦ |t - y|) P ∧ ∫ y : ℝ, |t - y| ∂P ≤ 6 := by
  have hsqrt_lt : √(2 / Real.pi) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num; rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hm0_lin : ∫⁻ y : ℝ, ENNReal.ofReal |μ₀ - y| ∂P ≤ ENNReal.ofReal 3 := by
    refine (lintegral_abs_sub_le_add_wassersteinEDist (gaussianReal μ₀ 1) P μ₀).trans ?_
    rw [lintegral_abs_sub_gaussianReal, show (3 : ℝ) = 1 + 2 by norm_num,
      ENNReal.ofReal_add zero_le_one (by norm_num), show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
    exact add_le_add (ENNReal.ofReal_le_ofReal hsqrt_lt.le) hdist
  have hint_sub_μ0 : Integrable (fun y : ℝ ↦ |μ₀ - y|) P :=
    ⟨by fun_prop, by simpa [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal (abs_nonneg _)] using
      hm0_lin.trans_lt ENNReal.ofReal_lt_top⟩
  have hint_id : Integrable (fun y : ℝ ↦ y) P :=
    ((integrable_const |μ₀|).add hint_sub_μ0).mono' (by fun_prop) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; calc |y| = |μ₀ - (μ₀ - y)| := by ring_nf
      _ ≤ |μ₀| + |μ₀ - y| := abs_sub _ _)
  have hint_t : Integrable (fun y : ℝ ↦ |t - y|) P :=
    ((integrable_const |t|).add hint_id.abs).mono' (by fun_prop) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact abs_sub t y)
  have h1 : ∫ y : ℝ, |μ₀ - y| ∂P ≤ 3 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sub_μ0
      (ae_of_all _ fun _ ↦ abs_nonneg _)] at hm0_lin
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 3)).mp hm0_lin
  have htμ : |t - μ₀| ≤ 3 := by
    rw [ht, show ∫ y : ℝ, y ∂P - μ₀ = ∫ y : ℝ, (y - μ₀) ∂P by
      rw [integral_sub hint_id (integrable_const μ₀), integral_const, probReal_univ, one_smul]]
    calc |∫ y : ℝ, (y - μ₀) ∂P| ≤ ∫ y : ℝ, |y - μ₀| ∂P :=
        (norm_integral_le_integral_norm (fun y : ℝ ↦ y - μ₀)).trans_eq (by simp [Real.norm_eq_abs])
    _ = ∫ y : ℝ, |μ₀ - y| ∂P := by congr with y; exact abs_sub_comm y μ₀
    _ ≤ 3 := h1
  have htri : ∫ y : ℝ, |t - y| ∂P ≤ ∫ y : ℝ, (|t - μ₀| + |μ₀ - y|) ∂P :=
    integral_mono hint_t ((integrable_const _).add hint_sub_μ0) fun y ↦ by
      rw [show t - y = (t - μ₀) + (μ₀ - y) by ring]; exact abs_add_le _ _
  rw [integral_add (integrable_const _) hint_sub_μ0, integral_const, probReal_univ,
    one_smul] at htri
  exact ⟨hint_t, by linarith⟩

/-- **Counterexample (failure of equality in proposed breakdown bound)**: on `{N(μ, 1)}` under the
1-Wasserstein distance `TauCeti.wassersteinEDist 1`, `|x - y|` breaks down at `1` (`r = 2, k = 1`),
while expected loss stays `≤ 6` (`infSupScoreSet = ∅`). -/
theorem prop_fsbdpLE_equality_counterexample :
    let ℱ_gauss : Set (Measure ℝ) := {P | ∃ μ : ℝ, P = gaussianReal μ 1}
    let T₁ : Measure (Fin 1 → ℝ) → Set ℝ :=
      fun P ↦ Statistics.meanMeasureSet (P.map (fun y : Fin 1 → ℝ ↦ y 0))
    let L₁ : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ |p.1 - p.2 0|
    strictConsBreakdownSet 1 (TauCeti.wassersteinEDist 1) ℱ_gauss T₁ L₁ 2 = {(1 : ℝ)} ∧
      (1 : ℝ) ∈ fullStrictConsBreakdownSet 1 (TauCeti.wassersteinEDist 1) ℱ_gauss T₁ L₁ 2 ∧
      infSupScoreSet 1 (TauCeti.wassersteinEDist 1) ℱ_gauss T₁ L₁ 2 = ∅ := by
  intro ℱ_gauss T₁ L₁
  let Q : Measure ℝ := ENNReal.ofReal (3 / 4) • Measure.dirac (-1 / 3 : ℝ) +
    ENNReal.ofReal (1 / 4) • Measure.dirac (1 : ℝ)
  have hQ_prob : IsProbabilityMeasure Q := TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
    (by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num) _ _
  have hQ_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ |x - y|) Q := fun _ ↦ integrable_twoDirac
  have hQ_mean : ∫ y : ℝ, y ∂Q = 0 := by
    rw [integral_twoDirac (by norm_num) (by norm_num) (-1 / 3 : ℝ) 1 (fun y ↦ y)]; norm_num
  have hQ_eval : ∀ x : ℝ, ∫ y : ℝ, |x - y| ∂Q =
      (3 / 4 : ℝ) * |x - (-1 / 3 : ℝ)| + (1 / 4 : ℝ) * |x - (1 : ℝ)| := fun x ↦
    integral_twoDirac (by norm_num) (by norm_num) (-1 / 3 : ℝ) 1 (fun y ↦ |x - y|)
  have hd_meas : Measurable fun z : ℝ × ℝ ↦ edist z.1 z.2 := by fun_prop
  have hQ_dist : TauCeti.wassersteinEDist 1 (gaussianReal 0 1) Q ≤ 2 := by
    have hgauss_d0 :
        TauCeti.wassersteinEDist 1 (gaussianReal 0 1) (Measure.dirac 0) =
          ENNReal.ofReal √(2 / Real.pi) := by
      rw [TauCeti.wassersteinEDist_comm hd_meas, wassersteinEDist_one_dirac_eq_lintegral,
        lintegral_abs_sub_gaussianReal]
    have h0_Q : TauCeti.wassersteinEDist 1 (Measure.dirac 0) Q = ENNReal.ofReal (1 / 2) := by
      rw [wassersteinEDist_one_dirac_eq_lintegral]
      have hfun : (fun y : ℝ ↦ |0 - y|) = fun y ↦ |y| := by ext y; simp
      rw [show (fun y : ℝ ↦ ENNReal.ofReal |0 - y|) = fun y ↦ ENNReal.ofReal |y| by ext y; simp,
        ← ofReal_integral_eq_lintegral_ofReal (hfun ▸ hQ_int 0) (ae_of_all _ fun _ ↦ abs_nonneg _),
        ← hfun, hQ_eval 0]; norm_num
    have hsqrt_lt : √(2 / Real.pi) < 1 := by
      rw [Real.sqrt_lt' one_pos]; norm_num; rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
    refine (TauCeti.wassersteinEDist_triangle hd_meas le_rfl
      (gaussianReal 0 1) (Measure.dirac 0) Q).trans ?_
    rw [hgauss_d0, h0_Q, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by norm_num),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hQ_ball : Q ∈ contBall (TauCeti.wassersteinEDist 1) ℱ_gauss 2 :=
    ⟨hQ_prob, gaussianReal 0 1, ⟨0, rfl⟩, hQ_dist⟩
  have h1_mem :
      (1 : ℝ) ∈ strictConsBreakdownSet 1 (TauCeti.wassersteinEDist 1) ℱ_gauss T₁ L₁ 2 := by
    refine ⟨1, le_rfl, by norm_num, fun _ ↦ Q, ⟨{0}, Finset.card_singleton 0,
      fun _ _ ↦ hQ_ball, fun i hi ↦ (by rw [Fin.eq_zero i] at hi; exact
        (hi (Finset.mem_singleton_self 0)).elim)⟩, 0, ?_, -1 / 3, ?_,
      integrable_pi_one (fun _ ↦ Q) hQ_prob (by fun_prop) (hQ_int 0),
      integrable_pi_one (fun _ ↦ Q) hQ_prob (by fun_prop) (hQ_int (-1 / 3)), ?_⟩
    · dsimp only [T₁]; rw [Statistics.mem_meanMeasureSet_iff, pi_one_map_zero _ hQ_prob, hQ_mean]
    · dsimp only [T₁]; rw [Statistics.mem_meanMeasureSet_iff, pi_one_map_zero _ hQ_prob, hQ_mean]
      norm_num
    · change ∫ y : Fin 1 → ℝ, (fun z : ℝ ↦ |(-1 / 3 : ℝ) - z|) (y 0) ∂Measure.pi (fun _ ↦ Q) ≤
        ∫ y : Fin 1 → ℝ, (fun z : ℝ ↦ |(0 : ℝ) - z|) (y 0) ∂Measure.pi (fun _ ↦ Q)
      rw [integral_pi_one (fun _ ↦ Q) hQ_prob (f := fun z : ℝ ↦ |(-1 / 3 : ℝ) - z|) (by fun_prop),
        integral_pi_one (fun _ ↦ Q) hQ_prob (f := fun z : ℝ ↦ |(0 : ℝ) - z|) (by fun_prop),
        hQ_eval (-1 / 3), hQ_eval 0]; norm_num
  have h1_full :
      (1 : ℝ) ∈ fullStrictConsBreakdownSet 1 (TauCeti.wassersteinEDist 1) ℱ_gauss T₁ L₁ 2 :=
    let ⟨m, hm, hq, marg, hmarg, t, ht, x, hx, _, _, hle⟩ := h1_mem
    ⟨m, hm, hq, marg, hmarg, Or.inr ⟨t, ht, x, hx, hle⟩⟩
  have hset_eq :
      strictConsBreakdownSet 1 (TauCeti.wassersteinEDist 1) ℱ_gauss T₁ L₁ 2 = {(1 : ℝ)} := by
    refine Subset.antisymm (fun q hq ↦ ?_) (Set.singleton_subset_iff.mpr h1_mem)
    rcases hq with ⟨m, hm, rfl, marg, hmarg, t, ht, x, hx, _, _, hle⟩; interval_cases m
    · rcases hmarg with ⟨S, hS0, _, hclean⟩; have hS_emp := Finset.card_eq_zero.mp hS0
      have h0_mem : marg 0 ∈ ℱ_gauss := (hclean 0 (by simp [hS_emp])).1
      have hm0 : IsProbabilityMeasure (marg 0) := (hclean 0 (by simp [hS_emp])).2
      dsimp only [T₁] at ht hx
      rw [Statistics.mem_meanMeasureSet_iff, pi_one_map_zero marg hm0] at ht hx
      have hlt := absLoss_isMeasureStrictlyConsistent_gauss.expectedScore_lt h0_mem
        (Statistics.mem_meanMeasureSet_iff.mpr ht)
        fun h ↦ hx (Statistics.mem_meanMeasureSet_iff.mp h)
      have hmap_eq : ∀ z : ℝ,
          ∫ y : Fin 1 → ℝ, |z - y 0| ∂Measure.pi marg = ∫ y : ℝ, |z - y| ∂marg 0 := fun z ↦
        integral_pi_one marg hm0 (f := fun y : ℝ ↦ |z - y|) (by fun_prop)
      rw [hmap_eq x, hmap_eq t] at hle; exact absurd hle hlt.not_ge
    · simp
  have hinf_empty : infSupScoreSet 1 (TauCeti.wassersteinEDist 1) ℱ_gauss T₁ L₁ 2 = ∅ := by
    ext q; simp only [mem_empty_iff_false, iff_false]
    rintro ⟨_, _, rfl, S, _, _, _, hM⟩; obtain ⟨marg, hS_mem, hnot_mem, t, ht, hbad⟩ := hM 7
    have hm0 : IsProbabilityMeasure (marg 0) := by
      by_cases h0 : (0 : Fin 1) ∈ S
      · exact (hS_mem 0 h0).1
      · exact (hnot_mem 0 h0).2
    have hbound_0 : ∃ F₀ ∈ ℱ_gauss, TauCeti.wassersteinEDist 1 F₀ (marg 0) ≤ 2 := by
      by_cases h0 : (0 : Fin 1) ∈ S
      · exact (hS_mem 0 h0).2
      · exact ⟨marg 0, (hnot_mem 0 h0).1, by
          rw [TauCeti.wassersteinEDist_self_of_measurable_edist hd_meas]; exact bot_le⟩
    rcases hbound_0 with ⟨_, ⟨_, rfl⟩, hdist⟩
    dsimp only [T₁] at ht; rw [Statistics.mem_meanMeasureSet_iff, pi_one_map_zero marg hm0] at ht
    have hbound := abs_sub_integral_le_six_of_wassersteinEDist hdist ht
    rcases hbad with hnot | hlt
    · exact hnot (integrable_pi_one marg hm0 (f := fun y : ℝ ↦ |t - y|) (by fun_prop) hbound.1)
    · have hval : ∫ y : Fin 1 → ℝ, L₁ (t, y) ∂Measure.pi marg = ∫ y : ℝ, |t - y| ∂marg 0 :=
        integral_pi_one marg hm0 (f := fun y : ℝ ↦ |t - y|) (by fun_prop)
      rw [hval] at hlt; linarith [hbound.2]
  exact ⟨hset_eq, h1_full, hinf_empty⟩

/-- Total variation extended distance restricted to finite-second-moment probability measures. -/
@[expose] noncomputable def tvL2EDist (P Q : Measure ℝ) : ℝ≥0∞ :=
  sInf {d : ℝ≥0∞ | Integrable (fun y : ℝ ↦ y ^ 2) P ∧ Integrable (fun y : ℝ ↦ y ^ 2) Q ∧
    d = etvDist P Q}

theorem tvL2EDist_def (P Q : Measure ℝ) :
    tvL2EDist P Q = sInf {d : ℝ≥0∞ | Integrable (fun y : ℝ ↦ y ^ 2) P ∧
      Integrable (fun y : ℝ ↦ y ^ 2) Q ∧ d = etvDist P Q} := rfl

/-- When both `P` and `Q` have finite second moment, `tvL2EDist P Q = etvDist P Q`. -/
theorem tvL2EDist_eq_of_integrable {P Q : Measure ℝ}
    (hP : Integrable (fun y : ℝ ↦ y ^ 2) P) (hQ : Integrable (fun y : ℝ ↦ y ^ 2) Q) :
    tvL2EDist P Q = etvDist P Q := by
  have hset : {d : ℝ≥0∞ | Integrable (fun y : ℝ ↦ y ^ 2) P ∧ Integrable (fun y : ℝ ↦ y ^ 2) Q ∧
      d = etvDist P Q} = {etvDist P Q} := by ext d; simp [hP, hQ]
  rw [tvL2EDist_def, hset, sInf_singleton]

/-- When either `P` or `Q` lacks finite second moment, `tvL2EDist P Q = ⊤`. -/
theorem tvL2EDist_eq_top_of_not {P Q : Measure ℝ}
    (hnot : ¬ (Integrable (fun y : ℝ ↦ y ^ 2) P ∧ Integrable (fun y : ℝ ↦ y ^ 2) Q)) :
    tvL2EDist P Q = ⊤ := by
  have hset : {d : ℝ≥0∞ | Integrable (fun y : ℝ ↦ y ^ 2) P ∧ Integrable (fun y : ℝ ↦ y ^ 2) Q ∧
      d = etvDist P Q} = ∅ := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, _⟩; exact hnot ⟨h1, h2⟩
  rw [tvL2EDist_def, hset, sInf_empty]

/-- Reflexivity of `tvL2EDist` on finite-second-moment measures. -/
theorem tvL2EDist_self {P : Measure ℝ} [IsFiniteMeasure P]
    (hP : Integrable (fun y : ℝ ↦ y ^ 2) P) : tvL2EDist P P = 0 := by
  rw [tvL2EDist_eq_of_integrable hP hP, etvDist_self]

/-- Symmetry of `tvL2EDist`. -/
theorem tvL2EDist_comm (P Q : Measure ℝ) : tvL2EDist P Q = tvL2EDist Q P := by
  by_cases hPQ : Integrable (fun y : ℝ ↦ y ^ 2) P ∧ Integrable (fun y : ℝ ↦ y ^ 2) Q
  · rw [tvL2EDist_eq_of_integrable hPQ.1 hPQ.2, tvL2EDist_eq_of_integrable hPQ.2 hPQ.1,
      etvDist_comm]
  · exact (tvL2EDist_eq_top_of_not hPQ).trans
      (tvL2EDist_eq_top_of_not fun h ↦ hPQ ⟨h.2, h.1⟩).symm

/-- Triangle inequality for `tvL2EDist`. -/
theorem tvL2EDist_triangle (P Q R : Measure ℝ) : tvL2EDist P R ≤ tvL2EDist P Q + tvL2EDist Q R := by
  by_cases hPQ : Integrable (fun y : ℝ ↦ y ^ 2) P ∧ Integrable (fun y : ℝ ↦ y ^ 2) Q
  · by_cases hQR : Integrable (fun y : ℝ ↦ y ^ 2) Q ∧ Integrable (fun y : ℝ ↦ y ^ 2) R
    · rw [tvL2EDist_eq_of_integrable hPQ.1 hQR.2, tvL2EDist_eq_of_integrable hPQ.1 hPQ.2,
        tvL2EDist_eq_of_integrable hQR.1 hQR.2]; exact etvDist_triangle P Q R
    · rw [tvL2EDist_eq_top_of_not hQR, add_top]; exact le_top
  · rw [tvL2EDist_eq_top_of_not hPQ, top_add]; exact le_top

/-- Definiteness of `tvL2EDist` on finite-second-moment finite measures. -/
theorem tvL2EDist_eq_zero_iff {P Q : Measure ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : Integrable (fun y : ℝ ↦ y ^ 2) P) (hQ : Integrable (fun y : ℝ ↦ y ^ 2) Q) :
    tvL2EDist P Q = 0 ↔ P = Q := by rw [tvL2EDist_eq_of_integrable hP hQ, etvDist_eq_zero_iff]

/-- **Counterexample (failure of upper bound when supremum is outside expectation)**: on
`{N(μ, 1)}` with `(x - y 0)²` and `tvL2EDist` (`r = 1, k = 1`), `fullStrictConsBreakdownSet = ∅`
while symmetric Dirac mixtures witness `1 ∈ infSupScoreSet`. -/
theorem prop_fsbdpLE_upper_bound_counterexample :
    let ℱ_gauss : Set (Measure ℝ) := {P | ∃ μ : ℝ, P = gaussianReal μ 1}
    let T₁ : Measure (Fin 1 → ℝ) → Set ℝ :=
      fun P ↦ Statistics.meanMeasureSet (P.map (fun y : Fin 1 → ℝ ↦ y 0))
    let L₂ : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ (p.1 - p.2 0) ^ 2
    fullStrictConsBreakdownSet 1 tvL2EDist ℱ_gauss T₁ L₂ 1 = ∅ ∧
      (1 : ℝ) ∈ infSupScoreSet 1 tvL2EDist ℱ_gauss T₁ L₂ 1 := by
  intro ℱ_gauss T₁ L₂
  have hempty : fullStrictConsBreakdownSet 1 tvL2EDist ℱ_gauss T₁ L₂ 1 = ∅ := by
    ext q; simp only [mem_empty_iff_false, iff_false]
    rintro ⟨_, _, rfl, marg, hmarg, hbad⟩
    have hm0_prob : IsProbabilityMeasure (marg 0) := by
      rcases hmarg with ⟨S, _, hS, hnot⟩
      by_cases h0 : (0 : Fin 1) ∈ S
      · exact (hS 0 h0).1
      · exact (hnot 0 h0).2
    have hm0_sq : Integrable (fun y : ℝ ↦ y ^ 2) (marg 0) := by
      rcases hmarg with ⟨S, _, hS, hnot⟩; by_cases h0 : (0 : Fin 1) ∈ S
      · rcases (hS 0 h0).2 with ⟨_, _, hdist⟩; by_contra hnot_sq
        rw [tvL2EDist_eq_top_of_not fun h ↦ hnot_sq h.2] at hdist
        exact ENNReal.top_ne_one (top_le_iff.mp hdist).symm
      · rcases (hnot 0 h0).1 with ⟨μ, hμ⟩; rw [hμ]; exact (memLp_id_gaussianReal 2).integrable_sq
    have hsc := Statistics.squaredLoss_isMeasureStrictlyConsistent_mean
    have hm0_mem : marg 0 ∈ {P : Measure ℝ | IsProbabilityMeasure P ∧
        Integrable (fun y : ℝ ↦ y ^ 2) P} := ⟨hm0_prob, hm0_sq⟩
    rcases hbad with hnot_int | ⟨t, ht, x, hx, hle⟩
    · exact hnot_int fun x ↦
        integrable_pi_one marg hm0_prob (by fun_prop) (hsc.integrable hm0_mem x)
    · dsimp only [T₁] at ht hx
      rw [Statistics.mem_meanMeasureSet_iff, pi_one_map_zero marg hm0_prob] at ht hx
      have hlt := hsc.expectedScore_lt hm0_mem (Statistics.mem_meanMeasureSet_iff.mpr ht)
        fun h ↦ hx (Statistics.mem_meanMeasureSet_iff.mp h)
      have hmap_eq : ∀ z : ℝ,
          ∫ y : Fin 1 → ℝ, (z - y 0) ^ 2 ∂Measure.pi marg = ∫ y : ℝ, (z - y) ^ 2 ∂marg 0 :=
        fun z ↦ integral_pi_one marg hm0_prob (f := fun y : ℝ ↦ (z - y) ^ 2) (by fun_prop)
      rw [hmap_eq x, hmap_eq t] at hle; exact absurd hle hlt.not_ge
  have h1_sup : (1 : ℝ) ∈ infSupScoreSet 1 tvL2EDist ℱ_gauss T₁ L₂ 1 := by
    have hball_ne : (contBall tvL2EDist ℱ_gauss 1).Nonempty :=
      ⟨gaussianReal 0 1, inferInstance, gaussianReal 0 1, ⟨0, rfl⟩, by
        rw [tvL2EDist_self (memLp_id_gaussianReal 2).integrable_sq]; exact bot_le⟩
    refine ⟨1, le_rfl, by norm_num, {0}, Finset.card_singleton 0, hball_ne,
      ⟨gaussianReal 0 1, ⟨0, rfl⟩⟩, fun M ↦ ?_⟩
    let K : ℝ := √(2 * max M 0 + 1)
    let G_K : Measure ℝ := ENNReal.ofReal (1 / 2) • Measure.dirac (-K) +
      ENNReal.ofReal (1 / 2) • Measure.dirac K
    let Q_K : Measure ℝ := ENNReal.ofReal (1 - 1 / 2) • gaussianReal 0 1 +
      ENNReal.ofReal (1 / 2) • G_K
    have hG_prob : IsProbabilityMeasure G_K :=
      TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
        (by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num) _ _
    have hQ_cont : Q_K ∈ contaminationNeighborhood (1 / 2) (gaussianReal 0 1) :=
      mem_contaminationNeighborhood_iff.mpr
        ⟨TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
          (by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num) _ _, G_K, hG_prob,
          rfl⟩
    have hQ_prob := (mem_contaminationNeighborhood_iff.mp hQ_cont).1
    have hGauss_id : Integrable (fun y : ℝ ↦ y) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 1).integrable le_rfl
    have hGauss_sq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    have hQ_sq : Integrable (fun y : ℝ ↦ y ^ 2) Q_K :=
      (hGauss_sq.smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_twoDirac : Integrable (fun y : ℝ ↦ y ^ 2) G_K).smul_measure
          ENNReal.ofReal_ne_top)
    have hQ_ball : Q_K ∈ contBall tvL2EDist ℱ_gauss 1 := by
      refine ⟨hQ_prob, gaussianReal 0 1, ⟨0, rfl⟩, ?_⟩
      rw [tvL2EDist_eq_of_integrable hGauss_sq hQ_sq, etvDist_comm, ← ofReal_tvDist]
      have htv : tvDist Q_K (gaussianReal 0 1) ≤ 1 := by
        linarith [tvDist_le_of_mem_contaminationNeighborhood
          (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) hQ_cont]
      exact (ENNReal.ofReal_le_ofReal htv).trans_eq (by norm_num)
    have hQ_mean : ∫ y : ℝ, y ∂Q_K = 0 := by
      have hG_m : ∫ y : ℝ, y ∂G_K = 0 := by
        rw [integral_twoDirac (by norm_num) (by norm_num) (-K) K (fun y ↦ y)]; ring
      have hG_id : Integrable (fun y : ℝ ↦ y) G_K := integrable_twoDirac
      change ∫ y : ℝ, y ∂(ENNReal.ofReal (1 - 1 / 2) • gaussianReal 0 1 +
        ENNReal.ofReal (1 / 2) • G_K) = 0
      rw [integral_half_gauss_mix hGauss_id hG_id, integral_id_gaussianReal, hG_m]; ring
    have hQ_eval0 : M < ∫ y : ℝ, (0 - y) ^ 2 ∂Q_K := by
      have hG_sq_val : ∫ y : ℝ, y ^ 2 ∂G_K = K ^ 2 := by
        rw [integral_twoDirac (by norm_num) (by norm_num) (-K) K (fun y ↦ y ^ 2)]; ring
      have hG_sq : Integrable (fun y : ℝ ↦ y ^ 2) G_K := integrable_twoDirac
      rw [show (fun y : ℝ ↦ (0 - y) ^ 2) = fun y ↦ y ^ 2 by ext y; ring]
      change M < ∫ y : ℝ, y ^ 2 ∂(ENNReal.ofReal (1 - 1 / 2) • gaussianReal 0 1 +
        ENNReal.ofReal (1 / 2) • G_K)
      rw [integral_half_gauss_mix hGauss_sq hG_sq, TauCeti.Probability.integral_sq_gaussianReal,
        hG_sq_val, Real.sq_sqrt (by positivity)]
      norm_num; linarith [le_max_left M 0]
    refine ⟨fun _ ↦ Q_K, fun _ _ ↦ hQ_ball, fun i hi ↦ ?_, 0, ?_, Or.inr ?_⟩
    · rw [Fin.eq_zero i] at hi; exact absurd (Finset.mem_singleton_self 0) hi
    · dsimp only [T₁]; rw [Statistics.mem_meanMeasureSet_iff, pi_one_map_zero _ hQ_prob, hQ_mean]
    · change M < ∫ y : Fin 1 → ℝ, ((fun z : ℝ ↦ (0 - z) ^ 2) (y 0)) ∂Measure.pi (fun _ ↦ Q_K)
      rw [integral_pi_one (fun _ ↦ Q_K) hQ_prob (f := fun z : ℝ ↦ (0 - z) ^ 2) (by fun_prop)]
      exact hQ_eval0
  exact ⟨hempty, h1_sup⟩

end BreakdownUpperBound

/-! ### 3. Hard Ranking Loss: Concordant Sign Discrepancy and Discordant Repair -/
section HardRankingLoss

/-- Concordant hard ranking loss summing indicators of `σ k < σ l ∧ σHat k < σHat l`. -/
@[expose] noncomputable def hardRankingLossRaw (K : ℕ) (σ σHat : Equiv.Perm (Fin K)) : ℝ :=
  ((K * (K - 1) : ℕ) : ℝ)⁻¹ *
    ∑ k : Fin K, ∑ l : Fin K, if k ≠ l ∧ σ k < σ l ∧ σHat k < σHat l then (1 : ℝ) else 0

theorem hardRankingLossRaw_def (K : ℕ) (σ σHat : Equiv.Perm (Fin K)) :
    hardRankingLossRaw K σ σHat = ((K * (K - 1) : ℕ) : ℝ)⁻¹ *
      ∑ k : Fin K, ∑ l : Fin K, if k ≠ l ∧ σ k < σ l ∧ σHat k < σHat l then (1 : ℝ) else 0 := rfl

/-- Repaired hard ranking loss counting discordant ordered pairs `σ k < σ l ∧ σHat l < σHat k`. -/
@[expose] noncomputable def hardRankingLoss (K : ℕ) (σ σHat : Equiv.Perm (Fin K)) : ℝ :=
  ((K * (K - 1) : ℕ) : ℝ)⁻¹ *
    ∑ k : Fin K, ∑ l : Fin K, if σ k < σ l ∧ σHat l < σHat k then (1 : ℝ) else 0

theorem hardRankingLoss_def (K : ℕ) (σ σHat : Equiv.Perm (Fin K)) :
    hardRankingLoss K σ σHat = ((K * (K - 1) : ℕ) : ℝ)⁻¹ *
      ∑ k : Fin K, ∑ l : Fin K, if σ k < σ l ∧ σHat l < σHat k then (1 : ℝ) else 0 := rfl

private lemma sum_perm_lt_eq (K : ℕ) (σ : Equiv.Perm (Fin K)) :
    2 * ∑ k : Fin K, ∑ l : Fin K, (if σ k < σ l then (1 : ℝ) else 0) =
      ((K * (K - 1) : ℕ) : ℝ) := by
  have hreindex : ∑ k : Fin K, ∑ l : Fin K, (if σ k < σ l then (1 : ℝ) else 0) =
      ∑ i : Fin K, ∑ j : Fin K, (if i < j then (1 : ℝ) else 0) := by
    rw [Equiv.sum_comp σ (fun i ↦ ∑ l : Fin K, if i < σ l then (1 : ℝ) else 0)]
    exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (fun j ↦ if i < j then (1 : ℝ) else 0)
  have hswap : ∑ i : Fin K, ∑ j : Fin K, (if j < i then (1 : ℝ) else 0) =
      ∑ i : Fin K, ∑ j : Fin K, (if i < j then (1 : ℝ) else 0) := Finset.sum_comm
  have hdiag : ∑ i : Fin K, ∑ j : Fin K, (if i = j then (1 : ℝ) else 0) = (K : ℝ) := by simp
  have htotal : (∑ i : Fin K, ∑ j : Fin K, (if i < j then (1 : ℝ) else 0)) +
      (∑ i : Fin K, ∑ j : Fin K, (if j < i then (1 : ℝ) else 0)) +
      (∑ i : Fin K, ∑ j : Fin K, (if i = j then (1 : ℝ) else 0)) = ((K * K : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hinner : ∀ i : Fin K, (∑ j : Fin K, (if i < j then (1 : ℝ) else 0)) +
        (∑ j : Fin K, (if j < i then (1 : ℝ) else 0)) +
        (∑ j : Fin K, (if i = j then (1 : ℝ) else 0)) = (K : ℝ) := fun i ↦ by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have h1 : ∀ j : Fin K, (if i < j then (1 : ℝ) else 0) + (if j < i then 1 else 0) +
          (if i = j then 1 else 0) = 1 := fun j ↦ by
        rcases lt_trichotomy i j with h | rfl | h <;> simp [*, ne_of_lt, ne_of_gt, not_lt_of_gt]
      simp [h1]
    have hsum_eq : ∑ i : Fin K, ((∑ j : Fin K, (if i < j then (1 : ℝ) else 0)) +
        (∑ j : Fin K, (if j < i then (1 : ℝ) else 0)) +
        (∑ j : Fin K, (if i = j then (1 : ℝ) else 0))) = ∑ _i : Fin K, (K : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ hinner i
    simpa [Nat.cast_mul] using hsum_eq
  rw [hreindex]; rw [hswap, hdiag] at htotal
  have hmul : ((K * (K - 1) : ℕ) : ℝ) + (K : ℝ) = ((K * K : ℕ) : ℝ) := by
    exact_mod_cast (show (K * (K - 1) : ℕ) + K = K * K by
      cases K with | zero => simp | succ m => simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]; ring)
  linarith

/-- Complementarity for `K ≥ 2`: `hardRankingLoss K σ σHat + hardRankingLossRaw K σ σHat = 1/2`. -/
theorem hardRankingLoss_add_raw_eq_half {K : ℕ} (hK : 2 ≤ K) (σ σHat : Equiv.Perm (Fin K)) :
    hardRankingLoss K σ σHat + hardRankingLossRaw K σ σHat = 1 / 2 := by
  have hden : ((K * (K - 1) : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))).ne'
  have hpair : ∀ k l : Fin K, (if σ k < σ l ∧ σHat l < σHat k then (1 : ℝ) else 0) +
      (if k ≠ l ∧ σ k < σ l ∧ σHat k < σHat l then (1 : ℝ) else 0) =
      if σ k < σ l then (1 : ℝ) else 0 := fun k l ↦ by
    by_cases hkl : σ k < σ l
    · have hne : k ≠ l := fun h ↦ by subst h; exact lt_irrefl _ hkl
      rcases lt_or_gt_of_ne (fun h ↦ hne (σHat.injective h)) with h1 | h1 <;>
        simp [hkl, hne, h1, h1.not_gt]
    · simp [hkl]
  rw [hardRankingLoss_def, hardRankingLossRaw_def, ← mul_add, ← Finset.sum_add_distrib]
  have hsum : ∑ k : Fin K, ((∑ l : Fin K, if σ k < σ l ∧ σHat l < σHat k then (1 : ℝ) else 0) +
        (∑ l : Fin K, if k ≠ l ∧ σ k < σ l ∧ σHat k < σHat l then (1 : ℝ) else 0)) =
      ∑ k : Fin K, ∑ l : Fin K, (if σ k < σ l then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ ↦ hpair k l
  rw [hsum]; have htot := sum_perm_lt_eq K σ; field_simp [hden]; linarith

/-- Nonnegativity of `hardRankingLoss`. -/
theorem hardRankingLoss_nonneg (K : ℕ) (σ σHat : Equiv.Perm (Fin K)) :
    0 ≤ hardRankingLoss K σ σHat := by
  rw [hardRankingLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

private lemma perm_eq_one_of_strictMono {K : ℕ} {τ : Equiv.Perm (Fin K)} (hτ : StrictMono τ) :
    τ = 1 := by
  have hle : ∀ {ρ : Equiv.Perm (Fin K)}, StrictMono ρ → ∀ i : Fin K, i ≤ ρ i := fun hρ ⟨i, hi⟩ ↦ by
    induction i with
    | zero => exact Fin.le_def.mpr (Nat.zero_le _)
    | succ m ih => exact Fin.le_def.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt
        (Fin.le_def.mp (ih (Nat.lt_of_succ_lt hi))) (hρ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)))))
  have hsymm : StrictMono τ.symm := fun i j hij ↦ by
    by_contra hnot; have hback := hτ.monotone (not_lt.mp hnot)
    simp only [Equiv.apply_symm_apply] at hback; exact hij.not_ge hback
  ext i; exact le_antisymm (by simpa using hle hsymm (τ i)) (hle hτ i)

/-- The repaired hard ranking loss vanishes iff `σHat = σ`. -/
theorem hardRankingLoss_eq_zero_iff (K : ℕ) (σ σHat : Equiv.Perm (Fin K)) :
    hardRankingLoss K σ σHat = 0 ↔ σHat = σ := by
  constructor
  · intro h0; by_cases hK : K ≤ 1
    · ext i; have := (σHat i).isLt; have := (σ i).isLt; omega
    · have hinv_pos : (0 : ℝ) < ((K * (K - 1) : ℕ) : ℝ)⁻¹ :=
        inv_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
      rw [hardRankingLoss_def, mul_eq_zero] at h0; rcases h0 with hbad | hsum0
      · exact absurd hbad hinv_pos.ne'
      · have hzero : ∀ k l : Fin K, (if σ k < σ l ∧ σHat l < σHat k then (1 : ℝ) else 0) = 0 := by
          have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ by
            split_ifs <;> norm_num).mp hsum0
          intro k l; exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
            split_ifs <;> norm_num).mp (h1 k (Finset.mem_univ k)) l (Finset.mem_univ l)
        have hmono : StrictMono (σ.symm.trans σHat) := fun i j hij ↦ by
          have hterm := hzero (σ.symm i) (σ.symm j)
          simp only [Equiv.apply_symm_apply, hij, true_and] at hterm
          have hnot_lt : ¬ σHat (σ.symm j) < σHat (σ.symm i) := fun hc ↦ by simp [hc] at hterm
          have hne : σHat (σ.symm i) ≠ σHat (σ.symm j) := fun h ↦
            hij.ne (by simpa using (σ.symm.trans σHat).injective h)
          exact lt_of_le_of_ne (not_lt.mp hnot_lt) hne
        exact Equiv.ext fun k ↦ by
          simpa using congrFun (congrArg DFunLike.coe (perm_eq_one_of_strictMono hmono)) (σ k)
  · intro heq; rw [heq, hardRankingLoss_def]
    have hzero : ∀ k l : Fin K, (if σ k < σ l ∧ σ l < σ k then (1 : ℝ) else 0) = 0 := fun k l ↦ by
      split_ifs with h
      · exact (h.1.trans h.2).false.elim
      · rfl
    simp only [hzero, Finset.sum_const_zero, mul_zero]

/-- For `K ≥ 2`, `hardRankingLossRaw` assigns score `1 / 2` to the true permutation `σ`. -/
theorem hardRankingLossRaw_self_eq_half {K : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    hardRankingLossRaw K σ σ = 1 / 2 := by
  have h := hardRankingLoss_add_raw_eq_half hK σ σ
  rw [(hardRankingLoss_eq_zero_iff K σ σ).mpr rfl, zero_add] at h; exact h

/-- `hardRankingLossRaw` vanishes on the completely reversed permutation `σ.trans Fin.revPerm`. -/
theorem hardRankingLossRaw_rev_eq_zero (K : ℕ) (σ : Equiv.Perm (Fin K)) :
    hardRankingLossRaw K σ (σ.trans Fin.revPerm) = 0 := by
  rw [hardRankingLossRaw_def]
  have hzero : ∀ k l : Fin K,
      (if k ≠ l ∧ σ k < σ l ∧ (σ.trans Fin.revPerm) k < (σ.trans Fin.revPerm) l then (1 : ℝ)
        else 0) = 0 := fun k l ↦ by
    split_ifs with h
    · have hrev : Fin.rev (σ k) < Fin.rev (σ l) := by simpa using h.2.2
      rw [Fin.rev_lt_rev] at hrev; exact (h.2.1.trans hrev).false.elim
    · rfl
  simp only [hzero, Finset.sum_const_zero, mul_zero]

/-- Pointwise strict inconsistency of `hardRankingLossRaw`: `σ.trans Fin.revPerm` gives `0 < 1/2`.
-/
theorem hardRankingLossRaw_rev_lt_self {K : ℕ} (hK : 2 ≤ K) (σ : Equiv.Perm (Fin K)) :
    σ.trans Fin.revPerm ≠ σ ∧
      hardRankingLossRaw K σ (σ.trans Fin.revPerm) < hardRankingLossRaw K σ σ ∧
      ∀ σHat : Equiv.Perm (Fin K), hardRankingLossRaw K σ σHat ≤ hardRankingLossRaw K σ σ ∧
        (hardRankingLossRaw K σ σHat = hardRankingLossRaw K σ σ → σHat = σ) := by
  have hne : σ.trans Fin.revPerm ≠ σ := fun heq ↦ by
    have hrev : (Fin.revPerm : Equiv.Perm (Fin K)) = 1 := Equiv.ext fun k ↦ by
      simpa using congrFun (congrArg DFunLike.coe heq) (σ.symm k)
    have h0 := congrFun (congrArg DFunLike.coe hrev) ⟨0, by omega⟩
    simp only [Fin.revPerm_apply, Equiv.Perm.coe_one, id_eq, Fin.ext_iff, Fin.val_rev] at h0; omega
  refine ⟨hne, by rw [hardRankingLossRaw_rev_eq_zero, hardRankingLossRaw_self_eq_half hK]; norm_num,
    fun σHat ↦ ?_⟩
  have hsum := hardRankingLoss_add_raw_eq_half hK σ σHat
  have hnn := hardRankingLoss_nonneg K σ σHat; rw [hardRankingLossRaw_self_eq_half hK]
  exact ⟨by linarith, fun heq ↦ (hardRankingLoss_eq_zero_iff K σ σHat).mp (by linarith)⟩

/-- Condorcet-consistent ranking functional on `Equiv.Perm (Fin K)`. -/
@[expose] noncomputable def condorcetRankSet (K : ℕ) [MeasurableSpace (Equiv.Perm (Fin K))]
    (P : Measure (Equiv.Perm (Fin K))) : Set (Equiv.Perm (Fin K)) :=
  {σ₀ | ∀ k l : Fin K, σ₀ k < σ₀ l → (1 / 2 : ℝ) < P.real {σ | σ k < σ l}}

theorem condorcetRankSet_def (K : ℕ) [MeasurableSpace (Equiv.Perm (Fin K))]
    (P : Measure (Equiv.Perm (Fin K))) :
    condorcetRankSet K P =
      {σ₀ | ∀ k l : Fin K, σ₀ k < σ₀ l → (1 / 2 : ℝ) < P.real {σ | σ k < σ l}} := rfl

/-- Probability measures on `Equiv.Perm (Fin K)` possessing a Condorcet ranking. -/
@[expose] def condorcetMeasureFamily (K : ℕ) [MeasurableSpace (Equiv.Perm (Fin K))] :
    Set (Measure (Equiv.Perm (Fin K))) :=
  {P | IsProbabilityMeasure P ∧ (condorcetRankSet K P).Nonempty}

theorem condorcetMeasureFamily_def (K : ℕ) [MeasurableSpace (Equiv.Perm (Fin K))] :
    condorcetMeasureFamily K =
      {P | IsProbabilityMeasure P ∧ (condorcetRankSet K P).Nonempty} := rfl

/-- Non-vacuity witness: Dirac measures and `3/4 : 1/4` reversal mixtures belong to
`condorcetMeasureFamily K`. -/
theorem dirac_mem_condorcetMeasureFamily (K : ℕ) [MeasurableSpace (Equiv.Perm (Fin K))]
    [DiscreteMeasurableSpace (Equiv.Perm (Fin K))] (σ₀ : Equiv.Perm (Fin K)) :
    Measure.dirac σ₀ ∈ condorcetMeasureFamily K ∧
      (ENNReal.ofReal (3 / 4) • Measure.dirac σ₀ +
        ENNReal.ofReal (1 / 4) • Measure.dirac (σ₀.trans Fin.revPerm)) ∈
          condorcetMeasureFamily K := by
  classical
  have hdir_real : ∀ (τ : Equiv.Perm (Fin K)) (s : Set (Equiv.Perm (Fin K))),
      (Measure.dirac τ).real s = if τ ∈ s then 1 else 0 := fun τ s ↦ by
    by_cases h : τ ∈ s <;>
      simp [Measure.real, Measure.dirac_apply' τ MeasurableSet.of_discrete, h]
  refine ⟨⟨inferInstance, σ₀, fun k l hkl ↦ ?_⟩,
    TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
      (by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num) _ _,
    σ₀, fun k l hkl ↦ ?_⟩
  · rw [hdir_real]; simp only [Set.mem_ofPred_eq]; split_ifs; norm_num
  have hnot : ¬ (σ₀.trans Fin.revPerm) k < (σ₀.trans Fin.revPerm) l := by
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]; exact hkl.not_gt
  have h1 : (Measure.dirac σ₀).real {σ | σ k < σ l} = 1 := by
    rw [hdir_real]; simp only [Set.mem_ofPred_eq]; split_ifs; rfl
  have h2 : (Measure.dirac (σ₀.trans Fin.revPerm)).real {σ | σ k < σ l} = 0 := by
    rw [hdir_real]; simp only [Set.mem_ofPred_eq]; split_ifs; rfl
  simp only [Measure.real, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  change (3 / 4 : ℝ) * (Measure.dirac σ₀).real {σ | σ k < σ l} +
    (1 / 4 : ℝ) * (Measure.dirac (σ₀.trans Fin.revPerm)).real {σ | σ k < σ l} > 1 / 2
  rw [h1, h2]; norm_num

/-- For `K ≥ 2`, `hardRankingLossRaw K` fails weak consistency on `condorcetMeasureFamily K`. -/
theorem hardRankingLossRaw_not_isMeasureConsistent_condorcet {K : ℕ} (hK : 2 ≤ K)
    [MeasurableSpace (Equiv.Perm (Fin K))] [DiscreteMeasurableSpace (Equiv.Perm (Fin K))] :
    ¬ Statistics.IsMeasureConsistent (condorcetMeasureFamily K) (condorcetRankSet K)
      (fun p ↦ hardRankingLossRaw K p.2 p.1) := by
  intro hc; have hdir := (dirac_mem_condorcetMeasureFamily K (1 : Equiv.Perm (Fin K))).1
  have h1_mem : (1 : Equiv.Perm (Fin K)) ∈ condorcetRankSet K (Measure.dirac 1) := fun k l hkl ↦ by
    simp only [Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,
      Set.mem_ofPred_eq, Pi.one_apply]; split_ifs; norm_num
  have hle := ((Statistics.isMeasureConsistent_iff.mp hc).2 (Measure.dirac 1) hdir
    ((1 : Equiv.Perm (Fin K)).trans Fin.revPerm)).2 1 h1_mem
  rw [integral_dirac, integral_dirac] at hle
  linarith [(hardRankingLossRaw_rev_lt_self hK (1 : Equiv.Perm (Fin K))).2.1]

/-- **Sharp repair**: `hardRankingLoss K` is strictly consistent for `condorcetRankSet K`. -/
theorem hardRankingLoss_isMeasureStrictlyConsistent_condorcet (K : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin K))] [DiscreteMeasurableSpace (Equiv.Perm (Fin K))] :
    Statistics.IsMeasureStrictlyConsistent (condorcetMeasureFamily K) (condorcetRankSet K)
      (fun p ↦ hardRankingLoss K p.2 p.1) := by
  refine Statistics.isMeasureStrictlyConsistent_iff.mpr ⟨.of_discrete, fun P hP σHat ↦ ?_⟩
  rcases hP with ⟨hP_prob, _⟩; refine ⟨MemLp.of_discrete.integrable le_rfl, fun σ₀ hσ₀ ↦ ?_⟩
  have hprob_sum : ∀ k l : Fin K, k ≠ l → P.real {σ | σ k < σ l} + P.real {σ | σ l < σ k} = 1 :=
    fun k l hne ↦ by
      have hdisj : Disjoint {σ : Equiv.Perm (Fin K) | σ k < σ l} {σ | σ l < σ k} :=
        Set.disjoint_left.mpr fun σ h1 h2 ↦
          ((Set.mem_ofPred_eq.mp h1).trans (Set.mem_ofPred_eq.mp h2)).false
      have hunion : {σ : Equiv.Perm (Fin K) | σ k < σ l} ∪ {σ | σ l < σ k} = Set.univ := by
        ext σ; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact lt_or_gt_of_ne fun h ↦ hne (σ.injective h)
      rw [← measureReal_union hdisj MeasurableSet.of_discrete, hunion, probReal_univ]
  have hpair_eval : ∀ τ : Equiv.Perm (Fin K), ∫ σ, hardRankingLoss K σ τ ∂P =
      ((K * (K - 1) : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ∑ l : Fin K,
        if τ l < τ k then P.real {σ | σ k < σ l} else 0 := fun τ ↦ by
    simp only [hardRankingLoss_def, integral_const_mul]
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (MemLp.of_discrete (μ := P)).integrable le_rfl]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun l _ ↦ (MemLp.of_discrete (μ := P)).integrable le_rfl]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; by_cases hτ : τ l < τ k
    · simp only [hτ, and_true, ↓reduceIte]
      have hset : (fun σ : Equiv.Perm (Fin K) ↦ if σ k < σ l then (1 : ℝ) else 0) =
          ({σ : Equiv.Perm (Fin K) | σ k < σ l}).indicator 1 := by ext σ; simp [Set.indicator_apply]
      rw [hset, integral_indicator MeasurableSet.of_discrete]
      change ∫ _ in {σ | σ k < σ l}, (1 : ℝ) ∂P = _; rw [setIntegral_const, smul_eq_mul, mul_one]
    · simp [hτ]
  have hdiff : ∫ σ, hardRankingLoss K σ σHat ∂P - ∫ σ, hardRankingLoss K σ σ₀ ∂P =
      ((K * (K - 1) : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ∑ l : Fin K,
        if σ₀ k < σ₀ l ∧ σHat l < σHat k then (2 * P.real {σ | σ k < σ l} - 1) else 0 := by
    rw [hpair_eval σHat, hpair_eval σ₀, ← mul_sub]; congr 1
    have hsplit :
        ∑ k : Fin K, ∑ l : Fin K, (if σHat l < σHat k then P.real {σ | σ k < σ l} else 0) -
          ∑ k : Fin K, ∑ l : Fin K, (if σ₀ l < σ₀ k then P.real {σ | σ k < σ l} else 0) =
        (∑ k : Fin K, ∑ l : Fin K,
            if σ₀ k < σ₀ l ∧ σHat l < σHat k then P.real {σ | σ k < σ l} else 0) -
          (∑ k : Fin K, ∑ l : Fin K,
            if σ₀ l < σ₀ k ∧ σHat k < σHat l then P.real {σ | σ k < σ l} else 0) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rcases eq_or_ne k l with rfl | hne
      · simp
      · rcases lt_or_gt_of_ne (fun h ↦ hne (σ₀.injective h)) with h0 | h0 <;>
          rcases lt_or_gt_of_ne (fun h ↦ hne (σHat.injective h)) with h1 | h1 <;>
          simp [h0, h1, h0.not_gt, h1.not_gt]
    have hswap : ∑ k : Fin K, ∑ l : Fin K,
            (if σ₀ l < σ₀ k ∧ σHat k < σHat l then P.real {σ | σ k < σ l} else 0) =
          ∑ k : Fin K, ∑ l : Fin K,
            (if σ₀ k < σ₀ l ∧ σHat l < σHat k then P.real {σ | σ l < σ k} else 0) :=
      Finset.sum_comm
    rw [hsplit, hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hkl : σ₀ k < σ₀ l ∧ σHat l < σHat k
    · have hne : k ≠ l := fun h ↦ by subst h; exact lt_irrefl _ hkl.1
      simp only [hkl, and_self, ↓reduceIte]; linarith [hprob_sum k l hne]
    · simp only [hkl, ↓reduceIte, sub_self]
  have hterm_nonneg : ∀ k l : Fin K,
      0 ≤ if σ₀ k < σ₀ l ∧ σHat l < σHat k then 2 * P.real {σ | σ k < σ l} - 1 else 0 :=
    fun k l ↦ by split_ifs with h <;> [linarith [hσ₀ k l h.1]; exact le_rfl]
  have hdiff_nn : 0 ≤ ∫ σ, hardRankingLoss K σ σHat ∂P - ∫ σ, hardRankingLoss K σ σ₀ ∂P := by
    rw [hdiff]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hterm_nonneg k l)
  refine ⟨by linarith, fun heq ↦ ?_⟩; by_cases hK : K ≤ 1
  · have hsub : σHat = σ₀ := by ext i; have := (σHat i).isLt; have := (σ₀ i).isLt; omega
    rw [hsub]; exact hσ₀
  · have hinv_pos : (0 : ℝ) < ((K * (K - 1) : ℕ) : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))
    have hdiff0 : ∫ σ, hardRankingLoss K σ σHat ∂P - ∫ σ, hardRankingLoss K σ σ₀ ∂P = 0 := by
      linarith
    rw [hdiff, mul_eq_zero] at hdiff0; rcases hdiff0 with hbad | hsum0
    · exact absurd hbad hinv_pos.ne'
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ hterm_nonneg k l).mp hsum0
      have hmono : StrictMono (σ₀.symm.trans σHat) := fun i j hij ↦ by
        let k := σ₀.symm i; let l := σ₀.symm j
        have hkl0 : σ₀ k < σ₀ l := by simpa [k, l] using hij
        have hlk := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
          hterm_nonneg k m).mp (hzero k (Finset.mem_univ k)) l (Finset.mem_univ l)
        have hnot_lt : ¬ σHat l < σHat k := fun hc ↦ by
          simp only [hkl0, hc, and_self, ↓reduceIte] at hlk; linarith [hσ₀ k l hkl0]
        exact lt_of_le_of_ne (not_lt.mp hnot_lt) fun h ↦
          hij.ne (by simpa [k, l] using congrArg σ₀ (σHat.injective h))
      have heq_perm : σHat = σ₀ := Equiv.ext fun k ↦ by
        simpa using congrFun (congrArg DFunLike.coe (perm_eq_one_of_strictMono hmono)) (σ₀ k)
      rw [heq_perm]; exact hσ₀

end HardRankingLoss

end Papers.arxiv_2405_09943
