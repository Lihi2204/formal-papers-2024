module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huayan Zhang, Ruibin Bai, Tie-Yan Liu, Jiawei Li, Bingchen Lin, and Jianfeng Ren,
"Pattern based learning and optimisation through pricing for bin packing problem",
arXiv:2409.04456, https://arxiv.org/abs/2409.04456.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical formulations, algorithms, and results formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.Distributions.Weibull.Basic

/-!
# Experimental Setup, Benchmark Distributions, and Computational Results

Formalization of Section 5 (Experimental results) of Zhang, Bai, Liu, Li, Lin, and Ren,
"Pattern based learning and optimisation through pricing for bin packing problem"
(`arXiv:2409.04456`), covering algorithm configurations, benchmark probability laws,
exact rational transcriptions and consistency checks for Tables 2--5, percentage reduction
bounds, and the statement discrepancy between the Section 5.4 prose and Table 4.

## Main declarations

* `Papers.«arxiv_2409_04456».CgppConfig`, `defaultCgppConfig`, `weibullCgppConfig`:
  CGPP and benchmark experiment configurations (Sections 5.1 and 5.5).
* `Papers.«arxiv_2409_04456».discreteUniformLaw`,
  `uniformItemLaw`, `uniformBiasedItemLaw`, `uniformSymmetricItemLaw`,
  `coarseUniformItemLaw`, `normalItemLaw`, `dualNormalLaw`, `binomialPSLaw`,
  `binomialPBLaw`, `poissonBenchmarkLaw`, `weibullBenchmarkLaw`:
  genuine `MeasureTheory.Measure` laws for all benchmark families and their
  `IsProbabilityMeasure` proofs and parameter lists.
* `Papers.«arxiv_2409_04456».CoreMethodGaps`, `PriorMethodGaps`, `LargeScaleMethodGaps`,
  `pctReduction`: gap-to-`L2` benchmark rows and percentage reduction ratio.
* `Papers.«arxiv_2409_04456».table2Row`, `table2ReportedAvg`,
  `table2_overall_average_rounding`, `table2_bold_winners`,
  `table2_uniform_gain_bounds`: Table 2 (`tab:bpp-scope`), 1-decimal mean check,
  winner verification, and `[17%, 62%]` Uniform gain check.
* `Papers.«arxiv_2409_04456».table3Row`, `table3_cgppL_optimal`, `table3_bold_ties`:
  Table 3 (`tab:bpp-priori`) prior-knowledge comparison.
* `Papers.«arxiv_2409_04456».burkeRow`, `periodicRow`, `table4Row`, `table4_bold_winners`:
  Table 4 (`tab:bpp-complex`) dual-normal and periodic distribution results.
* `Papers.«arxiv_2409_04456».table5Row`, `table5_bold_winners`, `table5_fpp_vs_patnp`:
  Table 5 (`tab:bpp-large-scale`) large-scale Weibull comparison.
* `Papers.«arxiv_2409_04456».erratum2_burke5_vs_bestfit`,
  `erratum2_burke6_vs_patternpack`, `erratum2_burke7_vs_patternpack`,
  `burke_reduction_vs_bestfit_bounds`, `burke_reduction_vs_patternpack_bounds`:
  counterexamples to the Section 5.4 upper reduction bounds (`50.1%` vs `BestFit`,
  `52.2%` vs `PatternPack`) and exact sharp bounds (see `README.md` Formalization Notes).

## Source correspondence

* Section 5 intro (`\label{sec:experiments}`) and Section 5.1 (`\label{sec:model-setup}`):
  `CgppConfig`, `defaultCgppConfig`, baseline hyperparameters.
* Section 5.2 (`\label{sec:exp-scope}`) and Table 2 (`\label{tab:bpp-scope}`):
  discrete and coarse uniform laws, `normalItemLaw`, `table2Row`, `table2ReportedAvg`,
  `table2_overall_average_rounding`, `table2_bold_winners`, `table2_uniform_gain_bounds`.
* Section 5.3 (`\label{sec:experiment-learning-cost}`) and Table 3 (`\label{tab:bpp-priori}`):
  `table3Row`, `table3_cgppL_optimal`.
* Section 5.4 (`\label{sec:exp-complex}`) and Table 4 (`\label{tab:bpp-complex}`):
  `dualNormalLaw`, `binomialPSLaw`, `binomialPBLaw`, `poissonBenchmarkLaw`,
  `burkeRow`, `periodicRow`, `table4_bold_winners`.
* Section 5.5 (`\label{sec:experiments-large-scale}`) and Table 5 (`\label{tab:bpp-large-scale}`):
  `weibullCgppConfig`, `weibullBenchmarkLaw`, `table5Row`, `table5_bold_winners`,
  `table5_fpp_vs_patnp`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.«arxiv_2409_04456»

/-! ### Experimental configurations (Sections 5, 5.1, 5.5) -/

/-- Parameter configuration for `CGPP` and the benchmark instances in an experimental suite. -/
@[ext]
structure CgppConfig where
  /-- Bin capacity `B`. -/
  binCapacity : ℕ
  /-- Number of independent test instances per dataset. -/
  numInstances : ℕ
  /-- Number of items per instance. -/
  numItems : ℕ
  /-- Section length `L` at which distribution checks and replanning occur. -/
  sectionLength : ℕ
  /-- Sliding memory window length `k` used to estimate the live item distribution. -/
  memoryLength : ℕ
  /-- Kullback--Leibler divergence threshold `θ_kl`. -/
  klThreshold : ℚ
  /-- Underestimation tolerance threshold `θ_u`. -/
  underestTol : ℕ
  /-- Overestimation risk-ratio threshold `θ_o`. -/
  overestTol : ℚ
  deriving DecidableEq, Repr

/-- Default `CGPP` and benchmark configuration from Sections 5 and 5.1. -/
def defaultCgppConfig : CgppConfig where
  binCapacity := 100
  numInstances := 20
  numItems := 20000
  sectionLength := 1000
  memoryLength := 250
  klThreshold := 1 / 10
  underestTol := 5
  overestTol := 4 / 5

/-- Large-scale Weibull `CGPP` and benchmark configuration from Section 5.5. -/
def weibullCgppConfig : CgppConfig where
  binCapacity := 100
  numInstances := 5
  numItems := 10 ^ 5
  sectionLength := 4000
  memoryLength := 1000
  klThreshold := 1 / 10
  underestTol := 20
  overestTol := 3 / 2

/-- Competitive ratio reported for `BestFit` (`1.7`, Sections 2.2 and 5). -/
def bestFitCompetitiveRatio : ℚ := 17 / 10

/-- Hybrid mixing ratio `λ_PP = 0.5` used for `ProfilePack` (Section 5.1). -/
def profpHybridRatio : ℚ := 1 / 2

/-- Default sliding memory window length `k_PrP = k_PaP = 500` for `ProfilePack` and
`PatternPack` (Section 5.1). -/
def baselineMemoryWindow : ℕ := 500

/-- Large-scale Weibull memory window length `1000` for `ProfilePack`, `PatternPack`,
and `FPP` (Section 5.5). -/
def weibullBaselineMemoryWindow : ℕ := 1000

/-- Number of hidden nodes in each layer of the `ORL` PPO policy network (Section 5.1). -/
def orlHiddenLayerWidth : ℕ := 256

/-- Number of training epochs for `ORL` (Section 5.1). -/
def orlTrainingEpochs : ℕ := 500

/-- Bin capacity `B = 9` used in datasets `BW1-9`, `LW1-9`, and `PP1-9` (Section 5.3). -/
def smallBinCapacity : ℕ := 9

/-- Number of items per instance in the `Burke 4--11` datasets (Section 5.4). -/
def burkeNumItems : ℕ := 5000

/-- Section size `2000` for the periodic Binomial and Poisson experiments (Section 5.4). -/
def periodicSectionLength : ℕ := 2000

/-- Total number of sections `10` in the periodic Binomial and Poisson experiments (Section 5.4). -/
def periodicSectionCount : ℕ := 10

/-- Consistency properties of `defaultCgppConfig`, `weibullCgppConfig`, and periodic sections. -/
theorem cgppConfig_properties :
    defaultCgppConfig.binCapacity = 100 ∧
    defaultCgppConfig.sectionLength = 1000 ∧
    defaultCgppConfig.memoryLength = 250 ∧
    defaultCgppConfig.memoryLength ≤ defaultCgppConfig.sectionLength ∧
    defaultCgppConfig.klThreshold = 1 / 10 ∧
    defaultCgppConfig.underestTol = 5 ∧
    defaultCgppConfig.overestTol = 4 / 5 ∧
    weibullCgppConfig.sectionLength = 4000 ∧
    weibullCgppConfig.memoryLength = 1000 ∧
    weibullCgppConfig.memoryLength ≤ weibullCgppConfig.sectionLength ∧
    weibullCgppConfig.underestTol = 20 ∧
    weibullCgppConfig.overestTol = 3 / 2 ∧
    weibullCgppConfig.numItems = 10 ^ 5 ∧
    periodicSectionCount * periodicSectionLength = defaultCgppConfig.numItems ∧
    25 * weibullCgppConfig.sectionLength = weibullCgppConfig.numItems := by
  norm_num [defaultCgppConfig, weibullCgppConfig, periodicSectionCount, periodicSectionLength]

/-! ### Benchmark probability laws (Sections 5.2, 5.4, 5.5) -/

/-- Discrete uniform measure on the integer half-open interval `{a, ..., b - 1}`. -/
noncomputable def discreteUniformLaw (a b : ℕ) : Measure ℕ :=
  Measure.uniformOfFinset (Finset.Ico a b)

theorem discreteUniformLaw_def (a b : ℕ) :
    discreteUniformLaw a b = Measure.uniformOfFinset (Finset.Ico a b) :=
  rfl

theorem discreteUniformLaw_apply (a b : ℕ) (s : Set ℕ) [DecidablePred (· ∈ s)] :
    discreteUniformLaw a b s =
      (((Finset.Ico a b).filter (· ∈ s)).card : ℝ≥0∞) / (Finset.Ico a b).card := by
  classical
  rw [discreteUniformLaw_def]
  convert Measure.uniformOfFinset_apply s

@[simp, grind =]
theorem discreteUniformLaw_apply_singleton (a b x : ℕ) :
    discreteUniformLaw a b {x} =
      if x ∈ Finset.Ico a b then ((Finset.Ico a b).card : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [discreteUniformLaw_def, Measure.uniformOfFinset_apply_singleton]
  split_ifs <;> rfl

/-- Total mass of `discreteUniformLaw a b` on `Set.univ`. -/
@[simp, grind =]
theorem discreteUniformLaw_univ (a b : ℕ) :
    discreteUniformLaw a b Set.univ = if a < b then 1 else 0 := by
  rw [discreteUniformLaw_apply]
  by_cases hab : a < b
  · have hne : ((Finset.Ico a b).card : ℝ≥0∞) ≠ 0 := by
      rw [Nat.card_Ico]
      exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hab)
    simp only [Set.mem_univ, Finset.filter_true, hab, ↓reduceIte]
    exact ENNReal.div_self hne (ENNReal.natCast_ne_top _)
  · have hle : b ≤ a := Nat.le_of_not_lt hab
    simp [hab, Finset.Ico_eq_empty_of_le hle]

/-- `discreteUniformLaw a b` is a probability measure whenever `a < b`. -/
theorem isProbabilityMeasure_discreteUniformLaw {a b : ℕ} (hab : a < b) :
    IsProbabilityMeasure (discreteUniformLaw a b) :=
  ⟨by simp [hab]⟩

/-- `discreteUniformLaw a b` is a probability measure if and only if `a < b`. -/
@[simp]
theorem isProbabilityMeasure_discreteUniformLaw_iff {a b : ℕ} :
    IsProbabilityMeasure (discreteUniformLaw a b) ↔ a < b := by
  constructor
  · intro hp
    have huniv : discreteUniformLaw a b Set.univ = 1 :=
      @IsProbabilityMeasure.measure_univ _ _ _ hp
    rw [discreteUniformLaw_univ] at huniv
    by_contra h
    simp [h] at huniv
  · exact isProbabilityMeasure_discreteUniformLaw

/-- Standard item-size support `[1, 100)` for `Uniform` (Section 5). -/
def uniformSupport : Finset ℕ := Finset.Ico 1 100

/-- Biased item-size support `[10, 60)` for `Uniform-B` and `Normal-B` (Section 5.2). -/
def uniformBiasedSupport : Finset ℕ := Finset.Ico 10 60

/-- Symmetric item-size support `[25, 75)` for `Uniform-S` and `Normal-S` (Section 5.2). -/
def uniformSymmetricSupport : Finset ℕ := Finset.Ico 25 75

/-- Coarse item-size support `{10, 20, ..., 90}` for `Uniform-C` and `Normal-C` (Section 5.2). -/
def coarseUniformSupport : Finset ℕ := (Finset.Icc 1 9).image (10 * ·)

/-- Explicit enumeration and range properties of the Section 5.2 item supports. -/
theorem benchmarkSupports_properties :
    uniformSupport.card = 99 ∧
    uniformBiasedSupport.card = 50 ∧
    uniformSymmetricSupport.card = 50 ∧
    coarseUniformSupport.card = 9 ∧
    coarseUniformSupport = {10, 20, 30, 40, 50, 60, 70, 80, 90} ∧
    (∀ x ∈ uniformSupport, 1 ≤ x ∧ x < 100) ∧
    (∀ x ∈ uniformBiasedSupport, 10 ≤ x ∧ x < 60) ∧
    (∀ x ∈ uniformSymmetricSupport, 25 ≤ x ∧ x < 75) ∧
    (∀ x ∈ coarseUniformSupport, 1 ≤ x ∧ x < 100 ∧ 10 ∣ x) := by
  decide

/-- Discrete uniform item-size law on `[1, 100)` (`Uniform`, Section 5.2). -/
noncomputable def uniformItemLaw : Measure ℕ := discreteUniformLaw 1 100

/-- Discrete uniform item-size law on `[10, 60)` (`Uniform-B`, Section 5.2). -/
noncomputable def uniformBiasedItemLaw : Measure ℕ := discreteUniformLaw 10 60

/-- Discrete uniform item-size law on `[25, 75)` (`Uniform-S`, Section 5.2). -/
noncomputable def uniformSymmetricItemLaw : Measure ℕ := discreteUniformLaw 25 75

/-- Discrete uniform item-size law on `{10, 20, ..., 90}` (`Uniform-C`, Section 5.2). -/
noncomputable def coarseUniformItemLaw : Measure ℕ :=
  Measure.uniformOfFinset coarseUniformSupport

theorem coarseUniformItemLaw_def :
    coarseUniformItemLaw = Measure.uniformOfFinset coarseUniformSupport :=
  rfl

@[simp, grind =]
theorem coarseUniformItemLaw_apply_singleton (x : ℕ) :
    coarseUniformItemLaw {x} =
      if x ∈ coarseUniformSupport then (9 : ℝ≥0∞)⁻¹ else 0 := by
  classical
  have hcard : coarseUniformSupport.card = 9 := by decide
  simp [coarseUniformItemLaw_def, Measure.uniformOfFinset_apply_singleton, hcard]

/-- The standard `Uniform` item law on `[1, 100)` is a probability measure. -/
instance : IsProbabilityMeasure uniformItemLaw :=
  isProbabilityMeasure_discreteUniformLaw (by decide)

/-- The biased `Uniform-B` item law on `[10, 60)` is a probability measure. -/
instance : IsProbabilityMeasure uniformBiasedItemLaw :=
  isProbabilityMeasure_discreteUniformLaw (by decide)

/-- The symmetric `Uniform-S` item law on `[25, 75)` is a probability measure. -/
instance : IsProbabilityMeasure uniformSymmetricItemLaw :=
  isProbabilityMeasure_discreteUniformLaw (by decide)

/-- The coarse `Uniform-C` item law on `{10, 20, ..., 90}` is a probability measure. -/
instance : IsProbabilityMeasure coarseUniformItemLaw := by
  classical
  refine ⟨?_⟩
  rw [coarseUniformItemLaw_def, Measure.uniformOfFinset_apply]
  have hcard : coarseUniformSupport.card = 9 := by decide
  simp [hcard, ENNReal.div_self]

/-- Gaussian item-size law on `ℝ` with mean `μ` and variance `v` (Section 5.2). -/
noncomputable def normalItemLaw (μ : ℝ) (v : ℝ≥0) : Measure ℝ :=
  ProbabilityTheory.gaussianReal μ v

theorem normalItemLaw_def (μ : ℝ) (v : ℝ≥0) :
    normalItemLaw μ v = ProbabilityTheory.gaussianReal μ v :=
  rfl

/-- Every Gaussian item-size law `normalItemLaw μ v` is a probability measure. -/
instance (μ : ℝ) (v : ℝ≥0) : IsProbabilityMeasure (normalItemLaw μ v) := by
  rw [normalItemLaw_def]
  infer_instance

/-- Mean `μ = 35` specified for `Normal-B` in `[10, 60)` (Section 5.2). -/
def normalBiasedMean : ℝ := 35

/-- The `Normal-B` mean `35` lies in the biased range `[10, 60)`. -/
theorem normalBiasedMean_mem_range :
    (10 : ℝ) ≤ normalBiasedMean ∧ normalBiasedMean < 60 := by
  norm_num [normalBiasedMean]

/-- Dual-normal mixture law `w • N(μ₁, v₁) + (1 - w) • N(μ₂, v₂)` modeling the
`Burke 4--11` dual-normal benchmark family (Section 5.4). -/
noncomputable def dualNormalLaw (w : ℝ≥0) (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) : Measure ℝ :=
  w • ProbabilityTheory.gaussianReal μ₁ v₁ + (1 - w) • ProbabilityTheory.gaussianReal μ₂ v₂

theorem dualNormalLaw_def (w : ℝ≥0) (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    dualNormalLaw w μ₁ μ₂ v₁ v₂ =
      w • ProbabilityTheory.gaussianReal μ₁ v₁ +
        (1 - w) • ProbabilityTheory.gaussianReal μ₂ v₂ :=
  rfl

@[simp, grind =]
theorem dualNormalLaw_apply (w : ℝ≥0) (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) (s : Set ℝ) :
    dualNormalLaw w μ₁ μ₂ v₁ v₂ s =
      (w : ℝ≥0∞) * ProbabilityTheory.gaussianReal μ₁ v₁ s +
        ((1 - w : ℝ≥0) : ℝ≥0∞) * ProbabilityTheory.gaussianReal μ₂ v₂ s := by
  simp [dualNormalLaw_def]

/-- Total mass of `dualNormalLaw w μ₁ μ₂ v₁ v₂` on `Set.univ`. -/
theorem dualNormalLaw_univ (w : ℝ≥0) (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    dualNormalLaw w μ₁ μ₂ v₁ v₂ Set.univ = ((w + (1 - w) : ℝ≥0) : ℝ≥0∞) := by
  rw [dualNormalLaw_apply, measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.coe_add]

/-- A dual-normal mixture with weight `w ≤ 1` is a probability measure. -/
theorem isProbabilityMeasure_dualNormalLaw {w : ℝ≥0} (hw : w ≤ 1)
    (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    IsProbabilityMeasure (dualNormalLaw w μ₁ μ₂ v₁ v₂) := by
  refine ⟨?_⟩
  rw [dualNormalLaw_univ, add_tsub_cancel_of_le hw, ENNReal.coe_one]

/-- `dualNormalLaw w μ₁ μ₂ v₁ v₂` is a probability measure if and only if `w ≤ 1`. -/
@[simp]
theorem isProbabilityMeasure_dualNormalLaw_iff {w : ℝ≥0}
    (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    IsProbabilityMeasure (dualNormalLaw w μ₁ μ₂ v₁ v₂) ↔ w ≤ 1 := by
  constructor
  · intro hp
    have huniv : dualNormalLaw w μ₁ μ₂ v₁ v₂ Set.univ = 1 :=
      @IsProbabilityMeasure.measure_univ _ _ _ hp
    rw [dualNormalLaw_univ, ← ENNReal.coe_one, ENNReal.coe_inj] at huniv
    by_contra hw
    have hlt : 1 < w := lt_of_not_ge hw
    have hsub : 1 - w = 0 := tsub_eq_zero_of_le hlt.le
    rw [hsub, add_zero] at huniv
    exact hlt.ne' huniv
  · intro hw
    exact isProbabilityMeasure_dualNormalLaw hw μ₁ μ₂ v₁ v₂

/-- Exact success probability list `{0.2, 0.35, 0.5, 0.65, 0.7}` for `Binomial-PS`
(Section 5.4). -/
def binomialPSProbRats : List ℚ := [1 / 5, 7 / 20, 1 / 2, 13 / 20, 7 / 10]

/-- Exact success probability list `{0.2, 0.3, 0.4, 0.5, 0.6}` for `Binomial-PB`
(Section 5.4). -/
def binomialPBProbRats : List ℚ := [1 / 5, 3 / 10, 2 / 5, 1 / 2, 3 / 5]

/-- Exact rate list `{5, 15, 25, 35, 45}` for the periodic `Poisson` benchmark
(Section 5.4). -/
def poissonRateNats : List ℕ := [5, 15, 25, 35, 45]

/-- Exact shape parameter list `{0.5, 1.0, 1.5, 2.0, 5.0}` for the `Weibull` benchmarks
(Section 5.5). -/
def weibullShapeRats : List ℚ := [1 / 2, 1, 3 / 2, 2, 5]

/-- Helper embedding a rational number in `[0, 1]` into `unitInterval`. -/
def unitValOfRat (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : unitInterval :=
  ⟨(q : ℝ), Rat.cast_nonneg.mpr hq0, by exact_mod_cast hq1⟩

@[simp, grind =]
theorem coe_unitValOfRat (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ((unitValOfRat q hq0 hq1 : unitInterval) : ℝ) = (q : ℝ) :=
  rfl

/-- Success probability parameter `p ∈ {0.2, 0.35, 0.5, 0.65, 0.7}` indexed by `Fin 5`
for `Binomial-PS`. -/
def binomialPSParam : Fin 5 → unitInterval
  | 0 => unitValOfRat (1 / 5) (by norm_num) (by norm_num)
  | 1 => unitValOfRat (7 / 20) (by norm_num) (by norm_num)
  | 2 => unitValOfRat (1 / 2) (by norm_num) (by norm_num)
  | 3 => unitValOfRat (13 / 20) (by norm_num) (by norm_num)
  | 4 => unitValOfRat (7 / 10) (by norm_num) (by norm_num)

/-- Success probability parameter `p ∈ {0.2, 0.3, 0.4, 0.5, 0.6}` indexed by `Fin 5`
for `Binomial-PB`. -/
def binomialPBParam : Fin 5 → unitInterval
  | 0 => unitValOfRat (1 / 5) (by norm_num) (by norm_num)
  | 1 => unitValOfRat (3 / 10) (by norm_num) (by norm_num)
  | 2 => unitValOfRat (2 / 5) (by norm_num) (by norm_num)
  | 3 => unitValOfRat (1 / 2) (by norm_num) (by norm_num)
  | 4 => unitValOfRat (3 / 5) (by norm_num) (by norm_num)

/-- Poisson rate parameter `λ ∈ {5, 15, 25, 35, 45}` indexed by `Fin 5`. -/
def poissonRateParam : Fin 5 → ℝ≥0
  | 0 => 5
  | 1 => 15
  | 2 => 25
  | 3 => 35
  | 4 => 45

/-- Weibull shape parameter `sh ∈ {0.5, 1.0, 1.5, 2.0, 5.0}` indexed by `Fin 5`. -/
def weibullShapeParam : Fin 5 → ℝ
  | 0 => (1 / 2 : ℚ)
  | 1 => (1 : ℚ)
  | 2 => (3 / 2 : ℚ)
  | 3 => (2 : ℚ)
  | 4 => (5 : ℚ)

/-- Verification that the indexed parameter vectors realize the exact parameter lists from
Sections 5.4 and 5.5. -/
theorem benchmarkParameterLists_exact :
    List.ofFn (fun i : Fin 5 ↦ ((binomialPSParam i : unitInterval) : ℝ)) =
      binomialPSProbRats.map (Rat.cast : ℚ → ℝ) ∧
    List.ofFn (fun i : Fin 5 ↦ ((binomialPBParam i : unitInterval) : ℝ)) =
      binomialPBProbRats.map (Rat.cast : ℚ → ℝ) ∧
    List.ofFn poissonRateParam = poissonRateNats.map (Nat.cast : ℕ → ℝ≥0) ∧
    List.ofFn weibullShapeParam = weibullShapeRats.map (Rat.cast : ℚ → ℝ) ∧
    (∀ i : Fin 5, 0 < weibullShapeParam i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [List.ofFn_succ, binomialPSParam, binomialPSProbRats]
  · simp [List.ofFn_succ, binomialPBParam, binomialPBProbRats]
  · simp [List.ofFn_succ, poissonRateParam, poissonRateNats]
  · simp [List.ofFn_succ, weibullShapeParam, weibullShapeRats]
  · intro i
    fin_cases i <;> norm_num [weibullShapeParam]

/-- Binomial benchmark law for `Binomial-PS` (Section 5.4). -/
noncomputable def binomialPSLaw (n : ℕ) (i : Fin 5) : Measure ℕ :=
  ProbabilityTheory.binomial n (binomialPSParam i)

theorem binomialPSLaw_def (n : ℕ) (i : Fin 5) :
    binomialPSLaw n i = ProbabilityTheory.binomial n (binomialPSParam i) :=
  rfl

/-- Binomial benchmark law for `Binomial-PB` (Section 5.4). -/
noncomputable def binomialPBLaw (n : ℕ) (i : Fin 5) : Measure ℕ :=
  ProbabilityTheory.binomial n (binomialPBParam i)

theorem binomialPBLaw_def (n : ℕ) (i : Fin 5) :
    binomialPBLaw n i = ProbabilityTheory.binomial n (binomialPBParam i) :=
  rfl

/-- Poisson benchmark law for `Poisson` (Section 5.4). -/
noncomputable def poissonBenchmarkLaw (i : Fin 5) : Measure ℕ :=
  ProbabilityTheory.poissonMeasure (poissonRateParam i)

theorem poissonBenchmarkLaw_def (i : Fin 5) :
    poissonBenchmarkLaw i = ProbabilityTheory.poissonMeasure (poissonRateParam i) :=
  rfl

/-- Weibull benchmark law with scale `lam` and Section 5.5 shape `sh ∈ {0.5, 1.0, 1.5, 2.0, 5.0}`.
Note that no scale value appears in the compiled text of Section 5.5, so `lam` is kept explicit. -/
noncomputable def weibullBenchmarkLaw (lam : ℝ) (i : Fin 5) : Measure ℝ :=
  TauCeti.Probability.weibullMeasure (weibullShapeParam i) lam

theorem weibullBenchmarkLaw_def (lam : ℝ) (i : Fin 5) :
    weibullBenchmarkLaw lam i = TauCeti.Probability.weibullMeasure (weibullShapeParam i) lam :=
  rfl

/-- Every `Binomial-PS` component law is a probability measure. -/
instance (n : ℕ) (i : Fin 5) : IsProbabilityMeasure (binomialPSLaw n i) := by
  rw [binomialPSLaw_def]
  infer_instance

/-- Every `Binomial-PB` component law is a probability measure. -/
instance (n : ℕ) (i : Fin 5) : IsProbabilityMeasure (binomialPBLaw n i) := by
  rw [binomialPBLaw_def]
  infer_instance

/-- Every `Poisson` component law is a probability measure. -/
instance (i : Fin 5) : IsProbabilityMeasure (poissonBenchmarkLaw i) := by
  rw [poissonBenchmarkLaw_def]
  infer_instance

/-- `weibullBenchmarkLaw lam i` is a probability measure whenever `0 < lam`. -/
theorem isProbabilityMeasure_weibullBenchmarkLaw {lam : ℝ} (hlam : 0 < lam) (i : Fin 5) :
    IsProbabilityMeasure (weibullBenchmarkLaw lam i) := by
  rw [weibullBenchmarkLaw_def]
  have hsh : 0 < weibullShapeParam i := benchmarkParameterLists_exact.2.2.2.2 i
  exact TauCeti.Probability.isProbabilityMeasure_weibullMeasure hsh hlam

@[simp]
theorem isProbabilityMeasure_weibullBenchmarkLaw_iff {lam : ℝ} (i : Fin 5) :
    IsProbabilityMeasure (weibullBenchmarkLaw lam i) ↔ 0 < lam := by
  rw [weibullBenchmarkLaw_def, TauCeti.Probability.isProbabilityMeasure_weibullMeasure_iff]
  have hsh : 0 < weibullShapeParam i := benchmarkParameterLists_exact.2.2.2.2 i
  simp [hsh]

/-- Periodic phase index cycling through the five parameter settings every `sectionLen` items
(Sections 5.4 and 5.5). -/
def periodicPhase (sectionLen itemIdx : ℕ) : Fin 5 :=
  ⟨(itemIdx / sectionLen) % 5, Nat.mod_lt _ (by decide)⟩

/-- Shifting the item index by `5 * sectionLen` repeats the same parameter phase. -/
theorem periodicPhase_period (sectionLen itemIdx : ℕ) :
    periodicPhase sectionLen (itemIdx + 5 * sectionLen) = periodicPhase sectionLen itemIdx := by
  by_cases hs : sectionLen = 0
  · subst hs; simp [periodicPhase]
  · have hpos : 0 < sectionLen := Nat.pos_of_ne_zero hs
    ext
    simp only [periodicPhase]
    rw [Nat.add_mul_div_right _ _ hpos, Nat.add_mod_right]

/-- Periodic `Binomial-PS` item law at index `itemIdx` with section length `2000`. -/
noncomputable def binomialPSSectionLaw (n itemIdx : ℕ) : Measure ℕ :=
  binomialPSLaw n (periodicPhase periodicSectionLength itemIdx)

/-- Periodic `Binomial-PB` item law at index `itemIdx` with section length `2000`. -/
noncomputable def binomialPBSectionLaw (n itemIdx : ℕ) : Measure ℕ :=
  binomialPBLaw n (periodicPhase periodicSectionLength itemIdx)

/-- Periodic `Poisson` item law at index `itemIdx` with section length `2000`. -/
noncomputable def poissonSectionLaw (itemIdx : ℕ) : Measure ℕ :=
  poissonBenchmarkLaw (periodicPhase periodicSectionLength itemIdx)

/-- Periodic `Weibull` item law at index `itemIdx` with section length `4000` and scale `lam`. -/
noncomputable def weibullSectionLaw (lam : ℝ) (itemIdx : ℕ) : Measure ℝ :=
  weibullBenchmarkLaw lam (periodicPhase weibullCgppConfig.sectionLength itemIdx)

/-- Every `Binomial-PS` section law is a probability measure. -/
instance (n itemIdx : ℕ) : IsProbabilityMeasure (binomialPSSectionLaw n itemIdx) := by
  dsimp [binomialPSSectionLaw]
  infer_instance

/-- Every `Binomial-PB` section law is a probability measure. -/
instance (n itemIdx : ℕ) : IsProbabilityMeasure (binomialPBSectionLaw n itemIdx) := by
  dsimp [binomialPBSectionLaw]
  infer_instance

/-- Every `Poisson` section law is a probability measure. -/
instance (itemIdx : ℕ) : IsProbabilityMeasure (poissonSectionLaw itemIdx) := by
  dsimp [poissonSectionLaw]
  infer_instance

/-- Every `Weibull` section law with positive scale `lam` is a probability measure. -/
theorem isProbabilityMeasure_weibullSectionLaw {lam : ℝ} (hlam : 0 < lam) (itemIdx : ℕ) :
    IsProbabilityMeasure (weibullSectionLaw lam itemIdx) :=
  isProbabilityMeasure_weibullBenchmarkLaw hlam _

/-! ### Benchmark gap structures and percentage reduction (Tables 2--5) -/

/-- Average objective gaps to the `L2` lower bound across the five core methods. -/
@[ext]
structure CoreMethodGaps where
  /-- Average bin gap to `L2` for `BestFit`. -/
  bestFit : ℚ
  /-- Average bin gap to `L2` for `ORL`. -/
  orl : ℚ
  /-- Average bin gap to `L2` for `ProfilePack` (`ProfP`). -/
  profp : ℚ
  /-- Average bin gap to `L2` for `PatternPack` (`PatnP`). -/
  patnp : ℚ
  /-- Average bin gap to `L2` for `CGPP`. -/
  cgpp : ℚ
  deriving DecidableEq, Repr

/-- Smallest gap among the four baseline competitors (`BestFit`, `ORL`, `ProfP`, `PatnP`). -/
def CoreMethodGaps.competitorMin (g : CoreMethodGaps) : ℚ :=
  min g.bestFit (min g.orl (min g.profp g.patnp))

theorem CoreMethodGaps.competitorMin_def (g : CoreMethodGaps) :
    g.competitorMin = min g.bestFit (min g.orl (min g.profp g.patnp)) :=
  rfl

/-- `CGPP` achieves a strictly smaller gap than all four baseline competitors. -/
def CoreMethodGaps.cgppStrictlyBest (g : CoreMethodGaps) : Prop :=
  g.cgpp < g.bestFit ∧ g.cgpp < g.orl ∧ g.cgpp < g.profp ∧ g.cgpp < g.patnp

@[simp, grind =]
theorem CoreMethodGaps.cgppStrictlyBest_iff (g : CoreMethodGaps) :
    g.cgppStrictlyBest ↔ g.cgpp < g.competitorMin := by
  simp only [cgppStrictlyBest, competitorMin, lt_min_iff]

/-- `BestFit` achieves a strictly smaller gap than `ORL`, `ProfP`, `PatnP`, and `CGPP`. -/
def CoreMethodGaps.bestFitStrictlyBest (g : CoreMethodGaps) : Prop :=
  g.bestFit < g.orl ∧ g.bestFit < g.profp ∧ g.bestFit < g.patnp ∧ g.bestFit < g.cgpp

/-- Average objective gaps to the `L2` lower bound including prior-knowledge `CGPP-L`
(Table 3). -/
@[ext]
structure PriorMethodGaps extends CoreMethodGaps where
  /-- Average bin gap to `L2` for `CGPP-L` (with exact prior distribution). -/
  cgppL : ℚ
  deriving DecidableEq, Repr

/-- `CGPP-L` attains the minimum gap among all six methods in Table 3. -/
def PriorMethodGaps.cgppLIsMin (g : PriorMethodGaps) : Prop :=
  g.cgppL ≤ g.bestFit ∧ g.cgppL ≤ g.orl ∧ g.cgppL ≤ g.profp ∧
    g.cgppL ≤ g.patnp ∧ g.cgppL ≤ g.cgpp

/-- Average objective gaps to the `L2` lower bound including `FPP` (Table 5). -/
@[ext]
structure LargeScaleMethodGaps extends CoreMethodGaps where
  /-- Average bin gap to `L2` for `FPP`. -/
  fpp : ℚ
  deriving DecidableEq, Repr

/-- `CGPP` achieves a strictly smaller gap than all five competitors including `FPP`. -/
def LargeScaleMethodGaps.cgppStrictlyBest (g : LargeScaleMethodGaps) : Prop :=
  g.cgpp < g.bestFit ∧ g.cgpp < g.orl ∧ g.cgpp < g.profp ∧
    g.cgpp < g.patnp ∧ g.cgpp < g.fpp

/-- Percentage reduction `(base - val) / base` from a baseline gap `base` to `val`.
The division is mathematically meaningful under the positivity guard `0 < base`. -/
def pctReduction (base val : ℚ) : ℚ :=
  (base - val) / base

theorem pctReduction_def (base val : ℚ) :
    pctReduction base val = (base - val) / base :=
  rfl

/-- Nonnegativity of percentage reduction when `0 < base` and `val ≤ base`. -/
theorem pctReduction_nonneg {base val : ℚ} (hbase : 0 < base) (hle : val ≤ base) :
    0 ≤ pctReduction base val :=
  div_nonneg (sub_nonneg.mpr hle) hbase.le

/-- Strict positivity of percentage reduction when `0 < base` and `val < base`. -/
theorem pctReduction_pos {base val : ℚ} (hbase : 0 < base) (hlt : val < base) :
    0 < pctReduction base val :=
  div_pos (sub_pos.mpr hlt) hbase

/-- Upper bound `pctReduction base val ≤ 1` when `0 < base` and `0 ≤ val`. -/
theorem pctReduction_le_one {base val : ℚ} (hbase : 0 < base) (hval : 0 ≤ val) :
    pctReduction base val ≤ 1 :=
  (div_le_one hbase).mpr (sub_le_self base hval)

/-! ### Table 2: Uniform and Normal distributions (`tab:bpp-scope`, Section 5.2) -/

/-- Exact rational entries for rows 1--8 of Table 2 (`tab:bpp-scope`, lines 755--763):
1. `Uniform`, 2. `Uniform-B`, 3. `Uniform-S`, 4. `Uniform-C`,
5. `Normal`, 6. `Normal-B`, 7. `Normal-S`, 8. `Normal-C`. -/
def table2Row : Fin 8 → CoreMethodGaps
  | 0 => ⟨34360 / 100, 70035 / 100, 37940 / 100, 34310 / 100, 27175 / 100⟩
  | 1 => ⟨19980 / 100, 33960 / 100, 54635 / 100, 24905 / 100, 7660 / 100⟩
  | 2 => ⟨10055 / 100, 25255 / 100, 32345 / 100, 15985 / 100, 7960 / 100⟩
  | 3 => ⟨4815 / 100, 118690 / 100, 101050 / 100, 56235 / 100, 3985 / 100⟩
  | 4 => ⟨49090 / 100, 159150 / 100, 172245 / 100, 231940 / 100, 50755 / 100⟩
  | 5 => ⟨101265 / 100, 120295 / 100, 116585 / 100, 101265 / 100, 95470 / 100⟩
  | 6 => ⟨7730 / 100, 128055 / 100, 120560 / 100, 173860 / 100, 16720 / 100⟩
  | 7 => ⟨49095 / 100, 49410 / 100, 229040 / 100, 49400 / 100, 48965 / 100⟩

/-- Reported `Overall average` row of Table 2 (`tab:bpp-scope`, line 769). -/
def table2ReportedAvg : CoreMethodGaps :=
  ⟨3455 / 10, 8811 / 10, 10805 / 10, 8599 / 10, 3234 / 10⟩

/-- Arithmetic mean over the 8 benchmark rows of Table 2 for a given column projection. -/
def table2Mean (col : CoreMethodGaps → ℚ) : ℚ :=
  (∑ i : Fin 8, col (table2Row i)) / 8

/-- For every method in Table 2, the reported `Overall average` equals the 1-decimal-rounded
arithmetic mean of the 8 dataset rows (`|mean - reported| ≤ 1 / 20`). -/
theorem table2_overall_average_rounding :
    |table2Mean (·.bestFit) - table2ReportedAvg.bestFit| ≤ 1 / 20 ∧
    |table2Mean (·.orl) - table2ReportedAvg.orl| ≤ 1 / 20 ∧
    |table2Mean (·.profp) - table2ReportedAvg.profp| ≤ 1 / 20 ∧
    |table2Mean (·.patnp) - table2ReportedAvg.patnp| ≤ 1 / 20 ∧
    |table2Mean (·.cgpp) - table2ReportedAvg.cgpp| ≤ 1 / 20 := by
  norm_num [table2Mean, Fin.sum_univ_eight, table2Row, table2ReportedAvg]

/-- Bold winner verification in Table 2: `CGPP` is strictly smallest on rows 1--4, 6, 8 and
`Overall average`, while `BestFit` is strictly smallest on rows 5 (`Normal`) and 7
(`Normal-S`), with `CGPP` strictly second-best on those two rows. -/
theorem table2_bold_winners :
    (table2Row 0).cgppStrictlyBest ∧
    (table2Row 1).cgppStrictlyBest ∧
    (table2Row 2).cgppStrictlyBest ∧
    (table2Row 3).cgppStrictlyBest ∧
    (table2Row 4).bestFitStrictlyBest ∧
    (table2Row 5).cgppStrictlyBest ∧
    (table2Row 6).bestFitStrictlyBest ∧
    (table2Row 7).cgppStrictlyBest ∧
    table2ReportedAvg.cgppStrictlyBest ∧
    ((table2Row 4).cgpp < min (table2Row 4).orl (min (table2Row 4).profp (table2Row 4).patnp)) ∧
    ((table2Row 6).cgpp < min (table2Row 6).orl (min (table2Row 6).profp (table2Row 6).patnp)) := by
  norm_num [table2Row, table2ReportedAvg, CoreMethodGaps.cgppStrictlyBest,
    CoreMethodGaps.bestFitStrictlyBest]

/-- Verification of the Section 5.2 gain claim (line 740): on all four Uniform datasets
(rows 1--4 of Table 2), `CGPP`'s percentage reduction over the second-best method lies in
`[17 / 100, 62 / 100]`, with exact values `1427 / 6862`, `616 / 999`, `419 / 2011`, and
`166 / 963`. -/
theorem table2_uniform_gain_bounds :
    (∀ i : Fin 4,
      let row := table2Row ⟨i.val, by omega⟩
      0 < row.competitorMin ∧
      17 / 100 ≤ pctReduction row.competitorMin row.cgpp ∧
      pctReduction row.competitorMin row.cgpp ≤ 62 / 100) ∧
    pctReduction (table2Row 0).competitorMin (table2Row 0).cgpp = 1427 / 6862 ∧
    pctReduction (table2Row 1).competitorMin (table2Row 1).cgpp = 616 / 999 ∧
    pctReduction (table2Row 2).competitorMin (table2Row 2).cgpp = 419 / 2011 ∧
    pctReduction (table2Row 3).competitorMin (table2Row 3).cgpp = 166 / 963 := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;>
      norm_num [table2Row, CoreMethodGaps.competitorMin, pctReduction]
  · norm_num [table2Row, CoreMethodGaps.competitorMin, pctReduction]
  · norm_num [table2Row, CoreMethodGaps.competitorMin, pctReduction]
  · norm_num [table2Row, CoreMethodGaps.competitorMin, pctReduction]
  · norm_num [table2Row, CoreMethodGaps.competitorMin, pctReduction]

/-! ### Table 3: Packing with prior knowledge (`tab:bpp-priori`, Section 5.3) -/

/-- Exact rational entries for rows 9--14 of Table 3 (`tab:bpp-priori`, lines 795--800):
9. `BW1-9`, 10. `LW1-9`, 11. `PP1-9`, 12. `BW1-100`, 13. `LW1-100`, 14. `PP1-100`. -/
def table3Row : Fin 6 → PriorMethodGaps
  | 0 => ⟨⟨0, 0, 52755 / 100, 0, 25 / 100⟩, 0⟩
  | 1 => ⟨⟨10360 / 100, 15650 / 100, 38870 / 100, 10360 / 100, 22355 / 100⟩, 10145 / 100⟩
  | 2 => ⟨⟨15490 / 100, 47275 / 100, 118725 / 100, 15490 / 100, 14630 / 100⟩, 14540 / 100⟩
  | 3 => ⟨⟨1410 / 100, 1410 / 100, 42810 / 100, 1410 / 100, 1410 / 100⟩, 1410 / 100⟩
  | 4 => ⟨⟨0, 0, 79295 / 100, 0, 0⟩, 0⟩
  | 5 => ⟨⟨0, 0, 70215 / 100, 0, 0⟩, 0⟩

/-- In Table 3, `CGPP-L` achieves the minimum gap on all 6 rows, strictly improves on `CGPP`
on rows 9, 10, 11, and strictly beats all 5 competitors on rows 10 (`LW1-9`) and 11 (`PP1-9`). -/
theorem table3_cgppL_optimal :
    (∀ i : Fin 6, (table3Row i).cgppLIsMin) ∧
    (table3Row 0).cgppL < (table3Row 0).cgpp ∧
    (table3Row 1).cgppL < (table3Row 1).cgpp ∧
    (table3Row 2).cgppL < (table3Row 2).cgpp ∧
    ((table3Row 1).cgppL < min (table3Row 1).bestFit
      (min (table3Row 1).orl (min (table3Row 1).profp (table3Row 1).patnp))) ∧
    ((table3Row 2).cgppL < min (table3Row 2).bestFit
      (min (table3Row 2).orl (min (table3Row 2).profp (table3Row 2).patnp))) ∧
    (table3Row 3).cgppL = (table3Row 3).cgpp ∧
    (table3Row 4).cgppL = (table3Row 4).cgpp ∧
    (table3Row 5).cgppL = (table3Row 5).cgpp := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [table3Row, PriorMethodGaps.cgppLIsMin]
  · norm_num [table3Row]
  · norm_num [table3Row]
  · norm_num [table3Row]
  · norm_num [table3Row]
  · norm_num [table3Row]
  · norm_num [table3Row]
  · norm_num [table3Row]
  · norm_num [table3Row]

/-- Bold tie verification in Table 3 on rows 9 (`BW1-9`) and 12--14 (`BW1-100`, `LW1-100`,
`PP1-100`), together with `ProfP` having strictly largest gap on all 6 rows. -/
theorem table3_bold_ties :
    ((table3Row 0).bestFit = 0 ∧ (table3Row 0).orl = 0 ∧
      (table3Row 0).patnp = 0 ∧ (table3Row 0).cgppL = 0 ∧ 0 < (table3Row 0).cgpp) ∧
    (∀ i : Fin 3,
      let row := table3Row ⟨i.val + 3, by omega⟩
      row.bestFit = row.cgppL ∧ row.orl = row.cgppL ∧
      row.patnp = row.cgppL ∧ row.cgpp = row.cgppL) ∧
    (∀ i : Fin 6,
      max (table3Row i).bestFit (max (table3Row i).orl
        (max (table3Row i).patnp (max (table3Row i).cgpp (table3Row i).cgppL))) <
      (table3Row i).profp) := by
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · norm_num [table3Row]
  · fin_cases i <;> norm_num [table3Row]
  · fin_cases i <;> norm_num [table3Row]

/-! ### Table 4: Dual-normal and periodic distributions (`tab:bpp-complex`, Section 5.4) -/

/-- Exact rational entries for rows 15--22 of Table 4 (`tab:bpp-complex`, lines 833--840):
`Burke-4` through `Burke-11`. -/
def burkeRow : Fin 8 → CoreMethodGaps
  | 0 => ⟨20500 / 100, 21960 / 100, 226000 / 100, 17865 / 100, 11575 / 100⟩
  | 1 => ⟨16750 / 100, 17955 / 100, 20205 / 100, 16525 / 100, 8235 / 100⟩
  | 2 => ⟨7520 / 100, 8520 / 100, 19685 / 100, 11545 / 100, 5350 / 100⟩
  | 3 => ⟨5060 / 100, 5690 / 100, 12050 / 100, 7890 / 100, 3770 / 100⟩
  | 4 => ⟨18055 / 100, 20920 / 100, 19840 / 100, 17200 / 100, 10290 / 100⟩
  | 5 => ⟨14555 / 100, 15725 / 100, 16560 / 100, 14025 / 100, 8025 / 100⟩
  | 6 => ⟨9655 / 100, 10420 / 100, 21570 / 100, 9810 / 100, 5795 / 100⟩
  | 7 => ⟨5455 / 100, 6105 / 100, 18515 / 100, 7325 / 100, 4275 / 100⟩

/-- Exact rational entries for rows 23--25 of Table 4 (`tab:bpp-complex`, lines 842--844):
23. `Binomial-PS`, 24. `Binomial-PB`, 25. `Poisson`. -/
def periodicRow : Fin 3 → CoreMethodGaps
  | 0 => ⟨143050 / 100, 170330 / 100, 234910 / 100, 171200 / 100, 143730 / 100⟩
  | 1 => ⟨131090 / 100, 131920 / 100, 155170 / 100, 143770 / 100, 130260 / 100⟩
  | 2 => ⟨20290 / 100, 23550 / 100, 73800 / 100, 20490 / 100, 17790 / 100⟩

/-- All 11 rows of Table 4 (`tab:bpp-complex`, rows 15--25), combining `burkeRow` (indices
`0..7`) and `periodicRow` (indices `8..10`). -/
def table4Row (i : Fin 11) : CoreMethodGaps :=
  if h : i.val < 8 then burkeRow ⟨i.val, h⟩
  else periodicRow ⟨i.val - 8, by omega⟩

/-- Bold winner verification in Table 4: `CGPP` strictly wins all 8 `Burke` rows,
`Binomial-PB`, and `Poisson`, while `BestFit` strictly wins `Binomial-PS`. -/
theorem table4_bold_winners :
    (∀ i : Fin 8, (burkeRow i).cgppStrictlyBest) ∧
    (periodicRow 0).bestFitStrictlyBest ∧
    (periodicRow 1).cgppStrictlyBest ∧
    (periodicRow 2).cgppStrictlyBest ∧
    (∀ i : Fin 11, i ≠ 8 → (table4Row i).cgppStrictlyBest) ∧
    (table4Row 8).bestFitStrictlyBest := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_, fun i hi ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [burkeRow, CoreMethodGaps.cgppStrictlyBest]
  · norm_num [periodicRow, CoreMethodGaps.bestFitStrictlyBest]
  · norm_num [periodicRow, CoreMethodGaps.cgppStrictlyBest]
  · norm_num [periodicRow, CoreMethodGaps.cgppStrictlyBest]
  · fin_cases i <;>
      first
      | exact absurd rfl hi
      | norm_num [table4Row, burkeRow, periodicRow, CoreMethodGaps.cgppStrictlyBest]
  · norm_num [table4Row, periodicRow, CoreMethodGaps.bestFitStrictlyBest]

/-! ### Table 5: Large-scale Weibull distributions (`tab:bpp-large-scale`, Section 5.5) -/

/-- Exact rational entries for rows 26--31 of Table 5 (`tab:bpp-large-scale`, lines 882--887):
26. `sh=0.5`, 27. `sh=1.0`, 28. `sh=1.5`, 29. `sh=2.0`, 30. `sh=5.0`, 31. `Periodic`. -/
def table5Row : Fin 6 → LargeScaleMethodGaps
  | 0 => ⟨⟨2 / 10, 7362 / 10, 116958 / 10, 2 / 10, 4762 / 10⟩, 1542 / 10⟩
  | 1 => ⟨⟨1538 / 10, 15414 / 10, 21102 / 10, 1344 / 10, 822 / 10⟩, 2194 / 10⟩
  | 2 => ⟨⟨6086 / 10, 23860 / 10, 12726 / 10, 8114 / 10, 946 / 10⟩, 3492 / 10⟩
  | 3 => ⟨⟨10398 / 10, 30986 / 10, 9068 / 10, 13168 / 10, 1338 / 10⟩, 4776 / 10⟩
  | 4 => ⟨⟨21506 / 10, 29812 / 10, 16416 / 10, 25154 / 10, 3842 / 10⟩, 8924 / 10⟩
  | 5 => ⟨⟨4654 / 10, 8022 / 10, 23060 / 10, 6092 / 10, 2084 / 10⟩, 2594 / 10⟩

/-- Bold winner verification in Table 5: `BestFit` and `PatternPack` tie for strictly smallest
gap at `0.2` on `sh = 0.5`, and `CGPP` is strictly smallest on rows 27--31. -/
theorem table5_bold_winners :
    (table5Row 0).bestFit = 1 / 5 ∧
    (table5Row 0).patnp = 1 / 5 ∧
    (table5Row 0).bestFit < min (table5Row 0).orl
      (min (table5Row 0).profp (min (table5Row 0).fpp (table5Row 0).cgpp)) ∧
    (table5Row 1).cgppStrictlyBest ∧
    (table5Row 2).cgppStrictlyBest ∧
    (table5Row 3).cgppStrictlyBest ∧
    (table5Row 4).cgppStrictlyBest ∧
    (table5Row 5).cgppStrictlyBest := by
  norm_num [table5Row, LargeScaleMethodGaps.cgppStrictlyBest]

/-- Verification of the Section 5.5 comparison between `FPP` and `PatternPack` (line 898):
`PatternPack` outperforms `FPP` for `sh = 0.5, 1.0`, whereas `FPP` is strictly second-best
(behind `CGPP`) for `sh = 1.5, 2.0, 5.0` and `Periodic`. -/
theorem table5_fpp_vs_patnp :
    (table5Row 0).patnp < (table5Row 0).fpp ∧
    (table5Row 1).patnp < (table5Row 1).fpp ∧
    (∀ i : Fin 4,
      let row := table5Row ⟨i.val + 2, by omega⟩
      row.cgpp < row.fpp ∧ row.fpp < row.competitorMin) := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · norm_num [table5Row]
  · norm_num [table5Row]
  · fin_cases i <;> norm_num [table5Row, CoreMethodGaps.competitorMin]

/-! ### Burke 4--11 percentage reduction bounds (Section 5.4, line 858) -/

/-- Counterexample refuting the Section 5.4 upper bound `50.1%` vs `BestFit`: on `16. Burke-5`,
`CGPP` reduces the gap to `L2` from `167.50` to `82.35`, giving exact reduction `1703 / 3350`
(`≈ 50.8358% > 50.1%`). -/
theorem erratum2_burke5_vs_bestfit :
    0 < (burkeRow 1).bestFit ∧
    pctReduction (burkeRow 1).bestFit (burkeRow 1).cgpp = 1703 / 3350 ∧
    501 / 1000 < pctReduction (burkeRow 1).bestFit (burkeRow 1).cgpp := by
  norm_num [burkeRow, pctReduction]

/-- Counterexample refuting the Section 5.4 upper bound `52.2%` vs `PatternPack`: on `17. Burke-6`,
`CGPP` reduces the gap to `L2` from `115.45` to `53.50`, giving exact reduction `1239 / 2309`
(`≈ 53.6596% > 52.2%`). -/
theorem erratum2_burke6_vs_patternpack :
    0 < (burkeRow 2).patnp ∧
    pctReduction (burkeRow 2).patnp (burkeRow 2).cgpp = 1239 / 2309 ∧
    522 / 1000 < pctReduction (burkeRow 2).patnp (burkeRow 2).cgpp := by
  norm_num [burkeRow, pctReduction]

/-- Additional counterexample to the Section 5.4 upper bound `52.2%` vs `PatternPack`: on
`18. Burke-7`, `CGPP` reduces the gap to `L2` from `78.90` to `37.70`, giving exact reduction
`412 / 789` (`≈ 52.2180% > 52.2%`). -/
theorem erratum2_burke7_vs_patternpack :
    0 < (burkeRow 3).patnp ∧
    pctReduction (burkeRow 3).patnp (burkeRow 3).cgpp = 412 / 789 ∧
    522 / 1000 < pctReduction (burkeRow 3).patnp (burkeRow 3).cgpp := by
  norm_num [burkeRow, pctReduction]

/-- Sharp repaired percentage reduction bounds across `Burke-4` through `Burke-11` relative to
`BestFit`: `[236 / 1091, 1703 / 3350]` (`≈ [21.63%, 50.84%]`), achieved at `Burke-11` and
`Burke-5`. Note that the claimed lower bound `21.5%` holds (`215 / 1000 ≤ 236 / 1091`). -/
theorem burke_reduction_vs_bestfit_bounds :
    (∀ i : Fin 8,
      0 < (burkeRow i).bestFit ∧
      236 / 1091 ≤ pctReduction (burkeRow i).bestFit (burkeRow i).cgpp ∧
      pctReduction (burkeRow i).bestFit (burkeRow i).cgpp ≤ 1703 / 3350) ∧
    pctReduction (burkeRow 7).bestFit (burkeRow 7).cgpp = 236 / 1091 ∧
    pctReduction (burkeRow 1).bestFit (burkeRow 1).cgpp = 1703 / 3350 ∧
    (215 : ℚ) / 1000 ≤ 236 / 1091 := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [burkeRow, pctReduction]
  · norm_num [burkeRow, pctReduction]
  · norm_num [burkeRow, pctReduction]
  · norm_num

/-- Sharp repaired percentage reduction bounds across `Burke-4` through `Burke-11` relative to
`PatternPack`: `[1258 / 3573, 1239 / 2309]` (`≈ [35.21%, 53.66%]`), achieved at `Burke-4` and
`Burke-6`. Note that the claimed lower bound `35.2%` holds (`352 / 1000 ≤ 1258 / 3573`). -/
theorem burke_reduction_vs_patternpack_bounds :
    (∀ i : Fin 8,
      0 < (burkeRow i).patnp ∧
      1258 / 3573 ≤ pctReduction (burkeRow i).patnp (burkeRow i).cgpp ∧
      pctReduction (burkeRow i).patnp (burkeRow i).cgpp ≤ 1239 / 2309) ∧
    pctReduction (burkeRow 0).patnp (burkeRow 0).cgpp = 1258 / 3573 ∧
    pctReduction (burkeRow 2).patnp (burkeRow 2).cgpp = 1239 / 2309 ∧
    (352 : ℚ) / 1000 ≤ 1258 / 3573 := by
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [burkeRow, pctReduction]
  · norm_num [burkeRow, pctReduction]
  · norm_num [burkeRow, pctReduction]
  · norm_num

end Papers.«arxiv_2409_04456»
