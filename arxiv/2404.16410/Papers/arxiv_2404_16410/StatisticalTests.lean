module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samson Worku, Pratik Mullick, "Detecting
   self-organising patterns in crowd motion: Effect of optimisation algorithms",
   arXiv:2404.16410, https://arxiv.org/abs/2404.16410. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.TwoSampleTest.PooledVariance
public import TauCeti.Probability.Distributions.FisherSnedecor.Cdf
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Statistical Hypothesis Tests for Crossing-Flow Pattern Matching

Formalization of the experimental design and statistical hypothesis tests in Samson Worku and
Pratik Mullick, *Detecting self-organising patterns in crowd motion: Effect of optimisation
algorithms* (`arXiv:2404.16410`, Sections 1, 2.1, and 3):

1. **Crossing-flow experimental design**: seven crossing angles from $0^\circ$ to $180^\circ$ in
   $30^\circ$ increments, with $10$ parallel-flow trials at $0^\circ$ and $106$ oblique/counterflow
   trials across $30^\circ\text{--}180^\circ$ ($116$ trials total), yielding one-way ANOVA
   denominator degrees of freedom $(34, 34, 36, 32, 32, 32)$ and one-sample $t$-test degrees of
   freedom $(17, 17, 18, 16, 16, 16)$.
2. **One-way two-group ANOVA**: grand mean, between-group, within-group, and total sums of
   squares, the exact sum-of-squares decomposition $\mathrm{SS}_{\mathrm{total}} =
   \mathrm{SS}_{\mathrm{between}} + \mathrm{SS}_{\mathrm{within}}$, the $F$-statistic and effect
   size $\eta^2$, the exact identity $F = t^2$ linking one-way two-group ANOVA to the
   pooled-variance two-sample Student's $t$-statistic, the algebraic relation
   $\eta^2 = F / (F + \nu_2)$, strict monotonicity of $\eta^2$ in $F$, the exact Fisher--Snedecor
   $F(1, \nu_2)$ to two-sided Student's $t(\nu_2)$ $p$-value equivalence, and numerical consistency
   across all twelve rows of Table I.
3. **One-sample Student's $t$-test for the bisector-normal hypothesis ($\mu_0 = 90^\circ$)**:
   Bessel-corrected sample variance, one-sample $t$-statistic and two-sided $p$-value, shift and
   positive scale invariance, exact Student-$t$ distribution and null Type I error calibration under
   i.i.d. Gaussian sampling, and an $18$-trial orientation witness.
4. **Closed-form even-df Student-$t$ $p$-values and Table II witnesses**: exact polynomial
   incomplete-beta formula for integer half-degrees of freedom, rigorous rational bounds and
   $17$-trial sample witnesses for the $180^\circ$ (`sine+NM`) and $120^\circ$ (`sine+SA`)
   entries of Table II.

## Main declarations

- `Papers.arxiv_2404_16410.crossingAngleDeg`, `Papers.arxiv_2404_16410.rennesTrialCount`,
  `Papers.arxiv_2404_16410.sum_rennesTrialCount`, `Papers.arxiv_2404_16410.total_rennesTrials`,
  `Papers.arxiv_2404_16410.rennesAnovaDenomDf`,
  `Papers.arxiv_2404_16410.rennesAnovaDenomDf_eq`,
  `Papers.arxiv_2404_16410.rennesOneSampleDf`,
  `Papers.arxiv_2404_16410.rennesOneSampleDf_eq`.
- `Papers.arxiv_2404_16410.anovaGrandMean`, `Papers.arxiv_2404_16410.anovaBetweenSS`,
  `Papers.arxiv_2404_16410.anovaWithinSS`, `Papers.arxiv_2404_16410.anovaTotalSS`,
  `Papers.arxiv_2404_16410.anovaTotalSS_eq_between_add_within`,
  `Papers.arxiv_2404_16410.anovaFStat`, `Papers.arxiv_2404_16410.anovaEtaSq`,
  `Papers.arxiv_2404_16410.anovaFStat_eq_twoSampleTStatistic_sq`,
  `Papers.arxiv_2404_16410.anovaEtaSq_eq_fStat_div`,
  `Papers.arxiv_2404_16410.anovaEtaSq_mem_Ico`,
  `Papers.arxiv_2404_16410.anovaEtaSq_strictMono_fStat`,
  `Papers.arxiv_2404_16410.anovaPValue`,
  `Papers.arxiv_2404_16410.anovaPValue_eq_studentTTwoSidedPValue`,
  `Papers.arxiv_2404_16410.table1_etaSq_consistency`,
  `Papers.arxiv_2404_16410.table1AnovaWitness30Square`.
- `Papers.arxiv_2404_16410.besselSampleVar`, `Papers.arxiv_2404_16410.oneSampleTStatistic`,
  `Papers.arxiv_2404_16410.oneSampleTPValue`,
  `Papers.arxiv_2404_16410.oneSampleTStatistic_add_const`,
  `Papers.arxiv_2404_16410.oneSampleTStatistic_const_mul_pos`,
  `Papers.arxiv_2404_16410.hasLaw_oneSampleTStatistic_pi_gaussianReal`,
  `Papers.arxiv_2404_16410.measureReal_oneSampleTPValue_le_eq`,
  `Papers.arxiv_2404_16410.bisectorNormalSample18`,
  `Papers.arxiv_2404_16410.bisectorNormalSample18_props`.
- `Papers.arxiv_2404_16410.regularizedIncompleteBeta_nat_half`,
  `Papers.arxiv_2404_16410.studentTTwoSidedPValue_sixteen_eq`,
  `Papers.arxiv_2404_16410.errata180SineNMSample`,
  `Papers.arxiv_2404_16410.oneSampleTStatistic_errata180SineNMSample`,
  `Papers.arxiv_2404_16410.errata_table2_180_sineNM_pvalue_bounds`,
  `Papers.arxiv_2404_16410.errata120SineSASample`,
  `Papers.arxiv_2404_16410.oneSampleTStatistic_errata120SineSASample`,
  `Papers.arxiv_2404_16410.errata_table2_120_sineSA_significant`.

## Source correspondence

From `main.tex`:
- Section 1 & Section 2.1: crossing angles, $116$ total trials,
  $10$ parallel trials at $0^\circ$, and $106$ retained crossing trials.
- Section 3, Table I: one-way ANOVAs comparing
  `sine+NM` vs. `sine+SA` and `square+NM` vs. `square+SA` across $30^\circ\text{--}180^\circ$.
- Section 3, Table II: one-sample Student's $t$-tests for
  stripe orientation $\gamma$ against $\mu_0 = 90^\circ$.

## Formalization Notes

1. **Table II (`\label{t.tests}`, $180^\circ$, `sine+NM`)**: prints $t(16) = 1.747$ with $p = 0.01$
   (without a significance asterisk). For $\nu = 16$ and any $t \in [1.7465, 1.7475]$, the exact
   two-sided Student-$t$ $p$-value lies in $(0.099, 0.101)$ (approximately $0.100$, exceeding the
   $0.05$ significance threshold).
2. **Table II (`\label{t.tests}`, $120^\circ$, `sine+SA`) and Section 3**:
   prints $t(16) = -2.204$ with $p = 0.042$ without a significance asterisk, and the prose states
   that `sine+SA` exhibits only one statistically significant departure from $90^\circ$. For
   $\nu = 16$ and any $t \in [-2.2045, -2.2035]$, the exact two-sided Student-$t$ $p$-value lies in
   $(0.042, 0.044) \subset (0, 0.05)$, giving a second significant case alongside $30^\circ$
   ($t(17) = -3.625$, $p = 0.002$).
3. **Table II (`\label{t.tests}`, $150^\circ$, `sine+NM`)**: prints $t(15) = 0.534$, whereas the
   other three strategies at $150^\circ$ print $t(16)$ and Table I prints $F(1, 32)$ for both
   $150^\circ$ comparisons, matching $17$ trials ($17 - 1 = 16$ and $17 + 17 - 2 = 32$).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2404_16410

/-! ## Section 1: Experimental Crossing-Flow Design -/

section ExperimentalDesign

/-- The six nonzero crossing angles (in degrees) retained in the Rennes experiment, indexed by
`k : Fin 6`: $30^\circ, 60^\circ, 90^\circ, 120^\circ, 150^\circ, 180^\circ$. -/
noncomputable def crossingAngleDeg (k : Fin 6) : ℝ := 30 * ((k : ℕ) + 1 : ℝ)

/-- Unfolding formula for `crossingAngleDeg`. -/
lemma crossingAngleDeg_def (k : Fin 6) :
    crossingAngleDeg k = 30 * ((k : ℕ) + 1 : ℝ) := rfl

/-- Pointwise evaluation of `crossingAngleDeg`. -/
@[simp, grind =]
lemma crossingAngleDeg_apply (k : Fin 6) :
    crossingAngleDeg k = 30 * ((k : ℕ) + 1 : ℝ) := rfl

/-- The retained crossing angles are $30^\circ, 60^\circ, 90^\circ, 120^\circ, 150^\circ,
180^\circ$. -/
theorem crossingAngleDeg_vec :
    (fun k : Fin 6 ↦ crossingAngleDeg k) = ![30, 60, 90, 120, 150, 180] := by
  ext k
  fin_cases k <;> norm_num

/-- Number of experimental trials recorded at each of the six nonzero crossing angles
$(30^\circ, 60^\circ, 90^\circ, 120^\circ, 150^\circ, 180^\circ)$. -/
def rennesTrialCount : Fin 6 → ℕ := ![18, 18, 19, 17, 17, 17]

/-- Unfolding formula for `rennesTrialCount`. -/
lemma rennesTrialCount_def :
    rennesTrialCount = ![18, 18, 19, 17, 17, 17] := rfl

/-- Pointwise evaluation of `rennesTrialCount`. -/
@[simp, grind =]
lemma rennesTrialCount_apply (k : Fin 6) :
    rennesTrialCount k = (![18, 18, 19, 17, 17, 17] : Fin 6 → ℕ) k := rfl

/-- Every crossing angle has strictly more than one experimental trial ($n_k \ge 17 > 1$). -/
theorem one_lt_rennesTrialCount (k : Fin 6) : 1 < rennesTrialCount k := by
  fin_cases k <;> decide

/-- The retained oblique and counterflow trials sum to $106$. -/
theorem sum_rennesTrialCount : (∑ k, rennesTrialCount k) = 106 := by
  decide

/-- Including the $10$ parallel-flow trials at $0^\circ$, the dataset comprises $116$ trials. -/
theorem total_rennesTrials : 10 + (∑ k, rennesTrialCount k) = 116 := by
  decide

/-- Denominator degrees of freedom $2 n_k - 2$ for the two-group one-way ANOVAs at crossing
angle index `k : Fin 6`. -/
def rennesAnovaDenomDf (k : Fin 6) : ℕ := 2 * rennesTrialCount k - 2

/-- Unfolding formula for `rennesAnovaDenomDf`. -/
lemma rennesAnovaDenomDf_def (k : Fin 6) :
    rennesAnovaDenomDf k = 2 * rennesTrialCount k - 2 := rfl

/-- Pointwise evaluation of `rennesAnovaDenomDf`. -/
@[simp, grind =]
lemma rennesAnovaDenomDf_apply (k : Fin 6) :
    rennesAnovaDenomDf k = 2 * rennesTrialCount k - 2 := rfl

/-- The ANOVA denominator degrees of freedom $2 n_k - 2$ equal $(34, 34, 36, 32, 32, 32)$ across
the six nonzero crossing angles. -/
theorem rennesAnovaDenomDf_eq :
    (fun k ↦ 2 * rennesTrialCount k - 2) = ![34, 34, 36, 32, 32, 32] := by
  ext k
  fin_cases k <;> decide

/-- Degrees of freedom $n_k - 1$ for the one-sample Student's $t$-tests at crossing angle index
`k : Fin 6`. -/
def rennesOneSampleDf (k : Fin 6) : ℕ := rennesTrialCount k - 1

/-- Unfolding formula for `rennesOneSampleDf`. -/
lemma rennesOneSampleDf_def (k : Fin 6) :
    rennesOneSampleDf k = rennesTrialCount k - 1 := rfl

/-- Pointwise evaluation of `rennesOneSampleDf`. -/
@[simp, grind =]
lemma rennesOneSampleDf_apply (k : Fin 6) :
    rennesOneSampleDf k = rennesTrialCount k - 1 := rfl

/-- The one-sample $t$-test degrees of freedom $n_k - 1$ equal $(17, 17, 18, 16, 16, 16)$ across
the six nonzero crossing angles. -/
theorem rennesOneSampleDf_eq :
    (fun k ↦ rennesTrialCount k - 1) = ![17, 17, 18, 16, 16, 16] := by
  ext k
  fin_cases k <;> decide

end ExperimentalDesign

noncomputable section

/-! ## Section 2: One-Way Two-Group ANOVA -/

section OneWayAnova

section GroupStats
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Grand sample mean $(\sum_i x_i + \sum_j y_j) / (|\iota_1| + |\iota_2|)$ across two groups. -/
def anovaGrandMean (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (∑ i, x i + ∑ j, y j) / ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂)

/-- Unfolding formula for `anovaGrandMean`. -/
lemma anovaGrandMean_def :
    (anovaGrandMean : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) =
      fun x y ↦ (∑ i, x i + ∑ j, y j) / ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂) := rfl

/-- Pointwise evaluation of `anovaGrandMean`. -/
@[simp, grind =]
lemma anovaGrandMean_apply (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaGrandMean x y =
      (∑ i, x i + ∑ j, y j) / ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂) := rfl

/-- Symmetry of `anovaGrandMean` in the two groups. -/
theorem anovaGrandMean_comm (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaGrandMean y x = anovaGrandMean x y := by
  rw [anovaGrandMean_apply, anovaGrandMean_apply, add_comm (∑ j, y j),
    add_comm (Fintype.card ι₂ : ℝ)]

private lemma card_mul_sampleMean {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (Fintype.card ι : ℝ) * sampleMean x = ∑ i, x i := by
  rw [sampleMean_apply]
  rcases eq_or_ne (Fintype.card ι) 0 with h0 | hne
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp
  · have hneR : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    exact mul_div_cancel₀ _ hneR

/-- Weighted-mean expression for `anovaGrandMean` in terms of group sample means. -/
theorem anovaGrandMean_eq_weighted_mean (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaGrandMean x y =
      ((Fintype.card ι₁ : ℝ) * sampleMean x + (Fintype.card ι₂ : ℝ) * sampleMean y) /
        ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂) := by
  rw [anovaGrandMean_apply, card_mul_sampleMean x, card_mul_sampleMean y]

/-- Between-group sum of squares
$|\iota_1| (\bar{x} - \bar{G})^2 + |\iota_2| (\bar{y} - \bar{G})^2$. -/
def anovaBetweenSS (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (Fintype.card ι₁ : ℝ) * (sampleMean x - anovaGrandMean x y) ^ 2 +
    (Fintype.card ι₂ : ℝ) * (sampleMean y - anovaGrandMean x y) ^ 2

/-- Unfolding formula for `anovaBetweenSS`. -/
lemma anovaBetweenSS_def :
    (anovaBetweenSS : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) = fun x y ↦
      (Fintype.card ι₁ : ℝ) * (sampleMean x - anovaGrandMean x y) ^ 2 +
        (Fintype.card ι₂ : ℝ) * (sampleMean y - anovaGrandMean x y) ^ 2 := rfl

/-- Pointwise evaluation of `anovaBetweenSS`. -/
@[grind =]
lemma anovaBetweenSS_apply (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaBetweenSS x y =
      (Fintype.card ι₁ : ℝ) * (sampleMean x - anovaGrandMean x y) ^ 2 +
        (Fintype.card ι₂ : ℝ) * (sampleMean y - anovaGrandMean x y) ^ 2 := rfl

/-- Nonnegativity of `anovaBetweenSS`. -/
theorem anovaBetweenSS_nonneg (x : ι₁ → ℝ) (y : ι₂ → ℝ) : 0 ≤ anovaBetweenSS x y := by
  rw [anovaBetweenSS_apply]
  positivity

/-- Symmetry of `anovaBetweenSS` in the two groups. -/
theorem anovaBetweenSS_comm (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaBetweenSS y x = anovaBetweenSS x y := by
  rw [anovaBetweenSS_apply, anovaBetweenSS_apply, anovaGrandMean_comm, add_comm]

/-- Closed-form two-group contrast formula for `anovaBetweenSS`:
$\mathrm{SS}_{\mathrm{between}} = \frac{|\iota_1| |\iota_2|}{|\iota_1| + |\iota_2|}
(\bar{x} - \bar{y})^2$. -/
theorem anovaBetweenSS_eq_mul_sub_sq (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaBetweenSS x y =
      ((Fintype.card ι₁ : ℝ) * Fintype.card ι₂ /
        ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂)) *
        (sampleMean x - sampleMean y) ^ 2 := by
  rw [anovaBetweenSS_apply, anovaGrandMean_eq_weighted_mean]
  rcases eq_or_ne (Fintype.card ι₁) 0 with h₁ | h₁
  · rcases eq_or_ne (Fintype.card ι₂) 0 with h₂ | h₂
    · simp [h₁, h₂]
    · have hn₂ : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₂
      simp [h₁, mul_div_cancel_left₀ _ hn₂]
  rcases eq_or_ne (Fintype.card ι₂) 0 with h₂ | h₂
  · have hn₁ : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₁
    simp [h₂, mul_div_cancel_left₀ _ hn₁]
  have hn₁ : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₁
  have hn₂ : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₂
  have hsum : (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ ≠ 0 := by positivity
  field_simp [hn₁, hn₂, hsum]
  ring

/-- Within-group sum of squares $\mathrm{SS}_{\mathrm{within}} =
\sum_i (x_i - \bar{x})^2 + \sum_j (y_j - \bar{y})^2$. -/
def anovaWithinSS (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  sampleSumSqDev x + sampleSumSqDev y

/-- Unfolding formula for `anovaWithinSS`. -/
lemma anovaWithinSS_def :
    (anovaWithinSS : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) =
      fun x y ↦ sampleSumSqDev x + sampleSumSqDev y := rfl

/-- Pointwise evaluation of `anovaWithinSS`. -/
@[simp, grind =]
lemma anovaWithinSS_apply (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaWithinSS x y = sampleSumSqDev x + sampleSumSqDev y := rfl

/-- Nonnegativity of `anovaWithinSS`. -/
theorem anovaWithinSS_nonneg (x : ι₁ → ℝ) (y : ι₂ → ℝ) : 0 ≤ anovaWithinSS x y :=
  add_nonneg (sampleSumSqDev_nonneg x) (sampleSumSqDev_nonneg y)

/-- Symmetry of `anovaWithinSS` in the two groups. -/
theorem anovaWithinSS_comm (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaWithinSS y x = anovaWithinSS x y := by
  rw [anovaWithinSS_apply, anovaWithinSS_apply, add_comm]

/-- Total sum of squares $\mathrm{SS}_{\mathrm{total}} =
\sum_i (x_i - \bar{G})^2 + \sum_j (y_j - \bar{G})^2$. -/
def anovaTotalSS (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  ∑ i, (x i - anovaGrandMean x y) ^ 2 + ∑ j, (y j - anovaGrandMean x y) ^ 2

/-- Unfolding formula for `anovaTotalSS`. -/
lemma anovaTotalSS_def :
    (anovaTotalSS : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) =
      fun x y ↦ ∑ i, (x i - anovaGrandMean x y) ^ 2 + ∑ j, (y j - anovaGrandMean x y) ^ 2 := rfl

/-- Pointwise evaluation of `anovaTotalSS`. -/
@[grind =]
lemma anovaTotalSS_apply (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaTotalSS x y =
      ∑ i, (x i - anovaGrandMean x y) ^ 2 + ∑ j, (y j - anovaGrandMean x y) ^ 2 := rfl

/-- Nonnegativity of `anovaTotalSS`. -/
theorem anovaTotalSS_nonneg (x : ι₁ → ℝ) (y : ι₂ → ℝ) : 0 ≤ anovaTotalSS x y := by
  rw [anovaTotalSS_apply]
  positivity

/-- Symmetry of `anovaTotalSS` in the two groups. -/
theorem anovaTotalSS_comm (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaTotalSS y x = anovaTotalSS x y := by
  rw [anovaTotalSS_apply, anovaTotalSS_apply, anovaGrandMean_comm, add_comm]

/-- **One-way ANOVA sum-of-squares decomposition**:
$\mathrm{SS}_{\mathrm{total}} = \mathrm{SS}_{\mathrm{between}} + \mathrm{SS}_{\mathrm{within}}$. -/
theorem anovaTotalSS_eq_between_add_within (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaTotalSS x y = anovaBetweenSS x y + anovaWithinSS x y := by
  rw [anovaTotalSS_apply, sum_sq_sub_const_eq_sampleSumSqDev_add x (anovaGrandMean x y),
    sum_sq_sub_const_eq_sampleSumSqDev_add y (anovaGrandMean x y),
    anovaBetweenSS_apply, anovaWithinSS_apply]
  ring

/-- One-way two-group ANOVA $F$-statistic $\mathrm{SS}_{\mathrm{between}} / s_p^2$ (with
numerator degrees of freedom $\nu_1 = 1$ and denominator degrees of freedom
$\nu_2 = |\iota_1| + |\iota_2| - 2$). -/
def anovaFStat (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  anovaBetweenSS x y / pooledSampleVar x y

/-- Unfolding formula for `anovaFStat`. -/
lemma anovaFStat_def :
    (anovaFStat : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) =
      fun x y ↦ anovaBetweenSS x y / pooledSampleVar x y := rfl

/-- Pointwise evaluation of `anovaFStat`. -/
@[grind =]
lemma anovaFStat_apply (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaFStat x y = anovaBetweenSS x y / pooledSampleVar x y := rfl

/-- Nonnegativity of `anovaFStat` when $2 < |\iota_1| + |\iota_2|$. -/
theorem anovaFStat_nonneg (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) : 0 ≤ anovaFStat x y :=
  div_nonneg (anovaBetweenSS_nonneg x y) (pooledSampleVar_nonneg hcard x y)

/-- Symmetry of `anovaFStat` in the two groups. -/
theorem anovaFStat_comm (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaFStat y x = anovaFStat x y := by
  rw [anovaFStat_apply, anovaFStat_apply, anovaBetweenSS_comm, pooledSampleVar_comm]

/-- Proportion of variance explained $\eta^2 = \mathrm{SS}_{\mathrm{between}} /
\mathrm{SS}_{\mathrm{total}}$. -/
def anovaEtaSq (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  anovaBetweenSS x y / anovaTotalSS x y

/-- Unfolding formula for `anovaEtaSq`. -/
lemma anovaEtaSq_def :
    (anovaEtaSq : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) =
      fun x y ↦ anovaBetweenSS x y / anovaTotalSS x y := rfl

/-- Pointwise evaluation of `anovaEtaSq`. -/
@[grind =]
lemma anovaEtaSq_apply (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaEtaSq x y = anovaBetweenSS x y / anovaTotalSS x y := rfl

/-- Nonnegativity of `anovaEtaSq`. -/
theorem anovaEtaSq_nonneg (x : ι₁ → ℝ) (y : ι₂ → ℝ) : 0 ≤ anovaEtaSq x y :=
  div_nonneg (anovaBetweenSS_nonneg x y) (anovaTotalSS_nonneg x y)

/-- Symmetry of `anovaEtaSq` in the two groups. -/
theorem anovaEtaSq_comm (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaEtaSq y x = anovaEtaSq x y := by
  rw [anovaEtaSq_apply, anovaEtaSq_apply, anovaBetweenSS_comm, anovaTotalSS_comm]

/-- **Equivalence of two-group ANOVA and the pooled two-sample $t$-test**:
$F = t^2$ whenever both groups are nonempty and $2 < |\iota_1| + |\iota_2|$. -/
theorem anovaFStat_eq_twoSampleTStatistic_sq
    (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂)
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaFStat x y = twoSampleTStatistic x y ^ 2 := by
  rw [anovaFStat_apply, twoSampleTStatistic_apply]
  rcases eq_or_lt_of_le (pooledSampleVar_nonneg hcard x y) with hp0 | hp_pos
  · rw [← hp0, div_zero, Real.sqrt_zero, zero_mul, div_zero, zero_pow two_ne_zero]
  · rw [anovaBetweenSS_eq_mul_sub_sq, div_pow, mul_pow, Real.sq_sqrt hp_pos.le,
      twoSampleStdErrFactor_eq_sqrt_add_div_mul h₁ h₂, Real.sq_sqrt (by positivity)]
    have hn₁ : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₁.ne'
    have hn₂ : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₂.ne'
    have hsum : (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ ≠ 0 := by positivity
    field_simp [hn₁, hn₂, hsum, hp_pos.ne']

/-- **Effect-size identity**: when $0 < \mathrm{SS}_{\mathrm{within}}$ and
$2 < |\iota_1| + |\iota_2|$, $\eta^2 = F / (F + \nu_2)$ where $\nu_2 = |\iota_1| + |\iota_2| - 2$.
-/
theorem anovaEtaSq_eq_fStat_div
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hwithin : 0 < anovaWithinSS x y) :
    anovaEtaSq x y =
      anovaFStat x y / (anovaFStat x y + ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)) := by
  have hdf₂ : (0 : ℝ) < (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2 := by
    have : (2 : ℝ) < (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ := by exact_mod_cast hcard
    linarith
  have hpool : pooledSampleVar x y =
      anovaWithinSS x y / ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2) := by
    rw [pooledSampleVar_apply, anovaWithinSS_apply]
  have hssb : 0 ≤ anovaBetweenSS x y := anovaBetweenSS_nonneg x y
  have hden1 : anovaBetweenSS x y + anovaWithinSS x y ≠ 0 := by linarith
  have hden2 : anovaBetweenSS x y / (anovaWithinSS x y /
      ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)) +
      ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2) ≠ 0 := by positivity
  rw [anovaEtaSq_apply, anovaTotalSS_eq_between_add_within, anovaFStat_apply, hpool]
  field_simp [hwithin.ne', hdf₂.ne', hden1, hden2]

/-- When $0 < \mathrm{SS}_{\mathrm{within}}$, $\eta^2 \in [0, 1)$. -/
theorem anovaEtaSq_mem_Ico {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hwithin : 0 < anovaWithinSS x y) :
    anovaEtaSq x y ∈ Set.Ico (0 : ℝ) 1 := by
  refine ⟨anovaEtaSq_nonneg x y, ?_⟩
  rw [anovaEtaSq_apply, anovaTotalSS_eq_between_add_within]
  have htot : 0 < anovaBetweenSS x y + anovaWithinSS x y :=
    add_pos_of_nonneg_of_pos (anovaBetweenSS_nonneg x y) hwithin
  rw [div_lt_one htot]
  linarith

end GroupStats

/-- For positive denominator degrees of freedom $\nu_2 > 0$, the map $F \mapsto F / (F + \nu_2)$
is strictly increasing on $[0, \infty)$. -/
theorem anovaEtaSq_strictMono_fStat {df₂ : ℝ} (hdf₂ : 0 < df₂) :
    StrictMonoOn (fun F : ℝ ↦ F / (F + df₂)) (Set.Ici 0) := by
  intro F₁ hF₁ F₂ hF₂ hlt
  have h1 : 0 < F₁ + df₂ := by linarith [Set.mem_Ici.mp hF₁]
  have h2 : 0 < F₂ + df₂ := by linarith [Set.mem_Ici.mp hF₂]
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

/-- Sample-level strict monotonicity of $\eta^2$ in $F$ for equal denominator degrees of freedom.
-/
theorem anovaEtaSq_lt_of_fStat_lt {ι₁ ι₂ ι₃ ι₄ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂)
    (hcard_eq : Fintype.card ι₁ + Fintype.card ι₂ = Fintype.card ι₃ + Fintype.card ι₄)
    {x₁ : ι₁ → ℝ} {y₁ : ι₂ → ℝ} {x₂ : ι₃ → ℝ} {y₂ : ι₄ → ℝ}
    (hw₁ : 0 < anovaWithinSS x₁ y₁) (hw₂ : 0 < anovaWithinSS x₂ y₂)
    (hF : anovaFStat x₁ y₁ < anovaFStat x₂ y₂) :
    anovaEtaSq x₁ y₁ < anovaEtaSq x₂ y₂ := by
  have hcard' : 2 < Fintype.card ι₃ + Fintype.card ι₄ := hcard_eq ▸ hcard
  have hdf₂ : (0 : ℝ) < (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2 := by
    have : (2 : ℝ) < (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ := by exact_mod_cast hcard
    linarith
  have hcast : ((Fintype.card ι₃ : ℝ) + Fintype.card ι₄ - 2) =
      (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2 := by
    have : (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ =
        (Fintype.card ι₃ : ℝ) + Fintype.card ι₄ := by exact_mod_cast hcard_eq
    linarith
  rw [anovaEtaSq_eq_fStat_div hcard hw₁, anovaEtaSq_eq_fStat_div hcard' hw₂, hcast]
  exact anovaEtaSq_strictMono_fStat hdf₂
    (anovaFStat_nonneg hcard x₁ y₁) (anovaFStat_nonneg hcard' x₂ y₂) hF

/-- One-way ANOVA $p$-value $1 - F_{1, \nu_2}(F)$ for numerator degrees of freedom $1$ and
denominator degrees of freedom $\nu_2$. -/
def anovaPValue (df₂ F : ℝ) : ℝ :=
  1 - cdf (fisherSnedecorMeasure 1 df₂) F

/-- Unfolding formula for `anovaPValue`. -/
lemma anovaPValue_def (df₂ F : ℝ) :
    anovaPValue df₂ F = 1 - cdf (fisherSnedecorMeasure 1 df₂) F := rfl

/-- Pointwise evaluation of `anovaPValue`. -/
@[grind =]
lemma anovaPValue_apply (df₂ F : ℝ) :
    anovaPValue df₂ F = 1 - cdf (fisherSnedecorMeasure 1 df₂) F := rfl

/-- **Exact $F(1, \nu_2)$ to two-sided Student-$t(\nu_2)$ $p$-value identity**:
for all $\nu_2 > 0$ and $F \ge 0$, `anovaPValue df₂ F = studentTTwoSidedPValue df₂ √F`. -/
theorem anovaPValue_eq_studentTTwoSidedPValue {df₂ F : ℝ} (hdf₂ : 0 < df₂) (hF : 0 ≤ F) :
    anovaPValue df₂ F = studentTTwoSidedPValue df₂ √F := by
  rw [anovaPValue_apply, cdf_fisherSnedecorMeasure_eq one_pos hdf₂ F]
  rcases eq_or_lt_of_le hF with rfl | hF_pos
  · simp [studentTTwoSidedPValue_zero hdf₂]
  · rw [ite_eq_right (not_le_of_gt hF_pos),
      regularizedIncompleteBeta_symm one_half_pos (half_pos hdf₂) (1 * F / (df₂ + 1 * F)),
      studentTTwoSidedPValue_eq_regularizedIncompleteBeta hdf₂ √F, Real.sq_sqrt hF]
    have hden : df₂ + F ≠ 0 := by linarith
    rw [show 1 - 1 * F / (df₂ + 1 * F) = df₂ / (df₂ + F) by field_simp [hden]; ring]
    ring

/-- The two-group one-way ANOVA $p$-value at $F = t^2$ coincides with the two-sided
pooled-variance Student's $t$-test $p$-value. -/
theorem anovaPValue_anovaFStat_eq_twoSampleTTest
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂)
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    anovaPValue ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2) (anovaFStat x y) =
      studentTTwoSidedPValue ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)
        (twoSampleTStatistic x y) := by
  have hdf₂ : (0 : ℝ) < (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2 := by
    have : (2 : ℝ) < (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ := by exact_mod_cast hcard
    linarith
  rw [anovaPValue_eq_studentTTwoSidedPValue hdf₂ (anovaFStat_nonneg hcard x y),
    anovaFStat_eq_twoSampleTStatistic_sq h₁ h₂ hcard, Real.sqrt_sq_eq_abs,
    studentTTwoSidedPValue_abs]

/-- **One-way ANOVA effect-size consistency**: across all twelve two-group comparisons (covering
crossing angles $30^\circ, 60^\circ, 90^\circ, 120^\circ, 150^\circ, 180^\circ$ and both
sinusoidal and square-wave strategy pairs), the reported $\eta^2$ values agree with
$F / (F + \nu_2)$ to the printed precision. -/
theorem table1_etaSq_consistency :
    let eta : ℝ → ℝ → ℝ := fun F df₂ ↦ F / (F + df₂)
    -- 30° (df₂ = 34): sine (F = 0.004, η² ≈ 10⁻⁴), square (F = 5.35, η² = 0.136)
    (1 / 10000 < eta (4 / 1000) 34 ∧ eta (4 / 1000) 34 < 2 / 10000) ∧
    |eta (535 / 100) 34 - 136 / 1000| < 1 / 10000 ∧
    -- 60° (df₂ = 34): sine (F = 0.065, η² = 0.002), square (F = 6.082, η² = 0.152)
    |eta (65 / 1000) 34 - 2 / 1000| < 1 / 10000 ∧
    |eta (6082 / 1000) 34 - 152 / 1000| < 3 / 10000 ∧
    -- 90° (df₂ = 36): sine (F = 0.001, η² ≈ 10⁻⁵), square (F = 4.473, η² = 0.11)
    (2 / 100000 < eta (1 / 1000) 36 ∧ eta (1 / 1000) 36 < 3 / 100000) ∧
    |eta (4473 / 1000) 36 - 11 / 100| < 6 / 10000 ∧
    -- 120° (df₂ = 32): sine (F = 0, η² < 10⁻⁵), square (F = 12.67, η² = 0.284)
    eta 0 32 < 1 / 100000 ∧
    |eta (1267 / 100) 32 - 284 / 1000| < 4 / 10000 ∧
    -- 150° (df₂ = 32): sine (F = 0.024, η² ≈ 10⁻⁴), square (F = 2.203, η² = 0.064)
    (7 / 10000 < eta (24 / 1000) 32 ∧ eta (24 / 1000) 32 < 8 / 10000) ∧
    |eta (2203 / 1000) 32 - 64 / 1000| < 5 / 10000 ∧
    -- 180° (df₂ = 32): sine (F = 0, η² ≈ 10⁻⁵), square (F = 11.88, η² = 0.271)
    (∀ F ∈ Set.Icc (0 : ℝ) (4 / 10000), eta F 32 ≤ 4 / 320004) ∧
    |eta (1188 / 100) 32 - 271 / 1000| < 3 / 10000 := by
  intro eta
  refine ⟨⟨by norm_num [eta], by norm_num [eta]⟩, by norm_num [eta],
    by norm_num [eta], by norm_num [eta],
    ⟨by norm_num [eta], by norm_num [eta]⟩, by norm_num [eta],
    by norm_num [eta], by norm_num [eta],
    ⟨by norm_num [eta], by norm_num [eta]⟩, by norm_num [eta],
    fun F hF ↦ ?_, by norm_num [eta]⟩
  have h1 : eta F 32 ≤ eta (4 / 10000) 32 :=
    (anovaEtaSq_strictMono_fStat (by norm_num : (0 : ℝ) < 32)).monotoneOn
      hF.1 (by norm_num) hF.2
  exact h1.trans_eq (by norm_num [eta])

end OneWayAnova

/-! ## Section 3: One-Sample Student's $t$-Test for Bisector-Normal Alignment -/

section OneSampleTTest

section SampleStatistic
variable {ι : Type*} [Fintype ι]

/-- Bessel-corrected sample variance $\frac{1}{|\iota| - 1} \sum_i (x_i - \bar{x})^2$ of
`x : ι → ℝ`, defaulting to `0` via totalized division when `Fintype.card ι ≤ 1`. -/
def besselSampleVar (x : ι → ℝ) : ℝ :=
  sampleSumSqDev x / ((Fintype.card ι : ℝ) - 1)

/-- Unfolding formula for `besselSampleVar`. -/
lemma besselSampleVar_def :
    (besselSampleVar : (ι → ℝ) → ℝ) =
      fun x ↦ sampleSumSqDev x / ((Fintype.card ι : ℝ) - 1) := rfl

/-- Pointwise evaluation of `besselSampleVar`. -/
@[simp, grind =]
lemma besselSampleVar_apply (x : ι → ℝ) :
    besselSampleVar x = sampleSumSqDev x / ((Fintype.card ι : ℝ) - 1) := rfl

/-- Nonnegativity of `besselSampleVar` whenever `1 < Fintype.card ι`. -/
theorem besselSampleVar_nonneg (hι : 1 < Fintype.card ι) (x : ι → ℝ) :
    0 ≤ besselSampleVar x := by
  have h1 : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  exact div_nonneg (sampleSumSqDev_nonneg x) (by linarith)

/-- Translation invariance of `besselSampleVar`. -/
theorem besselSampleVar_add_const (x : ι → ℝ) (c : ℝ) :
    besselSampleVar (fun i ↦ x i + c) = besselSampleVar x := by
  simp only [besselSampleVar_apply, sampleSumSqDev_add_const]

/-- Quadratic homogeneity of `besselSampleVar` under scalar multiplication. -/
theorem besselSampleVar_const_mul (a : ℝ) (x : ι → ℝ) :
    besselSampleVar (fun i ↦ a * x i) = a ^ 2 * besselSampleVar x := by
  simp only [besselSampleVar_apply, sampleSumSqDev_const_mul]; ring

/-- Measurability of `besselSampleVar`. -/
@[fun_prop]
lemma measurable_besselSampleVar : Measurable (besselSampleVar : (ι → ℝ) → ℝ) := by
  rw [besselSampleVar_def]
  exact measurable_sampleSumSqDev.div_const _

/-- One-sample Student's $t$-statistic $(\bar{x} - \mu_0) / \sqrt{s^2 / |\iota|}$ for testing
the population mean against $\mu_0$. -/
def oneSampleTStatistic (x : ι → ℝ) (μ₀ : ℝ) : ℝ :=
  (sampleMean x - μ₀) / √(besselSampleVar x / Fintype.card ι)

/-- Unfolding formula for `oneSampleTStatistic`. -/
lemma oneSampleTStatistic_def :
    (oneSampleTStatistic : (ι → ℝ) → ℝ → ℝ) =
      fun x μ₀ ↦ (sampleMean x - μ₀) / √(besselSampleVar x / Fintype.card ι) := rfl

/-- Pointwise evaluation of `oneSampleTStatistic`. -/
@[grind =]
lemma oneSampleTStatistic_apply (x : ι → ℝ) (μ₀ : ℝ) :
    oneSampleTStatistic x μ₀ =
      (sampleMean x - μ₀) / √(besselSampleVar x / Fintype.card ι) := rfl

/-- Two-sided $p$-value of the one-sample Student's $t$-test with $|\iota| - 1$ degrees of
freedom. -/
def oneSampleTPValue (x : ι → ℝ) (μ₀ : ℝ) : ℝ :=
  studentTTwoSidedPValue ((Fintype.card ι : ℝ) - 1) (oneSampleTStatistic x μ₀)

/-- Unfolding formula for `oneSampleTPValue`. -/
lemma oneSampleTPValue_def :
    (oneSampleTPValue : (ι → ℝ) → ℝ → ℝ) =
      fun x μ₀ ↦ studentTTwoSidedPValue ((Fintype.card ι : ℝ) - 1) (oneSampleTStatistic x μ₀) :=
  rfl

/-- Pointwise evaluation of `oneSampleTPValue`. -/
@[grind =]
lemma oneSampleTPValue_apply (x : ι → ℝ) (μ₀ : ℝ) :
    oneSampleTPValue x μ₀ =
      studentTTwoSidedPValue ((Fintype.card ι : ℝ) - 1) (oneSampleTStatistic x μ₀) := rfl

/-- Simultaneous shift invariance of `oneSampleTStatistic` under rotating both the sample
orientations and the reference angle $\mu_0$ by a constant offset $c$. -/
theorem oneSampleTStatistic_add_const (hι : 0 < Fintype.card ι)
    (x : ι → ℝ) (μ₀ c : ℝ) :
    oneSampleTStatistic (fun i ↦ x i + c) (μ₀ + c) = oneSampleTStatistic x μ₀ := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp hι
  rw [oneSampleTStatistic_apply, oneSampleTStatistic_apply, sampleMean_add_const,
    besselSampleVar_add_const, add_sub_add_right_eq_sub]

/-- Centering a one-sample $t$-test at $\mu_0$ reduces to testing the shifted sample $x - \mu_0$
against $0$. -/
theorem oneSampleTStatistic_sub_const (hι : 0 < Fintype.card ι) (x : ι → ℝ) (μ₀ : ℝ) :
    oneSampleTStatistic (fun i ↦ x i - μ₀) 0 = oneSampleTStatistic x μ₀ := by
  simpa [sub_eq_add_neg] using oneSampleTStatistic_add_const hι x μ₀ (-μ₀)

/-- Positive scale invariance of `oneSampleTStatistic` (e.g., invariance under degree-to-radian
conversion). -/
theorem oneSampleTStatistic_const_mul_pos {a : ℝ} (ha : 0 < a) (x : ι → ℝ) (μ₀ : ℝ) :
    oneSampleTStatistic (fun i ↦ a * x i) (a * μ₀) = oneSampleTStatistic x μ₀ := by
  rw [oneSampleTStatistic_apply, oneSampleTStatistic_apply, sampleMean_const_mul,
    besselSampleVar_const_mul, mul_div_assoc, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
    ← mul_sub, mul_div_mul_left _ _ ha.ne']

/-- Shift invariance of `oneSampleTPValue`. -/
theorem oneSampleTPValue_add_const (hι : 0 < Fintype.card ι) (x : ι → ℝ) (μ₀ c : ℝ) :
    oneSampleTPValue (fun i ↦ x i + c) (μ₀ + c) = oneSampleTPValue x μ₀ := by
  rw [oneSampleTPValue_apply, oneSampleTPValue_apply, oneSampleTStatistic_add_const hι]

/-- Positive scale invariance of `oneSampleTPValue`. -/
theorem oneSampleTPValue_const_mul_pos {a : ℝ} (ha : 0 < a) (x : ι → ℝ) (μ₀ : ℝ) :
    oneSampleTPValue (fun i ↦ a * x i) (a * μ₀) = oneSampleTPValue x μ₀ := by
  rw [oneSampleTPValue_apply, oneSampleTPValue_apply, oneSampleTStatistic_const_mul_pos ha]

end SampleStatistic

/-- **Exact Student-$t$ law of `oneSampleTStatistic` under i.i.d. $N(\mu_0, \sigma^2)$ sampling**
for `1 < Fintype.card ι` and `0 < σ`. -/
theorem hasLaw_oneSampleTStatistic_pi_gaussianReal
    {ι : Type*} [Fintype ι] (hι : 1 < Fintype.card ι) (μ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun x : ι → ℝ ↦ oneSampleTStatistic x μ₀)
      (studentTMeasure ((Fintype.card ι : ℝ) - 1))
      (Measure.pi fun _ : ι ↦ gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have hcard_pos : 0 < Fintype.card ι := by omega
  have _ : Nonempty ι := Fintype.card_pos_iff.mp hcard_pos
  let n : ℕ := Fintype.card ι
  let ν : ℝ := (n : ℝ) - 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hcard_pos
  have hν : 0 < ν := by
    have : (1 : ℝ) < n := by exact_mod_cast hι
    dsimp [ν]; linarith
  let P : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩
  let v₀ : ℝ≥0 := ⟨σ ^ 2 / n, by positivity⟩
  let _ : IsProbabilityMeasure (gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal μ₀ v₀) := instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (chiSquaredMeasure ν) :=
    isProbabilityMeasure_chiSquaredMeasure hν.le
  have hm_mean : Measurable (sampleMean : (ι → ℝ) → ℝ) := by
    rw [sampleMean_def]; fun_prop
  have hm_pair : Measurable (fun x : ι → ℝ ↦ (sampleMean x, sampleSumSqDev x / σ ^ 2)) :=
    hm_mean.prodMk (measurable_sampleSumSqDev.div_const _)
  have hjoint : HasLaw (fun x : ι → ℝ ↦ (sampleMean x, sampleSumSqDev x / σ ^ 2))
      ((gaussianReal μ₀ v₀).prod (chiSquaredMeasure ν)) P :=
    ⟨hm_pair.aemeasurable, map_sampleMean_sampleSumSqDev_pi_gaussianReal μ₀ hσ⟩
  have hmean_law : HasLaw (sampleMean : (ι → ℝ) → ℝ) (gaussianReal μ₀ v₀) P :=
    MeasureTheory.measurePreserving_fst.hasLaw.fun_comp hjoint
  let V : (ι → ℝ) → ℝ := fun x ↦ sampleSumSqDev x / σ ^ 2
  have hV : HasLaw V (chiSquaredMeasure ν) P :=
    MeasureTheory.measurePreserving_snd.hasLaw.fun_comp hjoint
  have hind_mv : IndepFun (sampleMean : (ι → ℝ) → ℝ) V P :=
    (indepFun_iff_hasLaw_prodMk_prod hmean_law hV).2 hjoint
  let g : ℝ → ℝ := fun u ↦ (√(n : ℝ) / σ) * (u - μ₀)
  let Z : (ι → ℝ) → ℝ := fun x ↦ g (sampleMean x)
  have hg_map : (gaussianReal μ₀ v₀).map g = gaussianReal 0 1 := by
    have hcomp : g = (fun z : ℝ ↦ (√(n : ℝ) / σ) * z) ∘ (fun u : ℝ ↦ u - μ₀) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
      sub_self, gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.coe_injective
    change (√(n : ℝ) / σ) ^ 2 * (σ ^ 2 / (n : ℝ)) = 1
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hσ.ne', hn_pos.ne']
  have hZ : HasLaw Z (gaussianReal 0 1) P :=
    (HasLaw.mk (by fun_prop) hg_map).fun_comp hmean_law
  have hZV : IndepFun Z V P := by
    change IndepFun (g ∘ sampleMean) (id ∘ V) P
    exact hind_mv.comp (by fun_prop) measurable_id
  refine (hasLaw_studentT_of_gaussian_chiSquared hν hZV hZ hV).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Z, V, g]
  rw [oneSampleTStatistic_apply]
  have hb_nonneg : 0 ≤ besselSampleVar x := besselSampleVar_nonneg hι x
  have hVx : sampleSumSqDev x / σ ^ 2 / ν = besselSampleVar x / σ ^ 2 := by
    rw [besselSampleVar_apply]
    change sampleSumSqDev x / σ ^ 2 / ((n : ℝ) - 1) = sampleSumSqDev x / ((n : ℝ) - 1) / σ ^ 2
    ring
  simp_rw [hVx, Real.sqrt_div hb_nonneg, Real.sqrt_sq hσ.le]
  rcases eq_or_lt_of_le hb_nonneg with hb0 | hb_pos
  · rw [← hb0, Real.sqrt_zero, zero_div, div_zero, zero_div, div_zero]
  · have hsb : √(besselSampleVar x) ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
    have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    change (sampleMean x - μ₀) / (√(besselSampleVar x) / √(n : ℝ)) =
      (√(n : ℝ) / σ) * (sampleMean x - μ₀) / (√(besselSampleVar x) / σ)
    field_simp [hσ.ne', hsb, hsn]

/-- **Exact null Type I error calibration for the one-sample $t$-test** (`1 < Fintype.card ι`,
`0 < σ`, `α ∈ [0, 1]`). -/
theorem measureReal_oneSampleTPValue_le_eq
    {ι : Type*} [Fintype ι] (hι : 1 < Fintype.card ι) (μ₀ : ℝ) {σ α : ℝ} (hσ : 0 < σ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : ι ↦ gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩).real
        {x | oneSampleTPValue x μ₀ ≤ α} = α := by
  have hν : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hι
    linarith
  exact measureReal_studentTTwoSidedPValue_le_eq hν
    (hasLaw_oneSampleTStatistic_pi_gaussianReal hι μ₀ hσ) hα

/-! ### Spike-Sample Helper and Intended-Domain Witnesses -/

/-- A `(m + 1)`-element real sample having `m` coordinates equal to `μ - a` and its final
coordinate equal to `μ + m * a`, giving exact rational sample mean `μ` and standard error `|a|`.
-/
def spikeSample (m : ℕ) (μ a : ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ if i.val < m then μ - a else μ + (m : ℝ) * a

/-- Unfolding formula for `spikeSample`. -/
lemma spikeSample_def (m : ℕ) (μ a : ℝ) :
    spikeSample m μ a = fun i : Fin (m + 1) ↦ if i.val < m then μ - a else μ + (m : ℝ) * a := rfl

/-- Pointwise evaluation of `spikeSample`. -/
@[grind =]
lemma spikeSample_apply (m : ℕ) (μ a : ℝ) (i : Fin (m + 1)) :
    spikeSample m μ a i = if i.val < m then μ - a else μ + (m : ℝ) * a := rfl

private lemma sampleMean_spikeSample (m : ℕ) (μ a : ℝ) :
    sampleMean (spikeSample m μ a) = μ := by
  rw [sampleMean_apply, Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin m, spikeSample m μ a i.castSucc = μ - a := fun i ↦ by
    simp [spikeSample_apply, i.isLt]
  have hlast : spikeSample m μ a (Fin.last m) = μ + (m : ℝ) * a := by
    simp [spikeSample_apply]
  simp_rw [hcast, hlast, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hcard : ((Fintype.card (Fin (m + 1)) : ℕ) : ℝ) = (m : ℝ) + 1 := by
    simp [Nat.cast_add]
  have hne : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [hcard]
  field_simp [hne]
  ring

private lemma besselSampleVar_spikeSample (m : ℕ) (hm : 0 < m) (μ a : ℝ) :
    besselSampleVar (spikeSample m μ a) = ((m : ℝ) + 1) * a ^ 2 := by
  rw [besselSampleVar_apply, sampleSumSqDev_apply, sampleMean_spikeSample, Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin m, (spikeSample m μ a i.castSucc - μ) ^ 2 = a ^ 2 := fun i ↦ by
    simp [spikeSample_apply, i.isLt]
  have hlast : (spikeSample m μ a (Fin.last m) - μ) ^ 2 = ((m : ℝ) * a) ^ 2 := by
    simp [spikeSample_apply]
  simp_rw [hcast, hlast, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hdf : (Fintype.card (Fin (m + 1)) : ℝ) - 1 = (m : ℝ) := by
    simp [Nat.cast_add]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [hdf]
  field_simp [hm_ne]
  ring

private lemma oneSampleTStatistic_spikeSample (m : ℕ) (hm : 0 < m) (μ μ₀ a : ℝ) :
    oneSampleTStatistic (spikeSample m μ a) μ₀ = (μ - μ₀) / |a| := by
  rw [oneSampleTStatistic_apply, sampleMean_spikeSample, besselSampleVar_spikeSample m hm]
  have hcard : (Fintype.card (Fin (m + 1)) : ℝ) = (m : ℝ) + 1 := by
    simp [Nat.cast_add]
  have hne : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [hcard, mul_div_cancel_left₀ _ hne, Real.sqrt_sq_eq_abs]

/-- Concrete $18$-trial stripe-orientation sample (corresponding to the $90^\circ$ crossing-angle
group size $n_2 = 19$ or the $30^\circ/60^\circ$ group size $n_0 = n_1 = 18$), having sample mean
$90.05^\circ$, positive Bessel variance, and $t = 1/10$. -/
def bisectorNormalSample18 : Fin 18 → ℝ :=
  spikeSample 17 (90 + 1 / 20) (1 / 2)

/-- Concrete two-group ANOVA witness on `Fin 18 × Fin 18` modeling maximized objective values
around $C = 1.205$ and $C' = 1.455$ with $F = 25 / 8$ and $\eta^2 = 25 / 297$. -/
theorem table1AnovaWitness30Square :
    let x : Fin 18 → ℝ := spikeSample 17 (1205 / 1000) (1 / 10)
    let y : Fin 18 → ℝ := spikeSample 17 (1455 / 1000) (1 / 10)
    sampleMean x = 1205 / 1000 ∧ sampleMean y = 1455 / 1000 ∧
      0 < anovaWithinSS x y ∧ anovaFStat x y = 25 / 8 ∧ anovaEtaSq x y = 25 / 297 := by
  intro x y
  have hmx : sampleMean x = 1205 / 1000 := sampleMean_spikeSample 17 _ _
  have hmy : sampleMean y = 1455 / 1000 := sampleMean_spikeSample 17 _ _
  have hbx : besselSampleVar x = 18 * (1 / 10 : ℝ) ^ 2 := by
    rw [besselSampleVar_spikeSample 17 (by norm_num)]
    norm_num
  have hby : besselSampleVar y = 18 * (1 / 10 : ℝ) ^ 2 := by
    rw [besselSampleVar_spikeSample 17 (by norm_num)]
    norm_num
  have hssx : sampleSumSqDev x = 17 * (18 * (1 / 10 : ℝ) ^ 2) := by
    rw [besselSampleVar_apply] at hbx
    have hdf : (Fintype.card (Fin 18) : ℝ) - 1 = 17 := by norm_num
    rw [hdf] at hbx
    linarith
  have hssy : sampleSumSqDev y = 17 * (18 * (1 / 10 : ℝ) ^ 2) := by
    rw [besselSampleVar_apply] at hby
    have hdf : (Fintype.card (Fin 18) : ℝ) - 1 = 17 := by norm_num
    rw [hdf] at hby
    linarith
  have hw : anovaWithinSS x y = 612 / 100 := by
    rw [anovaWithinSS_apply, hssx, hssy]; norm_num
  have hF : anovaFStat x y = 25 / 8 := by
    rw [anovaFStat_apply, anovaBetweenSS_eq_mul_sub_sq, pooledSampleVar_apply, hmx, hmy, hssx, hssy]
    norm_num
  have hcard : 2 < Fintype.card (Fin 18) + Fintype.card (Fin 18) := by simp
  have heta : anovaEtaSq x y = 25 / 297 := by
    rw [anovaEtaSq_eq_fStat_div hcard (by rw [hw]; norm_num), hF]
    norm_num
  exact ⟨hmx, hmy, by rw [hw]; norm_num, hF, heta⟩

private lemma beta_nat_add_half (n : ℕ) :
    beta ((n : ℝ) + 1 / 2) (1 / 2) =
      ((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2) * Real.pi := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero, pow_zero, Nat.cast_one,
      one_pow, mul_one, div_one, one_mul, ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one,
      Real.mul_self_sqrt Real.pi_pos.le]
  | succ n ih =>
    have ha : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
    have hab : (n : ℝ) + 1 / 2 + 1 / 2 ≠ 0 := by positivity
    rw [show ((n + 1 : ℕ) : ℝ) + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by push_cast; ring,
      beta_add_one_left ha hab, ih]
    have hfac1 : (((n + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : (((2 * (n + 1)).factorial : ℕ) : ℝ) =
        (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * ((2 * n).factorial : ℝ) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    rw [hfac1, hfac2, pow_succ]
    field_simp [hab, hf1, hf2, h4]
    ring

/-- Intended-domain verification for `bisectorNormalSample18`: the sample mean is $90.05^\circ$
(close to $90^\circ$), the Bessel sample variance is $9 / 2 > 0$, $t = 1/10$, and the two-sided
$p$-value against $\mu_0 = 90^\circ$ exceeds $0.05$ (in fact $p > 9 / 10$). -/
theorem bisectorNormalSample18_props :
    sampleMean bisectorNormalSample18 = 90 + 1 / 20 ∧
      besselSampleVar bisectorNormalSample18 = 9 / 2 ∧
      oneSampleTStatistic bisectorNormalSample18 90 = 1 / 10 ∧
      5 / 100 < oneSampleTPValue bisectorNormalSample18 90 := by
  have hmean : sampleMean bisectorNormalSample18 = 90 + 1 / 20 :=
    sampleMean_spikeSample 17 _ _
  have hvar : besselSampleVar bisectorNormalSample18 = 9 / 2 := by
    rw [bisectorNormalSample18, besselSampleVar_spikeSample 17 (by norm_num)]
    norm_num
  have ht : oneSampleTStatistic bisectorNormalSample18 90 = 1 / 10 := by
    rw [bisectorNormalSample18, oneSampleTStatistic_spikeSample 17 (by norm_num)]
    norm_num
  refine ⟨hmean, hvar, ht, ?_⟩
  rw [oneSampleTPValue_apply, ht]
  have hcard : (Fintype.card (Fin 18) : ℝ) - 1 = 17 := by norm_num
  rw [hcard, studentTTwoSidedPValue_eq_regularizedIncompleteBeta (by norm_num : (0 : ℝ) < 17),
    regularizedIncompleteBeta_symm (by norm_num : (0 : ℝ) < 17 / 2) one_half_pos]
  set y : ℝ := 1 - 17 / (17 + (1 / 10 : ℝ) ^ 2)
  have hy_eq : y = 1 / 1701 := by norm_num [y]
  have hy0 : 0 ≤ y := by rw [hy_eq]; norm_num
  have hy1 : y ≤ 1 := by rw [hy_eq]; norm_num
  have hbeta_val : beta (1 / 2 : ℝ) (17 / 2 : ℝ) = (6435 / 32768 : ℝ) * Real.pi := by
    rw [beta_comm, show (17 / 2 : ℝ) = ((8 : ℕ) : ℝ) + 1 / 2 by norm_num, beta_nat_add_half 8]
    norm_num
  have hbeta_gt : (1 / 2 : ℝ) < beta (1 / 2 : ℝ) (17 / 2 : ℝ) := by
    rw [hbeta_val]
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    linarith
  have hint_le : ∫ t in (0 : ℝ)..y, t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((17 / 2 : ℝ) - 1) ≤
      ∫ t in (0 : ℝ)..y, t ^ ((-1 / 2 : ℝ)) := by
    have hi1 : IntervalIntegrable
        (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((17 / 2 : ℝ) - 1)) volume 0 y :=
      intervalIntegrable_rpow_mul_one_sub_rpow one_half_pos (by norm_num)
        ⟨le_rfl, zero_le_one⟩ ⟨hy0, hy1⟩
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ ((-1 / 2 : ℝ))) volume 0 y :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine intervalIntegral.integral_mono_on hy0 hi1 hi2 fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2.trans hy1
    have hpow : (1 - t) ^ ((17 / 2 : ℝ) - 1) ≤ 1 :=
      Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht0 _) hpow
  have hint_val : ∫ t in (0 : ℝ)..y, t ^ ((-1 / 2 : ℝ)) = 2 * √y := by
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
      ← Real.sqrt_eq_rpow]
    ring
  have hsqrt_lt : √y < 1 / 40 := by
    rw [hy_eq, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hnum_lt : ∫ t in (0 : ℝ)..y, t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((17 / 2 : ℝ) - 1) <
      1 / 20 := by
    linarith [hint_le, hint_val, hsqrt_lt]
  have hrib_lt : regularizedIncompleteBeta (1 / 2 : ℝ) (17 / 2 : ℝ) y < 1 / 10 := by
    rw [regularizedIncompleteBeta_def_of_mem_Icc one_half_pos (by norm_num) ⟨hy0, hy1⟩,
      div_lt_iff₀ (by linarith)]
    linarith
  linarith

end OneSampleTTest

/-! ## Section 4: Exact Even-df Student-$t$ $p$-Values and Table II Witnesses -/

section TableTwoVerification

/-- Closed-form factorial identity
$(k + 1) \, \mathrm{B}(k + 1, 1 / 2) = \frac{4^{k + 1} ((k + 1)!)^2}{(2k + 2)!}$ for all
$k \in \mathbb{N}$. -/
theorem nat_mul_beta_one_half (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * beta ((k + 1 : ℕ) : ℝ) (1 / 2) =
      (4 : ℝ) ^ (k + 1) * (((k + 1).factorial : ℝ) ^ 2) / ((2 * (k + 1)).factorial : ℝ) := by
  induction k with
  | zero =>
    simp only [zero_add, Nat.cast_one, Nat.factorial_one, one_pow, mul_one,
      beta_one_left one_half_pos]
    norm_num
  | succ k ih =>
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hsum : ((k + 1 : ℕ) : ℝ) + (1 / 2 : ℝ) ≠ 0 := by positivity
    have hstep := beta_add_one_left hk1 hsum
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
      push_cast; ring
    rw [hcast, hstep]
    have hmul : (((k + 1 : ℕ) : ℝ) + 1) *
        (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1 / 2) * beta ((k + 1 : ℕ) : ℝ) (1 / 2)) =
        (((k + 1 : ℕ) : ℝ) + 1) / (((k + 1 : ℕ) : ℝ) + 1 / 2) *
          (((k + 1 : ℕ) : ℝ) * beta ((k + 1 : ℕ) : ℝ) (1 / 2)) := by ring
    rw [hmul, ih]
    have hfac1 : (((k + 1 + 1).factorial : ℕ) : ℝ) =
        (((k + 1 : ℕ) : ℝ) + 1) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hfac2 : (((2 * (k + 1 + 1)).factorial : ℕ) : ℝ) =
        (2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) *
          ((2 * (k + 1)).factorial : ℝ) := by
      rw [show 2 * (k + 1 + 1) = (2 * (k + 1) + 1) + 1 by ring,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hf1 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((2 * (k + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2k1 : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have h2k2 : 2 * ((k + 1 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    rw [hfac1, hfac2, pow_succ]
    field_simp [hsum, hf1, hf2, h2k1, h2k2]
    ring

private def halfBetaPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) * x ^ k

/-- **Exact polynomial incomplete-beta identity for integer half-degrees of freedom**:
for every $n \in \mathbb{N}$ and $x \in [0, 1]$,
$$I_x(n + 1, 1 / 2) = 1 - \sqrt{1 - x} \sum_{k=0}^n \frac{(2k)!}{4^k (k!)^2} x^k.$$ -/
theorem regularizedIncompleteBeta_nat_half (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    regularizedIncompleteBeta ((n + 1 : ℕ) : ℝ) (1 / 2) x =
      1 - √(1 - x) * ∑ k ∈ Finset.range (n + 1),
        ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ) ^ 2) * x ^ k := by
  change regularizedIncompleteBeta ((n + 1 : ℕ) : ℝ) (1 / 2) x = 1 - √(1 - x) * halfBetaPoly n x
  have hsqrt : (1 - x) ^ (1 / 2 : ℝ) = √(1 - x) := (Real.sqrt_eq_rpow (1 - x)).symm
  induction n with
  | zero =>
    rw [zero_add, Nat.cast_one, regularizedIncompleteBeta_one_left one_half_pos hx0 hx1,
      halfBetaPoly, Finset.sum_range_one, hsqrt]
    simp
  | succ n ih =>
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by
      push_cast; ring
    have hpoly : halfBetaPoly (n + 1) x = halfBetaPoly n x +
        ((2 * (n + 1)).factorial : ℝ) /
          ((4 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) ^ 2) * x ^ (n + 1) :=
      Finset.sum_range_succ _ (n + 1)
    rw [hcast, regularizedIncompleteBeta_add_one_left hn_pos one_half_pos hx0 hx1, ih, hpoly,
      mul_add, hsqrt, nat_mul_beta_one_half n]
    have hpow : x ^ ((n + 1 : ℕ) : ℝ) = x ^ (n + 1) := Real.rpow_natCast x (n + 1)
    have hf1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((2 * (n + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : (4 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    rw [hpow]
    field_simp [hf1, hf2, h4]
    ring

/-- **Exact closed-form two-sided Student-$t$ $p$-value for $\nu = 16$ degrees of freedom**
(corresponding to $n = 17$ trials for crossing angles $120^\circ, 150^\circ, 180^\circ$). -/
theorem studentTTwoSidedPValue_sixteen_eq (t : ℝ) :
    studentTTwoSidedPValue 16 t =
      1 - (|t| / √(16 + t ^ 2)) * (let x := 16 / (16 + t ^ 2);
        1 + x * (1 / 2 + x * (3 / 8 + x * (5 / 16 + x * (35 / 128 +
          x * (63 / 256 + x * (231 / 1024 + x * (429 / 2048)))))))) := by
  have h16 : (16 : ℝ) / 2 = ((7 + 1 : ℕ) : ℝ) := by norm_num
  set x : ℝ := 16 / (16 + t ^ 2)
  have hden : 0 < 16 + t ^ 2 := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [div_le_one hden]
    linarith [sq_nonneg t]
  rw [studentTTwoSidedPValue_eq_regularizedIncompleteBeta (by norm_num : (0 : ℝ) < 16), h16,
    regularizedIncompleteBeta_nat_half 7 hx0 hx1]
  have h1x : 1 - x = t ^ 2 / (16 + t ^ 2) := by
    dsimp [x]
    field_simp [hden.ne']
    ring
  have hsqrt : √(1 - x) = |t| / √(16 + t ^ 2) := by
    rw [h1x, Real.sqrt_div (sq_nonneg t), Real.sqrt_sq_eq_abs]
  rw [hsqrt]
  congr 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num
  ring

private lemma studentTTwoSidedPValue_sixteen_of_pythagorean
    {p q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hpy : 16 * q ^ 2 + p ^ 2 = r ^ 2) :
    studentTTwoSidedPValue 16 (p / q) =
      1 - (|p| / r) * (let x := 16 * q ^ 2 / r ^ 2;
        1 + x * (1 / 2 + x * (3 / 8 + x * (5 / 16 + x * (35 / 128 +
          x * (63 / 256 + x * (231 / 1024 + x * (429 / 2048)))))))) := by
  rw [studentTTwoSidedPValue_sixteen_eq]
  have h16 : 16 + (p / q) ^ 2 = (r / q) ^ 2 := by
    field_simp [hq.ne']
    linarith
  have hsqrt : √(16 + (p / q) ^ 2) = r / q := by
    rw [h16, Real.sqrt_sq (div_pos hr hq).le]
  have hx : 16 / (16 + (p / q) ^ 2) = 16 * q ^ 2 / r ^ 2 := by
    rw [h16]
    field_simp [hq.ne', hr.ne']
  have habs : |p / q| / (r / q) = |p| / r := by
    rw [abs_div, abs_of_pos hq]
    field_simp [hq.ne', hr.ne']
  rw [hsqrt, hx, habs]

/-- Explicit $17$-trial sample achieving $t = 1.747$ against $\mu_0 = 90^\circ$ (matching the
$180^\circ$ sinusoidal Nelder--Mead one-sample $t$-statistic). -/
def errata180SineNMSample : Fin 17 → ℝ :=
  spikeSample 16 (90 + 1747 / 1000) 1

/-- Exact one-sample $t$-statistic $t = 1.747$ for `errata180SineNMSample` against
$\mu_0 = 90^\circ$. -/
theorem oneSampleTStatistic_errata180SineNMSample :
    oneSampleTStatistic errata180SineNMSample 90 = 1747 / 1000 := by
  rw [errata180SineNMSample, oneSampleTStatistic_spikeSample 16 (by norm_num)]
  norm_num

/-- **Two-sided $p$-value bounds for the $180^\circ$ sinusoidal Nelder--Mead entry**: for every
$t \in [1.7465, 1.7475]$ (rounding to $1.747$), the exact two-sided Student-$t$ $p$-value with
$\nu = 16$ lies strictly in $(0.099, 0.101)$ (approximately $0.100$, rather than the printed
$0.01$, and above the $0.05$ significance level). -/
theorem errata_table2_180_sineNM_pvalue_bounds :
    ∀ t ∈ Set.Icc (17465 / 10000 : ℝ) (17475 / 10000),
      99 / 1000 < studentTTwoSidedPValue 16 t ∧ studentTTwoSidedPValue 16 t < 101 / 1000 := by
  have hp1 : studentTTwoSidedPValue 16 (1729 / 990) < 101 / 1000 := by
    rw [studentTTwoSidedPValue_sixteen_of_pythagorean (r := 4321)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hp2 : (99 / 1000 : ℝ) < studentTTwoSidedPValue 16 (6549 / 3745) := by
    rw [studentTTwoSidedPValue_sixteen_of_pythagorean (r := 16349)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  intro t ht
  have h1 : studentTTwoSidedPValue 16 t ≤ studentTTwoSidedPValue 16 (1729 / 990) := by
    rw [studentTTwoSidedPValue_le_iff_abs_le (by norm_num : (0 : ℝ) < 16)]
    rw [abs_of_pos (by norm_num), abs_of_pos (by linarith [ht.1])]
    linarith [ht.1]
  have h2 : studentTTwoSidedPValue 16 (6549 / 3745) ≤ studentTTwoSidedPValue 16 t := by
    rw [studentTTwoSidedPValue_le_iff_abs_le (by norm_num : (0 : ℝ) < 16)]
    rw [abs_of_pos (by linarith [ht.1]), abs_of_pos (by norm_num)]
    linarith [ht.2]
  exact ⟨lt_of_lt_of_le hp2 h2, lt_of_le_of_lt h1 hp1⟩

/-- Sample-level verification for `errata180SineNMSample`: its two-sided $p$-value against
$\mu_0 = 90^\circ$ lies in $(0.099, 0.101)$, strictly exceeds $0.05$, and differs from $0.01$. -/
theorem errata_table2_180_sineNM_sample_pvalue :
    99 / 1000 < oneSampleTPValue errata180SineNMSample 90 ∧
      oneSampleTPValue errata180SineNMSample 90 < 101 / 1000 ∧
      5 / 100 < oneSampleTPValue errata180SineNMSample 90 ∧
      oneSampleTPValue errata180SineNMSample 90 ≠ 1 / 100 := by
  have hcard : (Fintype.card (Fin 17) : ℝ) - 1 = 16 := by norm_num
  rw [oneSampleTPValue_apply, hcard, oneSampleTStatistic_errata180SineNMSample]
  have hb := errata_table2_180_sineNM_pvalue_bounds (1747 / 1000) ⟨by norm_num, by norm_num⟩
  exact ⟨hb.1, hb.2, by linarith [hb.1], by linarith [hb.1]⟩

/-- Explicit $17$-trial sample achieving $t = -2.204$ against $\mu_0 = 90^\circ$ (matching the
$120^\circ$ sinusoidal Simulated Annealing one-sample $t$-statistic). -/
def errata120SineSASample : Fin 17 → ℝ :=
  spikeSample 16 (90 - 2204 / 1000) (-1)

/-- Exact one-sample $t$-statistic $t = -2.204$ for `errata120SineSASample` against
$\mu_0 = 90^\circ$. -/
theorem oneSampleTStatistic_errata120SineSASample :
    oneSampleTStatistic errata120SineSASample 90 = -2204 / 1000 := by
  rw [errata120SineSASample, oneSampleTStatistic_spikeSample 16 (by norm_num)]
  norm_num

/-- **Two-sided $p$-value significance for the $120^\circ$ sinusoidal Simulated Annealing entry**:
for every $t \in [-2.2045, -2.2035]$ (rounding to $-2.204$), the exact two-sided Student-$t$
$p$-value with $\nu = 16$ lies strictly in $(0.042, 0.044) \subset (0, 0.05)$, confirming
statistical significance at the $0.05$ level. -/
theorem errata_table2_120_sineSA_significant :
    ∀ t ∈ Set.Icc (-22045 / 10000 : ℝ) (-22035 / 10000),
      42 / 1000 < studentTTwoSidedPValue 16 t ∧ studentTTwoSidedPValue 16 t < 44 / 1000 := by
  have hp1 : studentTTwoSidedPValue 16 (315 / 143) < 44 / 1000 := by
    rw [studentTTwoSidedPValue_sixteen_of_pythagorean (r := 653)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hp2 : (42 / 1000 : ℝ) < studentTTwoSidedPValue 16 (2425 / 1098) := by
    rw [studentTTwoSidedPValue_sixteen_of_pythagorean (r := 5017)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  intro t ht
  have ht_neg : t < 0 := by linarith [ht.2]
  have h1 : studentTTwoSidedPValue 16 t ≤ studentTTwoSidedPValue 16 (315 / 143) := by
    rw [studentTTwoSidedPValue_le_iff_abs_le (by norm_num : (0 : ℝ) < 16)]
    rw [abs_of_pos (by norm_num), abs_of_neg ht_neg]
    linarith [ht.2]
  have h2 : studentTTwoSidedPValue 16 (2425 / 1098) ≤ studentTTwoSidedPValue 16 t := by
    rw [studentTTwoSidedPValue_le_iff_abs_le (by norm_num : (0 : ℝ) < 16)]
    rw [abs_of_neg ht_neg, abs_of_pos (by norm_num)]
    linarith [ht.1]
  exact ⟨lt_of_lt_of_le hp2 h2, lt_of_le_of_lt h1 hp1⟩

/-- Sample-level verification for `errata120SineSASample`: its two-sided $p$-value against
$\mu_0 = 90^\circ$ lies in $(0.042, 0.044)$ and is strictly below the $0.05$ threshold. -/
theorem errata_table2_120_sineSA_sample_pvalue :
    42 / 1000 < oneSampleTPValue errata120SineSASample 90 ∧
      oneSampleTPValue errata120SineSASample 90 < 44 / 1000 ∧
      oneSampleTPValue errata120SineSASample 90 < 5 / 100 := by
  have hcard : (Fintype.card (Fin 17) : ℝ) - 1 = 16 := by norm_num
  rw [oneSampleTPValue_apply, hcard, oneSampleTStatistic_errata120SineSASample]
  have hb := errata_table2_120_sineSA_significant (-2204 / 1000) ⟨by norm_num, by norm_num⟩
  exact ⟨hb.1, hb.2, by linarith [hb.2]⟩

end TableTwoVerification

end

end Papers.arxiv_2404_16410
