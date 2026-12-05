module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelia Dragazi, Shuaiqiang Liu, Antonis
   Papapantoleon, "Improved model-free bounds for multi-asset options using option-implied
   information and deep learning", arXiv:2404.02343 (v1), https://arxiv.org/abs/2404.02343.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02343.Experiments1

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.FinCases

/-!
# Six-Asset Basket Option Benchmark and Experiment 2

This module formalizes the six-asset Gaussian benchmark model, positive semidefiniteness of the
six-asset correlation and covariance matrices, the nine option-implied information cases of
Experiment 2 (call-on-min, call-on-max, five-asset sub-basket calls, and two-asset put-on-min
options), the complete Experiment 2 superhedging bound lattice comparing additional versus
relevant option information, and a solved six-asset market witness where five-asset sub-basket
calls alone recover the exact reference price while strictly improving on the marginal-only bound,
in Lean 4 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_02343.exp2InitialPrices`, `exp2Maturity`, `exp2Volatilities`,
  `exp2CorrelationMatrix`, `exp2CovarianceMatrix`, `exp2GaussianMeasure`, and
  `instIsProbabilityMeasureExp2Gaussian`.
* `Papers.arxiv_2404_02343.posSemidef_exp2CorrelationMatrix`,
  `posSemidef_exp2CovarianceMatrix`, and `covariance_and_variance_eval_exp2`.
* `Papers.arxiv_2404_02343.Exp2Instrument`, `exp2OptionPayoff`, `exp2TargetPayoff`,
  `exp2CaseOptions`, `card_exp2CaseOptions`, and `exp2CaseBound`.
* `Papers.arxiv_2404_02343.exp2CaseBound_zero_eq_base`,
  `exp2CaseBound_chain_additional`, `exp2CaseBound_chain_relevant`, and
  `exp2CaseBound_cross_lattice`.
* `Papers.arxiv_2404_02343.sixAssetRefMeasure`, `sixAssetTargetPayoff`, and
  `sixAssetRelevantBasketWitness`.

## Source correspondence

Formalizes Subsection 5.2 (`\label{E20}`–`\label{E23}`, `\label{E24}`–`\label{E28}`) of
`main.tex` (`arXiv:2404.02343v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Matrix NNReal Pointwise ProbabilityTheory Topology

noncomputable section

namespace Papers.arxiv_2404_02343

/-! ### Six-Asset Gaussian Benchmark Parameters and Positive Semidefiniteness -/

/-- Initial asset price vector `S_0 = (10, 10, 10, 10, 10, 10)` in Experiment 2. -/
def exp2InitialPrices : Fin 6 → ℝ := fun _ ↦ 10

/-- Option maturity `T = 1.5` years in Experiment 2. -/
def exp2Maturity : ℝ := 3 / 2

/-- Volatility vector `σ = (0.3, 0.4, 0.5, 0.35, 0.45, 0.55)` in Experiment 2. -/
def exp2Volatilities : Fin 6 → ℝ := ![3 / 10, 4 / 10, 5 / 10, 7 / 20, 9 / 20, 11 / 20]

/-- Six-by-six asset correlation matrix `ρ` in Experiment 2. -/
def exp2CorrelationMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 45 / 100 | 0, 2 => 35 / 100
    | 0, 3 => 44 / 100 | 0, 4 => 50 / 100 | 0, 5 => 30 / 100
    | 1, 0 => 45 / 100 | 1, 1 => 1 | 1, 2 => 38 / 100
    | 1, 3 => 36 / 100 | 1, 4 => 41 / 100 | 1, 5 => 43 / 100
    | 2, 0 => 35 / 100 | 2, 1 => 38 / 100 | 2, 2 => 1
    | 2, 3 => 44 / 100 | 2, 4 => 32 / 100 | 2, 5 => 42 / 100
    | 3, 0 => 44 / 100 | 3, 1 => 36 / 100 | 3, 2 => 44 / 100
    | 3, 3 => 1 | 3, 4 => 46 / 100 | 3, 5 => 29 / 100
    | 4, 0 => 50 / 100 | 4, 1 => 41 / 100 | 4, 2 => 32 / 100
    | 4, 3 => 46 / 100 | 4, 4 => 1 | 4, 5 => 60 / 100
    | 5, 0 => 30 / 100 | 5, 1 => 43 / 100 | 5, 2 => 42 / 100
    | 5, 3 => 29 / 100 | 5, 4 => 60 / 100 | 5, 5 => 1

/-- Covariance matrix `Σ_{ij} = T * σ_i * σ_j * ρ_{ij}` in Experiment 2. -/
def exp2CovarianceMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ exp2Maturity * exp2Volatilities i * exp2Volatilities j *
    exp2CorrelationMatrix i j

/-- Positive semidefiniteness of `exp2CorrelationMatrix` via exact rational `LDLᵀ` squares. -/
theorem posSemidef_exp2CorrelationMatrix : exp2CorrelationMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [exp2CorrelationMatrix]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_six]
    dsimp only [exp2CorrelationMatrix, Matrix.of_apply, Fin.isValue]
    have hsq :
        x 0 * (1 * x 0 + 45 / 100 * x 1 + 35 / 100 * x 2 + 44 / 100 * x 3 + 50 / 100 * x 4 +
            30 / 100 * x 5) +
          x 1 * (45 / 100 * x 0 + 1 * x 1 + 38 / 100 * x 2 + 36 / 100 * x 3 + 41 / 100 * x 4 +
            43 / 100 * x 5) +
          x 2 * (35 / 100 * x 0 + 38 / 100 * x 1 + 1 * x 2 + 44 / 100 * x 3 + 32 / 100 * x 4 +
            42 / 100 * x 5) +
          x 3 * (44 / 100 * x 0 + 36 / 100 * x 1 + 44 / 100 * x 2 + 1 * x 3 + 46 / 100 * x 4 +
            29 / 100 * x 5) +
          x 4 * (50 / 100 * x 0 + 41 / 100 * x 1 + 32 / 100 * x 2 + 46 / 100 * x 3 + 1 * x 4 +
            60 / 100 * x 5) +
          x 5 * (30 / 100 * x 0 + 43 / 100 * x 1 + 42 / 100 * x 2 + 29 / 100 * x 3 +
            60 / 100 * x 4 + 1 * x 5) =
        (x 0 + 9 / 20 * x 1 + 7 / 20 * x 2 + 11 / 25 * x 3 + 1 / 2 * x 4 + 3 / 10 * x 5) ^ 2 +
          (319 / 400 : ℝ) * (x 1 + 89 / 319 * x 2 + 324 / 1595 * x 3 + 74 / 319 * x 4 +
            118 / 319 * x 5) ^ 2 +
          (6503 / 7975 : ℝ) * (x 2 + 9602 / 32515 * x 3 + 2979 / 26012 * x 4 +
            7423 / 26012 * x 5) ^ 2 +
          (2854739 / 4064375 : ℝ) * (x 3 + 710625 / 2854739 * x 4 +
            477285 / 11418956 * x 5) ^ 2 +
          (745505437 / 1141895600 : ℝ) * (x 4 + 396934469 / 745505437 * x 5) ^ 2 +
          (163464360239 / 298202174800 : ℝ) * x 5 ^ 2 := by ring
    rw [hsq]; positivity

/-- Positive semidefiniteness of `exp2CovarianceMatrix`. -/
theorem posSemidef_exp2CovarianceMatrix : exp2CovarianceMatrix.PosSemidef :=
  posSemidef_covariance_of_correlation (by norm_num [exp2Maturity]) exp2Volatilities
    posSemidef_exp2CorrelationMatrix

/-- Six-asset Gaussian benchmark measure for Experiment 2 centered at `exp2InitialPrices`. -/
def exp2GaussianMeasure : Measure (Fin 6 → ℝ) :=
  gaussianBenchmarkMeasure ((EuclideanSpace.equiv (Fin 6) ℝ).symm exp2InitialPrices)
    exp2CovarianceMatrix

/-- `exp2GaussianMeasure` is a Borel probability measure on `Fin 6 → ℝ`. -/
instance instIsProbabilityMeasureExp2Gaussian : IsProbabilityMeasure exp2GaussianMeasure :=
  instIsProbabilityMeasureGaussianBenchmark _ _

/-- `exp2GaussianMeasure` belongs to `consistentMeasures` for its generated marginals and prices. -/
theorem exp2GaussianMeasure_mem_consistentMeasures {ι : Type*} (φ : ι → (Fin 6 → ℝ) →ᵇ ℝ) :
    exp2GaussianMeasure ∈
      consistentMeasures (benchmarkMarginals exp2GaussianMeasure) φ
        (fun i ↦ ∫ x, φ i x ∂exp2GaussianMeasure) :=
  mem_consistentMeasures_benchmarkMarginals exp2GaussianMeasure φ

/-- Coordinate covariances and variances of `multivariateGaussian` for Experiment 2. -/
theorem covariance_and_variance_eval_exp2 (μ : EuclideanSpace ℝ (Fin 6)) (i j : Fin 6) :
    cov[fun x ↦ x i, fun x ↦ x j;
      ProbabilityTheory.multivariateGaussian μ exp2CorrelationMatrix] =
      exp2CorrelationMatrix i j ∧
    cov[fun x ↦ x i, fun x ↦ x j;
      ProbabilityTheory.multivariateGaussian μ exp2CovarianceMatrix] = exp2CovarianceMatrix i j ∧
    Var[fun x ↦ x i; ProbabilityTheory.multivariateGaussian μ exp2CovarianceMatrix] =
      exp2Maturity * exp2Volatilities i ^ 2 := by
  refine ⟨ProbabilityTheory.covariance_eval_multivariateGaussian posSemidef_exp2CorrelationMatrix
    i j, ProbabilityTheory.covariance_eval_multivariateGaussian posSemidef_exp2CovarianceMatrix i j,
    ?_⟩
  rw [ProbabilityTheory.variance_eval_multivariateGaussian posSemidef_exp2CovarianceMatrix i]
  have hdiag : exp2CorrelationMatrix i i = 1 := by fin_cases i <;> rfl
  simp only [exp2CovarianceMatrix, Matrix.of_apply, hdiag, mul_one]; ring

/-! ### Experiment 2 Option Families, Information Hierarchies, and Bound Lattice -/

/-- Traded derivative instruments in Experiment 2: six-asset call-on-min and call-on-max options,
five-asset sub-basket calls on three asset groups, and two-asset put-on-min options on three
disjoint asset pairs, each across eight strike prices. -/
inductive Exp2Instrument : Type
  | callOnMin6 (k : Fin 8)
  | callOnMax6 (k : Fin 8)
  | basket5 (g : Fin 3) (k : Fin 8)
  | putOnMin2 (g : Fin 3) (k : Fin 8)
  deriving DecidableEq

/-- Strike grid `{6.5, 7.5, 8.5, 9.5, 10.5, 11.5, 12.5, 13.5}` for 6-asset min/max calls. -/
def exp2CallMinMaxStrike (k : Fin 8) : ℝ := (13 + 2 * (k : ℝ)) / 2

/-- Strike grid `{6.6, 7.6, 8.6, 9.6, 10.6, 11.6, 12.6, 13.6}` for 5-asset sub-basket calls. -/
def exp2Basket5Strike (k : Fin 8) : ℝ := (33 + 5 * (k : ℝ)) / 5

/-- Strike grid `{6.75, 7.75, 8.75, 9.75, 10.75, 11.75, 12.75, 13.75}` for 2-asset put-on-min. -/
def exp2PutMin2Strike (k : Fin 8) : ℝ := (27 + 4 * (k : ℝ)) / 4

/-- Five-asset subsets `{0,1,2,3,4}`, `{1,2,3,4,5}`, and `{0,1,2,4,5}` in Experiment 2. -/
def exp2Basket5Assets : Fin 3 → Finset (Fin 6)
  | 0 => {0, 1, 2, 3, 4}
  | 1 => {1, 2, 3, 4, 5}
  | 2 => {0, 1, 2, 4, 5}

/-- Two-asset pairs `{0,1}`, `{2,3}`, and `{4,5}` for put-on-min options in Experiment 2. -/
def exp2PutMin2Assets : Fin 3 → Finset (Fin 6)
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => {4, 5}

private lemma exp2PutMin2Assets_nonempty (g : Fin 3) : (exp2PutMin2Assets g).Nonempty := by
  fin_cases g <;> decide

/-- Bounded capped payoff in `(Fin 6 → ℝ) →ᵇ ℝ` for an Experiment 2 instrument. -/
def exp2OptionPayoff (M : ℝ) (hM : 0 ≤ M) : Exp2Instrument → (Fin 6 → ℝ) →ᵇ ℝ
  | .callOnMin6 k => cappedCallOnMin Finset.univ ⟨0, by decide⟩ (exp2CallMinMaxStrike k) M hM
  | .callOnMax6 k => cappedCallOnMax Finset.univ ⟨0, by decide⟩ (exp2CallMinMaxStrike k) M hM
  | .basket5 g k => cappedBasketCall (exp2Basket5Assets g) (exp2Basket5Strike k) M hM
  | .putOnMin2 g k => cappedPutOnMin (exp2PutMin2Assets g) (exp2PutMin2Assets_nonempty g)
      (exp2PutMin2Strike k) M hM

/-- Target 6-asset basket call payoff `((1/6) ∑_{j=0}^5 x_j - K)^+` capped at `M`. -/
def exp2TargetPayoff (K M : ℝ) (hM : 0 ≤ M) : (Fin 6 → ℝ) →ᵇ ℝ :=
  cappedBasketCall Finset.univ K M hM

private def exp2CallOnMinSet : Finset Exp2Instrument := Finset.univ.image .callOnMin6
private def exp2CallOnMaxSet : Finset Exp2Instrument := Finset.univ.image .callOnMax6
private def exp2Basket5Set : Finset Exp2Instrument :=
  (Finset.univ ×ˢ Finset.univ).image fun p : Fin 3 × Fin 8 ↦ .basket5 p.1 p.2
private def exp2PutOnMin2Set : Finset Exp2Instrument :=
  (Finset.univ ×ˢ Finset.univ).image fun p : Fin 3 × Fin 8 ↦ .putOnMin2 p.1 p.2

/-- Traded option sets for the nine Experiment 2 information cases indexed by `Fin 9`. -/
def exp2CaseOptions : Fin 9 → Finset Exp2Instrument
  | 0 => ∅
  | 1 => exp2CallOnMinSet
  | 2 => exp2CallOnMinSet ∪ exp2CallOnMaxSet
  | 3 => exp2CallOnMinSet ∪ exp2CallOnMaxSet ∪ exp2Basket5Set
  | 4 => exp2PutOnMin2Set
  | 5 => exp2PutOnMin2Set ∪ exp2CallOnMinSet
  | 6 => exp2PutOnMin2Set ∪ exp2CallOnMinSet ∪ exp2CallOnMaxSet
  | 7 => exp2PutOnMin2Set ∪ exp2CallOnMinSet ∪ exp2CallOnMaxSet ∪ exp2Basket5Set
  | 8 => exp2Basket5Set

/-- Exact option counts `0, 8, 16, 40, 24, 32, 40, 64, 24` across the nine Experiment 2 cases. -/
theorem card_exp2CaseOptions :
    (fun c : Fin 9 ↦ (exp2CaseOptions c).card) = ![0, 8, 16, 40, 24, 32, 40, 64, 24] := by
  ext c; fin_cases c <;> decide

/-- Model-free superhedging upper bound in Experiment 2 case `c : Fin 9` under `μ_ref`. -/
def exp2CaseBound (μ_ref : Measure (Fin 6 → ℝ)) (M : ℝ) (hM : 0 ≤ M) (c : Fin 9)
    (f : (Fin 6 → ℝ) →ᵇ ℝ) : ℝ :=
  superhedgingPrice (benchmarkMarginals μ_ref)
    (fun i : ↥(exp2CaseOptions c) ↦ exp2OptionPayoff M hM i.1)
    (fun i : ↥(exp2CaseOptions c) ↦ ∫ x, exp2OptionPayoff M hM i.1 x ∂μ_ref) f

/-- Case `0` of `exp2CaseBound` coincides with the marginal-only six-asset base bound. -/
theorem exp2CaseBound_zero_eq_base (μ_ref : Measure (Fin 6 → ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (f : (Fin 6 → ℝ) →ᵇ ℝ) :
    exp2CaseBound μ_ref M hM 0 f =
      superhedgingPrice (benchmarkMarginals μ_ref) (Empty.elim : Empty → (Fin 6 → ℝ) →ᵇ ℝ)
        Empty.elim f := by
  unfold exp2CaseBound
  exact superhedgingPrice_empty_finset_eq _ (exp2OptionPayoff M hM)
    (fun i ↦ ∫ x, exp2OptionPayoff M hM i x ∂μ_ref) f

private lemma ref_le_exp2CaseBound (μ_ref : Measure (Fin 6 → ℝ)) [IsProbabilityMeasure μ_ref]
    (M : ℝ) (hM : 0 ≤ M) (c : Fin 9) (f : (Fin 6 → ℝ) →ᵇ ℝ) :
    ∫ x, f x ∂μ_ref ≤ exp2CaseBound μ_ref M hM c f := by
  unfold exp2CaseBound
  exact reference_le_superhedgingPrice (by decide) _ _ _ f μ_ref
    (mem_consistentMeasures_benchmarkMarginals μ_ref _)

private lemma exp2CaseBound_le_of_subset (μ_ref : Measure (Fin 6 → ℝ))
    [IsProbabilityMeasure μ_ref] (M : ℝ) (hM : 0 ≤ M) {c₁ c₂ : Fin 9}
    (hsub : exp2CaseOptions c₁ ⊆ exp2CaseOptions c₂) (f : (Fin 6 → ℝ) →ᵇ ℝ) :
    exp2CaseBound μ_ref M hM c₂ f ≤ exp2CaseBound μ_ref M hM c₁ f := by
  unfold exp2CaseBound
  exact superhedgingPrice_anti_of_subset (by decide) hsub (benchmarkMarginals μ_ref)
    (exp2OptionPayoff M hM) (fun i ↦ ∫ x, exp2OptionPayoff M hM i x ∂μ_ref)
    (noArbitrage_of_mem_consistentMeasures
      (mem_consistentMeasures_benchmarkMarginals μ_ref
        (fun i : ↥(exp2CaseOptions c₂) ↦ exp2OptionPayoff M hM i.1))) f

/-- Additional-information monotonicity chain `ref ≤ Case 3 ≤ Case 2 ≤ Case 1 ≤ Base` in
Experiment 2. -/
theorem exp2CaseBound_chain_additional (μ_ref : Measure (Fin 6 → ℝ)) [IsProbabilityMeasure μ_ref]
    (M : ℝ) (hM : 0 ≤ M) (f : (Fin 6 → ℝ) →ᵇ ℝ) :
    ∫ x, f x ∂μ_ref ≤ exp2CaseBound μ_ref M hM 3 f ∧
    exp2CaseBound μ_ref M hM 3 f ≤ exp2CaseBound μ_ref M hM 2 f ∧
    exp2CaseBound μ_ref M hM 2 f ≤ exp2CaseBound μ_ref M hM 1 f ∧
    exp2CaseBound μ_ref M hM 1 f ≤ exp2CaseBound μ_ref M hM 0 f :=
  ⟨ref_le_exp2CaseBound μ_ref M hM 3 f,
    exp2CaseBound_le_of_subset μ_ref M hM (fun _ hx ↦ by simp [exp2CaseOptions] at hx ⊢; tauto) f,
    exp2CaseBound_le_of_subset μ_ref M hM (fun _ hx ↦ by simp [exp2CaseOptions] at hx ⊢; tauto) f,
    exp2CaseBound_le_of_subset μ_ref M hM (Finset.empty_subset _) f⟩

/-- Gradual-information monotonicity chain `ref ≤ Case 7 ≤ Case 6 ≤ Case 5 ≤ Case 4 ≤ Base` in
Experiment 2. -/
theorem exp2CaseBound_chain_relevant (μ_ref : Measure (Fin 6 → ℝ)) [IsProbabilityMeasure μ_ref]
    (M : ℝ) (hM : 0 ≤ M) (f : (Fin 6 → ℝ) →ᵇ ℝ) :
    ∫ x, f x ∂μ_ref ≤ exp2CaseBound μ_ref M hM 7 f ∧
    exp2CaseBound μ_ref M hM 7 f ≤ exp2CaseBound μ_ref M hM 6 f ∧
    exp2CaseBound μ_ref M hM 6 f ≤ exp2CaseBound μ_ref M hM 5 f ∧
    exp2CaseBound μ_ref M hM 5 f ≤ exp2CaseBound μ_ref M hM 4 f ∧
    exp2CaseBound μ_ref M hM 4 f ≤ exp2CaseBound μ_ref M hM 0 f :=
  ⟨ref_le_exp2CaseBound μ_ref M hM 7 f,
    exp2CaseBound_le_of_subset μ_ref M hM (fun _ hx ↦ by simp [exp2CaseOptions] at hx ⊢; tauto) f,
    exp2CaseBound_le_of_subset μ_ref M hM (fun _ hx ↦ by simp [exp2CaseOptions] at hx ⊢; tauto) f,
    exp2CaseBound_le_of_subset μ_ref M hM (fun _ hx ↦ by simp [exp2CaseOptions] at hx ⊢; tauto) f,
    exp2CaseBound_le_of_subset μ_ref M hM (Finset.empty_subset _) f⟩

/-- Complete cross-chain ordering in Experiment 2, including `Case 5 ≤ Case 1`, `Case 6 ≤ Case 2`,
and `ref ≤ Case 7 ≤ Case 3 ≤ Case 8 ≤ Base` comparing full information (`Case 7`), intermediate
information (`Case 3`), and relevant sub-basket information only (`Case 8`). -/
theorem exp2CaseBound_cross_lattice (μ_ref : Measure (Fin 6 → ℝ)) [IsProbabilityMeasure μ_ref]
    (M : ℝ) (hM : 0 ≤ M) (f : (Fin 6 → ℝ) →ᵇ ℝ) :
    exp2CaseBound μ_ref M hM 5 f ≤ exp2CaseBound μ_ref M hM 1 f ∧
    exp2CaseBound μ_ref M hM 6 f ≤ exp2CaseBound μ_ref M hM 2 f ∧
    ∫ x, f x ∂μ_ref ≤ exp2CaseBound μ_ref M hM 7 f ∧
    exp2CaseBound μ_ref M hM 7 f ≤ exp2CaseBound μ_ref M hM 3 f ∧
    exp2CaseBound μ_ref M hM 3 f ≤ exp2CaseBound μ_ref M hM 8 f ∧
    exp2CaseBound μ_ref M hM 8 f ≤ exp2CaseBound μ_ref M hM 0 f :=
  ⟨exp2CaseBound_le_of_subset μ_ref M hM (fun _ hx ↦ by simp [exp2CaseOptions] at hx ⊢; tauto) f,
    exp2CaseBound_le_of_subset μ_ref M hM (fun _ hx ↦ by simp [exp2CaseOptions] at hx ⊢; tauto) f,
    ref_le_exp2CaseBound μ_ref M hM 7 f,
    exp2CaseBound_le_of_subset μ_ref M hM (fun _ hx ↦ by simp [exp2CaseOptions] at hx ⊢; tauto) f,
    exp2CaseBound_le_of_subset μ_ref M hM (fun _ hx ↦ by simp [exp2CaseOptions] at hx ⊢; tauto) f,
    exp2CaseBound_le_of_subset μ_ref M hM (Finset.empty_subset _) f⟩

/-! ### Solved Six-Asset Relevant-Information Basket Witness -/

private def sixAssetRefPts : Fin 2 → Fin 6 → ℝ
  | 0 => ![12, 12, 12, 12, 12, 8]
  | 1 => ![8, 8, 8, 8, 8, 12]

/-- Six-asset discrete reference probability measure on `{8, 12}^6` with `twoPointMarginal` on
every asset. -/
def sixAssetRefMeasure : Measure (Fin 6 → ℝ) :=
  ∑ k : Fin 2, ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (sixAssetRefPts k)

private lemma sixAssetRefMeasure_mem_base :
    sixAssetRefMeasure ∈ consistentMeasures (fun _ : Fin 6 ↦ twoPointMarginal)
      (Empty.elim : Empty → (Fin 6 → ℝ) →ᵇ ℝ) Empty.elim :=
  mem_consistentMeasures_twoPoint_dirac (fun _ ↦ 1 / 2) sixAssetRefPts _ Empty.elim
    (by norm_num [Fin.sum_univ_two])
    (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [sixAssetRefPts])
    (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, sixAssetRefPts])
    (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, sixAssetRefPts])
    fun i ↦ i.elim

/-- `sixAssetRefMeasure` is a Borel probability measure on `Fin 6 → ℝ`. -/
instance instIsProbabilityMeasureSixAssetRef : IsProbabilityMeasure sixAssetRefMeasure :=
  sixAssetRefMeasure_mem_base.1

/-- Every coordinate marginal of `sixAssetRefMeasure` equals `twoPointMarginal`. -/
theorem benchmarkMarginals_sixAssetRefMeasure :
    benchmarkMarginals sixAssetRefMeasure = fun _ ↦ twoPointMarginal := by
  ext j : 1; rw [benchmarkMarginals_apply]; exact sixAssetRefMeasure_mem_base.2.1 j

/-- Target six-asset basket call option `((1/6) ∑_{j=0}^5 x_j - 11)^+` capped at `10`. -/
def sixAssetTargetPayoff : (Fin 6 → ℝ) →ᵇ ℝ :=
  exp2TargetPayoff 11 10 (by norm_num)

private lemma sixAssetTargetPayoff_eval (x : Fin 6 → ℝ) :
    sixAssetTargetPayoff x =
      min 10 (max ((x 0 + x 1 + x 2 + x 3 + x 4 + x 5) / 6 - 11) 0) := by
  simp only [sixAssetTargetPayoff, exp2TargetPayoff, cappedBasketCall_apply,
    basketCallPayoff_apply, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_six]

private lemma exp2Basket5_one_eval (k : Fin 8) (x : Fin 6 → ℝ) :
    exp2OptionPayoff 10 (by norm_num) (.basket5 1 k) x =
      min 10 (max ((x 1 + x 2 + x 3 + x 4 + x 5) / 5 - exp2Basket5Strike k) 0) := by
  have hsum : ∑ j ∈ exp2Basket5Assets 1, x j = x 1 + x 2 + x 3 + x 4 + x 5 := by
    have heq : exp2Basket5Assets 1 = ({1, 2, 3, 4, 5} : Finset (Fin 6)) := rfl
    rw [heq]; simp [add_assoc]
  have hcard : ((exp2Basket5Assets 1).card : ℝ) = 5 := by
    have hc : (exp2Basket5Assets 1).card = 5 := by decide
    exact_mod_cast hc
  simp only [exp2OptionPayoff, cappedBasketCall_apply, basketCallPayoff_apply, hsum, hcard]

private def sixAssetPenaltyBCF : ℝ →ᵇ ℝ :=
  (20 : ℝ) • capped1DBCF (fun t ↦ min |t - 8| |t - 12|) (by fun_prop)
    (fun _ ↦ le_min (abs_nonneg _) (abs_nonneg _)) (1 / 2) (by norm_num)

private lemma sixAssetPenaltyBCF_eval (t : ℝ) :
    sixAssetPenaltyBCF t = 20 * min (1 / 2) (min |t - 8| |t - 12|) := by
  simp [sixAssetPenaltyBCF]

private lemma sixAssetPenaltyBCF_nonneg (t : ℝ) : 0 ≤ sixAssetPenaltyBCF t := by
  rw [sixAssetPenaltyBCF_eval]
  positivity [le_min (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_min (abs_nonneg (t - 8))
    (abs_nonneg (t - 12)))]

private lemma dist_round_twoPoint (t : ℝ) :
    |t - (if t ≤ 10 then (8 : ℝ) else 12)| = min |t - 8| |t - 12| := by
  split_ifs with h
  · refine (min_eq_left ?_).symm
    rcases le_total t 8 with h8 | h8
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith
  · refine (min_eq_right ?_).symm
    rcases le_total t 12 with h12 | h12
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

private lemma sum5_twoPoint_mem {y : Fin 6 → ℝ} (hy : ∀ j, y j = 8 ∨ y j = 12) :
    y 1 + y 2 + y 3 + y 4 + y 5 = 40 ∨ y 1 + y 2 + y 3 + y 4 + y 5 = 44 ∨
    y 1 + y 2 + y 3 + y 4 + y 5 = 48 ∨ y 1 + y 2 + y 3 + y 4 + y 5 = 52 ∨
    y 1 + y 2 + y 3 + y 4 + y 5 = 56 ∨ y 1 + y 2 + y 3 + y 4 + y 5 = 60 := by
  have h12 : y 1 + y 2 = 16 ∨ y 1 + y 2 = 20 ∨ y 1 + y 2 = 24 := by
    rcases hy 1 with h1 | h1 <;> rcases hy 2 with h2 | h2 <;> norm_num [h1, h2]
  have h34 : y 3 + y 4 = 16 ∨ y 3 + y 4 = 20 ∨ y 3 + y 4 = 24 := by
    rcases hy 3 with h3 | h3 <;> rcases hy 4 with h4 | h4 <;> norm_num [h3, h4]
  have h1234 : (y 1 + y 2) + (y 3 + y 4) = 32 ∨ (y 1 + y 2) + (y 3 + y 4) = 36 ∨
      (y 1 + y 2) + (y 3 + y 4) = 40 ∨ (y 1 + y 2) + (y 3 + y 4) = 44 ∨
      (y 1 + y 2) + (y 3 + y 4) = 48 := by
    rcases h12 with a | a | a <;> rcases h34 with b | b | b <;> norm_num [a, b]
  rw [show y 1 + y 2 + y 3 + y 4 + y 5 = ((y 1 + y 2) + (y 3 + y 4)) + y 5 by ring]
  rcases h1234 with c | c | c | c | c <;> rcases hy 5 with d | d <;> norm_num [c, d]

private lemma corner_superhedge_ineq {y : Fin 6 → ℝ} (hy : ∀ j, y j = 8 ∨ y j = 12) :
    max ((y 0 + y 1 + y 2 + y 3 + y 4 + y 5) / 6 - 11) 0 ≤
      (5 / 9 : ℝ) * max ((y 1 + y 2 + y 3 + y 4 + y 5) / 5 - 53 / 5) 0 +
        (5 / 9 : ℝ) * max ((y 1 + y 2 + y 3 + y 4 + y 5) / 5 - 58 / 5) 0 := by
  rw [show y 0 + y 1 + y 2 + y 3 + y 4 + y 5 = y 0 + (y 1 + y 2 + y 3 + y 4 + y 5) by ring]
  rcases hy 0 with h0 | h0 <;>
    rcases sum5_twoPoint_mem hy with hs | hs | hs | hs | hs | hs <;>
    norm_num [h0, hs]

private lemma global_case8_superhedge (x : Fin 6 → ℝ) :
    sixAssetTargetPayoff x ≤ ∑ j : Fin 6, sixAssetPenaltyBCF (x j) +
      ((5 / 9 : ℝ) * exp2OptionPayoff 10 (by norm_num) (.basket5 1 4) x +
        (5 / 9 : ℝ) * exp2OptionPayoff 10 (by norm_num) (.basket5 1 5) x) := by
  have hphi4_nn : 0 ≤ exp2OptionPayoff 10 (by norm_num) (.basket5 1 4) x := by
    rw [exp2Basket5_one_eval]; exact le_min (by norm_num) (le_max_right _ 0)
  have hphi5_nn : 0 ≤ exp2OptionPayoff 10 (by norm_num) (.basket5 1 5) x := by
    rw [exp2Basket5_one_eval]; exact le_min (by norm_num) (le_max_right _ 0)
  by_cases hfar : ∃ j : Fin 6, 1 / 2 ≤ min |x j - 8| |x j - 12|
  · obtain ⟨j₀, hj₀⟩ := hfar
    have h10 : (10 : ℝ) ≤ sixAssetPenaltyBCF (x j₀) := by
      rw [sixAssetPenaltyBCF_eval, min_eq_left hj₀]; norm_num
    have hsum10 : (10 : ℝ) ≤ ∑ j : Fin 6, sixAssetPenaltyBCF (x j) :=
      h10.trans (Finset.single_le_sum (fun j _ ↦ sixAssetPenaltyBCF_nonneg (x j))
        (Finset.mem_univ j₀))
    have hle10 : sixAssetTargetPayoff x ≤ 10 := by
      rw [sixAssetTargetPayoff_eval]; exact min_le_left 10 _
    linarith
  · push Not at hfar
    let y : Fin 6 → ℝ := fun j ↦ if x j ≤ 10 then 8 else 12
    let δ : Fin 6 → ℝ := fun j ↦ |x j - y j|
    have hy : ∀ j, y j = 8 ∨ y j = 12 := fun j ↦ by simp only [y]; split_ifs <;> simp
    have hδ_eq : ∀ j, δ j = min |x j - 8| |x j - 12| := fun j ↦ dist_round_twoPoint (x j)
    have hδ_lt : ∀ j, δ j < 1 / 2 := fun j ↦ (hδ_eq j).trans_lt (hfar j)
    have hpen_eq : ∑ j : Fin 6, sixAssetPenaltyBCF (x j) = 20 * ∑ j : Fin 6, δ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sixAssetPenaltyBCF_eval, ← hδ_eq j, min_eq_right (hδ_lt j).le]
    have hx_le : ∀ j, x j ≤ y j + δ j := fun j ↦ by
      have := le_abs_self (x j - y j); dsimp only [δ]; linarith
    have hy_le : ∀ j, y j - δ j ≤ x j := fun j ↦ by
      have := neg_le_abs (x j - y j); dsimp only [δ]; linarith
    have hy_ub : ∀ j, y j ≤ 12 := fun j ↦ by rcases hy j with h | h <;> linarith
    have hx_ub : ∀ j, x j ≤ 25 / 2 := fun j ↦ by linarith [hx_le j, hy_ub j, hδ_lt j]
    have hcap4 : exp2OptionPayoff 10 (by norm_num) (.basket5 1 4) x =
        max ((x 1 + x 2 + x 3 + x 4 + x 5) / 5 - 53 / 5) 0 := by
      rw [exp2Basket5_one_eval, show exp2Basket5Strike 4 = 53 / 5 by norm_num [exp2Basket5Strike]]
      refine min_eq_right (max_le ?_ (by norm_num))
      linarith [hx_ub 1, hx_ub 2, hx_ub 3, hx_ub 4, hx_ub 5]
    have hcap5 : exp2OptionPayoff 10 (by norm_num) (.basket5 1 5) x =
        max ((x 1 + x 2 + x 3 + x 4 + x 5) / 5 - 58 / 5) 0 := by
      rw [exp2Basket5_one_eval, show exp2Basket5Strike 5 = 58 / 5 by norm_num [exp2Basket5Strike]]
      refine min_eq_right (max_le ?_ (by norm_num))
      linarith [hx_ub 1, hx_ub 2, hx_ub 3, hx_ub 4, hx_ub 5]
    set D := ∑ j : Fin 6, δ j
    have hD_simp : D = δ 0 + δ 1 + δ 2 + δ 3 + δ 4 + δ 5 := by simp [D, Fin.sum_univ_six]
    have hδ0 : 0 ≤ δ 0 := abs_nonneg _
    have hB_diff : (y 1 + y 2 + y 3 + y 4 + y 5) / 5 - (x 1 + x 2 + x 3 + x 4 + x 5) / 5 ≤
        D / 5 := by
      rw [hD_simp]; linarith [hy_le 1, hy_le 2, hy_le 3, hy_le 4, hy_le 5]
    have hmax4 : max ((y 1 + y 2 + y 3 + y 4 + y 5) / 5 - 53 / 5) 0 ≤
        max ((x 1 + x 2 + x 3 + x 4 + x 5) / 5 - 53 / 5) 0 + D / 5 :=
      max_le (by linarith [le_max_left ((x 1 + x 2 + x 3 + x 4 + x 5) / 5 - 53 / 5) 0])
        (by linarith [le_max_right ((x 1 + x 2 + x 3 + x 4 + x 5) / 5 - 53 / 5) 0,
          Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (abs_nonneg _ : 0 ≤ δ j)])
    have hmax5 : max ((y 1 + y 2 + y 3 + y 4 + y 5) / 5 - 58 / 5) 0 ≤
        max ((x 1 + x 2 + x 3 + x 4 + x 5) / 5 - 58 / 5) 0 + D / 5 :=
      max_le (by linarith [le_max_left ((x 1 + x 2 + x 3 + x 4 + x 5) / 5 - 58 / 5) 0])
        (by linarith [le_max_right ((x 1 + x 2 + x 3 + x 4 + x 5) / 5 - 58 / 5) 0,
          Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (abs_nonneg _ : 0 ≤ δ j)])
    have htarget_lip : sixAssetTargetPayoff x ≤
        max ((y 0 + y 1 + y 2 + y 3 + y 4 + y 5) / 6 - 11) 0 + D / 6 := by
      rw [sixAssetTargetPayoff_eval]
      refine (min_le_right 10 _).trans (max_le ?_ ?_)
      · have hxy : (x 0 + x 1 + x 2 + x 3 + x 4 + x 5) / 6 - 11 ≤
            (y 0 + y 1 + y 2 + y 3 + y 4 + y 5) / 6 - 11 + D / 6 := by
          rw [hD_simp]; linarith [hx_le 0, hx_le 1, hx_le 2, hx_le 3, hx_le 4, hx_le 5]
        linarith [le_max_left ((y 0 + y 1 + y 2 + y 3 + y 4 + y 5) / 6 - 11) 0]
      · linarith [le_max_right ((y 0 + y 1 + y 2 + y 3 + y 4 + y 5) / 6 - 11) 0,
          Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (abs_nonneg _ : 0 ≤ δ j)]
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hcorner := corner_superhedge_ineq hy
    rw [hpen_eq, hcap4, hcap5]
    linarith

/-- Reference price of `sixAssetTargetPayoff` under `sixAssetRefMeasure` equals `1 / 6`. -/
theorem integral_sixAssetTargetPayoff_ref :
    ∫ x, sixAssetTargetPayoff x ∂sixAssetRefMeasure = 1 / 6 := by
  rw [sixAssetRefMeasure, integral_finsetSum_dirac]
  norm_num [Fin.sum_univ_two, sixAssetRefPts, sixAssetTargetPayoff_eval]

private lemma exp2CaseBound_eight_eq_one_sixth :
    exp2CaseBound sixAssetRefMeasure 10 (by norm_num) 8 sixAssetTargetPayoff = 1 / 6 := by
  unfold exp2CaseBound
  have hμ := mem_consistentMeasures_benchmarkMarginals sixAssetRefMeasure
    (fun i : ↥(exp2CaseOptions 8) ↦ exp2OptionPayoff 10 (by norm_num) i.1)
  have hb4_mem : Exp2Instrument.basket5 1 4 ∈ exp2CaseOptions 8 := by
    simp [exp2CaseOptions, exp2Basket5Set]
  have hb5_mem : Exp2Instrument.basket5 1 5 ∈ exp2CaseOptions 8 := by
    simp [exp2CaseOptions, exp2Basket5Set]
  let i₄ : ↥(exp2CaseOptions 8) := ⟨.basket5 1 4, hb4_mem⟩
  let i₅ : ↥(exp2CaseOptions 8) := ⟨.basket5 1 5, hb5_mem⟩
  let b : ↥(exp2CaseOptions 8) → ℝ :=
    fun i ↦ (if i = i₄ then (5 / 9 : ℝ) else 0) + (if i = i₅ then (5 / 9 : ℝ) else 0)
  refine superhedgingPrice_eq_of_witness (by decide) hμ
    (ψ := fun _ ↦ sixAssetPenaltyBCF) (b := b) (fun x ↦ ?_) ?_ integral_sixAssetTargetPayoff_ref
  · simp only [strategyPayoff_apply, b, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Fintype.sum_ite_eq']
    exact global_case8_superhedge x
  · have hpen0 : ∫ t, sixAssetPenaltyBCF t ∂twoPointMarginal = 0 := by
      rw [integral_twoPointMarginal, sixAssetPenaltyBCF_eval, sixAssetPenaltyBCF_eval]; norm_num
    simp only [strategyCost_def, benchmarkMarginals_sixAssetRefMeasure, hpen0,
      Finset.sum_const_zero, zero_add, b, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Fintype.sum_ite_eq']
    have hp4 : ∫ x, exp2OptionPayoff 10 (by norm_num) (.basket5 1 4) x ∂sixAssetRefMeasure =
        3 / 10 := by
      rw [sixAssetRefMeasure, integral_finsetSum_dirac]
      norm_num [Fin.sum_univ_two, sixAssetRefPts, exp2Basket5_one_eval, exp2Basket5Strike]
    have hp5 : ∫ x, exp2OptionPayoff 10 (by norm_num) (.basket5 1 5) x ∂sixAssetRefMeasure =
        0 := by
      rw [sixAssetRefMeasure, integral_finsetSum_dirac]
      norm_num [Fin.sum_univ_two, sixAssetRefPts, exp2Basket5_one_eval, exp2Basket5Strike]
    change (5 / 9 : ℝ) * ∫ x, exp2OptionPayoff 10 (by norm_num) (.basket5 1 4) x
        ∂sixAssetRefMeasure +
      (5 / 9 : ℝ) * ∫ x, exp2OptionPayoff 10 (by norm_num) (.basket5 1 5) x ∂sixAssetRefMeasure =
        1 / 6
    rw [hp4, hp5]; norm_num

private lemma exp2CaseBound_zero_eq_one_half :
    exp2CaseBound sixAssetRefMeasure 10 (by norm_num) 0 sixAssetTargetPayoff = 1 / 2 := by
  rw [exp2CaseBound_zero_eq_base, benchmarkMarginals_sixAssetRefMeasure]
  let cPts : Fin 2 → Fin 6 → ℝ :=
    fun | 0 => ![12, 12, 12, 12, 12, 12] | 1 => ![8, 8, 8, 8, 8, 8]
  have hc_mem : (∑ k : Fin 2, ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (cPts k)) ∈
      consistentMeasures (fun _ : Fin 6 ↦ twoPointMarginal)
        (Empty.elim : Empty → (Fin 6 → ℝ) →ᵇ ℝ) Empty.elim :=
    mem_consistentMeasures_twoPoint_dirac (fun _ ↦ 1 / 2) cPts _ Empty.elim
      (by norm_num [Fin.sum_univ_two])
      (fun k j ↦ by fin_cases k <;> fin_cases j <;> simp [cPts])
      (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, cPts])
      (fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, cPts])
      fun i ↦ i.elim
  let ψBase : ℝ →ᵇ ℝ := (1 / 6 : ℝ) • capped1DBCF (fun t ↦ max (t - 11) 0) (by fun_prop)
    (fun _ ↦ le_max_right _ 0) 60 (by norm_num)
  refine superhedgingPrice_eq_of_witness (by decide) hc_mem
    (ψ := fun _ ↦ ψBase) (b := 0) (fun x ↦ ?_) ?_ ?_
  · rw [sixAssetTargetPayoff_eval]
    simp only [strategyPayoff_apply, Fintype.sum_empty, add_zero, ψBase, smul_apply, smul_eq_mul,
      capped1DBCF_apply]
    by_cases hbig : ∃ j : Fin 6, 60 ≤ max (x j - 11) 0
    · obtain ⟨j₀, hj₀⟩ := hbig
      have h10 : (10 : ℝ) ≤ (1 / 6 : ℝ) * min 60 (max (x j₀ - 11) 0) := by
        rw [min_eq_left hj₀]; norm_num
      have hsum10 : (10 : ℝ) ≤ ∑ j : Fin 6, (1 / 6 : ℝ) * min 60 (max (x j - 11) 0) :=
        h10.trans (Finset.single_le_sum
          (f := fun j : Fin 6 ↦ (1 / 6 : ℝ) * min 60 (max (x j - 11) 0))
          (fun j _ ↦ mul_nonneg (by norm_num) (le_min (by norm_num) (le_max_right _ 0)))
          (Finset.mem_univ j₀))
      exact (min_le_left 10 _).trans hsum10
    · push Not at hbig
      have hmin : ∑ j : Fin 6, (1 / 6 : ℝ) * min 60 (max (x j - 11) 0) =
          ∑ j : Fin 6, (1 / 6 : ℝ) * max (x j - 11) 0 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [min_eq_right (hbig j).le]
      rw [hmin, Fin.sum_univ_six]
      refine (min_le_right 10 _).trans (max_le ?_ ?_)
      · linarith [le_max_left (x 0 - 11) 0, le_max_left (x 1 - 11) 0, le_max_left (x 2 - 11) 0,
          le_max_left (x 3 - 11) 0, le_max_left (x 4 - 11) 0, le_max_left (x 5 - 11) 0]
      · linarith [le_max_right (x 0 - 11) 0, le_max_right (x 1 - 11) 0, le_max_right (x 2 - 11) 0,
          le_max_right (x 3 - 11) 0, le_max_right (x 4 - 11) 0, le_max_right (x 5 - 11) 0]
  · simp only [strategyCost_def, Fintype.sum_empty, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [integral_twoPointMarginal]; simp [ψBase]; norm_num
  · rw [integral_finsetSum_dirac]
    norm_num [Fin.sum_univ_two, cPts, sixAssetTargetPayoff_eval]

/-- Solved six-asset Experiment 2 market witness showing that relevant sub-basket call information
alone (`Case 8`) achieves the exact reference price `1 / 6`, matching both `Case 3` and full
64-option information (`Case 7`), while strictly improving on the marginal-only Base bound `1 / 2`.
-/
theorem sixAssetRelevantBasketWitness :
    ∫ x, sixAssetTargetPayoff x ∂sixAssetRefMeasure = 1 / 6 ∧
    exp2CaseBound sixAssetRefMeasure 10 (by norm_num) 7 sixAssetTargetPayoff = 1 / 6 ∧
    exp2CaseBound sixAssetRefMeasure 10 (by norm_num) 3 sixAssetTargetPayoff = 1 / 6 ∧
    exp2CaseBound sixAssetRefMeasure 10 (by norm_num) 8 sixAssetTargetPayoff = 1 / 6 ∧
    exp2CaseBound sixAssetRefMeasure 10 (by norm_num) 0 sixAssetTargetPayoff = 1 / 2 ∧
    exp2CaseBound sixAssetRefMeasure 10 (by norm_num) 8 sixAssetTargetPayoff <
      exp2CaseBound sixAssetRefMeasure 10 (by norm_num) 0 sixAssetTargetPayoff := by
  obtain ⟨_, _, href7, h73, h38, _⟩ :=
    exp2CaseBound_cross_lattice sixAssetRefMeasure 10 (by norm_num) sixAssetTargetPayoff
  have href := integral_sixAssetTargetPayoff_ref
  have h8 := exp2CaseBound_eight_eq_one_sixth
  have h0 := exp2CaseBound_zero_eq_one_half
  exact ⟨href, by linarith, by linarith, h8, h0, by linarith⟩

end Papers.arxiv_2404_02343

end
