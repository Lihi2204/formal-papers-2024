module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.InformationOrthog

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Stratified Two-Group Poisson Counts and Sufficient-Statistic Laws

This module formalizes the two-group sufficient-statistic laws and the Cox–Wong stratified
two-group Poisson random-effects model from Battey and Reid (`arXiv:2402.05708`, §2.2 and
Appendix A.6) under standard Lean axioms.

## Main declarations

- `twoGroupPoissonSum_hasLaw`, `twoGroupExpSum_hasLaw`, `twoGroupNormalMean_hasLaw`: laws for
  Poisson count sums, exponential-to-Gamma sums, and normal sample means in two-group strata.
- `cwRiskSum`, `cwRiskDeriv`, `cwRiskDenom`, `cwStratumLogLik`, `cwPoissonLogLik`,
  `cwPairParamLogLik`, `cwCondPairMeasure`, `cwStratumMeasure`, `cwSampleMeasure`,
  `cwAssumedMeasure`: Cox–Wong Gamma–Poisson log-likelihood and random-effects mixture measures.
- `cwMarginalStratumPMF_eq`, `cwTrue_moments`, `cwAssumed_moments`, `cwStratum_crossDeriv_theta`,
  `cwStratum_crossDeriv_nu`, `cwAssumedCrossDeriv_eq_zero`, `cw_isLocalMOrthogonalPsi_at_true`,
  `cw_expectedScore_theta_eq_zero`, `cw_expectedScore_nu_eq_zero`, `propCWPoisson`: marginal PMF,
  orthogonality at `(θ^*, ν₀)`, score unbiasedness, and consistency `(θ₀, ν_lim) = (θ^*, ν₀)`.
- `cwErratum_orthogonality_away_from_true_nu`, `cwErratum_coxWong_away_from_true_nu`: misspecified
  two-stratum counterexamples away from `ν = ν₀`.

## Source correspondence

- `main.tex:502`: `twoGroupPoissonSum_hasLaw`, `twoGroupExpSum_hasLaw`, `twoGroupNormalMean_hasLaw`.
- `main.tex:517-526`, `867-887`: `cwPoissonLogLik`,
  `cwMarginalStratumPMF_eq`, `cwAssumedCrossDeriv_eq_zero`, `cw_isLocalMOrthogonalPsi_at_true`,
  `cw_expectedScore_theta_eq_zero`, `cw_expectedScore_nu_eq_zero`, `propCWPoisson`.

## Source notes

In Appendix A.6 (`main.tex:875-885`), the proof of Proposition 2.3
identifies `𝔼_m` with `𝔼_{θ,ν,ω}` globally to assert `Θ ⊥_m Ω`, `𝒩 ⊥_m Ω`, and global score
vanishing in `ν ∈ 𝒩`. Since `𝔼_m[γ_j] = 1 / ν₀` equals `𝔼_{ν,ω}[γ_j] = 1 / ν` only at `ν = ν₀`,
both properties hold at `(θ^*, ν₀)` (sufficing for `propCWPoisson`) and fail for `ν ≠ ν₀`; see
`cwErratum_orthogonality_away_from_true_nu`, `cwErratum_coxWong_away_from_true_nu`, and
`Papers/arxiv_2402_05708/README.md`.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal Nat

public section

/-! ### Two-group sufficient-statistic laws -/

section SufficientStatisticLaws

private lemma convolutionPower_poissonMeasure (rate : ℝ≥0) (r : ℕ) :
    (poissonMeasure rate).convolutionPower r = poissonMeasure ((r : ℝ≥0) * rate) := by
  induction r with
  | zero => rw [Measure.convolutionPower_zero, Nat.cast_zero, zero_mul,
      TauCeti.Probability.poissonMeasure_zero]
  | succ k ih => rw [Measure.convolutionPower_succ, ih, poissonMeasure_conv_poissonMeasure,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- The sum of `r` independent `poissonMeasure rate` count variables has law
`poissonMeasure (r * rate)`. -/
theorem twoGroupPoissonSum_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ}
    {rate : ℝ≥0} {X : Fin r → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure rate) P) :
    HasLaw (fun ω ↦ ∑ i : Fin r, X i ω) (poissonMeasure ((r : ℝ≥0) * rate)) P := by
  have h := hindep.hasLaw_sum_convolutionPower hlaw
  rw [Fintype.card_fin, convolutionPower_poissonMeasure] at h
  exact h.congr (Filter.Eventually.of_forall fun ω ↦ by simp)

private lemma convolutionPower_expMeasure {rate : ℝ} (hrate : 0 < rate) :
    ∀ {r : ℕ}, 0 < r → (expMeasure rate).convolutionPower r = gammaMeasure (r : ℝ) rate
  | 0, hr => absurd hr (lt_irrefl 0)
  | 1, _ => by
    have := isProbabilityMeasure_expMeasure hrate; rw [Measure.convolutionPower_one, Nat.cast_one]
    rfl
  | k + 2, _ => by
    have hk : 0 < k + 1 := Nat.succ_pos k
    rw [Measure.convolutionPower_succ, convolutionPower_expMeasure hrate hk]
    change gammaMeasure ((k + 1 : ℕ) : ℝ) rate ∗ gammaMeasure 1 rate = _
    rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure (Nat.cast_pos.mpr hk) zero_lt_one hrate]
    push_cast; ring_nf

/-- The sum of `r ≥ 1` independent `expMeasure rate` (`= gammaMeasure 1 rate`) variables has law
`gammaMeasure r rate`. -/
theorem twoGroupExpSum_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ} (hr : 0 < r)
    {rate : ℝ} (hrate : 0 < rate) {X : Fin r → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure rate) P) :
    HasLaw (fun ω ↦ ∑ i : Fin r, X i ω) (gammaMeasure (r : ℝ) rate) P := by
  have := isProbabilityMeasure_expMeasure hrate
  have h := hindep.hasLaw_sum_convolutionPower hlaw
  rw [Fintype.card_fin, convolutionPower_expMeasure hrate hr] at h
  exact h.congr (Filter.Eventually.of_forall fun ω ↦ by simp)

private lemma convolutionPower_gaussianReal (μ : ℝ) (τ : ℝ≥0) (r : ℕ) :
    (gaussianReal μ τ).convolutionPower r = gaussianReal ((r : ℝ) * μ) ((r : ℝ≥0) * τ) := by
  induction r with
  | zero => rw [Measure.convolutionPower_zero, Nat.cast_zero, zero_mul, Nat.cast_zero, zero_mul,
      gaussianReal_zero_var]
  | succ k ih =>
    rw [Measure.convolutionPower_succ, ih, gaussianReal_conv_gaussianReal]
    congr 1; · push_cast; ring
    · ext; push_cast; ring

/-- The sample mean `(∑ i : Fin r, X i) / r` of `r ≥ 1` independent `gaussianReal μ τ` variables
has law `gaussianReal μ (τ / r)`. -/
theorem twoGroupNormalMean_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : ℕ}
    (hr : 0 < r) {μ : ℝ} {τ : ℝ≥0} {X : Fin r → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal μ τ) P) :
    HasLaw (fun ω ↦ (∑ i : Fin r, X i ω) / (r : ℝ)) (gaussianReal μ (τ / (r : ℝ≥0))) P := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hsum' : HasLaw (fun ω ↦ ∑ i : Fin r, X i ω)
      (gaussianReal ((r : ℝ) * μ) ((r : ℝ≥0) * τ)) P := by
    have h := hindep.hasLaw_sum_convolutionPower hlaw
    rw [Fintype.card_fin, convolutionPower_gaussianReal] at h
    exact h.congr (Filter.Eventually.of_forall fun ω ↦ by simp)
  have hdiv := gaussianReal_div_const hsum' r
  have hvar : ((r : ℝ≥0) * τ) / NNReal.mk ((r : ℝ) ^ 2) (sq_nonneg (r : ℝ)) = τ / (r : ℝ≥0) := by
    ext; simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_mk]
    field_simp [hr_ne]
  rwa [mul_div_cancel_left₀ μ hr_ne, hvar] at hdiv

end SufficientStatisticLaws

/-! ### Cox–Wong stratified two-group Poisson problem -/

section CoxWongPoisson

/-- Stratum risk-weighted rate sum `r_j(θ) = r_{j0} e^{-θ} + r_{j1} e^θ`. -/
noncomputable def cwRiskSum {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) (θ : ℝ) : ℝ :=
  r₀ j * Real.exp (-θ) + r₁ j * Real.exp θ
/-- Definition lemma for `cwRiskSum`. -/
theorem cwRiskSum_def {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) :
    cwRiskSum r₀ r₁ j = fun θ ↦ r₀ j * Real.exp (-θ) + r₁ j * Real.exp θ := by rfl
/-- Evaluation of `cwRiskSum`. -/
@[simp] theorem cwRiskSum_apply {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) (θ : ℝ) :
    cwRiskSum r₀ r₁ j θ = r₀ j * Real.exp (-θ) + r₁ j * Real.exp θ := by rfl

/-- Derivative `∇_θ r_j(θ) = -r_{j0} e^{-θ} + r_{j1} e^θ` of `cwRiskSum`. -/
noncomputable def cwRiskDeriv {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) (θ : ℝ) : ℝ :=
  -r₀ j * Real.exp (-θ) + r₁ j * Real.exp θ
/-- Definition lemma for `cwRiskDeriv`. -/
theorem cwRiskDeriv_def {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) :
    cwRiskDeriv r₀ r₁ j = fun θ ↦ -r₀ j * Real.exp (-θ) + r₁ j * Real.exp θ := by rfl
/-- Evaluation of `cwRiskDeriv`. -/
@[simp] theorem cwRiskDeriv_apply {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) (θ : ℝ) :
    cwRiskDeriv r₀ r₁ j θ = -r₀ j * Real.exp (-θ) + r₁ j * Real.exp θ := by rfl

/-- Shifted stratum risk denominator `r_j(θ, ν ω) = r_j(θ) + ν ω`. -/
noncomputable def cwRiskDenom {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) (θ ν ω : ℝ) : ℝ :=
  cwRiskSum r₀ r₁ j θ + ν * ω
/-- Definition lemma for `cwRiskDenom`. -/
theorem cwRiskDenom_def {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) :
    cwRiskDenom r₀ r₁ j = fun θ ν ω ↦ cwRiskSum r₀ r₁ j θ + ν * ω := by rfl
/-- Evaluation of `cwRiskDenom`. -/
@[simp] theorem cwRiskDenom_apply {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) (θ ν ω : ℝ) :
    cwRiskDenom r₀ r₁ j θ ν ω = cwRiskSum r₀ r₁ j θ + ν * ω := by rfl

/-- Contribution of stratum `j` to the fitted Gamma–Poisson log-likelihood for count pair
`y = (y₁, y₀) : ℕ × ℕ` with total `s_j = y₀ + y₁` and difference `d_j = y₁ - y₀`. -/
noncomputable def cwStratumLogLik {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) (θ ν ω : ℝ) (y : ℕ × ℕ) : ℝ :=
  Real.log (Real.Gamma (((y.2 + y.1 : ℕ) : ℝ) + ω) / Real.Gamma ω) +
    θ * ((y.1 : ℝ) - (y.2 : ℝ)) + ω * Real.log ω + ω * Real.log ν -
    (((y.2 + y.1 : ℕ) : ℝ) + ω) * Real.log (cwRiskDenom r₀ r₁ j θ ν ω)
/-- Definition lemma for `cwStratumLogLik`. -/
theorem cwStratumLogLik_def {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) :
    cwStratumLogLik r₀ r₁ j = fun θ ν ω y ↦
      Real.log (Real.Gamma (((y.2 + y.1 : ℕ) : ℝ) + ω) / Real.Gamma ω) +
        θ * ((y.1 : ℝ) - (y.2 : ℝ)) + ω * Real.log ω + ω * Real.log ν -
        (((y.2 + y.1 : ℕ) : ℝ) + ω) * Real.log (cwRiskDenom r₀ r₁ j θ ν ω) := by rfl
/-- Evaluation of `cwStratumLogLik`. -/
@[simp] theorem cwStratumLogLik_apply {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) (θ ν ω : ℝ) (y : ℕ × ℕ) :
    cwStratumLogLik r₀ r₁ j θ ν ω y =
      Real.log (Real.Gamma (((y.2 + y.1 : ℕ) : ℝ) + ω) / Real.Gamma ω) +
        θ * ((y.1 : ℝ) - (y.2 : ℝ)) + ω * Real.log ω + ω * Real.log ν -
        (((y.2 + y.1 : ℕ) : ℝ) + ω) * Real.log (cwRiskDenom r₀ r₁ j θ ν ω) := by rfl

/-- Total Cox–Wong Gamma–Poisson log-likelihood across strata `j : ι`. -/
noncomputable def cwPoissonLogLik {ι : Type*} [Fintype ι] (r₀ r₁ : ι → ℝ) (θ ν ω : ℝ)
    (y : ι → ℕ × ℕ) : ℝ := ∑ j : ι, cwStratumLogLik r₀ r₁ j θ ν ω (y j)
/-- Definition lemma for `cwPoissonLogLik`. -/
theorem cwPoissonLogLik_def {ι : Type*} [Fintype ι] (r₀ r₁ : ι → ℝ) :
    cwPoissonLogLik r₀ r₁ = fun θ ν ω y ↦ ∑ j : ι, cwStratumLogLik r₀ r₁ j θ ν ω (y j) := by rfl
/-- Evaluation of `cwPoissonLogLik`. -/
@[simp] theorem cwPoissonLogLik_apply {ι : Type*} [Fintype ι] (r₀ r₁ : ι → ℝ) (θ ν ω : ℝ)
    (y : ι → ℕ × ℕ) :
    cwPoissonLogLik r₀ r₁ θ ν ω y = ∑ j : ι, cwStratumLogLik r₀ r₁ j θ ν ω (y j) := by rfl

/-- Conditional independent Poisson count pair law on `ℕ × ℕ` for stratum `j` given `(θ, γ)`. -/
noncomputable def cwCondPairMeasure {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) (θ γ : ℝ) :
    Measure (ℕ × ℕ) :=
  (poissonMeasure (r₁ j * γ * Real.exp θ).toNNReal).prod
    (poissonMeasure (r₀ j * γ * Real.exp (-θ)).toNNReal)
/-- Definition lemma for `cwCondPairMeasure`. -/
theorem cwCondPairMeasure_def {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) (θ γ : ℝ) :
    cwCondPairMeasure r₀ r₁ j θ γ = (poissonMeasure (r₁ j * γ * Real.exp θ).toNNReal).prod
      (poissonMeasure (r₀ j * γ * Real.exp (-θ)).toNNReal) := by rfl

/-- Marginal stratum count pair law on `ℕ × ℕ` mixing `cwCondPairMeasure` over `μ_γ`. -/
noncomputable def cwStratumMeasure {ι : Type*} (μ_γ : Measure ℝ) (r₀ r₁ : ι → ℝ) (j : ι)
    (θ : ℝ) : Measure (ℕ × ℕ) := μ_γ.bind (cwCondPairMeasure r₀ r₁ j θ)
/-- Definition lemma for `cwStratumMeasure`. -/
theorem cwStratumMeasure_def {ι : Type*} (μ_γ : Measure ℝ) (r₀ r₁ : ι → ℝ) (j : ι) (θ : ℝ) :
    cwStratumMeasure μ_γ r₀ r₁ j θ = μ_γ.bind (cwCondPairMeasure r₀ r₁ j θ) := by rfl

/-- Product sample measure across strata `j : ι` under random-effects distribution `μ_γ`. -/
noncomputable def cwSampleMeasure {ι : Type*} [Fintype ι] (μ_γ : Measure ℝ) (r₀ r₁ : ι → ℝ)
    (θ : ℝ) : Measure (ι → ℕ × ℕ) := Measure.pi fun j ↦ cwStratumMeasure μ_γ r₀ r₁ j θ
/-- Definition lemma for `cwSampleMeasure`. -/
theorem cwSampleMeasure_def {ι : Type*} [Fintype ι] (μ_γ : Measure ℝ) (r₀ r₁ : ι → ℝ) (θ : ℝ) :
    cwSampleMeasure μ_γ r₀ r₁ θ = Measure.pi fun j ↦ cwStratumMeasure μ_γ r₀ r₁ j θ := by rfl

/-- Assumed Gamma–Poisson sample measure across strata `j : ι` with `γ_j ~ gammaMeasure ω (ν * ω)`
so `𝔼_{ν,ω}[γ_j] = 1 / ν`. -/
noncomputable def cwAssumedMeasure {ι : Type*} [Fintype ι] (r₀ r₁ : ι → ℝ) (θ ν ω : ℝ) :
    Measure (ι → ℕ × ℕ) := cwSampleMeasure (gammaMeasure ω (ν * ω)) r₀ r₁ θ
/-- Definition lemma for `cwAssumedMeasure`. -/
theorem cwAssumedMeasure_def {ι : Type*} [Fintype ι] (r₀ r₁ : ι → ℝ) (θ ν ω : ℝ) :
    cwAssumedMeasure r₀ r₁ θ ν ω = cwSampleMeasure (gammaMeasure ω (ν * ω)) r₀ r₁ θ := by rfl

private lemma cwRiskSum_pos {ι : Type*} {r₀ r₁ : ι → ℝ} {j : ι}
    (hr₀ : 0 < r₀ j) (hr₁ : 0 < r₁ j) (θ : ℝ) : 0 < cwRiskSum r₀ r₁ j θ :=
  add_pos (mul_pos hr₀ (Real.exp_pos _)) (mul_pos hr₁ (Real.exp_pos _))

private lemma cwRiskDenom_pos {ι : Type*} {r₀ r₁ : ι → ℝ} {j : ι}
    (hr₀ : 0 < r₀ j) (hr₁ : 0 < r₁ j) (θ : ℝ) {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) :
    0 < cwRiskDenom r₀ r₁ j θ ν ω := add_pos (cwRiskSum_pos hr₀ hr₁ θ) (mul_pos hν hω)

private lemma hasDerivAt_cwRiskSum {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) (θ : ℝ) :
    HasDerivAt (cwRiskSum r₀ r₁ j) (cwRiskDeriv r₀ r₁ j θ) θ := by
  rw [cwRiskSum_def, cwRiskDeriv_apply]
  exact (((hasDerivAt_neg θ).exp.const_mul (r₀ j)).congr_deriv (by ring)).add
    ((Real.hasDerivAt_exp θ).const_mul (r₁ j))

/-- Marginal Gamma–Poisson joint probability mass function for stratum `j`: mixing
`(Y_{j1}, Y_{j0}) | γ_j ~ Pois(r_{j1} γ_j e^θ) ⊗ Pois(r_{j0} γ_j e^{-θ})` over
`γ_j ~ gammaMeasure ω (ν * ω)` yields the closed-form negative-binomial-type joint PMF. -/
theorem cwMarginalStratumPMF_eq {ι : Type*} {r₀ r₁ : ι → ℝ} {j : ι}
    (hr₀ : 0 < r₀ j) (hr₁ : 0 < r₁ j) (θ : ℝ) {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) (y₁ y₀ : ℕ) :
    ∫ γ : ℝ, (poissonMeasure (r₁ j * γ * Real.exp θ).toNNReal).real {y₁} *
        (poissonMeasure (r₀ j * γ * Real.exp (-θ)).toNNReal).real {y₀} ∂gammaMeasure ω (ν * ω) =
      (r₁ j ^ y₁ * r₀ j ^ y₀ / ((y₁ ! : ℝ) * (y₀ ! : ℝ))) *
        (Real.Gamma (((y₀ + y₁ : ℕ) : ℝ) + ω) / Real.Gamma ω) *
        Real.exp (θ * ((y₁ : ℝ) - (y₀ : ℝ))) * (ν * ω) ^ ω /
        (cwRiskDenom r₀ r₁ j θ ν ω) ^ (((y₀ + y₁ : ℕ) : ℝ) + ω) := by
  set s : ℕ := y₀ + y₁; set a : ℝ := (s : ℝ) + ω; set R : ℝ := cwRiskDenom r₀ r₁ j θ ν ω
  set C : ℝ := (r₁ j ^ y₁ * r₀ j ^ y₀ / ((y₁ ! : ℝ) * (y₀ ! : ℝ))) *
    (Real.Gamma a / Real.Gamma ω) * Real.exp (θ * ((y₁ : ℝ) - (y₀ : ℝ))) * (ν * ω) ^ ω / R ^ a
  have hξ : 0 < ν * ω := mul_pos hν hω
  have ha : 0 < a := add_pos_of_nonneg_of_pos s.cast_nonneg hω
  have hR : 0 < R := cwRiskDenom_pos hr₀ hr₁ θ hν hω
  have hGa := (Real.Gamma_pos_of_pos ha).ne'; have hGω := (Real.Gamma_pos_of_pos hω).ne'
  have hRa := (Real.rpow_pos_of_pos hR a).ne'
  have hf1 : (y₁ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y₁)
  have hf0 : (y₀ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y₀)
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hω hξ]
  have hcongr : EqOn
      (fun γ : ℝ ↦ ((ν * ω) ^ ω / Real.Gamma ω * γ ^ (ω - 1) * Real.exp (-((ν * ω) * γ))) •
        ((poissonMeasure (r₁ j * γ * Real.exp θ).toNNReal).real {y₁} *
          (poissonMeasure (r₀ j * γ * Real.exp (-θ)).toNNReal).real {y₀}))
      (fun γ : ℝ ↦ C * (R ^ a / Real.Gamma a * γ ^ (a - 1) * Real.exp (-(R * γ)))) (Ioi 0) := by
    intro γ (hγ_pos : 0 < γ)
    simp only [smul_eq_mul, poissonMeasure_real_singleton,
      Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hr₁.le hγ_pos.le) (Real.exp_nonneg θ)),
      Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hr₀.le hγ_pos.le) (Real.exp_nonneg (-θ)))]
    have hexp_pow : Real.exp θ ^ y₁ * Real.exp (-θ) ^ y₀ = Real.exp (θ * ((y₁ : ℝ) - (y₀ : ℝ))) :=
      by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hexp_sum : Real.exp (-((ν * ω) * γ)) * Real.exp (-(r₁ j * γ * Real.exp θ)) *
        Real.exp (-(r₀ j * γ * Real.exp (-θ))) = Real.exp (-(R * γ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      simp only [R, cwRiskDenom_apply, cwRiskSum_apply]; ring
    have hγ_pow : γ ^ (ω - 1) * (γ ^ y₁ * γ ^ y₀) = γ ^ (a - 1) := by
      rw [← pow_add, add_comm y₁ y₀, ← Real.rpow_natCast γ s, ← Real.rpow_add hγ_pos]
      congr 1; simp only [a]; ring
    calc (ν * ω) ^ ω / Real.Gamma ω * γ ^ (ω - 1) * Real.exp (-((ν * ω) * γ)) *
          (Real.exp (-(r₁ j * γ * Real.exp θ)) * (r₁ j * γ * Real.exp θ) ^ y₁ / (y₁ ! : ℝ) *
            (Real.exp (-(r₀ j * γ * Real.exp (-θ))) *
              (r₀ j * γ * Real.exp (-θ)) ^ y₀ / (y₀ ! : ℝ)))
        = ((ν * ω) ^ ω / Real.Gamma ω) * (r₁ j ^ y₁ * r₀ j ^ y₀ / ((y₁ ! : ℝ) * (y₀ ! : ℝ))) *
            (Real.exp θ ^ y₁ * Real.exp (-θ) ^ y₀) * (γ ^ (ω - 1) * (γ ^ y₁ * γ ^ y₀)) *
            (Real.exp (-((ν * ω) * γ)) * Real.exp (-(r₁ j * γ * Real.exp θ)) *
              Real.exp (-(r₀ j * γ * Real.exp (-θ)))) := by ring
      _ = C * (R ^ a / Real.Gamma a * γ ^ (a - 1) * Real.exp (-(R * γ))) := by
          rw [hexp_pow, hγ_pow, hexp_sum]; simp only [C]
          field_simp [hGa, hGω, hRa, hf1, hf0]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have : IsProbabilityMeasure (gammaMeasure a R) := isProbabilityMeasure_gammaMeasure ha hR
  have h1 : ∫ _ : ℝ, (1 : ℝ) ∂gammaMeasure a R = 1 := by simp
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hR] at h1
  rw [show ∫ γ in Ioi (0 : ℝ), R ^ a / Real.Gamma a * γ ^ (a - 1) * Real.exp (-(R * γ)) = 1 by
    simpa [smul_eq_mul] using h1, mul_one]

private lemma measurable_cwCondPairMeasure {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) (θ : ℝ) :
    Measurable (cwCondPairMeasure r₀ r₁ j θ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [show ∀ γ : ℝ, cwCondPairMeasure r₀ r₁ j θ γ s =
      ∑' y : ℕ × ℕ, s.indicator 1 y * cwCondPairMeasure r₀ r₁ j θ γ {y} from fun γ ↦ by
    rw [← lintegral_indicator_one hs, lintegral_countable']]
  refine Measurable.tsum fun y ↦ Measurable.const_mul ?_ _
  have hsing : ({y} : Set (ℕ × ℕ)) = {y.1} ×ˢ {y.2} := by ext p; simp [Prod.ext_iff]
  simp_rw [cwCondPairMeasure_def, hsing, Measure.prod_prod, poissonMeasure_singleton]; fun_prop

/-- `cwCondPairMeasure` is a probability measure. -/
instance isProbabilityMeasure_cwCondPairMeasure {ι : Type*} (r₀ r₁ : ι → ℝ) (j : ι) (θ γ : ℝ) :
    IsProbabilityMeasure (cwCondPairMeasure r₀ r₁ j θ γ) := by
  rw [cwCondPairMeasure_def]; infer_instance

/-- `cwStratumMeasure` is a probability measure whenever `μ_γ` is. -/
instance isProbabilityMeasure_cwStratumMeasure {ι : Type*} (μ_γ : Measure ℝ)
    [IsProbabilityMeasure μ_γ] (r₀ r₁ : ι → ℝ) (j : ι) (θ : ℝ) :
    IsProbabilityMeasure (cwStratumMeasure μ_γ r₀ r₁ j θ) := ⟨by
  rw [cwStratumMeasure_def,
    Measure.bind_apply MeasurableSet.univ (measurable_cwCondPairMeasure r₀ r₁ j θ).aemeasurable]
  simp⟩

/-- `cwSampleMeasure` is a probability measure whenever `μ_γ` is. -/
instance isProbabilityMeasure_cwSampleMeasure {ι : Type*} [Fintype ι] (μ_γ : Measure ℝ)
    [IsProbabilityMeasure μ_γ] (r₀ r₁ : ι → ℝ) (θ : ℝ) :
    IsProbabilityMeasure (cwSampleMeasure μ_γ r₀ r₁ θ) := by
  rw [cwSampleMeasure_def]; infer_instance

private lemma integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)]

private lemma poissonProd_moment_fst (lam₁ lam₀ : ℝ≥0) :
    Integrable (fun y : ℕ × ℕ ↦ (y.1 : ℝ)) ((poissonMeasure lam₁).prod (poissonMeasure lam₀)) ∧
      ∫ y : ℕ × ℕ, (y.1 : ℝ) ∂((poissonMeasure lam₁).prod (poissonMeasure lam₀)) = lam₁ := by
  have hmp := measurePreserving_fst (μ := poissonMeasure lam₁) (ν := poissonMeasure lam₀)
  have hg : AEStronglyMeasurable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure lam₁) :=
    StronglyMeasurable.aestronglyMeasurable .of_discrete
  exact ⟨(hmp.integrable_comp hg).mpr (by simpa using
    TauCeti.Probability.integrable_natCast_rpow_poissonMeasure lam₁ zero_le_one),
    (integral_comp_of_measurePreserving hmp hg).trans
      (TauCeti.Probability.integral_natCast_poissonMeasure lam₁)⟩

private lemma poissonProd_moment_snd (lam₁ lam₀ : ℝ≥0) :
    Integrable (fun y : ℕ × ℕ ↦ (y.2 : ℝ)) ((poissonMeasure lam₁).prod (poissonMeasure lam₀)) ∧
      ∫ y : ℕ × ℕ, (y.2 : ℝ) ∂((poissonMeasure lam₁).prod (poissonMeasure lam₀)) = lam₀ := by
  have hmp := measurePreserving_snd (μ := poissonMeasure lam₁) (ν := poissonMeasure lam₀)
  have hg : AEStronglyMeasurable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure lam₀) :=
    StronglyMeasurable.aestronglyMeasurable .of_discrete
  exact ⟨(hmp.integrable_comp hg).mpr (by simpa using
    TauCeti.Probability.integrable_natCast_rpow_poissonMeasure lam₀ zero_le_one),
    (integral_comp_of_measurePreserving hmp hg).trans
      (TauCeti.Probability.integral_natCast_poissonMeasure lam₀)⟩

private lemma poissonBind_moment {μ_γ : Measure ℝ} {K : ℝ → Measure (ℕ × ℕ)} (hK : Measurable K)
    {π : ℕ × ℕ → ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hcond : ∀ γ, Integrable (fun y ↦ (π y : ℝ)) (K γ) ∧
      ∫ y, (π y : ℝ) ∂K γ = ((c * γ).toNNReal : ℝ))
    (hγ_nonneg : 0 ≤ᵐ[μ_γ] id) (hγ_int : Integrable id μ_γ) :
    Integrable (fun y ↦ (π y : ℝ)) (μ_γ.bind K) ∧
      ∫ y, (π y : ℝ) ∂(μ_γ.bind K) = c * ∫ γ, γ ∂μ_γ := by
  have hf_meas : AEStronglyMeasurable (fun y ↦ (π y : ℝ)) (μ_γ.bind K) :=
    StronglyMeasurable.aestronglyMeasurable .of_discrete
  have hint_mom : Integrable (fun γ ↦ ∫ y, ‖(π y : ℝ)‖ ∂K γ) μ_γ := by
    rw [show (fun γ ↦ ∫ y, ‖(π y : ℝ)‖ ∂K γ) = fun γ ↦ max (c * γ) 0 by
      ext γ; simp_rw [Real.norm_of_nonneg (Nat.cast_nonneg _), (hcond γ).2, Real.coe_toNNReal']]
    exact (hγ_int.const_mul c).sup (integrable_zero _ _ _)
  have hint := (Measure.integrable_bind_iff hK hf_meas).mpr
    ⟨Eventually.of_forall fun γ ↦ (hcond γ).1, hint_mom⟩
  refine ⟨hint, ?_⟩
  rw [Measure.integral_bind hK.aemeasurable hint, integral_congr_ae (hγ_nonneg.mono fun γ hγ ↦ by
    rw [(hcond γ).2, Real.coe_toNNReal _ (mul_nonneg hc (show 0 ≤ γ from hγ))]),
    integral_const_mul]

/-- Expectations of `S_j = Y_{j0} + Y_{j1}` and `D_j = Y_{j1} - Y_{j0}` under the true sample
measure `cwSampleMeasure μ_γ r₀ r₁ θStar` for any random-effects probability measure `μ_γ`
supported on `[0, ∞)` with mean `1 / ν₀`. -/
theorem cwTrue_moments {ι : Type*} [Fintype ι] {μ_γ : Measure ℝ} [IsProbabilityMeasure μ_γ]
    {r₀ r₁ : ι → ℝ} (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j)
    (θStar : ℝ) {ν₀ : ℝ} (hγ_nonneg : 0 ≤ᵐ[μ_γ] id) (hγ_int : Integrable id μ_γ)
    (hmean : ∫ γ, γ ∂μ_γ = 1 / ν₀) (j : ι) :
    Integrable (fun y : ι → ℕ × ℕ ↦ (((y j).2 + (y j).1 : ℕ) : ℝ))
      (cwSampleMeasure μ_γ r₀ r₁ θStar) ∧
    Integrable (fun y : ι → ℕ × ℕ ↦ ((y j).1 : ℝ) - ((y j).2 : ℝ))
      (cwSampleMeasure μ_γ r₀ r₁ θStar) ∧
    (∫ y : ι → ℕ × ℕ, (((y j).2 + (y j).1 : ℕ) : ℝ) ∂cwSampleMeasure μ_γ r₀ r₁ θStar =
      cwRiskSum r₀ r₁ j θStar / ν₀) ∧
    (∫ y : ι → ℕ × ℕ, (((y j).1 : ℝ) - ((y j).2 : ℝ)) ∂cwSampleMeasure μ_γ r₀ r₁ θStar =
      cwRiskDeriv r₀ r₁ j θStar / ν₀) := by
  have h1 : Integrable (fun y : ℕ × ℕ ↦ (y.1 : ℝ)) (cwStratumMeasure μ_γ r₀ r₁ j θStar) ∧
      ∫ y : ℕ × ℕ, (y.1 : ℝ) ∂cwStratumMeasure μ_γ r₀ r₁ j θStar =
        (r₁ j * Real.exp θStar) * ∫ γ, γ ∂μ_γ := by
    rw [cwStratumMeasure_def]
    exact poissonBind_moment (measurable_cwCondPairMeasure r₀ r₁ j θStar)
      (mul_nonneg (hr₁ j).le (Real.exp_nonneg θStar)) (fun γ ↦ by
        rw [cwCondPairMeasure_def, mul_right_comm (r₁ j) (Real.exp θStar) γ]
        exact poissonProd_moment_fst _ _) hγ_nonneg hγ_int
  have h2 : Integrable (fun y : ℕ × ℕ ↦ (y.2 : ℝ)) (cwStratumMeasure μ_γ r₀ r₁ j θStar) ∧
      ∫ y : ℕ × ℕ, (y.2 : ℝ) ∂cwStratumMeasure μ_γ r₀ r₁ j θStar =
        (r₀ j * Real.exp (-θStar)) * ∫ γ, γ ∂μ_γ := by
    rw [cwStratumMeasure_def]
    exact poissonBind_moment (measurable_cwCondPairMeasure r₀ r₁ j θStar)
      (mul_nonneg (hr₀ j).le (Real.exp_nonneg (-θStar))) (fun γ ↦ by
        rw [cwCondPairMeasure_def, mul_right_comm (r₀ j) (Real.exp (-θStar)) γ]
        exact poissonProd_moment_snd _ _) hγ_nonneg hγ_int
  have hmp := measurePreserving_eval (μ := fun i ↦ cwStratumMeasure μ_γ r₀ r₁ i θStar) j
  have hS_meas : AEStronglyMeasurable (fun p : ℕ × ℕ ↦ ((p.2 + p.1 : ℕ) : ℝ))
      (cwStratumMeasure μ_γ r₀ r₁ j θStar) := StronglyMeasurable.aestronglyMeasurable .of_discrete
  have hD_meas : AEStronglyMeasurable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) - (p.2 : ℝ))
      (cwStratumMeasure μ_γ r₀ r₁ j θStar) := StronglyMeasurable.aestronglyMeasurable .of_discrete
  refine ⟨(hmp.integrable_comp hS_meas).mpr ((h2.1.add h1.1).congr
    (Eventually.of_forall fun p ↦ by push_cast; rfl)),
    (hmp.integrable_comp hD_meas).mpr (h1.1.sub h2.1), ?_, ?_⟩
  · rw [cwSampleMeasure_def]
    erw [integral_comp_of_measurePreserving hmp hS_meas,
      show (fun p : ℕ × ℕ ↦ ((p.2 + p.1 : ℕ) : ℝ)) = fun p ↦ (p.2 : ℝ) + (p.1 : ℝ) from
        funext fun p ↦ by push_cast; rfl,
      integral_add h2.1 h1.1, h2.2, h1.2, hmean, cwRiskSum_apply]; ring
  · rw [cwSampleMeasure_def]
    erw [integral_comp_of_measurePreserving hmp hD_meas,
      integral_sub h1.1 h2.1, h1.2, h2.2, hmean, cwRiskDeriv_apply]; ring

/-- Expectations of `S_j` and `D_j` under `cwAssumedMeasure r₀ r₁ θ ν ω` (`0 < ν`, `0 < ω`). -/
theorem cwAssumed_moments {ι : Type*} [Fintype ι] {r₀ r₁ : ι → ℝ}
    (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j)
    (θ : ℝ) {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) (j : ι) :
    IsProbabilityMeasure (cwAssumedMeasure r₀ r₁ θ ν ω) ∧
    Integrable (fun y : ι → ℕ × ℕ ↦ (((y j).2 + (y j).1 : ℕ) : ℝ))
      (cwAssumedMeasure r₀ r₁ θ ν ω) ∧
    Integrable (fun y : ι → ℕ × ℕ ↦ ((y j).1 : ℝ) - ((y j).2 : ℝ))
      (cwAssumedMeasure r₀ r₁ θ ν ω) ∧
    (∫ y : ι → ℕ × ℕ, (((y j).2 + (y j).1 : ℕ) : ℝ) ∂cwAssumedMeasure r₀ r₁ θ ν ω =
      cwRiskSum r₀ r₁ j θ / ν) ∧
    (∫ y : ι → ℕ × ℕ, (((y j).1 : ℝ) - ((y j).2 : ℝ)) ∂cwAssumedMeasure r₀ r₁ θ ν ω =
      cwRiskDeriv r₀ r₁ j θ / ν) := by
  have hξ : 0 < ν * ω := mul_pos hν hω
  have : IsProbabilityMeasure (gammaMeasure ω (ν * ω)) := isProbabilityMeasure_gammaMeasure hω hξ
  have hprob : IsProbabilityMeasure (cwAssumedMeasure r₀ r₁ θ ν ω) := by
    rw [cwAssumedMeasure_def]; infer_instance
  have hmean : ∫ γ, γ ∂gammaMeasure ω (ν * ω) = 1 / ν := by
    rw [TauCeti.Probability.integral_id_gammaMeasure hω hξ]; field_simp [hν.ne', hω.ne']
  have hm := cwTrue_moments hr₀ hr₁ θ
    ((TauCeti.Probability.ae_pos_gammaMeasure ω (ν * ω)).mono fun _ h ↦ h.le)
    ((TauCeti.Probability.integrable_pow_gammaMeasure hω hξ 1).congr
      (Eventually.of_forall fun _ ↦ pow_one _)) hmean j
  exact ⟨hprob, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2⟩

private lemma hasDerivAt_cwStratumLogLik_theta {ι : Type*} {r₀ r₁ : ι → ℝ} {j : ι}
    (hr₀ : 0 < r₀ j) (hr₁ : 0 < r₁ j) (θ : ℝ) {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) (y : ℕ × ℕ) :
    HasDerivAt (fun θ' ↦ cwStratumLogLik r₀ r₁ j θ' ν ω y)
      (((y.1 : ℝ) - (y.2 : ℝ)) -
        (((y.2 + y.1 : ℕ) : ℝ) + ω) * cwRiskDeriv r₀ r₁ j θ / cwRiskDenom r₀ r₁ j θ ν ω) θ := by
  set s : ℝ := ((y.2 + y.1 : ℕ) : ℝ); set d : ℝ := (y.1 : ℝ) - (y.2 : ℝ)
  have hR := (cwRiskDenom_pos hr₀ hr₁ θ hν hω).ne'
  have hd_log := (((hasDerivAt_cwRiskSum r₀ r₁ j θ).add_const (ν * ω)).log hR).const_mul (s + ω)
  have h1 : HasDerivAt (fun θ' : ℝ ↦ θ' * d) d θ := by simpa using (hasDerivAt_id θ).mul_const d
  have hd_lin := (((h1.const_add (Real.log (Real.Gamma (s + ω) / Real.Gamma ω))).add_const
    (ω * Real.log ω)).add_const (ω * Real.log ν))
  exact (hd_lin.sub hd_log).congr_deriv (by rw [cwRiskDenom_apply]; ring)

private lemma hasDerivAt_cwStratumLogLik_nu {ι : Type*} {r₀ r₁ : ι → ℝ} {j : ι}
    (hr₀ : 0 < r₀ j) (hr₁ : 0 < r₁ j) (θ : ℝ) {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) (y : ℕ × ℕ) :
    HasDerivAt (fun ν' ↦ cwStratumLogLik r₀ r₁ j θ ν' ω y)
      (ω / ν - (((y.2 + y.1 : ℕ) : ℝ) + ω) * ω / cwRiskDenom r₀ r₁ j θ ν ω) ν := by
  set s : ℝ := ((y.2 + y.1 : ℕ) : ℝ); set d : ℝ := (y.1 : ℝ) - (y.2 : ℝ)
  have hR := (cwRiskDenom_pos hr₀ hr₁ θ hν hω).ne'
  have hd_denom : HasDerivAt (fun ν' ↦ cwRiskDenom r₀ r₁ j θ ν' ω) ω ν :=
    (((hasDerivAt_id' ν).mul_const ω).const_add (cwRiskSum r₀ r₁ j θ)).congr_deriv (one_mul ω)
  have hd_log1 : HasDerivAt (fun ν' : ℝ ↦
      Real.log (Real.Gamma (s + ω) / Real.Gamma ω) + θ * d + ω * Real.log ω + ω * Real.log ν')
      (ω * ν⁻¹) ν := ((Real.hasDerivAt_log hν.ne').const_mul ω).const_add _
  exact (hd_log1.sub ((hd_denom.log hR).const_mul (s + ω))).congr_deriv (by ring)

private lemma hasDerivAt_cwStratum_cross_theta {ι : Type*} {r₀ r₁ : ι → ℝ} {j : ι}
    (hr₀ : 0 < r₀ j) (hr₁ : 0 < r₁ j) (θ : ℝ) {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) (y : ℕ × ℕ) :
    HasDerivAt (fun ω' ↦ deriv (fun θ' ↦ cwStratumLogLik r₀ r₁ j θ' ν ω' y) θ)
      (-cwRiskDeriv r₀ r₁ j θ * (cwRiskSum r₀ r₁ j θ - ν * ((y.2 + y.1 : ℕ) : ℝ)) /
        (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2) ω := by
  set s : ℝ := ((y.2 + y.1 : ℕ) : ℝ); set d : ℝ := (y.1 : ℝ) - (y.2 : ℝ)
  have hev : (fun ω' ↦ deriv (fun θ' ↦ cwStratumLogLik r₀ r₁ j θ' ν ω' y) θ) =ᶠ[𝓝 ω]
      fun ω' ↦ d - ((s + ω') * cwRiskDeriv r₀ r₁ j θ) / (cwRiskSum r₀ r₁ j θ + ν * ω') :=
    (eventually_gt_nhds hω).mono fun _ hω' ↦
      (hasDerivAt_cwStratumLogLik_theta hr₀ hr₁ θ hν hω' y).deriv
  have hR : cwRiskSum r₀ r₁ j θ + ν * ω ≠ 0 := (cwRiskDenom_pos hr₀ hr₁ θ hν hω).ne'
  have hnum : HasDerivAt (fun ω' : ℝ ↦ (s + ω') * cwRiskDeriv r₀ r₁ j θ)
      (cwRiskDeriv r₀ r₁ j θ) ω := by simpa using ((hasDerivAt_id ω).const_add s).mul_const _
  have hden : HasDerivAt (fun ω' : ℝ ↦ cwRiskSum r₀ r₁ j θ + ν * ω') ν ω := by
    simpa using ((hasDerivAt_id ω).const_mul ν).const_add (cwRiskSum r₀ r₁ j θ)
  exact (((hasDerivAt_const ω d).sub (hnum.div hden hR)).congr_of_eventuallyEq hev).congr_deriv
    (by rw [cwRiskDenom_apply]; ring)

/-- Exact `(θ, ω)` cross-partial derivative of `cwStratumLogLik`, affine in `S_j = y₀ + y₁`. -/
theorem cwStratum_crossDeriv_theta {ι : Type*} {r₀ r₁ : ι → ℝ} {j : ι}
    (hr₀ : 0 < r₀ j) (hr₁ : 0 < r₁ j) (θ : ℝ) {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) (y : ℕ × ℕ) :
    deriv (fun ω' ↦ deriv (fun θ' ↦ cwStratumLogLik r₀ r₁ j θ' ν ω' y) θ) ω =
      -cwRiskDeriv r₀ r₁ j θ * (cwRiskSum r₀ r₁ j θ - ν * ((y.2 + y.1 : ℕ) : ℝ)) /
        (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2 :=
  (hasDerivAt_cwStratum_cross_theta hr₀ hr₁ θ hν hω y).deriv

private lemma hasDerivAt_cwStratum_cross_nu {ι : Type*} {r₀ r₁ : ι → ℝ} {j : ι}
    (hr₀ : 0 < r₀ j) (hr₁ : 0 < r₁ j) (θ : ℝ) {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) (y : ℕ × ℕ) :
    HasDerivAt (fun ω' ↦ deriv (fun ν' ↦ cwStratumLogLik r₀ r₁ j θ ν' ω' y) ν)
      ((cwRiskSum r₀ r₁ j θ - ν * ((y.2 + y.1 : ℕ) : ℝ)) * cwRiskSum r₀ r₁ j θ /
        (ν * (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2)) ω := by
  set s : ℝ := ((y.2 + y.1 : ℕ) : ℝ)
  have hev : (fun ω' ↦ deriv (fun ν' ↦ cwStratumLogLik r₀ r₁ j θ ν' ω' y) ν) =ᶠ[𝓝 ω]
      fun ω' ↦ ω' / ν - ((s + ω') * ω') / (cwRiskSum r₀ r₁ j θ + ν * ω') :=
    (eventually_gt_nhds hω).mono fun _ hω' ↦
      (hasDerivAt_cwStratumLogLik_nu hr₀ hr₁ θ hν hω' y).deriv
  have hR : cwRiskSum r₀ r₁ j θ + ν * ω ≠ 0 := (cwRiskDenom_pos hr₀ hr₁ θ hν hω).ne'
  have h1 : HasDerivAt (fun ω' : ℝ ↦ ω' / ν) (1 / ν) ω := by
    simpa [one_div] using (hasDerivAt_id ω).div_const ν
  have hnum : HasDerivAt (fun ω' : ℝ ↦ (s + ω') * ω') (s + 2 * ω) ω :=
    (((hasDerivAt_id' ω).const_add s).mul (hasDerivAt_id' ω)).congr_deriv (by ring)
  have hden : HasDerivAt (fun ω' : ℝ ↦ cwRiskSum r₀ r₁ j θ + ν * ω') ν ω := by
    simpa using ((hasDerivAt_id ω).const_mul ν).const_add (cwRiskSum r₀ r₁ j θ)
  exact ((h1.sub (hnum.div hden hR)).congr_of_eventuallyEq hev).congr_deriv
    (by rw [cwRiskDenom_apply]; field_simp [hν.ne', hR]; ring)

/-- Exact `(ν, ω)` cross-partial derivative of `cwStratumLogLik`, affine in `S_j = y₀ + y₁`. -/
theorem cwStratum_crossDeriv_nu {ι : Type*} {r₀ r₁ : ι → ℝ} {j : ι}
    (hr₀ : 0 < r₀ j) (hr₁ : 0 < r₁ j) (θ : ℝ) {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) (y : ℕ × ℕ) :
    deriv (fun ω' ↦ deriv (fun ν' ↦ cwStratumLogLik r₀ r₁ j θ ν' ω' y) ν) ω =
      (cwRiskSum r₀ r₁ j θ - ν * ((y.2 + y.1 : ℕ) : ℝ)) * cwRiskSum r₀ r₁ j θ /
        (ν * (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2) :=
  (hasDerivAt_cwStratum_cross_nu hr₀ hr₁ θ hν hω y).deriv

/-- Viewing `(θ, ν) : ℝ × ℝ` jointly against the Gamma shape parameter `ω : ℝ`. -/
noncomputable def cwPairParamLogLik {ι : Type*} [Fintype ι] (r₀ r₁ : ι → ℝ)
    (p : ℝ × ℝ) (ω : ℝ) (y : ι → ℕ × ℕ) : ℝ := cwPoissonLogLik r₀ r₁ p.1 p.2 ω y
/-- Definition lemma for `cwPairParamLogLik`. -/
theorem cwPairParamLogLik_def {ι : Type*} [Fintype ι] (r₀ r₁ : ι → ℝ) :
    cwPairParamLogLik r₀ r₁ = fun p ω y ↦ cwPoissonLogLik r₀ r₁ p.1 p.2 ω y := by rfl
/-- Evaluation of `cwPairParamLogLik`. -/
@[simp] theorem cwPairParamLogLik_apply {ι : Type*} [Fintype ι] (r₀ r₁ : ι → ℝ)
    (p : ℝ × ℝ) (ω : ℝ) (y : ι → ℕ × ℕ) :
    cwPairParamLogLik r₀ r₁ p ω y = cwPoissonLogLik r₀ r₁ p.1 p.2 ω y := by rfl

private lemma hasFDerivAt_cwStratumLogLik_pair {ι : Type*} {r₀ r₁ : ι → ℝ} {j : ι}
    (hr₀ : 0 < r₀ j) (hr₁ : 0 < r₁ j) (θ : ℝ) {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) (y : ℕ × ℕ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ cwStratumLogLik r₀ r₁ j p.1 p.2 ω y)
      ((((y.1 : ℝ) - (y.2 : ℝ)) -
          (((y.2 + y.1 : ℕ) : ℝ) + ω) * cwRiskDeriv r₀ r₁ j θ / cwRiskDenom r₀ r₁ j θ ν ω) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
        (ω / ν - (((y.2 + y.1 : ℕ) : ℝ) + ω) * ω / cwRiskDenom r₀ r₁ j θ ν ω) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, ν) := by
  set s : ℝ := ((y.2 + y.1 : ℕ) : ℝ); set d : ℝ := (y.1 : ℝ) - (y.2 : ℝ)
  have hfst := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ) (x := (θ, ν))
  have hsnd := ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℝ) (x := (θ, ν))
  have hR := (cwRiskDenom_pos hr₀ hr₁ θ hν hω).ne'
  have hnu_om : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * ω)
      (ω • ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, ν) := by simpa [mul_comm] using hsnd.mul_const ω
  have hdenom : HasFDerivAt (fun p : ℝ × ℝ ↦ cwRiskDenom r₀ r₁ j p.1 p.2 ω)
      (cwRiskDeriv r₀ r₁ j θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ω • ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, ν) :=
    (HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (θ, ν)
      (hasDerivAt_cwRiskSum r₀ r₁ j θ) hfst).add hnu_om
  have hlogR := (HasDerivAt.comp_hasFDerivAt (f := fun p : ℝ × ℝ ↦ cwRiskDenom r₀ r₁ j p.1 p.2 ω)
    (θ, ν) (Real.hasDerivAt_log hR) hdenom).const_mul (s + ω)
  have htheta_d : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * d)
      (d • ContinuousLinearMap.fst ℝ ℝ ℝ) (θ, ν) := by simpa [mul_comm] using hfst.mul_const d
  have hlog_nu := (HasDerivAt.comp_hasFDerivAt (f := Prod.snd) (θ, ν)
    (Real.hasDerivAt_log hν.ne') hsnd).const_mul ω
  convert (((htheta_d.const_add (Real.log (Real.Gamma (s + ω) / Real.Gamma ω))).add_const
    (ω * Real.log ω)).add hlog_nu).sub hlogR using 1
  · ext p; rfl
  · apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; ring

private lemma cwPairParamLogLik_crossFDeriv_eq {ι : Type*} [Fintype ι] {r₀ r₁ : ι → ℝ}
    (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j)
    (θ : ℝ) {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) (y : ι → ℕ × ℕ) :
    let L₁ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
    let L₂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
    fderiv ℝ (fun ω' ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ cwPairParamLogLik r₀ r₁ p ω' y) (θ, ν)) ω =
      (∑ j : ι, ((-cwRiskDeriv r₀ r₁ j θ * cwRiskSum r₀ r₁ j θ /
            (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2) • L₁ +
          (cwRiskSum r₀ r₁ j θ ^ 2 / (ν * (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2)) • L₂)) +
      ∑ j : ι, (((y j).2 + (y j).1 : ℕ) : ℝ) •
        ((ν * cwRiskDeriv r₀ r₁ j θ / (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2) • L₁ +
          (-cwRiskSum r₀ r₁ j θ / (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2) • L₂) := by
  intro L₁ L₂
  have hev : (fun ω' ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ cwPairParamLogLik r₀ r₁ p ω' y) (θ, ν)) =ᶠ[𝓝 ω]
      fun ω' ↦ ∑ j : ι, ((deriv (fun θ' ↦ cwStratumLogLik r₀ r₁ j θ' ν ω' (y j)) θ) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (deriv (fun ν' ↦ cwStratumLogLik r₀ r₁ j θ ν' ω' (y j)) ν) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    (eventually_gt_nhds hω).mono fun ω' hω' ↦ (HasFDerivAt.fun_sum fun j _ ↦ by
      rw [(hasDerivAt_cwStratumLogLik_theta (hr₀ j) (hr₁ j) θ hν hω' (y j)).deriv,
        (hasDerivAt_cwStratumLogLik_nu (hr₀ j) (hr₁ j) θ hν hω' (y j)).deriv]
      exact hasFDerivAt_cwStratumLogLik_pair (hr₀ j) (hr₁ j) θ hν hω' (y j)).fderiv
  have hder : HasDerivAt
      (fun ω' ↦ ∑ j : ι, ((deriv (fun θ' ↦ cwStratumLogLik r₀ r₁ j θ' ν ω' (y j)) θ) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (deriv (fun ν' ↦ cwStratumLogLik r₀ r₁ j θ ν' ω' (y j)) ν) •
          ContinuousLinearMap.snd ℝ ℝ ℝ))
      (∑ j : ι, ((deriv (fun ω' ↦ deriv (fun θ' ↦ cwStratumLogLik r₀ r₁ j θ' ν ω' (y j)) θ) ω) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (deriv (fun ω' ↦ deriv (fun ν' ↦ cwStratumLogLik r₀ r₁ j θ ν' ω' (y j)) ν) ω) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) ω := HasDerivAt.fun_sum fun j _ ↦ by
    have hd1 := hasDerivAt_cwStratum_cross_theta (hr₀ j) (hr₁ j) θ hν hω (y j)
    have hd2 := hasDerivAt_cwStratum_cross_nu (hr₀ j) (hr₁ j) θ hν hω (y j)
    rw [hd1.deriv, hd2.deriv]; exact (hd1.smul_const _).add (hd2.smul_const _)
  rw [(hder.congr_of_eventuallyEq hev).hasFDerivAt.fderiv]
  apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearMap.toSpanSingleton_apply, add_apply, sum_apply, smul_apply, L₁, L₂,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, cwStratum_crossDeriv_theta (hr₀ _) (hr₁ _) θ hν hω,
    cwStratum_crossDeriv_nu (hr₀ _) (hr₁ _) θ hν hω]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  field_simp [hν.ne', (cwRiskDenom_pos (hr₀ j) (hr₁ j) θ hν hω).ne']; ring

/-- Under the assumed Gamma–Poisson family `cwAssumedMeasure`, the Fisher cross-information blocks
`č_i_{θω}` and `č_i_{νω}` vanish identically for all `(θ, ν, ω) ∈ ℝ × (0, ∞) × (0, ∞)`. -/
theorem cwAssumedCrossDeriv_eq_zero {ι : Type*} [Fintype ι] {r₀ r₁ : ι → ℝ}
    (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j) (θ : ℝ) {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) :
    assumedCrossDeriv (fun p ω' ↦ cwAssumedMeasure r₀ r₁ p.1 p.2 ω')
      (cwPairParamLogLik r₀ r₁) (θ, ν) ω = 0 := by
  let L₁ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let L₂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let c₀ := ∑ j : ι, ((-cwRiskDeriv r₀ r₁ j θ * cwRiskSum r₀ r₁ j θ /
        (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2) • L₁ +
      (cwRiskSum r₀ r₁ j θ ^ 2 / (ν * (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2)) • L₂)
  let C : ι → (ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) := fun j ↦
    (ν * cwRiskDeriv r₀ r₁ j θ / (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2) • L₁ +
      (-cwRiskSum r₀ r₁ j θ / (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2) • L₂
  have : IsProbabilityMeasure (gammaMeasure ω (ν * ω)) :=
    isProbabilityMeasure_gammaMeasure hω (mul_pos hν hω)
  have : IsProbabilityMeasure (cwAssumedMeasure r₀ r₁ θ ν ω) := by
    rw [cwAssumedMeasure_def]; infer_instance
  rw [assumedCrossDeriv_def, expectedCrossDeriv_def]
  simp_rw [cwPairParamLogLik_crossFDeriv_eq hr₀ hr₁ θ hν hω]
  have hC := fun j ↦ (cwAssumed_moments hr₀ hr₁ θ hν hω j).2.1.smul_const (C j)
  rw [integral_add (integrable_const c₀) (integrable_finsetSum Finset.univ fun j _ ↦ hC j),
    integral_const, show (cwAssumedMeasure r₀ r₁ θ ν ω).real Set.univ • c₀ = c₀ by simp,
    integral_finsetSum Finset.univ fun j _ ↦ hC j,
    show (∑ j : ι, ∫ y : ι → ℕ × ℕ, (((y j).2 + (y j).1 : ℕ) : ℝ) • C j
      ∂cwAssumedMeasure r₀ r₁ θ ν ω) = ∑ j : ι, (cwRiskSum r₀ r₁ j θ / ν) • C j from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_smul_const, (cwAssumed_moments hr₀ hr₁ θ hν hω j).2.2.2.1]]
  simp only [c₀, C]; rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
  simp only [add_apply, smul_apply, zero_apply, L₁, L₂, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hν.ne', (cwRiskDenom_pos (hr₀ j) (hr₁ j) θ hν hω).ne']; ring

/-- Local `m`-orthogonality `(θ^*, ν₀) ⊥_m (0, ∞)` at the mean-matching point `(θ^*, ν₀)`:
by `corollOrthog_localPsi`, matching `𝔼_m[S_j] = r_j(θ^*) / ν₀` with the assumed Gamma–Poisson
expectation implies `i_{θω}(θ^*, ν₀, ω) = 0` and `i_{νω}(θ^*, ν₀, ω) = 0` for all `ω > 0`. -/
theorem cw_isLocalMOrthogonalPsi_at_true {ι : Type*} [Fintype ι]
    {μ_γ : Measure ℝ} [IsProbabilityMeasure μ_γ] {r₀ r₁ : ι → ℝ}
    (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j) (θStar : ℝ) {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    (hγ_nonneg : 0 ≤ᵐ[μ_γ] id) (hγ_int : Integrable id μ_γ) (hmean : ∫ γ, γ ∂μ_γ = 1 / ν₀) :
    IsLocalMOrthogonalPsi (cwSampleMeasure μ_γ r₀ r₁ θStar)
      (cwPairParamLogLik r₀ r₁) (θStar, ν₀) (Ioi 0) := by
  let L₁ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let L₂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine corollOrthog_localPsi (ν := fun p ω ↦ cwAssumedMeasure r₀ r₁ p.1 p.2 ω)
    (cwPairParamLogLik r₀ r₁) (θStar, ν₀) (Ioi 0)
    (fun ω hω ↦ by have := isProbabilityMeasure_gammaMeasure hω (mul_pos hν₀ hω)
                   rw [cwAssumedMeasure_def]; infer_instance)
    (fun ω ↦ ∑ j : ι, ((-cwRiskDeriv r₀ r₁ j θStar * cwRiskSum r₀ r₁ j θStar /
          (cwRiskDenom r₀ r₁ j θStar ν₀ ω) ^ 2) • L₁ +
        (cwRiskSum r₀ r₁ j θStar ^ 2 / (ν₀ * (cwRiskDenom r₀ r₁ j θStar ν₀ ω) ^ 2)) • L₂))
    (fun ω j ↦ (ν₀ * cwRiskDeriv r₀ r₁ j θStar / (cwRiskDenom r₀ r₁ j θStar ν₀ ω) ^ 2) • L₁ +
        (-cwRiskSum r₀ r₁ j θStar / (cwRiskDenom r₀ r₁ j θStar ν₀ ω) ^ 2) • L₂)
    (fun _ j y ↦ (((y j).2 + (y j).1 : ℕ) : ℝ))
    (fun ω hω y ↦ cwPairParamLogLik_crossFDeriv_eq hr₀ hr₁ θStar hν₀ hω y)
    (fun _ _ j ↦ (cwTrue_moments hr₀ hr₁ θStar hγ_nonneg hγ_int hmean j).1)
    (fun ω hω j ↦ (cwAssumed_moments hr₀ hr₁ θStar hν₀ hω j).2.1)
    (fun ω hω j ↦ by rw [(cwTrue_moments hr₀ hr₁ θStar hγ_nonneg hγ_int hmean j).2.2.1,
      (cwAssumed_moments hr₀ hr₁ θStar hν₀ hω j).2.2.2.1])
    (fun ω hω ↦ cwAssumedCrossDeriv_eq_zero hr₀ hr₁ θStar hν₀ hω)

private lemma fderiv_scalar_eq_smul_one {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    fderiv ℝ f x = f' • (1 : ℝ →L[ℝ] ℝ) := by
  rw [hf.hasFDerivAt.fderiv]; apply ContinuousLinearMap.ext; intro v; simp [smul_eq_mul, mul_comm]

private lemma cw_stratum_score_integrals {ι : Type*} [Fintype ι] {μ_γ : Measure ℝ}
    [IsProbabilityMeasure μ_γ] {r₀ r₁ : ι → ℝ} (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j)
    (θStar θ : ℝ) {ν₀ ν ω : ℝ} (hγ_nonneg : 0 ≤ᵐ[μ_γ] id) (hγ_int : Integrable id μ_γ)
    (hmean : ∫ γ, γ ∂μ_γ = 1 / ν₀) (j : ι) :
    let μ := cwSampleMeasure μ_γ r₀ r₁ θStar
    let fθ : (ι → ℕ × ℕ) → ℝ := fun y ↦ (((y j).1 : ℝ) - ((y j).2 : ℝ)) -
      ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) * cwRiskDeriv r₀ r₁ j θ / cwRiskDenom r₀ r₁ j θ ν ω
    let fν : (ι → ℕ × ℕ) → ℝ := fun y ↦ ω / ν -
      ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) * ω / cwRiskDenom r₀ r₁ j θ ν ω
    Integrable fθ μ ∧ Integrable fν μ ∧
    (∫ y, fθ y ∂μ = cwRiskDeriv r₀ r₁ j θStar / ν₀ -
      (cwRiskSum r₀ r₁ j θStar / ν₀ + ω) * cwRiskDeriv r₀ r₁ j θ / cwRiskDenom r₀ r₁ j θ ν ω) ∧
    (∫ y, fν y ∂μ = ω / ν -
      (cwRiskSum r₀ r₁ j θStar / ν₀ + ω) * ω / cwRiskDenom r₀ r₁ j θ ν ω) := by
  intro μ fθ fν
  have hm := cwTrue_moments hr₀ hr₁ θStar hγ_nonneg hγ_int hmean j
  have hSω := hm.1.add (integrable_const ω)
  have hmulθ := (hSω.mul_const (cwRiskDeriv r₀ r₁ j θ)).div_const (cwRiskDenom r₀ r₁ j θ ν ω)
  have hmulν := (hSω.mul_const ω).div_const (cwRiskDenom r₀ r₁ j θ ν ω)
  have hvalSω : ∫ y : ι → ℕ × ℕ, ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) ∂μ =
      cwRiskSum r₀ r₁ j θStar / ν₀ + ω := by
    erw [integral_add hm.1 (integrable_const ω), hm.2.2.1, integral_const]; simp
  refine ⟨hm.2.1.sub hmulθ, (integrable_const (ω / ν)).sub hmulν, ?_, ?_⟩
  · erw [integral_sub hm.2.1 hmulθ, hm.2.2.2, integral_div, integral_mul_const, hvalSω]
  · erw [integral_sub (integrable_const (ω / ν)) hmulν, integral_const, integral_div,
      integral_mul_const, hvalSω]; simp

private lemma cw_expectedScore_theta_eq {ι : Type*} [Fintype ι] {μ_γ : Measure ℝ}
    [IsProbabilityMeasure μ_γ] {r₀ r₁ : ι → ℝ} (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j)
    (θStar θ : ℝ) {ν₀ ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω)
    (hγ_nonneg : 0 ≤ᵐ[μ_γ] id) (hγ_int : Integrable id μ_γ) (hmean : ∫ γ, γ ∂μ_γ = 1 / ν₀) :
    expectedScorePsi (cwSampleMeasure μ_γ r₀ r₁ θStar)
      (fun θ' (p : ℝ × ℝ) y ↦ cwPoissonLogLik r₀ r₁ θ' p.1 p.2 y) θ (ν, ω) =
      (∑ j : ι, (cwRiskDeriv r₀ r₁ j θStar / ν₀ - (cwRiskSum r₀ r₁ j θStar / ν₀ + ω) *
        cwRiskDeriv r₀ r₁ j θ / cwRiskDenom r₀ r₁ j θ ν ω)) • (1 : ℝ →L[ℝ] ℝ) := by
  have hs := fun j ↦ cw_stratum_score_integrals hr₀ hr₁ θStar θ (ν := ν) (ω := ω)
    hγ_nonneg hγ_int hmean j
  rw [expectedScorePsi_def, show (fun y : ι → ℕ × ℕ ↦
      fderiv ℝ (fun θ' ↦ cwPoissonLogLik r₀ r₁ θ' ν ω y) θ) = fun y ↦
      (∑ j : ι, ((((y j).1 : ℝ) - ((y j).2 : ℝ)) - ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) *
        cwRiskDeriv r₀ r₁ j θ / cwRiskDenom r₀ r₁ j θ ν ω)) • (1 : ℝ →L[ℝ] ℝ) from funext fun y ↦
      fderiv_scalar_eq_smul_one (HasDerivAt.fun_sum fun j _ ↦
        hasDerivAt_cwStratumLogLik_theta (hr₀ j) (hr₁ j) θ hν hω (y j))]
  rw [integral_smul_const, integral_finsetSum Finset.univ fun j _ ↦ (hs j).1]
  exact congrArg (· • (1 : ℝ →L[ℝ] ℝ)) (Finset.sum_congr rfl fun j _ ↦ (hs j).2.2.1)

private lemma cw_expectedScore_nu_eq {ι : Type*} [Fintype ι] {μ_γ : Measure ℝ}
    [IsProbabilityMeasure μ_γ] {r₀ r₁ : ι → ℝ} (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j)
    (θStar θ : ℝ) {ν₀ ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω)
    (hγ_nonneg : 0 ≤ᵐ[μ_γ] id) (hγ_int : Integrable id μ_γ) (hmean : ∫ γ, γ ∂μ_γ = 1 / ν₀) :
    expectedScoreLambda (cwSampleMeasure μ_γ r₀ r₁ θStar)
      (fun θ' ν' y ↦ cwPoissonLogLik r₀ r₁ θ' ν' ω y) θ ν =
      (∑ j : ι, (ω / ν - (cwRiskSum r₀ r₁ j θStar / ν₀ + ω) * ω / cwRiskDenom r₀ r₁ j θ ν ω)) •
        (1 : ℝ →L[ℝ] ℝ) := by
  have hs := fun j ↦ cw_stratum_score_integrals hr₀ hr₁ θStar θ (ν := ν) (ω := ω)
    hγ_nonneg hγ_int hmean j
  rw [expectedScoreLambda_def, show (fun y : ι → ℕ × ℕ ↦
      fderiv ℝ (fun ν' ↦ cwPoissonLogLik r₀ r₁ θ ν' ω y) ν) = fun y ↦
      (∑ j : ι, (ω / ν - ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) * ω /
        cwRiskDenom r₀ r₁ j θ ν ω)) • (1 : ℝ →L[ℝ] ℝ) from funext fun y ↦
      fderiv_scalar_eq_smul_one (HasDerivAt.fun_sum fun j _ ↦
        hasDerivAt_cwStratumLogLik_nu (hr₀ j) (hr₁ j) θ hν hω (y j))]
  rw [integral_smul_const, integral_finsetSum Finset.univ fun j _ ↦ (hs j).2.1]
  exact congrArg (· • (1 : ℝ →L[ℝ] ℝ)) (Finset.sum_congr rfl fun j _ ↦ (hs j).2.2.2)

private lemma cw_expectedScore_pair_eq {ι : Type*} [Fintype ι] {μ_γ : Measure ℝ}
    [IsProbabilityMeasure μ_γ] {r₀ r₁ : ι → ℝ} (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j)
    (θStar θ : ℝ) {ν₀ ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω)
    (hγ_nonneg : 0 ≤ᵐ[μ_γ] id) (hγ_int : Integrable id μ_γ) (hmean : ∫ γ, γ ∂μ_γ = 1 / ν₀) :
    expectedScorePsi (cwSampleMeasure μ_γ r₀ r₁ θStar) (cwPairParamLogLik r₀ r₁) (θ, ν) ω =
      (∑ j : ι, (cwRiskDeriv r₀ r₁ j θStar / ν₀ - (cwRiskSum r₀ r₁ j θStar / ν₀ + ω) *
        cwRiskDeriv r₀ r₁ j θ / cwRiskDenom r₀ r₁ j θ ν ω)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (∑ j : ι, (ω / ν - (cwRiskSum r₀ r₁ j θStar / ν₀ + ω) * ω / cwRiskDenom r₀ r₁ j θ ν ω)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ := by
  have hs := fun j ↦ cw_stratum_score_integrals hr₀ hr₁ θStar θ (ν := ν) (ω := ω)
    hγ_nonneg hγ_int hmean j
  rw [expectedScorePsi_def, show (fun y : ι → ℕ × ℕ ↦
      fderiv ℝ (fun p : ℝ × ℝ ↦ cwPairParamLogLik r₀ r₁ p ω y) (θ, ν)) = fun y ↦ ∑ j : ι,
      (((((y j).1 : ℝ) - ((y j).2 : ℝ)) - ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) *
          cwRiskDeriv r₀ r₁ j θ / cwRiskDenom r₀ r₁ j θ ν ω) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (ω / ν - ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) * ω / cwRiskDenom r₀ r₁ j θ ν ω) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) from funext fun y ↦
      (HasFDerivAt.fun_sum fun j _ ↦
        hasFDerivAt_cwStratumLogLik_pair (hr₀ j) (hr₁ j) θ hν hω (y j)).fderiv]
  erw [integral_finsetSum Finset.univ fun j _ ↦
    ((hs j).1.smul_const _).add ((hs j).2.1.smul_const _)]
  rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  erw [integral_add ((hs j).1.smul_const _) ((hs j).2.1.smul_const _),
    integral_smul_const, integral_smul_const, (hs j).2.2.1, (hs j).2.2.2]

/-- At the true treatment parameter `θStar` and mean-matching inverse scale `ν₀`
(`𝔼_m[γ_j] = 1 / ν₀`), the expected `θ`-score of `cwPoissonLogLik` vanishes for every `ω > 0`. -/
theorem cw_expectedScore_theta_eq_zero {ι : Type*} [Fintype ι] {μ_γ : Measure ℝ}
    [IsProbabilityMeasure μ_γ] {r₀ r₁ : ι → ℝ} (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j)
    (θStar : ℝ) {ν₀ ω : ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hγ_nonneg : 0 ≤ᵐ[μ_γ] id)
    (hγ_int : Integrable id μ_γ) (hmean : ∫ γ, γ ∂μ_γ = 1 / ν₀) :
    expectedScorePsi (cwSampleMeasure μ_γ r₀ r₁ θStar)
      (fun θ (p : ℝ × ℝ) y ↦ cwPoissonLogLik r₀ r₁ θ p.1 p.2 y) θStar (ν₀, ω) = 0 := by
  rw [cw_expectedScore_theta_eq hr₀ hr₁ θStar θStar hν₀ hω hγ_nonneg hγ_int hmean,
    Finset.sum_eq_zero fun j _ ↦ by
      have hR := (cwRiskDenom_pos (hr₀ j) (hr₁ j) θStar hν₀ hω).ne'
      rw [cwRiskDenom_apply] at hR ⊢; field_simp [hν₀.ne', hR]; ring, zero_smul]

/-- At `(θStar, ν₀)` (`𝔼_m[γ_j] = 1 / ν₀`), the expected `ν`-score of `cwPoissonLogLik` vanishes
for every `ω > 0`. -/
theorem cw_expectedScore_nu_eq_zero {ι : Type*} [Fintype ι] {μ_γ : Measure ℝ}
    [IsProbabilityMeasure μ_γ] {r₀ r₁ : ι → ℝ} (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j)
    (θStar : ℝ) {ν₀ ω : ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hγ_nonneg : 0 ≤ᵐ[μ_γ] id)
    (hγ_int : Integrable id μ_γ) (hmean : ∫ γ, γ ∂μ_γ = 1 / ν₀) :
    expectedScoreLambda (cwSampleMeasure μ_γ r₀ r₁ θStar)
      (fun θ ν y ↦ cwPoissonLogLik r₀ r₁ θ ν ω y) θStar ν₀ = 0 := by
  rw [cw_expectedScore_nu_eq hr₀ hr₁ θStar θStar hν₀ hω hγ_nonneg hγ_int hmean,
    Finset.sum_eq_zero fun j _ ↦ by
      have hR := (cwRiskDenom_pos (hr₀ j) (hr₁ j) θStar hν₀ hω).ne'
      rw [cwRiskDenom_apply] at hR ⊢
      have hR' : cwRiskSum r₀ r₁ j θStar + ω * ν₀ ≠ 0 := by rw [mul_comm]; exact hR
      field_simp [hν₀.ne', hR']; ring, zero_smul]

/-- Cox–Wong stratified two-group Poisson consistency: when the true random-effects distribution
`μ_γ` is supported on `[0, ∞)` with finite mean `1 / ν₀` (`ν₀ > 0`), `(θStar, ν₀)` is locally
`m`-orthogonal to `ω ∈ (0, ∞)` and every score limit `(θ₀, ν_lim, ω₀)` with `ν_lim > 0`, `ω₀ > 0`
satisfies `θ₀ = θStar` and `ν_lim = ν₀`. -/
theorem propCWPoisson {ι : Type*} [Fintype ι] [Nonempty ι] {μ_γ : Measure ℝ}
    [IsProbabilityMeasure μ_γ] {r₀ r₁ : ι → ℝ} (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j)
    {Θ 𝒩 Ω : Set ℝ} (h𝒩 : 𝒩 ⊆ Ioi 0) (hΩ : Ω ⊆ Ioi 0) {θ₀ θStar ν_lim ν₀ ω₀ : ℝ}
    (hν₀ : 0 < ν₀) (hγ_nonneg : 0 ≤ᵐ[μ_γ] id) (hγ_int : Integrable id μ_γ)
    (hmean : ∫ γ, γ ∂μ_γ = 1 / ν₀) (hlim : IsScoreLimit (cwSampleMeasure μ_γ r₀ r₁ θStar)
      (cwPairParamLogLik r₀ r₁) (Θ ×ˢ 𝒩) Ω (θ₀, ν_lim) ω₀) :
    IsLocalMOrthogonalPsi (cwSampleMeasure μ_γ r₀ r₁ θStar)
      (cwPairParamLogLik r₀ r₁) (θStar, ν₀) (Ioi 0) ∧ θ₀ = θStar ∧ ν_lim = ν₀ := by
  have horth := cw_isLocalMOrthogonalPsi_at_true hr₀ hr₁ θStar hν₀ hγ_nonneg hγ_int hmean
  rcases (isScoreLimit_iff _ _ _ _ _ _).mp hlim with ⟨⟨_, hν_mem⟩, hω_mem, hscore, _⟩
  have hν_lim : 0 < ν_lim := h𝒩 hν_mem; have hω₀ : 0 < ω₀ := hΩ hω_mem
  rw [cw_expectedScore_pair_eq hr₀ hr₁ θStar θ₀ hν_lim hω₀ hγ_nonneg hγ_int hmean] at hscore
  have heq_θ : ∑ j : ι, (cwRiskDeriv r₀ r₁ j θStar / ν₀ - (cwRiskSum r₀ r₁ j θStar / ν₀ + ω₀) *
      cwRiskDeriv r₀ r₁ j θ₀ / cwRiskDenom r₀ r₁ j θ₀ ν_lim ω₀) = 0 := by
    simpa using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (1, 0)) hscore
  have heq_ν : ∑ j : ι, (ω₀ / ν_lim - (cwRiskSum r₀ r₁ j θStar / ν₀ + ω₀) * ω₀ /
      cwRiskDenom r₀ r₁ j θ₀ ν_lim ω₀) = 0 := by
    simpa using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1)) hscore
  set u₁ := Real.exp θStar / ν₀; set u₀ := Real.exp (-θStar) / ν₀
  set v₁ := Real.exp θ₀ / ν_lim; set v₀ := Real.exp (-θ₀) / ν_lim
  have hu₁ := div_pos (Real.exp_pos θStar) hν₀; have hu₀ := div_pos (Real.exp_pos (-θStar)) hν₀
  have hv₁ := div_pos (Real.exp_pos θ₀) hν_lim; have hv₀ := div_pos (Real.exp_pos (-θ₀)) hν_lim
  set c₁ := v₁ / u₁; set c₀ := v₀ / u₀
  have hc₁_pos := div_pos hv₁ hu₁; have hc₀_pos := div_pos hv₀ hu₀
  let m₁ : ι → ℝ := fun j ↦ r₁ j * u₁; let m₀ : ι → ℝ := fun j ↦ r₀ j * u₀
  let A : ι → ℝ := fun j ↦ m₁ j + m₀ j + ω₀; let B : ι → ℝ := fun j ↦ c₁ * m₁ j + c₀ * m₀ j + ω₀
  have hm₁_pos : ∀ j, 0 < m₁ j := fun j ↦ mul_pos (hr₁ j) hu₁
  have hm₀_pos : ∀ j, 0 < m₀ j := fun j ↦ mul_pos (hr₀ j) hu₀
  have hB_pos : ∀ j, 0 < B j := fun j ↦
    add_pos (add_pos (mul_pos hc₁_pos (hm₁_pos j)) (mul_pos hc₀_pos (hm₀_pos j))) hω₀
  have hR_eq : ∀ j, cwRiskDenom r₀ r₁ j θ₀ ν_lim ω₀ = ν_lim * B j := fun j ↦ by
    simp only [cwRiskDenom_apply, cwRiskSum_apply, B, m₁, m₀, c₁, c₀, u₁, u₀, v₁, v₀]
    field_simp [hu₁.ne', hu₀.ne', hν₀.ne', hν_lim.ne']; ring
  let T₁ := ∑ j : ι, m₁ j * (B j - c₁ * A j) / B j
  let T₀ := ∑ j : ι, m₀ j * (B j - c₀ * A j) / B j
  let Tω := ∑ j : ι, ω₀ * (B j - A j) / B j
  have hT_sum : T₁ + T₀ + Tω = 0 := by
    simp only [T₁, T₀, Tω, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [A, B]; field_simp [(hB_pos j).ne']; ring
  have hT_diff : T₁ - T₀ = 0 := by
    rw [← heq_θ]; simp only [T₁, T₀, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hR_eq j, cwRiskDeriv_apply, cwRiskSum_apply, cwRiskDeriv_apply]
    simp only [A, m₁, m₀, c₁, c₀, u₁, u₀, v₁, v₀]
    field_simp [(hB_pos j).ne', hν₀.ne', hν_lim.ne', hu₁.ne', hu₀.ne']; ring
  have hTω_eq : Tω = ν_lim * ∑ j : ι, (ω₀ / ν_lim -
      (cwRiskSum r₀ r₁ j θStar / ν₀ + ω₀) * ω₀ / cwRiskDenom r₀ r₁ j θ₀ ν_lim ω₀) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hR_eq j, cwRiskSum_apply]; simp only [A, m₁, m₀, u₁, u₀]
    field_simp [(hB_pos j).ne', hν₀.ne', hν_lim.ne']; ring
  rw [heq_ν, mul_zero] at hTω_eq
  have hT₁_zero : T₁ = 0 := by linarith
  have hT₀_zero : T₀ = 0 := by linarith
  have hc_one : c₁ = 1 ∧ c₀ = 1 := by
    by_contra hne; by_cases hmax : 1 < max c₁ c₀
    · by_cases hcmp : c₀ ≤ c₁
      · have hc₁_gt : 1 < c₁ := by rwa [max_eq_left hcmp] at hmax
        linarith [show T₁ < 0 from Finset.sum_neg (fun j _ ↦ div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (hm₁_pos j) (by simp only [A, B]; nlinarith [hm₀_pos j]))
          (hB_pos j)) Finset.univ_nonempty]
      · push Not at hcmp; have hc₀_gt : 1 < c₀ := by rwa [max_eq_right hcmp.le] at hmax
        linarith [show T₀ < 0 from Finset.sum_neg (fun j _ ↦ div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (hm₀_pos j) (by simp only [A, B]; nlinarith [hm₁_pos j]))
          (hB_pos j)) Finset.univ_nonempty]
    · push Not at hmax
      have hc₁ := (le_max_left c₁ c₀).trans hmax; have hc₀ := (le_max_right c₁ c₀).trans hmax
      have hlt : c₁ < 1 ∨ c₀ < 1 := by
        by_contra hall; push Not at hall
        exact hne ⟨le_antisymm hc₁ hall.1, le_antisymm hc₀ hall.2⟩
      linarith [show Tω < 0 from Finset.sum_neg (fun j _ ↦ div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg hω₀ (by
          rcases hlt with h1 | h0 <;> (simp only [A, B]; nlinarith [hm₁_pos j, hm₀_pos j])))
        (hB_pos j)) Finset.univ_nonempty]
  have hv₁_eq : v₁ = u₁ := (div_eq_one_iff_eq hu₁.ne').mp hc_one.1
  have hv₀_eq : v₀ = u₀ := (div_eq_one_iff_eq hu₀.ne').mp hc_one.2
  have hsq_eq : ν_lim ^ 2 = ν₀ ^ 2 := by
    have hinv : v₁ * v₀ = u₁ * u₀ := by rw [hv₁_eq, hv₀_eq]
    simp only [v₁, v₀, u₁, u₀] at hinv
    rw [div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add, add_neg_cancel,
      add_neg_cancel, Real.exp_zero, ← sq, ← sq] at hinv
    field_simp [hν_lim.ne', hν₀.ne'] at hinv; linarith
  have hν_eq : ν_lim = ν₀ := by nlinarith
  exact ⟨horth, Real.exp_injective ((div_left_inj₀ hν₀.ne').mp (by simpa [v₁, u₁, hν_eq] using
    hv₁_eq)), hν_eq⟩

/-! ### Misspecified two-stratum counterexamples away from `ν = ν₀` -/

private lemma cwErratumMu_props :
    let μ_γ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (3 / 2 : ℝ)
    IsProbabilityMeasure μ_γ ∧ (∀ ν > 0, ∀ ω > 0, μ_γ ≠ gammaMeasure ω (ν * ω)) ∧
    0 ≤ᵐ[μ_γ] (id : ℝ → ℝ) ∧ Integrable (id : ℝ → ℝ) μ_γ ∧ ∫ γ, γ ∂μ_γ = 1 / (1 : ℝ) := by
  intro μ_γ
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hhalf_pos : (0 : ℝ≥0∞) < 1 / 2 := ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top
  have hprob : IsProbabilityMeasure μ_γ := ⟨by
    simp only [μ_γ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]⟩
  have hne_gamma : ∀ ν > 0, ∀ ω > 0, μ_γ ≠ gammaMeasure ω (ν * ω) := fun ν _ ω _ heq ↦ by
    have hmeas : MeasurableSet ({(1 / 2 : ℝ)} : Set ℝ) := measurableSet_singleton _
    have hlhs : μ_γ {(1 / 2 : ℝ)} ≠ 0 := by
      simp only [μ_γ, add_apply, smul_apply, Measure.dirac_apply' _ hmeas,
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, smul_eq_mul, mul_one]
      exact ne_of_gt (lt_of_lt_of_le hhalf_pos le_self_add)
    have hrhs : gammaMeasure ω (ν * ω) {(1 / 2 : ℝ)} = 0 := by
      change (volume.withDensity _) {(1 / 2 : ℝ)} = 0
      rw [withDensity_apply _ hmeas, Measure.restrict_eq_zero.mpr Real.volume_singleton,
        lintegral_zero_measure]
    exact hlhs (heq ▸ hrhs)
  have hnonneg : 0 ≤ᵐ[μ_γ] (id : ℝ → ℝ) := by
    rw [Filter.EventuallyLE, ae_iff]; change μ_γ {x : ℝ | ¬ (0 : ℝ) ≤ x} = 0; simp [μ_γ]; norm_num
  have hd1 := (integrable_dirac (a := (1 / 2 : ℝ)) (f := id) (by simp)).smul_measure hhalf
  have hd2 := (integrable_dirac (a := (3 / 2 : ℝ)) (f := id) (by simp)).smul_measure hhalf
  refine ⟨hprob, hne_gamma, hnonneg, hd1.add_measure hd2, ?_⟩
  change ∫ γ, id γ ∂μ_γ = 1 / 1
  rw [integral_add_measure hd1 hd2, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac]; simp; norm_num

/-- Concrete misspecified two-stratum (`Fin 2`) counterexample showing that away from the true
inverse-mean `ν₀ = 1` (at `ν = 2 > 0`, `ω = 1 > 0`), both the `(θ, ω)` and `(ν, ω)` expected
cross-partial derivatives of `cwPairParamLogLik` are nonzero (`77 / 225` and `-181 / 450`), so
`IsMOrthogonalAt` fails for `ν ≠ ν₀`. -/
theorem cwErratum_orthogonality_away_from_true_nu :
    let μ_γ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (3 / 2 : ℝ)
    let r₀ : Fin 2 → ℝ := ![1, 1]; let r₁ : Fin 2 → ℝ := ![2, 3]
    let μ := cwSampleMeasure μ_γ r₀ r₁ 0
    IsProbabilityMeasure μ_γ ∧ (∀ ν > 0, ∀ ω > 0, μ_γ ≠ gammaMeasure ω (ν * ω)) ∧
    ∫ γ, γ ∂μ_γ = 1 / (1 : ℝ) ∧
    expectedCrossDeriv μ (cwPairParamLogLik r₀ r₁) (0, 2) 1 1 (1, 0) = 77 / 225 ∧
    expectedCrossDeriv μ (cwPairParamLogLik r₀ r₁) (0, 2) 1 1 (0, 1) = -181 / 450 ∧
    ¬ IsMOrthogonalAt μ (cwPairParamLogLik r₀ r₁) (0, 2) 1 := by
  intro μ_γ r₀ r₁ μ
  rcases cwErratumMu_props with ⟨hprob_γ, hne_gamma, hnonneg, hint_γ, hmean⟩
  have : IsProbabilityMeasure μ_γ := hprob_γ
  have hr₀ : ∀ j : Fin 2, 0 < r₀ j := fun j ↦ by fin_cases j <;> norm_num [r₀]
  have hr₁ : ∀ j : Fin 2, 0 < r₁ j := fun j ↦ by fin_cases j <;> norm_num [r₁]
  let L₁ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let L₂ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let c₀ := ∑ j : Fin 2, ((-cwRiskDeriv r₀ r₁ j 0 * cwRiskSum r₀ r₁ j 0 /
        (cwRiskDenom r₀ r₁ j 0 2 1) ^ 2) • L₁ +
      (cwRiskSum r₀ r₁ j 0 ^ 2 / (2 * (cwRiskDenom r₀ r₁ j 0 2 1) ^ 2)) • L₂)
  let C : Fin 2 → (ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ)) := fun j ↦
    (2 * cwRiskDeriv r₀ r₁ j 0 / (cwRiskDenom r₀ r₁ j 0 2 1) ^ 2) • L₁ +
      (-cwRiskSum r₀ r₁ j 0 / (cwRiskDenom r₀ r₁ j 0 2 1) ^ 2) • L₂
  have hcross : expectedCrossDeriv μ (cwPairParamLogLik r₀ r₁) (0, 2) 1 =
      c₀ + ∑ j : Fin 2, (cwRiskSum r₀ r₁ j 0 / 1) • C j := by
    dsimp only [μ]; rw [expectedCrossDeriv_def]
    simp_rw [cwPairParamLogLik_crossFDeriv_eq hr₀ hr₁ 0 two_pos one_pos]
    have hC := fun j ↦ (cwTrue_moments hr₀ hr₁ 0 hnonneg hint_γ hmean j).1.smul_const (C j)
    rw [integral_add (integrable_const c₀) (integrable_finsetSum Finset.univ fun j _ ↦ hC j),
      integral_const, show (cwSampleMeasure μ_γ r₀ r₁ 0).real Set.univ • c₀ = c₀ by simp,
      integral_finsetSum Finset.univ fun j _ ↦ hC j]
    refine congrArg (c₀ + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [integral_smul_const, (cwTrue_moments hr₀ hr₁ 0 hnonneg hint_γ hmean j).2.2.1]
  have hθω : expectedCrossDeriv μ (cwPairParamLogLik r₀ r₁) (0, 2) 1 1 (1, 0) = 77 / 225 := by
    rw [hcross]; simp [c₀, C, L₁, L₂, Fin.sum_univ_two, cwRiskSum_apply, cwRiskDeriv_apply,
      cwRiskDenom_apply, r₀, r₁]; norm_num
  have hνω : expectedCrossDeriv μ (cwPairParamLogLik r₀ r₁) (0, 2) 1 1 (0, 1) = -181 / 450 := by
    rw [hcross]; simp [c₀, C, L₁, L₂, Fin.sum_univ_two, cwRiskSum_apply, cwRiskDeriv_apply,
      cwRiskDenom_apply, r₀, r₁]; norm_num
  refine ⟨hprob_γ, hne_gamma, hmean, hθω, hνω, fun h0 ↦ ?_⟩
  have hv := congrArg (fun L : ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) ↦ L 1 (1, 0))
    ((isMOrthogonalAt_iff _ _ _ _).mp h0)
  rw [hθω] at hv; simp at hv

private lemma cw_secondDerivs_eq {ι : Type*} [Fintype ι] {r₀ r₁ : ι → ℝ} (hr₀ : ∀ j, 0 < r₀ j)
    (hr₁ : ∀ j, 0 < r₁ j) (θ : ℝ) {ν ω : ℝ} (hν : 0 < ν) (hω : 0 < ω) (y : ι → ℕ × ℕ) :
    (-deriv (fun θ' ↦ deriv (fun θ'' ↦ cwPoissonLogLik r₀ r₁ θ'' ν ω y) θ') θ =
      ∑ j : ι, (0 + ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) *
        ((cwRiskSum r₀ r₁ j θ * cwRiskDenom r₀ r₁ j θ ν ω - cwRiskDeriv r₀ r₁ j θ ^ 2) /
          (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2))) ∧
    (-deriv (fun ν' ↦ deriv (fun θ' ↦ cwPoissonLogLik r₀ r₁ θ' ν' ω y) θ) ν =
      ∑ j : ι, (0 + ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) *
        (-(cwRiskDeriv r₀ r₁ j θ * ω) / (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2))) ∧
    (-deriv (fun ν' ↦ deriv (fun ν'' ↦ cwPoissonLogLik r₀ r₁ θ ν'' ω y) ν') ν =
      ∑ j : ι, (ω / ν ^ 2 + ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) *
        (-(ω ^ 2) / (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2))) := by
  let gθ : ℝ → ℝ → ℝ := fun θ' ν' ↦ ∑ j : ι, ((((y j).1 : ℝ) - ((y j).2 : ℝ)) -
    ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) * cwRiskDeriv r₀ r₁ j θ' / cwRiskDenom r₀ r₁ j θ' ν' ω)
  let gν : ℝ → ℝ := fun ν' ↦ ∑ j : ι, (ω / ν' -
    ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) * ω / cwRiskDenom r₀ r₁ j θ ν' ω)
  have hd_rderiv : ∀ j : ι, HasDerivAt (cwRiskDeriv r₀ r₁ j) (cwRiskSum r₀ r₁ j θ) θ := fun j ↦ by
    rw [cwRiskDeriv_def, cwRiskSum_apply]
    exact (((hasDerivAt_neg θ).exp.const_mul (-r₀ j)).congr_deriv (by ring)).add
      ((Real.hasDerivAt_exp θ).const_mul (r₁ j))
  have hd_den_nu : ∀ j : ι, HasDerivAt (fun ν' : ℝ ↦ cwRiskDenom r₀ r₁ j θ ν' ω) ω ν := fun j ↦
    (((hasDerivAt_id ν).mul_const ω).const_add (cwRiskSum r₀ r₁ j θ)).congr_deriv (one_mul ω)
  refine ⟨?_, ?_, ?_⟩
  · have hev : (fun θ' ↦ deriv (fun θ'' ↦ cwPoissonLogLik r₀ r₁ θ'' ν ω y) θ') =ᶠ[𝓝 θ]
        fun θ' ↦ gθ θ' ν := Filter.Eventually.of_forall fun θ' ↦
      (HasDerivAt.fun_sum fun j _ ↦
        hasDerivAt_cwStratumLogLik_theta (hr₀ j) (hr₁ j) θ' hν hω _).deriv
    have hsum : HasDerivAt (fun θ' ↦ gθ θ' ν) (∑ j : ι, -(((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) *
        (cwRiskSum r₀ r₁ j θ * cwRiskDenom r₀ r₁ j θ ν ω - cwRiskDeriv r₀ r₁ j θ ^ 2) /
          (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2)) θ := HasDerivAt.fun_sum fun j _ ↦ by
      have hR := (cwRiskDenom_pos (hr₀ j) (hr₁ j) θ hν hω).ne'
      have hn := (hd_rderiv j).const_mul ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω)
      have hd : HasDerivAt (fun θ' ↦ cwRiskDenom r₀ r₁ j θ' ν ω) (cwRiskDeriv r₀ r₁ j θ) θ :=
        (hasDerivAt_cwRiskSum r₀ r₁ j θ).add_const (ν * ω)
      exact ((hasDerivAt_const θ _).sub (hn.div hd hR)).congr_deriv (by ring)
    rw [(hsum.congr_of_eventuallyEq hev).deriv, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · have hev : (fun ν' ↦ deriv (fun θ' ↦ cwPoissonLogLik r₀ r₁ θ' ν' ω y) θ) =ᶠ[𝓝 ν]
        fun ν' ↦ gθ θ ν' := (eventually_gt_nhds hν).mono fun ν' hν' ↦
      (HasDerivAt.fun_sum fun j _ ↦
        hasDerivAt_cwStratumLogLik_theta (hr₀ j) (hr₁ j) θ hν' hω _).deriv
    have hsum : HasDerivAt (fun ν' ↦ gθ θ ν') (∑ j : ι, ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) *
        (cwRiskDeriv r₀ r₁ j θ * ω) / (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2) ν :=
      HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_const ν _).sub ((hasDerivAt_const ν _).div
        (hd_den_nu j) (cwRiskDenom_pos (hr₀ j) (hr₁ j) θ hν hω).ne')).congr_deriv (by ring)
    rw [(hsum.congr_of_eventuallyEq hev).deriv, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · have hev : (fun ν' ↦ deriv (fun ν'' ↦ cwPoissonLogLik r₀ r₁ θ ν'' ω y) ν') =ᶠ[𝓝 ν] gν :=
      (eventually_gt_nhds hν).mono fun ν' hν' ↦ (HasDerivAt.fun_sum fun j _ ↦
        hasDerivAt_cwStratumLogLik_nu (hr₀ j) (hr₁ j) θ hν' hω _).deriv
    have hsum : HasDerivAt gν (∑ j : ι,
        (-ω / ν ^ 2 + ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) * ω ^ 2 /
          (cwRiskDenom r₀ r₁ j θ ν ω) ^ 2)) ν := HasDerivAt.fun_sum fun j _ ↦ by
      have h1 := ((hasDerivAt_const ν ω).div (hasDerivAt_id' ν) hν.ne').congr_deriv
        (show (0 * ν - ω * 1) / ν ^ 2 = -ω / ν ^ 2 by ring)
      exact (h1.sub ((hasDerivAt_const ν _).div (hd_den_nu j)
        (cwRiskDenom_pos (hr₀ j) (hr₁ j) θ hν hω).ne')).congr_deriv (by ring)
    rw [(hsum.congr_of_eventuallyEq hev).deriv, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma cw_integral_stratum_affine {ι : Type*} [Fintype ι] {μ_γ : Measure ℝ}
    [IsProbabilityMeasure μ_γ] {r₀ r₁ : ι → ℝ} (hr₀ : ∀ j, 0 < r₀ j) (hr₁ : ∀ j, 0 < r₁ j)
    (θStar : ℝ) {ν₀ : ℝ} (hγ_nonneg : 0 ≤ᵐ[μ_γ] id) (hγ_int : Integrable id μ_γ)
    (hmean : ∫ γ, γ ∂μ_γ = 1 / ν₀) (a b : ι → ℝ) (ω : ℝ) :
    ∫ y : ι → ℕ × ℕ, (∑ j : ι, (a j + ((((y j).2 + (y j).1 : ℕ) : ℝ) + ω) * b j))
      ∂cwSampleMeasure μ_γ r₀ r₁ θStar =
      ∑ j : ι, (a j + (cwRiskSum r₀ r₁ j θStar / ν₀ + ω) * b j) := by
  erw [integral_finsetSum Finset.univ fun j _ ↦ (integrable_const (a j)).add
    (((cwTrue_moments hr₀ hr₁ θStar hγ_nonneg hγ_int hmean j).1.add
      (integrable_const ω)).mul_const (b j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hm := cwTrue_moments hr₀ hr₁ θStar hγ_nonneg hγ_int hmean j
  erw [integral_add (integrable_const (a j)) ((hm.1.add (integrable_const ω)).mul_const (b j)),
    integral_const, integral_mul_const, integral_add hm.1 (integrable_const ω), hm.2.2.1,
    integral_const]; simp

/-- Concrete misspecified two-stratum (`Fin 2`) counterexample showing that away from `ν₀ = 1`
(at `θStar = 0`, `ν = 2`, `ω = 1`), `𝔼_m[∇_θ ℓ] = 8 / 15 ≠ 0`, `𝔼_m[∇_ν ℓ] = -19 / 30 ≠ 0`, and
even the weaker Cox–Wong linear combination `i^{θθ} g_θ + i^{θν} g_ν` fails to vanish
(`i_{νν} g_θ - i_{θν} g_ν = -17 / 100 ≠ 0`). -/
theorem cwErratum_coxWong_away_from_true_nu :
    let μ_γ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (3 / 2 : ℝ)
    let r₀ : Fin 2 → ℝ := ![1, 1]; let r₁ : Fin 2 → ℝ := ![2, 3]
    let μ := cwSampleMeasure μ_γ r₀ r₁ 0
    let g_θ := expectedScorePsi μ
      (fun θ (p : ℝ × ℝ) y ↦ cwPoissonLogLik r₀ r₁ θ p.1 p.2 y) 0 (2, 1) 1
    let g_ν := expectedScoreLambda μ (fun θ ν' y ↦ cwPoissonLogLik r₀ r₁ θ ν' 1 y) 0 2 1
    let i_θθ := ∫ y, -deriv (fun θ' ↦ deriv (fun θ'' ↦ cwPoissonLogLik r₀ r₁ θ'' 2 1 y) θ') 0 ∂μ
    let i_θν := ∫ y, -deriv (fun ν' ↦ deriv (fun θ' ↦ cwPoissonLogLik r₀ r₁ θ' ν' 1 y) 0) 2 ∂μ
    let i_νν := ∫ y, -deriv (fun ν' ↦ deriv (fun ν'' ↦ cwPoissonLogLik r₀ r₁ 0 ν'' 1 y) ν') 2 ∂μ
    let M := blockInfo (Matrix.of fun _ _ : Unit ↦ i_θθ) (Matrix.of fun _ _ : Unit ↦ i_θν)
      (Matrix.of fun _ _ : Unit ↦ i_θν) (Matrix.of fun _ _ : Unit ↦ i_νν)
    g_θ = 8 / 15 ∧ g_ν = -19 / 30 ∧ 0 < i_θθ * i_νν - i_θν ^ 2 ∧
    i_νν * g_θ - i_θν * g_ν = -17 / 100 ∧
    M⁻¹.toBlocks₁₁ () () * g_θ + M⁻¹.toBlocks₁₂ () () * g_ν ≠ 0 := by
  intro μ_γ r₀ r₁ μ g_θ g_ν i_θθ i_θν i_νν M
  rcases cwErratumMu_props with ⟨hprob_γ, _, hnonneg, hint_γ, hmean⟩
  have : IsProbabilityMeasure μ_γ := hprob_γ
  have hr₀ : ∀ j : Fin 2, 0 < r₀ j := fun j ↦ by fin_cases j <;> norm_num [r₀]
  have hr₁ : ∀ j : Fin 2, 0 < r₁ j := fun j ↦ by fin_cases j <;> norm_num [r₁]
  have hg_θ : g_θ = 8 / 15 := by
    dsimp only [g_θ, μ]
    rw [cw_expectedScore_theta_eq hr₀ hr₁ 0 0 two_pos one_pos hnonneg hint_γ hmean]
    simp [Fin.sum_univ_two, cwRiskSum_apply, cwRiskDeriv_apply, cwRiskDenom_apply, r₀, r₁]
    norm_num
  have hg_ν : g_ν = -19 / 30 := by
    dsimp only [g_ν, μ]; rw [cw_expectedScore_nu_eq hr₀ hr₁ 0 0 two_pos one_pos hnonneg
      hint_γ hmean]
    simp [Fin.sum_univ_two, cwRiskSum_apply, cwRiskDenom_apply, r₀, r₁]; norm_num
  have hi_θθ : i_θθ = 1129 / 225 := by
    dsimp only [i_θθ, μ]; simp_rw [(cw_secondDerivs_eq hr₀ hr₁ 0 two_pos one_pos _).1]
    rw [cw_integral_stratum_affine hr₀ hr₁ 0 hnonneg hint_γ hmean]
    simp [Fin.sum_univ_two, cwRiskSum_apply, cwRiskDeriv_apply, cwRiskDenom_apply, r₀, r₁]
    norm_num
  have hi_θν : i_θν = -197 / 450 := by
    dsimp only [i_θν, μ]; simp_rw [(cw_secondDerivs_eq hr₀ hr₁ 0 two_pos one_pos _).2.1]
    rw [cw_integral_stratum_affine hr₀ hr₁ 0 hnonneg hint_γ hmean]
    simp [Fin.sum_univ_two, cwRiskSum_apply, cwRiskDeriv_apply, cwRiskDenom_apply, r₀, r₁]
    norm_num
  have hi_νν : i_νν = 181 / 900 := by
    dsimp only [i_νν, μ]; simp_rw [(cw_secondDerivs_eq hr₀ hr₁ 0 two_pos one_pos _).2.2]
    rw [cw_integral_stratum_affine hr₀ hr₁ 0 hnonneg hint_γ hmean]
    simp [Fin.sum_univ_two, cwRiskSum_apply, cwRiskDenom_apply, r₀, r₁]; norm_num
  have hdet : 0 < i_θθ * i_νν - i_θν ^ 2 := by rw [hi_θθ, hi_θν, hi_νν]; norm_num
  refine ⟨hg_θ, hg_ν, hdet, by rw [hi_νν, hi_θν, hg_θ, hg_ν]; norm_num, fun hzero ↦ ?_⟩
  have := (propCoxWong_scalar_equiv i_θθ i_θν i_νν g_θ g_ν hdet.ne').mp hzero
  rw [hi_νν, hi_θν, hg_θ, hg_ν] at this; norm_num at this

end CoxWongPoisson

end

end Papers.arxiv_2402_05708
