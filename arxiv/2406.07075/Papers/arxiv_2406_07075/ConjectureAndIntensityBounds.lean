module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottmar Cronie, "New density/likelihood
   representations for Gibbs models based on generating functionals of point processes",
   arXiv:2406.07075, https://arxiv.org/abs/2406.07075. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07075.BetschJanossyAndThinning
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalProbability
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Empty-Configuration Generating Functional Conjecture, Likelihoods, and Intensity Bounds

Formalization of Section 3.1 (Conjecture 1, conjectural log-likelihood, partition function, score
function, hard-core MLE, likelihood ratio, Bayesian posterior, intensity decompositions, and void
probability bounds) from Ottmar Cronie, *New density/likelihood representations for Gibbs models
based on generating functionals of point processes*, arXiv:2406.07075v1, under standard Lean
axioms.

## Main declarations

- Empty-configuration generating functional conjecture:
  `Papers.arxiv_2406_07075.IsEmptyIntensityGenFun`,
  `Papers.arxiv_2406_07075.IsEmptyIntensityGenFun.voidProbConfig_eq_of_isBounded`,
  `Papers.arxiv_2406_07075.isEmptyIntensityGenFun_poisson_withDensity`,
  `Papers.arxiv_2406_07075.isPoissonRandomMeasure_of_isEmptyIntensityGenFun`,
  `Papers.arxiv_2406_07075.isEmptyIntensityGenFun_iff_isPoissonRandomMeasure`,
  `Papers.arxiv_2406_07075.IsEmptyIntensityGenFun.voidProbConfig_eq`,
  `Papers.arxiv_2406_07075.hardCore_not_isEmptyIntensityGenFun_real`.
- Conjectural log-likelihood, partition function, score identities, and hard-core MLE:
  `Papers.arxiv_2406_07075.betschJanossy_univ_of_isEmptyIntensityGenFun`,
  `Papers.arxiv_2406_07075.logLikelihood_betschJanossy_univ_of_voidExp`,
  `Papers.arxiv_2406_07075.logLikelihood_betschJanossy_univ_of_isEmptyIntensityGenFun`,
  `Papers.arxiv_2406_07075.partitionFun_betschJanossy_univ_of_isEmptyIntensityGenFun`,
  `Papers.arxiv_2406_07075.hasFDerivAt_logLikelihood_of_voidExp`,
  `Papers.arxiv_2406_07075.hasDerivAt_logLikelihood_of_voidExp`,
  `Papers.arxiv_2406_07075.deriv_logLikelihood_of_voidExp`,
  `Papers.arxiv_2406_07075.hasFDerivAt_logLikelihood_energy_of_voidExp`,
  `Papers.arxiv_2406_07075.hasDerivAt_logLikelihood_energy_of_voidExp`,
  `Papers.arxiv_2406_07075.score_mul_janossy_counterexample`,
  `Papers.arxiv_2406_07075.hardCorePapangelou`,
  `Papers.arxiv_2406_07075.hardCorePapangelou_zero_radius`,
  `Papers.arxiv_2406_07075.higherPapangelou_hardCore_empty`,
  `Papers.arxiv_2406_07075.betschJanossy_univ_hardCore_of_voidExp`,
  `Papers.arxiv_2406_07075.hardCore_mle_beta`,
  `Papers.arxiv_2406_07075.hardCore_mle_radius_counterexample`.
- Likelihood ratios and Bayesian posterior densities:
  `Papers.arxiv_2406_07075.janossyLikelihoodRatio_of_voidExp`,
  `Papers.arxiv_2406_07075.posteriorMeasure`,
  `Papers.arxiv_2406_07075.isProbabilityMeasure_posteriorMeasure`,
  `Papers.arxiv_2406_07075.posteriorMeasure_eq_withDensity`,
  `Papers.arxiv_2406_07075.posteriorMeasure_betschJanossy_of_voidExp`.
- Intensity decompositions and void-probability bounds:
  `Papers.arxiv_2406_07075.intensityFun_eq_add_compl`,
  `Papers.arxiv_2406_07075.intensityFun_real_eq_add_compl`,
  `Papers.arxiv_2406_07075.lam_empty_div_intensityFun_eq`,
  `Papers.arxiv_2406_07075.lam_empty_div_intensityFun_poisson`,
  `Papers.arxiv_2406_07075.IsAttractive.lam_empty_le_intensityFun`,
  `Papers.arxiv_2406_07075.IsAttractive.intensityFun_le_cond_nonempty`,
  `Papers.arxiv_2406_07075.IsRepulsive.intensityFun_le_lam_empty`,
  `Papers.arxiv_2406_07075.IsRepulsive.cond_nonempty_le_intensityFun`,
  `Papers.arxiv_2406_07075.IsAttractive.expNeg_intensityFun_le_voidProbConfig`,
  `Papers.arxiv_2406_07075.IsRepulsive.voidProbConfig_le_expNeg_intensityFun`.

## Source correspondence

- `main.tex` §3.1 (lines 1225–1488):
  - Conjecture 1 (lines 1241–1255): `IsEmptyIntensityGenFun`,
    `isEmptyIntensityGenFun_iff_isPoissonRandomMeasure`, `hardCore_not_isEmptyIntensityGenFun_real`.
  - Conjectural log-likelihood, partition function, score function (lines 1264–1358):
    `logLikelihood_betschJanossy_univ_of_voidExp`,
    `partitionFun_betschJanossy_univ_of_isEmptyIntensityGenFun`,
    `hasFDerivAt_logLikelihood_of_voidExp`, `hasDerivAt_logLikelihood_of_voidExp`,
    `hasFDerivAt_logLikelihood_energy_of_voidExp`,
    `hasDerivAt_logLikelihood_energy_of_voidExp`, `score_mul_janossy_counterexample`.
  - Hard-core model and MLE (lines 1361–1388): `hardCorePapangelou`,
    `higherPapangelou_hardCore_empty`, `betschJanossy_univ_hardCore_of_voidExp`,
    `hardCore_mle_beta`, `hardCore_mle_radius_counterexample`.
  - Likelihood ratio and Bayesian posterior (lines 1390–1445):
    `janossyLikelihoodRatio_of_voidExp`, `posteriorMeasure`,
    `posteriorMeasure_betschJanossy_of_voidExp`.
  - Intensity decompositions and void bounds (lines 1447–1476): `intensityFun_eq_add_compl`,
    `intensityFun_real_eq_add_compl`, `lam_empty_div_intensityFun_eq`,
    `IsAttractive.lam_empty_le_intensityFun`, `IsAttractive.intensityFun_le_cond_nonempty`,
    `IsRepulsive.intensityFun_le_lam_empty`, `IsRepulsive.cond_nonempty_le_intensityFun`,
    `IsAttractive.expNeg_intensityFun_le_voidProbConfig`,
    `IsRepulsive.voidProbConfig_le_expNeg_intensityFun`.

## Formalization Notes

- In `main.tex` (arXiv:2406.07075v1, §3.1, lines
  1241–1255), Conjecture 1 asserts that $p_{\lambda,\alpha}(u) = \lambda(u;\emptyset)/\alpha$ gives
  $G(1-g) = \exp\{-\int_{\mathcal{S}} g(u)\lambda(u;\emptyset)\,\mathrm{d}u\}$. By
  `isEmptyIntensityGenFun_iff_isPoissonRandomMeasure`, this holds if and only if $X$ is a Poisson
  point process with intensity $\lambda(\cdot;\emptyset)\,\mathrm{d}\nu$, and fails for the
  hard-core Gibbs measure on $[0, 1]$ (`1/2 ≠ exp(-1)`).
- In §3.1 (line 1337), the score equation multiplies
  `(-∇_θ E_θ(x) + ∇_θ E_θ(∅) - ∫ ∇_θ(α p_{λ,α}(u; θ)) du)` by `j_θ(x)`, yielding `∇_θ j_θ(x)`
  rather than `s(θ, x) = ∇_θ log j_θ(x)` (refuted for rate-θ Poisson at `θ = 1, x = ∅`, where
  `-1 ≠ -e^{-1}`).
- In §3.1 (line 1386), the hard-core likelihood `1{d(x_i, x_j) > R for all i ≠ j}` is positive
  only for `0 ≤ R < min_{i ≠ j} d(x_i, x_j)`, whereas the text states that the estimate of `R`
  must be at least as large as the smallest pairwise distance (`j = 0` at `R = 1` on `{0, 1}`).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2406_07075

/-! ### Empty-configuration generating functional predicate -/

section EmptyIntensityConjecture

/-- Predicate asserting that the generating functional of `P` has the empty-configuration Poisson
form `G(f) = exp(-∫ (1 - f(u)) λ(u; ∅) dν(u))` for all `f ∈ V(S)`. -/
def IsEmptyIntensityGenFun {S : Type*} [Bornology S] [MeasurableSpace S]
    (ν : Measure S) (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) : Prop :=
  ∀ f : S → ℝ, IsGenFunTest f →
    generatingFunctional P f =
      expNegENNReal (∫⁻ u, ENNReal.ofReal (1 - f u) * lam u PointConfig.empty ∂ν)

/-- Defining equation for `IsEmptyIntensityGenFun`. -/
theorem isEmptyIntensityGenFun_def {S : Type*} [Bornology S] [MeasurableSpace S]
    (ν : Measure S) (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) :
    IsEmptyIntensityGenFun ν lam P ↔
      ∀ f : S → ℝ, IsGenFunTest f →
        generatingFunctional P f =
          expNegENNReal (∫⁻ u, ENNReal.ofReal (1 - f u) * lam u PointConfig.empty ∂ν) :=
  Iff.rfl

/-- Equivalence characterization for `IsEmptyIntensityGenFun`. -/
@[grind =]
theorem isEmptyIntensityGenFun_iff {S : Type*} [Bornology S] [MeasurableSpace S]
    {ν : Measure S} {lam : S → PointConfig S → ℝ≥0∞} {P : Measure (PointConfig S)} :
    IsEmptyIntensityGenFun ν lam P ↔
      ∀ f : S → ℝ, IsGenFunTest f →
        generatingFunctional P f =
          expNegENNReal (∫⁻ u, ENNReal.ofReal (1 - f u) * lam u PointConfig.empty ∂ν) :=
  Iff.rfl

/-- Generating-functional projection of `IsEmptyIntensityGenFun`. -/
theorem IsEmptyIntensityGenFun.generatingFunctional_eq {S : Type*} [Bornology S]
    [MeasurableSpace S] {ν : Measure S} {lam : S → PointConfig S → ℝ≥0∞}
    {P : Measure (PointConfig S)} (h : IsEmptyIntensityGenFun ν lam P)
    {f : S → ℝ} (hf : IsGenFunTest f) :
    generatingFunctional P f =
      expNegENNReal (∫⁻ u, ENNReal.ofReal (1 - f u) * lam u PointConfig.empty ∂ν) :=
  h f hf

/-- On any bounded measurable set `B`, `IsEmptyIntensityGenFun ν lam P` implies the void
probability formula `V(B) = exp(-∫_B λ(u; ∅) dν(u))`. -/
theorem IsEmptyIntensityGenFun.voidProbConfig_eq_of_isBounded {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {ν : Measure S}
    {lam : S → PointConfig S → ℝ≥0∞} {P : Measure (PointConfig S)}
    (h : IsEmptyIntensityGenFun ν lam P) {B : Set S} (hBb : IsBounded B) (hBm : MeasurableSet B) :
    voidProbConfig P B = expNegENNReal (∫⁻ u in B, lam u PointConfig.empty ∂ν) := by
  rw [voidProbConfig_eq_generatingFunctional P hBm,
    h _ (isGenFunTest_one_sub_indicator hBb hBm), ← lintegral_indicator hBm]
  congr 1; exact lintegral_congr fun u ↦ by by_cases hu : u ∈ B <;> simp [hu]

/-- A Poisson point process with intensity `ν.withDensity (fun u ↦ lam u PointConfig.empty)`
satisfies `IsEmptyIntensityGenFun ν lam P`. -/
theorem isEmptyIntensityGenFun_poisson_withDensity {S : Type*} [Bornology S] [MeasurableSpace S]
    {ν : Measure S} {lam : S → PointConfig S → ℝ≥0∞} {P : Measure (PointConfig S)}
    (hlam : Measurable (fun u ↦ lam u PointConfig.empty))
    (hP : IsPoissonRandomMeasure P PointConfig.toMeasure
      (ν.withDensity fun u ↦ lam u PointConfig.empty)) :
    IsEmptyIntensityGenFun ν lam P := by
  intro f hf; rw [isGenFunTest_iff] at hf
  exact generatingFunctional_poisson_withDensity hlam hP hf.1 hf.2.1

/-- Conversely, any measure `P` satisfying `IsEmptyIntensityGenFun ν lam P` with measurable
`u ↦ lam u PointConfig.empty` is a Poisson point process with intensity
`ν.withDensity (fun u ↦ lam u PointConfig.empty)`. -/
theorem isPoissonRandomMeasure_of_isEmptyIntensityGenFun {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {ν : Measure S} {lam : S → PointConfig S → ℝ≥0∞}
    {P : Measure (PointConfig S)} (hlam : Measurable (fun u ↦ lam u PointConfig.empty))
    (h : IsEmptyIntensityGenFun ν lam P) :
    IsPoissonRandomMeasure P PointConfig.toMeasure
      (ν.withDensity fun u ↦ lam u PointConfig.empty) := by
  refine isPoissonRandomMeasure_of_generatingFunctional fun f hf ↦ ?_
  rw [h f hf, lintegral_withDensity_eq_lintegral_mul ν hlam
    (g := fun u ↦ ENNReal.ofReal (1 - f u))
    (ENNReal.measurable_ofReal.comp (measurable_const.sub (isGenFunTest_iff.mp hf).1))]
  congr 1; exact lintegral_congr fun u ↦ by simp [mul_comm]

/-- Equivalence characterization: for measurable `u ↦ lam u PointConfig.empty`,
`IsEmptyIntensityGenFun ν lam P` holds if and only if `P` is a Poisson point process with intensity
`ν.withDensity (fun u ↦ lam u PointConfig.empty)`. -/
theorem isEmptyIntensityGenFun_iff_isPoissonRandomMeasure {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {ν : Measure S} {lam : S → PointConfig S → ℝ≥0∞}
    {P : Measure (PointConfig S)} (hlam : Measurable (fun u ↦ lam u PointConfig.empty)) :
    IsEmptyIntensityGenFun ν lam P ↔
      IsPoissonRandomMeasure P PointConfig.toMeasure
        (ν.withDensity fun u ↦ lam u PointConfig.empty) :=
  ⟨isPoissonRandomMeasure_of_isEmptyIntensityGenFun hlam,
    isEmptyIntensityGenFun_poisson_withDensity hlam⟩

/-- Under `IsEmptyIntensityGenFun ν lam P` with measurable `u ↦ lam u PointConfig.empty`, the void
probability `V(B) = exp(-∫_B λ(u; ∅) dν(u))` holds for every measurable set `B`. -/
theorem IsEmptyIntensityGenFun.voidProbConfig_eq {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {ν : Measure S} {lam : S → PointConfig S → ℝ≥0∞}
    {P : Measure (PointConfig S)} (hlam : Measurable (fun u ↦ lam u PointConfig.empty))
    (h : IsEmptyIntensityGenFun ν lam P) {B : Set S} (hBm : MeasurableSet B) :
    voidProbConfig P B = expNegENNReal (∫⁻ u in B, lam u PointConfig.empty ∂ν) :=
  voidProbConfig_poisson_withDensity (isPoissonRandomMeasure_of_isEmptyIntensityGenFun hlam h) hBm

/-- **Refutation of `IsEmptyIntensityGenFun` for locally stable non-Poisson Gibbs models**:
the hard-core Gibbs measure on `[0, 1] ⊆ ℝ` satisfies `SatisfiesGeneralGNZ` with locally stable
(`α = 1`) and repulsive conditional intensity `lam_hc`, yet fails `IsEmptyIntensityGenFun` and
explicitly violates `V([0, 1]) = exp(-∫_{[0,1]} lam_hc(u; ∅) du)` (`1/2 ≠ exp(-1)`). -/
theorem hardCore_not_isEmptyIntensityGenFun_real :
    let B : Set ℝ := Icc 0 1
    let lam_hc : ℝ → PointConfig ℝ → ℝ≥0∞ := fun u ω ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) u *
        insertionBoltzmannFactor (hardCorePairPotential 2) 1 u ω
    SatisfiesGeneralGNZ (volume : Measure ℝ) lam_hc hardCoreGibbsMeasureIcc ∧
      IsLocallyStable lam_hc 1 ∧ IsRepulsive lam_hc ∧
      ¬ IsEmptyIntensityGenFun (volume : Measure ℝ) lam_hc hardCoreGibbsMeasureIcc ∧
      voidProbConfig hardCoreGibbsMeasureIcc B ≠
        expNegENNReal (∫⁻ u in B, lam_hc u PointConfig.empty ∂volume) := by
  intro B lam_hc
  have hce := hardCoreGibbsMeasure_Icc_counterexample_thmGF
  refine ⟨hce.1, hce.2.1, hce.2.2.1, ?_, ?_⟩
  · intro hconj; exact hce.2.2.2 ⟨fun u ↦ lam_hc u PointConfig.empty, hconj⟩
  · have hlam_empty : ∀ u ∈ B, lam_hc u PointConfig.empty = 1 := fun u hu ↦ by
      simp [lam_hc, indicator_of_mem hu]
    rw [hardCoreGibbsMeasure_Icc_voidProb, setLIntegral_congr_fun measurableSet_Icc hlam_empty,
      setLIntegral_const, show volume B = 1 by simp [B, Real.volume_Icc], one_mul]
    intro heq
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      toReal_expNegENNReal ENNReal.one_ne_top, ENNReal.toReal_one, Real.exp_neg] at hreal
    have h2 : (2 : ℝ) = Real.exp 1 := inv_inj.mp (by simpa [one_div] using hreal)
    linarith [h2, Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

end EmptyIntensityConjecture

/-! ### Conditional log-likelihood, partition function, and score function -/

section LikelihoodAndScore

/-- Whole-space Betsch Janossy density combined with `IsEmptyIntensityGenFun`. -/
theorem betschJanossy_univ_of_isEmptyIntensityGenFun {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (ν : Measure S)
    (lam : S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam u γ * lam v (γ.insertPt u) = lam v γ * lam u (γ.insertPt v))
    (P : Measure (PointConfig S)) (hSb : IsBounded (Set.univ : Set S))
    (hConj : IsEmptyIntensityGenFun ν lam P) {m : ℕ} {t : Fin m → S}
    (ht : Function.Injective t) :
    betschJanossy lam P Set.univ (configOfTuple t) =
      (∏ i : Fin m, lam (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))) *
        expNegENNReal (∫⁻ u, lam u PointConfig.empty ∂ν) :=
  betschJanossy_univ_of_voidExp ν lam hcoc P (fun u ↦ lam u PointConfig.empty)
    (by simpa using hConj.voidProbConfig_eq_of_isBounded hSb MeasurableSet.univ) ht

/-- Real log-likelihood representation for a finite point configuration under an exponential
void-probability identity `V(S) = exp(-∫ q_θ(u) dν(u))`. -/
theorem logLikelihood_betschJanossy_univ_of_voidExp {S Θ : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (ν : Measure S)
    (lam : Θ → S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ θ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam θ u γ * lam θ v (γ.insertPt u) = lam θ v γ * lam θ u (γ.insertPt v))
    (P : Θ → Measure (PointConfig S)) (q : Θ → S → ℝ≥0∞) (θ : Θ)
    (hV : voidProbConfig (P θ) Set.univ = expNegENNReal (∫⁻ u, q θ u ∂ν))
    (hq_int : ∫⁻ u, q θ u ∂ν ≠ ⊤) {m : ℕ} {t : Fin m → S} (ht : Function.Injective t)
    (hpos : ∀ i : Fin m,
      lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ 0)
    (htop : ∀ i : Fin m,
      lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ ⊤) :
    logLikelihood (fun θ' η ↦ betschJanossy (lam θ') (P θ') Set.univ η) θ (configOfTuple t) =
      (∑ i : Fin m, Real.log
        (lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal) -
        (∫⁻ u, q θ u ∂ν).toReal := by
  let f : Fin m → ℝ≥0∞ :=
    fun i ↦ lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))
  have hprod_ne0 : ∏ i : Fin m, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hpos i
  have hprod_neTop : ∏ i : Fin m, f i ≠ ⊤ := ENNReal.prod_ne_top fun i _ ↦ htop i
  have hreal_ne0 : ∀ i ∈ (Finset.univ : Finset (Fin m)), (f i).toReal ≠ 0 := fun i _ ↦
    ENNReal.toReal_ne_zero.mpr ⟨hpos i, htop i⟩
  rw [logLikelihood_def, betschJanossy_univ_of_voidExp ν (lam θ) (hcoc θ) (P θ) (q θ) hV ht,
    ENNReal.toReal_mul, toReal_expNegENNReal hq_int,
    Real.log_mul (ENNReal.toReal_ne_zero.mpr ⟨hprod_ne0, hprod_neTop⟩) (Real.exp_pos _).ne',
    Real.log_exp, ENNReal.toReal_prod, Real.log_prod hreal_ne0]
  ring

/-- Conditional real log-likelihood representation under `IsEmptyIntensityGenFun` on a bounded
space `S`. -/
theorem logLikelihood_betschJanossy_univ_of_isEmptyIntensityGenFun {S Θ : Type*}
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] (ν : Measure S)
    (lam : Θ → S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ θ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam θ u γ * lam θ v (γ.insertPt u) = lam θ v γ * lam θ u (γ.insertPt v))
    (P : Θ → Measure (PointConfig S)) (hSb : IsBounded (Set.univ : Set S)) (θ : Θ)
    (hConj : IsEmptyIntensityGenFun ν (lam θ) (P θ))
    (hq_int : ∫⁻ u, lam θ u PointConfig.empty ∂ν ≠ ⊤) {m : ℕ} {t : Fin m → S}
    (ht : Function.Injective t)
    (hpos : ∀ i : Fin m,
      lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ 0)
    (htop : ∀ i : Fin m,
      lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ ⊤) :
    logLikelihood (fun θ' η ↦ betschJanossy (lam θ') (P θ') Set.univ η) θ (configOfTuple t) =
      (∑ i : Fin m, Real.log
        (lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal) -
        (∫⁻ u, lam θ u PointConfig.empty ∂ν).toReal :=
  logLikelihood_betschJanossy_univ_of_voidExp ν lam hcoc P (fun θ' u ↦ lam θ' u PointConfig.empty)
    θ (by simpa using hConj.voidProbConfig_eq_of_isBounded hSb MeasurableSet.univ) hq_int ht hpos
    htop

/-- Partition function representation for real-valued energies `E : PointConfig S → ℝ` under
`IsEmptyIntensityGenFun` on a bounded space `S`: `Z_θ = exp(-E_θ(∅) + ∫ λ_θ(u; ∅) dν(u))`. -/
theorem partitionFun_betschJanossy_univ_of_isEmptyIntensityGenFun {S : Type*}
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] (ν : Measure S)
    (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S)) [IsFiniteMeasure P]
    (hSb : IsBounded (Set.univ : Set S)) (hConj : IsEmptyIntensityGenFun ν lam P)
    (E : PointConfig S → ℝ) {Z : ℝ≥0∞} (hZ0 : Z ≠ 0) (hZtop : Z ≠ ⊤)
    (hlam_int : ∫⁻ u, lam u PointConfig.empty ∂ν ≠ ⊤)
    (hmatch : betschJanossy lam P Set.univ PointConfig.empty =
      energyJanossy (fun η ↦ (E η : EReal)) Z Set.univ PointConfig.empty) :
    Z = ENNReal.ofReal
      (Real.exp (-E PointConfig.empty + (∫⁻ u, lam u PointConfig.empty ∂ν).toReal)) :=
  partitionFun_betschJanossy_univ_of_voidExp ν lam P E (fun u ↦ lam u PointConfig.empty) hZ0 hZtop
    (by simpa using hConj.voidProbConfig_eq_of_isBounded hSb MeasurableSet.univ) hlam_int hmatch

private lemma lintegral_ne_top_and_toReal_eq_integral {S : Type*} [MeasurableSpace S]
    {ν : Measure S} {g : S → ℝ≥0∞} (hg_ae : ∀ᵐ u ∂ν, g u ≠ ⊤)
    (hg_int : Integrable (fun u ↦ (g u).toReal) ν) :
    ∫⁻ u, g u ∂ν ≠ ⊤ ∧ (∫⁻ u, g u ∂ν).toReal = ∫ u, (g u).toReal ∂ν := by
  have hae_lt : ∀ᵐ u ∂ν, g u < ∞ := hg_ae.mono fun _ hu ↦ lt_top_iff_ne_top.mpr hu
  have hof : ∫⁻ u, g u ∂ν = ENNReal.ofReal (∫ u, (g u).toReal ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hae_lt.mono fun _ hu ↦ (ENNReal.ofReal_toReal hu.ne).symm)
  refine ⟨hof ▸ ENNReal.ofReal_ne_top, ?_⟩
  rw [hof, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]

private lemma lintegral_toReal_eq_of_ball {S Θ : Type*} [MeasurableSpace S]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {ν : Measure S} {q : Θ → S → ℝ≥0∞}
    {θ₀ θ : Θ} {s : Set Θ} {ε : ℝ} (hεpos : 0 < ε) (hε : Metric.ball θ₀ ε ⊆ s)
    (hθb : θ ∈ Metric.ball θ₀ ε) (hq_meas : Measurable (q θ))
    (hq_aeTop : ∀ᵐ u ∂ν, q θ u ≠ ⊤) (hq_int : Integrable (fun u ↦ (q θ₀ u).toReal) ν)
    {q' : Θ → S → Θ →L[ℝ] ℝ} {bound : S → ℝ}
    (h_bound : ∀ᵐ u ∂ν, ∀ θ ∈ s, ‖q' θ u‖ ≤ bound u) (bound_int : Integrable bound ν)
    (hq_diff : ∀ᵐ u ∂ν, ∀ θ ∈ s, HasFDerivAt (fun θ' ↦ (q θ' u).toReal) (q' θ u) θ) :
    ∫⁻ u, q θ u ∂ν ≠ ⊤ ∧ (∫⁻ u, q θ u ∂ν).toReal = ∫ u, (q θ u).toReal ∂ν := by
  have hsub_bound : ∀ᵐ u ∂ν, ‖(q θ₀ u).toReal - (q θ u).toReal‖ ≤ ε * |bound u| := by
    filter_upwards [hq_diff, h_bound] with u hud hub
    have hnorm : ‖(q θ u).toReal - (q θ₀ u).toReal‖ ≤ |bound u| * ‖θ - θ₀‖ :=
      (convex_ball θ₀ ε).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun θ' hθ' ↦ (hud θ' (hε hθ')).hasFDerivWithinAt)
        (fun θ' hθ' ↦ (hub θ' (hε hθ')).trans (le_abs_self _))
        (Metric.mem_ball_self hεpos) hθb
    rw [norm_sub_rev]
    have hdist : ‖θ - θ₀‖ ≤ ε := dist_eq_norm θ θ₀ ▸ (Metric.mem_ball.mp hθb).le
    exact hnorm.trans ((mul_le_mul_of_nonneg_left hdist (abs_nonneg _)).trans_eq (mul_comm _ _))
  have hqθ_int : Integrable (fun u ↦ (q θ u).toReal) ν := integrable_of_norm_sub_le
    (hq_meas.ennreal_toReal.aestronglyMeasurable) hq_int
    (bound_int.norm.const_mul ε) hsub_bound
  exact lintegral_ne_top_and_toReal_eq_integral hq_aeTop hqθ_int

private lemma lintegral_toReal_eq_of_ball_deriv {S : Type*} [MeasurableSpace S]
    {ν : Measure S} {q : ℝ → S → ℝ≥0∞} {θ₀ θ : ℝ} {s : Set ℝ} {ε : ℝ} (hεpos : 0 < ε)
    (hε : Metric.ball θ₀ ε ⊆ s) (hθb : θ ∈ Metric.ball θ₀ ε) (hq_meas : Measurable (q θ))
    (hq_aeTop : ∀ᵐ u ∂ν, q θ u ≠ ⊤) (hq_int : Integrable (fun u ↦ (q θ₀ u).toReal) ν)
    {q' : ℝ → S → ℝ} {bound : S → ℝ} (h_bound : ∀ᵐ u ∂ν, ∀ θ ∈ s, ‖q' θ u‖ ≤ bound u)
    (bound_int : Integrable bound ν)
    (hq_diff : ∀ᵐ u ∂ν, ∀ θ ∈ s, HasDerivAt (fun θ' ↦ (q θ' u).toReal) (q' θ u) θ) :
    ∫⁻ u, q θ u ∂ν ≠ ⊤ ∧ (∫⁻ u, q θ u ∂ν).toReal = ∫ u, (q θ u).toReal ∂ν :=
  lintegral_toReal_eq_of_ball hεpos hε hθb hq_meas hq_aeTop hq_int
    (q' := fun θ u ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (q' θ u))
    (h_bound.mono fun u hub θ' hθ' ↦ by
      simpa [ContinuousLinearMap.norm_smulRight_apply] using hub θ' hθ')
    bound_int (hq_diff.mono fun u hud θ' hθ' ↦ (hud θ' hθ').hasFDerivAt)

/-- Fréchet-gradient score identity under dominated differentiation of `∫ q_θ(u) dν(u)`:
`∇_θ l(θ; x) = ∑ i, λ_θ(x_i; {x_0, ..., x_{i-1}})⁻¹ • ∇_θ λ_θ(...) - ∫ ∇_θ q_θ(u) dν(u)`. -/
theorem hasFDerivAt_logLikelihood_of_voidExp {S Θ : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ν : Measure S) (lam : Θ → S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ θ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam θ u γ * lam θ v (γ.insertPt u) = lam θ v γ * lam θ u (γ.insertPt v))
    (P : Θ → Measure (PointConfig S)) (q : Θ → S → ℝ≥0∞) {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hV : ∀ θ ∈ s, voidProbConfig (P θ) Set.univ = expNegENNReal (∫⁻ u, q θ u ∂ν))
    {m : ℕ} {t : Fin m → S} (ht : Function.Injective t)
    (hpos : ∀ θ ∈ s, ∀ i : Fin m,
      lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ 0)
    (htop : ∀ θ ∈ s, ∀ i : Fin m,
      lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ ⊤)
    {lam' : Fin m → Θ →L[ℝ] ℝ}
    (hlam_diff : ∀ i : Fin m, HasFDerivAt
      (fun θ ↦ (lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal)
      (lam' i) θ₀)
    (hq_meas : ∀ θ ∈ s, Measurable (q θ))
    (hq_aeTop : ∀ θ ∈ s, ∀ᵐ u ∂ν, q θ u ≠ ⊤)
    (hq_int : Integrable (fun u ↦ (q θ₀ u).toReal) ν)
    {q' : Θ → S → Θ →L[ℝ] ℝ} (hq'_meas : AEStronglyMeasurable (q' θ₀) ν)
    {bound : S → ℝ} (h_bound : ∀ᵐ u ∂ν, ∀ θ ∈ s, ‖q' θ u‖ ≤ bound u)
    (bound_int : Integrable bound ν)
    (hq_diff : ∀ᵐ u ∂ν, ∀ θ ∈ s, HasFDerivAt (fun θ' ↦ (q θ' u).toReal) (q' θ u) θ) :
    HasFDerivAt
      (fun θ ↦ logLikelihood (fun θ' η ↦ betschJanossy (lam θ') (P θ') Set.univ η) θ
        (configOfTuple t))
      ((∑ i : Fin m,
        ((lam θ₀ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal)⁻¹ •
          lam' i) - ∫ u, q' θ₀ u ∂ν) θ₀ := by
  rcases Metric.mem_nhds_iff.mp hs with ⟨ε, hεpos, hε⟩
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun u ↦ (q θ u).toReal) ν :=
    Eventually.mono hs fun θ hθ ↦ (hq_meas θ hθ).ennreal_toReal.aestronglyMeasurable
  have hint_diff : HasFDerivAt (fun θ ↦ ∫ u, (q θ u).toReal ∂ν) (∫ u, q' θ₀ u ∂ν) θ₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hq_int hq'_meas h_bound bound_int
      hq_diff
  have hlog_sum : HasFDerivAt (fun θ ↦ ∑ i : Fin m, Real.log
      (lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal)
      (∑ i : Fin m,
        ((lam θ₀ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal)⁻¹ •
          lam' i) θ₀ := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hne : (lam θ₀ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal ≠
        0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hpos θ₀ (mem_of_mem_nhds hs) i, htop θ₀ (mem_of_mem_nhds hs) i⟩
    exact (hlam_diff i).log hne
  refine (hlog_sum.fun_sub hint_diff).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds θ₀ hεpos] with θ hθb
  have hθs : θ ∈ s := hε hθb
  obtain ⟨hq_neTop, hq_eq⟩ := lintegral_toReal_eq_of_ball hεpos hε hθb (hq_meas θ hθs)
    (hq_aeTop θ hθs) hq_int h_bound bound_int hq_diff
  rw [logLikelihood_betschJanossy_univ_of_voidExp ν lam hcoc P q θ (hV θ hθs) hq_neTop ht
    (hpos θ hθs) (htop θ hθs), hq_eq]

/-- One-dimensional derivative score identity under dominated differentiation of
`∫ q_θ(u) dν(u)`. -/
theorem hasDerivAt_logLikelihood_of_voidExp {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (ν : Measure S) (lam : ℝ → S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ θ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam θ u γ * lam θ v (γ.insertPt u) = lam θ v γ * lam θ u (γ.insertPt v))
    (P : ℝ → Measure (PointConfig S)) (q : ℝ → S → ℝ≥0∞) {θ₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 θ₀)
    (hV : ∀ θ ∈ s, voidProbConfig (P θ) Set.univ = expNegENNReal (∫⁻ u, q θ u ∂ν))
    {m : ℕ} {t : Fin m → S} (ht : Function.Injective t)
    (hpos : ∀ θ ∈ s, ∀ i : Fin m,
      lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ 0)
    (htop : ∀ θ ∈ s, ∀ i : Fin m,
      lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ ⊤)
    {lam' : Fin m → ℝ}
    (hlam_diff : ∀ i : Fin m, HasDerivAt
      (fun θ ↦ (lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal)
      (lam' i) θ₀)
    (hq_meas : ∀ θ ∈ s, Measurable (q θ))
    (hq_aeTop : ∀ θ ∈ s, ∀ᵐ u ∂ν, q θ u ≠ ⊤)
    (hq_int : Integrable (fun u ↦ (q θ₀ u).toReal) ν)
    {q' : ℝ → S → ℝ} (hq'_meas : AEStronglyMeasurable (q' θ₀) ν)
    {bound : S → ℝ} (h_bound : ∀ᵐ u ∂ν, ∀ θ ∈ s, ‖q' θ u‖ ≤ bound u)
    (bound_int : Integrable bound ν)
    (hq_diff : ∀ᵐ u ∂ν, ∀ θ ∈ s, HasDerivAt (fun θ' ↦ (q θ' u).toReal) (q' θ u) θ) :
    HasDerivAt
      (fun θ ↦ logLikelihood (fun θ' η ↦ betschJanossy (lam θ') (P θ') Set.univ η) θ
        (configOfTuple t))
      ((∑ i : Fin m, lam' i /
        (lam θ₀ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal) -
        ∫ u, q' θ₀ u ∂ν) θ₀ := by
  rcases Metric.mem_nhds_iff.mp hs with ⟨ε, hεpos, hε⟩
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun u ↦ (q θ u).toReal) ν :=
    Eventually.mono hs fun θ hθ ↦ (hq_meas θ hθ).ennreal_toReal.aestronglyMeasurable
  have hint_diff : HasDerivAt (fun θ ↦ ∫ u, (q θ u).toReal ∂ν) (∫ u, q' θ₀ u ∂ν) θ₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hq_int hq'_meas h_bound bound_int
      hq_diff).2
  have hlog_sum : HasDerivAt (fun θ ↦ ∑ i : Fin m, Real.log
      (lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal)
      (∑ i : Fin m, lam' i /
        (lam θ₀ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal) θ₀ := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hne : (lam θ₀ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal ≠
        0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hpos θ₀ (mem_of_mem_nhds hs) i, htop θ₀ (mem_of_mem_nhds hs) i⟩
    exact (hlam_diff i).log hne
  refine (hlog_sum.fun_sub hint_diff).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds θ₀ hεpos] with θ hθb
  have hθs : θ ∈ s := hε hθb
  obtain ⟨hq_neTop, hq_eq⟩ := lintegral_toReal_eq_of_ball_deriv hεpos hε hθb (hq_meas θ hθs)
    (hq_aeTop θ hθs) hq_int h_bound bound_int hq_diff
  rw [logLikelihood_betschJanossy_univ_of_voidExp ν lam hcoc P q θ (hV θ hθs) hq_neTop ht
    (hpos θ hθs) (htop θ hθs), hq_eq]

/-- Pointwise `deriv` score identity under dominated differentiation of `∫ q_θ(u) dν(u)`. -/
theorem deriv_logLikelihood_of_voidExp {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (ν : Measure S) (lam : ℝ → S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ θ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam θ u γ * lam θ v (γ.insertPt u) = lam θ v γ * lam θ u (γ.insertPt v))
    (P : ℝ → Measure (PointConfig S)) (q : ℝ → S → ℝ≥0∞) {θ₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 θ₀)
    (hV : ∀ θ ∈ s, voidProbConfig (P θ) Set.univ = expNegENNReal (∫⁻ u, q θ u ∂ν))
    {m : ℕ} {t : Fin m → S} (ht : Function.Injective t)
    (hpos : ∀ θ ∈ s, ∀ i : Fin m,
      lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ 0)
    (htop : ∀ θ ∈ s, ∀ i : Fin m,
      lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ ⊤)
    {lam' : Fin m → ℝ}
    (hlam_diff : ∀ i : Fin m, HasDerivAt
      (fun θ ↦ (lam θ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal)
      (lam' i) θ₀)
    (hq_meas : ∀ θ ∈ s, Measurable (q θ))
    (hq_aeTop : ∀ θ ∈ s, ∀ᵐ u ∂ν, q θ u ≠ ⊤)
    (hq_int : Integrable (fun u ↦ (q θ₀ u).toReal) ν)
    {q' : ℝ → S → ℝ} (hq'_meas : AEStronglyMeasurable (q' θ₀) ν)
    {bound : S → ℝ} (h_bound : ∀ᵐ u ∂ν, ∀ θ ∈ s, ‖q' θ u‖ ≤ bound u)
    (bound_int : Integrable bound ν)
    (hq_diff : ∀ᵐ u ∂ν, ∀ θ ∈ s, HasDerivAt (fun θ' ↦ (q θ' u).toReal) (q' θ u) θ) :
    deriv
      (fun θ ↦ logLikelihood (fun θ' η ↦ betschJanossy (lam θ') (P θ') Set.univ η) θ
        (configOfTuple t)) θ₀ =
      (∑ i : Fin m, lam' i /
        (lam θ₀ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal) -
        ∫ u, q' θ₀ u ∂ν :=
  (hasDerivAt_logLikelihood_of_voidExp ν lam hcoc P q hs hV ht hpos htop hlam_diff hq_meas
    hq_aeTop hq_int hq'_meas h_bound bound_int hq_diff).deriv

/-- Multivariate Fréchet-gradient energy-form score identity for real-valued energy families
`E : Θ → PointConfig S → ℝ` on an arbitrary real normed space `Θ`: the score
`∇_θ log j_θ(x)` equals `-∇_θ E_θ(x) + ∇_θ E_θ(∅) - ∫ ∇_θ q_θ(u) dν(u)`, whereas the
Fréchet derivative `∇_θ j_θ(x)` carries the extra factor `j_θ(x)`. -/
theorem hasFDerivAt_logLikelihood_energy_of_voidExp {S Θ : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (ν : Measure S) (lam : Θ → S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ θ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam θ u γ * lam θ v (γ.insertPt u) = lam θ v γ * lam θ u (γ.insertPt v))
    (P : Θ → Measure (PointConfig S)) (E : Θ → PointConfig S → ℝ) (q : Θ → S → ℝ≥0∞)
    {θ₀ : Θ} {s : Set Θ} (hs : s ∈ 𝓝 θ₀)
    (hV : ∀ θ ∈ s, voidProbConfig (P θ) Set.univ = expNegENNReal (∫⁻ u, q θ u ∂ν))
    {m : ℕ} {t : Fin m → S} (ht : Function.Injective t)
    (hE_ratio : ∀ θ ∈ s, higherPapangelou (lam θ) m t PointConfig.empty =
      ENNReal.ofReal (Real.exp (-E θ (configOfTuple t))) /
        ENNReal.ofReal (Real.exp (-E θ PointConfig.empty)))
    {ex' e0' : Θ →L[ℝ] ℝ}
    (hEx_diff : HasFDerivAt (fun θ ↦ E θ (configOfTuple t)) ex' θ₀)
    (hE0_diff : HasFDerivAt (fun θ ↦ E θ PointConfig.empty) e0' θ₀)
    (hq_meas : ∀ θ ∈ s, Measurable (q θ))
    (hq_aeTop : ∀ θ ∈ s, ∀ᵐ u ∂ν, q θ u ≠ ⊤)
    (hq_int : Integrable (fun u ↦ (q θ₀ u).toReal) ν)
    {q' : Θ → S → Θ →L[ℝ] ℝ} (hq'_meas : AEStronglyMeasurable (q' θ₀) ν)
    {bound : S → ℝ} (h_bound : ∀ᵐ u ∂ν, ∀ θ ∈ s, ‖q' θ u‖ ≤ bound u)
    (bound_int : Integrable bound ν)
    (hq_diff : ∀ᵐ u ∂ν, ∀ θ ∈ s, HasFDerivAt (fun θ' ↦ (q θ' u).toReal) (q' θ u) θ) :
    HasFDerivAt
      (fun θ ↦ logLikelihood (fun θ' η ↦ betschJanossy (lam θ') (P θ') Set.univ η) θ
        (configOfTuple t))
      (-ex' + e0' - ∫ u, q' θ₀ u ∂ν) θ₀ ∧
    HasFDerivAt
      (fun θ ↦ (betschJanossy (lam θ) (P θ) Set.univ (configOfTuple t)).toReal)
      ((betschJanossy (lam θ₀) (P θ₀) Set.univ (configOfTuple t)).toReal •
        (-ex' + e0' - ∫ u, q' θ₀ u ∂ν)) θ₀ := by
  rcases Metric.mem_nhds_iff.mp hs with ⟨ε, hεpos, hε⟩
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun u ↦ (q θ u).toReal) ν :=
    Eventually.mono hs fun θ hθ ↦ (hq_meas θ hθ).ennreal_toReal.aestronglyMeasurable
  have hint_diff : HasFDerivAt (fun θ ↦ ∫ u, (q θ u).toReal ∂ν) (∫ u, q' θ₀ u ∂ν) θ₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hq_int hq'_meas h_bound bound_int
      hq_diff
  have hev : ∀ᶠ θ in 𝓝 θ₀,
      (betschJanossy (lam θ) (P θ) Set.univ (configOfTuple t)).toReal =
        Real.exp (-E θ (configOfTuple t) + E θ PointConfig.empty -
          ∫ u, (q θ u).toReal ∂ν) := by
    filter_upwards [Metric.ball_mem_nhds θ₀ hεpos] with θ hθb
    have hθs : θ ∈ s := hε hθb
    obtain ⟨hq_neTop, hq_eq⟩ := lintegral_toReal_eq_of_ball hεpos hε hθb (hq_meas θ hθs)
      (hq_aeTop θ hθs) hq_int h_bound bound_int hq_diff
    rw [betschJanossy_univ_energy_form (lam θ) (hcoc θ) (P θ) (E θ) ht (hE_ratio θ hθs),
      hV θ hθs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      toReal_expNegENNReal hq_neTop, ← Real.exp_add, hq_eq]; ring_nf
  have hexp_diff : HasFDerivAt
      (fun θ ↦ Real.exp (-E θ (configOfTuple t) + E θ PointConfig.empty -
        ∫ u, (q θ u).toReal ∂ν))
      (Real.exp (-E θ₀ (configOfTuple t) + E θ₀ PointConfig.empty -
        ∫ u, (q θ₀ u).toReal ∂ν) • (-ex' + e0' - ∫ u, q' θ₀ u ∂ν)) θ₀ :=
    ((hEx_diff.fun_neg.fun_add hE0_diff).fun_sub hint_diff).exp
  have hj_diff : HasFDerivAt
      (fun θ ↦ (betschJanossy (lam θ) (P θ) Set.univ (configOfTuple t)).toReal)
      ((betschJanossy (lam θ₀) (P θ₀) Set.univ (configOfTuple t)).toReal •
        (-ex' + e0' - ∫ u, q' θ₀ u ∂ν)) θ₀ := by
    rw [← hev.self_of_nhds] at hexp_diff
    exact hexp_diff.congr_of_eventuallyEq hev
  have hlog_ev : ∀ᶠ θ in 𝓝 θ₀,
      logLikelihood (fun θ' η ↦ betschJanossy (lam θ') (P θ') Set.univ η) θ (configOfTuple t) =
        -E θ (configOfTuple t) + E θ PointConfig.empty - ∫ u, (q θ u).toReal ∂ν := by
    filter_upwards [hev] with θ hθ
    rw [logLikelihood_def, hθ, Real.log_exp]
  refine ⟨((hEx_diff.fun_neg.fun_add hE0_diff).fun_sub hint_diff).congr_of_eventuallyEq hlog_ev,
    hj_diff⟩

/-- Energy-form score identity for real-valued energy families `E : ℝ → PointConfig S → ℝ`:
the score `∇_θ log j_θ(x)` equals `-∇_θ E_θ(x) + ∇_θ E_θ(∅) - ∫ ∇_θ q_θ(u) dν(u)`, whereas
the derivative `∇_θ j_θ(x)` carries the extra factor `j_θ(x)`. -/
theorem hasDerivAt_logLikelihood_energy_of_voidExp {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (ν : Measure S)
    (lam : ℝ → S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ θ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam θ u γ * lam θ v (γ.insertPt u) = lam θ v γ * lam θ u (γ.insertPt v))
    (P : ℝ → Measure (PointConfig S)) (E : ℝ → PointConfig S → ℝ) (q : ℝ → S → ℝ≥0∞)
    {θ₀ : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 θ₀)
    (hV : ∀ θ ∈ s, voidProbConfig (P θ) Set.univ = expNegENNReal (∫⁻ u, q θ u ∂ν))
    {m : ℕ} {t : Fin m → S} (ht : Function.Injective t)
    (hE_ratio : ∀ θ ∈ s, higherPapangelou (lam θ) m t PointConfig.empty =
      ENNReal.ofReal (Real.exp (-E θ (configOfTuple t))) /
        ENNReal.ofReal (Real.exp (-E θ PointConfig.empty)))
    {ex' e0' : ℝ}
    (hEx_diff : HasDerivAt (fun θ ↦ E θ (configOfTuple t)) ex' θ₀)
    (hE0_diff : HasDerivAt (fun θ ↦ E θ PointConfig.empty) e0' θ₀)
    (hq_meas : ∀ θ ∈ s, Measurable (q θ))
    (hq_aeTop : ∀ θ ∈ s, ∀ᵐ u ∂ν, q θ u ≠ ⊤)
    (hq_int : Integrable (fun u ↦ (q θ₀ u).toReal) ν)
    {q' : ℝ → S → ℝ} (hq'_meas : AEStronglyMeasurable (q' θ₀) ν)
    {bound : S → ℝ} (h_bound : ∀ᵐ u ∂ν, ∀ θ ∈ s, ‖q' θ u‖ ≤ bound u)
    (bound_int : Integrable bound ν)
    (hq_diff : ∀ᵐ u ∂ν, ∀ θ ∈ s, HasDerivAt (fun θ' ↦ (q θ' u).toReal) (q' θ u) θ) :
    HasDerivAt
      (fun θ ↦ logLikelihood (fun θ' η ↦ betschJanossy (lam θ') (P θ') Set.univ η) θ
        (configOfTuple t))
      (-ex' + e0' - ∫ u, q' θ₀ u ∂ν) θ₀ ∧
    HasDerivAt
      (fun θ ↦ (betschJanossy (lam θ) (P θ) Set.univ (configOfTuple t)).toReal)
      ((-ex' + e0' - ∫ u, q' θ₀ u ∂ν) *
        (betschJanossy (lam θ₀) (P θ₀) Set.univ (configOfTuple t)).toReal) θ₀ := by
  rcases Metric.mem_nhds_iff.mp hs with ⟨ε, hεpos, hε⟩
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun u ↦ (q θ u).toReal) ν :=
    Eventually.mono hs fun θ hθ ↦ (hq_meas θ hθ).ennreal_toReal.aestronglyMeasurable
  have hint_diff : HasDerivAt (fun θ ↦ ∫ u, (q θ u).toReal ∂ν) (∫ u, q' θ₀ u ∂ν) θ₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hq_int hq'_meas h_bound bound_int
      hq_diff).2
  have hev : ∀ᶠ θ in 𝓝 θ₀,
      (betschJanossy (lam θ) (P θ) Set.univ (configOfTuple t)).toReal =
        Real.exp (-E θ (configOfTuple t) + E θ PointConfig.empty -
          ∫ u, (q θ u).toReal ∂ν) := by
    filter_upwards [Metric.ball_mem_nhds θ₀ hεpos] with θ hθb
    have hθs : θ ∈ s := hε hθb
    obtain ⟨hq_neTop, hq_eq⟩ := lintegral_toReal_eq_of_ball_deriv hεpos hε hθb (hq_meas θ hθs)
      (hq_aeTop θ hθs) hq_int h_bound bound_int hq_diff
    rw [betschJanossy_univ_energy_form (lam θ) (hcoc θ) (P θ) (E θ) ht (hE_ratio θ hθs),
      hV θ hθs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      toReal_expNegENNReal hq_neTop, ← Real.exp_add, hq_eq]; ring_nf
  have hexp_diff : HasDerivAt
      (fun θ ↦ Real.exp (-E θ (configOfTuple t) + E θ PointConfig.empty -
        ∫ u, (q θ u).toReal ∂ν))
      (Real.exp (-E θ₀ (configOfTuple t) + E θ₀ PointConfig.empty -
        ∫ u, (q θ₀ u).toReal ∂ν) * (-ex' + e0' - ∫ u, q' θ₀ u ∂ν)) θ₀ :=
    ((hEx_diff.fun_neg.fun_add hE0_diff).fun_sub hint_diff).exp
  have hj_diff : HasDerivAt
      (fun θ ↦ (betschJanossy (lam θ) (P θ) Set.univ (configOfTuple t)).toReal)
      ((-ex' + e0' - ∫ u, q' θ₀ u ∂ν) *
        (betschJanossy (lam θ₀) (P θ₀) Set.univ (configOfTuple t)).toReal) θ₀ := by
    rw [mul_comm, ← hev.self_of_nhds] at hexp_diff
    exact hexp_diff.congr_of_eventuallyEq hev
  have hlog_ev : ∀ᶠ θ in 𝓝 θ₀,
      logLikelihood (fun θ' η ↦ betschJanossy (lam θ') (P θ') Set.univ η) θ (configOfTuple t) =
        -E θ (configOfTuple t) + E θ PointConfig.empty - ∫ u, (q θ u).toReal ∂ν := by
    filter_upwards [hev] with θ hθ
    rw [logLikelihood_def, hθ, Real.log_exp]
  refine ⟨((hEx_diff.fun_neg.fun_add hE0_diff).fun_sub hint_diff).congr_of_eventuallyEq hlog_ev,
    hj_diff⟩

/-- **Score-formula counterexample against an extra `j_θ(x)` factor**: for a homogeneous
Poisson process of rate `θ > 0` on `B = [0, 1] ⊆ ℝ` at `θ₀ = 1` and `ω = PointConfig.empty`,
the score `s(1, ∅) = (d/dθ) log j_θ(∅) |_{θ=1}` equals `-1`, whereas multiplying the
log-derivative by `j₁(∅)` yields `-exp(-1) ≠ -1`. -/
theorem score_mul_janossy_counterexample :
    let B : Set ℝ := Icc 0 1
    let P : ℝ → Measure (PointConfig ℝ) :=
      fun θ ↦ windowPoissonConfigMeasure θ.toNNReal (volume : Measure ℝ) B
    let lam : ℝ → ℝ → PointConfig ℝ → ℝ≥0∞ :=
      fun θ u _ ↦ B.indicator (fun _ ↦ ENNReal.ofReal θ) u
    let j : ℝ → PointConfig ℝ → ℝ≥0∞ :=
      fun θ η ↦ betschJanossy (lam θ) (P θ) Set.univ η
    deriv (fun θ ↦ logLikelihood j θ PointConfig.empty) 1 = -1 ∧
      (-1 : ℝ) * (j 1 PointConfig.empty).toReal = -Real.exp (-1) ∧
      deriv (fun θ ↦ logLikelihood j θ PointConfig.empty) 1 ≠
        (-1 : ℝ) * (j 1 PointConfig.empty).toReal := by
  intro B P lam j
  have hBm : MeasurableSet B := measurableSet_Icc
  have hvol : volume B = 1 := by simp [B, Real.volume_Icc]
  have hj_empty (θ : ℝ) (hθ : 0 ≤ θ) : j θ PointConfig.empty = ENNReal.ofReal (Real.exp (-θ)) := by
    dsimp only [j, P]
    rw [betschJanossy_univ_eq, configHigherPapangelou_empty, one_mul,
      voidProbConfig_poisson (isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure
        θ.toNNReal volume hBm) MeasurableSet.univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_apply, ENNReal.smul_def,
      smul_eq_mul, hvol, mul_one,
      show (θ.toNNReal : ℝ≥0∞) = ENNReal.ofReal θ from rfl, expNegENNReal_ofReal hθ]
  have hj_1 : (j 1 PointConfig.empty).toReal = Real.exp (-1) := by
    rw [hj_empty 1 zero_le_one, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hev : (fun θ ↦ logLikelihood j θ PointConfig.empty) =ᶠ[𝓝 (1 : ℝ)] fun θ ↦ -θ := by
    filter_upwards [eventually_ge_nhds (zero_lt_one : (0 : ℝ) < 1)] with θ hθ
    rw [logLikelihood_def, hj_empty θ hθ, ENNReal.toReal_ofReal (Real.exp_nonneg _), Real.log_exp]
  have hderiv : deriv (fun θ ↦ logLikelihood j θ PointConfig.empty) 1 = -1 := by
    rw [hev.deriv_eq]; simp
  refine ⟨hderiv, by rw [hj_1]; ring, ?_⟩
  rw [hderiv, hj_1]
  intro heq
  have h1 : (1 : ℝ) = Real.exp (-1) := by linarith
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end LikelihoodAndScore

/-! ### Hard-core model and maximum likelihood estimation -/

section HardCoreModel

/-- Hard-core Papangelou conditional intensity
`λ_{(β, R)}(u; ω) = β · 1{dist(u, x) > R for all x ∈ ω.pts \ {u}}`. -/
def hardCorePapangelou {S : Type*} [PseudoMetricSpace S] (β : ℝ≥0) (R : ℝ) (u : S)
    (ω : PointConfig S) : ℝ≥0∞ := by
  classical exact if ∀ x ∈ ω.pts \ {u}, R < dist u x then (β : ℝ≥0∞) else 0

/-- Defining equation for `hardCorePapangelou`. -/
theorem hardCorePapangelou_def {S : Type*} [PseudoMetricSpace S] (β : ℝ≥0) (R : ℝ) (u : S)
    (ω : PointConfig S) : hardCorePapangelou β R u ω = by
      classical exact if ∀ x ∈ ω.pts \ {u}, R < dist u x then (β : ℝ≥0∞) else 0 := (rfl)

/-- On the empty configuration, `hardCorePapangelou β R u PointConfig.empty = β`. -/
@[simp, grind =]
theorem hardCorePapangelou_empty {S : Type*} [PseudoMetricSpace S] (β : ℝ≥0) (R : ℝ) (u : S) :
    hardCorePapangelou β R u PointConfig.empty = (β : ℝ≥0∞) := by
  classical simp [hardCorePapangelou_def, PointConfig.pts_empty]

/-- At hard-core radius `R = 0` on a metric space, `hardCorePapangelou` reduces to the constant
Poisson intensity `β`. -/
theorem hardCorePapangelou_zero_radius {S : Type*} [MetricSpace S] (β : ℝ≥0) (u : S)
    (ω : PointConfig S) : hardCorePapangelou β 0 u ω = (β : ℝ≥0∞) := by
  classical
  rw [hardCorePapangelou_def, ite_eq_left_iff]
  intro h; exfalso; apply h
  rintro x ⟨_, hx⟩
  exact dist_pos.mpr fun heq ↦ hx heq.symm

/-- `hardCorePapangelou β R` is locally stable with bound `β`. -/
theorem isLocallyStable_hardCorePapangelou {S : Type*} [PseudoMetricSpace S] (β : ℝ≥0)
    (R : ℝ) : IsLocallyStable (hardCorePapangelou (S := S) β R) β :=
  isLocallyStable_iff.mpr fun u ω ↦ by
    classical rw [hardCorePapangelou_def]; split_ifs <;> simp

/-- `hardCorePapangelou β R` is repulsive. -/
theorem isRepulsive_hardCorePapangelou {S : Type*} [PseudoMetricSpace S] (β : ℝ≥0) (R : ℝ) :
    IsRepulsive (hardCorePapangelou (S := S) β R) :=
  isRepulsive_iff.mpr fun u ω₁ ω₂ hsub ↦ by
    classical
    rw [hardCorePapangelou_def, hardCorePapangelou_def]
    split_ifs with h2 h1 h1
    · exact le_rfl
    · exfalso; exact h1 fun x ⟨hx1, hxu⟩ ↦ h2 x ⟨hsub hx1, hxu⟩
    · exact bot_le
    · exact le_rfl

/-- Two-step fresh-point cocycle identity for `hardCorePapangelou`. -/
theorem hardCorePapangelou_cocycle {S : Type*} [PseudoMetricSpace S] (β : ℝ≥0) (R : ℝ)
    {u v : S} (huv : u ≠ v) {γ : PointConfig S} (hu : u ∉ γ.pts) (hv : v ∉ γ.pts) :
    hardCorePapangelou β R u γ * hardCorePapangelou β R v (γ.insertPt u) =
      hardCorePapangelou β R v γ * hardCorePapangelou β R u (γ.insertPt v) := by
  classical
  have hc1 : ((∀ x ∈ γ.pts \ {u}, R < dist u x) ∧
      (∀ x ∈ (γ.insertPt u).pts \ {v}, R < dist v x)) ↔
      (∀ x ∈ γ.pts, R < dist u x) ∧ R < dist u v ∧ (∀ x ∈ γ.pts, R < dist v x) := by
    simp only [PointConfig.pts_insertPt, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ h1 x ⟨hx, fun heq ↦ hu (heq ▸ hx)⟩,
        by rw [dist_comm]; exact h2 u ⟨Or.inl rfl, huv⟩,
        fun x hx ↦ h2 x ⟨Or.inr hx, fun heq ↦ hv (heq ▸ hx)⟩⟩,
      fun ⟨h1, h12, h2⟩ ↦ ⟨fun x ⟨hx, _⟩ ↦ h1 x hx, fun x ⟨hx, _⟩ ↦ ?_⟩⟩
    rcases hx with rfl | hxγ
    · rwa [dist_comm]
    · exact h2 x hxγ
  have hc2 : ((∀ x ∈ γ.pts \ {v}, R < dist v x) ∧
      (∀ x ∈ (γ.insertPt v).pts \ {u}, R < dist u x)) ↔
      (∀ x ∈ γ.pts, R < dist u x) ∧ R < dist u v ∧ (∀ x ∈ γ.pts, R < dist v x) := by
    simp only [PointConfig.pts_insertPt, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x hx ↦ h2 x ⟨Or.inr hx, fun heq ↦ hu (heq ▸ hx)⟩,
        h2 v ⟨Or.inl rfl, huv.symm⟩,
        fun x hx ↦ h1 x ⟨hx, fun heq ↦ hv (heq ▸ hx)⟩⟩,
      fun ⟨h1, h12, h2⟩ ↦ ⟨fun x ⟨hx, _⟩ ↦ h2 x hx, fun x ⟨hx, _⟩ ↦ ?_⟩⟩
    rcases hx with rfl | hxγ
    · exact h12
    · exact h1 x hxγ
  have heq_cond : ((∀ x ∈ γ.pts \ {u}, R < dist u x) ∧
      (∀ x ∈ (γ.insertPt u).pts \ {v}, R < dist v x)) ↔
      ((∀ x ∈ γ.pts \ {v}, R < dist v x) ∧
        (∀ x ∈ (γ.insertPt v).pts \ {u}, R < dist u x)) := hc1.trans hc2.symm
  simp only [hardCorePapangelou_def]
  by_cases h1 : ∀ x ∈ γ.pts \ {u}, R < dist u x
  · by_cases h2 : ∀ x ∈ (γ.insertPt u).pts \ {v}, R < dist v x
    · obtain ⟨h3, h4⟩ := heq_cond.mp ⟨h1, h2⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4]
    · by_cases h3 : ∀ x ∈ γ.pts \ {v}, R < dist v x
      · have h4 : ¬ ∀ x ∈ (γ.insertPt v).pts \ {u}, R < dist u x :=
          fun h ↦ h2 (heq_cond.mpr ⟨h3, h⟩).2
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h4]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, mul_zero, zero_mul]
  · by_cases h3 : ∀ x ∈ γ.pts \ {v}, R < dist v x
    · have h4 : ¬ ∀ x ∈ (γ.insertPt v).pts \ {u}, R < dist u x :=
        fun h ↦ h1 (heq_cond.mpr ⟨h3, h⟩).1
      rw [ite_eq_right h1, ite_eq_left h3, ite_eq_right h4, zero_mul, mul_zero]
    · rw [ite_eq_right h1, ite_eq_right h3, zero_mul, zero_mul]

/-- Explicit higher-order hard-core conditional intensity on `PointConfig.empty`:
`λ^m(x₁, ..., xₘ; ∅) = β^m · 1{dist(xᵢ, xⱼ) > R for all i ≠ j}`. -/
theorem higherPapangelou_hardCore_empty {S : Type*} [PseudoMetricSpace S] (β : ℝ≥0) (R : ℝ) :
    ∀ (m : ℕ) {t : Fin m → S}, Function.Injective t →
      higherPapangelou (hardCorePapangelou β R) m t PointConfig.empty =
        by classical exact if ∀ i j : Fin m, i ≠ j → R < dist (t i) (t j) then (β : ℝ≥0∞) ^ m
          else 0
  | 0, _, _ => by simp
  | m + 1, t, ht => by
    classical
    have hinit : Function.Injective (Fin.init t) := fun i j h ↦ Fin.castSucc_inj.mp (ht h)
    have ih := higherPapangelou_hardCore_empty β R m hinit
    conv_lhs => rw [← Fin.snoc_init_self t, higherPapangelou_snoc]
    rw [ih, PointConfig.empty_union, hardCorePapangelou_def]
    have hcond : ((∀ i j : Fin m, i ≠ j → R < dist (Fin.init t i) (Fin.init t j)) ∧
        (∀ x ∈ (configOfTuple (Fin.init t)).pts \ {t (Fin.last m)}, R < dist (t (Fin.last m)) x)) ↔
        ∀ i j : Fin (m + 1), i ≠ j → R < dist (t i) (t j) := by
      simp only [pts_configOfTuple, Set.mem_sdiff, mem_range, mem_singleton_iff, Fin.init]
      constructor
      · rintro ⟨h1, h2⟩ i j hij
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · exact h1 i' j' (fun h ↦ hij (congrArg Fin.castSucc h))
        · rw [dist_comm]
          exact h2 (t i'.castSucc) ⟨⟨i', rfl⟩, fun h ↦ Fin.castSucc_ne_last i' (ht h)⟩
        · exact h2 (t j'.castSucc) ⟨⟨j', rfl⟩, fun h ↦ Fin.castSucc_ne_last j' (ht h)⟩
        · exact False.elim (hij rfl)
      · intro h
        refine ⟨fun i' j' hij ↦ h i'.castSucc j'.castSucc (fun heq ↦ hij (Fin.castSucc_inj.mp heq)),
          fun x ⟨⟨i', hi'⟩, _⟩ ↦ hi' ▸ h (Fin.last m) i'.castSucc (Fin.castSucc_ne_last i').symm⟩
    by_cases hall : ∀ i j : Fin (m + 1), i ≠ j → R < dist (t i) (t j)
    · obtain ⟨h1, h2⟩ := hcond.mpr hall
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hall, pow_succ]
    · by_cases h1 : ∀ i j : Fin m, i ≠ j → R < dist (Fin.init t i) (Fin.init t j)
      · have h2 : ¬ ∀ x ∈ (configOfTuple (Fin.init t)).pts \ {t (Fin.last m)},
            R < dist (t (Fin.last m)) x := fun h2 ↦ hall (hcond.mp ⟨h1, h2⟩)
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hall, mul_zero]
      · rw [ite_eq_right h1, ite_eq_right hall, zero_mul]

/-- Hard-core whole-space Janossy density formula under the empty-configuration void-probability
representation `V(S) = exp(-β |S|)`. -/
theorem betschJanossy_univ_hardCore_of_voidExp {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (ν : Measure S) (β : ℝ≥0) (R : ℝ)
    (P : Measure (PointConfig S))
    (hV : voidProbConfig P Set.univ = expNegENNReal ((β : ℝ≥0∞) * ν Set.univ))
    {m : ℕ} {t : Fin m → S} (ht : Function.Injective t) :
    betschJanossy (hardCorePapangelou β R) P Set.univ (configOfTuple t) =
      (by classical exact if ∀ i j : Fin m, i ≠ j → R < dist (t i) (t j) then (β : ℝ≥0∞) ^ m
        else 0) * expNegENNReal ((β : ℝ≥0∞) * ν Set.univ) := by
  have hcoc : ∀ (u v : S) (γ : PointConfig S), u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      hardCorePapangelou β R u γ * hardCorePapangelou β R v (γ.insertPt u) =
        hardCorePapangelou β R v γ * hardCorePapangelou β R u (γ.insertPt v) :=
    fun u v γ huv hu hv ↦ @hardCorePapangelou_cocycle S _ β R u v huv γ hu hv
  rw [betschJanossy_univ_configOfTuple_of_cocycle (hardCorePapangelou β R) hcoc P ht,
    higherPapangelou_hardCore_empty β R m ht, hV]

/-- Maximum likelihood optimality of `β_hat = m / |S|` for the hard-core abundance parameter,
evaluated directly on the hard-core `logLikelihood` of `betschJanossy` when `dist (t i) (t j) > R`
and `V_β(S) = exp(-β |S|)`. -/
theorem hardCore_mle_beta {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (ν : Measure S) (R : ℝ) (P : ℝ≥0 → Measure (PointConfig S))
    (hV : ∀ β : ℝ≥0, voidProbConfig (P β) Set.univ = expNegENNReal ((β : ℝ≥0∞) * ν Set.univ))
    (hν0 : 0 < (ν Set.univ).toReal) (hνtop : ν Set.univ ≠ ⊤)
    {m : ℕ} (hm : 0 < m) {t : Fin m → S} (ht : Function.Injective t)
    (hdist : ∀ i j : Fin m, i ≠ j → R < dist (t i) (t j)) :
    let v : ℝ := (ν Set.univ).toReal
    let βhat : ℝ≥0 := ⟨(m : ℝ) / v, div_nonneg (Nat.cast_nonneg m) hν0.le⟩
    (∀ β : ℝ, 0 < β →
      HasDerivAt (fun b ↦ (m : ℝ) * Real.log b - v * b) ((m : ℝ) / β - v) β) ∧
      (m : ℝ) / (βhat : ℝ) - v = 0 ∧
      ∀ β : ℝ≥0, 0 < β →
        logLikelihood (fun b η ↦ betschJanossy (hardCorePapangelou b R) (P b) Set.univ η)
            β (configOfTuple t) ≤
          logLikelihood (fun b η ↦ betschJanossy (hardCorePapangelou b R) (P b) Set.univ η)
            βhat (configOfTuple t) := by
  intro v βhat
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hv_ne0 : v ≠ 0 := hν0.ne'
  have hll (β : ℝ≥0) (hβ : 0 < β) :
      logLikelihood (fun b η ↦ betschJanossy (hardCorePapangelou b R) (P b) Set.univ η)
          β (configOfTuple t) =
        (m : ℝ) * Real.log (β : ℝ) - v * (β : ℝ) := by
    classical
    have hmul_top : (β : ℝ≥0∞) * ν Set.univ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hνtop
    have hβpos : (0 : ℝ) < (β : ℝ) := hβ
    rw [logLikelihood_def, betschJanossy_univ_hardCore_of_voidExp ν β R (P β) (hV β) ht,
      ite_eq_left_iff.mpr (fun h ↦ absurd hdist h), ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.coe_toReal, toReal_expNegENNReal hmul_top, ENNReal.toReal_mul, ENNReal.coe_toReal,
      Real.log_mul (pow_ne_zero m hβpos.ne') (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp]; ring
  have hderiv : ∀ β : ℝ, 0 < β →
      HasDerivAt (fun b ↦ (m : ℝ) * Real.log b - v * b) ((m : ℝ) / β - v) β := fun β hβ ↦ by
    have hd1 : HasDerivAt (fun b ↦ (m : ℝ) * Real.log b) ((m : ℝ) * β⁻¹) β :=
      (Real.hasDerivAt_log hβ.ne').const_mul (m : ℝ)
    have hd2 : HasDerivAt (fun b ↦ v * b) v β := by
      simpa using (hasDerivAt_id β).const_mul v
    simpa [div_eq_mul_inv] using hd1.fun_sub hd2
  have hzero : (m : ℝ) / (βhat : ℝ) - v = 0 := by
    change (m : ℝ) / ((m : ℝ) / v) - v = 0; field_simp; ring
  refine ⟨hderiv, hzero, fun β hβ ↦ ?_⟩
  have hβhat_pos : (0 : ℝ≥0) < βhat := div_pos hm_pos hν0
  rw [hll β hβ, hll βhat hβhat_pos]
  have hβ_real : (0 : ℝ) < (β : ℝ) := hβ
  have hratio_pos : 0 < (β : ℝ) * v / (m : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hratio_pos
  have hdiff_log : Real.log (β : ℝ) - Real.log ((m : ℝ) / v) =
      Real.log ((β : ℝ) * v / (m : ℝ)) := by
    rw [← Real.log_div hβ_real.ne' (div_pos hm_pos hν0).ne']
    congr 1; field_simp; rfl
  have hbound : (m : ℝ) * Real.log (β : ℝ) - v * (β : ℝ) -
      ((m : ℝ) * Real.log (βhat : ℝ) - v * (βhat : ℝ)) ≤ 0 := by
    change (m : ℝ) * Real.log (β : ℝ) - v * (β : ℝ) -
      ((m : ℝ) * Real.log ((m : ℝ) / v) - v * ((m : ℝ) / v)) ≤ 0
    calc (m : ℝ) * Real.log (β : ℝ) - v * (β : ℝ) -
          ((m : ℝ) * Real.log ((m : ℝ) / v) - v * ((m : ℝ) / v))
        = (m : ℝ) * (Real.log (β : ℝ) - Real.log ((m : ℝ) / v) -
            ((β : ℝ) * v / (m : ℝ) - 1)) := by field_simp; ring
      _ = (m : ℝ) * (Real.log ((β : ℝ) * v / (m : ℝ)) - ((β : ℝ) * v / (m : ℝ) - 1)) := by
            rw [hdiff_log]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm_pos.le (sub_nonpos.mpr hlog)
  linarith

/-- **Counterexample showing the hard-core radius MLE requires `R < min dist`**: on `[0, 2] ⊆ ℝ`
with two distinct points `t = ![0, 1]` (pairwise distance `1`), choosing `R = 1` (at least as large
as the smallest pairwise distance) makes the hard-core likelihood vanish (`= 0`) for every
`β : ℝ≥0`, whereas `R' = 1 / 2 < 1` at `β = 1` gives `exp(-2) > 0`. -/
theorem hardCore_mle_radius_counterexample :
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 2)
    let t : Fin 2 → ℝ := ![0, 1]
    Function.Injective t ∧ (∀ i j : Fin 2, i ≠ j → 1 ≤ dist (t i) (t j)) ∧
      (∀ β : ℝ≥0,
        (by classical exact if ∀ i j : Fin 2, i ≠ j → (1 : ℝ) < dist (t i) (t j) then
          (β : ℝ≥0∞) ^ 2 else 0) * expNegENNReal ((β : ℝ≥0∞) * ν Set.univ) = 0) ∧
      0 < (by classical exact if ∀ i j : Fin 2, i ≠ j → (1 / 2 : ℝ) < dist (t i) (t j) then
          ((1 : ℝ≥0) : ℝ≥0∞) ^ 2 else 0) *
          expNegENNReal (((1 : ℝ≥0) : ℝ≥0∞) * ν Set.univ) := by
  intro ν t
  have ht : Function.Injective t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢
  have hdist1 : dist (t 0) (t 1) = 1 := by simp [t, Real.dist_eq]
  have hge : ∀ i j : Fin 2, i ≠ j → 1 ≤ dist (t i) (t j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using hdist1.symm.le
    · rw [dist_comm]; simpa using hdist1.symm.le
    · exact absurd rfl hij
  have hvol : ν Set.univ = 2 := by simp [ν, Real.volume_Icc]
  refine ⟨ht, hge, fun β ↦ ?_, ?_⟩
  · classical
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (h 0 1 (by decide)) (by rw [hdist1]; norm_num),
      zero_mul]
  · classical
    have hgt : ∀ i j : Fin 2, i ≠ j → (1 / 2 : ℝ) < dist (t i) (t j) := fun i j hij ↦ by
      linarith [hge i j hij]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, hvol]
    simp

end HardCoreModel

/-! ### Likelihood ratios and Bayesian posterior densities -/

section LikelihoodRatioAndPosterior

/-- Likelihood ratio formula `j_{θ₁}(x) / j_{θ₂}(x)` under exponential void-probability formulas
`V_{θᵢ}(S) = exp(-∫ q_{θᵢ}(u) dν(u))`. -/
theorem janossyLikelihoodRatio_of_voidExp {S Θ : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (ν : Measure S) (lam : Θ → S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ θ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam θ u γ * lam θ v (γ.insertPt u) = lam θ v γ * lam θ u (γ.insertPt v))
    (P : Θ → Measure (PointConfig S)) (q : Θ → S → ℝ≥0∞) (θ₁ θ₂ : Θ)
    (hV₁ : voidProbConfig (P θ₁) Set.univ = expNegENNReal (∫⁻ u, q θ₁ u ∂ν))
    (hV₂ : voidProbConfig (P θ₂) Set.univ = expNegENNReal (∫⁻ u, q θ₂ u ∂ν))
    (hq₁ : ∫⁻ u, q θ₁ u ∂ν ≠ ⊤) (hq₂ : ∫⁻ u, q θ₂ u ∂ν ≠ ⊤)
    {m : ℕ} {t : Fin m → S} (ht : Function.Injective t)
    (hpos₂ : ∀ i : Fin m,
      lam θ₂ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ 0)
    (htop₂ : ∀ i : Fin m,
      lam θ₂ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩)) ≠ ⊤) :
    (betschJanossy (lam θ₁) (P θ₁) Set.univ (configOfTuple t)).toReal /
        (betschJanossy (lam θ₂) (P θ₂) Set.univ (configOfTuple t)).toReal =
      (∏ i : Fin m,
        (lam θ₁ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal /
          (lam θ₂ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal) *
        Real.exp (-((∫⁻ u, q θ₁ u ∂ν).toReal - (∫⁻ u, q θ₂ u ∂ν).toReal)) := by
  let a : Fin m → ℝ := fun i ↦
    (lam θ₁ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal
  let b : Fin m → ℝ := fun i ↦
    (lam θ₂ (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))).toReal
  have hb_ne0 : ∀ i : Fin m, b i ≠ 0 := fun i ↦ ENNReal.toReal_ne_zero.mpr ⟨hpos₂ i, htop₂ i⟩
  have hprod₂_ne0 : ∏ i : Fin m, b i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hb_ne0 i
  have hexp₂_ne0 : Real.exp (-(∫⁻ u, q θ₂ u ∂ν).toReal) ≠ 0 := (Real.exp_pos _).ne'
  rw [betschJanossy_univ_of_voidExp ν (lam θ₁) (hcoc θ₁) (P θ₁) (q θ₁) hV₁ ht,
    betschJanossy_univ_of_voidExp ν (lam θ₂) (hcoc θ₂) (P θ₂) (q θ₂) hV₂ ht,
    ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_expNegENNReal hq₁,
    toReal_expNegENNReal hq₂, ENNReal.toReal_prod, ENNReal.toReal_prod,
    div_eq_iff (mul_ne_zero hprod₂_ne0 hexp₂_ne0)]
  change (∏ i : Fin m, a i) * Real.exp (-(∫⁻ u, q θ₁ u ∂ν).toReal) =
    (∏ i : Fin m, a i / b i) * Real.exp (-((∫⁻ u, q θ₁ u ∂ν).toReal - (∫⁻ u, q θ₂ u ∂ν).toReal)) *
      ((∏ i : Fin m, b i) * Real.exp (-(∫⁻ u, q θ₂ u ∂ν).toReal))
  have hprod_eq : (∏ i : Fin m, a i / b i) * (∏ i : Fin m, b i) = ∏ i : Fin m, a i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ div_mul_cancel₀ (a i) (hb_ne0 i)
  calc (∏ i : Fin m, a i) * Real.exp (-(∫⁻ u, q θ₁ u ∂ν).toReal)
      = ((∏ i : Fin m, a i / b i) * (∏ i : Fin m, b i)) *
          (Real.exp (-((∫⁻ u, q θ₁ u ∂ν).toReal - (∫⁻ u, q θ₂ u ∂ν).toReal)) *
            Real.exp (-(∫⁻ u, q θ₂ u ∂ν).toReal)) := by
          rw [hprod_eq, ← Real.exp_add]
          congr 2; ring
    _ = (∏ i : Fin m, a i / b i) *
          Real.exp (-((∫⁻ u, q θ₁ u ∂ν).toReal - (∫⁻ u, q θ₂ u ∂ν).toReal)) *
          ((∏ i : Fin m, b i) * Real.exp (-(∫⁻ u, q θ₂ u ∂ν).toReal)) := by ring

/-- Bayesian posterior probability measure on `Θ` given prior density `prior` wrt reference
measure `μ_Θ`, likelihood `j : Θ → PointConfig S → ℝ≥0∞`, and observed configuration `ω`. -/
def posteriorMeasure {S Θ : Type*} [Bornology S] [MeasurableSpace Θ] (μ_Θ : Measure Θ)
    (j : Θ → PointConfig S → ℝ≥0∞) (prior : Θ → ℝ≥0∞) (ω : PointConfig S) : Measure Θ :=
  (∫⁻ β, j β ω * prior β ∂μ_Θ)⁻¹ • μ_Θ.withDensity (fun β ↦ j β ω * prior β)

/-- Defining equation for `posteriorMeasure`. -/
theorem posteriorMeasure_def {S Θ : Type*} [Bornology S] [MeasurableSpace Θ] (μ_Θ : Measure Θ)
    (j : Θ → PointConfig S → ℝ≥0∞) (prior : Θ → ℝ≥0∞) (ω : PointConfig S) :
    posteriorMeasure μ_Θ j prior ω =
      (∫⁻ β, j β ω * prior β ∂μ_Θ)⁻¹ • μ_Θ.withDensity (fun β ↦ j β ω * prior β) := (rfl)

/-- Whenever the marginal evidence `∫⁻ β, j β ω * prior β ∂μ_Θ` is positive and finite,
`posteriorMeasure μ_Θ j prior ω` is a probability measure. -/
theorem isProbabilityMeasure_posteriorMeasure {S Θ : Type*} [Bornology S] [MeasurableSpace Θ]
    (μ_Θ : Measure Θ) (j : Θ → PointConfig S → ℝ≥0∞) (prior : Θ → ℝ≥0∞) (ω : PointConfig S)
    (hZ0 : ∫⁻ β, j β ω * prior β ∂μ_Θ ≠ 0) (hZtop : ∫⁻ β, j β ω * prior β ∂μ_Θ ≠ ⊤) :
    IsProbabilityMeasure (posteriorMeasure μ_Θ j prior ω) := by
  refine ⟨?_⟩
  rw [posteriorMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ENNReal.inv_mul_cancel hZ0 hZtop]

/-- The Bayesian posterior measure has density proportional to `β ↦ j β ω * prior β` wrt
`μ_Θ`. -/
theorem posteriorMeasure_eq_withDensity {S Θ : Type*} [Bornology S] [MeasurableSpace Θ]
    (μ_Θ : Measure Θ) (j : Θ → PointConfig S → ℝ≥0∞) (prior : Θ → ℝ≥0∞) (ω : PointConfig S)
    (hm : Measurable fun β ↦ j β ω * prior β) :
    posteriorMeasure μ_Θ j prior ω = μ_Θ.withDensity
      (fun β ↦ (∫⁻ β', j β' ω * prior β' ∂μ_Θ)⁻¹ * (j β ω * prior β)) := by
  ext s hs
  rw [posteriorMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    withDensity_apply _ hs, ← lintegral_const_mul _ hm]

/-- Explicit sequential-Papangelou Bayesian posterior density under exponential void-probability
representations `V_β(S) = exp(-∫ q_β(u) dν(u))`. -/
theorem posteriorMeasure_betschJanossy_of_voidExp {S Θ : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [MeasurableSpace Θ] (μ_Θ : Measure Θ)
    (ν : Measure S) (lam : Θ → S → PointConfig S → ℝ≥0∞)
    (hcoc : ∀ θ u v γ, u ≠ v → u ∉ γ.pts → v ∉ γ.pts →
      lam θ u γ * lam θ v (γ.insertPt u) = lam θ v γ * lam θ u (γ.insertPt v))
    (P : Θ → Measure (PointConfig S)) (q : Θ → S → ℝ≥0∞)
    (hV : ∀ θ, voidProbConfig (P θ) Set.univ = expNegENNReal (∫⁻ u, q θ u ∂ν))
    (prior : Θ → ℝ≥0∞) {m : ℕ} {t : Fin m → S} (ht : Function.Injective t)
    (hm : Measurable fun β ↦
      betschJanossy (lam β) (P β) Set.univ (configOfTuple t) * prior β) :
    let Z : ℝ≥0∞ := ∫⁻ β, betschJanossy (lam β) (P β) Set.univ (configOfTuple t) * prior β ∂μ_Θ
    posteriorMeasure μ_Θ (fun θ η ↦ betschJanossy (lam θ) (P θ) Set.univ η) prior
        (configOfTuple t) =
      μ_Θ.withDensity (fun β ↦ Z⁻¹ *
        ((∏ i : Fin m, lam β (t i) (configOfTuple (fun j : Fin i ↦ t ⟨j.1, j.2.trans i.isLt⟩))) *
          expNegENNReal (∫⁻ u, q β u ∂ν) * prior β)) := by
  intro Z
  rw [posteriorMeasure_eq_withDensity _ _ _ _ hm]
  congr 1; ext β
  rw [betschJanossy_univ_of_voidExp ν (lam β) (hcoc β) (P β) (q β) (hV β) ht]

end LikelihoodRatioAndPosterior

/-! ### Intensity decompositions and void-probability bounds -/

section IntensityBounds

private lemma compl_empty_config_eq {S : Type*} [Bornology S] :
    ({PointConfig.empty} : Set (PointConfig S)) = {ω : PointConfig S | ω.pts ∩ Set.univ = ∅} := by
  ext ω; simp [PointConfig.ext_iff]

/-- Extended-nonnegative law of total expectation decomposing the first-order intensity
`ρ(u) = E[λ(u; X)]` at the empty configuration:
`ρ(u) = λ(u; ∅) * V(S) + E[λ(u; X) | X ≠ ∅] * (1 - V(S))`. -/
theorem intensityFun_eq_add_compl {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S))
    [IsProbabilityMeasure P] (u : S) :
    intensityFun lam P u =
      lam u PointConfig.empty * voidProbConfig P Set.univ +
        (∫⁻ ω, lam u ω ∂P[|({PointConfig.empty}ᶜ : Set (PointConfig S))]) *
          (1 - voidProbConfig P Set.univ) := by
  let E : Set (PointConfig S) := {PointConfig.empty}
  have hEm : MeasurableSet E := by
    rw [show E = {ω : PointConfig S | ω.pts ∩ Set.univ = ∅} from compl_empty_config_eq]
    exact measurableSet_pts_inter_eq_empty MeasurableSet.univ
  have hPE : P E = voidProbConfig P Set.univ := by rw [voidProbConfig_def, ← compl_empty_config_eq]
  have hEc : P Eᶜ = 1 - voidProbConfig P Set.univ := by
    rw [measure_compl hEm (measure_ne_top P _), measure_univ, hPE]
  have h1 : (∫⁻ ω in E, lam u ω ∂P) = lam u PointConfig.empty * voidProbConfig P Set.univ := by
    rw [setLIntegral_congr_fun hEm (g := fun _ ↦ lam u PointConfig.empty)
      fun ω hω ↦ by rw [mem_singleton_iff.mp hω], setLIntegral_const, hPE]
  have h2 : (∫⁻ ω in Eᶜ, lam u ω ∂P) =
      (∫⁻ ω, lam u ω ∂P[|Eᶜ]) * (1 - voidProbConfig P Set.univ) := by
    by_cases h0 : P Eᶜ = 0
    · rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure, ← hEc, h0, mul_zero]
    · have htop : P Eᶜ ≠ ⊤ := measure_ne_top P _
      rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, mul_right_comm, ← hEc,
        ENNReal.inv_mul_cancel h0 htop, one_mul]
  rw [intensityFun_def, ← lintegral_add_compl (lam u) hEm, h1, h2]

/-- Real-valued law of total expectation decomposing `(ρ(u)).toReal` at the empty configuration. -/
theorem intensityFun_real_eq_add_compl {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S))
    [IsProbabilityMeasure P] (u : S) (hlam : Measurable (lam u))
    (hlam_top : ∀ᵐ ω ∂P, lam u ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (lam u ω).toReal) P) :
    (intensityFun lam P u).toReal =
      (lam u PointConfig.empty).toReal * (voidProbConfig P Set.univ).toReal +
        (∫ ω, (lam u ω).toReal ∂P[|({PointConfig.empty}ᶜ : Set (PointConfig S))]) *
          (1 - (voidProbConfig P Set.univ).toReal) := by
  let E : Set (PointConfig S) := {PointConfig.empty}
  have hEm : MeasurableSet E := by
    rw [show E = {ω : PointConfig S | ω.pts ∩ Set.univ = ∅} from compl_empty_config_eq]
    exact measurableSet_pts_inter_eq_empty MeasurableSet.univ
  have hPE : P E = voidProbConfig P Set.univ := by rw [voidProbConfig_def, ← compl_empty_config_eq]
  have hV_le : voidProbConfig P Set.univ ≤ 1 := by
    rw [voidProbConfig_def]; exact (measure_mono (subset_univ _)).trans_eq measure_univ
  have hEc_top : P Eᶜ ≠ ⊤ := measure_ne_top P _
  have hEc_val : (P Eᶜ).toReal = 1 - (voidProbConfig P Set.univ).toReal := by
    rw [measure_compl hEm (measure_ne_top P _), measure_univ, hPE,
      ENNReal.toReal_sub_of_le hV_le ENNReal.one_ne_top, ENNReal.toReal_one]
  have h_top0 : (lam u PointConfig.empty).toReal * (voidProbConfig P Set.univ).toReal =
      ∫ ω in E, (lam u ω).toReal ∂P := by
    rw [setIntegral_congr_fun hEm (g := fun _ ↦ (lam u PointConfig.empty).toReal)
        fun ω hω ↦ by rw [mem_singleton_iff.mp hω],
      setIntegral_const, smul_eq_mul, measureReal_def, hPE, mul_comm]
  have h_compl : (∫ ω, (lam u ω).toReal ∂P[|Eᶜ]) * (1 - (voidProbConfig P Set.univ).toReal) =
      ∫ ω in Eᶜ, (lam u ω).toReal ∂P := by
    by_cases h0 : P Eᶜ = 0
    · rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure, ← hEc_val, h0,
        ENNReal.toReal_zero, mul_zero]
    · rw [← hEc_val, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_inv, mul_right_comm,
        inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨h0, hEc_top⟩), one_mul]
  rw [intensityFun_def, ← integral_toReal hlam.aemeasurable
      (hlam_top.mono fun _ h ↦ lt_top_iff_ne_top.mpr h), ← integral_add_compl hEm hint, h_top0,
    h_compl]

private lemma isProbabilityMeasure_cond_nonempty {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (P : Measure (PointConfig S))
    [IsProbabilityMeasure P] (hVlt : voidProbConfig P Set.univ < 1) :
    IsProbabilityMeasure P[|({PointConfig.empty}ᶜ : Set (PointConfig S))] := by
  have hE : ({PointConfig.empty}ᶜ : Set (PointConfig S)) =
      {ω : PointConfig S | ω.pts ∩ Set.univ = ∅}ᶜ := by rw [← compl_empty_config_eq]
  have hPEc : P ({PointConfig.empty}ᶜ : Set (PointConfig S)) ≠ 0 := by
    rw [hE, measure_compl (measurableSet_pts_inter_eq_empty MeasurableSet.univ)
      (measure_ne_top P _), measure_univ]
    intro h0
    exact absurd (tsub_eq_zero_iff_le.mp h0) (by simpa [voidProbConfig_def] using hVlt.not_ge)
  exact cond_isProbabilityMeasure hPEc

/-- Exact ratio identity comparing `λ(u; ∅) / ρ(u)` to `V(S)⁻¹`:
`λ(u; ∅) / ρ(u) = V(S)⁻¹ - (E[λ(u; X) | X ≠ ∅] / ρ(u)) * (V(S)⁻¹ - 1)`. -/
theorem lam_empty_div_intensityFun_eq {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (lam : S → PointConfig S → ℝ≥0∞) (P : Measure (PointConfig S))
    [IsProbabilityMeasure P] (u : S) (hlam : Measurable (lam u))
    (hlam_top : ∀ᵐ ω ∂P, lam u ω ≠ ⊤)
    (hint : Integrable (fun ω ↦ (lam u ω).toReal) P)
    (hVpos : 0 < voidProbConfig P Set.univ) (hrho : (intensityFun lam P u).toReal ≠ 0) :
    (lam u PointConfig.empty).toReal / (intensityFun lam P u).toReal =
      (voidProbConfig P Set.univ).toReal⁻¹ -
        ((∫ ω, (lam u ω).toReal ∂P[|({PointConfig.empty}ᶜ : Set (PointConfig S))]) /
          (intensityFun lam P u).toReal) * ((voidProbConfig P Set.univ).toReal⁻¹ - 1) := by
  have hdecomp := intensityFun_real_eq_add_compl lam P u hlam hlam_top hint
  have hV_le : voidProbConfig P Set.univ ≤ 1 := by
    rw [voidProbConfig_def]; exact (measure_mono (subset_univ _)).trans_eq measure_univ
  have hV_ne0 : (voidProbConfig P Set.univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hVpos.ne', ne_top_of_le_ne_top ENNReal.one_ne_top hV_le⟩
  calc (lam u PointConfig.empty).toReal / (intensityFun lam P u).toReal
      = ((lam u PointConfig.empty).toReal * (voidProbConfig P Set.univ).toReal) /
          ((intensityFun lam P u).toReal * (voidProbConfig P Set.univ).toReal) := by
          field_simp
    _ = ((intensityFun lam P u).toReal -
          (∫ ω, (lam u ω).toReal ∂P[|({PointConfig.empty}ᶜ : Set (PointConfig S))]) *
            (1 - (voidProbConfig P Set.univ).toReal)) /
          ((intensityFun lam P u).toReal * (voidProbConfig P Set.univ).toReal) := by
          congr 1; linarith [hdecomp]
    _ = (voidProbConfig P Set.univ).toReal⁻¹ -
          ((∫ ω, (lam u ω).toReal ∂P[|({PointConfig.empty}ᶜ : Set (PointConfig S))]) /
            (intensityFun lam P u).toReal) * ((voidProbConfig P Set.univ).toReal⁻¹ - 1) := by
          field_simp

/-- For configuration-independent Poisson intensity `lam u _ = ρ u`, the ratio `λ(u; ∅) / ρ(u)`
and the decomposition expression both equal `1`. -/
theorem lam_empty_div_intensityFun_poisson {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (ρ : S → ℝ≥0∞) (P : Measure (PointConfig S))
    [IsProbabilityMeasure P] (u : S) (hρ0 : ρ u ≠ 0) (hρtop : ρ u ≠ ⊤)
    (hVpos : 0 < voidProbConfig P Set.univ) (hVlt : voidProbConfig P Set.univ < 1) :
    let lam : S → PointConfig S → ℝ≥0∞ := fun u _ ↦ ρ u
    (lam u PointConfig.empty).toReal / (intensityFun lam P u).toReal = 1 ∧
      (voidProbConfig P Set.univ).toReal⁻¹ -
        ((∫ ω, (lam u ω).toReal ∂P[|({PointConfig.empty}ᶜ : Set (PointConfig S))]) /
          (intensityFun lam P u).toReal) * ((voidProbConfig P Set.univ).toReal⁻¹ - 1) = 1 := by
  intro lam
  have hint_eq : intensityFun lam P u = ρ u := by simp [intensityFun_def, lam]
  have hrho_ne0 : (intensityFun lam P u).toReal ≠ 0 :=
    hint_eq ▸ ENNReal.toReal_ne_zero.mpr ⟨hρ0, hρtop⟩
  have hratio : (lam u PointConfig.empty).toReal / (intensityFun lam P u).toReal = 1 := by
    rw [hint_eq]; exact div_self (ENNReal.toReal_ne_zero.mpr ⟨hρ0, hρtop⟩)
  have := isProbabilityMeasure_cond_nonempty P hVlt
  refine ⟨hratio, ?_⟩
  rw [← lam_empty_div_intensityFun_eq lam P u measurable_const
      (ae_of_all _ fun _ ↦ hρtop) (by dsimp [lam]; exact integrable_const _) hVpos hrho_ne0,
    hratio]

/-- For an attractive conditional intensity, `λ(u; ∅) ≤ ρ(u) = E[λ(u; X)]`. -/
theorem IsAttractive.lam_empty_le_intensityFun {S : Type*} [Bornology S] [MeasurableSpace S]
    {lam : S → PointConfig S → ℝ≥0∞} (hatt : IsAttractive lam)
    (P : Measure (PointConfig S)) [IsProbabilityMeasure P] (u : S) :
    lam u PointConfig.empty ≤ intensityFun lam P u := by
  rw [intensityFun_def]
  calc lam u PointConfig.empty
      = ∫⁻ _, lam u PointConfig.empty ∂P := by simp
    _ ≤ ∫⁻ ω, lam u ω ∂P := lintegral_mono fun ω ↦
        (isAttractive_iff.mp hatt) u (PointConfig.pts_empty (S := S) ▸ Set.empty_subset ω.pts)

/-- For an attractive conditional intensity, `ρ(u) ≤ E[λ(u; X) | X ≠ ∅]` whenever `V(S) < 1`. -/
theorem IsAttractive.intensityFun_le_cond_nonempty {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {lam : S → PointConfig S → ℝ≥0∞}
    (hatt : IsAttractive lam) (P : Measure (PointConfig S)) [IsProbabilityMeasure P]
    (u : S) (hVlt : voidProbConfig P Set.univ < 1) :
    intensityFun lam P u ≤ ∫⁻ ω, lam u ω ∂P[|({PointConfig.empty}ᶜ : Set (PointConfig S))] := by
  have := isProbabilityMeasure_cond_nonempty P hVlt
  set C : ℝ≥0∞ := ∫⁻ ω, lam u ω ∂P[|({PointConfig.empty}ᶜ : Set (PointConfig S))]
  have h0_le : lam u PointConfig.empty ≤ C := by
    calc lam u PointConfig.empty
        = ∫⁻ _, lam u PointConfig.empty ∂P[|({PointConfig.empty}ᶜ : Set (PointConfig S))] := by simp
      _ ≤ C := lintegral_mono fun ω ↦
          (isAttractive_iff.mp hatt) u (PointConfig.pts_empty (S := S) ▸ Set.empty_subset ω.pts)
  rw [intensityFun_eq_add_compl lam P u]
  calc lam u PointConfig.empty * voidProbConfig P Set.univ + C * (1 - voidProbConfig P Set.univ)
      ≤ C * voidProbConfig P Set.univ + C * (1 - voidProbConfig P Set.univ) := by gcongr
    _ = C * (voidProbConfig P Set.univ + (1 - voidProbConfig P Set.univ)) := by rw [mul_add]
    _ = C := by rw [add_tsub_cancel_of_le hVlt.le, mul_one]

/-- For a repulsive conditional intensity, `ρ(u) ≤ λ(u; ∅)`. -/
theorem IsRepulsive.intensityFun_le_lam_empty {S : Type*} [Bornology S] [MeasurableSpace S]
    {lam : S → PointConfig S → ℝ≥0∞} (hrep : IsRepulsive lam)
    (P : Measure (PointConfig S)) [IsProbabilityMeasure P] (u : S) :
    intensityFun lam P u ≤ lam u PointConfig.empty := by
  rw [intensityFun_def]
  calc ∫⁻ ω, lam u ω ∂P
      ≤ ∫⁻ _, lam u PointConfig.empty ∂P :=
          lintegral_mono fun ω ↦
            (isRepulsive_iff.mp hrep) u (PointConfig.pts_empty (S := S) ▸ Set.empty_subset ω.pts)
    _ = lam u PointConfig.empty := by simp

/-- For a repulsive conditional intensity, `E[λ(u; X) | X ≠ ∅] ≤ ρ(u)` whenever `V(S) < 1`. -/
theorem IsRepulsive.cond_nonempty_le_intensityFun {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {lam : S → PointConfig S → ℝ≥0∞}
    (hrep : IsRepulsive lam) (P : Measure (PointConfig S)) [IsProbabilityMeasure P]
    (u : S) (hVlt : voidProbConfig P Set.univ < 1) :
    ∫⁻ ω, lam u ω ∂P[|({PointConfig.empty}ᶜ : Set (PointConfig S))] ≤ intensityFun lam P u := by
  have := isProbabilityMeasure_cond_nonempty P hVlt
  set C : ℝ≥0∞ := ∫⁻ ω, lam u ω ∂P[|({PointConfig.empty}ᶜ : Set (PointConfig S))]
  have h_le0 : C ≤ lam u PointConfig.empty := by
    calc C ≤ ∫⁻ _, lam u PointConfig.empty ∂P[|({PointConfig.empty}ᶜ : Set (PointConfig S))] :=
          lintegral_mono fun ω ↦
            (isRepulsive_iff.mp hrep) u (PointConfig.pts_empty (S := S) ▸ Set.empty_subset ω.pts)
      _ = lam u PointConfig.empty := by simp
  rw [intensityFun_eq_add_compl lam P u]
  calc C = C * (voidProbConfig P Set.univ + (1 - voidProbConfig P Set.univ)) := by
          rw [add_tsub_cancel_of_le hVlt.le, mul_one]
    _ = C * voidProbConfig P Set.univ + C * (1 - voidProbConfig P Set.univ) := by rw [mul_add]
    _ ≤ lam u PointConfig.empty * voidProbConfig P Set.univ +
          C * (1 - voidProbConfig P Set.univ) := by gcongr

/-- Under `IsEmptyIntensityGenFun`, an attractive model satisfies
`exp(-∫_B ρ(u) dν(u)) ≤ V(B)`. -/
theorem IsAttractive.expNeg_intensityFun_le_voidProbConfig {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {ν : Measure S}
    {lam : S → PointConfig S → ℝ≥0∞} (hatt : IsAttractive lam) {P : Measure (PointConfig S)}
    [IsProbabilityMeasure P] (hConj : IsEmptyIntensityGenFun ν lam P) {B : Set S}
    (hBb : IsBounded B) (hBm : MeasurableSet B) :
    expNegENNReal (∫⁻ u in B, intensityFun lam P u ∂ν) ≤ voidProbConfig P B := by
  rw [hConj.voidProbConfig_eq_of_isBounded hBb hBm]
  exact expNegENNReal_antitone (lintegral_mono fun u ↦ hatt.lam_empty_le_intensityFun P u)

/-- Under `IsEmptyIntensityGenFun`, a repulsive model satisfies
`V(B) ≤ exp(-∫_B ρ(u) dν(u))`. -/
theorem IsRepulsive.voidProbConfig_le_expNeg_intensityFun {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] {ν : Measure S}
    {lam : S → PointConfig S → ℝ≥0∞} (hrep : IsRepulsive lam) {P : Measure (PointConfig S)}
    [IsProbabilityMeasure P] (hConj : IsEmptyIntensityGenFun ν lam P) {B : Set S}
    (hBb : IsBounded B) (hBm : MeasurableSet B) :
    voidProbConfig P B ≤ expNegENNReal (∫⁻ u in B, intensityFun lam P u ∂ν) := by
  rw [hConj.voidProbConfig_eq_of_isBounded hBb hBm]
  exact expNegENNReal_antitone (lintegral_mono fun u ↦ hrep.intensityFun_le_lam_empty P u)

end IntensityBounds

end Papers.arxiv_2406_07075
