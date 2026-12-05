module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Rodenkirchen, A. Hoyer, "An Extension of
   Greenwood's Formula to Variances", arXiv:2406.07994, https://arxiv.org/abs/2406.07994.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
public import PaperLib.Statistics.Survival.CompetingRisks
public import Papers.arxiv_2406_07994.Estimators

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

/-!
# Asymptotic Foundations: CLT, Delta Method, and Discrete Right-Censored Survival Model

Formalizes the classical central limit theorem and univariate stochastic
delta method from Appendix 1, together with the discrete finite-grid
right-censored i.i.d. survival observation model, the empirical at-risk/event count covariance
matrix (`survCovMatrix`), the multivariate CLT for empirical survival counts, consistency of
empirical hazards, Kaplan–Meier survival, and scaled Greenwood variance, and the independent
censoring marginal identification bridge (`trueSurvival_censoredObs_eq_survivalFun`).

## Main declarations

- `Papers.arxiv_2406_07994.central_limit_theorem`,
  `Papers.arxiv_2406_07994.central_limit_theorem_cdf`: standardized i.i.d. central limit
  theorem in distribution and pointwise CDF form.
- `Papers.arxiv_2406_07994.delta_method`,
  `Papers.arxiv_2406_07994.delta_method_sqrt`: 1D stochastic delta method.
- `Papers.arxiv_2406_07994.atRiskProb`, `Papers.arxiv_2406_07994.eventProb`,
  `Papers.arxiv_2406_07994.trueHazard`, `Papers.arxiv_2406_07994.trueSurvival`,
  `Papers.arxiv_2406_07994.trueGreenwoodSum`,
  `Papers.arxiv_2406_07994.trueGreenwoodScale`: population survival functionals.
- `Papers.arxiv_2406_07994.survIndicatorMap`,
  `Papers.arxiv_2406_07994.empiricalCountsVec`,
  `Papers.arxiv_2406_07994.populationCountsVec`,
  `Papers.arxiv_2406_07994.survCovMatrix`: empirical count vector and exact `2k × 2k`
  population covariance matrix.
- `Papers.arxiv_2406_07994.tendstoInDistribution_empiricalCounts`,
  `Papers.arxiv_2406_07994.tendsto_prob_empiricalCounts`,
  `Papers.arxiv_2406_07994.tendsto_prob_yHatAt`,
  `Papers.arxiv_2406_07994.tendsto_prob_piHatAt`,
  `Papers.arxiv_2406_07994.tendsto_prob_hazardEst`,
  `Papers.arxiv_2406_07994.tendsto_prob_kaplanMeier`,
  `Papers.arxiv_2406_07994.tendsto_prob_mul_greenwoodVar`: multivariate CLT and consistency in
  probability for empirical survival estimators.
- `Papers.arxiv_2406_07994.trueSurvival_censoredObs_eq_survivalFun`: identification of
  `trueSurvival` with `ProbabilityTheory.survivalFun` under independent right censoring.

## Source correspondence

- `KM_Var.tex` (`arXiv:2406.07994`):
  - Appendix 1, `\label{thm:clt}` (`central_limit_theorem`, `central_limit_theorem_cdf`).
  - Appendix 1, `\label{thm:deltaM}` (`delta_method`, `delta_method_sqrt`).
  - Section 2: discrete right-censoring asymptotic model and consistency.

## Formalization Notes

None in Appendix 1; `delta_method` generalizes the univariate delta method by omitting the
unneeded nonzero-derivative hypothesis (interpreting `gaussianReal 0 0` as the point mass at `0`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_07994

section Appendix1Foundations

/-- Central Limit Theorem: for an i.i.d. sequence `X : ℕ → Ω → ℝ` in `L²(P)` with mean
`μ = ∫ ω, X 0 ω ∂P` and positive variance `0 < Var[X 0; P]`, the standardized sample mean
`(X̄_n - μ) / (σ / √n)` converges in distribution to `gaussianReal 0 1`. -/
theorem central_limit_theorem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLp : MemLp (X 0) 2 P) (hvar : 0 < Var[X 0; P]) :
    let μ : ℝ := ∫ ω, X 0 ω ∂P
    let σ : ℝ := √Var[X 0; P]
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((∑ k ∈ Finset.range n, X k ω) / (n : ℝ) - μ) / (σ / √(n : ℝ)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  intro μ σ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (Y := id) (P' := gaussianReal 0 Var[X 0; P].toNNReal) HasLaw.id hLp hindep hident
  have hdiv := hclt.continuous_comp (g := fun x : ℝ ↦ x / σ) (continuous_id.div_const σ)
  have hlaw : (gaussianReal 0 Var[X 0; P].toNNReal).map (fun x : ℝ ↦ x / σ) =
      gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const, zero_div]
    congr 1
    apply NNReal.coe_injective
    simp only [NNReal.coe_div, Real.coe_toNNReal _ (variance_nonneg _ _), NNReal.coe_mk,
      NNReal.coe_one, σ, Real.sq_sqrt hvar.le]
    exact div_self hvar.ne'
  have hcongr : TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ)) / σ)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
    ⟨hdiv.forall_aemeasurable, aemeasurable_id, by
      have hpm : (⟨(gaussianReal 0 Var[X 0; P].toNNReal).map (· / σ), inferInstance⟩ :
          ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 1).map id, inferInstance⟩ :=
        ProbabilityMeasure.toMeasure_injective (hlaw.trans Measure.map_id.symm)
      exact hpm ▸ hdiv.tendsto⟩
  have hpt : (fun (n : ℕ) ω ↦ ((∑ k ∈ Finset.range n, X k ω) / (n : ℝ) - μ) / (σ / √(n : ℝ))) =
      fun (n : ℕ) ω ↦ ((√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * μ)) / σ := by
    ext n ω
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hn_pos.ne', hsqrt_ne, hσ_pos.ne']
      rw [Real.sq_sqrt hn_pos.le, mul_comm]
  simpa only [hpt] using hcongr

/-- Pointwise CDF convergence form of the Central Limit Theorem. -/
theorem central_limit_theorem_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hLp : MemLp (X 0) 2 P) (hvar : 0 < Var[X 0; P]) (x : ℝ) :
    let μ : ℝ := ∫ ω, X 0 ω ∂P
    let σ : ℝ := √Var[X 0; P]
    Tendsto
      (fun n : ℕ ↦ P.real {ω | ((∑ k ∈ Finset.range n, X k ω) / (n : ℝ) - μ) / (σ / √(n : ℝ)) ≤ x})
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  intro μ σ
  have hclt := central_limit_theorem hindep hident hLp hvar
  have hcont : ContinuousAt (cdf ((gaussianReal 0 1).map id)) x := by
    rw [Measure.map_id]
    exact (lipschitzWith_cdf_gaussianReal 0 one_ne_zero).continuous.continuousAt
  have hlim := hclt.tendsto_cdf_of_continuousAt hcont
  simp only [Measure.map_id] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [Measure.cdf_map P _ (hclt.forall_aemeasurable n) x]
  rfl

/-- Univariate stochastic delta method: if `r n → +∞`, `r n * (X n - μ) → N(0, v)` in
distribution, `f ∘ X n` is `P`-a.e. measurable, and `f : ℝ → ℝ` has derivative `f'` at `μ`, then
`r n * (f (X n) - f μ) → N(0, (f')^2 * v)` in distribution without requiring `f' ≠ 0`. -/
theorem delta_method {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℕ → ℝ} {X : ℕ → Ω → ℝ} {μ : ℝ} {v : ℝ≥0} {f : ℝ → ℝ} {f' : ℝ}
    (hr : Tendsto r atTop atTop)
    (hX : TendstoInDistribution (fun n ω ↦ r n * (X n ω - μ)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 v))
    (hf_meas : ∀ n, AEMeasurable (fun ω ↦ f (X n ω)) P)
    (hf : HasDerivAt f f' μ) :
    TendstoInDistribution (fun n ω ↦ r n * (f (X n ω) - f μ)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 (NNReal.mk (f' ^ 2) (sq_nonneg f') * v)) := by
  have hdelta := hX.smul_sub_of_hasFDerivAt hr hf_meas hf.hasFDerivAt
  have hlaw : (gaussianReal 0 v).map (fun x : ℝ ↦ (ContinuousLinearMap.smulRight
      (1 : ℝ →L[ℝ] ℝ) f') x) =
      gaussianReal 0 (NNReal.mk (f' ^ 2) (sq_nonneg f') * v) := by
    have hfun : (fun x : ℝ ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f') x) =
        (· * f') := by
      ext x; simp
    rw [hfun, gaussianReal_map_mul_const, mul_zero]
  refine ⟨hdelta.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hpm : (⟨(gaussianReal 0 v).map
      (fun x : ℝ ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f') x), inferInstance⟩ :
      ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 (NNReal.mk (f' ^ 2) (sq_nonneg f') * v)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw.trans Measure.map_id.symm)
  exact hpm ▸ hdelta.tendsto

/-- Square-root-`n` specialization of `delta_method`. -/
theorem delta_method_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ : ℝ} {v : ℝ≥0} {f : ℝ → ℝ} {f' : ℝ}
    (hX : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (X n ω - μ)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 v))
    (hf_meas : ∀ n, AEMeasurable (fun ω ↦ f (X n ω)) P)
    (hf : HasDerivAt f f' μ) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (f (X n ω) - f μ)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P) (gaussianReal 0 (NNReal.mk (f' ^ 2) (sq_nonneg f') * v)) :=
  delta_method (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hX hf_meas hf

end Appendix1Foundations

section DiscreteSurvivalModel

/-- Population at-risk probability `y_j = P.real {ω | t j ≤ Z ω}` at grid point `t j`. -/
noncomputable def atRiskProb {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (t : Fin k → ℝ) (Z : Ω → ℝ) (P : Measure Ω) (j : Fin k) : ℝ :=
  P.real {ω | t j ≤ Z ω}

/-- Definitional expansion of `atRiskProb`. -/
theorem atRiskProb_def {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (t : Fin k → ℝ) (Z : Ω → ℝ) (P : Measure Ω) (j : Fin k) :
    atRiskProb t Z P j = P.real {ω | t j ≤ Z ω} := by rfl

/-- Population uncensored event probability `π_j = P.real {ω | Z ω = t j ∧ Δ ω = true}`
at grid point `t j`. -/
noncomputable def eventProb {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (t : Fin k → ℝ) (Z : Ω → ℝ) (Δ : Ω → Bool) (P : Measure Ω) (j : Fin k) : ℝ :=
  P.real {ω | Z ω = t j ∧ Δ ω = true}

/-- Definitional expansion of `eventProb`. -/
theorem eventProb_def {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (t : Fin k → ℝ) (Z : Ω → ℝ) (Δ : Ω → Bool) (P : Measure Ω) (j : Fin k) :
    eventProb t Z Δ P j = P.real {ω | Z ω = t j ∧ Δ ω = true} := by rfl

/-- Every `eventProb` is nonnegative. -/
theorem eventProb_nonneg {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (t : Fin k → ℝ) (Z : Ω → ℝ) (Δ : Ω → Bool) (P : Measure Ω) (j : Fin k) :
    0 ≤ eventProb t Z Δ P j :=
  measureReal_nonneg

/-- For every `j`, `eventProb t Z Δ P j ≤ atRiskProb t Z P j`. -/
theorem eventProb_le_atRiskProb {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (t : Fin k → ℝ) (Z : Ω → ℝ) (Δ : Ω → Bool) (P : Measure Ω) [IsFiniteMeasure P] (j : Fin k) :
    eventProb t Z Δ P j ≤ atRiskProb t Z P j :=
  measureReal_mono fun _ h ↦ h.1.ge

/-- Population discrete hazard rate `λ_j = π_j / y_j`. -/
noncomputable def trueHazard {k : ℕ} (y π : Fin k → ℝ) (j : Fin k) : ℝ :=
  π j / y j

/-- Definitional expansion of `trueHazard`. -/
theorem trueHazard_def {k : ℕ} (y π : Fin k → ℝ) (j : Fin k) :
    trueHazard y π j = π j / y j := by rfl

/-- Population discrete survival product `S = ∏ j, (1 - π_j / y_j)`. -/
noncomputable def trueSurvival {k : ℕ} (y π : Fin k → ℝ) : ℝ :=
  ∏ j : Fin k, (1 - π j / y j)

/-- Definitional expansion of `trueSurvival`. -/
theorem trueSurvival_def {k : ℕ} (y π : Fin k → ℝ) :
    trueSurvival y π = ∏ j : Fin k, (1 - π j / y j) := by rfl

/-- Population inner Greenwood sum `W = ∑ j, π_j / (y_j * (y_j - π_j))`. -/
noncomputable def trueGreenwoodSum {k : ℕ} (y π : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, π j / (y j * (y j - π j))

/-- Definitional expansion of `trueGreenwoodSum`. -/
theorem trueGreenwoodSum_def {k : ℕ} (y π : Fin k → ℝ) :
    trueGreenwoodSum y π = ∑ j : Fin k, π j / (y j * (y j - π j)) := by rfl

/-- Population asymptotic variance scale `σ_S^2 = S^2 * W` of `√N * (kaplanMeier - S)`. -/
noncomputable def trueGreenwoodScale {k : ℕ} (y π : Fin k → ℝ) : ℝ :=
  trueSurvival y π ^ 2 * trueGreenwoodSum y π

/-- Definitional expansion of `trueGreenwoodScale`. -/
theorem trueGreenwoodScale_def {k : ℕ} (y π : Fin k → ℝ) :
    trueGreenwoodScale y π = trueSurvival y π ^ 2 * trueGreenwoodSum y π := by rfl

/-- Single-observation indicator vector in `EuclideanSpace ℝ (Fin k ⊕ Fin k)` recording
at-risk indicators `1_{t j ≤ p.1}` and event indicators `1_{p.1 = t j ∧ p.2 = true}`. -/
noncomputable def survIndicatorMap {k : ℕ} (t : Fin k → ℝ) (p : ℝ × Bool) :
    EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  WithLp.toLp 2 <| Sum.elim (fun j ↦ if t j ≤ p.1 then (1 : ℝ) else 0)
    (fun j ↦ if p.1 = t j ∧ p.2 = true then (1 : ℝ) else 0)

/-- Population mean vector `(y, π)` in `EuclideanSpace ℝ (Fin k ⊕ Fin k)`. -/
noncomputable def populationCountsVec {k : ℕ} (y π : Fin k → ℝ) :
    EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  WithLp.toLp 2 <| Sum.elim y π

/-- Empirical counts vector `(yHat_N, piHat_N)` in `EuclideanSpace ℝ (Fin k ⊕ Fin k)`. -/
noncomputable def empiricalCountsVec {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) (N : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  WithLp.toLp 2 <| Sum.elim
    (fun j ↦ yHatAt (fun i : Fin N ↦ Z i ω) (t j))
    (fun j ↦ piHatAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j))

/-- Exact `2k × 2k` population covariance matrix of the at-risk and event indicators
`survIndicatorMap t (Z 0 ω, Δ 0 ω)`. -/
noncomputable def survCovMatrix {k : ℕ} (y π : Fin k → ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  fun a b ↦ match a, b with
  | Sum.inl i, Sum.inl j => y (max i j) - y i * y j
  | Sum.inl i, Sum.inr j => (if i ≤ j then π j else 0) - y i * π j
  | Sum.inr i, Sum.inl j => (if j ≤ i then π i else 0) - π i * y j
  | Sum.inr i, Sum.inr j => (if i = j then π i else 0) - π i * π j

/-- Measurability of `survIndicatorMap t`. -/
@[fun_prop]
theorem measurable_survIndicatorMap {k : ℕ} (t : Fin k → ℝ) :
    Measurable (survIndicatorMap t) := by
  have hcomp : survIndicatorMap t = WithLp.toLp 2 ∘ fun p : ℝ × Bool ↦
      Sum.elim (fun j ↦ if t j ≤ p.1 then (1 : ℝ) else 0)
        (fun j ↦ if p.1 = t j ∧ p.2 = true then (1 : ℝ) else 0) := rfl
  rw [hcomp]
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun s ↦ ?_)
  rcases s with j | j
  · simp only [Sum.elim_inl]
    exact measurable_const.ite (measurableSet_le measurable_const measurable_fst) measurable_const
  · simp only [Sum.elim_inr]
    have hs : MeasurableSet {p : ℝ × Bool | p.1 = t j ∧ p.2 = true} :=
      (measurableSet_eq.preimage measurable_fst).inter (measurableSet_eq.preimage measurable_snd)
    exact measurable_const.ite hs measurable_const

theorem survIndicatorMap_inl {k : ℕ} (t : Fin k → ℝ) (p : ℝ × Bool) (j : Fin k) :
    survIndicatorMap t p (Sum.inl j) = if t j ≤ p.1 then (1 : ℝ) else 0 := by rfl

theorem survIndicatorMap_inr {k : ℕ} (t : Fin k → ℝ) (p : ℝ × Bool) (j : Fin k) :
    survIndicatorMap t p (Sum.inr j) = if p.1 = t j ∧ p.2 = true then (1 : ℝ) else 0 := by rfl

theorem populationCountsVec_inl {k : ℕ} (y π : Fin k → ℝ) (j : Fin k) :
    populationCountsVec y π (Sum.inl j) = y j := by rfl

theorem populationCountsVec_inr {k : ℕ} (y π : Fin k → ℝ) (j : Fin k) :
    populationCountsVec y π (Sum.inr j) = π j := by rfl

theorem empiricalCountsVec_inl {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) (N : ℕ) (ω : Ω) (j : Fin k) :
    empiricalCountsVec t Z Δ N ω (Sum.inl j) = yHatAt (fun i : Fin N ↦ Z i ω) (t j) := by rfl

theorem empiricalCountsVec_inr {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) (N : ℕ) (ω : Ω) (j : Fin k) :
    empiricalCountsVec t Z Δ N ω (Sum.inr j) =
      piHatAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) := by rfl

/-- Entrywise expansion of `survCovMatrix`. -/
theorem survCovMatrix_inl_inl {k : ℕ} (y π : Fin k → ℝ) (i j : Fin k) :
    survCovMatrix y π (Sum.inl i) (Sum.inl j) = y (max i j) - y i * y j := by rfl

theorem survCovMatrix_inl_inr {k : ℕ} (y π : Fin k → ℝ) (i j : Fin k) :
    survCovMatrix y π (Sum.inl i) (Sum.inr j) = (if i ≤ j then π j else 0) - y i * π j := by rfl

theorem survCovMatrix_inr_inl {k : ℕ} (y π : Fin k → ℝ) (i j : Fin k) :
    survCovMatrix y π (Sum.inr i) (Sum.inl j) = (if j ≤ i then π i else 0) - π i * y j := by rfl

theorem survCovMatrix_inr_inr {k : ℕ} (y π : Fin k → ℝ) (i j : Fin k) :
    survCovMatrix y π (Sum.inr i) (Sum.inr j) = (if i = j then π i else 0) - π i * π j := by rfl

/-- On any finite sample `N > 0`, `empiricalCountsVec` equals the sample mean of `survIndicatorMap`
over `Fin N`. -/
theorem empiricalCountsVec_eq_avg {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) (N : ℕ) (ω : Ω) :
    empiricalCountsVec t Z Δ N ω =
      (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, survIndicatorMap t (Z i ω, Δ i ω) := by
  ext s
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  rw [inv_mul_eq_div, ← Fin.sum_univ_eq_sum_range]
  rcases s with j | j
  · simp only [empiricalCountsVec_inl, yHatAt_def, atRiskCount_def, Fintype.card_fin,
      Finset.card_filter]
    push_cast
    rfl
  · simp only [empiricalCountsVec_inr, piHatAt_def, eventCountAt_def, Fintype.card_fin,
      Finset.card_filter]
    push_cast
    rfl

/-- Almost-everywhere measurability of `empiricalCountsVec t Z Δ N` under identically distributed
measurable pairs `(Z i, Δ i)`. -/
theorem aemeasurable_empiricalCountsVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (t : Fin k → ℝ) {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    (N : ℕ) :
    AEMeasurable (empiricalCountsVec t Z Δ N) P := by
  have hsum : AEMeasurable
      (fun ω ↦ ∑ i ∈ Finset.range N, survIndicatorMap t (Z i ω, Δ i ω)) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦
      (measurable_survIndicatorMap t).comp_aemeasurable (hident i).aemeasurable_fst
  have hemp : empiricalCountsVec t Z Δ N =
      fun ω ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, survIndicatorMap t (Z i ω, Δ i ω) := by
    ext ω s; exact congrArg (· s) (empiricalCountsVec_eq_avg t Z Δ N ω)
  rw [hemp]
  exact (measurable_const_smul (N : ℝ)⁻¹).comp_aemeasurable hsum

/-- Almost-everywhere measurability of `yHatAt` and `piHatAt` at grid times. -/
theorem aemeasurable_yHatAt_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (t : Fin k → ℝ) {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    (N : ℕ) (j : Fin k) :
    AEMeasurable (fun ω ↦ yHatAt (fun i : Fin N ↦ Z i ω) (t j)) P :=
  (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).continuous.measurable.comp_aemeasurable
    (aemeasurable_empiricalCountsVec t hident N)

theorem aemeasurable_piHatAt_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (t : Fin k → ℝ) {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    (N : ℕ) (j : Fin k) :
    AEMeasurable (fun ω ↦ piHatAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j)) P :=
  (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).continuous.measurable.comp_aemeasurable
    (aemeasurable_empiricalCountsVec t hident N)

private lemma memLp_survIndicatorMap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {k : ℕ} (t : Fin k → ℝ) {Z : Ω → ℝ} {Δ : Ω → Bool}
    (hZ : Measurable Z) (hΔ : Measurable Δ) :
    MemLp (fun ω ↦ survIndicatorMap t (Z ω, Δ ω)) 2 P := by
  have hm : Measurable (fun ω ↦ survIndicatorMap t (Z ω, Δ ω)) :=
    (measurable_survIndicatorMap t).comp (hZ.prodMk hΔ)
  refine MemLp.of_bound hm.aestronglyMeasurable (√(Fintype.card (Fin k ⊕ Fin k) : ℝ))
    (.of_forall fun ω ↦ ?_)
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ s : Fin k ⊕ Fin k, ‖survIndicatorMap t (Z ω, Δ ω) s‖ ^ 2
      ≤ ∑ _s : Fin k ⊕ Fin k, (1 : ℝ) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rcases s with j | j
        · simp only [survIndicatorMap_inl]; split_ifs <;> norm_num
        · simp only [survIndicatorMap_inr]; split_ifs <;> norm_num
    _ = (Fintype.card (Fin k ⊕ Fin k) : ℝ) := by simp

private lemma integral_ite_one_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω}) :
    ∫ ω, (if p ω then (1 : ℝ) else 0) ∂P = P.real {ω | p ω} := by
  rw [show (fun ω ↦ if p ω then (1 : ℝ) else 0) = ({ω | p ω}).indicator (1 : Ω → ℝ) by
    ext ω; by_cases h : p ω <;> simp [h], integral_indicator_one hp]

/-- Expectation of `survIndicatorMap` equals `populationCountsVec`. -/
theorem integral_survIndicatorMap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (t : Fin k → ℝ) {Z : Ω → ℝ} {Δ : Ω → Bool}
    (hZ : Measurable Z) (hΔ : Measurable Δ) :
    ∫ ω, survIndicatorMap t (Z ω, Δ ω) ∂P =
      populationCountsVec (atRiskProb t Z P) (eventProb t Z Δ P) := by
  have hLp := memLp_survIndicatorMap P t hZ hΔ
  ext s
  rw [eval_integral_piLp (q := 2) (fun j ↦ (hLp.continuousLinearMap_comp (𝕜 := ℝ)
    (EuclideanSpace.proj j)).integrable one_le_two) s]
  rcases s with j | j
  · have hA : MeasurableSet {ω | t j ≤ Z ω} := measurableSet_le measurable_const hZ
    simpa only [survIndicatorMap_inl, populationCountsVec_inl, atRiskProb_def] using
      integral_ite_one_zero (P := P) hA
  · have hB : MeasurableSet {ω | Z ω = t j ∧ Δ ω = true} :=
      (measurableSet_eq.preimage hZ).inter (measurableSet_eq.preimage hΔ)
    simpa only [survIndicatorMap_inr, populationCountsVec_inr, eventProb_def] using
      integral_ite_one_zero (P := P) hB

/-- Entrywise identification of `TauCeti.covMatrix` of `survIndicatorMap` with `survCovMatrix`. -/
theorem covMatrix_survIndicatorMap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : Ω → ℝ} {Δ : Ω → Bool} (hZ : Measurable Z) (hΔ : Measurable Δ) :
    TauCeti.covMatrix (P.map (fun ω ↦ survIndicatorMap t (Z ω, Δ ω))) =
      survCovMatrix (atRiskProb t Z P) (eventProb t Z Δ P) := by
  have hLp := memLp_survIndicatorMap P t hZ hΔ
  have hcoord : ∀ s, MemLp (fun ω ↦ survIndicatorMap t (Z ω, Δ ω) s) 2 P := fun s ↦
    (EuclideanSpace.proj (𝕜 := ℝ) s).comp_memLp' hLp
  ext a b
  rw [covMatrix_map_apply hLp a b, covariance_eq_sub (hcoord a) (hcoord b)]
  have hA : ∀ i : Fin k, MeasurableSet {ω | t i ≤ Z ω} :=
    fun i ↦ measurableSet_le measurable_const hZ
  have hB : ∀ i : Fin k, MeasurableSet {ω | Z ω = t i ∧ Δ ω = true} := fun i ↦
    (measurableSet_eq.preimage hZ).inter (measurableSet_eq.preimage hΔ)
  rcases a with i | i <;> rcases b with j | j
  · simp only [survCovMatrix_inl_inl, atRiskProb_def, Pi.mul_apply, survIndicatorMap_inl]
    rw [integral_ite_one_zero (hA i), integral_ite_one_zero (hA j)]
    have hprod : (fun ω ↦ (if t i ≤ Z ω then (1 : ℝ) else 0) *
        (if t j ≤ Z ω then (1 : ℝ) else 0)) =
        fun ω ↦ if t (max i j) ≤ Z ω then (1 : ℝ) else 0 := by
      ext ω
      have hmax : t (max i j) = max (t i) (t j) := hmono.monotone.map_max
      by_cases h1 : t i ≤ Z ω <;> by_cases h2 : t j ≤ Z ω <;>
        simp [h1, h2, hmax, max_le_iff]
    rw [hprod, integral_ite_one_zero (hA (max i j))]
  · simp only [survCovMatrix_inl_inr, atRiskProb_def, eventProb_def, Pi.mul_apply,
      survIndicatorMap_inl, survIndicatorMap_inr]
    rw [integral_ite_one_zero (hA i), integral_ite_one_zero (hB j)]
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte]
      have hprod : (fun ω ↦ (if t i ≤ Z ω then (1 : ℝ) else 0) *
          (if Z ω = t j ∧ Δ ω = true then (1 : ℝ) else 0)) =
          fun ω ↦ if Z ω = t j ∧ Δ ω = true then (1 : ℝ) else 0 := by
        ext ω; by_cases h2 : Z ω = t j ∧ Δ ω = true
        · simp [h2, hmono.monotone hij]
        · simp [h2]
      rw [hprod, integral_ite_one_zero (hB j)]
    · simp only [hij, ↓reduceIte]
      have hlt : t j < t i := hmono (lt_of_not_ge hij)
      have hprod : (fun ω ↦ (if t i ≤ Z ω then (1 : ℝ) else 0) *
          (if Z ω = t j ∧ Δ ω = true then (1 : ℝ) else 0)) = fun _ ↦ 0 := by
        ext ω; by_cases h2 : Z ω = t j ∧ Δ ω = true
        · simp [h2, hlt.not_ge]
        · simp [h2]
      rw [hprod, integral_zero]
  · simp only [survCovMatrix_inr_inl, atRiskProb_def, eventProb_def, Pi.mul_apply,
      survIndicatorMap_inr, survIndicatorMap_inl]
    rw [integral_ite_one_zero (hB i), integral_ite_one_zero (hA j)]
    by_cases hji : j ≤ i
    · simp only [hji, ↓reduceIte]
      have hprod : (fun ω ↦ (if Z ω = t i ∧ Δ ω = true then (1 : ℝ) else 0) *
          (if t j ≤ Z ω then (1 : ℝ) else 0)) =
          fun ω ↦ if Z ω = t i ∧ Δ ω = true then (1 : ℝ) else 0 := by
        ext ω; by_cases h1 : Z ω = t i ∧ Δ ω = true
        · simp [h1, hmono.monotone hji]
        · simp [h1]
      rw [hprod, integral_ite_one_zero (hB i)]
    · simp only [hji, ↓reduceIte]
      have hlt : t i < t j := hmono (lt_of_not_ge hji)
      have hprod : (fun ω ↦ (if Z ω = t i ∧ Δ ω = true then (1 : ℝ) else 0) *
          (if t j ≤ Z ω then (1 : ℝ) else 0)) = fun _ ↦ 0 := by
        ext ω; by_cases h1 : Z ω = t i ∧ Δ ω = true
        · simp [h1, hlt.not_ge]
        · simp [h1]
      rw [hprod, integral_zero]
  · simp only [survCovMatrix_inr_inr, eventProb_def, Pi.mul_apply, survIndicatorMap_inr]
    rw [integral_ite_one_zero (hB i), integral_ite_one_zero (hB j)]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hprod : (fun ω ↦ (if Z ω = t i ∧ Δ ω = true then (1 : ℝ) else 0) *
          (if Z ω = t i ∧ Δ ω = true then (1 : ℝ) else 0)) =
          fun ω ↦ if Z ω = t i ∧ Δ ω = true then (1 : ℝ) else 0 := by
        ext ω; split_ifs <;> norm_num
      rw [hprod, integral_ite_one_zero (hB i)]
    · simp only [hij, ↓reduceIte]
      have hne : t i ≠ t j := hmono.injective.ne hij
      have hprod : (fun ω ↦ (if Z ω = t i ∧ Δ ω = true then (1 : ℝ) else 0) *
          (if Z ω = t j ∧ Δ ω = true then (1 : ℝ) else 0)) = fun _ ↦ 0 := by
        ext ω; by_cases h1 : Z ω = t i ∧ Δ ω = true
        · simp [h1, hne]
        · simp [h1]
      rw [hprod, integral_zero]

/-- Positive semidefiniteness of `survCovMatrix` for any measurable discrete survival law. -/
theorem posSemidef_survCovMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : Ω → ℝ} {Δ : Ω → Bool} (hZ : Measurable Z) (hΔ : Measurable Δ) :
    (survCovMatrix (atRiskProb t Z P) (eventProb t Z Δ P)).PosSemidef := by
  rw [← covMatrix_survIndicatorMap_eq hmono hZ hΔ]
  exact posSemidef_covMatrix_map (memLp_survIndicatorMap P t hZ hΔ)

/-- Multivariate empirical counts CLT: for i.i.d. observations `(Z_i, Δ_i)`,
`√N • (empiricalCountsVec t Z Δ N - populationCountsVec y π)` converges in distribution to
`multivariateGaussian 0 (survCovMatrix y π)`. -/
theorem tendstoInDistribution_empiricalCounts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • (empiricalCountsVec t Z Δ N ω - populationCountsVec y π))
      atTop (id : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin k ⊕ Fin k))
      (fun _ ↦ P) (multivariateGaussian 0 (survCovMatrix y π)) := by
  intro y π
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin k ⊕ Fin k) := fun i ω ↦ survIndicatorMap t (Z i ω, Δ i ω)
  have hU_indep : iIndepFun U P :=
    hindep.comp (fun _ ↦ survIndicatorMap t) (fun _ ↦ measurable_survIndicatorMap t)
  have hU_ident : ∀ i, IdentDistrib (U i) (U 0) P P := fun i ↦
    (hident i).comp (measurable_survIndicatorMap t)
  have hU_Lp : MemLp (U 0) 2 P := memLp_survIndicatorMap P t hZ hΔ
  have hU_mean : ∫ ω, U 0 ω ∂P = populationCountsVec y π :=
    integral_survIndicatorMap_eq t hZ hΔ
  have hU_cov : TauCeti.covMatrix (P.map (U 0)) = survCovMatrix y π :=
    covMatrix_survIndicatorMap_eq hmono hZ hΔ
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := multivariateGaussian 0 (survCovMatrix y π)) (Z := id)
    hU_indep hU_ident hU_Lp (hU_cov ▸ HasLaw.id)
  have hcongr_fn : ∀ᶠ N : ℕ in atTop,
      (fun ω ↦ (√(N : ℝ))⁻¹ • (∑ i ∈ Finset.range N, U i ω - (N : ℝ) • ∫ ω', U 0 ω' ∂P)) =ᵐ[P]
      fun ω ↦ √(N : ℝ) • (empiricalCountsVec t Z Δ N ω - populationCountsVec y π) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ .of_forall fun ω ↦ ?_⟩
    ext s
    dsimp only
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrt_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
    have hsq : √(N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
    rw [empiricalCountsVec_eq_avg, hU_mean]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, U]
    have hdiv_eq : (√(N : ℝ))⁻¹ = √(N : ℝ) * (N : ℝ)⁻¹ := by
      field_simp [hNpos.ne', hsqrt_ne]
      exact hsq.symm
    rw [hdiv_eq]
    field_simp [hNpos.ne']
  have hmeas_rhs : ∀ N : ℕ, AEMeasurable
      (fun ω ↦ √(N : ℝ) • (empiricalCountsVec t Z Δ N ω - populationCountsVec y π)) P := by
    intro N
    exact (measurable_const_smul (√(N : ℝ))).comp_aemeasurable
      ((aemeasurable_empiricalCountsVec t hident N).sub_const _)
  exact hclt.congr' hmeas_rhs hcongr_fn .rfl

/-- Consistency in probability of `empiricalCountsVec`. -/
theorem tendsto_prob_empiricalCounts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P {ω | ε < ‖empiricalCountsVec t Z Δ N ω - populationCountsVec y π‖})
        atTop (𝓝 0) := by
  intro y π
  have hclt := tendstoInDistribution_empiricalCounts hmono hZ hΔ hindep hident
  have hcons := fun ε (hε : 0 < ε) ↦
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hclt hε
  exact tendsto_prob_lt_iff_le.mpr fun ε hε ↦
    tendsto_measure_zero_iff_tendsto_measureReal_zero.mpr (hcons ε hε)

/-- Consistency in probability of the empirical at-risk proportion `yHatAt`. -/
theorem tendsto_prob_yHatAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    (j : Fin k) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦
        P {ω | ε < |yHatAt (fun i : Fin N ↦ Z i ω) (t j) - atRiskProb t (Z 0) P j|})
        atTop (𝓝 0) := by
  intro ε hε
  have hvec := tendsto_prob_empiricalCounts hmono hZ hΔ hindep hident ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvec (fun _ ↦ bot_le)
    fun N ↦ measure_mono fun ω hω ↦ ?_
  have hle : |yHatAt (fun i : Fin N ↦ Z i ω) (t j) - atRiskProb t (Z 0) P j| ≤
      ‖empiricalCountsVec t Z Δ N ω - populationCountsVec (atRiskProb t (Z 0) P)
        (eventProb t (Z 0) (Δ 0) P)‖ := by
    simpa only [PiLp.sub_apply, empiricalCountsVec_inl, populationCountsVec_inl, Real.norm_eq_abs]
      using PiLp.norm_apply_le (empiricalCountsVec t Z Δ N ω -
        populationCountsVec (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P)) (Sum.inl j)
  exact lt_of_lt_of_le hω hle

/-- Consistency in probability of the empirical event proportion `piHatAt`. -/
theorem tendsto_prob_piHatAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    (j : Fin k) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P {ω | ε < |piHatAt (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) (t j) - eventProb t (Z 0) (Δ 0) P j|}) atTop (𝓝 0) := by
  intro ε hε
  have hvec := tendsto_prob_empiricalCounts hmono hZ hΔ hindep hident ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvec (fun _ ↦ bot_le)
    fun N ↦ measure_mono fun ω hω ↦ ?_
  have hle : |piHatAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) -
        eventProb t (Z 0) (Δ 0) P j| ≤
      ‖empiricalCountsVec t Z Δ N ω - populationCountsVec (atRiskProb t (Z 0) P)
        (eventProb t (Z 0) (Δ 0) P)‖ := by
    simpa only [PiLp.sub_apply, empiricalCountsVec_inr, populationCountsVec_inr, Real.norm_eq_abs]
      using PiLp.norm_apply_le (empiricalCountsVec t Z Δ N ω -
        populationCountsVec (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P)) (Sum.inr j)
  exact lt_of_lt_of_le hω hle

/-- Consistency in probability of the empirical discrete hazard `hazardEst`. -/
theorem tendsto_prob_hazardEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {j : Fin k} (hy : 0 < atRiskProb t (Z 0) P j) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P {ω | ε < |hazardEst (fun i : Fin N ↦ Z i ω)
          (fun i : Fin N ↦ Δ i ω) (t j) -
        trueHazard (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P) j|}) atTop (𝓝 0) := by
  intro ε hε
  have hdiv := tendsto_prob_div hy.ne'
    (tendsto_prob_piHatAt hmono hZ hΔ hindep hident j)
    (tendsto_prob_yHatAt hmono hZ hΔ hindep hident j) ε hε
  refine hdiv.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq]
  have heq : piHatAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) /
      yHatAt (fun i : Fin N ↦ Z i ω) (t j) =
      hazardEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) := by
    simp only [piHatAt_def, yHatAt_def, hazardEst_def, Fintype.card_fin]
    exact div_div_div_cancel_right₀ hNne _ _
  rw [heq, trueHazard_def]

/-- Almost-sure finite-sample grid coverage lifted from `Z 0, Δ 0` across i.i.d. copies. -/
lemma ae_forall_grid_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {t : Fin k → ℝ} {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t) (N : ℕ) :
    ∀ᵐ ω ∂P, ∀ i : Fin N, Δ i ω = true → Z i ω ≤ x → Z i ω ∈ Set.range t := by
  let B : Set (ℝ × Bool) := {p | p.2 = true ∧ p.1 ≤ x ∧ p.1 ∉ Set.range t}
  have hB : MeasurableSet B :=
    (measurableSet_eq.preimage measurable_snd).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        ((Set.finite_range t).measurableSet.compl.preimage measurable_fst))
  have h0 : P ((fun ω ↦ (Z 0 ω, Δ 0 ω)) ⁻¹' B) = 0 := by
    rw [ae_iff] at hcov
    convert hcov using 2
    ext ω; simp [B]
  have hi : ∀ i : Fin N, ∀ᵐ ω ∂P, Δ i ω = true → Z i ω ≤ x → Z i ω ∈ Set.range t := by
    intro i
    rw [ae_iff]
    have hpre : {ω | ¬ (Δ i ω = true → Z i ω ≤ x → Z i ω ∈ Set.range t)} =
        (fun ω ↦ (Z i ω, Δ i ω)) ⁻¹' B := by
      ext ω; simp [B]
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hident i).aemeasurable_fst hB,
      (hident i).map_eq, Measure.map_apply (hZ.prodMk hΔ) hB]
    exact h0
  exact ae_all_iff.mpr hi

private lemma greenwoodScale_eq_grid_eval {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (hmono : StrictMono t) (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) {x : ℝ} (hx : ∀ j, t j ≤ x)
    {N : ℕ} (hN : 1 ≤ N) {ω : Ω}
    (hcov : ∀ i : Fin N, Δ i ω = true → Z i ω ≤ x → Z i ω ∈ Set.range t) :
    (N : ℝ) * greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x =
      trueGreenwoodScale (fun j ↦ empiricalCountsVec t Z Δ N ω (Sum.inl j))
        (fun j ↦ empiricalCountsVec t Z Δ N ω (Sum.inr j)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  rw [greenwoodVar_eq_grid_sum t hmono hx _ _ hcov, trueGreenwoodScale_def, trueSurvival_def,
    trueGreenwoodSum_def]
  simp only [empiricalCountsVec_inl, empiricalCountsVec_inr, yHatAt_def, piHatAt_def,
    Fintype.card_fin]
  have hprod : (∏ j : Fin k, (1 - (eventCountAt (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) (t j) : ℝ) /
          (atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ))) =
      ∏ j : Fin k, (1 - ((eventCountAt (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) (t j) : ℝ) / (N : ℝ)) /
          ((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) / (N : ℝ))) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [div_div_div_cancel_right₀ hNne]
  have hsum : (N : ℝ) * ∑ j : Fin k,
        (eventCountAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) : ℝ) /
          ((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) *
            ((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) -
              (eventCountAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) : ℝ))) =
      ∑ j : Fin k, ((eventCountAt (fun i : Fin N ↦ Z i ω)
          (fun i : Fin N ↦ Δ i ω) (t j) : ℝ) / (N : ℝ)) /
        (((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) / (N : ℝ)) *
          ((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) / (N : ℝ) -
            (eventCountAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) : ℝ) /
              (N : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set d : ℝ := (eventCountAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) : ℝ)
    set y : ℝ := (atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ)
    by_cases hy0 : y = 0
    · simp [hy0]
    · by_cases hyd : y - d = 0
      · have hydeq : y / (N : ℝ) - d / (N : ℝ) = 0 := by rw [← sub_div, hyd, zero_div]
        simp [hyd, hydeq]
      · have hyd' : y / (N : ℝ) - d / (N : ℝ) ≠ 0 := by
          rw [← sub_div]; exact div_ne_zero hyd hNne
        have hy' : y / (N : ℝ) ≠ 0 := div_ne_zero hy0 hNne
        field_simp [hy0, hyd, hy', hyd', hNne]
  rw [← hprod, mul_left_comm, hsum]

/-- Almost-everywhere measurability of `kaplanMeier` and `greenwoodVar` in the discrete model. -/
theorem aemeasurable_kaplanMeier_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t) {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t) {N : ℕ} (hN : 1 ≤ N) :
    AEMeasurable (fun ω ↦ kaplanMeier (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) P := by
  let g : EuclideanSpace ℝ (Fin k ⊕ Fin k) → ℝ :=
    fun v ↦ trueSurvival (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))
  have hproj : ∀ s : Fin k ⊕ Fin k, Measurable (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v s) :=
    fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) s).continuous.measurable
  have hg_meas : Measurable g := by
    dsimp [g, trueSurvival]
    refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
    exact measurable_const.sub ((hproj (Sum.inr j)).div (hproj (Sum.inl j)))
  refine (hg_meas.comp_aemeasurable (aemeasurable_empiricalCountsVec t hident N)).congr ?_
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  filter_upwards [ae_forall_grid_cov hZ hΔ hident hcov N] with ω hω
  rw [kaplanMeier_eq_grid_prod t hmono hx _ _ hω]
  dsimp [g, trueSurvival]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [empiricalCountsVec_inl, empiricalCountsVec_inr, yHatAt_def, piHatAt_def,
    Fintype.card_fin]
  rw [div_div_div_cancel_right₀ hNne]

theorem aemeasurable_greenwoodVar_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t) {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t) {N : ℕ} (hN : 1 ≤ N) :
    AEMeasurable (fun ω ↦ greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) P := by
  let g : EuclideanSpace ℝ (Fin k ⊕ Fin k) → ℝ :=
    fun v ↦ (N : ℝ)⁻¹ * trueGreenwoodScale (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))
  have hproj : ∀ s : Fin k ⊕ Fin k, Measurable (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v s) :=
    fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) s).continuous.measurable
  have hg_meas : Measurable g := by
    dsimp [g, trueGreenwoodScale, trueSurvival, trueGreenwoodSum]
    refine measurable_const.mul
      (((Finset.measurable_prod Finset.univ fun j _ ↦ ?_).pow_const 2).mul
        (Finset.measurable_sum Finset.univ fun j _ ↦ ?_))
    · exact measurable_const.sub ((hproj (Sum.inr j)).div (hproj (Sum.inl j)))
    · exact (hproj (Sum.inr j)).div ((hproj (Sum.inl j)).mul
        ((hproj (Sum.inl j)).sub (hproj (Sum.inr j))))
  refine (hg_meas.comp_aemeasurable (aemeasurable_empiricalCountsVec t hident N)).congr ?_
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  filter_upwards [ae_forall_grid_cov hZ hΔ hident hcov N] with ω hω
  dsimp [g]
  rw [← greenwoodScale_eq_grid_eval t hmono Z Δ hx hN hω, inv_mul_cancel_left₀ hNne]

/-- Consistency in probability of `kaplanMeier` toward `trueSurvival` in the discrete model. -/
theorem tendsto_prob_kaplanMeier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy : ∀ j, 0 < atRiskProb t (Z 0) P j) :
    let S := trueSurvival (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P)
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P {ω | ε < |kaplanMeier (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) x - S|}) atTop (𝓝 0) := by
  intro S ε hε
  let y := atRiskProb t (Z 0) P
  let π := eventProb t (Z 0) (Δ 0) P
  let g : EuclideanSpace ℝ (Fin k ⊕ Fin k) → ℝ :=
    fun v ↦ trueSurvival (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))
  have hg_cont : ContinuousAt g (populationCountsVec y π) := by
    dsimp [g, trueSurvival]
    refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
    refine continuousAt_const.sub ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).continuous.continuousAt.div
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).continuous.continuousAt (hy j).ne'
  have hvec : ∀ δ : ℝ, 0 < δ → Tendsto (fun N : ℕ ↦
      P {ω | δ < dist (empiricalCountsVec t Z Δ N ω) (populationCountsVec y π)}) atTop (𝓝 0) := by
    intro δ hδ
    simpa only [dist_eq_norm] using tendsto_prob_empiricalCounts hmono hZ hΔ hindep hident δ hδ
  have hg_prob := tendsto_prob_continuousAt hvec hg_cont ε hε
  refine hg_prob.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  refine measure_congr ?_
  filter_upwards [ae_forall_grid_cov hZ hΔ hident hcov N] with ω hω
  have hkm : g (empiricalCountsVec t Z Δ N ω) =
      kaplanMeier (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x := by
    rw [kaplanMeier_eq_grid_prod t hmono hx _ _ hω]
    dsimp [g, trueSurvival]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [empiricalCountsVec_inl, empiricalCountsVec_inr, yHatAt_def, piHatAt_def,
      Fintype.card_fin]
    rw [div_div_div_cancel_right₀ hNne]
  have hS_eq : g (populationCountsVec y π) = S := rfl
  simp only [Real.dist_eq, hkm, hS_eq]

/-- Consistency in probability of `N * greenwoodVar` toward `trueGreenwoodScale` in the
discrete model. -/
theorem tendsto_prob_mul_greenwoodVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j) :
    let σSq := trueGreenwoodScale (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P)
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P {ω | ε < |(N : ℝ) * greenwoodVar (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) x - σSq|}) atTop (𝓝 0) := by
  intro σSq ε hε
  let y := atRiskProb t (Z 0) P
  let π := eventProb t (Z 0) (Δ 0) P
  have hy_pos : ∀ j, 0 < y j := fun j ↦
    (hy_sub j).trans_le (sub_le_self _ (eventProb_nonneg t (Z 0) (Δ 0) P j))
  let g : EuclideanSpace ℝ (Fin k ⊕ Fin k) → ℝ :=
    fun v ↦ trueGreenwoodScale (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))
  have hg_cont : ContinuousAt g (populationCountsVec y π) := by
    dsimp [g, trueGreenwoodScale, trueSurvival, trueGreenwoodSum]
    refine (ContinuousAt.pow (tendsto_finsetProd Finset.univ fun j _ ↦ ?_) 2).mul
      (tendsto_finsetSum Finset.univ fun j _ ↦ ?_)
    · exact continuousAt_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).continuous.continuousAt.div
          (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).continuous.continuousAt (hy_pos j).ne')
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).continuous.continuousAt.div
        ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).continuous.continuousAt.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl j)).continuous.continuousAt.sub
            (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j)).continuous.continuousAt))
        (mul_pos (hy_pos j) (hy_sub j)).ne'
  have hvec : ∀ δ : ℝ, 0 < δ → Tendsto (fun N : ℕ ↦
      P {ω | δ < dist (empiricalCountsVec t Z Δ N ω) (populationCountsVec y π)}) atTop (𝓝 0) := by
    intro δ hδ
    simpa only [dist_eq_norm] using tendsto_prob_empiricalCounts hmono hZ hΔ hindep hident δ hδ
  have hg_prob := tendsto_prob_continuousAt hvec hg_cont ε hε
  refine hg_prob.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  refine measure_congr ?_
  filter_upwards [ae_forall_grid_cov hZ hΔ hident hcov N] with ω hω
  have hgw := greenwoodScale_eq_grid_eval t hmono Z Δ hx hN hω
  have hg_val : g (empiricalCountsVec t Z Δ N ω) =
      (N : ℝ) * greenwoodVar (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x := by
    dsimp [g]; exact hgw.symm
  have hσ_eq : g (populationCountsVec y π) = σSq := rfl
  simp only [Real.dist_eq, hg_val, hσ_eq]

private lemma prod_div_telescope_eq {k : ℕ} (f g : Fin k → ℝ)
    (hstep : ∀ i : Fin k, ∀ h : i.val + 1 < k, g i = f ⟨i.val + 1, h⟩)
    (hne : ∀ i : Fin k, f i ≠ 0) :
    ∀ m : ℕ, (hm : m ≤ k) → (hm_pos : 0 < m) →
      (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.val < m), g j / f j) =
        g ⟨m - 1, by omega⟩ / f ⟨0, by omega⟩ := by
  intro m
  induction m with
  | zero => intro _ hm_pos; exact absurd hm_pos (lt_irrefl 0)
  | succ m ih =>
    intro hm _
    rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
    · subst hm0
      have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.val < 1) = {⟨0, hm⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Nat.lt_one_iff]
      rw [hfilt, Finset.prod_singleton]
    · have hfilt : (Finset.univ.filter fun j : Fin k ↦ j.val < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter fun j : Fin k ↦ j.val < m) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hnot : (⟨m, hm⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k ↦ j.val < m) := by
        simp
      rw [hfilt, Finset.prod_insert hnot, ih (Nat.le_of_lt hm) hm_pos]
      have hlt : (m - 1) + 1 < k := by omega
      have hst : g ⟨m - 1, by omega⟩ = f ⟨(m - 1) + 1, hlt⟩ := hstep ⟨m - 1, by omega⟩ hlt
      have hidx : (⟨(m - 1) + 1, hlt⟩ : Fin k) = ⟨m, hm⟩ := by
        ext; dsimp; omega
      have hst' : g ⟨m - 1, by omega⟩ = f ⟨m, hm⟩ := hst.trans (congrArg f hidx)
      rw [← hst']
      have hne1 : g ⟨m - 1, by omega⟩ ≠ 0 := by rw [hst']; exact hne _
      have hne2 : f ⟨0, by omega⟩ ≠ 0 := hne _
      simp only [Nat.add_one_sub_one]
      field_simp [hne1, hne2]

/-- Marginal survival identification under independent right censoring: if failure time `T`
(law `μT`) and censoring time `C` (law `μC`) are independent, `T` is supported on `Set.range t` on
`(-∞, x]`, and every grid point `t j ≤ x` has positive at-risk probability under `censoredTime T C`,
then `trueSurvival` equals `survivalFun μT x`. -/
theorem trueSurvival_censoredObs_eq_survivalFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {T C : Ω → ℝ} {μT μC : Measure ℝ} (hIndep : IndepFun T C P)
    (hT : HasLaw T μT P) (hC : HasLaw C μC P) {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hsupp : μT {u | u ≤ x ∧ u ∉ Set.range t} = 0)
    (hy_pos : ∀ j, 0 < atRiskProb t (censoredTime T C) P j) :
    trueSurvival (atRiskProb t (censoredTime T C) P)
      (eventProb t (censoredTime T C) (eventIndicator T C) P) = survivalFun μT x := by
  let instμT : IsProbabilityMeasure μT := hT.isProbabilityMeasure_iff.mp inferInstance
  let instμC : IsProbabilityMeasure μC := hC.isProbabilityMeasure_iff.mp inferInstance
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [trueSurvival_def, Finset.univ_eq_empty, Finset.prod_empty, survivalFun_eq_measureReal_Ioi]
    have hIc : μT (Set.Iic x) = 0 := by
      convert hsupp using 2
      ext u; simp
    have hcomp : Set.Ioi x = (Set.Iic x)ᶜ := by ext u; simp
    rw [hcomp, probReal_compl_eq_one_sub measurableSet_Iic, measureReal_def, hIc,
      ENNReal.toReal_zero, sub_zero]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hy_prod : ∀ j : Fin k, atRiskProb t (censoredTime T C) P j =
        μT.real (Set.Ici (t j)) * μC.real (Set.Ici (t j)) := fun j ↦ by
      rw [atRiskProb_def, measureReal_le_censoredTime_eq_mul hIndep hT hC]
    have hT_pos : ∀ j : Fin k, 0 < μT.real (Set.Ici (t j)) := fun j ↦
      pos_of_mul_pos_left (hy_prod j ▸ hy_pos j) measureReal_nonneg
    have hC_pos : ∀ j : Fin k, 0 < μC.real (Set.Ici (t j)) := fun j ↦
      pos_of_mul_pos_right (hy_prod j ▸ hy_pos j) measureReal_nonneg
    have hπ_prod : ∀ j : Fin k,
        eventProb t (censoredTime T C) (eventIndicator T C) P j =
          μT.real {t j} * μC.real (Set.Ici (t j)) := fun j ↦ by
      rw [eventProb_def]
      have hpre : {ω | censoredTime T C ω = t j ∧ eventIndicator T C ω = true} =
          T ⁻¹' {t j} ∩ C ⁻¹' Set.Ici (t j) := by
        ext ω
        simp only [mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_Ici, censoredTime_apply, eventIndicator_apply, decide_eq_true_eq]
        constructor
        · rintro ⟨hmin, htc⟩
          rw [min_eq_left htc] at hmin
          exact ⟨hmin, hmin ▸ htc⟩
        · rintro ⟨hTω, htc⟩
          exact ⟨hTω ▸ min_eq_left (hTω ▸ htc), hTω ▸ htc⟩
      rw [hpre, measureReal_def,
        hIndep.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) measurableSet_Ici,
        ← Measure.map_apply_of_aemeasurable hT.aemeasurable (measurableSet_singleton _), hT.map_eq,
        ← Measure.map_apply_of_aemeasurable hC.aemeasurable measurableSet_Ici, hC.map_eq,
        ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hfactor : ∀ j : Fin k,
        1 - eventProb t (censoredTime T C) (eventIndicator T C) P j /
            atRiskProb t (censoredTime T C) P j =
          μT.real (Set.Ioi (t j)) / μT.real (Set.Ici (t j)) := fun j ↦ by
      rw [hπ_prod j, hy_prod j, mul_div_mul_right _ _ (hC_pos j).ne', one_sub_div (hT_pos j).ne']
      congr 1
      have hunion : Set.Ici (t j) = {t j} ∪ Set.Ioi (t j) := by
        ext u
        simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
        exact ⟨fun h ↦ h.eq_or_lt.imp Eq.symm id,
          by rintro (rfl | hlt) <;> [exact le_rfl; exact hlt.le]⟩
      have hdisj : Disjoint ({t j} : Set ℝ) (Set.Ioi (t j)) := by
        rw [Set.disjoint_left]; intro u hu1 hu2
        rw [Set.mem_singleton_iff.mp hu1] at hu2; exact hu2.ne' rfl
      rw [hunion, measureReal_union hdisj measurableSet_Ioi]
      ring
    have hstep : ∀ i : Fin k, ∀ h : i.val + 1 < k,
        μT.real (Set.Ioi (t i)) = μT.real (Set.Ici (t ⟨i.val + 1, h⟩)) := fun i h ↦ by
      have hsub : Set.Ici (t ⟨i.val + 1, h⟩) ⊆ Set.Ioi (t i) := fun u hu ↦
        (hmono (show i < ⟨i.val + 1, h⟩ from Nat.lt_succ_self _)).trans_le hu
      have hdiff_sub : Set.Ioi (t i) \ Set.Ici (t ⟨i.val + 1, h⟩) ⊆
          {u | u ≤ x ∧ u ∉ Set.range t} := fun u ⟨hu1, hu2⟩ ↦ by
        simp only [Set.mem_Ioi, Set.mem_Ici, not_le] at hu1 hu2
        refine ⟨hu2.le.trans (hx _), ?_⟩
        rintro ⟨j, rfl⟩
        rcases le_or_gt j i with hji | hij
        · exact hu1.not_ge (hmono.monotone hji)
        · have hj1 : (⟨i.val + 1, h⟩ : Fin k) ≤ j := hij
          exact hu2.not_ge (hmono.monotone hj1)
      have hzero : μT (Set.Ioi (t i) \ Set.Ici (t ⟨i.val + 1, h⟩)) = 0 :=
        measure_mono_null hdiff_sub hsupp
      rw [← measureReal_sdiff_add_inter (μ := μT) (s := Set.Ioi (t i)) measurableSet_Ici]
      rw [measureReal_def, hzero, ENNReal.toReal_zero, zero_add,
        Set.inter_eq_right.mpr hsub]
    have ht0 : μT.real (Set.Ici (t ⟨0, hk_pos⟩)) = 1 := by
      have hcomp_sub : (Set.Ici (t ⟨0, hk_pos⟩))ᶜ ⊆ {u | u ≤ x ∧ u ∉ Set.range t} := fun u hu ↦ by
        simp only [Set.mem_compl_iff, Set.mem_Ici, not_le] at hu
        refine ⟨hu.le.trans (hx _), ?_⟩
        rintro ⟨j, rfl⟩
        exact hu.not_ge (hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.val)))
      have hzero : μT (Set.Ici (t ⟨0, hk_pos⟩))ᶜ = 0 := measure_mono_null hcomp_sub hsupp
      have h1 := probReal_compl_eq_one_sub (μ := μT)
        (s := Set.Ici (t ⟨0, hk_pos⟩)) measurableSet_Ici
      rw [measureReal_def, hzero, ENNReal.toReal_zero] at h1
      linarith
    have hlast :
        μT.real (Set.Ioi (t ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩)) = survivalFun μT x := by
      rw [survivalFun_eq_measureReal_Ioi]
      have hsub : Set.Ioi x ⊆ Set.Ioi (t ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩) :=
        Set.Ioi_subset_Ioi (hx _)
      have hdiff_sub : Set.Ioi (t ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩) \ Set.Ioi x ⊆
          {u | u ≤ x ∧ u ∉ Set.range t} := fun u ⟨hu1, hu2⟩ ↦ by
        simp only [Set.mem_Ioi, not_lt] at hu1 hu2
        refine ⟨hu2, ?_⟩
        rintro ⟨j, rfl⟩
        have hj_le : j ≤ ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩ :=
          Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt j.isLt)
        exact hu1.not_ge (hmono.monotone hj_le)
      have hzero : μT (Set.Ioi (t ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩) \ Set.Ioi x) = 0 :=
        measure_mono_null hdiff_sub hsupp
      rw [← measureReal_sdiff_add_inter (μ := μT)
          (s := Set.Ioi (t ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩)) measurableSet_Ioi,
        measureReal_def, hzero, ENNReal.toReal_zero, zero_add, Set.inter_eq_right.mpr hsub]
    have htele := prod_div_telescope_eq (fun j ↦ μT.real (Set.Ici (t j)))
      (fun j ↦ μT.real (Set.Ioi (t j))) hstep (fun j ↦ (hT_pos j).ne') k le_rfl hk_pos
    have hfilt_univ : Finset.univ.filter (fun j : Fin k ↦ j.val < k) = Finset.univ := by
      ext j; simp
    rw [hfilt_univ] at htele
    rw [trueSurvival_def]
    simp_rw [hfactor]
    rw [htele, ht0, div_one, hlast]

end DiscreteSurvivalModel

end Papers.arxiv_2406_07994
