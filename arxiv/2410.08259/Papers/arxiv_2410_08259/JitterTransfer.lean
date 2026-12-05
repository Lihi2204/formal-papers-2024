module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lubicz, Maciej Skorski, "Quantifying
   Jitter Transfer for Differential Measurement: Enhancing Security of Oscillator-Based TRNGs",
   arXiv:2410.08259 (v1), https://arxiv.org/abs/2410.08259. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08259.NormalApproxAndTransfer
public import Papers.arxiv_2410_08259.SampledPhaseLaws

/-!
# Stochastic Jitter Transfer on Genuine Two-Oscillator Processes

Bridge between the genuine two-oscillator stochastic phase/bit processes (`SampledPhaseLaws`)
and the normal approximation and jitter transfer theorems (`NormalApproxAndTransfer`) from
Sections 2.3–2.4 and Appendix A.3 of David Lubicz and Maciej Skorski, *Quantifying Jitter Transfer
for Differential Measurement: Enhancing Security of Oscillator-Based TRNGs* (`arXiv:2410.08259v1`):

* **Theorem 2 (`thm:normal_approx`) on genuine processes**:
  `tendstoInDistribution_standardized_sampledPhase_sub` and
  `tendstoInDistribution_standardized_sampledPhase`.
* **Corollary 3 (`cor:transfer`) moment equivalence & bit-sampling convergence**:
  `integral_sampledPhase_eq_transferred`, `variance_sampledPhase_eq_transferred`, and
  `tendsto_sampledBit_transferredBit`.
* **Remark 2 (`transferredPeriodJitter`) & product Wiener witness**:
  `transferredVolatility_periodJitter_of_clockPeriodReal` and
  `exists_jitterTransfer_wiener_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_08259

/-- **Theorem 2 (`thm:normal_approx`, `main.tex:205-215`) on genuine two-oscillator processes**:
as `(σ₀ n)^2 / f₀ n → 0`, the standardized one-cycle sampled-phase increments
`((Φ₁(T_{k+1}) - Φ₁(T_k)) - μ) / v` converge in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_standardized_sampledPhase_sub
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)}
    {W₀ W₁ : (n : ℕ) → ℝ≥0 → Ω n → ℝ}
    (hindepW : ∀ n, IndepFun (fun ω t ↦ W₀ n t ω) (fun ω t ↦ W₁ n t ω) (P n))
    (hW₀ : ∀ n, IsFilteredPreBrownianReal (ℱ n) (W₀ n) (P n))
    (hcont₀ : ∀ n ω, Continuous (W₀ n · ω)) (h0₀ : ∀ n ω, W₀ n 0 ω = 0)
    (hW₁ : ∀ n, IsPreBrownianReal (W₁ n) (P n)) (hcont₁ : ∀ n ω, Continuous (W₁ n · ω))
    {ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℕ → ℝ} (hf₀ : ∀ n, 0 < f₀ n) (hσ₀ : ∀ n, 0 < σ₀ n)
    (hf₁ : ∀ n, 0 < f₁ n) (hσ₁ : ∀ n, 0 < σ₁ n) (hk : ∀ n, ϕ₀ n ≤ k n)
    (hlim : Tendsto (fun n ↦ (σ₀ n) ^ 2 / f₀ n) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦
        (sampledPhase (ϕ₀ n) (f₀ n) (σ₀ n) (ϕ₁ n) (f₁ n) (σ₁ n) (W₀ n) (W₁ n) (k n + 1) ω -
            sampledPhase (ϕ₀ n) (f₀ n) (σ₀ n) (ϕ₁ n) (f₁ n) (σ₁ n) (W₀ n) (W₁ n) (k n) ω -
          phaseIncrementMean (f₀ n) (f₁ n)) /
          phaseIncrementStd (f₀ n) (σ₀ n) (f₁ n) (σ₁ n))
      atTop id P (gaussianReal 0 1) :=
  tendstoInDistribution_standardized_phaseIncrement hf₀ hσ₀ hf₁ hσ₁ hlim fun n ↦
    hasLaw_sampledPhase_sub (hindepW n) (hW₀ n) (hcont₀ n) (h0₀ n) (hW₁ n) (hcont₁ n)
      (hf₀ n) (hσ₀ n) (ϕ₁ n) (f₁ n) (σ₁ n) (hk n)

/-- **Theorem 2 (`thm:normal_approx`, `main.tex:205-215`) uniform Lévy–Prokhorov convergence on
genuine two-oscillator processes**: the standardized one-cycle sampled-phase increment converges
uniformly in `(f₁, σ₁) > 0` (and over all independent oscillator pairs `(W₀, W₁)`, initial phases
`ϕ₀, ϕ₁`, and levels `k ≥ ϕ₀`) as `σ₀ ^ 2 / f₀ → 0`. -/
theorem tendsto_levyProkhorovDist_standardized_sampledPhase_sub_uniform :
    ∀ ε > 0, ∃ δ > 0, ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
      {ℱ : Filtration ℝ≥0 mΩ} {W₀ W₁ : ℝ≥0 → Ω → ℝ},
      IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P →
      IsFilteredPreBrownianReal ℱ W₀ P → (∀ ω, Continuous (W₀ · ω)) → (∀ ω, W₀ 0 ω = 0) →
      IsPreBrownianReal W₁ P → (∀ ω, Continuous (W₁ · ω)) →
      ∀ ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℝ,
        0 < f₀ → 0 < σ₀ → 0 < f₁ → 0 < σ₁ → ϕ₀ ≤ k → σ₀ ^ 2 / f₀ < δ →
          levyProkhorovDist
            (P.map fun ω ↦
              (sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ (k + 1) ω -
                  sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω -
                phaseIncrementMean f₀ f₁) /
                phaseIncrementStd f₀ σ₀ f₁ σ₁)
            (gaussianReal 0 1) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := tendsto_levyProkhorovDist_standardizedPhaseIncrementLaw_uniform ε hε
  refine ⟨δ, hδ, fun {Ω} _ P ℱ W₀ W₁ hindepW hW₀ hcont₀ h0₀ hW₁ hcont₁
      ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k hf₀ hσ₀ hf₁ hσ₁ hk hlt ↦ ?_⟩
  have hsub := hasLaw_sampledPhase_sub hindepW hW₀ hcont₀ h0₀ hW₁ hcont₁ hf₀ hσ₀ ϕ₁ f₁ σ₁ hk
  let g : ℝ → ℝ := fun z ↦ (z - phaseIncrementMean f₀ f₁) / phaseIncrementStd f₀ σ₀ f₁ σ₁
  have hmap : P.map (fun ω ↦
      (sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ (k + 1) ω -
          sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω -
        phaseIncrementMean f₀ f₁) /
        phaseIncrementStd f₀ σ₀ f₁ σ₁) =
      standardizedPhaseIncrementLaw f₀ σ₀ f₁ σ₁ := by
    rw [standardizedPhaseIncrementLaw_def]
    exact ((hasLaw_map (by fun_prop : Measurable g).aemeasurable).fun_comp hsub).map_eq
  rw [hmap]
  exact h f₀ σ₀ f₁ σ₁ hf₀ hσ₀ hf₁ hσ₁ hlt

/-- **Appendix A.3 Normal Approximation (`main.tex:794`) on genuine sampled phase**:
as `(σ₀ n)^2 / ((k n - ϕ₀ n) * f₀ n) → 0`, the standardized sampled phase
`(Φ₁(T_k) - sampledPhaseMean) / sampledPhaseStd` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_standardized_sampledPhase
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)}
    {W₀ W₁ : (n : ℕ) → ℝ≥0 → Ω n → ℝ}
    (hindepW : ∀ n, IndepFun (fun ω t ↦ W₀ n t ω) (fun ω t ↦ W₁ n t ω) (P n))
    (hW₀ : ∀ n, IsFilteredPreBrownianReal (ℱ n) (W₀ n) (P n))
    (hcont₀ : ∀ n ω, Continuous (W₀ n · ω)) (h0₀ : ∀ n ω, W₀ n 0 ω = 0)
    (hW₁ : ∀ n, IsPreBrownianReal (W₁ n) (P n)) (hcont₁ : ∀ n ω, Continuous (W₁ n · ω))
    {ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ k : ℕ → ℝ} (hf₀ : ∀ n, 0 < f₀ n) (hσ₀ : ∀ n, 0 < σ₀ n)
    (hf₁ : ∀ n, 0 < f₁ n) (hσ₁ : ∀ n, 0 < σ₁ n) (hk : ∀ n, ϕ₀ n < k n)
    (hlim : Tendsto (fun n ↦ (σ₀ n) ^ 2 / ((k n - ϕ₀ n) * f₀ n)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦
        (sampledPhase (ϕ₀ n) (f₀ n) (σ₀ n) (ϕ₁ n) (f₁ n) (σ₁ n) (W₀ n) (W₁ n) (k n) ω -
          sampledPhaseMean (ϕ₀ n) (f₀ n) (ϕ₁ n) (f₁ n) (k n)) /
          sampledPhaseStd (ϕ₀ n) (f₀ n) (σ₀ n) (f₁ n) (σ₁ n) (k n))
      atTop id P (gaussianReal 0 1) := by
  have hS : ∀ n, HasLaw
      (sampledPhase (ϕ₀ n) (f₀ n) (σ₀ n) (ϕ₁ n) (f₁ n) (σ₁ n) (W₀ n) (W₁ n) (k n))
      (sampledPhaseLaw (ϕ₀ n) (f₀ n) (σ₀ n) (ϕ₁ n) (f₁ n) (σ₁ n) (k n)) (P n) := fun n ↦
    hasLaw_sampledPhase (hindepW n) (hW₀ n) (hcont₀ n) (h0₀ n) (hW₁ n) (hcont₁ n)
      (hf₀ n) (hσ₀ n) (ϕ₁ n) (f₁ n) (σ₁ n) (hk n)
  refine ⟨fun n ↦ (((hS n).aemeasurable.sub_const _).div_const _), aemeasurable_id, ?_⟩
  have hmap (n : ℕ) : (P n).map (fun ω ↦
        (sampledPhase (ϕ₀ n) (f₀ n) (σ₀ n) (ϕ₁ n) (f₁ n) (σ₁ n) (W₀ n) (W₁ n) (k n) ω -
          sampledPhaseMean (ϕ₀ n) (f₀ n) (ϕ₁ n) (f₁ n) (k n)) /
          sampledPhaseStd (ϕ₀ n) (f₀ n) (σ₀ n) (f₁ n) (σ₁ n) (k n)) =
      standardizedSampledPhaseLaw (ϕ₀ n) (f₀ n) (σ₀ n) (ϕ₁ n) (f₁ n) (σ₁ n) (k n) := by
    let g : ℝ → ℝ := fun x ↦
      (x - sampledPhaseMean (ϕ₀ n) (f₀ n) (ϕ₁ n) (f₁ n) (k n)) /
        sampledPhaseStd (ϕ₀ n) (f₀ n) (σ₀ n) (f₁ n) (σ₁ n) (k n)
    rw [standardizedSampledPhaseLaw_def]
    exact ((hasLaw_map (by fun_prop : Measurable g).aemeasurable).fun_comp (hS n)).map_eq
  rw [show (⟨(gaussianReal 0 1).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨gaussianReal 0 1, inferInstance⟩ from ProbabilityMeasure.toMeasure_injective (by simp),
    show (fun n ↦ (⟨(P n).map (fun ω ↦
        (sampledPhase (ϕ₀ n) (f₀ n) (σ₀ n) (ϕ₁ n) (f₁ n) (σ₁ n) (W₀ n) (W₁ n) (k n) ω -
          sampledPhaseMean (ϕ₀ n) (f₀ n) (ϕ₁ n) (f₁ n) (k n)) /
          sampledPhaseStd (ϕ₀ n) (f₀ n) (σ₀ n) (f₁ n) (σ₁ n) (k n)), inferInstance⟩ :
        ProbabilityMeasure ℝ)) =
      fun n ↦ ⟨standardizedSampledPhaseLaw (ϕ₀ n) (f₀ n) (σ₀ n) (ϕ₁ n) (f₁ n) (σ₁ n) (k n),
        isProbabilityMeasure_standardizedSampledPhaseLaw (hf₀ n) (hσ₀ n) (hk n)
          (ϕ₁ n) (f₁ n) (σ₁ n)⟩ from
      funext fun n ↦ ProbabilityMeasure.toMeasure_injective (hmap n)]
  exact tendsto_standardizedSampledPhaseLaw_gaussianReal hf₀ hσ₀ hf₁ hσ₁ hk hlim

/-- **Corollary 3 & Appendix A.3 Mean Equivalence (`cor:transfer`, `main.tex:785-794`)**:
the genuine sampled phase `Φ₁(T_k)` under `(W₀, W₁)` has the same expectation as the
jitter-free-clock transferred phase with volatility `transferredVolatility f₀ σ₀ f₁ σ₁`. -/
theorem integral_sampledPhase_eq_transferred
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {ℱ : Filtration ℝ≥0 mΩ}
    {W₀ W₁ : ℝ≥0 → Ω → ℝ} {W'₁ : ℝ≥0 → Ω' → ℝ}
    (hindepW : IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P)
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (h0₀ : ∀ ω, W₀ 0 ω = 0) (hW₁ : IsPreBrownianReal W₁ P) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    (hW'₁ : IsPreBrownianReal W'₁ P') (W'₀ : ℝ≥0 → Ω' → ℝ)
    {ϕ₀ f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (ϕ₁ f₁ σ₁ : ℝ) {k : ℝ} (hk : ϕ₀ < k) :
    ∫ ω, sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k ω ∂P =
      ∫ ω, sampledPhase ϕ₀ f₀ 0 ϕ₁ f₁ (transferredVolatility f₀ σ₀ f₁ σ₁) W'₀ W'₁ k ω ∂P' := by
  have hS := hasLaw_sampledPhase hindepW hW₀ hcont₀ h0₀ hW₁ hcont₁ hf₀ hσ₀ ϕ₁ f₁ σ₁ hk
  have hT := hasLaw_sampledPhase_jitterFree hW'₁ W'₀ hf₀ hk.le ϕ₁ f₁
    (transferredVolatility f₀ σ₀ f₁ σ₁)
  rw [hS.integral_eq, hT.integral_eq, ← transferredPhaseLaw_def]
  exact integral_id_sampledPhaseLaw_eq_transferredPhaseLaw hf₀ hσ₀ hk ϕ₁ f₁ σ₁

/-- **Corollary 3 & Appendix A.3 Variance Equivalence (`cor:transfer`, `main.tex:785-794`)**:
the genuine sampled phase `Φ₁(T_k)` under `(W₀, W₁)` has the same variance as the
jitter-free-clock transferred phase with volatility `transferredVolatility f₀ σ₀ f₁ σ₁`. -/
theorem variance_sampledPhase_eq_transferred
    {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {ℱ : Filtration ℝ≥0 mΩ}
    {W₀ W₁ : ℝ≥0 → Ω → ℝ} {W'₁ : ℝ≥0 → Ω' → ℝ}
    (hindepW : IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P)
    (hW₀ : IsFilteredPreBrownianReal ℱ W₀ P) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (h0₀ : ∀ ω, W₀ 0 ω = 0) (hW₁ : IsPreBrownianReal W₁ P) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    (hW'₁ : IsPreBrownianReal W'₁ P') (W'₀ : ℝ≥0 → Ω' → ℝ)
    {ϕ₀ f₀ σ₀ : ℝ} (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (ϕ₁ f₁ σ₁ : ℝ) {k : ℝ} (hk : ϕ₀ < k) :
    variance (sampledPhase ϕ₀ f₀ σ₀ ϕ₁ f₁ σ₁ W₀ W₁ k) P =
      variance (sampledPhase ϕ₀ f₀ 0 ϕ₁ f₁ (transferredVolatility f₀ σ₀ f₁ σ₁) W'₀ W'₁ k) P' := by
  have hS := hasLaw_sampledPhase hindepW hW₀ hcont₀ h0₀ hW₁ hcont₁ hf₀ hσ₀ ϕ₁ f₁ σ₁ hk
  have hT := hasLaw_sampledPhase_jitterFree hW'₁ W'₀ hf₀ hk.le ϕ₁ f₁
    (transferredVolatility f₀ σ₀ f₁ σ₁)
  rw [hS.variance_eq, hT.variance_eq, ← transferredPhaseLaw_def]
  exact variance_id_sampledPhaseLaw_eq_transferredPhaseLaw hf₀ hσ₀ hk ϕ₁ f₁ σ₁

/-- **Corollary 3 Bit-Sampling Transfer (`cor:transfer`, `main.tex:304-313`)**:
for fixed `0 < f₀`, `0 < σ₁`, `ϕ₀ < k`, and `σ₀ n → 0` (`σ₀ n > 0`), the law of the actual
sampled bit `b_n` converges to the law of the jitter-free-clock transferred bit `b'_n` in
Lévy–Prokhorov distance, and `|P(b_n = 1) - P'(b'_n = 1)| → 0`. -/
theorem tendsto_sampledBit_transferredBit
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {W₀ W₁ : (n : ℕ) → ℝ≥0 → Ω n → ℝ}
    (hindepW : ∀ n, IndepFun (fun ω t ↦ W₀ n t ω) (fun ω t ↦ W₁ n t ω) (P n))
    (hW₀ : ∀ n, IsFilteredPreBrownianReal (ℱ n) (W₀ n) (P n))
    (hcont₀ : ∀ n ω, Continuous (W₀ n · ω)) (h0₀ : ∀ n ω, W₀ n 0 ω = 0)
    (hW₁ : ∀ n, IsPreBrownianReal (W₁ n) (P n)) (hcont₁ : ∀ n ω, Continuous (W₁ n · ω))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {W'₁ : ℝ≥0 → Ω' → ℝ}
    (hW'₁ : IsPreBrownianReal W'₁ P') (W'₀ : ℝ≥0 → Ω' → ℝ)
    (α : ℝ) {ϕ₀ f₀ ϕ₁ f₁ σ₁ k : ℝ} (hf₀ : 0 < f₀) (hσ₁ : 0 < σ₁) (hk : ϕ₀ < k)
    {σ₀ : ℕ → ℝ} (hσ₀ : ∀ n, 0 < σ₀ n) (hlim : Tendsto σ₀ atTop (𝓝 0)) :
    let b : (n : ℕ) → Ω n → ℝ := fun n ↦ sampledBit α ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ (W₀ n) (W₁ n) k
    let b' : (n : ℕ) → Ω' → ℝ := fun n ↦
      sampledBit α ϕ₀ f₀ 0 ϕ₁ f₁ (transferredVolatility f₀ (σ₀ n) f₁ σ₁) W'₀ W'₁ k
    Tendsto (fun n ↦ levyProkhorovDist ((P n).map (b n)) (P'.map (b' n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ |(P n).real {ω | b n ω = 1} - P'.real {ω | b' n ω = 1}|) atTop (𝓝 0) := by
  intro b b'
  have hbase := tendsto_sampledPhaseLaw_map_squareWave_and_transferred
    (ϕ₁ := ϕ₁) (f₁ := f₁) α hf₀ hσ₁ hk hσ₀ hlim
  have hb (n : ℕ) : HasLaw (b n)
      ((sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).map (squareWave α)) (P n) :=
    hasLaw_sampledBit (hindepW n) (hW₀ n) (hcont₀ n) (h0₀ n) (hW₁ n) (hcont₁ n)
      α hf₀ (hσ₀ n) ϕ₁ f₁ σ₁ hk
  have hb' (n : ℕ) : HasLaw (b' n)
      ((transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).map (squareWave α)) P' := by
    rw [transferredPhaseLaw_def]
    exact hasLaw_sampledBit_jitterFree hW'₁ W'₀ hf₀ hk.le α ϕ₁ f₁
      (transferredVolatility f₀ (σ₀ n) f₁ σ₁)
  refine ⟨hbase.2.2.2.1.congr fun n ↦ ?_, hbase.2.2.2.2.congr fun n ↦ ?_⟩
  · rw [(hb n).map_eq, (hb' n).map_eq]
  · have hpre : squareWave α ⁻¹' ({1} : Set ℝ) = {x : ℝ | Int.fract x < α} := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, squareWave_def]
      split_ifs with hx <;> simp [hx]
    have hp1 : (sampledPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).real {x | Int.fract x < α} =
        (P n).real {ω | b n ω = 1} := by
      rw [← hpre, Measure.real_def, Measure.real_def,
        ← Measure.map_apply (measurable_squareWave α) (measurableSet_singleton 1),
        ← (hb n).map_eq,
        Measure.map_apply_of_aemeasurable (hb n).aemeasurable (measurableSet_singleton 1)]
      rfl
    have hp2 : (transferredPhaseLaw ϕ₀ f₀ (σ₀ n) ϕ₁ f₁ σ₁ k).real {x | Int.fract x < α} =
        P'.real {ω | b' n ω = 1} := by
      rw [← hpre, Measure.real_def, Measure.real_def,
        ← Measure.map_apply (measurable_squareWave α) (measurableSet_singleton 1),
        ← (hb' n).map_eq,
        Measure.map_apply_of_aemeasurable (hb' n).aemeasurable (measurableSet_singleton 1)]
      rfl
    rw [hp1, hp2]

/-- **Remark 2 (`main.tex:315-327`) in terms of `clockPeriodReal` variances**:
expressing the phase-noise volatilities `σ₀, σ₁` via the period-jitter standard deviations
`√(Var[T^{(i)}_{k_i+1} - T^{(i)}_{k_i}]) = σ_i / √(f_i ^ 3)` yields
`transferredVolatility f₀ σ₀ f₁ σ₁ = transferredPeriodJitter f₀ σ₀_per f₁ σ₁_per * √(f₁ ^ 3)`. -/
theorem transferredVolatility_periodJitter_of_clockPeriodReal
    {Ω₀ Ω₁ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {mΩ₁ : MeasurableSpace Ω₁}
    {P₀ : Measure Ω₀} {P₁ : Measure Ω₁}
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {ℱ₁ : Filtration ℝ≥0 mΩ₁}
    {W₀ : ℝ≥0 → Ω₀ → ℝ} {W₁ : ℝ≥0 → Ω₁ → ℝ}
    (hW₀ : IsFilteredPreBrownianReal ℱ₀ W₀ P₀) (hcont₀ : ∀ ω, Continuous (W₀ · ω))
    (h0₀ : ∀ ω, W₀ 0 ω = 0)
    (hW₁ : IsFilteredPreBrownianReal ℱ₁ W₁ P₁) (hcont₁ : ∀ ω, Continuous (W₁ · ω))
    (h0₁ : ∀ ω, W₁ 0 ω = 0)
    {ϕ₀ f₀ σ₀ k₀ ϕ₁ f₁ σ₁ k₁ : ℝ}
    (hf₀ : 0 < f₀) (hσ₀ : 0 < σ₀) (hk₀ : ϕ₀ ≤ k₀)
    (hf₁ : 0 < f₁) (hσ₁ : 0 < σ₁) (hk₁ : ϕ₁ ≤ k₁) :
    transferredVolatility f₀ σ₀ f₁ σ₁ =
      transferredPeriodJitter f₀
        (√(variance (clockPeriodReal ϕ₀ f₀ σ₀ W₀ k₀) P₀))
        f₁
        (√(variance (clockPeriodReal ϕ₁ f₁ σ₁ W₁ k₁) P₁)) * √(f₁ ^ 3) := by
  rw [variance_clockPeriodReal hW₀ hcont₀ h0₀ hf₀ hσ₀ hk₀,
    variance_clockPeriodReal hW₁ hcont₁ h0₁ hf₁ hσ₁ hk₁]
  have hs0 : √(σ₀ ^ 2 / f₀ ^ 3) * √(f₀ ^ 3) = σ₀ := by
    rw [Real.sqrt_div (sq_nonneg σ₀), Real.sqrt_sq hσ₀.le,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (pow_pos hf₀ 3)).ne']
  have hs1 : √(σ₁ ^ 2 / f₁ ^ 3) * √(f₁ ^ 3) = σ₁ := by
    rw [Real.sqrt_div (sq_nonneg σ₁), Real.sqrt_sq hσ₁.le,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (pow_pos hf₁ 3)).ne']
  calc transferredVolatility f₀ σ₀ f₁ σ₁
      = transferredVolatility f₀ (√(σ₀ ^ 2 / f₀ ^ 3) * √(f₀ ^ 3))
          f₁ (√(σ₁ ^ 2 / f₁ ^ 3) * √(f₁ ^ 3)) := by rw [hs0, hs1]
    _ = transferredPeriodJitter f₀ (√(σ₀ ^ 2 / f₀ ^ 3)) f₁ (√(σ₁ ^ 2 / f₁ ^ 3)) * √(f₁ ^ 3) :=
      transferredVolatility_periodJitter hf₀ hf₁ _ _

private lemma isPreBrownianReal_comp_measurePreserving {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω → Ω'} (hmp : MeasurePreserving f P P') {B : ℝ≥0 → Ω' → ℝ}
    (hB : IsPreBrownianReal B P') :
    IsPreBrownianReal (fun t ω ↦ B t (f ω)) P :=
  ⟨fun I ↦ (hB.hasLaw I).comp ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩⟩

/-- **Concrete two-oscillator product Wiener witness for Corollary 3** on
`levyCiesielskiStdMeasure.prod levyCiesielskiStdMeasure`, verifying
`hasLaw_sampledPhase_jitterFree`, `hasLaw_sampledBit_jitterFree`,
`integral_sampledPhase_eq_transferred`, and `variance_sampledPhase_eq_transferred` at the Figure 1
parameters (`main.tex:115`). -/
theorem exists_jitterTransfer_wiener_witness :
    let P₂ := levyCiesielskiStdMeasure.prod levyCiesielskiStdMeasure
    let W₀ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun t ω ↦ gluedWienerProcess t ω.1
    let W₁ : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun t ω ↦ gluedWienerProcess t ω.2
    let σ' := transferredVolatility 5 (1 / 50) 7 (1 / 50)
    Nontrivial ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ∧
      HasLaw (sampledPhase 0 5 0 0 7 σ' W₀ W₁ 1)
        (transferredPhaseLaw 0 5 (1 / 50) 0 7 (1 / 50) 1) P₂ ∧
      HasLaw (sampledBit (1 / 2) 0 5 0 0 7 σ' W₀ W₁ 1)
        ((transferredPhaseLaw 0 5 (1 / 50) 0 7 (1 / 50) 1).map (squareWave (1 / 2))) P₂ ∧
      (∫ ω, sampledPhase 0 5 (1 / 50) 0 7 (1 / 50) W₀ W₁ 1 ω ∂P₂) =
        ∫ ω, sampledPhase 0 5 0 0 7 σ' W₀ W₁ 1 ω ∂P₂ ∧
      variance (sampledPhase 0 5 (1 / 50) 0 7 (1 / 50) W₀ W₁ 1) P₂ =
        variance (sampledPhase 0 5 0 0 7 σ' W₀ W₁ 1) P₂ := by
  intro P₂ W₀ W₁ σ'
  have := isProbabilityMeasure_levyCiesielskiStdMeasure
  have hpi_meas : Measurable (fun (ω : ℕ → C(unitInterval, ℝ)) t ↦ gluedWienerProcess t ω) :=
    measurable_pi_iff.mpr fun t ↦ measurable_gluedWienerProcess t
  have hindepW : IndepFun (fun ω t ↦ W₀ t ω) (fun ω t ↦ W₁ t ω) P₂ :=
    indepFun_prod hpi_meas hpi_meas
  have hW₀_pre : IsPreBrownianReal W₀ P₂ :=
    isPreBrownianReal_comp_measurePreserving measurePreserving_fst
      isPreBrownianReal_gluedWienerProcess_levyCiesielski
  have hW₁_pre : IsPreBrownianReal W₁ P₂ :=
    isPreBrownianReal_comp_measurePreserving measurePreserving_snd
      isPreBrownianReal_gluedWienerProcess_levyCiesielski
  have hW₀_smeas : ∀ t, StronglyMeasurable (W₀ t) :=
    fun t ↦ ((measurable_gluedWienerProcess t).comp measurable_fst).stronglyMeasurable
  have hW₀_filt := hW₀_pre.isFilteredPreBrownianReal_natural hW₀_smeas
  have hcont₀ : ∀ ω, Continuous (W₀ · ω) := fun ω ↦ continuous_gluedWienerProcess ω.1
  have hcont₁ : ∀ ω, Continuous (W₁ · ω) := fun ω ↦ continuous_gluedWienerProcess ω.2
  have h0₀ : ∀ ω, W₀ 0 ω = 0 := fun ω ↦ gluedWienerProcess_zero ω.1
  have hf₀ : (0 : ℝ) < 5 := by norm_num
  have hσ₀ : (0 : ℝ) < 1 / 50 := by norm_num
  have hk : (0 : ℝ) < 1 := by norm_num
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [transferredPhaseLaw_def]
    exact hasLaw_sampledPhase_jitterFree hW₁_pre W₀ hf₀ hk.le 0 7 σ'
  · rw [transferredPhaseLaw_def]
    exact hasLaw_sampledBit_jitterFree hW₁_pre W₀ hf₀ hk.le (1 / 2) 0 7 σ'
  · exact integral_sampledPhase_eq_transferred hindepW hW₀_filt hcont₀ h0₀ hW₁_pre hcont₁
      hW₁_pre W₀ hf₀ hσ₀ 0 7 (1 / 50) hk
  · exact variance_sampledPhase_eq_transferred hindepW hW₀_filt hcont₀ h0₀ hW₁_pre hcont₁
      hW₁_pre W₀ hf₀ hσ₀ 0 7 (1 / 50) hk

end Papers.arxiv_2410_08259

end
