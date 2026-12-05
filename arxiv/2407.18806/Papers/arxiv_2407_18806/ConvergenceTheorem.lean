module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alix Jeannerot, Malcolm Egan, and Jean-Marie Gorce, "Exploiting Device Heterogeneity in Grant-Free
Random Access: A Data-Driven Approach", arXiv:2407.18806 (v1), https://arxiv.org/abs/2407.18806v1
(IEEE Transactions on Vehicular Technology, 2024, DOI: 10.1109/TVT.2024.3396825). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2407_18806/README.md. -/

public import Papers.arxiv_2407_18806.Convergence

import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.Filtration

/-!
# Theorem 1: Almost Sure Convergence of Importance-Weighted SGA

This file formalizes the probabilistic convergence guarantees of Theorem 1
(`\label{thrm:convergence}`, Section IV.C, lines 374–386) of Alix Jeannerot, Malcolm Egan, and
Jean-Marie Gorce, *"Exploiting Device Heterogeneity in Grant-Free Random Access: A Data-Driven
Approach"* (`arXiv:2407.18806v1`), together with the error-free Algorithm 2 corollary, an i.i.d.
`ProbabilityTheory.iIndepFun` specialization matching Section II assumption (ii), and a concrete
infinite-horizon instantiation proving full almost-sure pointwise convergence on Example 1.

## Main declarations

* `Papers.arxiv_2407_18806.sgaWeightedProcessDist_ae_infDist_stationarySet`,
  `Papers.arxiv_2407_18806.sgaWeightedProcess_ae_infDist_stationarySet`: Unconditional almost-sure
  convergence $\lim_{t \to \infty} \mathrm{dist}(\mathbf{A}^t(\omega), \mathcal{S}) = 0$ of
  Algorithm 3 iterates under Robbins–Monro step sizes and finite importance weights (no auxiliary
  critical-value assumptions).
* `Papers.arxiv_2407_18806.sgaWeightedProcessDist_ae_exists_subseq_tendsto_stationarySet`,
  `Papers.arxiv_2407_18806.sgaWeightedProcess_ae_exists_subseq_tendsto_stationarySet`:
  Almost-sure subsequential convergence of Algorithm 3 iterates to $\mathcal{S}$.
* `Papers.arxiv_2407_18806.sgaWeightedProcessDist_ae_tendsto_stationary_of_finite`,
  `Papers.arxiv_2407_18806.sgaWeightedProcess_ae_tendsto_stationary_of_finite`: Almost-sure
  pointwise convergence $\exists \mathbf{A}^* \in \mathcal{S},\; \mathbf{A}^t(\omega) \to
  \mathbf{A}^*$ whenever the stationary set $\mathcal{S}$ is finite.
* `Papers.arxiv_2407_18806.sgaUnweightedProcess`,
  `Papers.arxiv_2407_18806.sgaUnweightedProcess_ae_infDist_stationarySet`: Error-free Algorithm 2
  convergence corollary when user detection is exact ($\hat{\mathbf{p}} = \mathbf{p}$).
* `Papers.arxiv_2407_18806.sgaWeightedProcess_ae_infDist_stationarySet_of_iIndepFun`,
  `Papers.arxiv_2407_18806.sgaWeightedProcess_ae_tendsto_stationary_of_finite_of_iIndepFun`:
  Direct i.i.d. `ProbabilityTheory.iIndepFun` specializations of Theorem 1.
* `Papers.arxiv_2407_18806.exists_sgaWeightedProcess_ae_tendsto_stationarySet_witness`:
  Concrete intended-domain instantiation verifying that all hypotheses of Theorem 1 are jointly
  inhabited on an infinite i.i.d. Bernoulli sequence for the 3-device, 2-slot network of Example 1,
  yielding full almost-sure pointwise convergence to a stationary allocation $\mathbf{A}^* \in
  \mathcal{S}(\mathbf{p})$.

## Source correspondence

* Section IV.C, Theorem 1 (`\label{thrm:convergence}`, lines 374–386) and Appendix A
  (`\label{app:proof}`, lines 519–553):
  `Papers.arxiv_2407_18806.sgaWeightedProcessDist_ae_infDist_stationarySet`,
  `Papers.arxiv_2407_18806.sgaWeightedProcess_ae_infDist_stationarySet`,
  `Papers.arxiv_2407_18806.sgaWeightedProcessDist_ae_exists_subseq_tendsto_stationarySet`,
  `Papers.arxiv_2407_18806.sgaWeightedProcess_ae_exists_subseq_tendsto_stationarySet`,
  `Papers.arxiv_2407_18806.sgaWeightedProcessDist_ae_tendsto_stationary_of_finite`,
  `Papers.arxiv_2407_18806.sgaWeightedProcess_ae_tendsto_stationary_of_finite`,
  `Papers.arxiv_2407_18806.sgaWeightedProcess_ae_infDist_stationarySet_of_iIndepFun`,
  `Papers.arxiv_2407_18806.sgaWeightedProcess_ae_tendsto_stationary_of_finite_of_iIndepFun`.
* Section III.B, Algorithm 2 (`\label{alg:SGA_no_bias}`, lines 281–290):
  `Papers.arxiv_2407_18806.sgaUnweightedProcess`,
  `Papers.arxiv_2407_18806.sgaUnweightedProcess_ae_infDist_stationarySet`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators Gradient InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2407_18806

/-! ### Theorem 1: Almost sure convergence of Algorithm 3 -/

/-- **Theorem 1 (Unconditional almost-sure convergence to the stationary set)**: under positive
Robbins–Monro step sizes ($\gamma^t > 0$,
$\sum_t \gamma^t = \infty$, $\sum_t (\gamma^t)^2 < \infty$) and finite importance weights
($w(\mathbf{x}) < \infty$ for all $\mathbf{x} \in \{0, 1\}^N$), the Algorithm 3 iterates satisfy
$\lim_{t \to \infty} \mathrm{dist}(\mathbf{A}^t(\omega), \mathcal{S}(P)) = 0$ $\mu$-almost surely.
-/
theorem sgaWeightedProcessDist_ae_infDist_stationarySet
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N K : ℕ} (hK : 0 < K)
    {P P_hat : ActivityProfile N → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    (hw : IsFiniteImportanceWeightDist P P_hat)
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {A₀ : Ω → AllocMatrix N K} (hA₀_meas : StronglyMeasurable[ℱ 0] A₀)
    (hA₀_mem : ∀ ω, A₀ ω ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_pos : ∀ t, 0 < γ t)
    (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {X_hat : ℕ → Ω → ActivityProfile N} (hX_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (X_hat t))
    (hX_cond : ∀ t : ℕ, ∀ x : ActivityProfile N,
      μ[(X_hat t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ] fun _ ↦ P_hat x) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun t ↦ Metric.infDist
        (sgaWeightedProcessDist hK P P_hat A₀ γ X_hat t ω)
        (stationaryAllocSetDist (K := K) P)) atTop (𝓝 0) := by
  filter_upwards [ae_exists_tendsto_weightedNoiseSum_of_weightedProcess (P := P) hK hP_hat
      hA₀_meas hA₀_mem hγ_rm hX_meas hX_cond] with ω ⟨⟨s, hs⟩, _⟩
  exact tendsto_infDist_stationaryAllocSetDist_of_tendsto_weightedNoiseSum hK hw
    (hA₀_mem ω) hγ_pos hγ_rm.not_summable hγ_rm.tendsto_zero (fun n ↦ X_hat n ω) hs

/-- **Theorem 1 (Subsequential almost-sure convergence)**:
under positive Robbins–Monro step sizes and finite importance weights, the iterates
$\{\mathbf{A}^t(\omega)\}$ of Algorithm 3 admit $\mu$-almost
surely a convergent subsequence whose limit belongs to the stationary set $\mathcal{S}(P)$. -/
theorem sgaWeightedProcessDist_ae_exists_subseq_tendsto_stationarySet
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N K : ℕ} (hK : 0 < K)
    {P P_hat : ActivityProfile N → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    (hw : IsFiniteImportanceWeightDist P P_hat)
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {A₀ : Ω → AllocMatrix N K} (hA₀_meas : StronglyMeasurable[ℱ 0] A₀)
    (hA₀_mem : ∀ ω, A₀ ω ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_pos : ∀ t, 0 < γ t)
    (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {X_hat : ℕ → Ω → ActivityProfile N} (hX_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (X_hat t))
    (hX_cond : ∀ t : ℕ, ∀ x : ActivityProfile N,
      μ[(X_hat t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ] fun _ ↦ P_hat x) :
    ∀ᵐ ω ∂μ,
      ∃ (φ : ℕ → ℕ) (A_star : AllocMatrix N K), StrictMono φ ∧
        A_star ∈ stationaryAllocSetDist (K := K) P ∧
        Tendsto (fun m ↦ sgaWeightedProcessDist hK P P_hat A₀ γ X_hat (φ m) ω)
          atTop (𝓝 A_star) := by
  filter_upwards [ae_exists_tendsto_weightedNoiseSum_of_weightedProcess (P := P) hK hP_hat
      hA₀_meas hA₀_mem hγ_rm hX_meas hX_cond] with ω ⟨⟨s, hs⟩, _⟩
  exact exists_subseq_tendsto_stationaryAllocSetDist_of_tendsto_weightedNoiseSum hK hw
    (hA₀_mem ω) hγ_pos hγ_rm.not_summable hγ_rm.tendsto_zero (fun n ↦ X_hat n ω) hs

/-- **Theorem 1 (Almost-sure pointwise convergence when $\mathcal{S}(P)$ is finite)**: when the
stationary set $\mathcal{S}(P)$ is finite, the Algorithm 3
iterates converge $\mu$-almost surely to a single stationary allocation $\mathbf{A}^*(\omega) \in
\mathcal{S}(P)$ as $t \to \infty$. -/
theorem sgaWeightedProcessDist_ae_tendsto_stationary_of_finite
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N K : ℕ} (hK : 0 < K)
    {P P_hat : ActivityProfile N → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    (hw : IsFiniteImportanceWeightDist P P_hat)
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {A₀ : Ω → AllocMatrix N K} (hA₀_meas : StronglyMeasurable[ℱ 0] A₀)
    (hA₀_mem : ∀ ω, A₀ ω ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_pos : ∀ t, 0 < γ t)
    (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {X_hat : ℕ → Ω → ActivityProfile N} (hX_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (X_hat t))
    (hX_cond : ∀ t : ℕ, ∀ x : ActivityProfile N,
      μ[(X_hat t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ] fun _ ↦ P_hat x)
    (hS_fin : (stationaryAllocSetDist (K := K) P).Finite) :
    ∀ᵐ ω ∂μ,
      ∃ A_star ∈ stationaryAllocSetDist (K := K) P,
        Tendsto (fun t ↦ sgaWeightedProcessDist hK P P_hat A₀ γ X_hat t ω)
          atTop (𝓝 A_star) := by
  have hS_ne : (stationaryAllocSetDist (K := K) P).Nonempty :=
    (stationaryAllocSetDist_nonempty_and_isClosed hK P).1
  filter_upwards [sgaWeightedProcessDist_ae_infDist_stationarySet hK hP_hat hw
      hA₀_meas hA₀_mem hγ_pos hγ_rm hX_meas hX_cond] with ω hdist
  exact exists_mem_tendsto_of_finite_of_tendsto_infDist_of_step_zero hS_ne hS_fin hdist
    (tendsto_step_dist_zero_of_sgaWeightedIterDist hK P P_hat (hA₀_mem ω)
      hγ_rm.tendsto_zero (fun n ↦ X_hat n ω))

/-! ### Independent Bernoulli specializations of Theorem 1 -/

/-- **Theorem 1 under independent Bernoulli activity**:
unconditional almost-sure distance convergence $\mathrm{dist}(\mathbf{A}^t(\omega),
\mathcal{S}(\mathbf{p})) \to 0$. -/
theorem sgaWeightedProcess_ae_infDist_stationarySet
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N K : ℕ} (hK : 0 < K)
    {p p_hat : Fin N → ℝ} (hp_hat : IsValidActivityProb p_hat)
    (hw : IsFiniteImportanceWeight p p_hat)
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {A₀ : Ω → AllocMatrix N K} (hA₀_meas : StronglyMeasurable[ℱ 0] A₀)
    (hA₀_mem : ∀ ω, A₀ ω ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_pos : ∀ t, 0 < γ t)
    (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {X_hat : ℕ → Ω → ActivityProfile N} (hX_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (X_hat t))
    (hX_cond : ∀ t : ℕ, ∀ x : ActivityProfile N,
      μ[(X_hat t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ]
        fun _ ↦ bernoulliJointDist p_hat x) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun t ↦ Metric.infDist
        (sgaWeightedProcess hK p p_hat A₀ γ X_hat t ω)
        (stationaryAllocSet (K := K) p)) atTop (𝓝 0) :=
  sgaWeightedProcessDist_ae_infDist_stationarySet hK
    (isProbDist_bernoulliJointDist hp_hat) hw hA₀_meas hA₀_mem hγ_pos hγ_rm hX_meas hX_cond

/-- **Theorem 1 under independent Bernoulli activity**:
subsequential almost-sure convergence of Algorithm 3 to $\mathcal{S}(\mathbf{p})$. -/
theorem sgaWeightedProcess_ae_exists_subseq_tendsto_stationarySet
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N K : ℕ} (hK : 0 < K)
    {p p_hat : Fin N → ℝ} (hp_hat : IsValidActivityProb p_hat)
    (hw : IsFiniteImportanceWeight p p_hat)
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {A₀ : Ω → AllocMatrix N K} (hA₀_meas : StronglyMeasurable[ℱ 0] A₀)
    (hA₀_mem : ∀ ω, A₀ ω ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_pos : ∀ t, 0 < γ t)
    (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {X_hat : ℕ → Ω → ActivityProfile N} (hX_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (X_hat t))
    (hX_cond : ∀ t : ℕ, ∀ x : ActivityProfile N,
      μ[(X_hat t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ]
        fun _ ↦ bernoulliJointDist p_hat x) :
    ∀ᵐ ω ∂μ,
      ∃ (φ : ℕ → ℕ) (A_star : AllocMatrix N K), StrictMono φ ∧
        A_star ∈ stationaryAllocSet (K := K) p ∧
        Tendsto (fun m ↦ sgaWeightedProcess hK p p_hat A₀ γ X_hat (φ m) ω)
          atTop (𝓝 A_star) :=
  sgaWeightedProcessDist_ae_exists_subseq_tendsto_stationarySet hK
    (isProbDist_bernoulliJointDist hp_hat) hw hA₀_meas hA₀_mem hγ_pos hγ_rm hX_meas hX_cond

/-- **Theorem 1 under independent Bernoulli activity**:
almost-sure pointwise convergence $\exists \mathbf{A}^* \in \mathcal{S}(\mathbf{p}),\;
\mathbf{A}^t(\omega) \to \mathbf{A}^*$ whenever $\mathcal{S}(\mathbf{p})$ is finite. -/
theorem sgaWeightedProcess_ae_tendsto_stationary_of_finite
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N K : ℕ} (hK : 0 < K)
    {p p_hat : Fin N → ℝ} (hp_hat : IsValidActivityProb p_hat)
    (hw : IsFiniteImportanceWeight p p_hat)
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {A₀ : Ω → AllocMatrix N K} (hA₀_meas : StronglyMeasurable[ℱ 0] A₀)
    (hA₀_mem : ∀ ω, A₀ ω ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_pos : ∀ t, 0 < γ t)
    (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {X_hat : ℕ → Ω → ActivityProfile N} (hX_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (X_hat t))
    (hX_cond : ∀ t : ℕ, ∀ x : ActivityProfile N,
      μ[(X_hat t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ]
        fun _ ↦ bernoulliJointDist p_hat x)
    (hS_fin : (stationaryAllocSet (K := K) p).Finite) :
    ∀ᵐ ω ∂μ,
      ∃ A_star ∈ stationaryAllocSet (K := K) p,
        Tendsto (fun t ↦ sgaWeightedProcess hK p p_hat A₀ γ X_hat t ω)
          atTop (𝓝 A_star) :=
  sgaWeightedProcessDist_ae_tendsto_stationary_of_finite hK
    (isProbDist_bernoulliJointDist hp_hat) hw hA₀_meas hA₀_mem hγ_pos hγ_rm hX_meas hX_cond hS_fin

/-! ### Error-free Algorithm 2 convergence corollary -/

/-- Stochastic iterate process $\{\mathbf{A}^t(\omega)\}$ of error-free Algorithm 2 on a
probability space. -/
noncomputable def sgaUnweightedProcess {Ω : Type*} {N K : ℕ} (hK : 0 < K)
    (A₀ : Ω → AllocMatrix N K) (γ : ℕ → ℝ) (X : ℕ → Ω → ActivityProfile N)
    (t : ℕ) (ω : Ω) : AllocMatrix N K :=
  sgaUnweightedIter hK (A₀ ω) γ (fun n ↦ X n ω) t

/-- **Algorithm 2 convergence corollary**: under error-free user
detection ($\hat{\mathbf{X}}^t = \mathbf{X}^t$ with law $\mathrm{Ber}(\mathbf{p})$) and positive
Robbins–Monro step sizes, the unweighted Algorithm 2 iterates satisfy
$\lim_{t \to \infty} \mathrm{dist}(\mathbf{A}^t(\omega), \mathcal{S}(\mathbf{p})) = 0$
$\mu$-almost surely. -/
theorem sgaUnweightedProcess_ae_infDist_stationarySet
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N K : ℕ} (hK : 0 < K)
    {p : Fin N → ℝ} (hp : IsValidActivityProb p)
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {A₀ : Ω → AllocMatrix N K} (hA₀_meas : StronglyMeasurable[ℱ 0] A₀)
    (hA₀_mem : ∀ ω, A₀ ω ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_pos : ∀ t, 0 < γ t)
    (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {X : ℕ → Ω → ActivityProfile N} (hX_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (X t))
    (hX_cond : ∀ t : ℕ, ∀ x : ActivityProfile N,
      μ[(X t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ]
        fun _ ↦ bernoulliJointDist p x) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun t ↦ Metric.infDist
        (sgaUnweightedProcess hK A₀ γ X t ω)
        (stationaryAllocSet (K := K) p)) atTop (𝓝 0) := by
  have hae_supp : ∀ᵐ ω ∂μ, ∀ t : ℕ, bernoulliJointDist p (X t ω) ≠ 0 := by
    rw [ae_all_iff]
    intro t
    have hzero_x : ∀ x : ActivityProfile N, bernoulliJointDist p x = 0 →
        ∀ᵐ ω ∂μ, X t ω ≠ x := by
      intro x hx
      have hset : MeasurableSet (X t ⁻¹' {x}) :=
        (hX_meas t).measurable.mono (ℱ.le (t + 1)) le_rfl (measurableSet_singleton x)
      have hint_eq : ∫ ω, (X t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = 0 := by
        calc
          ∫ ω, (X t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ
            = ∫ ω, μ[(X t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] ω ∂μ :=
              (MeasureTheory.integral_condExp (ℱ.le t)).symm
          _ = ∫ _, bernoulliJointDist p x ∂μ := MeasureTheory.integral_congr_ae (hX_cond t x)
          _ = 0 := by rw [hx]; simp
      rw [MeasureTheory.integral_indicator_const 1 hset, smul_eq_mul, mul_one,
        MeasureTheory.Measure.real] at hint_eq
      have hmeas0 : μ (X t ⁻¹' {x}) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hint_eq |>.resolve_right (measure_ne_top μ _)
      rw [ae_iff]
      convert hmeas0 using 2
      ext ω
      simp
    have hall : ∀ᵐ ω ∂μ, ∀ x : ActivityProfile N, bernoulliJointDist p x = 0 → X t ω ≠ x :=
      ae_all_iff.mpr fun x ↦ by
        by_cases hx : bernoulliJointDist p x = 0
        · filter_upwards [hzero_x x hx] with ω hω _ using hω
        · exact Eventually.of_forall fun _ h ↦ (hx h).elim
    filter_upwards [hall] with ω hω hzero
    exact hω (X t ω) hzero rfl
  have hmain := sgaWeightedProcess_ae_infDist_stationarySet hK hp
    (fun _ h ↦ h) hA₀_meas hA₀_mem hγ_pos hγ_rm hX_meas hX_cond
  filter_upwards [hae_supp, hmain] with ω hsupp hconv
  have heq : ∀ t : ℕ,
      sgaUnweightedProcess hK A₀ γ X t ω = sgaWeightedProcess hK p p A₀ γ X t ω := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change sgaUnweightedStep hK (sgaUnweightedProcess hK A₀ γ X t ω) (γ t) (X t ω) =
        sgaWeightedStep hK p p (sgaWeightedProcess hK p p A₀ γ X t ω) (γ t) (X t ω)
      rw [ih, sgaUnweightedStep_def, sgaWeightedStep_def, sgaWeightedStepDist_def,
        weightedGradEstDist_def, importanceWeightDist_self _ _ (hsupp t), one_smul]
  simpa only [heq] using hconv

/-! ### Direct i.i.d. `iIndepFun` specialization matching Section II assumption (ii) -/

private lemma condExp_indicator_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {P_hat : ActivityProfile N → ℝ} {X_hat : ℕ → Ω → ActivityProfile N}
    (hX_meas : ∀ t, Measurable (X_hat t))
    (hX_indep : ProbabilityTheory.iIndepFun X_hat μ)
    (hX_law : ∀ t x, μ.real (X_hat t ⁻¹' {x}) = P_hat x) :
    let ℱ : MeasureTheory.Filtration ℕ mΩ :=
      { seq := fun t ↦ ⨆ k : ℕ, ⨆ (_ : k < t), MeasurableSpace.comap (X_hat k) inferInstance
        mono' := fun _ _ hij ↦
          iSup_mono fun _ ↦ iSup_le fun hki ↦ le_iSup_of_le (lt_of_lt_of_le hki hij) le_rfl
        le' := fun _ ↦
          iSup_le fun k ↦ iSup_le fun _ ↦ (hX_meas k).comap_le }
    (∀ t, StronglyMeasurable[ℱ (t + 1)] (X_hat t)) ∧
    ∀ t x, μ[(X_hat t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ] fun _ ↦ P_hat x := by
  intro ℱ
  refine ⟨fun t ↦ ?_, fun t x ↦ ?_⟩
  · have hle : MeasurableSpace.comap (X_hat t) inferInstance ≤ ℱ (t + 1) :=
      le_iSup_of_le t (le_iSup_of_le (Nat.lt_succ_self t) le_rfl)
    exact (Measurable.mono (comap_measurable (X_hat t)) hle le_rfl).stronglyMeasurable
  · let f : Ω → ℝ := (X_hat t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ))
    have hf_meas : Measurable[MeasurableSpace.comap (X_hat t) inferInstance] f :=
      measurable_const.indicator ⟨{x}, measurableSet_singleton x, rfl⟩
    have hindep :
        ProbabilityTheory.Indep (MeasurableSpace.comap (X_hat t) inferInstance) (ℱ t) μ := by
      suffices ProbabilityTheory.Indep
          (⨆ k ∈ ({t} : Set ℕ), MeasurableSpace.comap (X_hat k) inferInstance)
          (⨆ k ∈ {k : ℕ | k < t}, MeasurableSpace.comap (X_hat k) inferInstance) μ by
        simpa [ℱ, _root_.iSup_singleton] using this
      exact ProbabilityTheory.indep_iSup_of_disjoint
        (fun k ↦ (hX_meas k).comap_le) hX_indep (by simp)
    have hce := MeasureTheory.condExp_indep_eq
      (hX_meas t).comap_le (ℱ.le t) hf_meas.stronglyMeasurable hindep
    have hint : ∫ ω, f ω ∂μ = P_hat x := by
      have hset : MeasurableSet (X_hat t ⁻¹' {x}) := (hX_meas t) (measurableSet_singleton x)
      dsimp only [f]
      rw [MeasureTheory.integral_indicator_const 1 hset, smul_eq_mul, mul_one, hX_law t x]
    filter_upwards [hce] with ω hω
    rw [hω, hint]

/-- **Theorem 1 under i.i.d. Bernoulli observed profiles**:
for any deterministic initial allocation $\mathbf{A}_0 \in \mathcal{H}$ and any independent
sequence of observed activity profiles $\hat{\mathbf{X}}^t \sim \mathrm{Ber}(\hat{\mathbf{p}})$,
Algorithm 3 satisfies $\lim_{t \to \infty} \mathrm{dist}(\mathbf{A}^t(\omega),
\mathcal{S}(\mathbf{p})) = 0$ $\mu$-almost surely. -/
theorem sgaWeightedProcess_ae_infDist_stationarySet_of_iIndepFun
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N K : ℕ} (hK : 0 < K)
    {p p_hat : Fin N → ℝ} (hp_hat : IsValidActivityProb p_hat)
    (hw : IsFiniteImportanceWeight p p_hat)
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {A₀ : AllocMatrix N K} (hA₀ : A₀ ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_pos : ∀ t, 0 < γ t)
    (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {X_hat : ℕ → Ω → ActivityProfile N}
    (hX_meas : ∀ t, Measurable (X_hat t))
    (hX_indep : ProbabilityTheory.iIndepFun X_hat μ)
    (hX_law : ∀ t x, μ.real (X_hat t ⁻¹' {x}) = bernoulliJointDist p_hat x) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun t ↦ Metric.infDist
        (sgaWeightedProcess hK p p_hat (fun _ ↦ A₀) γ X_hat t ω)
        (stationaryAllocSet (K := K) p)) atTop (𝓝 0) := by
  obtain ⟨hmeas_filt, hcond⟩ := condExp_indicator_of_iIndepFun hX_meas hX_indep hX_law
  exact sgaWeightedProcess_ae_infDist_stationarySet hK hp_hat hw
    stronglyMeasurable_const (fun _ ↦ hA₀) hγ_pos hγ_rm hmeas_filt hcond

/-- **Theorem 1 pointwise i.i.d. specialization**: under the same i.i.d. hypotheses as
`sgaWeightedProcess_ae_infDist_stationarySet_of_iIndepFun`, whenever $\mathcal{S}(\mathbf{p})$ is
finite, Algorithm 3 converges $\mu$-almost surely to a stationary allocation $\mathbf{A}^*(\omega)
\in \mathcal{S}(\mathbf{p})$. -/
theorem sgaWeightedProcess_ae_tendsto_stationary_of_finite_of_iIndepFun
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {N K : ℕ} (hK : 0 < K)
    {p p_hat : Fin N → ℝ} (hp_hat : IsValidActivityProb p_hat)
    (hw : IsFiniteImportanceWeight p p_hat)
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {A₀ : AllocMatrix N K} (hA₀ : A₀ ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_pos : ∀ t, 0 < γ t)
    (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {X_hat : ℕ → Ω → ActivityProfile N}
    (hX_meas : ∀ t, Measurable (X_hat t))
    (hX_indep : ProbabilityTheory.iIndepFun X_hat μ)
    (hX_law : ∀ t x, μ.real (X_hat t ⁻¹' {x}) = bernoulliJointDist p_hat x)
    (hS_fin : (stationaryAllocSet (K := K) p).Finite) :
    ∀ᵐ ω ∂μ,
      ∃ A_star ∈ stationaryAllocSet (K := K) p,
        Tendsto (fun t ↦ sgaWeightedProcess hK p p_hat (fun _ ↦ A₀) γ X_hat t ω)
          atTop (𝓝 A_star) := by
  obtain ⟨hmeas_filt, hcond⟩ := condExp_indicator_of_iIndepFun hX_meas hX_indep hX_law
  exact sgaWeightedProcess_ae_tendsto_stationary_of_finite hK hp_hat hw
    stronglyMeasurable_const (fun _ ↦ hA₀) hγ_pos hγ_rm hmeas_filt hcond hS_fin

/-! ### Intended-domain non-vacuity instantiation on Example 1 -/

/-- Discrete probability measure on `ActivityProfile N` induced by a finite probability mass
function `P`. -/
private noncomputable def pmfMeasure {N : ℕ} (P : ActivityProfile N → ℝ) :
    MeasureTheory.Measure (ActivityProfile N) :=
  ∑ x : ActivityProfile N, ENNReal.ofReal (P x) • MeasureTheory.Measure.dirac x

private lemma pmfMeasure_apply {N : ℕ} (P : ActivityProfile N → ℝ)
    (s : Set (ActivityProfile N)) :
    pmfMeasure P s =
      ∑ x : ActivityProfile N, ENNReal.ofReal (P x) * MeasureTheory.Measure.dirac x s := by
  dsimp only [pmfMeasure]
  have hsum : ∀ u : Finset (ActivityProfile N),
      (∑ x ∈ u, ENNReal.ofReal (P x) • MeasureTheory.Measure.dirac x) s =
        ∑ x ∈ u, ENNReal.ofReal (P x) * MeasureTheory.Measure.dirac x s := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply,
        smul_apply, smul_eq_mul, ih]
  exact hsum Finset.univ

private lemma pmfMeasure_singleton {N : ℕ} {P : ActivityProfile N → ℝ}
    (hP : ProbabilityTheory.IsProbDist P) (x : ActivityProfile N) :
    (pmfMeasure P).real {x} = P x := by
  have huniv :
      (∑ y : ActivityProfile N,
        ENNReal.ofReal (P y) * MeasureTheory.Measure.dirac y {x}) = ENNReal.ofReal (P x) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      have hne : x ≠ y := Ne.symm hyx
      simp [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton x), hne]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  simp only [MeasureTheory.Measure.real, pmfMeasure_apply, huniv]
  exact ENNReal.toReal_ofReal (hP.1 x)

private lemma isProbabilityMeasure_pmfMeasure {N : ℕ} {P : ActivityProfile N → ℝ}
    (hP : ProbabilityTheory.IsProbDist P) :
    MeasureTheory.IsProbabilityMeasure (pmfMeasure P) := by
  refine ⟨?_⟩
  simp only [pmfMeasure_apply, MeasureTheory.measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hP.1 x), hP.2, ENNReal.ofReal_one]

/-- **Intended-domain joint non-vacuity of Theorem 1**: on the canonical infinite i.i.d. product
space $\Omega = \mathbb{N} \to \{0, 1\}^3$ with proposal distribution $\hat{\mathbf{p}} =
[0.9, 0.4, 0.3]$ from Example 1, true distribution $\mathbf{p} = [0.3, 0.4, 0.9]$, Robbins–Monro
step sizes $\gamma^t = \frac{1}{t + 1}$, and initial slotted ALOHA allocation
$\mathbf{A}_0 = \mathbf{A}_{\mathrm{ALOHA}}$, all hypotheses of Theorem 1 are jointly satisfied
and the importance-weighted SGA trajectory converges $\mu$-almost surely pointwise to a stationary
allocation $\mathbf{A}^*(\omega) \in \mathcal{S}(\mathbf{p})$. -/
theorem exists_sgaWeightedProcess_ae_tendsto_stationarySet_witness :
    ∃ (μ : MeasureTheory.Measure (ℕ → ActivityProfile 3)),
      MeasureTheory.IsProbabilityMeasure μ ∧
      ∀ᵐ ω ∂μ,
        ∃ A_star ∈ stationaryAllocSet (K := 2) example1TrueProb,
          Tendsto (fun t ↦ sgaWeightedProcess (by decide : 0 < 2)
            example1TrueProb example1ErrProb (fun _ ↦ uniformAlloc 3 2)
            (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) (fun t ω' ↦ ω' t) t ω)
            atTop (𝓝 A_star) := by
  have hP_hat : ProbabilityTheory.IsProbDist (bernoulliJointDist example1ErrProb) :=
    isProbDist_bernoulliJointDist isValidActivityProb_example1ErrProb
  let ν : MeasureTheory.Measure (ActivityProfile 3) :=
    pmfMeasure (bernoulliJointDist example1ErrProb)
  have : MeasureTheory.IsProbabilityMeasure ν := isProbabilityMeasure_pmfMeasure hP_hat
  let μ : MeasureTheory.Measure (ℕ → ActivityProfile 3) :=
    MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ ν)
  let X_stream : ℕ → (ℕ → ActivityProfile 3) → ActivityProfile 3 := fun t ω ↦ ω t
  have hX_meas : ∀ t : ℕ, Measurable (X_stream t) := fun t ↦ measurable_pi_apply t
  have hX_indep : ProbabilityTheory.iIndepFun X_stream μ :=
    ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hX_law : ∀ t x, μ.real (X_stream t ⁻¹' {x}) = bernoulliJointDist example1ErrProb x := by
    intro t x
    have hmap : μ.map (X_stream t) = ν :=
      MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) t
    have hreal : μ.real (X_stream t ⁻¹' {x}) = ν.real {x} := by
      simp only [MeasureTheory.Measure.real, ← hmap,
        MeasureTheory.Measure.map_apply (hX_meas t) (measurableSet_singleton x)]
    rw [hreal, pmfMeasure_singleton hP_hat x]
  refine ⟨μ, inferInstance, ?_⟩
  exact sgaWeightedProcess_ae_tendsto_stationary_of_finite_of_iIndepFun
    (by decide : 0 < 2) isValidActivityProb_example1ErrProb isFiniteImportanceWeight_example1
    (uniformAlloc_mem_allocSimplex (by decide))
    (fun t ↦ by positivity) ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ
    hX_meas hX_indep hX_law finite_stationaryAllocSet_example1

end Papers.arxiv_2407_18806
