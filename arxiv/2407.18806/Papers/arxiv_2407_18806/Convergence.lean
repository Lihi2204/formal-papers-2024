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

public import Papers.arxiv_2407_18806.StationarySet

import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.InfinitePi

/-!
# Appendix A: Martingale Bounds and Pathwise ODE Tracking for Importance-Weighted SGA

This file formalizes the Appendix A (`\label{app:proof}`, lines 519–553) proof machinery for
Theorem 1 of Alix Jeannerot, Malcolm Egan, and Jean-Marie Gorce,
*"Exploiting Device Heterogeneity in Grant-Free Random Access: A Data-Driven Approach"*
(`arXiv:2407.18806v1`).

Building on `ProjectedInclusion.lean` and `StationarySet.lean`, we establish the
martingale-difference decomposition, Kushner–Yin conditions A.5.2.1–A.5.2.5, almost-sure weighted
noise series convergence, and unconditional pathwise ODE tracking used to prove Theorem 1 in
`ConvergenceTheorem.lean`:

1. **Appendix A Martingale-Difference Decomposition (Eq. (20)–(23))**: Definition of the
   weighted martingale-difference increment
   $\partial \tilde{\mathbf{M}}(\mathbf{A}, \hat{\mathbf{X}}) =
   w(\hat{\mathbf{X}}) g(\mathbf{A}; \hat{\mathbf{X}}) -
   \mathbb{E}_{\hat{\mathbf{X}} \sim \hat{P}}[w(\hat{\mathbf{X}}) g(\mathbf{A}; \hat{\mathbf{X}})]$,
   its zero conditional expectation (`sum_weightedNoiseIncrementDist_eq_zero`), and the exact
   unbiased update decomposition (`sgaWeightedStepDist_eq_unbiased_decomp`).
2. **Verification of Kushner–Yin Conditions A.5.2.1–A.5.2.5**: Uniform norm bounds on the
   importance-weighted gradient estimator and noise increments over $\mathcal{H} \times \{0, 1\}^N$
   when $w(\mathbf{x}) < \infty$ for all $\mathbf{x} \in \{0, 1\}^N$
   (`exists_norm_weightedGradEstDist_bound`, `exists_norm_weightedNoiseIncrementDist_bound`), and
   global Lipschitz continuity of the expected gradient on $\mathcal{H}$
   (`exists_lipschitzOn_expectedGradientDist`).
3. **Almost-Sure Martingale Series Convergence**: Proof that the noise process of Algorithm 3 on a
   filtered probability space is an $L^2$-bounded Hilbert martingale-difference sequence
   (`isMartingaleDifference_weightedNoiseProcessDist`), so under
   $\sum_{t=1}^\infty (\gamma^t)^2 < \infty$ the weighted noise series converges almost surely
   (`ae_exists_tendsto_weightedNoiseSum_of_weightedProcess`).
4. **Unconditional Pathwise ODE Tracking**: Perturbed differential-inclusion tracking along sample
   paths where the weighted noise series converges, proving both subsequential convergence
   (`exists_subseq_tendsto_stationaryAllocSetDist_of_tendsto_weightedNoiseSum`) and unconditional
   distance convergence $\lim_{t \to \infty} \mathrm{dist}(\mathbf{A}^t, \mathcal{S}(P)) = 0$
   (`tendsto_infDist_stationaryAllocSetDist_of_tendsto_weightedNoiseSum`) via the semialgebraic
   finiteness theorem `finite_expectedThroughputDist_image_stationaryAllocSetDist`.

## Main declarations

* `weightedNoiseIncrementDist`, `weightedNoiseIncrement`: Martingale-difference noise increment
  $\partial \tilde{\mathbf{M}}^{t+1}$ in Appendix A, Eq. (23).
* `sgaWeightedStepDist_eq_unbiased_decomp`: Unbiased Kushner–Yin decomposition of Algorithm 3
  (Appendix A, Eq. (20)–(22)).
* `exists_norm_weightedGradEstDist_bound`, `exists_norm_weightedNoiseIncrementDist_bound`,
  `exists_lipschitzOn_expectedGradientDist`: Verification of Kushner–Yin conditions A.5.2.1–A.5.2.5.
* `sgaWeightedProcessDist`, `sgaWeightedProcess`: Stochastic iterate process
  $\{\mathbf{A}^t(\omega)\}$ of Algorithm 3 on a probability space.
* `isMartingaleDifference_weightedNoiseProcessDist`,
  `ae_exists_tendsto_weightedNoiseSum_of_weightedProcess`: Martingale-difference structure and
  almost-sure noise series convergence.
* `exists_subseq_tendsto_stationaryAllocSetDist_of_tendsto_weightedNoiseSum`,
  `tendsto_infDist_stationaryAllocSetDist_of_tendsto_weightedNoiseSum`,
  `tendsto_step_dist_zero_of_sgaWeightedIterDist`: Pathwise ODE tracking and vanishing
  step-displacement lemmas.

## Source correspondence

* Appendix A, Eq. (20)–(23) (lines 521–535): `weightedNoiseIncrementDist`,
  `weightedNoiseIncrement`, `sum_weightedNoiseIncrementDist_eq_zero`,
  `sgaWeightedStepDist_eq_unbiased_decomp`
* Appendix A, conditions A.5.2.1–A.5.2.5 (lines 537–552):
  `exists_norm_weightedGradEstDist_bound`, `exists_norm_weightedNoiseIncrementDist_bound`,
  `exists_lipschitzOn_expectedGradientDist`
* Appendix A (`\label{app:proof}`, lines 519–553): `sgaWeightedProcessDist`, `sgaWeightedProcess`,
  `isMartingaleDifference_weightedNoiseProcessDist`,
  `ae_exists_tendsto_weightedNoiseSum_of_weightedProcess`,
  `exists_subseq_tendsto_stationaryAllocSetDist_of_tendsto_weightedNoiseSum`,
  `tendsto_infDist_stationaryAllocSetDist_of_tendsto_weightedNoiseSum`,
  `tendsto_step_dist_zero_of_sgaWeightedIterDist`

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators Gradient InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2407_18806

/-! ### Appendix A: Martingale-difference decomposition of Algorithm 3 (Eq. (20)–(21)) -/

/-- Importance-weighted martingale-difference noise increment
$$\partial \tilde{\mathbf{M}}(\mathbf{A}, \hat{\mathbf{X}}) =
  w(\hat{\mathbf{X}}) g(\mathbf{A}; \hat{\mathbf{X}}) -
  \mathbb{E}_{\hat{\mathbf{X}}' \sim \hat{P}}\bigl[w(\hat{\mathbf{X}}')
    g(\mathbf{A}; \hat{\mathbf{X}}')\bigr]$$
in Appendix A, Eq. (21) (lines 532–534 of `tvt.tex`). -/
noncomputable def weightedNoiseIncrementDist {N K : ℕ} (P P_hat : ActivityProfile N → ℝ)
    (A : AllocMatrix N K) (X_hat : ActivityProfile N) : AllocMatrix N K :=
  weightedGradEstDist P P_hat A X_hat -
    ∑ X' : ActivityProfile N, P_hat X' • weightedGradEstDist P P_hat A X'

/-- Importance-weighted martingale-difference noise increment under independent Bernoulli target
and proposal parameters $\mathbf{p}$ and $\hat{\mathbf{p}}$ (Appendix A, Eq. (21)). -/
noncomputable def weightedNoiseIncrement {N K : ℕ} (p p_hat : Fin N → ℝ)
    (A : AllocMatrix N K) (X_hat : ActivityProfile N) : AllocMatrix N K :=
  weightedNoiseIncrementDist (bernoulliJointDist p) (bernoulliJointDist p_hat) A X_hat

/-- Under `IsFiniteImportanceWeightDist P P_hat`, the expectation subtraction in
`weightedNoiseIncrementDist` equals the true expected gradient
$\nabla_{\mathbf{A}} T(\mathbf{A}; P)$:
$\partial \tilde{\mathbf{M}}(\mathbf{A}, \hat{\mathbf{X}}) =
  w(\hat{\mathbf{X}}) g(\mathbf{A}; \hat{\mathbf{X}}) - \nabla_{\mathbf{A}} T(\mathbf{A}; P)$. -/
theorem weightedNoiseIncrementDist_eq_sub_expectedGradientDist {N K : ℕ}
    {P P_hat : ActivityProfile N → ℝ} (hw : IsFiniteImportanceWeightDist P P_hat)
    (A : AllocMatrix N K) (X_hat : ActivityProfile N) :
    weightedNoiseIncrementDist P P_hat A X_hat =
      weightedGradEstDist P P_hat A X_hat - expectedGradientDist P A := by
  unfold weightedNoiseIncrementDist
  rw [expected_weightedGradEstDist_eq_expectedGradientDist hw A]

/-- Conditional expectation identity $\mathbb{E}_{\hat{\mathbf{X}} \sim \hat{P}}[\partial
\tilde{\mathbf{M}}] = 0$ (Appendix A, line 535 of `tvt.tex`). -/
theorem sum_weightedNoiseIncrementDist_eq_zero {N K : ℕ}
    {P P_hat : ActivityProfile N → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    (A : AllocMatrix N K) :
    (∑ X_hat : ActivityProfile N,
      P_hat X_hat • weightedNoiseIncrementDist P P_hat A X_hat) = 0 := by
  unfold weightedNoiseIncrementDist
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hP_hat.2, one_smul, sub_self]

/-- **Unbiased Kushner–Yin update decomposition of Algorithm 3** (Appendix A, Eq. (20),
lines 522–529 of `tvt.tex`): when `IsFiniteImportanceWeightDist P P_hat` holds and $\gamma \ne 0$,
one step of Algorithm 3 decomposes into the true expected gradient
$\nabla_{\mathbf{A}} T(\mathbf{A}; P)$, the zero-mean martingale-difference increment
$\partial \tilde{\mathbf{M}}$, and the projection reflection $\mathbf{Z}$. -/
theorem sgaWeightedStepDist_eq_unbiased_decomp {N K : ℕ} (hK : 0 < K)
    {P P_hat : ActivityProfile N → ℝ} (hw : IsFiniteImportanceWeightDist P P_hat)
    (A : AllocMatrix N K) {γ : ℝ} (hγ : γ ≠ 0) (X_hat : ActivityProfile N) :
    sgaWeightedStepDist hK P P_hat A γ X_hat =
      A + γ • (expectedGradientDist P A + weightedNoiseIncrementDist P P_hat A X_hat) +
        γ • sgaProjReflection hK A γ (weightedGradEstDist P P_hat A X_hat) := by
  have hsum :
      expectedGradientDist P A + weightedNoiseIncrementDist P P_hat A X_hat =
        weightedGradEstDist P P_hat A X_hat := by
    rw [weightedNoiseIncrementDist_eq_sub_expectedGradientDist hw]
    abel
  rw [hsum]
  exact hilbertProjection_eq_add_sgaProjReflection hK A hγ (weightedGradEstDist P P_hat A X_hat)

/-! ### Verification of Kushner–Yin conditions A.5.2.1–A.5.2.5 (Appendix A) -/

/-- **Condition A.5.2.1** (Appendix A, lines 539–543 of `tvt.tex`): because $\{0, 1\}^N$ is finite
and $w(\mathbf{x}) \in \mathbb{R}$ is finite for every $\mathbf{x} \in \{0, 1\}^N$, the
importance-weighted stochastic gradient estimator
$w(\hat{\mathbf{x}}) g(\mathbf{A}; \hat{\mathbf{x}})$ is uniformly bounded in norm over all
$\mathbf{A} \in \mathcal{H}$ and $\hat{\mathbf{x}} \in \{0, 1\}^N$. -/
theorem exists_norm_weightedGradEstDist_bound (N K : ℕ) (P P_hat : ActivityProfile N → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ A ∈ allocSimplex N K, ∀ X_hat : ActivityProfile N,
        ‖weightedGradEstDist P P_hat A X_hat‖ ≤ C := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_stochGradEst_bound_on_allocSimplex N K
  let W_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun X ↦ |importanceWeightDist P P_hat X|)
  have hW_nonneg : 0 ≤ W_max :=
    (abs_nonneg _).trans (Finset.le_sup' (fun X ↦ |importanceWeightDist P P_hat X|)
      (Finset.mem_univ (fun _ ↦ false)))
  refine ⟨W_max * M, mul_nonneg hW_nonneg hM0, fun A hA X_hat ↦ ?_⟩
  rw [weightedGradEstDist_def, norm_smul, Real.norm_eq_abs]
  have hW_le : |importanceWeightDist P P_hat X_hat| ≤ W_max :=
    Finset.le_sup' (fun X ↦ |importanceWeightDist P P_hat X|) (Finset.mem_univ X_hat)
  exact mul_le_mul hW_le (hM A hA X_hat) (norm_nonneg _) hW_nonneg

/-- Uniform norm bound on the importance-weighted martingale-difference noise increment
$\partial \tilde{\mathbf{M}}(\mathbf{A}, \hat{\mathbf{x}})$ over all $\mathbf{A} \in \mathcal{H}$
and $\hat{\mathbf{x}} \in \{0, 1\}^N$. -/
theorem exists_norm_weightedNoiseIncrementDist_bound (N K : ℕ)
    {P P_hat : ActivityProfile N → ℝ} (hP_hat : ProbabilityTheory.IsProbDist P_hat) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ A ∈ allocSimplex N K, ∀ X_hat : ActivityProfile N,
        ‖weightedNoiseIncrementDist P P_hat A X_hat‖ ≤ C := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_norm_weightedGradEstDist_bound N K P P_hat
  refine ⟨2 * C₀, by positivity, fun A hA X_hat ↦ ?_⟩
  unfold weightedNoiseIncrementDist
  have hsum_le :
      ‖∑ X' : ActivityProfile N, P_hat X' • weightedGradEstDist P P_hat A X'‖ ≤ C₀ := by
    calc
      ‖∑ X' : ActivityProfile N, P_hat X' • weightedGradEstDist P P_hat A X'‖
        ≤ ∑ X' : ActivityProfile N, ‖P_hat X' • weightedGradEstDist P P_hat A X'‖ :=
          norm_sum_le _ _
      _ = ∑ X' : ActivityProfile N, P_hat X' * ‖weightedGradEstDist P P_hat A X'‖ := by
          refine Finset.sum_congr rfl fun X' _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hP_hat.1 X')]
      _ ≤ ∑ X' : ActivityProfile N, P_hat X' * C₀ := by
          refine Finset.sum_le_sum fun X' _ ↦
            mul_le_mul_of_nonneg_left (hbd A hA X') (hP_hat.1 X')
      _ = (∑ X' : ActivityProfile N, P_hat X') * C₀ := by rw [← Finset.sum_mul]
      _ = C₀ := by rw [hP_hat.2, one_mul]
  calc
    ‖weightedGradEstDist P P_hat A X_hat -
        ∑ X' : ActivityProfile N, P_hat X' • weightedGradEstDist P P_hat A X'‖
      ≤ ‖weightedGradEstDist P P_hat A X_hat‖ +
          ‖∑ X' : ActivityProfile N, P_hat X' • weightedGradEstDist P P_hat A X'‖ :=
        norm_sub_le _ _
    _ ≤ C₀ + C₀ := add_le_add (hbd A hA X_hat) hsum_le
    _ = 2 * C₀ := by ring

/-- **Condition A.5.2.3 (Lipschitz gradient on $\mathcal{H}$)**: the expected throughput gradient
$\nabla_{\mathbf{A}} T(\mathbf{A}; P)$ (`expectedGradientDist P`) is globally Lipschitz on the
compact convex allocation simplex $\mathcal{H}$. -/
theorem exists_lipschitzOn_expectedGradientDist (N K : ℕ) (P : ActivityProfile N → ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ A ∈ allocSimplex N K, ∀ B ∈ allocSimplex N K,
        ‖expectedGradientDist P A - expectedGradientDist P B‖ ≤ L * ‖A - B‖ := by
  let grad : AllocMatrix N K → AllocMatrix N K := expectedGradientDist P
  let π (i : Fin N) (k : Fin K) : AllocMatrix N K →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N × Fin K ↦ ℝ) (i, k)
  have hcont_prod (s : Finset (Fin N)) (X : ActivityProfile N) (l : Fin K) :
      ContDiff ℝ 1 (fun A : AllocMatrix N K ↦ ∏ m ∈ s, (1 - activityIndicator X m * A (m, l))) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : AllocMatrix N K ↦ (1 : ℝ)))
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      have ha_diff : ContDiff ℝ 1 (fun A : AllocMatrix N K ↦ 1 - activityIndicator X a * π a l A) :=
        contDiff_const.sub (contDiff_const.mul (π a l).contDiff)
      exact ha_diff.mul ih
  have hcont_other (X : ActivityProfile N) (n : Fin N) (l : Fin K) :
      ContDiff ℝ 1 (fun A : AllocMatrix N K ↦ otherNoSelectProb A X n l) := by
    simp_rw [otherNoSelectProb_eq_prod_sub_mul]
    exact hcont_prod _ X l
  have hcont_other2 (X : ActivityProfile N) (n q : Fin N) (l : Fin K) :
      ContDiff ℝ 1 (fun A : AllocMatrix N K ↦ otherTwoNoSelectProb A X n q l) := by
    simp_rw [otherTwoNoSelectProb_eq_prod_sub_mul]
    exact hcont_prod _ X l
  have hcont_dev (X : ActivityProfile N) (n : Fin N) :
      ContDiff ℝ 1 (fun A : AllocMatrix N K ↦ deviceGradEst A X n) := by
    have hcoord :
        ContDiff ℝ 1 (fun A : AllocMatrix N K ↦ fun p : Fin N × Fin K ↦ deviceGradEst A X n p) := by
      rw [contDiff_pi]
      rintro ⟨q, l⟩
      simp_rw [deviceGradEst_apply]
      by_cases h : q = n
      · simp only [h, ↓reduceIte]
        exact contDiff_const.mul (hcont_other X n l)
      · simp only [h, ↓reduceIte]
        change ContDiff ℝ 1 (fun A : AllocMatrix N K ↦
          -(activityIndicator X q * activityIndicator X n * π n l A *
            otherTwoNoSelectProb A X n q l))
        exact ((contDiff_const.mul (π n l).contDiff).mul (hcont_other2 X n q l)).neg
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N × Fin K ↦ ℝ)).symm.contDiff.comp hcoord
  have hcont_diff : ContDiff ℝ 1 grad := by
    have hgrad_eq : grad = fun A : AllocMatrix N K ↦
        ∑ X : ActivityProfile N, P X • ∑ n : Fin N, deviceGradEst A X n := by
      funext A
      simp only [grad, expectedGradientDist_def, stochGradEst_def]
    rw [hgrad_eq]
    exact ContDiff.sum fun X _ ↦ ContDiff.const_smul (P X) (ContDiff.sum fun n _ ↦ hcont_dev X n)
  obtain ⟨M, hM⟩ := ((isCompact_allocSimplex N K).image_of_continuousOn
    (hcont_diff.continuous_fderiv
      (by decide : (1 : WithTop ℕ∞) ≠ 0)).continuousOn).isBounded.exists_norm_le
  refine ⟨max 0 M, le_max_left 0 M, fun A hA B hB ↦ ?_⟩
  have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hcont_diff.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) x)
    (fun x hx ↦ (hM (fderiv ℝ grad x) ⟨x, hx, rfl⟩).trans (le_max_right 0 M))
    (convex_allocSimplex N K) hB hA
  exact hlip

/-! ### Stochastic trajectory and almost-sure martingale noise convergence -/

/-- Stochastic iterate sequence $\{\mathbf{A}^t(\omega)\}_{t \in \mathbb{N}}$ generated by
Algorithm 3 on a probability space $\Omega$ from random initial
allocation $\mathbf{A}_0(\omega)$ and activity estimate stream
$\{\hat{\mathbf{X}}^{t+1}(\omega)\}_{t \in \mathbb{N}}$. -/
noncomputable def sgaWeightedProcessDist {Ω : Type*} {N K : ℕ} (hK : 0 < K)
    (P P_hat : ActivityProfile N → ℝ) (A₀ : Ω → AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → Ω → ActivityProfile N) (t : ℕ) (ω : Ω) : AllocMatrix N K :=
  sgaWeightedIterDist hK P P_hat (A₀ ω) γ (fun n ↦ X_hat n ω) t

/-- Stochastic iterate sequence $\{\mathbf{A}^t(\omega)\}_{t \in \mathbb{N}}$ generated by
Algorithm 3 under independent Bernoulli parameters $\mathbf{p}$ and $\hat{\mathbf{p}}$. -/
noncomputable def sgaWeightedProcess {Ω : Type*} {N K : ℕ} (hK : 0 < K)
    (p p_hat : Fin N → ℝ) (A₀ : Ω → AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → Ω → ActivityProfile N) (t : ℕ) (ω : Ω) : AllocMatrix N K :=
  sgaWeightedProcessDist hK (bernoulliJointDist p) (bernoulliJointDist p_hat) A₀ γ X_hat t ω

/-- Martingale-difference noise process
$\partial \tilde{\mathbf{M}}^{t+1}(\omega) =
  \partial \tilde{\mathbf{M}}(\mathbf{A}^t(\omega), \hat{\mathbf{X}}^{t+1}(\omega))$
driving Algorithm 3 on $\Omega$. -/
noncomputable def weightedNoiseProcessDist {Ω : Type*} {N K : ℕ} (hK : 0 < K)
    (P P_hat : ActivityProfile N → ℝ) (A₀ : Ω → AllocMatrix N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → Ω → ActivityProfile N) (t : ℕ) (ω : Ω) : AllocMatrix N K :=
  weightedNoiseIncrementDist P P_hat
    (sgaWeightedProcessDist hK P P_hat A₀ γ X_hat t ω) (X_hat t ω)

lemma sgaWeightedProcessDist_mem_allocSimplex {Ω : Type*} {N K : ℕ} (hK : 0 < K)
    (P P_hat : ActivityProfile N → ℝ) {A₀ : Ω → AllocMatrix N K}
    (hA₀ : ∀ ω, A₀ ω ∈ allocSimplex N K)
    (γ : ℕ → ℝ) (X_hat : ℕ → Ω → ActivityProfile N) (t : ℕ) (ω : Ω) :
    sgaWeightedProcessDist hK P P_hat A₀ γ X_hat t ω ∈ allocSimplex N K :=
  sgaWeightedIterDist_mem_allocSimplex hK P P_hat (hA₀ ω) γ (fun n ↦ X_hat n ω) t

private lemma continuous_sgaWeightedStepDist {N K : ℕ} (hK : 0 < K)
    (P P_hat : ActivityProfile N → ℝ) (γ : ℝ) (X_hat : ActivityProfile N) :
    Continuous (fun A : AllocMatrix N K ↦ sgaWeightedStepDist hK P P_hat A γ X_hat) := by
  simp_rw [sgaWeightedStepDist_def, weightedGradEstDist_def]
  have hlip := GameTheory.lipschitzWith_one_hilbertProjection (allocSimplex N K)
    (allocSimplex_nonempty hK) (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K)
  have hgrad := continuous_stochGradEst (K := K) X_hat
  exact hlip.continuous.comp (by fun_prop)

private lemma sgaWeightedProcessDist_stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N K : ℕ} (hK : 0 < K) (P P_hat : ActivityProfile N → ℝ)
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {A₀ : Ω → AllocMatrix N K}
    (hA₀_meas : StronglyMeasurable[ℱ 0] A₀) (γ : ℕ → ℝ)
    {X_hat : ℕ → Ω → ActivityProfile N} (hX_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (X_hat t))
    (t : ℕ) :
    StronglyMeasurable[ℱ t] (sgaWeightedProcessDist hK P P_hat A₀ γ X_hat t) := by
  induction t with
  | zero => exact hA₀_meas
  | succ t ih =>
    have heq :
        sgaWeightedProcessDist hK P P_hat A₀ γ X_hat (t + 1) =
          fun ω ↦
            (Finset.univ.sum fun x : ActivityProfile N ↦
              if X_hat t ω = x then
                sgaWeightedStepDist hK P P_hat
                  (sgaWeightedProcessDist hK P P_hat A₀ γ X_hat t ω) (γ t) x
              else 0) := by
      ext ω
      simp [sgaWeightedProcessDist, sgaWeightedIterDist_succ]
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun x _ ↦ ?_
    have hset : MeasurableSet[ℱ (t + 1)] {ω | X_hat t ω = x} :=
      (hX_meas t).measurable (measurableSet_singleton x)
    have hstep_meas :
        StronglyMeasurable[ℱ (t + 1)]
          (fun ω ↦ sgaWeightedStepDist hK P P_hat
            (sgaWeightedProcessDist hK P P_hat A₀ γ X_hat t ω) (γ t) x) :=
      (continuous_sgaWeightedStepDist hK P P_hat (γ t) x).comp_stronglyMeasurable
        (ih.mono (ℱ.mono (Nat.le_succ t)))
    exact hstep_meas.ite hset stronglyMeasurable_const

/-- **Martingale-difference and uniform $L^2$-boundedness theorem for Algorithm 3**:
when $\mathbf{A}_0$ is $\mathcal{F}_0$-measurable with values in $\mathcal{H}$ and each
activity estimate $\hat{\mathbf{X}}^{t+1}$ is $\mathcal{F}_{t+1}$-measurable with conditional
distribution $\hat{P}$ given $\mathcal{F}_t$, the weighted noise process
$\partial \tilde{\mathbf{M}}^{t+1}(\omega)$ is a `MeasureTheory.IsMartingaleDifference` sequence
with uniformly bounded $L^2(\mu)$ moments. -/
theorem isMartingaleDifference_weightedNoiseProcessDist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N K : ℕ} (hK : 0 < K) {P P_hat : ActivityProfile N → ℝ}
    (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {A₀ : Ω → AllocMatrix N K} (hA₀_meas : StronglyMeasurable[ℱ 0] A₀)
    (hA₀_mem : ∀ ω, A₀ ω ∈ allocSimplex N K)
    (γ : ℕ → ℝ) {X_hat : ℕ → Ω → ActivityProfile N}
    (hX_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (X_hat t))
    (hX_cond : ∀ t : ℕ, ∀ x : ActivityProfile N,
      μ[(X_hat t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ] fun _ ↦ P_hat x) :
    MeasureTheory.IsMartingaleDifference
        (weightedNoiseProcessDist hK P P_hat A₀ γ X_hat) ℱ μ ∧
      ∃ C : ℝ, ∀ t : ℕ,
        MeasureTheory.MemLp (weightedNoiseProcessDist hK P P_hat A₀ γ X_hat t) 2 μ ∧
          ∫ ω, ‖weightedNoiseProcessDist hK P P_hat A₀ γ X_hat t ω‖ ^ 2 ∂μ ≤ C := by
  let d := weightedNoiseProcessDist hK P P_hat A₀ γ X_hat
  let A := sgaWeightedProcessDist hK P P_hat A₀ γ X_hat
  obtain ⟨C_d, hC_d0, hC_d⟩ := exists_norm_weightedNoiseIncrementDist_bound N K hP_hat
  have hd_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (d t) := fun t ↦ by
    have heq : d t = fun ω ↦ ∑ x : ActivityProfile N,
        if X_hat t ω = x then weightedNoiseIncrementDist P P_hat (A t ω) x else 0 := by
      ext ω
      simp [d, A, weightedNoiseProcessDist]
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun x _ ↦ ?_
    have hset : MeasurableSet[ℱ (t + 1)] {ω | X_hat t ω = x} :=
      (hX_meas t).measurable (measurableSet_singleton x)
    have hcont :
        Continuous (fun B : AllocMatrix N K ↦ weightedNoiseIncrementDist P P_hat B x) := by
      unfold weightedNoiseIncrementDist
      simp_rw [weightedGradEstDist_def]
      have h1 := continuous_stochGradEst (K := K) x
      have h2 := fun x' : ActivityProfile N ↦ continuous_stochGradEst (K := K) x'
      fun_prop
    have hm : StronglyMeasurable[ℱ (t + 1)]
        (fun ω ↦ weightedNoiseIncrementDist P P_hat (A t ω) x) :=
      hcont.comp_stronglyMeasurable
        ((sgaWeightedProcessDist_stronglyMeasurable hK P P_hat hA₀_meas γ hX_meas t).mono
          (ℱ.mono (Nat.le_succ t)))
    exact hm.ite hset stronglyMeasurable_const
  have hd_norm : ∀ t ω, ‖d t ω‖ ≤ C_d := fun t ω ↦
    hC_d (A t ω)
      (sgaWeightedProcessDist_mem_allocSimplex hK P P_hat hA₀_mem γ X_hat t ω) (X_hat t ω)
  have hd_memLp : ∀ t, MeasureTheory.MemLp (d t) 2 μ := fun t ↦
    MeasureTheory.MemLp.of_bound ((hd_meas t).mono (ℱ.le (t + 1))).aestronglyMeasurable C_d
      (Eventually.of_forall (hd_norm t))
  have hd_int : ∀ t, MeasureTheory.Integrable (d t) μ := fun t ↦
    (hd_memLp t).integrable one_le_two
  have hd_cond : ∀ t, μ[d t | ℱ t] =ᵐ[μ] 0 := by
    intro t
    let f : ActivityProfile N → Ω → AllocMatrix N K :=
      fun x ω ↦ weightedNoiseIncrementDist P P_hat (A t ω) x
    let g : ActivityProfile N → Ω → ℝ :=
      fun x ↦ (X_hat t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ))
    have hf_meas : ∀ x, StronglyMeasurable[ℱ t] (f x) := fun x ↦ by
      have hcont :
          Continuous (fun B : AllocMatrix N K ↦ weightedNoiseIncrementDist P P_hat B x) := by
        unfold weightedNoiseIncrementDist
        simp_rw [weightedGradEstDist_def]
        have h1 := continuous_stochGradEst (K := K) x
        have h2 := fun x' : ActivityProfile N ↦ continuous_stochGradEst (K := K) x'
        fun_prop
      exact hcont.comp_stronglyMeasurable
        (sgaWeightedProcessDist_stronglyMeasurable hK P P_hat hA₀_meas γ hX_meas t)
    have hf_bdd : ∀ x ω, ‖f x ω‖ ≤ C_d := fun x ω ↦
      hC_d (A t ω) (sgaWeightedProcessDist_mem_allocSimplex hK P P_hat hA₀_mem γ X_hat t ω) x
    have hg_meas : ∀ x, AEStronglyMeasurable (g x) μ := fun x ↦
      (stronglyMeasurable_const.indicator
        (((hX_meas t).mono (ℱ.le (t + 1))).measurable
          (measurableSet_singleton x))).aestronglyMeasurable
    have hg_int : ∀ x, Integrable (g x) μ := fun x ↦
      (integrable_const (1 : ℝ)).indicator
        (((hX_meas t).mono (ℱ.le (t + 1))).measurable (measurableSet_singleton x))
    have hfg_int : ∀ x, Integrable (fun ω ↦ g x ω • f x ω) μ := fun x ↦ by
      refine ((hg_int x).norm.const_mul C_d).mono'
        ((hg_meas x).smul ((hf_meas x).mono (ℱ.le t)).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf_bdd x ω) (norm_nonneg _)
    have hd_eq_sum : d t = ∑ x : ActivityProfile N, fun ω ↦ g x ω • f x ω := by
      funext ω
      simp only [d, f, g, weightedNoiseProcessDist, Finset.sum_apply]
      symm
      calc
        (∑ x : ActivityProfile N,
            (X_hat t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) ω •
              weightedNoiseIncrementDist P P_hat (A t ω) x)
          = ∑ x : ActivityProfile N,
              if x = X_hat t ω then weightedNoiseIncrementDist P P_hat (A t ω) x else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : X_hat t ω = x
            · subst hx; simp
            · have hx' : x ≠ X_hat t ω := Ne.symm hx
              simp [hx, hx']
        _ = weightedNoiseIncrementDist P P_hat (A t ω) (X_hat t ω) := by simp
    have hce_sum :
        μ[∑ x : ActivityProfile N, fun ω ↦ g x ω • f x ω | ℱ t] =ᵐ[μ]
          ∑ x : ActivityProfile N, μ[fun ω ↦ g x ω • f x ω | ℱ t] := by
      have hind : ∀ s : Finset (ActivityProfile N),
          μ[∑ x ∈ s, fun ω ↦ g x ω • f x ω | ℱ t] =ᵐ[μ]
            ∑ x ∈ s, μ[fun ω ↦ g x ω • f x ω | ℱ t] := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp [MeasureTheory.condExp_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hint_sum : ∀ u : Finset (ActivityProfile N),
              Integrable (∑ x ∈ u, fun ω ↦ g x ω • f x ω) μ := by
            intro u
            induction u using Finset.induction_on with
            | empty =>
              simpa only [Finset.sum_empty] using MeasureTheory.integrable_zero _ _ μ
            | @insert b t hb iht =>
              rw [Finset.sum_insert hb]
              exact (hfg_int b).add iht
          filter_upwards [MeasureTheory.condExp_add (hfg_int a) (hint_sum s) (ℱ t), ih] with
            ω hadd hih
          simp [hadd, hih]
      exact hind Finset.univ
    have hce_term : ∀ x : ActivityProfile N,
        μ[fun ω ↦ g x ω • f x ω | ℱ t] =ᵐ[μ] fun ω ↦ P_hat x • f x ω := fun x ↦ by
      filter_upwards [MeasureTheory.condExp_smul_of_aestronglyMeasurable_right
          (hg_int x) (hfg_int x) (hf_meas x).aestronglyMeasurable, hX_cond t x] with ω hsm hgx
      change μ[g x • f x | ℱ t] ω = P_hat x • f x ω
      rw [hsm]
      exact congrArg (· • f x ω) hgx
    have hce_all : ∀ᵐ ω ∂μ, ∀ x : ActivityProfile N,
        μ[fun ω ↦ g x ω • f x ω | ℱ t] ω = P_hat x • f x ω :=
      ae_all_iff.mpr hce_term
    rw [hd_eq_sum]
    filter_upwards [hce_sum, hce_all] with ω hsum hterms
    rw [hsum]
    simp only [Finset.sum_apply, Pi.zero_apply]
    simp_rw [hterms]
    exact sum_weightedNoiseIncrementDist_eq_zero hP_hat (A t ω)
  refine ⟨MeasureTheory.isMartingaleDifference_iff.mpr ⟨hd_meas, hd_int, hd_cond⟩,
    C_d ^ 2, fun t ↦ ⟨hd_memLp t, ?_⟩⟩
  calc
    ∫ ω, ‖d t ω‖ ^ 2 ∂μ ≤ ∫ _ω : Ω, C_d ^ 2 ∂μ := by
      refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrable_const _) (Eventually.of_forall fun ω ↦ ?_)
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg hC_d0] using hd_norm t ω)
    _ = C_d ^ 2 := by simp

/-- Under Robbins–Monro step sizes ($\sum_{t=1}^\infty (\gamma^t)^2 < \infty$), the weighted
martingale-difference series $\sum_{k=0}^{n-1} \gamma^k \partial \tilde{\mathbf{M}}^{k+1}(\omega)$
of Algorithm 3 converges in `AllocMatrix N K` $\mu$-almost surely, and $\partial \tilde{\mathbf{M}}$
satisfies `ProbabilityTheory.IsKushnerClarkNoise γ` $\mu$-almost surely. -/
theorem ae_exists_tendsto_weightedNoiseSum_of_weightedProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N K : ℕ} (hK : 0 < K) {P P_hat : ActivityProfile N → ℝ}
    (hP_hat : ProbabilityTheory.IsProbDist P_hat)
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {A₀ : Ω → AllocMatrix N K} (hA₀_meas : StronglyMeasurable[ℱ 0] A₀)
    (hA₀_mem : ∀ ω, A₀ ω ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    {X_hat : ℕ → Ω → ActivityProfile N} (hX_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (X_hat t))
    (hX_cond : ∀ t : ℕ, ∀ x : ActivityProfile N,
      μ[(X_hat t ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[μ] fun _ ↦ P_hat x) :
    ∀ᵐ ω ∂μ,
      (∃ s : AllocMatrix N K,
        Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
          γ k • weightedNoiseProcessDist hK P P_hat A₀ γ X_hat k ω) atTop (𝓝 s)) ∧
      ProbabilityTheory.IsKushnerClarkNoise γ
        (fun k ↦ weightedNoiseProcessDist hK P P_hat A₀ γ X_hat k ω) := by
  obtain ⟨hmd, C, hC⟩ := isMartingaleDifference_weightedNoiseProcessDist hK hP_hat
    hA₀_meas hA₀_mem γ hX_meas hX_cond
  let d := weightedNoiseProcessDist hK P P_hat A₀ γ X_hat
  let g : ℕ → Ω → ℝ := fun n ω ↦ γ n ^ 2 * μ[fun ω' ↦ ‖d n ω'‖ ^ 2 | ℱ n] ω
  have hg_int : ∀ n, Integrable (g n) μ := fun n ↦
    integrable_condExp.const_mul (γ n ^ 2)
  have hg_nn : ∀ n, 0 ≤ᵐ[μ] g n := fun n ↦
    (condExp_nonneg (m := ℱ n) (ae_of_all _ fun ω' ↦ sq_nonneg ‖d n ω'‖)).mono
      fun _ hω ↦ mul_nonneg (sq_nonneg (γ n)) hω
  have hsum_int : Summable (fun n ↦ ∫ ω, g n ω ∂μ) :=
    Summable.of_nonneg_of_le (fun n ↦ integral_nonneg_of_ae (hg_nn n))
      (fun n ↦ by
        dsimp only [g]
        rw [integral_const_mul, integral_condExp (ℱ.le n)]
        exact mul_le_mul_of_nonneg_left (hC n).2 (sq_nonneg (γ n)))
      (hγ_rm.summable_sq.mul_right C)
  filter_upwards [hmd.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event
      (fun n ↦ (hC n).1) γ,
    ae_summable_of_nonneg_of_summable_integral hg_int hg_nn hsum_int] with ω hlim hsum
  obtain ⟨s, hs⟩ := hlim hsum
  have hs' : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, γ k • d k ω) atTop (𝓝 s) :=
    hs.congr fun n ↦ MeasureTheory.weightedNoiseSum_def (fun k _ ↦ γ k) d n ω
  exact ⟨⟨s, hs'⟩, ProbabilityTheory.isKushnerClarkNoise_of_tendsto hs'⟩

/-! ### Pathwise ODE tracking along convergent noise realizations -/

private lemma perturbed_trajectory_of_tendsto_weightedNoiseSum {N K : ℕ} (hK : 0 < K)
    {P P_hat : ActivityProfile N → ℝ} (hw : IsFiniteImportanceWeightDist P P_hat)
    {A₀ : AllocMatrix N K} (hA₀ : A₀ ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (X_hat : ℕ → ActivityProfile N) {s : AllocMatrix N K}
    (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      γ k • weightedNoiseIncrementDist P P_hat
        (sgaWeightedIterDist hK P P_hat A₀ γ X_hat k) (X_hat k)) atTop (𝓝 s)) :
    ∃ (C_w : ℝ) (z u : ℕ → AllocMatrix N K) (R : ℕ → AllocMatrix N K) (δ_enl : ℕ → ℝ),
      0 ≤ C_w ∧ Tendsto R atTop (𝓝 0) ∧ Tendsto δ_enl atTop (𝓝 0) ∧
      (∀ k, z k = sgaWeightedIterDist hK P P_hat A₀ γ X_hat k + R k) ∧
      (∀ k, z (k + 1) = z k - γ k • u k) ∧
      (∀ k, u k ∈ ODE.setValuedEnlargement
        (projectedThroughputInclusion (K := K) P (2 * C_w)) (δ_enl k) (z k)) := by
  let A := sgaWeightedIterDist hK P P_hat A₀ γ X_hat
  let d : ℕ → AllocMatrix N K := fun k ↦ weightedNoiseIncrementDist P P_hat (A k) (X_hat k)
  let R : ℕ → AllocMatrix N K := fun k ↦ s - ∑ j ∈ Finset.range k, γ j • d j
  let z : ℕ → AllocMatrix N K := fun k ↦ A k + R k
  obtain ⟨C_w, hCw0, hCw⟩ := exists_norm_weightedGradEstDist_bound N K P P_hat
  obtain ⟨L, hL0, hL⟩ := exists_lipschitzOn_expectedGradientDist N K P
  let Z : ℕ → AllocMatrix N K := fun k ↦
    sgaProjReflection hK (A k) (γ k) (weightedGradEstDist P P_hat (A k) (X_hat k))
  let u : ℕ → AllocMatrix N K := fun k ↦ -expectedGradientDist P (A k) - Z k
  let δ_enl : ℕ → ℝ := fun k ↦ (L + 1) * C_w * γ k + ‖R k‖
  have hR_zero : Tendsto R atTop (𝓝 0) := by
    have hsub := tendsto_const_nhds (x := s).sub hs
    simpa only [R, sub_self] using hsub
  have hδ_zero : Tendsto δ_enl atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (L + 1) * C_w * γ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hγ_zero.const_mul ((L + 1) * C_w)
    simpa only [δ_enl, norm_zero, add_zero] using h1.add hR_zero.norm
  refine ⟨C_w, z, u, R, δ_enl, hCw0, hR_zero, hδ_zero, fun _ ↦ rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hA_succ :
        A (k + 1) = A k + γ k • (expectedGradientDist P (A k) + d k) + γ k • Z k :=
      sgaWeightedStepDist_eq_unbiased_decomp hK hw (A k) (hγ_pos k).ne' (X_hat k)
    have hR_succ : R (k + 1) = R k - γ k • d k := by
      dsimp only [R]
      rw [Finset.sum_range_succ]
      abel
    dsimp only [z, u]
    rw [hA_succ, hR_succ, smul_add, smul_sub, smul_neg]
    abel
  · have hγk : 0 < γ k := hγ_pos k
    have hAk_mem : A k ∈ allocSimplex N K :=
      sgaWeightedIterDist_mem_allocSimplex hK P P_hat hA₀ γ X_hat k
    have hAk1_mem : A (k + 1) ∈ allocSimplex N K :=
      sgaWeightedIterDist_mem_allocSimplex hK P P_hat hA₀ γ X_hat (k + 1)
    have hZ_props := sgaProjReflection_neg_mem_allocNormalCone_and_norm_le hK hAk_mem hγk
      (weightedGradEstDist P P_hat (A k) (X_hat k))
    have hZ_norm : ‖-Z k‖ ≤ 2 * C_w :=
      hZ_props.2.trans (mul_le_mul_of_nonneg_left (hCw (A k) hAk_mem (X_hat k)) zero_le_two)
    have hw_exact_mem :
        -expectedGradientDist P (A (k + 1)) + -Z k ∈
          projectedThroughputInclusion (K := K) P (2 * C_w) (A (k + 1)) :=
      ⟨-Z k, ⟨hZ_props.1, by simpa [mem_closedBall, dist_zero_right] using hZ_norm⟩, rfl⟩
    have hstep_dist : ‖A (k + 1) - A k‖ ≤ C_w * γ k := by
      have hlip := (GameTheory.lipschitzWith_one_hilbertProjection (allocSimplex N K)
        (allocSimplex_nonempty hK) (isClosed_allocSimplex N K).isComplete
        (convex_allocSimplex N K)).dist_le_mul
        (A k + γ k • weightedGradEstDist P P_hat (A k) (X_hat k)) (A k)
      rw [GameTheory.hilbertProjection_eq_self (allocSimplex_nonempty hK)
        (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) hAk_mem,
        NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hγk.le] at hlip
      calc
        ‖A (k + 1) - A k‖ ≤ γ k * ‖weightedGradEstDist P P_hat (A k) (X_hat k)‖ := hlip
        _ ≤ γ k * C_w :=
            mul_le_mul_of_nonneg_left (hCw (A k) hAk_mem (X_hat k)) hγk.le
        _ = C_w * γ k := mul_comm _ _
    refine ⟨A (k + 1), ?_, -expectedGradientDist P (A (k + 1)) + -Z k, hw_exact_mem, ?_⟩
    · have htri := dist_triangle (A (k + 1)) (A k) (z k)
      simp only [dist_eq_norm] at htri ⊢
      have hzk_sub : A k - z k = -R k := by dsimp [z]; abel
      rw [hzk_sub, norm_neg] at htri
      have hL_nonneg : 0 ≤ L * C_w * γ k := by positivity
      dsimp only [δ_enl]
      linarith
    · rw [dist_eq_norm]
      have hdiff_u :
          u k - (-expectedGradientDist P (A (k + 1)) + -Z k) =
            expectedGradientDist P (A (k + 1)) - expectedGradientDist P (A k) := by
        dsimp only [u]; abel
      rw [hdiff_u]
      have hR_nonneg : 0 ≤ C_w * γ k + ‖R k‖ := by positivity
      have hlip_g := (hL (A (k + 1)) hAk1_mem (A k) hAk_mem).trans
        (mul_le_mul_of_nonneg_left hstep_dist hL0)
      dsimp only [δ_enl]
      linarith

private lemma exists_dual_window_lyapunov_drop_of_tendsto_weightedNoiseSum {N K : ℕ} (hK : 0 < K)
    {P P_hat : ActivityProfile N → ℝ} (hw : IsFiniteImportanceWeightDist P P_hat)
    {A₀ : AllocMatrix N K} (hA₀ : A₀ ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_div : ¬ Summable γ)
    (hγ_zero : Tendsto γ atTop (𝓝 0)) (X_hat : ℕ → ActivityProfile N) {s : AllocMatrix N K}
    (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      γ k • weightedNoiseIncrementDist P P_hat
        (sgaWeightedIterDist hK P P_hat A₀ γ X_hat k) (X_hat k)) atTop (𝓝 s))
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ {ε₂ ρ : ℝ}, 0 < ε₂ → 0 < ρ →
      ∃ (σ₂ : ℝ) (N₀ : ℕ), 0 < σ₂ ∧
        let A' : ℕ → AllocMatrix N K :=
          fun j ↦ sgaWeightedIterDist hK P P_hat A₀ γ X_hat (N₀ + j)
        let γ' : ℕ → ℝ := fun j ↦ γ (N₀ + j)
        let idx : ℝ → ℕ := ProbabilityTheory.stepClockIndex γ'
        let Ψ : AllocMatrix N K → ℝ := fun A ↦ -expectedThroughputDist P A
        ∀ t ≥ (0 : ℝ),
          (∀ w ∈ Set.Icc (0 : ℝ) 4, Ψ (A' (idx (t + w))) ≤ Ψ (A' (idx t)) + 2 * ρ) ∧
          ((∃ s_t ∈ Set.Icc t (t + 3),
              ε₁ ≤ Metric.infDist (A' (idx s_t)) (stationaryAllocSetDist (K := K) P)) →
            Ψ (A' (idx (t + 4))) ≤ Ψ (A' (idx t)) - σ₁ / 2) ∧
          ((∃ s_t ∈ Set.Icc t (t + 3),
              ε₂ ≤ Metric.infDist (A' (idx s_t)) (stationaryAllocSetDist (K := K) P)) →
            Ψ (A' (idx (t + 4))) ≤ Ψ (A' (idx t)) - σ₂ / 2) := by
  obtain ⟨C_w, z, u, R, δ_enl, _, hR_zero, hδ_zero, hz_eq, hz_step, hu_pert⟩ :=
    perturbed_trajectory_of_tendsto_weightedNoiseSum hK hw hA₀ hγ_pos hγ_zero X_hat hs
  let A := sgaWeightedIterDist hK P P_hat A₀ γ X_hat
  let H := projectedThroughputInclusion (K := K) P (2 * C_w)
  let S₀ := allocSimplex N K
  let S := stationaryAllocSetDist (K := K) P
  let Ψ : AllocMatrix N K → ℝ := fun A ↦ -expectedThroughputDist P A
  have hH : ODE.IsMarchaudMap H := isMarchaudMap_projectedThroughputInclusion P (by positivity)
  have hLyap :=
    isDiffInclusionLyapunovOn_neg_expectedThroughputDist (K := K) (M₀ := 2 * C_w) P (by positivity)
  obtain ⟨σ₁, hσ₁, hdrop₁⟩ :=
    ODE.exists_pos_lyapunov_drop_on_compact hH (isCompact_allocSimplex N K)
      Subset.rfl hLyap (stationaryAllocSetDist_nonempty_and_isClosed hK P).1 (half_pos hε₁)
  refine ⟨σ₁, hσ₁, fun {ε₂ ρ} hε₂ hρ ↦ ?_⟩
  obtain ⟨σ₂, hσ₂, hdrop₂⟩ :=
    ODE.exists_pos_lyapunov_drop_on_compact hH (isCompact_allocSimplex N K)
      Subset.rfl hLyap (stationaryAllocSetDist_nonempty_and_isClosed hK P).1 (half_pos hε₂)
  have hΨ_unif : UniformContinuousOn Ψ S₀ :=
    (isCompact_allocSimplex N K).uniformContinuousOn_of_continuous
      ((continuous_expectedThroughputDist P).neg : Continuous Ψ).continuousOn
  obtain ⟨η_Ψ, hηΨ, hηΨ_bd⟩ := Metric.uniformContinuousOn_iff.mp hΨ_unif
    (min ρ (min (σ₁ / 4) (σ₂ / 4))) (lt_min hρ (lt_min (by positivity) (by positivity)))
  let η_track : ℝ := min (η_Ψ / 2) (min (ε₁ / 4) (ε₂ / 4))
  have hη_track : 0 < η_track := lt_min (half_pos hηΨ) (lt_min (by positivity) (by positivity))
  obtain ⟨ε_ap, hε_ap, δ_ap, hδ_ap, r_ap, hr_ap, happrox⟩ :=
    exists_stepsize_approx_diffInclusionSolOn_in_allocSimplex hK (M₀ := 2 * C_w) P (by positivity)
      (T := 6) (by norm_num) (half_pos hη_track)
  obtain ⟨ρ₀, hρ₀, M_H, _, hM_nhds⟩ :=
    hH.isLocallyBounded.exists_nhds_bound_on_isCompact (isCompact_allocSimplex N K).cthickening
  let M_u : ℝ := M_H + ρ₀ + 1
  have hMu_pos : 0 < M_u := by positivity
  let ε_ub : ℝ := min ε_ap (min (1 / 2) (η_track / (8 * M_u)))
  let δ_ub : ℝ := min δ_ap (min 1 ρ₀)
  let r_ub : ℝ := min r_ap (min 1 (η_track / 8))
  have hε_ub : 0 < ε_ub := lt_min hε_ap (lt_min (by norm_num) (by positivity))
  have hδ_ub : 0 < δ_ub := lt_min hδ_ap (lt_min zero_lt_one hρ₀)
  have hr_ub : 0 < r_ub := lt_min hr_ap (lt_min zero_lt_one (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((hγ_zero.eventually (Iic_mem_nhds hε_ub)).and
      (hδ_zero.eventually (Iic_mem_nhds hδ_ub))).and
      (hR_zero.norm.eventually (Iic_mem_nhds (by simpa only [norm_zero] using hr_ub))))
  refine ⟨σ₂, N₀, hσ₂, ?_⟩
  dsimp only
  let A' : ℕ → AllocMatrix N K := fun j ↦ A (N₀ + j)
  let z' : ℕ → AllocMatrix N K := fun j ↦ z (N₀ + j)
  let u' : ℕ → AllocMatrix N K := fun j ↦ u (N₀ + j)
  let R' : ℕ → AllocMatrix N K := fun j ↦ R (N₀ + j)
  let γ' : ℕ → ℝ := fun j ↦ γ (N₀ + j)
  let idx : ℝ → ℕ := ProbabilityTheory.stepClockIndex γ'
  have hγ'_pos : ∀ j, 0 < γ' j := fun j ↦ hγ_pos (N₀ + j)
  have hγ'_div : ¬ Summable γ' := fun hsum ↦
    hγ_div ((summable_nat_add_iff N₀).mp (by simpa only [γ', Nat.add_comm N₀] using hsum))
  have hγ'_le : ∀ j, γ' j ≤ ε_ub := fun j ↦ (hN₀ (N₀ + j) (Nat.le_add_right N₀ j)).1.1
  have hR'_le : ∀ j, ‖R' j‖ ≤ r_ub := fun j ↦ (hN₀ (N₀ + j) (Nat.le_add_right N₀ j)).2
  have hA'_mem : ∀ j, A' j ∈ S₀ := fun j ↦
    sgaWeightedIterDist_mem_allocSimplex hK P P_hat hA₀ γ X_hat (N₀ + j)
  have hstep' : ∀ j, z' (j + 1) = z' j - γ' j • u' j := fun j ↦ by
    dsimp only [z', u', γ']
    rw [show N₀ + (j + 1) = (N₀ + j) + 1 by omega]
    exact hz_step (N₀ + j)
  have hz'_inf : ∀ j, Metric.infDist (z' j) S₀ ≤ r_ub := fun j ↦ by
    calc
      Metric.infDist (z' j) S₀ ≤ dist (z' j) (A' j) := Metric.infDist_le_dist_of_mem (hA'_mem j)
      _ = ‖R' j‖ := by
          dsimp only [z', A', R']
          rw [dist_eq_norm, hz_eq (N₀ + j), add_sub_cancel_left]
      _ ≤ r_ub := hR'_le j
  have hu'_pert : ∀ j, u' j ∈ ODE.setValuedEnlargement H δ_ub (z' j) := fun j ↦
    ODE.setValuedEnlargement_mono (hN₀ (N₀ + j) (Nat.le_add_right N₀ j)).1.2 _
      (hu_pert (N₀ + j))
  have hu'_norm : ∀ j, ‖u' j‖ ≤ M_u := fun j ↦ by
    obtain ⟨y, hy, w, hw, hdw⟩ := hu'_pert j
    have hwM : ‖w‖ ≤ M_H := hM_nhds (z' j)
      (mem_cthickening_one_of_infDist_le (allocSimplex_nonempty hK)
        (((hz'_inf j : Metric.infDist (z' j) (allocSimplex N K) ≤ r_ub).trans
          ((min_le_right _ _).trans (min_le_left _ _)))) le_rfl)
      y (hy.trans ((min_le_right _ _).trans (min_le_right _ _))) w hw
    have hsub_w : ‖u' j - w‖ ≤ ρ₀ := by
      rw [← dist_eq_norm]
      exact hdw.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hnorm_u : ‖u' j‖ ≤ M_H + ρ₀ := by linarith [norm_sub_norm_le (u' j) w]
    dsimp only [M_u]
    linarith
  have hnode_close : ∀ r ≥ (0 : ℝ),
      dist (ProbabilityTheory.interpolatedPath γ' z' r) (z' (idx r)) < η_track / 4 := by
    intro r hr
    set k := idx r
    have hcell : r ∈ Set.Icc (ProbabilityTheory.stepClock γ' k)
        (ProbabilityTheory.stepClock γ' (k + 1)) := by
      rcases eq_or_lt_of_le hr with rfl | hpos_r
      · dsimp only [k, idx]
        simp [ProbabilityTheory.stepClock_succ, (hγ'_pos 0).le]
      · exact ⟨(ProbabilityTheory.stepClockIndex_spec hγ'_pos hγ'_div hpos_r).1,
          (ProbabilityTheory.stepClockIndex_spec hγ'_pos hγ'_div hpos_r).2.le⟩
    rw [dist_eq_norm]
    calc
      ‖ProbabilityTheory.interpolatedPath γ' z' r - z' k‖
        ≤ ‖z' (k + 1) - z' k‖ := ProbabilityTheory.norm_interpolatedPath_sub_le hγ'_pos z' hcell
      _ = γ' k * ‖u' k‖ := by
          rw [hstep' k, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (hγ'_pos k).le]
      _ ≤ (η_track / (8 * M_u)) * M_u :=
          mul_le_mul ((hγ'_le k).trans ((min_le_right _ _).trans (min_le_right _ _)))
            (hu'_norm k) (norm_nonneg _) (by positivity)
      _ = η_track / 8 := by field_simp [hMu_pos.ne']
      _ < η_track / 4 := by linarith
  intro t ht
  set k₀ := idx t
  set τ := t - ProbabilityTheory.stepClock γ' k₀
  have hcell_t : t ∈ Set.Icc (ProbabilityTheory.stepClock γ' k₀)
      (ProbabilityTheory.stepClock γ' (k₀ + 1)) := by
    rcases eq_or_lt_of_le ht with rfl | hpos_t
    · dsimp only [k₀, idx]
      simp [ProbabilityTheory.stepClock_succ, (hγ'_pos 0).le]
    · exact ⟨(ProbabilityTheory.stepClockIndex_spec hγ'_pos hγ'_div hpos_t).1,
        (ProbabilityTheory.stepClockIndex_spec hγ'_pos hγ'_div hpos_t).2.le⟩
  have hτ_nn : 0 ≤ τ := sub_nonneg.mpr hcell_t.1
  have hτ_le : τ ≤ 1 / 2 := by
    have h1 : t - ProbabilityTheory.stepClock γ' k₀ ≤ γ' k₀ := by
      have := hcell_t.2; rw [ProbabilityTheory.stepClock_succ] at this; linarith
    exact h1.trans ((hγ'_le k₀).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨γ_sol, hγ_sol, hγ_S₀, hγ_close⟩ := happrox
    (fun j ↦ z' (k₀ + j)) (fun j ↦ u' (k₀ + j)) (fun j ↦ γ' (k₀ + j))
    (fun j ↦ hγ'_pos (k₀ + j))
    (fun hsum ↦ hγ'_div ((summable_nat_add_iff k₀).mp (by simpa only [Nat.add_comm k₀] using hsum)))
    (fun j ↦ (hγ'_le (k₀ + j)).trans (min_le_left _ _))
    (fun j ↦ by rw [show k₀ + (j + 1) = (k₀ + j) + 1 by omega]; exact hstep' (k₀ + j))
    (fun j ↦ (hz'_inf (k₀ + j)).trans (min_le_left _ _))
    (fun j ↦ ODE.setValuedEnlargement_mono (min_le_left _ _) _ (hu'_pert (k₀ + j)))
  have hshift_path : ∀ w ≥ (0 : ℝ),
      ProbabilityTheory.interpolatedPath (fun j ↦ γ' (k₀ + j)) (fun j ↦ z' (k₀ + j)) w =
        ProbabilityTheory.interpolatedPath γ' z' (ProbabilityTheory.stepClock γ' k₀ + w) := by
    intro w hw
    have hclk_add : ∀ j,
        ProbabilityTheory.stepClock (fun i ↦ γ' (k₀ + i)) j =
          ProbabilityTheory.stepClock γ' (k₀ + j) - ProbabilityTheory.stepClock γ' k₀ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [ProbabilityTheory.stepClock_succ, ih,
          show k₀ + (j + 1) = (k₀ + j) + 1 by omega, ProbabilityTheory.stepClock_succ]
        ring
    rcases eq_or_lt_of_le hw with rfl | hw_pos
    · simp [ProbabilityTheory.interpolatedPath_stepClock hγ'_pos]
    · have hdiv_k₀ : ¬ Summable (fun j ↦ γ' (k₀ + j)) := fun hsum ↦
        hγ'_div ((summable_nat_add_iff k₀).mp (by simpa only [Nat.add_comm k₀] using hsum))
      obtain ⟨hle_w, hlt_w⟩ :=
        ProbabilityTheory.stepClockIndex_spec (fun j ↦ hγ'_pos (k₀ + j)) hdiv_k₀ hw_pos
      set j := ProbabilityTheory.stepClockIndex (fun i ↦ γ' (k₀ + i)) w
      have hmem :
          ProbabilityTheory.stepClock γ' k₀ + w ∈
            Set.Icc (ProbabilityTheory.stepClock γ' (k₀ + j))
              (ProbabilityTheory.stepClock γ' (k₀ + j + 1)) := by
        have h1 := hclk_add j
        have h2 := hclk_add (j + 1)
        rw [show k₀ + (j + 1) = k₀ + j + 1 by omega] at h2
        exact ⟨by linarith, by linarith⟩
      rw [ProbabilityTheory.interpolatedPath_eq_on_Icc (fun i ↦ hγ'_pos (k₀ + i)) _
          ⟨hle_w, hlt_w.le⟩,
        ProbabilityTheory.interpolatedPath_eq_on_Icc hγ'_pos _ hmem,
        hclk_add j, show k₀ + (j + 1) = k₀ + j + 1 by omega]
      congr 2
      ring
  have hclose_w : ∀ w ∈ Set.Icc (0 : ℝ) 4,
      dist (A' (idx (t + w))) (γ_sol (τ + w)) < η_track := fun w hw ↦ by
    have hτw : τ + w ∈ Set.Icc (0 : ℝ) 6 := ⟨by linarith [hw.1], by linarith [hw.2, hτ_le]⟩
    have h1 := hγ_close (τ + w) hτw
    rw [hshift_path (τ + w) hτw.1,
      show ProbabilityTheory.stepClock γ' k₀ + (τ + w) = t + w by dsimp [τ]; ring] at h1
    have h2 := hnode_close (t + w) (by linarith [hw.1])
    rw [dist_comm] at h2
    have h3 : dist (A' (idx (t + w))) (z' (idx (t + w))) ≤ η_track / 8 := by
      rw [dist_eq_norm]
      have hsub : A' (idx (t + w)) - z' (idx (t + w)) = -R' (idx (t + w)) := by
        dsimp [A', z']; rw [hz_eq]; abel
      rw [hsub, norm_neg]
      exact (hR'_le _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith [dist_triangle (A' (idx (t + w))) (z' (idx (t + w))) (γ_sol (τ + w)),
      dist_triangle (z' (idx (t + w)))
        (ProbabilityTheory.interpolatedPath γ' z' (t + w)) (γ_sol (τ + w))]
  have hΨ_close : ∀ w ∈ Set.Icc (0 : ℝ) 4,
      |Ψ (A' (idx (t + w))) - Ψ (γ_sol (τ + w))| < min ρ (min (σ₁ / 4) (σ₂ / 4)) := fun w hw ↦ by
    have hlt : dist (A' (idx (t + w))) (γ_sol (τ + w)) < η_Ψ :=
      (hclose_w w hw).trans_le ((min_le_left _ _).trans (half_lt_self hηΨ).le)
    have hτw : τ + w ∈ Set.Icc (0 : ℝ) 6 := ⟨by linarith [hw.1], by linarith [hw.2, hτ_le]⟩
    simpa only [Real.dist_eq] using hηΨ_bd _ (hA'_mem _) _ (hγ_S₀ _ hτw) hlt
  have hΨ_0 := hΨ_close 0 ⟨le_rfl, by norm_num⟩
  have hΨ_4 := hΨ_close 4 ⟨by norm_num, le_rfl⟩
  rw [add_zero, add_zero] at hΨ_0
  have hanti : ∀ (s₁ s₂ : ℝ), 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 6 → Ψ (γ_sol s₂) ≤ Ψ (γ_sol s₁) :=
    fun s₁ s₂ hs₁ h12 hs₂ ↦ hLyap.antitone hγ_sol hγ_S₀ hs₁ h12 hs₂
  have hdrop_any : ∀ {ε_k σ_k : ℝ},
      (∀ γ_sub : ℝ → AllocMatrix N K, ODE.IsDiffInclusionSolOn H 1 γ_sub →
        (∀ r ∈ Set.Icc (0 : ℝ) 1, γ_sub r ∈ S₀) →
        ε_k / 2 ≤ Metric.infDist (γ_sub 0) S → Ψ (γ_sub 1) ≤ Ψ (γ_sub 0) - σ_k) →
      (∀ w ∈ Set.Icc (0 : ℝ) 4,
        |Ψ (A' (idx (t + w))) - Ψ (γ_sol (τ + w))| < σ_k / 4) →
      η_track ≤ ε_k / 4 →
      (∃ s_t ∈ Set.Icc t (t + 3), ε_k ≤ Metric.infDist (A' (idx s_t)) S) →
      Ψ (A' (idx (t + 4))) ≤ Ψ (A' (idx t)) - σ_k / 2 := by
    rintro ε_k σ_k hdrop_k hb_k hη_k ⟨s_t, hs_t, hinf_s⟩
    let w := s_t - t
    have hw : w ∈ Set.Icc (0 : ℝ) 3 := ⟨sub_nonneg.mpr hs_t.1, by linarith [hs_t.2]⟩
    have hinf_γ : ε_k / 2 ≤ Metric.infDist (γ_sol (τ + w)) S := by
      have htri :=
        Metric.infDist_le_infDist_add_dist (x := A' (idx s_t)) (y := γ_sol (τ + w)) (s := S)
      have hcl := hclose_w w ⟨hw.1, hw.2.trans (by norm_num)⟩
      rw [add_sub_cancel] at hcl
      linarith
    have hshift_sol : ODE.IsDiffInclusionSolOn H 1 (fun r ↦ γ_sol (r + (τ + w))) :=
      (hγ_sol.mono (by linarith [hτ_nn, hw.1]) (by linarith [hτ_le, hw.2])).shift
        (by linarith [hτ_nn, hw.1]) zero_le_one
    have hdrop_w := hdrop_k (fun r ↦ γ_sol (r + (τ + w))) hshift_sol
      (fun r hr ↦ hγ_S₀ _ ⟨by linarith [hr.1, hw.1, hτ_nn], by linarith [hr.2, hw.2, hτ_le]⟩)
      (by simpa using hinf_γ)
    simp only [zero_add] at hdrop_w
    have hdec1 := hanti τ (τ + w) hτ_nn (by linarith [hw.1]) (by linarith [hw.2, hτ_le])
    have hdec2 :=
      hanti (1 + (τ + w)) (τ + 4) (by linarith [hτ_nn, hw.1]) (by linarith [hw.2])
        (by linarith [hτ_le])
    have hb0 := hb_k 0 ⟨le_rfl, by norm_num⟩
    have hb4 := hb_k 4 ⟨by norm_num, le_rfl⟩
    rw [add_zero, add_zero] at hb0
    linarith [(abs_lt.mp hb0).1, (abs_lt.mp hb4).2]
  refine ⟨fun w hw ↦ ?_, ?_, ?_⟩
  · have hγ_dec := hanti τ (τ + w) hτ_nn (by linarith [hw.1]) (by linarith [hw.2, hτ_le])
    have hb0 : |Ψ (A' (idx t)) - Ψ (γ_sol τ)| < ρ := hΨ_0.trans_le (min_le_left _ _)
    have hbw : |Ψ (A' (idx (t + w))) - Ψ (γ_sol (τ + w))| < ρ :=
      (hΨ_close w hw).trans_le (min_le_left _ _)
    linarith [(abs_lt.mp hb0).1, (abs_lt.mp hbw).2]
  · exact hdrop_any hdrop₁
      (fun w hw ↦ (hΨ_close w hw).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans (min_le_left _ _))
  · exact hdrop_any hdrop₂
      (fun w hw ↦ (hΨ_close w hw).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans (min_le_right _ _))

/-- **Pathwise subsequential convergence** (Appendix A): on any sample path where the weighted
martingale-difference series converges and the Robbins–Monro step sizes satisfy $\gamma^t > 0$,
$\gamma^t \to 0$, and $\sum_t \gamma^t = \infty$, the Algorithm 3 iterates admit a convergent
subsequence whose limit belongs to `stationaryAllocSetDist P`. -/
theorem exists_subseq_tendsto_stationaryAllocSetDist_of_tendsto_weightedNoiseSum {N K : ℕ}
    (hK : 0 < K) {P P_hat : ActivityProfile N → ℝ} (hw : IsFiniteImportanceWeightDist P P_hat)
    {A₀ : AllocMatrix N K} (hA₀ : A₀ ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_div : ¬ Summable γ)
    (hγ_zero : Tendsto γ atTop (𝓝 0)) (X_hat : ℕ → ActivityProfile N) {s : AllocMatrix N K}
    (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      γ k • weightedNoiseIncrementDist P P_hat
        (sgaWeightedIterDist hK P P_hat A₀ γ X_hat k) (X_hat k)) atTop (𝓝 s)) :
    ∃ (φ : ℕ → ℕ) (A_star : AllocMatrix N K), StrictMono φ ∧
      A_star ∈ stationaryAllocSetDist (K := K) P ∧
      Tendsto (fun m ↦ sgaWeightedIterDist hK P P_hat A₀ γ X_hat (φ m)) atTop (𝓝 A_star) := by
  let A := sgaWeightedIterDist hK P P_hat A₀ γ X_hat
  let S := stationaryAllocSetDist (K := K) P
  let Ψ : AllocMatrix N K → ℝ := fun B ↦ -expectedThroughputDist P B
  by_contra hno_sub
  have hex_far : ∃ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ε ≤ Metric.infDist (A k) S := by
    by_contra hnear
    push Not at hnear
    have hex_seq : ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ Metric.infDist (A k) S < 1 / ((m : ℝ) + 1) :=
      fun m ↦ hnear (1 / ((m : ℝ) + 1)) (by positivity) m
    choose k_raw hk_ge hk_dist using hex_seq
    let ψ : ℕ → ℕ := Nat.rec (k_raw 0) fun m prev ↦ k_raw (prev + 1)
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_succ_le (hk_ge (ψ m + 1))
    have hψ_dist : ∀ m : ℕ, Metric.infDist (A (ψ m)) S < 1 / ((m : ℝ) + 1) := by
      intro m
      cases m with
      | zero => exact hk_dist 0
      | succ m =>
        refine (hk_dist (ψ m + 1)).trans_le ?_
        have hle : ((m + 1 : ℕ) : ℝ) + 1 ≤ ((ψ m + 1 : ℕ) : ℝ) + 1 := by
          have hm : m ≤ ψ m := hψ_mono.id_le m
          exact_mod_cast (by omega : m + 1 + 1 ≤ ψ m + 1 + 1)
        exact one_div_le_one_div_of_le (by positivity) hle
    obtain ⟨A_star, _, σ, hσ_mono, hA_lim⟩ :=
      (isCompact_allocSimplex N K).tendsto_subseq
        (fun m ↦ sgaWeightedIterDist_mem_allocSimplex hK P P_hat hA₀ γ X_hat (ψ m))
    have hinf_zero : Metric.infDist A_star S = 0 :=
      le_antisymm
        (le_of_tendsto_of_tendsto
          ((Metric.continuous_infDist_pt S).continuousAt.tendsto.comp hA_lim)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_mono.tendsto_atTop)
          (Eventually.of_forall fun m ↦ (hψ_dist (σ m)).le))
        Metric.infDist_nonneg
    have hA_star_S : A_star ∈ S :=
      ((stationaryAllocSetDist_nonempty_and_isClosed hK P).2.mem_iff_infDist_zero
        (stationaryAllocSetDist_nonempty_and_isClosed hK P).1).mpr hinf_zero
    exact hno_sub ⟨ψ ∘ σ, A_star, hψ_mono.comp hσ_mono, hA_star_S, hA_lim⟩
  obtain ⟨ε, hε, K₀, hfar⟩ := hex_far
  obtain ⟨σ, hσ, hdual⟩ := exists_dual_window_lyapunov_drop_of_tendsto_weightedNoiseSum
    hK hw hA₀ hγ_pos hγ_div hγ_zero X_hat hs hε
  obtain ⟨_, N₀, _, hwin⟩ := hdual hε zero_lt_one
  let A' : ℕ → AllocMatrix N K := fun j ↦ A (N₀ + j)
  let γ' : ℕ → ℝ := fun j ↦ γ (N₀ + j)
  let idx : ℝ → ℕ := ProbabilityTheory.stepClockIndex γ'
  have hγ'_pos : ∀ j, 0 < γ' j := fun j ↦ hγ_pos (N₀ + j)
  have hγ'_div : ¬ Summable γ' := fun hsum ↦
    hγ_div ((summable_nat_add_iff N₀).mp (by simpa only [γ', Nat.add_comm N₀] using hsum))
  have hidx_ge : ∀ t ≥ ProbabilityTheory.stepClock γ' K₀, K₀ ≤ idx t := by
    intro t ht
    by_contra hlt
    push Not at hlt
    have hpos_t : 0 < t := by
      have h0 : ProbabilityTheory.stepClock γ' 0 < ProbabilityTheory.stepClock γ' K₀ :=
        ProbabilityTheory.stepClock_strictMono hγ'_pos (show 0 < K₀ by omega)
      rw [ProbabilityTheory.stepClock_zero] at h0
      exact lt_of_lt_of_le h0 ht
    have hspec := (ProbabilityTheory.stepClockIndex_spec hγ'_pos hγ'_div hpos_t).2
    have hle_clk :=
      (ProbabilityTheory.stepClock_strictMono hγ'_pos).monotone (Nat.succ_le_of_lt hlt)
    linarith
  set T₀ : ℝ := ProbabilityTheory.stepClock γ' K₀
  have hT₀_nn : 0 ≤ T₀ := ProbabilityTheory.stepClock_nonneg (fun j ↦ (hγ'_pos j).le) K₀
  have hdrop_n :
      ∀ n : ℕ, Ψ (A' (idx (T₀ + 4 * (n : ℝ)))) ≤ Ψ (A' (idx T₀)) - (n : ℝ) * (σ / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have ht_nn : 0 ≤ T₀ + 4 * (n : ℝ) := by positivity
      have hfar_t : ε ≤ Metric.infDist (A' (idx (T₀ + 4 * (n : ℝ)))) S :=
        hfar _ (Nat.le_add_left_of_le (hidx_ge _ (by linarith)))
      have hstep := (hwin (T₀ + 4 * (n : ℝ)) ht_nn).2.1
        ⟨T₀ + 4 * (n : ℝ), ⟨le_rfl, by linarith⟩, hfar_t⟩
      rw [show T₀ + 4 * ((n + 1 : ℕ) : ℝ) = (T₀ + 4 * (n : ℝ)) + 4 by push_cast; ring,
        Nat.cast_add, Nat.cast_one]
      linarith
  obtain ⟨c_min, hc_min⟩ := (isCompact_allocSimplex N K).exists_isMinOn
    (allocSimplex_nonempty hK) (continuous_expectedThroughputDist P).neg.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt ((Ψ (A' (idx T₀)) - Ψ c_min) / (σ / 2))
  have hmul := (div_lt_iff₀ (half_pos hσ)).mp hn
  have hbd_n : Ψ c_min ≤ Ψ (A' (idx (T₀ + 4 * (n : ℝ)))) :=
    hc_min.2 (sgaWeightedIterDist_mem_allocSimplex hK P P_hat hA₀ γ X_hat _)
  linarith [hdrop_n n]

/-- **Unconditional pathwise convergence to the stationary set** (Appendix A): on any sample path
where the weighted martingale-difference series converges, $\lim_{t \to \infty}
\mathrm{dist}(\mathbf{A}^t, \mathcal{S}(P)) = 0$ holds unconditionally (since $T(\cdot; P)$
automatically takes finitely many values on the semialgebraic stationary set $\mathcal{S}(P)$ by
`finite_expectedThroughputDist_image_stationaryAllocSetDist`). -/
theorem tendsto_infDist_stationaryAllocSetDist_of_tendsto_weightedNoiseSum {N K : ℕ}
    (hK : 0 < K) {P P_hat : ActivityProfile N → ℝ} (hw : IsFiniteImportanceWeightDist P P_hat)
    {A₀ : AllocMatrix N K} (hA₀ : A₀ ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_div : ¬ Summable γ)
    (hγ_zero : Tendsto γ atTop (𝓝 0)) (X_hat : ℕ → ActivityProfile N)
    {s : AllocMatrix N K}
    (hs : Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      γ k • weightedNoiseIncrementDist P P_hat
        (sgaWeightedIterDist hK P P_hat A₀ γ X_hat k) (X_hat k)) atTop (𝓝 s)) :
    Tendsto (fun k ↦ Metric.infDist (sgaWeightedIterDist hK P P_hat A₀ γ X_hat k)
      (stationaryAllocSetDist (K := K) P)) atTop (𝓝 0) := by
  classical
  let A := sgaWeightedIterDist hK P P_hat A₀ γ X_hat
  let S₀ := allocSimplex N K
  let S := stationaryAllocSetDist (K := K) P
  let Ψ : AllocMatrix N K → ℝ := fun B ↦ -expectedThroughputDist P B
  have hfin : (expectedThroughputDist P '' S).Finite :=
    finite_expectedThroughputDist_image_stationaryAllocSetDist N K P
  have hfin_Ψ : (Ψ '' S).Finite := by
    have heq : Ψ '' S = Neg.neg '' (expectedThroughputDist P '' S) := by
      ext y; simp [Ψ, neg_eq_iff_eq_neg]
    rw [heq]
    exact hfin.image Neg.neg
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L : Finset ℝ := hfin_Ψ.toFinset
  have hmem_L : ∀ v, v ∈ L ↔ v ∈ Ψ '' S := fun _ ↦ hfin_Ψ.mem_toFinset
  let gaps : Finset ℝ := ((L ×ˢ L).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ |p.1 - p.2|)
  let gap : ℝ := if hg : gaps.Nonempty then gaps.min' hg else 1
  have hgap_pos : 0 < gap := by
    dsimp only [gap]; split_ifs with hg
    · rw [Finset.lt_min'_iff]; intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
    · exact zero_lt_one
  have hgap_le : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → gap ≤ |a - b| := fun a ha b hb hab ↦ by
    have hmem : |a - b| ∈ gaps := Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    simpa only [gap, dite_eq_left (show gaps.Nonempty from ⟨|a - b|, hmem⟩)] using
      Finset.min'_le gaps _ hmem
  obtain ⟨σ₁, hσ₁, hdual⟩ := exists_dual_window_lyapunov_drop_of_tendsto_weightedNoiseSum
    hK hw hA₀ hγ_pos hγ_div hγ_zero X_hat hs (half_pos hε)
  let r : ℝ := min (σ₁ / 8) (gap / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have h8r : 8 * r ≤ σ₁ := by linarith [min_le_left (σ₁ / 8) (gap / 4)]
  have h4r_gap : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → 4 * r ≤ |a - b| := fun a ha b hb hab ↦ by
    linarith [min_le_right (σ₁ / 8) (gap / 4), hgap_le a ha b hb hab]
  let ρ : ℝ := r / 16
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hδA_ex : ∃ δ_A > (0 : ℝ),
      ∀ x ∈ S₀, Metric.infDist x S < δ_A → ∃ v ∈ L, |Ψ x - v| < r / 4 := by
    by_contra hno; push Not at hno
    choose xs hxs_S₀ hxs_dist hxs_far using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨x, hxS₀, φ, hφ_mono, hx_lim⟩ := (isCompact_allocSimplex N K).tendsto_subseq hxs_S₀
    have hinf_zero : Metric.infDist x S = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto
        ((Metric.continuous_infDist_pt S).continuousAt.tendsto.comp hx_lim)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
        (Eventually.of_forall fun n ↦ (hxs_dist (φ n)).le))
        Metric.infDist_nonneg
    have hx_S : x ∈ S :=
      ((stationaryAllocSetDist_nonempty_and_isClosed hK P).2.mem_iff_infDist_zero
        (stationaryAllocSetDist_nonempty_and_isClosed hK P).1).mpr hinf_zero
    have hΨx_L : Ψ x ∈ L := (hmem_L _).mpr ⟨x, hx_S, rfl⟩
    have hΨ_lim := ((continuous_expectedThroughputDist P).neg.continuousAt.tendsto).comp hx_lim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hΨ_lim (r / 4) (by positivity)
    have hlt := hN N le_rfl; rw [Real.dist_eq] at hlt
    change |Ψ (xs (φ N)) - Ψ x| < r / 4 at hlt
    linarith [hxs_far (φ N) (Ψ x) hΨx_L]
  obtain ⟨δ_A, hδA_pos, hδA_val⟩ := hδA_ex
  obtain ⟨σ₂, N₀, hσ₂, hwin⟩ := hdual hδA_pos hρ_pos
  let A' : ℕ → AllocMatrix N K := fun j ↦ A (N₀ + j)
  let γ' : ℕ → ℝ := fun j ↦ γ (N₀ + j)
  let idx : ℝ → ℕ := ProbabilityTheory.stepClockIndex γ'
  change ∀ t ≥ (0 : ℝ),
    (∀ w ∈ Set.Icc (0 : ℝ) 4, Ψ (A' (idx (t + w))) ≤ Ψ (A' (idx t)) + 2 * ρ) ∧
    ((∃ s_t ∈ Set.Icc t (t + 3), ε / 2 ≤ Metric.infDist (A' (idx s_t)) S) →
      Ψ (A' (idx (t + 4))) ≤ Ψ (A' (idx t)) - σ₁ / 2) ∧
    ((∃ s_t ∈ Set.Icc t (t + 3), δ_A ≤ Metric.infDist (A' (idx s_t)) S) →
      Ψ (A' (idx (t + 4))) ≤ Ψ (A' (idx t)) - σ₂ / 2) at hwin
  have hγ'_pos : ∀ j, 0 < γ' j := fun j ↦ hγ_pos (N₀ + j)
  have hγ'_div : ¬ Summable γ' := fun hsum ↦
    hγ_div ((summable_nat_add_iff N₀).mp (by simpa only [γ', Nat.add_comm N₀] using hsum))
  have hA'_mem : ∀ j, A' j ∈ S₀ := fun j ↦
    sgaWeightedIterDist_mem_allocSimplex hK P P_hat hA₀ γ X_hat (N₀ + j)
  obtain ⟨c_min_pt, hc_min⟩ := (isCompact_allocSimplex N K).exists_isMinOn
    (allocSimplex_nonempty hK) (continuous_expectedThroughputDist P).neg.continuousOn
  have hgrid_ub : ∀ {n : ℕ} {v₀ : ℝ}, v₀ ∈ L →
      |Ψ (A' (idx (4 * (n : ℝ)))) - v₀| < r / 4 →
      ∀ k : ℕ, Ψ (A' (idx (4 * ((n + k : ℕ) : ℝ)))) < v₀ + 3 * r / 8 := fun {n v₀} hv₀ hn k ↦ by
    induction k with
    | zero =>
      simp only [add_zero]
      linarith [(abs_lt.mp hn).2]
    | succ k ih =>
      set t : ℝ := 4 * ((n + k : ℕ) : ℝ)
      have ht_nn : 0 ≤ t := by positivity
      have ht_succ : 4 * ((n + (k + 1) : ℕ) : ℝ) = t + 4 := by
        dsimp [t]; push_cast; ring
      rw [ht_succ]
      by_cases hfar : δ_A ≤ Metric.infDist (A' (idx t)) S
      · have hdrop := (hwin t ht_nn).2.2 ⟨t, ⟨le_rfl, by linarith⟩, hfar⟩
        linarith
      · push Not at hfar
        obtain ⟨vt, hvtL, hvt_bd⟩ := hδA_val (A' (idx t)) (hA'_mem _) hfar
        have hvt_le : vt ≤ v₀ := by
          by_contra hgt
          push Not at hgt
          have hgap_vt := h4r_gap vt hvtL v₀ hv₀ (ne_of_gt hgt)
          rw [abs_of_pos (sub_pos.mpr hgt)] at hgap_vt
          linarith [(abs_lt.mp hn).2, (abs_lt.mp hvt_bd).1]
        have hstep := (hwin t ht_nn).1 4 ⟨by norm_num, le_rfl⟩
        dsimp [ρ] at hstep
        linarith [(abs_lt.mp hvt_bd).2]
  have hgrid_mono : ∀ {n m : ℕ} {v₀ v₁ : ℝ}, n ≤ m → v₀ ∈ L → v₁ ∈ L →
      |Ψ (A' (idx (4 * (n : ℝ)))) - v₀| < r / 4 →
      |Ψ (A' (idx (4 * (m : ℝ)))) - v₁| < r / 4 → v₁ ≤ v₀ := by
    intro n m v₀ v₁ hnm hv₀ hv₁ hn hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hub := hgrid_ub hv₀ hn k
    by_contra hgt
    push Not at hgt
    have hgap_v := h4r_gap v₁ hv₁ v₀ hv₀ (ne_of_gt hgt)
    rw [abs_of_pos (sub_pos.mpr hgt)] at hgap_v
    linarith [(abs_lt.mp hm).1]
  have hreenter : ∀ n : ℕ, ∃ m ≥ n,
      Metric.infDist (A' (idx (4 * (m : ℝ)))) S < δ_A ∧
        Ψ (A' (idx (4 * (m : ℝ)))) ≤ Ψ (A' (idx (4 * (n : ℝ)))) := by
    intro n
    by_contra hno
    push Not at hno
    have hdrop_k : ∀ k : ℕ,
        Ψ (A' (idx (4 * ((n + k : ℕ) : ℝ)))) ≤ Ψ (A' (idx (4 * (n : ℝ)))) - (k : ℝ) * (σ₂ / 2) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hfar_k : δ_A ≤ Metric.infDist (A' (idx (4 * ((n + k : ℕ) : ℝ)))) S := by
          by_contra hlt
          push Not at hlt
          exact not_le.mpr (hno (n + k) (Nat.le_add_right n k) hlt)
            (ih.trans (sub_le_self _ (by positivity)))
        have hstep := (hwin (4 * ((n + k : ℕ) : ℝ)) (by positivity)).2.2
          ⟨4 * ((n + k : ℕ) : ℝ), ⟨le_rfl, by linarith⟩, hfar_k⟩
        have ht_eq : 4 * ((n + (k + 1) : ℕ) : ℝ) = 4 * ((n + k : ℕ) : ℝ) + 4 := by
          push_cast; ring
        have hk_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [ht_eq, hk_eq]
        linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((Ψ (A' (idx (4 * (n : ℝ)))) - Ψ c_min_pt) / (σ₂ / 2))
    have hmul := (div_lt_iff₀ (half_pos hσ₂)).mp hk
    have hbd : Ψ c_min_pt ≤ Ψ (A' (idx (4 * ((n + k : ℕ) : ℝ)))) :=
      hc_min.2 (hA'_mem (idx (4 * ((n + k : ℕ) : ℝ))))
    linarith [hdrop_k k]
  let V_vis : Finset ℝ := L.filter (fun v ↦
    ∃ n : ℕ, Metric.infDist (A' (idx (4 * (n : ℝ)))) S < δ_A ∧
      |Ψ (A' (idx (4 * (n : ℝ)))) - v| < r / 4)
  have hV_vis_ne : V_vis.Nonempty := by
    obtain ⟨m, _, hm_dist, _⟩ := hreenter 0
    obtain ⟨v, hvL, hv_bd⟩ := hδA_val (A' (idx (4 * (m : ℝ)))) (hA'_mem _) hm_dist
    exact ⟨v, Finset.mem_filter.mpr ⟨hvL, m, hm_dist, hv_bd⟩⟩
  let v_star : ℝ := V_vis.min' hV_vis_ne
  obtain ⟨hv_star_L, n₀, hn₀_dist, hn₀_val⟩ := Finset.mem_filter.mp (V_vis.min'_mem hV_vis_ne)
  have hstable : ∀ m ≥ n₀, Metric.infDist (A' (idx (4 * (m : ℝ)))) S < δ_A →
      |Ψ (A' (idx (4 * (m : ℝ)))) - v_star| < r / 4 := by
    intro m hm hm_dist
    obtain ⟨v₁, hv₁L, hv₁_bd⟩ := hδA_val (A' (idx (4 * (m : ℝ)))) (hA'_mem _) hm_dist
    have hv₁_min : v_star ≤ v₁ :=
      Finset.min'_le V_vis _ (Finset.mem_filter.mpr ⟨hv₁L, m, hm_dist, hv₁_bd⟩)
    have hv₁_max : v₁ ≤ v_star := hgrid_mono hm hv_star_L hv₁L hn₀_val hv₁_bd
    have heq : v₁ = v_star := le_antisymm hv₁_max hv₁_min
    rwa [← heq]
  have h_all_s : ∀ s ≥ 4 * (n₀ : ℝ), Metric.infDist (A' (idx s)) S < ε / 2 := by
    intro s hs_ge
    by_contra hs_far
    push Not at hs_far
    let n : ℕ := Nat.floor (s / 4)
    have hn_ge : n₀ ≤ n := Nat.le_floor (by linarith : (n₀ : ℝ) ≤ s / 4)
    have hn_le_s : 4 * (n : ℝ) ≤ s := by
      have := Nat.floor_le (show 0 ≤ s / 4 by linarith)
      linarith
    have hs_le_n1 : s ≤ 4 * (n : ℝ) + 4 := by
      have := Nat.lt_floor_add_one (s / 4)
      push_cast at *
      linarith
    have hub_n : Ψ (A' (idx (4 * (n : ℝ)))) < v_star + 3 * r / 8 := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn_ge
      rw [hk]
      exact hgrid_ub hv_star_L hn₀_val k
    by_cases hs3 : s ≤ 4 * (n : ℝ) + 3
    · have hdrop := (hwin (4 * (n : ℝ)) (by positivity)).2.1
        ⟨s, ⟨hn_le_s, hs3⟩, hs_far⟩
      have hm₁_low : Ψ (A' (idx (4 * ((n + 1 : ℕ) : ℝ)))) < v_star - r / 4 := by
        rw [show 4 * ((n + 1 : ℕ) : ℝ) = 4 * (n : ℝ) + 4 by push_cast; ring]
        linarith [h8r]
      obtain ⟨m₂, hm₂_ge, hm₂_dist, hm₂_le⟩ := hreenter (n + 1)
      have hm₂_st := hstable m₂ (by omega) hm₂_dist
      linarith [(abs_lt.mp hm₂_st).1]
    · push Not at hs3
      have h1 := (hwin (4 * (n : ℝ)) (by positivity)).1 1 ⟨zero_le_one, by norm_num⟩
      have hdrop := (hwin (4 * (n : ℝ) + 1) (by positivity)).2.1
        ⟨s, ⟨by linarith, by linarith⟩, hs_far⟩
      rw [show 4 * (n : ℝ) + 1 + 4 = 4 * (n : ℝ) + 5 by ring] at hdrop
      have h2 := (hwin (4 * (n : ℝ) + 5) (by positivity)).1 3 ⟨by norm_num, by norm_num⟩
      have hm₂_low : Ψ (A' (idx (4 * ((n + 2 : ℕ) : ℝ)))) < v_star - r / 4 := by
        rw [show 4 * ((n + 2 : ℕ) : ℝ) = (4 * (n : ℝ) + 5) + 3 by push_cast; ring]
        dsimp [ρ] at h1 h2
        linarith [h8r]
      obtain ⟨m₂, hm₂_ge, hm₂_dist, hm₂_le⟩ := hreenter (n + 2)
      have hm₂_st := hstable m₂ (by omega) hm₂_dist
      linarith [(abs_lt.mp hm₂_st).1]
  refine ⟨N₀ + (idx (4 * (n₀ : ℝ)) + 1), fun k hk ↦ ?_⟩
  let j : ℕ := k - N₀
  have hk_eq : k = N₀ + j := (Nat.add_sub_cancel' (by omega : N₀ ≤ k)).symm
  have hj_gt : idx (4 * (n₀ : ℝ)) < j := by omega
  let s : ℝ := ProbabilityTheory.stepClock γ' j
  have hs_ge : 4 * (n₀ : ℝ) ≤ s := by
    by_cases hn₀_zero : n₀ = 0
    · rw [hn₀_zero]
      simp [s, ProbabilityTheory.stepClock_nonneg (fun i ↦ (hγ'_pos i).le)]
    · have ht_pos : 0 < 4 * (n₀ : ℝ) := by positivity
      have hspec := (ProbabilityTheory.stepClockIndex_spec hγ'_pos hγ'_div ht_pos).2
      have hclk_le := (ProbabilityTheory.stepClock_strictMono hγ'_pos).monotone
        (Nat.succ_le_of_lt hj_gt)
      dsimp [s]
      linarith
  have hidx_s : idx s = j :=
    ProbabilityTheory.stepClockIndex_eq_of_mem_Ico hγ'_pos
      ⟨le_rfl, by rw [ProbabilityTheory.stepClock_succ]; linarith [hγ'_pos j]⟩
  have hdist_eq : Metric.infDist (A k) S = Metric.infDist (A' (idx s)) S := by
    rw [hidx_s]
    dsimp [A', j]
    rw [← hk_eq]
  rw [hdist_eq, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  linarith [h_all_s s hs_ge]

/-- Vanishing step displacement of Algorithm 3 iterates when $\gamma^t \to 0$:
$\lim_{t \to \infty} \mathrm{dist}(\mathbf{A}^{t+1}, \mathbf{A}^t) = 0$. -/
theorem tendsto_step_dist_zero_of_sgaWeightedIterDist {N K : ℕ} (hK : 0 < K)
    (P P_hat : ActivityProfile N → ℝ) {A₀ : AllocMatrix N K} (hA₀ : A₀ ∈ allocSimplex N K)
    {γ : ℕ → ℝ} (hγ_zero : Tendsto γ atTop (𝓝 0)) (X_hat : ℕ → ActivityProfile N) :
    Tendsto (fun t ↦ dist (sgaWeightedIterDist hK P P_hat A₀ γ X_hat (t + 1))
      (sgaWeightedIterDist hK P P_hat A₀ γ X_hat t)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_weightedGradEstDist_bound N K P P_hat
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun t ↦ ?_)
    (by simpa using (hγ_zero.abs.mul_const C))
  set A_t := sgaWeightedIterDist hK P P_hat A₀ γ X_hat t
  have hAt : A_t ∈ allocSimplex N K := sgaWeightedIterDist_mem_allocSimplex hK P P_hat hA₀ γ X_hat t
  have hproj_eq : GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
      (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) A_t = A_t :=
    GameTheory.hilbertProjection_eq_self (allocSimplex_nonempty hK)
      (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) hAt
  have hstep : sgaWeightedIterDist hK P P_hat A₀ γ X_hat (t + 1) =
      GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
        (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K)
        (A_t + γ t • weightedGradEstDist P P_hat A_t (X_hat t)) := by
    rw [sgaWeightedIterDist_succ, sgaWeightedStepDist_def]
  have hlip :
      dist (GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
            (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K)
            (A_t + γ t • weightedGradEstDist P P_hat A_t (X_hat t)))
          (GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
            (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) A_t) ≤
        dist (A_t + γ t • weightedGradEstDist P P_hat A_t (X_hat t)) A_t := by
    have h := (GameTheory.lipschitzWith_one_hilbertProjection (allocSimplex N K)
      (allocSimplex_nonempty hK) (isClosed_allocSimplex N K).isComplete
      (convex_allocSimplex N K)).dist_le_mul
        (A_t + γ t • weightedGradEstDist P P_hat A_t (X_hat t)) A_t
    simpa only [NNReal.coe_one, one_mul] using h
  calc
    dist (sgaWeightedIterDist hK P P_hat A₀ γ X_hat (t + 1)) A_t
      = dist (GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
          (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K)
          (A_t + γ t • weightedGradEstDist P P_hat A_t (X_hat t)))
        (GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
          (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K) A_t) := by
          rw [hstep, hproj_eq]
    _ ≤ dist (A_t + γ t • weightedGradEstDist P P_hat A_t (X_hat t)) A_t := hlip
    _ = |γ t| * ‖weightedGradEstDist P P_hat A_t (X_hat t)‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    _ ≤ |γ t| * C := mul_le_mul_of_nonneg_left (hC A_t hAt (X_hat t)) (abs_nonneg _)

end Papers.arxiv_2407_18806
