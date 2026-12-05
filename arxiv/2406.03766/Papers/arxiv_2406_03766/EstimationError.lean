module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Mohamed Seif, Michal Yemini,
   Andrea J. Goldsmith, H. Vincent Poor, "Privacy Preserving Semi-Decentralized Mean Estimation
   over Intermittently-Connected Networks", arXiv:2406.03766 (v1),
   https://arxiv.org/abs/2406.03766. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03766.SystemModel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Probability.Independence.Integration

/-!
# Estimation Error Analysis for PriCER

This module formalizes Theorem 3.1 and Appendix A of `arXiv:2406.03766v1` under standard Lean
axioms:

1. **Signal and noise decomposition (`pricerSignalEstimate`, `pricerNoiseEstimate`)**:
   pointwise decomposition and orthogonal MSE splitting (`mse_eq_tiv_add_piv`,
   `mse_eq_tiv_add_piv_of_indep`) under link-noise independence and zero-mean privacy noises.
2. **Privacy-induced variance (`piv_eq_pivUpperBound`)**: exact formula
   $\mathbb{E}[\|\text{noise term}\|^2] = \sigma_{\mathrm{pr}}^2$ under uncorrelated noises.
3. **Topology-induced variance (`tiv_eq_moment_sum`, `tiv_le_tivUpperBound`)**: exact
   second-moment identity and Cauchy--Schwarz bound $\mathrm{TIV} \le \sigma_{\mathrm{tiv}}^2$
   on $\mathbb{B}_d(R)$.
4. **Main MSE upper bound and counterexample (`pricer_mse_le_tiv_add_piv`,
   `pricer_sSup_mse_le_tiv_add_piv`, `tivUpperBoundPaper_counterexample`)**: MSE upper bound
   $\sigma_{\mathrm{tiv}}^2 + \sigma_{\mathrm{pr}}^2$ and counterexample to Equation (4).

## Main declarations

- `Papers.arxiv_2406_03766.pricerSignalEstimate`
- `Papers.arxiv_2406_03766.pricerNoiseEstimate`
- `Papers.arxiv_2406_03766.mse_eq_tiv_add_piv`
- `Papers.arxiv_2406_03766.mse_eq_tiv_add_piv_of_indep`
- `Papers.arxiv_2406_03766.piv_eq_pivUpperBound`
- `Papers.arxiv_2406_03766.tiv_eq_moment_sum`
- `Papers.arxiv_2406_03766.tiv_le_tivUpperBound`
- `Papers.arxiv_2406_03766.pricer_mse_le_tiv_add_piv`
- `Papers.arxiv_2406_03766.pricer_sSup_mse_le_tiv_add_piv`
- `Papers.arxiv_2406_03766.tivUpperBoundPaper_counterexample`

## Source correspondence

From `main.tex` (`arXiv:2406.03766v1`):
- Section III, Theorem 3.1, Equations (3)–(5): `pricer_mse_le_tiv_add_piv`,
  `pricer_sSup_mse_le_tiv_add_piv`.
- Appendix A: `mse_eq_tiv_add_piv`, `tiv_eq_moment_sum`, `tiv_le_tivUpperBound`,
  `piv_eq_pivUpperBound`.

## Formalization notes

In Equation (4), the bias term of $\sigma_{\mathrm{tiv}}^2$ is written as
$(\sum_{i} (S_i - 1))^2$ (`tivUpperBoundPaper`) rather than $(\sum_{i} |S_i - 1|)^2$
(`tivUpperBound`). Theorem `tivUpperBoundPaper_counterexample` exhibits a two-node instance where
the MSE equals $1$ while `tivUpperBoundPaper` equals $0$.
-/

public section

namespace Papers.arxiv_2406_03766

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ### Signal and noise decomposition of the global estimate -/

/-- Noiseless signal component $\frac{1}{n} \sum_{i=1}^n \tau_i \sum_{j=1}^n \tau_{ji}
\alpha_{ji} x_j$ of the parameter server's global estimate. -/
noncomputable def pricerSignalEstimate {n d : ℕ}
    (τPS : Fin n → ℝ) (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, τPS i • ∑ j : Fin n, τ j i • (A j i • x j)

@[simp]
theorem pricerSignalEstimate_apply {n d : ℕ}
    (τPS : Fin n → ℝ) (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    pricerSignalEstimate τPS τ A x =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, τPS i • ∑ j : Fin n, τ j i • (A j i • x j) := by rfl

theorem pricerSignalEstimate_def {n d : ℕ} :
    (pricerSignalEstimate : (Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) →
      (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) =
      fun τPS τ A x ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, τPS i • ∑ j : Fin n, τ j i • (A j i • x j) := by
  rfl

/-- Additive privacy noise component $\frac{1}{n} \sum_{i=1}^n \tau_i \sum_{j=1}^n \tau_{ji}
n_{ji}$ of the parameter server's global estimate. -/
noncomputable def pricerNoiseEstimate {n d : ℕ}
    (τPS : Fin n → ℝ) (τ : Fin n → Fin n → ℝ)
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ)⁻¹) • ∑ i : Fin n, τPS i • ∑ j : Fin n, τ j i • noise j i

@[simp]
theorem pricerNoiseEstimate_apply {n d : ℕ}
    (τPS : Fin n → ℝ) (τ : Fin n → Fin n → ℝ)
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) :
    pricerNoiseEstimate τPS τ noise =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, τPS i • ∑ j : Fin n, τ j i • noise j i := by rfl

theorem pricerNoiseEstimate_def {n d : ℕ} :
    (pricerNoiseEstimate : (Fin n → ℝ) → (Fin n → Fin n → ℝ) →
      (Fin n → Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) =
      fun τPS τ noise ↦ ((n : ℝ)⁻¹) • ∑ i : Fin n, τPS i • ∑ j : Fin n, τ j i • noise j i := by
  rfl

/-- Pointwise decomposition of the global estimation error $\hat{\bar{x}} - \bar{x}$ into the
signal error and the privacy noise error. -/
theorem pricerGlobalEstimate_sub_sampleMean_eq {n d : ℕ}
    (τPS : Fin n → ℝ) (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) :
    pricerGlobalEstimate τPS τ A x noise - sampleMean x =
      (pricerSignalEstimate τPS τ A x - sampleMean x) + pricerNoiseEstimate τPS τ noise := by
  simp only [pricerGlobalEstimate_apply, pricerLocalSignal_apply, pricerSignalEstimate_apply,
    pricerNoiseEstimate_apply, smul_add, Finset.sum_add_distrib]
  abel

/-- Node-indexed rewriting of `pricerSignalEstimate`:
$\frac{1}{n} \sum_{i=1}^n \left(\sum_{j=1}^n \tau_j \tau_{ij} \alpha_{ij}\right) x_i$. -/
theorem pricerSignalEstimate_eq_sum_nodes {n d : ℕ}
    (τPS : Fin n → ℝ) (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    pricerSignalEstimate τPS τ A x =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, (∑ j : Fin n, τPS j * τ i j * A i j) • x i := by
  simp only [pricerSignalEstimate_apply]; congr 1
  simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [mul_smul]

/-- Node-indexed rewriting of the signal error $\tilde{\bar{x}}_{\mathrm{sig}} - \bar{x}$. -/
theorem pricerSignalEstimate_sub_sampleMean_eq {n d : ℕ}
    (τPS : Fin n → ℝ) (τ : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    pricerSignalEstimate τPS τ A x - sampleMean x =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, ((∑ j : Fin n, τPS j * τ i j * A i j) - 1) • x i := by
  rw [pricerSignalEstimate_eq_sum_nodes, sampleMean_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_smul, one_smul]

/-- Swapped double-sum form of `pricerNoiseEstimate`. -/
theorem pricerNoiseEstimate_eq_swap {n d : ℕ}
    (τPS : Fin n → ℝ) (τ : Fin n → Fin n → ℝ)
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) :
    pricerNoiseEstimate τPS τ noise =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, ∑ j : Fin n, (τPS j * τ i j) • noise i j := by
  simp only [pricerNoiseEstimate_apply, Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul]

/-! ### Orthogonal MSE decomposition into TIV and PIV -/

/-- Orthogonal decomposition of the MSE into Topology-Induced Variance (TIV) and
Privacy-Induced Variance (PIV) when the signal and noise errors are uncorrelated. -/
theorem mse_eq_tiv_add_piv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n d : ℕ}
    (τPS : Ω → Fin n → ℝ) (τ : Ω → Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Ω → Fin n → Fin n → EuclideanSpace ℝ (Fin d))
    (hIntSig : Integrable
      (fun ω ↦ ‖pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x‖ ^ 2) μ)
    (hIntNoise : Integrable (fun ω ↦ ‖pricerNoiseEstimate (τPS ω) (τ ω) (noise ω)‖ ^ 2) μ)
    (hIntCross : Integrable (fun ω ↦
      inner ℝ (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x)
        (pricerNoiseEstimate (τPS ω) (τ ω) (noise ω))) μ)
    (hOrtho : ∫ ω, inner ℝ (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x)
        (pricerNoiseEstimate (τPS ω) (τ ω) (noise ω)) ∂μ = 0) :
    ∫ ω, ‖pricerGlobalEstimate (τPS ω) (τ ω) A x (noise ω) - sampleMean x‖ ^ 2 ∂μ =
      (∫ ω, ‖pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x‖ ^ 2 ∂μ) +
        ∫ ω, ‖pricerNoiseEstimate (τPS ω) (τ ω) (noise ω)‖ ^ 2 ∂μ := by
  have hpt : ∀ ω, ‖pricerGlobalEstimate (τPS ω) (τ ω) A x (noise ω) - sampleMean x‖ ^ 2 =
      ‖pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x‖ ^ 2 +
        2 * inner ℝ (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x)
          (pricerNoiseEstimate (τPS ω) (τ ω) (noise ω)) +
        ‖pricerNoiseEstimate (τPS ω) (τ ω) (noise ω)‖ ^ 2 := fun ω ↦ by
    rw [pricerGlobalEstimate_sub_sampleMean_eq, norm_add_sq_real]
  simp_rw [hpt]
  have h12 : Integrable (fun ω ↦
      ‖pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x‖ ^ 2 +
      2 * inner ℝ (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x)
        (pricerNoiseEstimate (τPS ω) (τ ω) (noise ω))) μ := hIntSig.add (hIntCross.const_mul 2)
  rw [integral_add h12 hIntNoise, integral_add hIntSig (hIntCross.const_mul 2),
    integral_const_mul, hOrtho]
  ring

private noncomputable def coordProj (d : ℕ) (k : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ where
  toFun v := v.ofLp k; map_add' _ _ := rfl; map_smul' _ _ := rfl; cont := by fun_prop

private lemma continuous_pricerSignalEstimate {n d : ℕ} (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → Fin n → ℝ) ↦
      pricerSignalEstimate p.1 p.2 A x) := by simp only [pricerSignalEstimate_def]; fun_prop

/-- Vanishing of the signal-noise inner product expectation under link-noise independence and
zero-mean privacy noises. -/
theorem inner_signal_noise_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n d : ℕ} (τPS : Ω → Fin n → ℝ) (τ : Ω → Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Ω → Fin n → Fin n → EuclideanSpace ℝ (Fin d))
    (hτPS : Measurable τPS) (hτ : Measurable τ) (hnoise : Measurable noise)
    (hIndep : IndepFun (fun ω ↦ (τPS ω, τ ω)) noise μ)
    (hIntLink : ∀ i j k, Integrable (fun ω ↦
      τPS ω i * τ ω j i *
        (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x).ofLp k) μ)
    (hIntNoise : ∀ j i, Integrable (fun ω ↦ noise ω j i) μ)
    (hMeanNoise : ∀ j i, ∫ ω, noise ω j i ∂μ = 0) :
    ∫ ω, inner ℝ (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x)
      (pricerNoiseEstimate (τPS ω) (τ ω) (noise ω)) ∂μ = 0 := by
  have hX : AEMeasurable (fun ω ↦ (τPS ω, τ ω)) μ := (hτPS.prodMk hτ).aemeasurable
  have hY : AEMeasurable noise μ := hnoise.aemeasurable
  have hTerm : ∀ i j k, Integrable (fun ω ↦ (τPS ω i * τ ω j i *
        (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x).ofLp k) *
        (noise ω j i).ofLp k) μ ∧ ∫ ω, (τPS ω i * τ ω j i *
        (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x).ofLp k) *
        (noise ω j i).ofLp k ∂μ = 0 := by
    intro i j k
    let φ : (Fin n → ℝ) × (Fin n → Fin n → ℝ) → ℝ := fun p ↦
      p.1 i * p.2 j i * (pricerSignalEstimate p.1 p.2 A x - sampleMean x).ofLp k
    let ψ : (Fin n → Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun w ↦ coordProj d k (w j i)
    have hφ : Continuous φ := by have := continuous_pricerSignalEstimate A x; fun_prop
    have hψ : Continuous ψ := by fun_prop
    refine ⟨(hIndep.comp hφ.measurable hψ.measurable).integrable_mul
      (hIntLink i j k) ((coordProj d k).integrable_comp (hIntNoise j i)), ?_⟩
    change ∫ ω, φ (τPS ω, τ ω) * ψ (noise ω) ∂μ = 0
    rw [hIndep.integral_fun_comp_mul_comp hX hY hφ.measurable.aestronglyMeasurable
      hψ.measurable.aestronglyMeasurable]
    have hMean : ∫ ω, ψ (noise ω) ∂μ = 0 := by
      change ∫ ω, coordProj d k (noise ω j i) ∂μ = 0
      rw [(coordProj d k).integral_comp_comm (hIntNoise j i), hMeanNoise j i, map_zero]
    rw [hMean, mul_zero]
  have hExpand : ∀ ω, inner ℝ (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x)
        (pricerNoiseEstimate (τPS ω) (τ ω) (noise ω)) =
      ((n : ℝ)⁻¹) * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin d,
        (τPS ω i * τ ω j i * (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x).ofLp k) *
          (noise ω j i).ofLp k := by
    intro ω; simp only [pricerNoiseEstimate_apply, inner_smul_right, inner_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [RCLike.inner_apply, conj_trivial]; ring
  simp_rw [hExpand]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ (hTerm i j k).1]
  simp_rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ (hTerm _ j k).1,
    integral_finsetSum _ fun k _ ↦ (hTerm _ _ k).1, fun i j k ↦ (hTerm i j k).2,
    Finset.sum_const_zero, mul_zero]

/-- Orthogonal MSE decomposition directly from link-noise independence and zero-mean noise. -/
theorem mse_eq_tiv_add_piv_of_indep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n d : ℕ}
    (τPS : Ω → Fin n → ℝ) (τ : Ω → Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (noise : Ω → Fin n → Fin n → EuclideanSpace ℝ (Fin d))
    (hτPS : Measurable τPS) (hτ : Measurable τ) (hnoise : Measurable noise)
    (hIndep : IndepFun (fun ω ↦ (τPS ω, τ ω)) noise μ)
    (hIntSig : Integrable
      (fun ω ↦ ‖pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x‖ ^ 2) μ)
    (hIntNoise : Integrable (fun ω ↦ ‖pricerNoiseEstimate (τPS ω) (τ ω) (noise ω)‖ ^ 2) μ)
    (hIntLink : ∀ i j k, Integrable (fun ω ↦
      τPS ω i * τ ω j i *
        (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x).ofLp k) μ)
    (hIntNoiseVec : ∀ j i, Integrable (fun ω ↦ noise ω j i) μ)
    (hMeanNoise : ∀ j i, ∫ ω, noise ω j i ∂μ = 0) :
    ∫ ω, ‖pricerGlobalEstimate (τPS ω) (τ ω) A x (noise ω) - sampleMean x‖ ^ 2 ∂μ =
      (∫ ω, ‖pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x‖ ^ 2 ∂μ) +
        ∫ ω, ‖pricerNoiseEstimate (τPS ω) (τ ω) (noise ω)‖ ^ 2 ∂μ := by
  have hIntCross : Integrable (fun ω ↦
      inner ℝ (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x)
        (pricerNoiseEstimate (τPS ω) (τ ω) (noise ω))) μ := by
    refine Integrable.mono' ((hIntSig.add hIntNoise).const_mul ((1 : ℝ) / 2)) ?_ ?_
    · have h1 : Measurable (fun ω ↦ pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x) :=
        ((continuous_pricerSignalEstimate A x).measurable.comp (hτPS.prodMk hτ)).sub
          measurable_const
      have h2 : Measurable (fun ω ↦ pricerNoiseEstimate (τPS ω) (τ ω) (noise ω)) := by
        simp only [pricerNoiseEstimate_def]; fun_prop
      exact (continuous_inner.measurable.comp (h1.prodMk h2)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hcs := abs_real_inner_le_norm
        (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x)
        (pricerNoiseEstimate (τPS ω) (τ ω) (noise ω))
      rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x‖ -
        ‖pricerNoiseEstimate (τPS ω) (τ ω) (noise ω)‖)]
  exact mse_eq_tiv_add_piv μ τPS τ A x noise hIntSig hIntNoise hIntCross
    (inner_signal_noise_integral_eq_zero μ τPS τ A x noise hτPS hτ hnoise hIndep
      hIntLink hIntNoiseVec hMeanNoise)

/-! ### Privacy-induced variance identity -/

private lemma noise_err_sq_expand {n d : ℕ}
    (τPS : Fin n → ℝ) (τ : Fin n → Fin n → ℝ)
    (noise : Fin n → Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖pricerNoiseEstimate τPS τ noise‖ ^ 2 =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ m : Fin n,
        (τPS j * τ i j * (τPS m * τ l m)) * inner ℝ (noise i j) (noise l m) := by
  rw [pricerNoiseEstimate_eq_swap, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    ← real_inner_self_eq_norm_sq, sum_inner]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [inner_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]; ring

private lemma integrable_noise_term_of_indep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n d : ℕ} (τPS : Ω → Fin n → ℝ) (τ : Ω → Fin n → Fin n → ℝ)
    (noise : Ω → Fin n → Fin n → EuclideanSpace ℝ (Fin d))
    (hIndep : IndepFun (fun ω ↦ (τPS ω, τ ω)) noise μ)
    (hInt2 : ∀ i j l m, Integrable (fun ω ↦ τPS ω j * τ ω i j * (τPS ω m * τ ω l m)) μ)
    (hIntNoiseInner : ∀ i j l m, Integrable (fun ω ↦ inner ℝ (noise ω i j) (noise ω l m)) μ)
    (i j l m : Fin n) :
    Integrable (fun ω ↦ (τPS ω j * τ ω i j * (τPS ω m * τ ω l m)) *
      inner ℝ (noise ω i j) (noise ω l m)) μ := by
  let φ : (Fin n → ℝ) × (Fin n → Fin n → ℝ) → ℝ := fun q ↦ q.1 j * q.2 i j * (q.1 m * q.2 l m)
  let ψ : (Fin n → Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun w ↦ inner ℝ (w i j) (w l m)
  exact (hIndep.comp (Continuous.measurable (by fun_prop) : Measurable φ)
    (Continuous.measurable (by fun_prop) : Measurable ψ)).integrable_mul
      (hInt2 i j l m) (hIntNoiseInner i j l m)

/-- Exact privacy-induced variance identity:
$\mathbb{E}[\|\text{noise term}\|^2] = \sigma_{\mathrm{pr}}^2(\mathbf{p}, \mathbf{P},
\mathbf{\Sigma})$. -/
theorem piv_eq_pivUpperBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n d : ℕ}
    (τPS : Ω → Fin n → ℝ) (τ : Ω → Fin n → Fin n → ℝ)
    (noise : Ω → Fin n → Fin n → EuclideanSpace ℝ (Fin d))
    (p : Fin n → ℝ) (P Sigma : Fin n → Fin n → ℝ)
    (hτPS : Measurable τPS) (hτ : Measurable τ) (hnoise : Measurable noise)
    (hIndep : IndepFun (fun ω ↦ (τPS ω, τ ω)) noise μ)
    (hIntLinkSq : ∀ i j l m, Integrable (fun ω ↦ τPS ω j * τ ω i j * (τPS ω m * τ ω l m)) μ)
    (hIntNoiseInner : ∀ i j l m, Integrable (fun ω ↦ inner ℝ (noise ω i j) (noise ω l m)) μ)
    (hLinkMom : ∀ i j, ∫ ω, (τPS ω j * τ ω i j) ^ 2 ∂μ = p j * P i j)
    (hNoiseVar : ∀ i j, ∫ ω, ‖noise ω i j‖ ^ 2 ∂μ = (d : ℝ) * Sigma i j ^ 2)
    (hNoiseUncorr : ∀ {i j l m}, (i, j) ≠ (l, m) →
      ∫ ω, inner ℝ (noise ω i j) (noise ω l m) ∂μ = 0) :
    ∫ ω, ‖pricerNoiseEstimate (τPS ω) (τ ω) (noise ω)‖ ^ 2 ∂μ =
      pivUpperBound d p P Sigma := by
  have hX : AEMeasurable (fun ω ↦ (τPS ω, τ ω)) μ := (hτPS.prodMk hτ).aemeasurable
  have hY : AEMeasurable noise μ := hnoise.aemeasurable
  have hTerm := fun i j l m ↦ integrable_noise_term_of_indep μ τPS τ noise hIndep
    hIntLinkSq hIntNoiseInner i j l m
  have hIntTerm : ∀ i j l m,
      ∫ ω, (τPS ω j * τ ω i j * (τPS ω m * τ ω l m)) *
        inner ℝ (noise ω i j) (noise ω l m) ∂μ =
        if (i, j) = (l, m) then p j * P i j * ((d : ℝ) * Sigma i j ^ 2) else 0 := by
    intro i j l m
    let φ : (Fin n → ℝ) × (Fin n → Fin n → ℝ) → ℝ := fun q ↦ q.1 j * q.2 i j * (q.1 m * q.2 l m)
    let ψ : (Fin n → Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun w ↦ inner ℝ (w i j) (w l m)
    have hφ : Measurable φ := Continuous.measurable (by fun_prop)
    have hψ : Measurable ψ := Continuous.measurable (by fun_prop)
    change ∫ ω, φ (τPS ω, τ ω) * ψ (noise ω) ∂μ = _
    rw [hIndep.integral_fun_comp_mul_comp hX hY hφ.aestronglyMeasurable hψ.aestronglyMeasurable]
    by_cases h : (i, j) = (l, m)
    · cases h; simp only [↓reduceIte, φ, ψ, real_inner_self_eq_norm_sq, ← sq]
      rw [hLinkMom i j, hNoiseVar i j]
    · simp only [h, ↓reduceIte, φ, ψ]; rw [hNoiseUncorr h, mul_zero]
  simp_rw [noise_err_sq_expand]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦ hTerm i j l m]
  simp_rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦
    integrable_finsetSum _ fun m _ ↦ hTerm _ j l m,
    integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦ hTerm _ _ l m,
    integral_finsetSum _ fun m _ ↦ hTerm _ _ _ m, hIntTerm, pivUpperBound_apply, div_eq_mul_inv]
  have hSum : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, ∑ m : Fin n,
        if (i, j) = (l, m) then p j * P i j * ((d : ℝ) * Sigma i j ^ 2) else 0) =
      (d : ℝ) * ∑ i : Fin n, ∑ j : Fin n, p j * P i j * Sigma i j ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]; ring
      · intro m _ hm; simp [hm.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro l _ hl
      exact Finset.sum_eq_zero fun m _ ↦ by
        have hne : (i, j) ≠ (l, m) := fun h ↦ hl (Prod.mk.inj h).1.symm; simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hSum]; ring

/-! ### Topology-induced variance moment identity and upper bound -/

private noncomputable def nodeWeightErr {n : ℕ}
    (τPS : Fin n → ℝ) (τ A : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j : Fin n, τPS j * τ i j * A i j) - 1

private lemma nodeWeightErr_mul_eq {n : ℕ}
    (τPS : Fin n → ℝ) (τ A : Fin n → Fin n → ℝ) (i l : Fin n) :
    nodeWeightErr τPS τ A i * nodeWeightErr τPS τ A l =
      (∑ j : Fin n, ∑ m : Fin n, (τPS j * τ i j) * (τPS m * τ l m) * A i j * A l m) -
      (∑ j : Fin n, τPS j * τ i j * A i j) - (∑ m : Fin n, τPS m * τ l m * A l m) + 1 := by
  simp only [nodeWeightErr]
  have hprod : (∑ j : Fin n, τPS j * τ i j * A i j) * (∑ m : Fin n, τPS m * τ l m * A l m) =
      ∑ j : Fin n, ∑ m : Fin n, (τPS j * τ i j) * (τPS m * τ l m) * A i j * A l m := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  linarith

private lemma nodeWeightErr_mul_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ}
    (τPS : Ω → Fin n → ℝ) (τ : Ω → Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (hInt1 : ∀ i j, Integrable (fun ω ↦ τPS ω j * τ ω i j) μ)
    (hInt2 : ∀ i j l m, Integrable (fun ω ↦ (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m)) μ)
    (i l : Fin n) :
    Integrable (fun ω ↦ nodeWeightErr (τPS ω) (τ ω) A i * nodeWeightErr (τPS ω) (τ ω) A l) μ := by
  simp_rw [nodeWeightErr_mul_eq]
  exact (((integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun m _ ↦
    ((hInt2 i j l m).mul_const (A i j)).mul_const (A l m)).sub
    (integrable_finsetSum _ fun j _ ↦ (hInt1 i j).mul_const (A i j))).sub
    (integrable_finsetSum _ fun m _ ↦ (hInt1 l m).mul_const (A l m))).add (integrable_const 1)

private lemma signal_err_sq_eq {n d : ℕ}
    (τPS : Fin n → ℝ) (τ A : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖pricerSignalEstimate τPS τ A x - sampleMean x‖ ^ 2 =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ l : Fin n,
        (nodeWeightErr τPS τ A i * nodeWeightErr τPS τ A l) * inner ℝ (x i) (x l) := by
  rw [pricerSignalEstimate_sub_sampleMean_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inv_pow, ← real_inner_self_eq_norm_sq, sum_inner]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial, nodeWeightErr]; ring

private lemma nodeWeightErr_mul_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ}
    (τPS : Ω → Fin n → ℝ) (τ : Ω → Fin n → Fin n → ℝ)
    (p : Fin n → ℝ) (P E A : Fin n → Fin n → ℝ)
    (hInt1 : ∀ i j, Integrable (fun ω ↦ τPS ω j * τ ω i j) μ)
    (hInt2 : ∀ i j l m, Integrable (fun ω ↦ (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m)) μ)
    (hMom1 : ∀ i j, ∫ ω, τPS ω j * τ ω i j ∂μ = p j * P i j)
    (hMom2 : ∀ i j l m : Fin n,
      ∫ ω, (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m) ∂μ =
        (p j * P i j) * (p m * P l m)
          + (if i = l ∧ j = m then p j * P i j * (1 - P i j) else 0)
          + (if j = m then p j * (1 - p j) * P i j * P l j else 0)
          + (if i = m ∧ j = l then p i * p j * (E i j - P i j * P j i) else 0))
    (i l : Fin n) :
    ∫ ω, nodeWeightErr (τPS ω) (τ ω) A i * nodeWeightErr (τPS ω) (τ ω) A l ∂μ =
      (expectedNodeWeight p P A i - 1) * (expectedNodeWeight p P A l - 1) +
      (if i = l then ∑ j : Fin n, p j * P i j * (1 - P i j) * A i j ^ 2 else 0) +
      (∑ j : Fin n, p j * (1 - p j) * P i j * P l j * A i j * A l j) +
      p i * p l * (E i l - P i l * P l i) * A i l * A l i := by
  let F1 : Ω → ℝ := fun ω ↦
    ∑ j : Fin n, ∑ m : Fin n, (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m) * A i j * A l m
  let F2 : Ω → ℝ := fun ω ↦ ∑ j : Fin n, τPS ω j * τ ω i j * A i j
  let F3 : Ω → ℝ := fun ω ↦ ∑ m : Fin n, τPS ω m * τ ω l m * A l m
  have hI1 : Integrable F1 μ := integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun m _ ↦
    ((hInt2 i j l m).mul_const (A i j)).mul_const (A l m)
  have hI2 : Integrable F2 μ := integrable_finsetSum _ fun j _ ↦ (hInt1 i j).mul_const (A i j)
  have hI3 : Integrable F3 μ := integrable_finsetSum _ fun m _ ↦ (hInt1 l m).mul_const (A l m)
  have hI12 : Integrable (fun ω ↦ F1 ω - F2 ω) μ := hI1.sub hI2
  have hI123 : Integrable (fun ω ↦ F1 ω - F2 ω - F3 ω) μ := hI12.sub hI3
  have hIntEq : (∫ ω, nodeWeightErr (τPS ω) (τ ω) A i * nodeWeightErr (τPS ω) (τ ω) A l ∂μ) =
      ∫ ω, F1 ω - F2 ω - F3 ω + 1 ∂μ := by congr 1; ext ω; exact nodeWeightErr_mul_eq ..
  have hIF1 : (∫ ω, F1 ω ∂μ) = ∑ j : Fin n, ∑ m : Fin n,
      (∫ ω, (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m) ∂μ) * A i j * A l m := by
    simp only [F1]; rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun m _ ↦
      ((hInt2 i j l m).mul_const (A i j)).mul_const (A l m)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦ ((hInt2 i j l m).mul_const (A i j)).mul_const (A l m)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [integral_mul_const, integral_mul_const]
  have hIF2 : (∫ ω, F2 ω ∂μ) = ∑ j : Fin n, (∫ ω, τPS ω j * τ ω i j ∂μ) * A i j := by
    simp only [F2, integral_finsetSum _ fun j _ ↦ (hInt1 i j).mul_const (A i j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
  have hIF3 : (∫ ω, F3 ω ∂μ) = ∑ m : Fin n, (∫ ω, τPS ω m * τ ω l m ∂μ) * A l m := by
    simp only [F3, integral_finsetSum _ fun m _ ↦ (hInt1 l m).mul_const (A l m)]
    exact Finset.sum_congr rfl fun m _ ↦ integral_mul_const _ _
  rw [hIntEq, integral_add hI123 (integrable_const 1), integral_sub hI12 hI3,
    integral_sub hI1 hI2, hIF1, hIF2, hIF3, integral_const (1 : ℝ), probReal_univ, one_smul]
  simp only [hMom1, hMom2, add_mul, Finset.sum_add_distrib]
  have hS0 : (∑ j : Fin n, ∑ m : Fin n, (p j * P i j) * (p m * P l m) * A i j * A l m) =
      (∑ j : Fin n, p j * P i j * A i j) * (∑ m : Fin n, p m * P l m * A l m) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hS1 : (∑ j : Fin n, ∑ m : Fin n,
        (if i = l ∧ j = m then p j * P i j * (1 - P i j) else 0) * A i j * A l m) =
      if i = l then ∑ j : Fin n, p j * P i j * (1 - P i j) * A i j ^ 2 else 0 := by
    by_cases hil : i = l
    · subst hil; simp only [↓reduceIte, true_and, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [hil, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  have hS2 : (∑ j : Fin n, ∑ m : Fin n,
        (if j = m then p j * (1 - p j) * P i j * P l j else 0) * A i j * A l m) =
      ∑ j : Fin n, p j * (1 - p j) * P i j * P l j * A i j * A l j := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hS3 : (∑ j : Fin n, ∑ m : Fin n,
        (if i = m ∧ j = l then p i * p j * (E i j - P i j * P j i) else 0) * A i j * A l m) =
      p i * p l * (E i l - P i l * P l i) * A i l * A l i := by
    simp only [ite_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single l (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ l) h)]
    simp only [↓reduceIte]
  rw [hS0, hS1, hS2, hS3]; simp only [expectedNodeWeight_apply]; ring

/-- Exact TIV second-moment expansion in terms of expected node weights $S_i$ and reciprocal link
correlations $E_{\{i,l\}}$. -/
theorem tiv_eq_moment_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n d : ℕ}
    (τPS : Ω → Fin n → ℝ) (τ : Ω → Fin n → Fin n → ℝ)
    (p : Fin n → ℝ) (P E A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hInt1 : ∀ i j, Integrable (fun ω ↦ τPS ω j * τ ω i j) μ)
    (hInt2 : ∀ i j l m, Integrable (fun ω ↦ (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m)) μ)
    (hMom1 : ∀ i j, ∫ ω, τPS ω j * τ ω i j ∂μ = p j * P i j)
    (hMom2 : ∀ i j l m : Fin n,
      ∫ ω, (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m) ∂μ =
        (p j * P i j) * (p m * P l m)
          + (if i = l ∧ j = m then p j * P i j * (1 - P i j) else 0)
          + (if j = m then p j * (1 - p j) * P i j * P l j else 0)
          + (if i = m ∧ j = l then p i * p j * (E i j - P i j * P j i) else 0)) :
    ∫ ω, ‖pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x‖ ^ 2 ∂μ =
      ((n : ℝ) ^ 2)⁻¹ *
        ((∑ i : Fin n, ∑ j : Fin n, p j * P i j * (1 - P i j) * A i j ^ 2 * ‖x i‖ ^ 2) +
         (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
            p j * (1 - p j) * P i j * P l j * A i j * A l j * inner ℝ (x i) (x l)) +
         (∑ i : Fin n, ∑ l : Fin n,
            p i * p l * (E i l - P i l * P l i) * A i l * A l i * inner ℝ (x i) (x l)) +
         (∑ i : Fin n, ∑ l : Fin n,
            (expectedNodeWeight p P A i - 1) * (expectedNodeWeight p P A l - 1) *
              inner ℝ (x i) (x l))) := by
  have hIntWW := nodeWeightErr_mul_integrable μ τPS τ A hInt1 hInt2
  simp_rw [signal_err_sq_eq]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun l _ ↦ (hIntWW i l).mul_const _]
  simp_rw [integral_finsetSum _ fun l _ ↦ (hIntWW _ l).mul_const _, integral_mul_const,
    nodeWeightErr_mul_integral μ τPS τ p P E A hInt1 hInt2 hMom1 hMom2]
  congr 1; simp only [add_mul, Finset.sum_add_distrib]
  have hDiag : (∑ i : Fin n, ∑ l : Fin n,
        (if i = l then ∑ j : Fin n, p j * P i j * (1 - P i j) * A i j ^ 2 else 0) *
          inner ℝ (x i) (x l)) =
      ∑ i : Fin n, ∑ j : Fin n, p j * P i j * (1 - P i j) * A i j ^ 2 * ‖x i‖ ^ 2 := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      real_inner_self_eq_norm_sq, Finset.sum_mul]
  have hSwap : (∑ i : Fin n, ∑ l : Fin n,
        (∑ j : Fin n, p j * (1 - p j) * P i j * P l j * A i j * A l j) *
          inner ℝ (x i) (x l)) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        p j * (1 - p j) * P i j * P l j * A i j * A l j * inner ℝ (x i) (x l) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
  rw [hDiag, hSwap]; ring

/-- Cauchy--Schwarz upper bound $\mathrm{TIV} \le \sigma_{\mathrm{tiv}}^2(\mathbf{p}, \mathbf{P},
\mathbf{A})$ on $\mathbb{B}_d(R)$. -/
theorem tiv_le_tivUpperBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n d : ℕ}
    (τPS : Ω → Fin n → ℝ) (τ : Ω → Fin n → Fin n → ℝ)
    (R : ℝ) (p : Fin n → ℝ) (P E A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i j, P i j ≤ 1)
    (hE : ∀ i j, P i j * P j i ≤ E i j) (hA : ∀ i j, 0 ≤ A i j)
    (hInt1 : ∀ i j, Integrable (fun ω ↦ τPS ω j * τ ω i j) μ)
    (hInt2 : ∀ i j l m, Integrable (fun ω ↦ (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m)) μ)
    (hMom1 : ∀ i j, ∫ ω, τPS ω j * τ ω i j ∂μ = p j * P i j)
    (hMom2 : ∀ i j l m : Fin n,
      ∫ ω, (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m) ∂μ =
        (p j * P i j) * (p m * P l m)
          + (if i = l ∧ j = m then p j * P i j * (1 - P i j) else 0)
          + (if j = m then p j * (1 - p j) * P i j * P l j else 0)
          + (if i = m ∧ j = l then p i * p j * (E i j - P i j * P j i) else 0)) :
    ∫ ω, ‖pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x‖ ^ 2 ∂μ ≤
      tivUpperBound R p P E A := by
  rw [tiv_eq_moment_sum μ τPS τ p P E A x hInt1 hInt2 hMom1 hMom2, tivUpperBound_apply,
    div_eq_mul_inv, mul_comm (R ^ 2), mul_assoc ((n : ℝ) ^ 2)⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hAbsInner : ∀ i l, |inner ℝ (x i) (x l)| ≤ R ^ 2 := fun i l ↦
    (abs_real_inner_le_norm (x i) (x l)).trans
      (by simpa [sq] using mul_le_mul (hx i) (hx l) (norm_nonneg _) hR)
  have hInner : ∀ i l, inner ℝ (x i) (x l) ≤ R ^ 2 := fun i l ↦
    (le_abs_self _).trans (hAbsInner i l)
  have hT1 : (∑ i : Fin n, ∑ j : Fin n, p j * P i j * (1 - P i j) * A i j ^ 2 * ‖x i‖ ^ 2) ≤
      R ^ 2 * ∑ i : Fin n, ∑ j : Fin n, p j * P i j * (1 - P i j) * A i j ^ 2 := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hc : 0 ≤ p j * P i j * (1 - P i j) * A i j ^ 2 := by
      have := sub_nonneg.mpr (hP1 i j); have := hp0 j; have := hP0 i j; positivity
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2) hc).trans_eq
      (mul_comm _ _)
  have hT2 : (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        p j * (1 - p j) * P i j * P l j * A i j * A l j * inner ℝ (x i) (x l)) ≤
      R ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        p j * (1 - p j) * P i j * P l j * A i j * A l j := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    have hc : 0 ≤ p j * (1 - p j) * P i j * P l j * A i j * A l j := by
      have := sub_nonneg.mpr (hp1 j); have := hp0 j; have := hP0 i j; have := hP0 l j
      have := hA i j; have := hA l j; positivity
    exact (mul_le_mul_of_nonneg_left (hInner i l) hc).trans_eq (mul_comm _ _)
  have hT3 : (∑ i : Fin n, ∑ l : Fin n,
        p i * p l * (E i l - P i l * P l i) * A i l * A l i * inner ℝ (x i) (x l)) ≤
      R ^ 2 * ∑ i : Fin n, ∑ l : Fin n,
        p i * p l * (E i l - P i l * P l i) * A i l * A l i := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    have hc : 0 ≤ p i * p l * (E i l - P i l * P l i) * A i l * A l i := by
      have := sub_nonneg.mpr (hE i l); have := hp0 i; have := hp0 l; have := hA i l
      have := hA l i; positivity
    exact (mul_le_mul_of_nonneg_left (hInner i l) hc).trans_eq (mul_comm _ _)
  have hT4 : (∑ i : Fin n, ∑ l : Fin n,
        (expectedNodeWeight p P A i - 1) * (expectedNodeWeight p P A l - 1) *
          inner ℝ (x i) (x l)) ≤ R ^ 2 * (∑ i : Fin n, |expectedNodeWeight p P A i - 1|) ^ 2 := by
    calc _ ≤ ∑ i : Fin n, ∑ l : Fin n, |(expectedNodeWeight p P A i - 1) *
            (expectedNodeWeight p P A l - 1) * inner ℝ (x i) (x l)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ le_abs_self _
      _ ≤ ∑ i : Fin n, ∑ l : Fin n,
            |expectedNodeWeight p P A i - 1| * |expectedNodeWeight p P A l - 1| * R ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hAbsInner i l) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = R ^ 2 * (∑ i : Fin n, |expectedNodeWeight p P A i - 1|) ^ 2 := by
          rw [pow_two (∑ i : Fin n, _), Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
  linarith

/-! ### Main MSE upper bound and counterexample -/

private lemma integrable_link_mul_signal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n d : ℕ} (τPS : Ω → Fin n → ℝ) (τ : Ω → Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hInt1 : ∀ i j, Integrable (fun ω ↦ τPS ω j * τ ω i j) μ)
    (hInt2 : ∀ i j l m, Integrable (fun ω ↦ (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m)) μ)
    (i j : Fin n) (k : Fin d) :
    Integrable (fun ω ↦ τPS ω i * τ ω j i *
      (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x).ofLp k) μ := by
  have hEq : (fun ω ↦ τPS ω i * τ ω j i *
        (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x).ofLp k) =
      fun ω ↦ ((n : ℝ)⁻¹) * ∑ i' : Fin n, (x i').ofLp k *
        ((∑ j' : Fin n, A i' j' * ((τPS ω j' * τ ω i' j') * (τPS ω i * τ ω j i))) -
          τPS ω i * τ ω j i) := by
    ext ω
    calc τPS ω i * τ ω j i *
          (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x).ofLp k
        = coordProj d k (pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x) *
            (τPS ω i * τ ω j i) := mul_comm _ _
      _ = ((n : ℝ)⁻¹ * ∑ i' : Fin n,
            ((∑ j' : Fin n, τPS ω j' * τ ω i' j' * A i' j') - 1) * (x i').ofLp k) *
            (τPS ω i * τ ω j i) := by
          rw [pricerSignalEstimate_sub_sampleMean_eq]
          simp only [map_smul, map_sum, smul_eq_mul]; rfl
      _ = ((n : ℝ)⁻¹) * ∑ i' : Fin n, (x i').ofLp k *
            ((∑ j' : Fin n, A i' j' * ((τPS ω j' * τ ω i' j') * (τPS ω i * τ ω j i))) -
              τPS ω i * τ ω j i) := by
          rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [sub_mul, Finset.sum_mul, sub_mul, mul_sub, Finset.mul_sum]; congr 1
          · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j' _ ↦ by ring
          · ring
  rw [hEq]
  refine (integrable_finsetSum _ fun i' _ ↦ ?_).const_mul _
  exact ((integrable_finsetSum _ fun j' _ ↦
    (hInt2 i' j' j i).const_mul (A i' j')).sub (hInt1 j i)).const_mul _

/-- Upper bound on the mean-squared error of `PriCER`: for every input tuple
$x_1, \dots, x_n \in \mathbb{B}_d(R)$,
$\mathbb{E}\|\hat{\bar{x}} - \bar{x}\|^2 \le \sigma_{\mathrm{tiv}}^2(\mathbf{p}, \mathbf{P},
\mathbf{A}) + \sigma_{\mathrm{pr}}^2(\mathbf{p}, \mathbf{P}, \mathbf{\Sigma})$. -/
theorem pricer_mse_le_tiv_add_piv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n d : ℕ}
    (τPS : Ω → Fin n → ℝ) (τ : Ω → Fin n → Fin n → ℝ)
    (noise : Ω → Fin n → Fin n → EuclideanSpace ℝ (Fin d))
    (R : ℝ) (p : Fin n → ℝ) (P E A Sigma : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i j, P i j ≤ 1)
    (hPdiag : ∀ i, P i i = 1) (hEdiag : ∀ i, E i i = 1)
    (hE : ∀ i j, P i j * P j i ≤ E i j) (hA : ∀ i j, 0 ≤ A i j)
    (hτPS : Measurable τPS) (hτ : Measurable τ) (hnoise : Measurable noise)
    (hIndep : IndepFun (fun ω ↦ (τPS ω, τ ω)) noise μ)
    (hInt1 : ∀ i j, Integrable (fun ω ↦ τPS ω j * τ ω i j) μ)
    (hInt2 : ∀ i j l m, Integrable (fun ω ↦ (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m)) μ)
    (hIntNoiseInner : ∀ i j l m, Integrable (fun ω ↦ inner ℝ (noise ω i j) (noise ω l m)) μ)
    (hMom1 : ∀ i j, ∫ ω, τPS ω j * τ ω i j ∂μ = p j * P i j)
    (hMom2 : ∀ i j l m : Fin n,
      ∫ ω, (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m) ∂μ =
        (p j * P i j) * (p m * P l m)
          + (if i = l ∧ j = m then p j * P i j * (1 - P i j) else 0)
          + (if j = m then p j * (1 - p j) * P i j * P l j else 0)
          + (if i = m ∧ j = l then p i * p j * (E i j - P i j * P j i) else 0))
    (hMeanNoise : ∀ j i, ∫ ω, noise ω j i ∂μ = 0)
    (hNoiseVar : ∀ i j, ∫ ω, ‖noise ω i j‖ ^ 2 ∂μ = (d : ℝ) * Sigma i j ^ 2)
    (hNoiseUncorr : ∀ {i j l m}, (i, j) ≠ (l, m) →
      ∫ ω, inner ℝ (noise ω i j) (noise ω l m) ∂μ = 0) :
    ∫ ω, ‖pricerGlobalEstimate (τPS ω) (τ ω) A x (noise ω) - sampleMean x‖ ^ 2 ∂μ ≤
      tivUpperBound R p P E A + pivUpperBound d p P Sigma := by
  have hLinkSq : ∀ i j, ∫ ω, (τPS ω j * τ ω i j) ^ 2 ∂μ = p j * P i j := by
    intro i j; have h := hMom2 i j i j; simp only [sq] at h ⊢; rw [h]
    by_cases hij : i = j
    · subst hij; simp only [and_self, ↓reduceIte, hPdiag i, hEdiag i]; ring
    · have hne : ¬(i = j ∧ j = i) := fun h' ↦ hij h'.1
      simp only [and_self, ↓reduceIte, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne)]; ring
  have hIntSig : Integrable
      (fun ω ↦ ‖pricerSignalEstimate (τPS ω) (τ ω) A x - sampleMean x‖ ^ 2) μ := by
    simp_rw [signal_err_sq_eq]
    exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
      (nodeWeightErr_mul_integrable μ τPS τ A hInt1 hInt2 i l).mul_const _).const_mul _
  have hIntNoise : Integrable (fun ω ↦ ‖pricerNoiseEstimate (τPS ω) (τ ω) (noise ω)‖ ^ 2) μ := by
    simp_rw [noise_err_sq_expand]
    exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦
        integrable_noise_term_of_indep μ τPS τ noise hIndep hInt2 hIntNoiseInner i j l m).const_mul
      _
  have hIntNoiseVec : ∀ j i, Integrable (fun ω ↦ noise ω j i) μ := fun j i ↦ by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hIntNoiseInner j i j i))
      ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hnoise)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Pi.add_apply, real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg (‖noise ω j i‖ - 1 / 2)]
  have htiv := tiv_le_tivUpperBound μ τPS τ R p P E A x hR hx hp0 hp1 hP0 hP1 hE hA
    hInt1 hInt2 hMom1 hMom2
  have hpiv := piv_eq_pivUpperBound μ τPS τ noise p P Sigma hτPS hτ hnoise hIndep hInt2
    hIntNoiseInner hLinkSq hNoiseVar hNoiseUncorr
  rw [mse_eq_tiv_add_piv_of_indep μ τPS τ A x noise hτPS hτ hnoise hIndep hIntSig hIntNoise
    (integrable_link_mul_signal μ τPS τ A x hInt1 hInt2) hIntNoiseVec hMeanNoise, hpiv]
  linarith

/-- Worst-case supremum MSE bound over $x_1, \dots, x_n \in \mathbb{B}_d(R)$:
$\sup_{\{x_i \in \mathbb{B}_d(R)\}} \mathbb{E}\|\hat{\bar{x}} - \bar{x}\|^2 \le
\sigma_{\mathrm{tiv}}^2(\mathbf{p}, \mathbf{P}, \mathbf{A}) +
\sigma_{\mathrm{pr}}^2(\mathbf{p}, \mathbf{P}, \mathbf{\Sigma})$. -/
theorem pricer_sSup_mse_le_tiv_add_piv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n d : ℕ}
    (τPS : Ω → Fin n → ℝ) (τ : Ω → Fin n → Fin n → ℝ)
    (noise : Ω → Fin n → Fin n → EuclideanSpace ℝ (Fin d))
    (R : ℝ) (p : Fin n → ℝ) (P E A Sigma : Fin n → Fin n → ℝ)
    (hR : 0 ≤ R) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i j, P i j ≤ 1)
    (hPdiag : ∀ i, P i i = 1) (hEdiag : ∀ i, E i i = 1)
    (hE : ∀ i j, P i j * P j i ≤ E i j) (hA : ∀ i j, 0 ≤ A i j)
    (hτPS : Measurable τPS) (hτ : Measurable τ) (hnoise : Measurable noise)
    (hIndep : IndepFun (fun ω ↦ (τPS ω, τ ω)) noise μ)
    (hInt1 : ∀ i j, Integrable (fun ω ↦ τPS ω j * τ ω i j) μ)
    (hInt2 : ∀ i j l m, Integrable (fun ω ↦ (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m)) μ)
    (hIntNoiseInner : ∀ i j l m, Integrable (fun ω ↦ inner ℝ (noise ω i j) (noise ω l m)) μ)
    (hMom1 : ∀ i j, ∫ ω, τPS ω j * τ ω i j ∂μ = p j * P i j)
    (hMom2 : ∀ i j l m : Fin n,
      ∫ ω, (τPS ω j * τ ω i j) * (τPS ω m * τ ω l m) ∂μ =
        (p j * P i j) * (p m * P l m)
          + (if i = l ∧ j = m then p j * P i j * (1 - P i j) else 0)
          + (if j = m then p j * (1 - p j) * P i j * P l j else 0)
          + (if i = m ∧ j = l then p i * p j * (E i j - P i j * P j i) else 0))
    (hMeanNoise : ∀ j i, ∫ ω, noise ω j i ∂μ = 0)
    (hNoiseVar : ∀ i j, ∫ ω, ‖noise ω i j‖ ^ 2 ∂μ = (d : ℝ) * Sigma i j ^ 2)
    (hNoiseUncorr : ∀ {i j l m}, (i, j) ≠ (l, m) →
      ∫ ω, inner ℝ (noise ω i j) (noise ω l m) ∂μ = 0) :
    sSup ((fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ∫ ω, ‖pricerGlobalEstimate (τPS ω) (τ ω) A x (noise ω) - sampleMean x‖ ^ 2 ∂μ) ''
        {x | ∀ i, ‖x i‖ ≤ R}) ≤
      tivUpperBound R p P E A + pivUpperBound d p P Sigma := by
  refine csSup_le ⟨_, ⟨fun _ ↦ 0, fun _ ↦ by simpa using hR, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact pricer_mse_le_tiv_add_piv μ τPS τ noise R p P E A Sigma x hR hx hp0 hp1 hP0 hP1
    hPdiag hEdiag hE hA hτPS hτ hnoise hIndep hInt1 hInt2 hIntNoiseInner hMom1 hMom2
    hMeanNoise hNoiseVar hNoiseUncorr

/-- Counterexample showing that `tivUpperBoundPaper` (using $(\sum_i (S_i - 1))^2$) can strictly
underestimate the true MSE on a deterministic two-node network ($n = 2$, $d = 1$, $R = 1$,
$\mathbf{p} = \mathbf{1}$, $\mathbf{P} = \mathbf{1}$, $\mathbf{E} = \mathbf{1}$,
$\mathbf{A} = \mathrm{diag}(2, 0)$, $\mathbf{\Sigma} = \mathbf{0}$, $x_0 = (1)$,
$x_1 = (-1)$), whereas the repaired `tivUpperBound` equals the true MSE $1$. -/
theorem tivUpperBoundPaper_counterexample :
    let p : Fin 2 → ℝ := fun _ ↦ 1
    let P : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let E : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let A : Fin 2 → Fin 2 → ℝ := ![![2, 0], ![0, 0]]
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![EuclideanSpace.single (0 : Fin 1) 1, EuclideanSpace.single (0 : Fin 1) (-1)]
    (∀ i, ‖x i‖ ≤ (1 : ℝ)) ∧ (∀ i j, 0 ≤ A i j) ∧
    ‖pricerGlobalEstimate p P A x 0 - sampleMean x‖ ^ 2 = 1 ∧
    tivUpperBoundPaper 1 p P E A = 0 ∧ tivUpperBound 1 p P E A = 1 ∧
    tivUpperBoundPaper 1 p P E A + pivUpperBound 1 p P 0 <
      ‖pricerGlobalEstimate p P A x 0 - sampleMean x‖ ^ 2 ∧
    ‖pricerGlobalEstimate p P A x 0 - sampleMean x‖ ^ 2 ≤
      tivUpperBound 1 p P E A + pivUpperBound 1 p P 0 := by
  intro p P E A x
  have hx0 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hx1 : ‖EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hmean : sampleMean x = 0 := by
    ext k; fin_cases k; simp [x, sampleMean_apply, Fin.sum_univ_two]
  have hest : pricerGlobalEstimate p P A x 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext k; fin_cases k
    simp [p, P, A, x, pricerGlobalEstimate_apply, pricerLocalSignal_apply, Fin.sum_univ_two]
  have hmse : ‖pricerGlobalEstimate p P A x 0 - sampleMean x‖ ^ 2 = 1 := by
    rw [hest, hmean, sub_zero, hx0, one_pow]
  have hpaper : tivUpperBoundPaper 1 p P E A = 0 := by
    simp [p, P, E, A, tivUpperBoundPaper_apply, expectedNodeWeight_apply, Fin.sum_univ_two]
  have hrep : tivUpperBound 1 p P E A = 1 := by
    simp [p, P, E, A, tivUpperBound_apply, expectedNodeWeight_apply, Fin.sum_univ_two]; norm_num
  have hpiv : pivUpperBound 1 p P 0 = 0 := by simp [pivUpperBound_apply]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, hmse, hpaper, hrep, by linarith, by linarith⟩
  · fin_cases i <;> simp [x, hx0, hx1]
  · fin_cases i <;> fin_cases j <;> simp [A]

end Papers.arxiv_2406_03766
