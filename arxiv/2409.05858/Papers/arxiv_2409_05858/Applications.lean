module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arijit Chakrabarty, Rajat Subhra Hazra,
   Moumanti Podder, "Largest eigenvalue of positive mean Gaussian matrices", arXiv:2409.05858,
   https://arxiv.org/abs/2409.05858. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05858.GaussianFieldModels
public import Papers.arxiv_2409_05858.MainTheorem

/-!
# Concrete Gaussian Ensemble Applications and Standing-Assumption Counterexamples

This module connects the asymptotic spectral theorems of `MainTheorem` with the concrete Kolmogorov
path-space Gaussian field realizations of `GaussianFieldModels` and `Setup` for Arijit Chakrabarty,
Rajat Subhra Hazra, and Moumanti Podder, *"Largest eigenvalue of positive mean Gaussian matrices"*
(`arXiv:2409.05858v2`), under standard Lean axioms:

1. **Unconditional independent Wigner ensemble specializations (`iidBenchmarkLaw`)**:
   end-to-end Gaussian weak convergence of `λ_1(A_N) - 2Nθ` to `N((2θ)⁻¹ η², 2η²)` on the concrete
   independent field `iidBenchmarkLaw θ η`, the Füredi–Komlós parameterization `λ_1(A_N) - Nμ ⇒
   N(η² / μ, 2η²)` for entry mean `μ = 2θ > 0`, and the `ℕ+`-indexed `eigenvalues₀` formulation.
2. **Unconditional anisotropic correlated 2D stationary Gaussian ensemble
   (`correlatedBenchmarkLaw`)**:
   end-to-end Gaussian weak convergence of `λ_1(A_N) - 2Nθ` to `N(79 / (36θ), 121 / 9)` on a
   genuinely correlated stationary Gaussian field with distinct nonzero horizontal and vertical
   nearest-neighbor covariances (`R(1, 0) = 1/2`, `R(0, 1) = 1/3`), verifying joint intended-domain
   non-vacuity of the main theorem.
3. **Degenerate covariance-sum shift behavior (`zeroSumGaussianLaw`)**:
   under the concrete unit-mean stationary Gaussian process `zeroSumGaussianLaw` (`θ = 1 > 0`,
   absolutely summable covariance kernel, `∑_{i, j} R(i, j) = 0`), `λ_1(A_N) - 2N` converges in
   probability to `1` (`α = 1`) and does not converge in probability to `0`, providing a
   standing-assumption-compliant witness for the degenerate-sum remark.
4. **Unnormalized top-eigenvector overlap growth**:
   for every stationary Gaussian process satisfying the standing setup assumptions (`0 < θ`,
   Gaussianity, shift stationarity, constant mean `θ`, and `Summable |covKernel|`) and every unit
   top-eigenvector family `v_N`, the unnormalized inner product `1_N' v_N` does not converge in
   probability to `1` (since `N^{-1/2} |1_N' v_N| → 1` in probability implies `|1_N' v_N| → ∞`),
   packaged with an explicit witness on `correlatedBenchmarkLaw 1` satisfying every standing
   assumption including `∑_{i, j} R(i, j) ≠ 0`.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2409.05858»`:

* `tendstoInDistribution_largestEigenvalue_iidBenchmarkLaw`,
  `tendstoInDistribution_largestEigenvalue_iidBenchmarkLaw_mean`,
  `tendsto_probabilityMeasure_eigenvalues₀_iidBenchmarkLaw`:
  unconditional normal weak-convergence theorems on `iidBenchmarkLaw`.
* `tendstoInDistribution_largestEigenvalue_correlatedBenchmarkLaw`,
  `tendsto_probabilityMeasure_eigenvalues₀_correlatedBenchmarkLaw`,
  `exists_correlated_stationary_gaussian_tendstoInDistribution`:
  unconditional normal weak-convergence theorems and end-to-end correlated non-vacuity witness on
  `correlatedBenchmarkLaw`.
* `tendstoInMeasure_largestEigenvalue_sub_zeroSumGaussianLaw`,
  `not_tendstoInMeasure_largestEigenvalue_sub_zero_zeroSumGaussianLaw`,
  `exists_stationary_gaussian_tsum_zero_not_tendstoInMeasure_zero`:
  in-probability convergence to `1` and non-convergence to `0` for `zeroSumGaussianLaw`, together
  with an existential counterexample for the degenerate-sum remark.
* `not_tendstoInMeasure_onesVec_dotProduct_one`,
  `not_tendstoInMeasure_onesVec_dotProduct_canonicalTopEigenvector`,
  `exists_stationary_gaussian_not_tendstoInMeasure_onesVec_dotProduct_one`:
  universal non-convergence of `1_N' v_N` to `1` for unit top eigenvectors and standing-assumption
  existential witness on `correlatedBenchmarkLaw 1`.

## Source correspondence

* `main.tex`:
  * Section 1, equation `(1.1)` (lines 98–101), and Section 2 (lines 154–156): classical
    independent Wigner Gaussian specialization and Füredi–Komlós limit.
  * Section 2, Theorem 2.1 (lines 134–147): end-to-end instantiation on an anisotropic correlated
    stationary 2D Gaussian field.
  * Section 2, Remark 2.1 (lines 149–153), and Section 3, `(3.14)` (line 363): degenerate
    covariance-sum remark (`zeroSumGaussianLaw` gives a standing-assumption witness with
    `∑_{i, j} R(i, j) = 0` and `λ_1(A_N) - 2N → 1` in probability) and top-eigenvector overlap
    normalization (`N^{-1/2} |1_N' v| → 1` in probability).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology WithLp
open scoped BigOperators ENNReal NNReal ProbabilityTheory Matrix

namespace Papers.arxiv_2409_05858

/-! ### 1. Unconditional independent Wigner Gaussian specializations -/

section IndependentWigner

/-- Unconditional normal weak convergence for the concrete independent Gaussian field
`iidBenchmarkLaw θ η` (`θ > 0`, `η ≠ 0`): `λ_1(A_N) - 2Nθ` converges in distribution to
`N((2θ)⁻¹ η², 2η²)`. -/
theorem tendstoInDistribution_largestEigenvalue_iidBenchmarkLaw {θ η : ℝ}
    (hθ : 0 < θ) (hη : η ≠ 0) :
    TendstoInDistribution
      (fun (N : ℕ) (ω : (ℤ × ℤ) → ℝ) ↦
        largestEigenvalue (fun p ω' ↦ ω' p) N ω - 2 * (N : ℝ) * θ)
      atTop id (fun _ ↦ iidBenchmarkLaw θ η)
      (gaussianReal ((2 * θ)⁻¹ * η ^ 2)
        (NNReal.mk (2 * η ^ 2) (mul_nonneg zero_le_two (sq_nonneg η)))) := by
  refine tendstoInDistribution_largestEigenvalue_of_iid_covKernel
    (isGaussianProcess_eval_iidBenchmarkLaw θ η)
    (isStationaryProcess_eval_iidBenchmarkLaw θ η) hθ
    (integral_eval_iidBenchmarkLaw θ η) hη ?_ ?_
  · simp [covKernel_eval_iidBenchmarkLaw]
  · intro i j hij
    rw [covKernel_eval_iidBenchmarkLaw]
    rcases hij with hi | hj
    · simp [hi]
    · simp [hj]

/-- Füredi–Komlós parameterization on `iidBenchmarkLaw (μ / 2) η`: when the symmetric Wigner matrix
`A_N` has common entry mean `μ > 0` and off-diagonal entry variance `η²` (`η ≠ 0`),
`λ_1(A_N) - Nμ` converges in distribution to `N(η² / μ, 2η²)`. -/
theorem tendstoInDistribution_largestEigenvalue_iidBenchmarkLaw_mean {μ η : ℝ}
    (hμ : 0 < μ) (hη : η ≠ 0) :
    TendstoInDistribution
      (fun (N : ℕ) (ω : (ℤ × ℤ) → ℝ) ↦
        largestEigenvalue (fun p ω' ↦ ω' p) N ω - (N : ℝ) * μ)
      atTop id (fun _ ↦ iidBenchmarkLaw (μ / 2) η)
      (gaussianReal (η ^ 2 / μ)
        (NNReal.mk (2 * η ^ 2) (mul_nonneg zero_le_two (sq_nonneg η)))) := by
  have h := tendstoInDistribution_largestEigenvalue_iidBenchmarkLaw (half_pos hμ) hη
  have hmean_eq : (2 * (μ / 2))⁻¹ * η ^ 2 = η ^ 2 / μ := by
    field_simp [hμ.ne']
  have hshift_eq :
      (fun (N : ℕ) (ω : (ℤ × ℤ) → ℝ) ↦
        largestEigenvalue (fun p ω' ↦ ω' p) N ω - 2 * (N : ℝ) * (μ / 2)) =
      fun (N : ℕ) (ω : (ℤ × ℤ) → ℝ) ↦
        largestEigenvalue (fun p ω' ↦ ω' p) N ω - (N : ℝ) * μ := by
    ext N ω
    ring
  rwa [hmean_eq, hshift_eq] at h

/-- Pure-`eigenvalues₀` `ℕ+`-indexed weak-convergence corollary on `iidBenchmarkLaw θ η` (`θ > 0`,
`η ≠ 0`). -/
theorem tendsto_probabilityMeasure_eigenvalues₀_iidBenchmarkLaw {θ η : ℝ}
    (hθ : 0 < θ) (hη : η ≠ 0) :
    Tendsto
      (fun N : ℕ+ ↦
        ((iidBenchmarkLaw θ η).map (fun ω ↦
          (isHermitian_symmGaussianMatrix (fun p (ω' : (ℤ × ℤ) → ℝ) ↦ ω' p) (N : ℕ) ω).eigenvalues₀
            ⟨0, by simp [N.pos]⟩ - 2 * ((N : ℕ) : ℝ) * θ)).toProbabilityMeasure)
      atTop
      (𝓝 (gaussianReal ((2 * θ)⁻¹ * η ^ 2)
        (NNReal.mk (2 * η ^ 2) (mul_nonneg zero_le_two (sq_nonneg η)))).toProbabilityMeasure) := by
  have hsum_ne :
      (∑' i : ℤ, ∑' j : ℤ,
        covKernel (fun p (ω' : (ℤ × ℤ) → ℝ) ↦ ω' p) (iidBenchmarkLaw θ η) i j) ≠ 0 := by
    intro hzero
    have hvar := asymptoticVar_iidBenchmarkLaw θ η
    rw [asymptoticVar_def, hzero, mul_zero] at hvar
    exact (by positivity : 0 < 2 * η ^ 2).ne hvar
  have hmain := tendsto_probabilityMeasure_eigenvalues₀_zero_sub
    (isGaussianProcess_eval_iidBenchmarkLaw θ η)
    (isStationaryProcess_eval_iidBenchmarkLaw θ η) hθ
    (integral_eval_iidBenchmarkLaw θ η)
    (summable_abs_covKernel_iidBenchmarkLaw θ η) hsum_ne
  have hnn :
      (asymptoticVar (fun p (ω' : (ℤ × ℤ) → ℝ) ↦ ω' p) (iidBenchmarkLaw θ η)).toNNReal =
        NNReal.mk (2 * η ^ 2) (mul_nonneg zero_le_two (sq_nonneg η)) := by
    apply NNReal.coe_injective
    rw [asymptoticVar_iidBenchmarkLaw,
      Real.coe_toNNReal _ (mul_nonneg zero_le_two (sq_nonneg η))]
    rfl
  rwa [asymptoticMean_iidBenchmarkLaw, hnn] at hmain

end IndependentWigner

/-! ### 2. Unconditional anisotropic correlated 2D Gaussian specializations -/

section CorrelatedEnsemble

/-- Unconditional normal weak convergence for the genuinely correlated, anisotropic stationary
Gaussian field `correlatedBenchmarkLaw θ` (`θ > 0`): `λ_1(A_N) - 2Nθ` converges in distribution to
`N(79 / (36θ), 121 / 9)`. -/
theorem tendstoInDistribution_largestEigenvalue_correlatedBenchmarkLaw {θ : ℝ} (hθ : 0 < θ) :
    TendstoInDistribution
      (fun (N : ℕ) (ω : (ℤ × ℤ) → ℝ) ↦
        largestEigenvalue (fun p ω' ↦ ω' p) N ω - 2 * (N : ℝ) * θ)
      atTop id (fun _ ↦ correlatedBenchmarkLaw θ)
      (gaussianReal (79 / (36 * θ)) (NNReal.mk (121 / 9) (by norm_num))) := by
  have hmain := tendstoInDistribution_largestEigenvalue_sub
    (isGaussianProcess_eval_correlatedBenchmarkLaw θ)
    (isStationaryProcess_eval_correlatedBenchmarkLaw θ) hθ
    (integral_eval_correlatedBenchmarkLaw θ)
    (summable_abs_covKernel_correlatedBenchmarkLaw θ)
    (tsum_covKernel_correlatedBenchmarkLaw_ne_zero θ)
  have hnn :
      (asymptoticVar (fun p (ω' : (ℤ × ℤ) → ℝ) ↦ ω' p) (correlatedBenchmarkLaw θ)).toNNReal =
        NNReal.mk (121 / 9) (by norm_num) := by
    apply NNReal.coe_injective
    rw [asymptoticVar_correlatedBenchmarkLaw, Real.coe_toNNReal _ (by norm_num)]
    rfl
  rwa [asymptoticMean_correlatedBenchmarkLaw, hnn] at hmain

/-- Pure-`eigenvalues₀` `ℕ+`-indexed weak-convergence corollary on `correlatedBenchmarkLaw θ`
(`θ > 0`). -/
theorem tendsto_probabilityMeasure_eigenvalues₀_correlatedBenchmarkLaw {θ : ℝ} (hθ : 0 < θ) :
    Tendsto
      (fun N : ℕ+ ↦
        ((correlatedBenchmarkLaw θ).map (fun ω ↦
          (isHermitian_symmGaussianMatrix (fun p (ω' : (ℤ × ℤ) → ℝ) ↦ ω' p) (N : ℕ) ω).eigenvalues₀
            ⟨0, by simp [N.pos]⟩ - 2 * ((N : ℕ) : ℝ) * θ)).toProbabilityMeasure)
      atTop
      (𝓝 (gaussianReal (79 / (36 * θ))
        (NNReal.mk (121 / 9) (by norm_num))).toProbabilityMeasure) := by
  have hmain := tendsto_probabilityMeasure_eigenvalues₀_zero_sub
    (isGaussianProcess_eval_correlatedBenchmarkLaw θ)
    (isStationaryProcess_eval_correlatedBenchmarkLaw θ) hθ
    (integral_eval_correlatedBenchmarkLaw θ)
    (summable_abs_covKernel_correlatedBenchmarkLaw θ)
    (tsum_covKernel_correlatedBenchmarkLaw_ne_zero θ)
  have hnn :
      (asymptoticVar (fun p (ω' : (ℤ × ℤ) → ℝ) ↦ ω' p) (correlatedBenchmarkLaw θ)).toNNReal =
        NNReal.mk (121 / 9) (by norm_num) := by
    apply NNReal.coe_injective
    rw [asymptoticVar_correlatedBenchmarkLaw, Real.coe_toNNReal _ (by norm_num)]
    rfl
  rwa [asymptoticMean_correlatedBenchmarkLaw, hnn] at hmain

/-- End-to-end correlated non-vacuity witness: for every `θ > 0`, there exists a nontrivial
probability space carrying an anisotropic stationary Gaussian field (`R(1, 0) = 1/2`,
`R(0, 1) = 1/3`) satisfying every standing hypothesis and realizing normal weak convergence of
`λ_1(A_N) - 2Nθ` to `N(α, σ²)` with `α = 79 / (36θ)` and `σ² = 121 / 9`. -/
theorem exists_correlated_stationary_gaussian_tendstoInDistribution {θ : ℝ} (hθ : 0 < θ) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Z : ℤ × ℤ → Ω → ℝ),
      IsGaussianProcess Z P ∧ IsStationaryProcess Z P ∧
      (∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) ∧
      Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|) ∧
      (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) ≠ 0 ∧
      covKernel Z P 1 0 = 1 / 2 ∧ covKernel Z P 0 1 = 1 / 3 ∧
      covKernel Z P 1 0 ≠ covKernel Z P 0 1 ∧
      asymptoticMean Z P θ = 79 / (36 * θ) ∧ asymptoticVar Z P = 121 / 9 ∧
      TendstoInDistribution (fun (N : ℕ) ω ↦ largestEigenvalue Z N ω - 2 * (N : ℝ) * θ)
        atTop id (fun _ ↦ P)
        (gaussianReal (asymptoticMean Z P θ) (asymptoticVar Z P).toNNReal) := by
  refine ⟨(ℤ × ℤ) → ℝ, inferInstance, inferInstance, correlatedBenchmarkLaw θ, inferInstance,
    fun p ω ↦ ω p, isGaussianProcess_eval_correlatedBenchmarkLaw θ,
    isStationaryProcess_eval_correlatedBenchmarkLaw θ, integral_eval_correlatedBenchmarkLaw θ,
    summable_abs_covKernel_correlatedBenchmarkLaw θ,
    tsum_covKernel_correlatedBenchmarkLaw_ne_zero θ,
    covKernel_correlatedBenchmarkLaw_one_zero θ, covKernel_correlatedBenchmarkLaw_zero_one θ, ?_,
    asymptoticMean_correlatedBenchmarkLaw θ, asymptoticVar_correlatedBenchmarkLaw θ,
    tendstoInDistribution_largestEigenvalue_sub
      (isGaussianProcess_eval_correlatedBenchmarkLaw θ)
      (isStationaryProcess_eval_correlatedBenchmarkLaw θ) hθ
      (integral_eval_correlatedBenchmarkLaw θ)
      (summable_abs_covKernel_correlatedBenchmarkLaw θ)
      (tsum_covKernel_correlatedBenchmarkLaw_ne_zero θ)⟩
  rw [covKernel_correlatedBenchmarkLaw_one_zero, covKernel_correlatedBenchmarkLaw_zero_one]
  norm_num

end CorrelatedEnsemble

/-! ### 3. Degenerate covariance-sum shift behavior (`zeroSumGaussianLaw`) -/

section DegenerateSumCounterexample

/-- Under the unit-mean stationary Gaussian law `zeroSumGaussianLaw` (where
`∑_{i, j} R(i, j) = 0`), `λ_1(A_N) - 2N` converges in probability to the nonzero shift `1`. -/
theorem tendstoInMeasure_largestEigenvalue_sub_zeroSumGaussianLaw :
    TendstoInMeasure zeroSumGaussianLaw
      (fun (N : ℕ) (ω : (ℤ × ℤ) → ℝ) ↦
        largestEigenvalue (fun p ω' ↦ ω' p) N ω - 2 * (N : ℝ))
      atTop (fun _ ↦ (1 : ℝ)) := by
  have h := tendstoInMeasure_largestEigenvalue_sub_of_tsum_covKernel_eq_zero
    isGaussianProcess_eval_zeroSumGaussianLaw
    isStationaryProcess_eval_zeroSumGaussianLaw zero_lt_one
    integral_eval_zeroSumGaussianLaw
    summable_abs_covKernel_zeroSumGaussianLaw
    tsum_covKernel_zeroSumGaussianLaw
  simpa only [mul_one, asymptoticMean_zeroSumGaussianLaw] using h

/-- Under `zeroSumGaussianLaw`, `λ_1(A_N) - 2N` does not converge in probability to `0`. -/
theorem not_tendstoInMeasure_largestEigenvalue_sub_zero_zeroSumGaussianLaw :
    ¬ TendstoInMeasure zeroSumGaussianLaw
      (fun (N : ℕ) (ω : (ℤ × ℤ) → ℝ) ↦
        largestEigenvalue (fun p ω' ↦ ω' p) N ω - 2 * (N : ℝ))
      atTop 0 := by
  have hiff := tendstoInMeasure_largestEigenvalue_sub_zero_iff_of_tsum_covKernel_eq_zero
    isGaussianProcess_eval_zeroSumGaussianLaw
    isStationaryProcess_eval_zeroSumGaussianLaw zero_lt_one
    integral_eval_zeroSumGaussianLaw
    summable_abs_covKernel_zeroSumGaussianLaw
    tsum_covKernel_zeroSumGaussianLaw
  rw [asymptoticMean_zeroSumGaussianLaw] at hiff
  simpa only [mul_one, one_ne_zero, iff_false] using hiff

/-- Existential witness showing that a stationary Gaussian field on `ℤ × ℤ` with positive mean
`θ > 0` and absolutely summable covariance kernel satisfying `∑_{i, j} R(i, j) = 0` can have
`asymptoticMean Z P θ ≠ 0`, so `λ_1(A_N) - 2Nθ` converges in probability to `asymptoticMean Z P θ`
and does not converge in probability to `0`. -/
theorem exists_stationary_gaussian_tsum_zero_not_tendstoInMeasure_zero :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Z : ℤ × ℤ → Ω → ℝ) (θ : ℝ),
      0 < θ ∧ IsGaussianProcess Z P ∧ IsStationaryProcess Z P ∧
      (∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) ∧
      Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|) ∧
      (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) = 0 ∧
      asymptoticMean Z P θ ≠ 0 ∧
      TendstoInMeasure P (fun (N : ℕ) ω ↦ largestEigenvalue Z N ω - 2 * (N : ℝ) * θ)
        atTop (fun _ ↦ asymptoticMean Z P θ) ∧
      ¬ TendstoInMeasure P (fun (N : ℕ) ω ↦ largestEigenvalue Z N ω - 2 * (N : ℝ) * θ)
        atTop 0 := by
  refine ⟨(ℤ × ℤ) → ℝ, inferInstance, inferInstance, zeroSumGaussianLaw, inferInstance,
    fun p ω ↦ ω p, 1, zero_lt_one, isGaussianProcess_eval_zeroSumGaussianLaw,
    isStationaryProcess_eval_zeroSumGaussianLaw, integral_eval_zeroSumGaussianLaw,
    summable_abs_covKernel_zeroSumGaussianLaw, tsum_covKernel_zeroSumGaussianLaw, ?_,
    tendstoInMeasure_largestEigenvalue_sub_of_tsum_covKernel_eq_zero
      isGaussianProcess_eval_zeroSumGaussianLaw isStationaryProcess_eval_zeroSumGaussianLaw
      zero_lt_one integral_eval_zeroSumGaussianLaw summable_abs_covKernel_zeroSumGaussianLaw
      tsum_covKernel_zeroSumGaussianLaw, ?_⟩
  · rw [asymptoticMean_zeroSumGaussianLaw]
    exact one_ne_zero
  · simpa only [mul_one] using not_tendstoInMeasure_largestEigenvalue_sub_zero_zeroSumGaussianLaw

end DegenerateSumCounterexample

/-! ### 4. Unnormalized top-eigenvector overlap discrepancy and counterexample -/

section EigenvectorOverlapCounterexample

/-- For every stationary Gaussian field on `ℤ × ℤ` with positive mean `θ > 0` and absolutely
summable covariance kernel, and for every unit top-eigenvector family `v`, the unnormalized inner
product `1_N' v_N` does not converge in `P`-probability to `1`. -/
theorem not_tendstoInMeasure_onesVec_dotProduct_one {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|))
    {v : (N : ℕ) → Ω → EuclideanSpace ℝ (Fin N)}
    (hv : ∀ N, 0 < N → ∀ ω, ‖v N ω‖ = 1 ∧
      symmGaussianMatrix Z N ω *ᵥ (v N ω).ofLp = largestEigenvalue Z N ω • (v N ω).ofLp) :
    ¬ TendstoInMeasure P (fun (N : ℕ) ω ↦ onesVec N ⬝ᵥ (v N ω).ofLp)
      atTop (fun _ ↦ (1 : ℝ)) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  intro hconv
  have h1 := (tendstoInMeasure_iff_norm.mp hconv) 1 zero_lt_one
  have h2 := (tendstoInMeasure_iff_norm.mp
    (tendstoInMeasure_inv_sqrt_mul_abs_onesVec_dotProduct hZ hstat hθ hmean hsum hv))
    (1 / 2) (by norm_num)
  have hsum_zero : Tendsto (fun N : ℕ ↦
      P {ω | 1 ≤ ‖onesVec N ⬝ᵥ (v N ω).ofLp - 1‖} +
        P {ω | 1 / 2 ≤ ‖(Real.sqrt (N : ℝ))⁻¹ * |onesVec N ⬝ᵥ (v N ω).ofLp| - 1‖})
      atTop (𝓝 0) := by
    simpa using h1.add h2
  have hone_le : ∀ᶠ N : ℕ in atTop, (1 : ℝ≥0∞) ≤
      P {ω | 1 ≤ ‖onesVec N ⬝ᵥ (v N ω).ofLp - 1‖} +
        P {ω | 1 / 2 ≤ ‖(Real.sqrt (N : ℝ))⁻¹ * |onesVec N ⬝ᵥ (v N ω).ofLp| - 1‖} := by
    filter_upwards [eventually_ge_atTop 16] with N hN
    have hNR : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsqrt_ge : (4 : ℝ) ≤ Real.sqrt (N : ℝ) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have huniv : (Set.univ : Set Ω) ⊆
        {ω | 1 ≤ ‖onesVec N ⬝ᵥ (v N ω).ofLp - 1‖} ∪
          {ω | 1 / 2 ≤ ‖(Real.sqrt (N : ℝ))⁻¹ * |onesVec N ⬝ᵥ (v N ω).ofLp| - 1‖} := by
      intro ω _
      simp only [Set.mem_union, Set.mem_ofPred_eq, Real.norm_eq_abs]
      by_cases hlt : 1 ≤ |onesVec N ⬝ᵥ (v N ω).ofLp - 1|
      · exact Or.inl hlt
      · refine Or.inr ?_
        push Not at hlt
        set x : ℝ := onesVec N ⬝ᵥ (v N ω).ofLp
        have hx_abs : |x| ≤ 2 := by
          have htri := abs_add_le (x - 1) 1
          rw [sub_add_cancel, abs_one] at htri
          linarith
        have hinv_le : (Real.sqrt (N : ℝ))⁻¹ ≤ (4 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) hsqrt_ge
        have hprod_le : (Real.sqrt (N : ℝ))⁻¹ * |x| ≤ 1 / 2 := by
          calc
            (Real.sqrt (N : ℝ))⁻¹ * |x| ≤ (4 : ℝ)⁻¹ * 2 :=
              mul_le_mul hinv_le hx_abs (abs_nonneg x) (by positivity)
            _ = 1 / 2 := by norm_num
        have hsub_ge : 1 / 2 ≤ 1 - (Real.sqrt (N : ℝ))⁻¹ * |x| := by linarith
        exact hsub_ge.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    calc
      (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P ({ω | 1 ≤ ‖onesVec N ⬝ᵥ (v N ω).ofLp - 1‖} ∪
            {ω | 1 / 2 ≤ ‖(Real.sqrt (N : ℝ))⁻¹ * |onesVec N ⬝ᵥ (v N ω).ofLp| - 1‖}) :=
          measure_mono huniv
      _ ≤ P {ω | 1 ≤ ‖onesVec N ⬝ᵥ (v N ω).ofLp - 1‖} +
            P {ω | 1 / 2 ≤ ‖(Real.sqrt (N : ℝ))⁻¹ * |onesVec N ⬝ᵥ (v N ω).ofLp| - 1‖} :=
          measure_union_le _ _
  have hle_zero : (1 : ℝ≥0∞) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hsum_zero hone_le
  exact one_ne_zero (le_antisymm hle_zero zero_le)

/-- Specializing `not_tendstoInMeasure_onesVec_dotProduct_one` to `canonicalTopEigenvector Z`:
`1_N' v_N` does not converge in `P`-probability to `1`. -/
theorem not_tendstoInMeasure_onesVec_dotProduct_canonicalTopEigenvector {Ω : Type*}
    [MeasurableSpace Ω] {Z : ℤ × ℤ → Ω → ℝ} {P : Measure Ω} {θ : ℝ}
    (hZ : IsGaussianProcess Z P) (hstat : IsStationaryProcess Z P) (hθ : 0 < θ)
    (hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ)
    (hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|)) :
    ¬ TendstoInMeasure P
      (fun (N : ℕ) ω ↦ onesVec N ⬝ᵥ (canonicalTopEigenvector Z N ω).ofLp)
      atTop (fun _ ↦ (1 : ℝ)) :=
  not_tendstoInMeasure_onesVec_dotProduct_one hZ hstat hθ hmean hsum fun _ hN ω ↦
    ⟨norm_canonicalTopEigenvector Z hN ω, mulVec_canonicalTopEigenvector Z hN ω⟩

/-- Existential witness on `correlatedBenchmarkLaw 1` satisfying every standing setup hypothesis
(`0 < θ`, Gaussianity, shift stationarity, constant mean `θ`, `Summable |covKernel|`, and
`∑_{i, j} R(i, j) ≠ 0`) for which `(Real.sqrt N)⁻¹ * |1_N' v_N|` converges in `P`-probability to
`1` while the unnormalized inner product `1_N' v_N` does not converge in `P`-probability to `1` for
`canonicalTopEigenvector Z` and for every unit top-eigenvector family `v`. -/
theorem exists_stationary_gaussian_not_tendstoInMeasure_onesVec_dotProduct_one :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Z : ℤ × ℤ → Ω → ℝ) (θ : ℝ),
      0 < θ ∧ IsGaussianProcess Z P ∧ IsStationaryProcess Z P ∧
      (∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) ∧
      Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|) ∧
      (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) ≠ 0 ∧
      TendstoInMeasure P
        (fun (N : ℕ) ω ↦
          (Real.sqrt (N : ℝ))⁻¹ * |onesVec N ⬝ᵥ (canonicalTopEigenvector Z N ω).ofLp|)
        atTop (fun _ ↦ (1 : ℝ)) ∧
      ¬ TendstoInMeasure P
        (fun (N : ℕ) ω ↦ onesVec N ⬝ᵥ (canonicalTopEigenvector Z N ω).ofLp)
        atTop (fun _ ↦ (1 : ℝ)) ∧
      ∀ v : (N : ℕ) → Ω → EuclideanSpace ℝ (Fin N),
        (∀ N, 0 < N → ∀ ω, ‖v N ω‖ = 1 ∧
          symmGaussianMatrix Z N ω *ᵥ (v N ω).ofLp = largestEigenvalue Z N ω • (v N ω).ofLp) →
        TendstoInMeasure P
          (fun (N : ℕ) ω ↦ (Real.sqrt (N : ℝ))⁻¹ * |onesVec N ⬝ᵥ (v N ω).ofLp|)
          atTop (fun _ ↦ (1 : ℝ)) ∧
        ¬ TendstoInMeasure P
          (fun (N : ℕ) ω ↦ onesVec N ⬝ᵥ (v N ω).ofLp)
          atTop (fun _ ↦ (1 : ℝ)) := by
  let P : Measure ((ℤ × ℤ) → ℝ) := correlatedBenchmarkLaw 1
  let Z : ℤ × ℤ → ((ℤ × ℤ) → ℝ) → ℝ := fun p ω ↦ ω p
  have hZ : IsGaussianProcess Z P := isGaussianProcess_eval_correlatedBenchmarkLaw 1
  have hstat : IsStationaryProcess Z P := isStationaryProcess_eval_correlatedBenchmarkLaw 1
  have hmean : ∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = 1 := integral_eval_correlatedBenchmarkLaw 1
  have hsum : Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|) :=
    summable_abs_covKernel_correlatedBenchmarkLaw 1
  have hcan : ∀ N, 0 < N → ∀ ω, ‖canonicalTopEigenvector Z N ω‖ = 1 ∧
      symmGaussianMatrix Z N ω *ᵥ (canonicalTopEigenvector Z N ω).ofLp =
        largestEigenvalue Z N ω • (canonicalTopEigenvector Z N ω).ofLp :=
    fun _ hN ω ↦ ⟨norm_canonicalTopEigenvector Z hN ω, mulVec_canonicalTopEigenvector Z hN ω⟩
  refine ⟨(ℤ × ℤ) → ℝ, inferInstance, inferInstance, P, inferInstance, Z, 1, zero_lt_one,
    hZ, hstat, hmean, hsum, tsum_covKernel_correlatedBenchmarkLaw_ne_zero 1,
    tendstoInMeasure_inv_sqrt_mul_abs_onesVec_dotProduct hZ hstat zero_lt_one hmean hsum hcan,
    not_tendstoInMeasure_onesVec_dotProduct_canonicalTopEigenvector hZ hstat zero_lt_one hmean hsum,
    fun v hv ↦
      ⟨tendstoInMeasure_inv_sqrt_mul_abs_onesVec_dotProduct hZ hstat zero_lt_one hmean hsum hv,
        not_tendstoInMeasure_onesVec_dotProduct_one hZ hstat zero_lt_one hmean hsum hv⟩⟩

end EigenvectorOverlapCounterexample

end Papers.arxiv_2409_05858
