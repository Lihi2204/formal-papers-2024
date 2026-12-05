module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Holden, "Some properties of Euler
   capital allocation", arXiv:2405.00606 (v1), https://arxiv.org/abs/2405.00606. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00606.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.LogNormal.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Lognormal Calibration and Simulation Estimators for Euler Capital Allocation

This module formalizes Section 7 (Example 5) of Lars Holden, *Some properties of Euler capital
allocation* (`arXiv:2405.00606v1`):

- Exact expectation of shifted lognormal asset cash flows `a - exp(Y)` under Gaussian
  log-drivers `gaussianReal μ v` and calibration of `calibratedShift` (including Example 5's
  three-group parameter calibration `ex5_calibratedShift_expectations`).
- Order-statistic sorting (`sortedPortfolio`, `sortedAsset`), full-allocation identities for
  windowed direct Monte Carlo (`mcEulerVaREstimator`) and Importance Sampling
  (`isEulerVaREstimator`), positivity and density-reweighting identities (`isLikelihoodWeight`),
  and normalized cumulative sorted IS weights (`isCumWeight`).
- Hyperplane invariance (`OnVaRHyperplane`), Gaussian AR(1) kernel reversibility
  (`correlatedGaussianKernel_reversible`), Metropolis--Hastings detailed balance
  (`mhAcceptProb_detailed_balance`, `mcmcPairwiseMove_detailed_balance`,
  `mcmcPairwiseMove_lognormal_detailed_balance`, `ex5_mcmc_lognormal_detailed_balance`),
  formal refutation of omitting the Jacobian
  (`mcmcPairwiseMove_without_jacobian_not_detailed_balance`),
  and full allocation for the thinned MCMC estimator (`mcmcEulerVaREstimator_full_allocation`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_00606

section LognormalAndSimulation

/-- Shifted negative-lognormal single-asset cash flow `a - exp(y)` driven by Gaussian log-loss `y`.
-/
noncomputable def lognormalCashFlow (a y : ℝ) : ℝ :=
  a - Real.exp y

/-- Definitional equality for `lognormalCashFlow`. -/
lemma lognormalCashFlow_def (a : ℝ) :
    lognormalCashFlow a = fun y ↦ a - Real.exp y := by
  unfold lognormalCashFlow; rfl

/-- Pointwise evaluation of `lognormalCashFlow`. -/
@[simp] lemma lognormalCashFlow_apply (a y : ℝ) :
    lognormalCashFlow a y = a - Real.exp y := by
  unfold lognormalCashFlow; rfl

/-- Exact expectation of `lognormalCashFlow a` under `gaussianReal μ v`:
`E[a - exp(Y)] = a - exp(μ + v / 2)`. -/
theorem integral_lognormalCashFlow_gaussianReal (a μ : ℝ) (v : ℝ≥0) :
    (∫ y, lognormalCashFlow a y ∂gaussianReal μ v) = a - Real.exp (μ + (v : ℝ) / 2) := by
  have hint_const : Integrable (fun _ : ℝ ↦ a) (gaussianReal μ v) := integrable_const a
  have hint_exp : Integrable Real.exp (gaussianReal μ v) := by
    simpa using integrable_exp_mul_gaussianReal (μ := μ) (v := v) 1
  simp_rw [lognormalCashFlow_apply]
  rw [integral_sub hint_const hint_exp, integral_const, probReal_univ, one_smul]
  have hmgf : (∫ y, Real.exp y ∂gaussianReal μ v) = Real.exp (μ + (v : ℝ) / 2) := by
    have h1 := congr_fun (mgf_fun_id_gaussianReal (μ := μ) (v := v)) 1
    simpa [mgf] using h1
  rw [hmgf]

/-- Deterministic shift `a = r + exp(μ + v / 2)` calibrating `E[a - exp(Y)] = r` for
`Y ~ N(μ, v)`. -/
noncomputable def calibratedShift (r μ : ℝ) (v : ℝ≥0) : ℝ :=
  r + Real.exp (μ + (v : ℝ) / 2)

/-- Definitional equality for `calibratedShift`. -/
lemma calibratedShift_def (r μ : ℝ) (v : ℝ≥0) :
    calibratedShift r μ v = r + Real.exp (μ + (v : ℝ) / 2) := by
  unfold calibratedShift; rfl

/-- Pointwise evaluation of `calibratedShift`. -/
@[simp] lemma calibratedShift_apply (r μ : ℝ) (v : ℝ≥0) :
    calibratedShift r μ v = r + Real.exp (μ + (v : ℝ) / 2) := by
  unfold calibratedShift; rfl

/-- With `a = calibratedShift r μ v`, the expected cash flow under `gaussianReal μ v` equals `r`.
-/
theorem integral_lognormalCashFlow_calibratedShift (r μ : ℝ) (v : ℝ≥0) :
    (∫ y, lognormalCashFlow (calibratedShift r μ v) y ∂gaussianReal μ v) = r := by
  rw [integral_lognormalCashFlow_gaussianReal, calibratedShift_apply]
  ring

/-- Example 5 calibration (`σ = 0.5`, `v = 0.25`, `E[X_i] = 0.2`, `μ ∈ {0.44, 0.45, 0.47}`):
each of the three asset groups has expected cash flow `1 / 5` under `calibratedShift`. -/
theorem ex5_calibratedShift_expectations (μ : ℝ)
    (hμ : μ ∈ ({11 / 25, 9 / 20, 47 / 100} : Set ℝ)) :
    (∫ y, lognormalCashFlow (calibratedShift (1 / 5) μ (1 / 4 : ℝ≥0)) y
        ∂gaussianReal μ (1 / 4 : ℝ≥0)) = 1 / 5 := by
  rcases hμ with rfl | rfl | rfl <;>
    exact integral_lognormalCashFlow_calibratedShift (1 / 5) _ (1 / 4 : ℝ≥0)

/-- Empirical Monte Carlo Value-at-Risk estimator `-X^{(n_α)}` from sorted portfolio realizations.
-/
def mcVaREstimator (X_sorted : ℕ → ℝ) (n_α : ℕ) : ℝ :=
  -X_sorted n_α

/-- Definitional equality for `mcVaREstimator`. -/
lemma mcVaREstimator_def (X_sorted : ℕ → ℝ) (n_α : ℕ) :
    mcVaREstimator X_sorted n_α = -X_sorted n_α := by
  unfold mcVaREstimator; rfl

/-- Pointwise evaluation of `mcVaREstimator`. -/
@[simp] lemma mcVaREstimator_apply (X_sorted : ℕ → ℝ) (n_α : ℕ) :
    mcVaREstimator X_sorted n_α = -X_sorted n_α := by
  unfold mcVaREstimator; rfl

/-- Windowed Monte Carlo Euler VaR allocation estimator around quantile order index `n_α` with
half-window `b`. -/
noncomputable def mcEulerVaREstimator {ι : Type*} (X_asset_sorted : ι → ℕ → ℝ)
    (X_sorted : ℕ → ℝ) (n_α b : ℕ) (i : ι) : ℝ :=
  -((2 * (b : ℝ) + 1)⁻¹) * X_sorted n_α *
    ∑ j ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
      X_asset_sorted i ((n_α : ℤ) + j).toNat / X_sorted ((n_α : ℤ) + j).toNat

/-- Definitional equality for `mcEulerVaREstimator`. -/
lemma mcEulerVaREstimator_def {ι : Type*} (X_asset_sorted : ι → ℕ → ℝ)
    (X_sorted : ℕ → ℝ) (n_α b : ℕ) (i : ι) :
    mcEulerVaREstimator X_asset_sorted X_sorted n_α b i =
      -((2 * (b : ℝ) + 1)⁻¹) * X_sorted n_α *
        ∑ j ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
          X_asset_sorted i ((n_α : ℤ) + j).toNat / X_sorted ((n_α : ℤ) + j).toNat := by
  unfold mcEulerVaREstimator; rfl

/-- Pointwise evaluation of `mcEulerVaREstimator`. -/
@[simp] lemma mcEulerVaREstimator_apply {ι : Type*} (X_asset_sorted : ι → ℕ → ℝ)
    (X_sorted : ℕ → ℝ) (n_α b : ℕ) (i : ι) :
    mcEulerVaREstimator X_asset_sorted X_sorted n_α b i =
      -((2 * (b : ℝ) + 1)⁻¹) * X_sorted n_α *
        ∑ j ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
          X_asset_sorted i ((n_α : ℤ) + j).toNat / X_sorted ((n_α : ℤ) + j).toNat := by
  unfold mcEulerVaREstimator; rfl

private lemma card_Icc_neg_int_cast (b : ℕ) :
    ((Finset.Icc (-(b : ℤ)) (b : ℤ)).card : ℝ) = 2 * (b : ℝ) + 1 := by
  rw [Int.card_Icc]
  have hle : (0 : ℤ) ≤ (b : ℤ) + 1 - -(b : ℤ) := by omega
  have htoNat : (((b : ℤ) + 1 - -(b : ℤ)).toNat : ℤ) = 2 * (b : ℤ) + 1 := by omega
  exact_mod_cast htoNat

/-- Exact discrete full-allocation property of the windowed Monte Carlo Euler VaR estimator: if
the asset realizations sum to the portfolio realization at each index and no window realization
is zero, then the estimated Euler allocations sum to `mcVaREstimator X_sorted n_α`. -/
theorem mcEulerVaREstimator_full_allocation {ι : Type*} [Fintype ι]
    {X_asset_sorted : ι → ℕ → ℝ} {X_sorted : ℕ → ℝ} {n_α b : ℕ}
    (hsum : ∀ k, ∑ i : ι, X_asset_sorted i k = X_sorted k)
    (hnz : ∀ j ∈ Finset.Icc (-(b : ℤ)) (b : ℤ), X_sorted ((n_α : ℤ) + j).toNat ≠ 0) :
    ∑ i : ι, mcEulerVaREstimator X_asset_sorted X_sorted n_α b i =
      mcVaREstimator X_sorted n_α := by
  simp only [mcEulerVaREstimator_apply, mcVaREstimator_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
      (∑ i : ι, X_asset_sorted i ((n_α : ℤ) + j).toNat / X_sorted ((n_α : ℤ) + j).toNat) = 1 := by
    intro j hj
    rw [← Finset.sum_div, hsum, div_self (hnz j hj)]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_Icc_neg_int_cast]
  have hcard_ne : 2 * (b : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Window indices `n_α + j` are non-negative whenever `b ≤ n_α` and `j ∈ [-b, b]`. -/
theorem mcEulerVaREstimator_window_nonneg {n_α b : ℕ} (hb : b ≤ n_α)
    {j : ℤ} (hj : j ∈ Finset.Icc (-(b : ℤ)) (b : ℤ)) :
    0 ≤ (n_α : ℤ) + j := by
  rw [Finset.mem_Icc] at hj
  omega

/-- Portfolio realizations from an unsorted finite sample `X : Fin m → ι → ℝ` sorted in
non-decreasing order via `Tuple.sort`. -/
noncomputable def sortedPortfolio {m : ℕ} {ι : Type*} [Fintype ι]
    (X : Fin m → ι → ℝ) (j : Fin m) : ℝ :=
  let port : Fin m → ℝ := fun k ↦ ∑ i : ι, X k i
  port (Tuple.sort port j)

/-- Asset-`i` realizations reordered according to the non-decreasing order of portfolio
realizations `Tuple.sort (fun k ↦ ∑ l, X k l)`. -/
noncomputable def sortedAsset {m : ℕ} {ι : Type*} [Fintype ι]
    (X : Fin m → ι → ℝ) (i : ι) (j : Fin m) : ℝ :=
  let port : Fin m → ℝ := fun k ↦ ∑ l : ι, X k l
  X (Tuple.sort port j) i

/-- The sorted portfolio realizations `sortedPortfolio X` are non-decreasing on `Fin m`. -/
theorem sortedPortfolio_monotone {m : ℕ} {ι : Type*} [Fintype ι] (X : Fin m → ι → ℝ) :
    Monotone (sortedPortfolio X) :=
  Tuple.monotone_sort fun k : Fin m ↦ ∑ i : ι, X k i

/-- At each sorted order index `j : Fin m`, the sorted asset realizations sum to
`sortedPortfolio X j`. -/
theorem sum_sortedAsset_eq_sortedPortfolio {m : ℕ} {ι : Type*} [Fintype ι]
    (X : Fin m → ι → ℝ) (j : Fin m) :
    ∑ i : ι, sortedAsset X i j = sortedPortfolio X j := by
  unfold sortedAsset sortedPortfolio; rfl

/-- There exists a permutation `σ : Equiv.Perm (Fin m)` reordering `X` such that
`sortedPortfolio X` and `sortedAsset X` equal `fun j ↦ ∑ i, X (σ j) i` and
`fun i j ↦ X (σ j) i`. -/
theorem exists_perm_sortedPortfolio_sortedAsset {m : ℕ} {ι : Type*} [Fintype ι]
    (X : Fin m → ι → ℝ) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ j, sortedPortfolio X j = ∑ i : ι, X (σ j) i) ∧
      (∀ i j, sortedAsset X i j = X (σ j) i) := by
  unfold sortedPortfolio sortedAsset
  exact ⟨Tuple.sort fun k : Fin m ↦ ∑ i : ι, X k i, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Full-allocation property of `mcEulerVaREstimator` applied to the sorted finite sample
`(sortedAsset X, sortedPortfolio X)` whenever the quantile window `[n_α - b, n_α + b]` stays
inside `Fin m` (`b ≤ n_α` and `n_α + b < m`) and is nonzero throughout the window. -/
theorem mcEulerVaREstimator_full_allocation_sorted {m : ℕ} {ι : Type*} [Fintype ι]
    (X : Fin m → ι → ℝ) {n_α b : ℕ} (hb : b ≤ n_α) (hm : n_α + b < m)
    (hnz : ∀ k : Fin m, n_α - b ≤ k.1 → k.1 ≤ n_α + b → sortedPortfolio X k ≠ 0) :
    ∑ i : ι, mcEulerVaREstimator
        (fun i k ↦ if hk : k < m then sortedAsset X i ⟨k, hk⟩ else 0)
        (fun k ↦ if hk : k < m then sortedPortfolio X ⟨k, hk⟩ else 0) n_α b i =
      -sortedPortfolio X ⟨n_α, Nat.lt_of_le_of_lt (Nat.le_add_right n_α b) hm⟩ := by
  have hsum : ∀ k : ℕ,
      (∑ i : ι, if hk : k < m then sortedAsset X i ⟨k, hk⟩ else 0) =
        if hk : k < m then sortedPortfolio X ⟨k, hk⟩ else 0 := by
    intro k
    by_cases hk : k < m
    · simp only [dite_eq_left hk, sum_sortedAsset_eq_sortedPortfolio]
    · simp only [dite_eq_right hk, Finset.sum_const_zero]
  have hnz_nat : ∀ j ∈ Finset.Icc (-(b : ℤ)) (b : ℤ),
      (if hk : ((n_α : ℤ) + j).toNat < m then
        sortedPortfolio X ⟨((n_α : ℤ) + j).toNat, hk⟩ else 0) ≠ 0 := by
    intro j hj
    have hnn := mcEulerVaREstimator_window_nonneg hb hj
    rw [Finset.mem_Icc] at hj
    have hlt : ((n_α : ℤ) + j).toNat < m := by omega
    have hlo : n_α - b ≤ ((n_α : ℤ) + j).toNat := by omega
    have hhi : ((n_α : ℤ) + j).toNat ≤ n_α + b := by omega
    rw [dite_eq_left hlt]
    exact hnz ⟨((n_α : ℤ) + j).toNat, hlt⟩ hlo hhi
  have hfull := mcEulerVaREstimator_full_allocation hsum hnz_nat
  have hnα : n_α < m := Nat.lt_of_le_of_lt (Nat.le_add_right n_α b) hm
  rwa [mcVaREstimator_apply, dite_eq_left hnα] at hfull

/-- Product Gaussian importance-sampling likelihood ratio weight
`∏ i, φ_{μ_i, v_i}(y_i) / φ_{μ_{i,IS}, v_{i,IS}}(y_i)`. -/
noncomputable def isLikelihoodWeight {ι : Type*} [Fintype ι]
    (μ μ_is : ι → ℝ) (v v_is : ι → ℝ≥0) (y : ι → ℝ) : ℝ :=
  ∏ i : ι, gaussianPDFReal (μ i) (v i) (y i) / gaussianPDFReal (μ_is i) (v_is i) (y i)

/-- Definitional equality for `isLikelihoodWeight`. -/
lemma isLikelihoodWeight_def {ι : Type*} [Fintype ι]
    (μ μ_is : ι → ℝ) (v v_is : ι → ℝ≥0) (y : ι → ℝ) :
    isLikelihoodWeight μ μ_is v v_is y =
      ∏ i : ι, gaussianPDFReal (μ i) (v i) (y i) / gaussianPDFReal (μ_is i) (v_is i) (y i) := by
  unfold isLikelihoodWeight; rfl

/-- Pointwise evaluation of `isLikelihoodWeight`. -/
@[simp] lemma isLikelihoodWeight_apply {ι : Type*} [Fintype ι]
    (μ μ_is : ι → ℝ) (v v_is : ι → ℝ≥0) (y : ι → ℝ) :
    isLikelihoodWeight μ μ_is v v_is y =
      ∏ i : ι, gaussianPDFReal (μ i) (v i) (y i) / gaussianPDFReal (μ_is i) (v_is i) (y i) := by
  unfold isLikelihoodWeight; rfl

/-- Positivity of the Gaussian importance-sampling likelihood ratio when all target and proposal
variances are strictly positive. -/
theorem isLikelihoodWeight_pos {ι : Type*} [Fintype ι]
    {μ μ_is : ι → ℝ} {v v_is : ι → ℝ≥0}
    (hv : ∀ i, v i ≠ 0) (hvis : ∀ i, v_is i ≠ 0) (y : ι → ℝ) :
    0 < isLikelihoodWeight μ μ_is v v_is y := by
  rw [isLikelihoodWeight_apply]
  refine Finset.prod_pos fun i _ ↦ ?_
  exact div_pos (gaussianPDFReal_pos (μ i) (v i) (y i) (hv i))
    (gaussianPDFReal_pos (μ_is i) (v_is i) (y i) (hvis i))

/-- Exact density-reweighting identity for Gaussian importance sampling: multiplying the
likelihood weight by the product proposal density recovers the product target density. -/
theorem isLikelihoodWeight_mul_proposal_eq_target {ι : Type*} [Fintype ι]
    {μ μ_is : ι → ℝ} {v v_is : ι → ℝ≥0}
    (hvis : ∀ i, v_is i ≠ 0) (y : ι → ℝ) :
    isLikelihoodWeight μ μ_is v v_is y *
        (∏ i : ι, gaussianPDFReal (μ_is i) (v_is i) (y i)) =
      ∏ i : ι, gaussianPDFReal (μ i) (v i) (y i) := by
  rw [isLikelihoodWeight_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hne : gaussianPDFReal (μ_is i) (v_is i) (y i) ≠ 0 :=
    ne_of_gt (gaussianPDFReal_pos (μ_is i) (v_is i) (y i) (hvis i))
  exact div_mul_cancel₀ _ hne

/-- Windowed Importance Sampling Euler VaR allocation estimator at importance-weighted quantile
order index `n_α_IS` with half-window `b_IS` (correcting the subscript misprint `X^{(n_α + j)}` to
`X^{(n_{α,IS} + j)}` in the denominator). -/
noncomputable def isEulerVaREstimator {ι : Type*} (X_asset_sorted : ι → ℕ → ℝ)
    (X_sorted : ℕ → ℝ) (n_α_IS b_IS : ℕ) (i : ι) : ℝ :=
  -((2 * (b_IS : ℝ) + 1)⁻¹) * X_sorted n_α_IS *
    ∑ j ∈ Finset.Icc (-(b_IS : ℤ)) (b_IS : ℤ),
      X_asset_sorted i ((n_α_IS : ℤ) + j).toNat / X_sorted ((n_α_IS : ℤ) + j).toNat

/-- Definitional equality for `isEulerVaREstimator`. -/
lemma isEulerVaREstimator_def {ι : Type*} (X_asset_sorted : ι → ℕ → ℝ)
    (X_sorted : ℕ → ℝ) (n_α_IS b_IS : ℕ) (i : ι) :
    isEulerVaREstimator X_asset_sorted X_sorted n_α_IS b_IS i =
      -((2 * (b_IS : ℝ) + 1)⁻¹) * X_sorted n_α_IS *
        ∑ j ∈ Finset.Icc (-(b_IS : ℤ)) (b_IS : ℤ),
          X_asset_sorted i ((n_α_IS : ℤ) + j).toNat / X_sorted ((n_α_IS : ℤ) + j).toNat := by
  unfold isEulerVaREstimator; rfl

/-- Pointwise evaluation of `isEulerVaREstimator`. -/
@[simp] lemma isEulerVaREstimator_apply {ι : Type*} (X_asset_sorted : ι → ℕ → ℝ)
    (X_sorted : ℕ → ℝ) (n_α_IS b_IS : ℕ) (i : ι) :
    isEulerVaREstimator X_asset_sorted X_sorted n_α_IS b_IS i =
      -((2 * (b_IS : ℝ) + 1)⁻¹) * X_sorted n_α_IS *
        ∑ j ∈ Finset.Icc (-(b_IS : ℤ)) (b_IS : ℤ),
          X_asset_sorted i ((n_α_IS : ℤ) + j).toNat / X_sorted ((n_α_IS : ℤ) + j).toNat := by
  unfold isEulerVaREstimator; rfl

/-- Full-allocation property of the windowed Importance Sampling Euler VaR estimator. -/
theorem isEulerVaREstimator_full_allocation {ι : Type*} [Fintype ι]
    {X_asset_sorted : ι → ℕ → ℝ} {X_sorted : ℕ → ℝ} {n_α_IS b_IS : ℕ}
    (hsum : ∀ k, ∑ i : ι, X_asset_sorted i k = X_sorted k)
    (hnz : ∀ j ∈ Finset.Icc (-(b_IS : ℤ)) (b_IS : ℤ),
      X_sorted ((n_α_IS : ℤ) + j).toNat ≠ 0) :
    ∑ i : ι, isEulerVaREstimator X_asset_sorted X_sorted n_α_IS b_IS i =
      mcVaREstimator X_sorted n_α_IS := by
  have heq : isEulerVaREstimator X_asset_sorted X_sorted n_α_IS b_IS =
      mcEulerVaREstimator X_asset_sorted X_sorted n_α_IS b_IS := by
    ext i
    simp
  rw [heq]
  exact mcEulerVaREstimator_full_allocation hsum hnz

/-- Normalized cumulative sorted importance-sampling weights `p^{(j)} = c * ∑_{k < j} w_{σ(k)}`
with normalizing factor `c = (∑ k, w k)⁻¹`. -/
noncomputable def isCumWeight {m : ℕ} (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (j : Fin (m + 1)) : ℝ :=
  (∑ k : Fin m, w k)⁻¹ * ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1), w (σ k)

/-- Definitional equality for `isCumWeight`. -/
lemma isCumWeight_def {m : ℕ} (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    isCumWeight w σ = fun j : Fin (m + 1) ↦
      (∑ k : Fin m, w k)⁻¹ *
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1), w (σ k) := by
  unfold isCumWeight; rfl

/-- Pointwise evaluation of `isCumWeight`. -/
@[simp] lemma isCumWeight_apply {m : ℕ} (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (j : Fin (m + 1)) :
    isCumWeight w σ j =
      (∑ k : Fin m, w k)⁻¹ *
        ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.1), w (σ k) := by
  unfold isCumWeight; rfl

/-- The cumulative importance-sampling weight starts at `isCumWeight w σ 0 = 0`. -/
theorem isCumWeight_zero {m : ℕ} (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    isCumWeight w σ 0 = 0 := by
  simp [isCumWeight_apply]

/-- When `0 < m` and all weights are strictly positive, the terminal cumulative importance-sampling
weight equals `isCumWeight w σ (Fin.last m) = 1`. -/
theorem isCumWeight_last {m : ℕ} (hm : 0 < m) {w : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    (σ : Equiv.Perm (Fin m)) :
    isCumWeight w σ (Fin.last m) = 1 := by
  rw [isCumWeight_apply]
  have hfilt : Finset.univ.filter (fun k : Fin m ↦ k.1 < (Fin.last m).1) = Finset.univ := by
    ext k
    simp [Fin.last]
  have hperm : ∑ k : Fin m, w (σ k) = ∑ k : Fin m, w k :=
    Equiv.sum_comp σ w
  have hpos : 0 < ∑ k : Fin m, w k :=
    Finset.sum_pos (fun k _ ↦ hw k) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [hfilt, hperm, inv_mul_cancel₀ (ne_of_gt hpos)]

/-- Adjacent cumulative sorted importance-sampling weights differ by the normalized sorted
weight `(∑ k, w k)⁻¹ * w (σ j)`. -/
theorem isCumWeight_succ_sub_castSucc {m : ℕ} (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (j : Fin m) :
    isCumWeight w σ j.succ - isCumWeight w σ j.castSucc =
      (∑ k : Fin m, w k)⁻¹ * w (σ j) := by
  rw [isCumWeight_apply, isCumWeight_apply, ← mul_sub]
  have hset : Finset.univ.filter (fun k : Fin m ↦ k.1 < j.succ.1) =
      insert j (Finset.univ.filter (fun k : Fin m ↦ k.1 < j.castSucc.1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
    tauto
  have hnot : j ∉ Finset.univ.filter (fun k : Fin m ↦ k.1 < j.castSucc.1) := by
    simp
  rw [hset, Finset.sum_insert hnot, add_sub_cancel_right]

/-- When all weights are strictly positive, `isCumWeight w σ` is strictly monotone on
`Fin (m + 1)`. -/
theorem isCumWeight_strictMono {m : ℕ} {w : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    (σ : Equiv.Perm (Fin m)) :
    StrictMono (isCumWeight w σ) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
  have hdiff := isCumWeight_succ_sub_castSucc w σ j
  have hsum_pos : 0 < ∑ k : Fin m, w k :=
    Finset.sum_pos (fun k _ ↦ hw k) ⟨j, Finset.mem_univ _⟩
  have hpos : 0 < (∑ k : Fin m, w k)⁻¹ * w (σ j) :=
    mul_pos (inv_pos.mpr hsum_pos) (hw (σ j))
  linarith

end LognormalAndSimulation

section MCMCOnVaRHyperplane

/-- Feasible Value-at-Risk hyperplane domain `{x : ∑ i, x_i = -v ∧ ∀ i, x_i < a_i}` where every
coordinate admits a real lognormal preimage `y_i = log(a_i - x_i)`. -/
def OnVaRHyperplane {ι : Type*} [Fintype ι] (a : ι → ℝ) (v : ℝ) (x : ι → ℝ) : Prop :=
  (∑ i : ι, x i = -v) ∧ ∀ i : ι, x i < a i

/-- Definitional equality for `OnVaRHyperplane`. -/
lemma onVaRHyperplane_def {ι : Type*} [Fintype ι] (a : ι → ℝ) (v : ℝ) (x : ι → ℝ) :
    OnVaRHyperplane a v x = ((∑ i : ι, x i = -v) ∧ ∀ i : ι, x i < a i) := by
  unfold OnVaRHyperplane; rfl

/-- Pointwise characterization of `OnVaRHyperplane`. -/
@[simp] lemma onVaRHyperplane_iff {ι : Type*} [Fintype ι] {a : ι → ℝ} {v : ℝ} {x : ι → ℝ} :
    OnVaRHyperplane a v x ↔ (∑ i : ι, x i = -v) ∧ ∀ i : ι, x i < a i := by
  unfold OnVaRHyperplane; exact Iff.rfl

/-- Pairwise sum-preserving MCMC proposal updating coordinate `k₂` to `x₂_new` and compensating
coordinate `k₁` to `x k₁ + x k₂ - x₂_new`. -/
def mcmcProposalAsset {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (k₁ k₂ : ι) (x₂_new : ℝ) :
    ι → ℝ :=
  Function.update (Function.update x k₂ x₂_new) k₁ (x k₁ + x k₂ - x₂_new)

/-- Definitional equality for `mcmcProposalAsset`. -/
lemma mcmcProposalAsset_def {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (k₁ k₂ : ι) (x₂_new : ℝ) :
    mcmcProposalAsset x k₁ k₂ x₂_new =
      Function.update (Function.update x k₂ x₂_new) k₁ (x k₁ + x k₂ - x₂_new) := by
  unfold mcmcProposalAsset; rfl

/-- Pointwise evaluation of `mcmcProposalAsset`. -/
@[simp] lemma mcmcProposalAsset_apply {ι : Type*} [DecidableEq ι]
    (x : ι → ℝ) (k₁ k₂ : ι) (x₂_new : ℝ) (i : ι) :
    mcmcProposalAsset x k₁ k₂ x₂_new i =
      Function.update (Function.update x k₂ x₂_new) k₁ (x k₁ + x k₂ - x₂_new) i := by
  unfold mcmcProposalAsset; rfl

/-- Any distinct-coordinate MCMC proposal preserves the aggregate portfolio sum `∑ i, x i`. -/
theorem sum_mcmcProposalAsset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) {k₁ k₂ : ι} (hne : k₁ ≠ k₂) (x₂_new : ℝ) :
    ∑ i : ι, mcmcProposalAsset x k₁ k₂ x₂_new i = ∑ i : ι, x i := by
  simp only [mcmcProposalAsset_apply]
  have h1 : ∀ y : ι → ℝ, ∀ c : ℝ,
      ∑ i : ι, Function.update y k₁ c i = c + ∑ i ∈ Finset.univ.erase k₁, y i := by
    intro y c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  rw [h1]
  have hk₂_mem : k₂ ∈ Finset.univ.erase k₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩
  rw [← Finset.add_sum_erase _ _ hk₂_mem, Function.update_self]
  have hrest : ∑ i ∈ (Finset.univ.erase k₁).erase k₂, Function.update x k₂ x₂_new i =
      ∑ i ∈ (Finset.univ.erase k₁).erase k₂, x i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  rw [hrest]
  have horig : ∑ i : ι, x i =
      x k₁ + (x k₂ + ∑ i ∈ (Finset.univ.erase k₁).erase k₂, x i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁), ← Finset.add_sum_erase _ _ hk₂_mem]
  linarith

/-- If `x` lies on the feasible VaR hyperplane and the proposed coordinate `x₂_new` satisfies
`x₂_new < a k₂` and `x k₁ + x k₂ - x₂_new < a k₁`, then the MCMC proposal remains on the
feasible VaR hyperplane. -/
theorem onVaRHyperplane_mcmcProposalAsset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} {v : ℝ} {x : ι → ℝ} (hx : OnVaRHyperplane a v x)
    {k₁ k₂ : ι} (hne : k₁ ≠ k₂) {x₂_new : ℝ}
    (hk₂ : x₂_new < a k₂) (hk₁ : x k₁ + x k₂ - x₂_new < a k₁) :
    OnVaRHyperplane a v (mcmcProposalAsset x k₁ k₂ x₂_new) := by
  rcases onVaRHyperplane_iff.mp hx with ⟨hsum, hlt⟩
  rw [onVaRHyperplane_iff]
  refine ⟨by rw [sum_mcmcProposalAsset x hne x₂_new, hsum], fun i ↦ ?_⟩
  simp only [mcmcProposalAsset_apply]
  by_cases hi₁ : i = k₁
  · subst hi₁
    simpa using hk₁
  · rw [Function.update_of_ne hi₁]
    by_cases hi₂ : i = k₂
    · subst hi₂
      simpa using hk₂
    · rw [Function.update_of_ne hi₂]
      exact hlt i

/-- AR(1) Gaussian transition density proposing `y' ~ N(μ + ρ(y - μ), (1 - ρ²)v)` with
stationary distribution `N(μ, v)` and correlation `ρ`. -/
noncomputable def correlatedGaussianKernel (μ : ℝ) (v : ℝ≥0) (ρ y y' : ℝ) : ℝ :=
  gaussianPDFReal (μ + ρ * (y - μ)) (Real.toNNReal (1 - ρ ^ 2) * v) y'

/-- Definitional equality for `correlatedGaussianKernel`. -/
lemma correlatedGaussianKernel_def (μ : ℝ) (v : ℝ≥0) (ρ y y' : ℝ) :
    correlatedGaussianKernel μ v ρ y y' =
      gaussianPDFReal (μ + ρ * (y - μ)) (Real.toNNReal (1 - ρ ^ 2) * v) y' := by
  unfold correlatedGaussianKernel; rfl

/-- Pointwise evaluation of `correlatedGaussianKernel`. -/
@[simp] lemma correlatedGaussianKernel_apply (μ : ℝ) (v : ℝ≥0) (ρ y y' : ℝ) :
    correlatedGaussianKernel μ v ρ y y' =
      gaussianPDFReal (μ + ρ * (y - μ)) (Real.toNNReal (1 - ρ ^ 2) * v) y' := by
  unfold correlatedGaussianKernel; rfl

/-- Detailed balance (reversibility) of the AR(1) Gaussian proposal kernel with respect to its
stationary density `gaussianPDFReal μ v` for any `|ρ| < 1`. -/
theorem correlatedGaussianKernel_reversible (μ : ℝ) (v : ℝ≥0) {ρ : ℝ} (hρ : |ρ| < 1)
    (y y' : ℝ) :
    gaussianPDFReal μ v y * correlatedGaussianKernel μ v ρ y y' =
      gaussianPDFReal μ v y' * correlatedGaussianKernel μ v ρ y' y := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have h1m : 0 < 1 - ρ ^ 2 := by
      have hsq : ρ ^ 2 < 1 := by
        rw [sq_lt_one_iff_abs_lt_one]
        exact hρ
      linarith
    have hcoe : ((Real.toNNReal (1 - ρ ^ 2) * v : ℝ≥0) : ℝ) = (1 - ρ ^ 2) * (v : ℝ) := by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (le_of_lt h1m)]
    have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hv_ne : (2 : ℝ) * (v : ℝ) ≠ 0 := by positivity
    have hw_ne : (2 : ℝ) * ((1 - ρ ^ 2) * (v : ℝ)) ≠ 0 := by positivity
    simp only [correlatedGaussianKernel_apply, gaussianPDFReal_def, hcoe]
    set c₁ : ℝ := (√(2 * Real.pi * (v : ℝ)))⁻¹
    set c₂ : ℝ := (√(2 * Real.pi * ((1 - ρ ^ 2) * (v : ℝ))))⁻¹
    have hexp :
        Real.exp (-(y - μ) ^ 2 / (2 * (v : ℝ))) *
          Real.exp (-(y' - (μ + ρ * (y - μ))) ^ 2 / (2 * ((1 - ρ ^ 2) * (v : ℝ)))) =
        Real.exp (-(y' - μ) ^ 2 / (2 * (v : ℝ))) *
          Real.exp (-(y - (μ + ρ * (y' - μ))) ^ 2 / (2 * ((1 - ρ ^ 2) * (v : ℝ)))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    calc
      (c₁ * Real.exp (-(y - μ) ^ 2 / (2 * (v : ℝ)))) *
          (c₂ * Real.exp (-(y' - (μ + ρ * (y - μ))) ^ 2 / (2 * ((1 - ρ ^ 2) * (v : ℝ)))))
        = (c₁ * c₂) * (Real.exp (-(y - μ) ^ 2 / (2 * (v : ℝ))) *
            Real.exp (-(y' - (μ + ρ * (y - μ))) ^ 2 / (2 * ((1 - ρ ^ 2) * (v : ℝ))))) := by ring
      _ = (c₁ * c₂) * (Real.exp (-(y' - μ) ^ 2 / (2 * (v : ℝ))) *
            Real.exp (-(y - (μ + ρ * (y' - μ))) ^ 2 / (2 * ((1 - ρ ^ 2) * (v : ℝ))))) := by
          rw [hexp]
      _ = (c₁ * Real.exp (-(y' - μ) ^ 2 / (2 * (v : ℝ)))) *
          (c₂ * Real.exp (-(y - (μ + ρ * (y' - μ))) ^ 2 / (2 * ((1 - ρ ^ 2) * (v : ℝ))))) := by
          ring

/-- Metropolis--Hastings acceptance probability `min(1, π_prop / π_curr)` for symmetric or
stationary-reversible proposals. -/
noncomputable def mhAcceptProb (π_curr π_prop : ℝ) : ℝ :=
  min 1 (π_prop / π_curr)

/-- Definitional equality for `mhAcceptProb`. -/
lemma mhAcceptProb_def (π_curr π_prop : ℝ) :
    mhAcceptProb π_curr π_prop = min 1 (π_prop / π_curr) := by
  unfold mhAcceptProb; rfl

/-- Pointwise evaluation of `mhAcceptProb`. -/
@[simp] lemma mhAcceptProb_apply (π_curr π_prop : ℝ) :
    mhAcceptProb π_curr π_prop = min 1 (π_prop / π_curr) := by
  unfold mhAcceptProb; rfl

/-- Detailed balance identity for the Metropolis--Hastings acceptance probability:
`π_curr * min(1, π_prop / π_curr) = π_prop * min(1, π_curr / π_prop)` for positive target weights.
-/
theorem mhAcceptProb_detailed_balance {π_curr π_prop : ℝ}
    (hc : 0 < π_curr) (hp : 0 < π_prop) :
    π_curr * mhAcceptProb π_curr π_prop = π_prop * mhAcceptProb π_prop π_curr := by
  simp only [mhAcceptProb_apply]
  rw [mul_min_of_nonneg _ _ (le_of_lt hc), mul_min_of_nonneg _ _ (le_of_lt hp),
    mul_one, mul_one, mul_div_cancel₀ _ (ne_of_gt hc), mul_div_cancel₀ _ (ne_of_gt hp),
    min_comm]

/-- Combined detailed balance on the VaR hyperplane: combining a stationary-reversible proposal on
coordinate `k₂` with the induced target weight `π₁` on compensating coordinate `k₁` (including any
Jacobian factor `(a_{k₁} - x_{k₁})⁻¹` absorbed into `π₁`) satisfies exact pairwise detailed
balance. -/
theorem mcmcPairwiseMove_detailed_balance (μ₂ : ℝ) (v₂ : ℝ≥0) {ρ : ℝ} (hρ : |ρ| < 1)
    (y₂ y₂' : ℝ) {π₁ π₁' : ℝ} (hπ₁ : 0 < π₁) (hπ₁' : 0 < π₁') :
    (π₁ * gaussianPDFReal μ₂ v₂ y₂) * correlatedGaussianKernel μ₂ v₂ ρ y₂ y₂' *
        mhAcceptProb π₁ π₁' =
      (π₁' * gaussianPDFReal μ₂ v₂ y₂') * correlatedGaussianKernel μ₂ v₂ ρ y₂' y₂ *
        mhAcceptProb π₁' π₁ := by
  have hkern := correlatedGaussianKernel_reversible μ₂ v₂ hρ y₂ y₂'
  have hmh := mhAcceptProb_detailed_balance hπ₁ hπ₁'
  calc
    (π₁ * gaussianPDFReal μ₂ v₂ y₂) * correlatedGaussianKernel μ₂ v₂ ρ y₂ y₂' *
        mhAcceptProb π₁ π₁'
      = (gaussianPDFReal μ₂ v₂ y₂ * correlatedGaussianKernel μ₂ v₂ ρ y₂ y₂') *
          (π₁ * mhAcceptProb π₁ π₁') := by ring
    _ = (gaussianPDFReal μ₂ v₂ y₂' * correlatedGaussianKernel μ₂ v₂ ρ y₂' y₂) *
          (π₁' * mhAcceptProb π₁' π₁) := by rw [hkern, hmh]
    _ = (π₁' * gaussianPDFReal μ₂ v₂ y₂') * correlatedGaussianKernel μ₂ v₂ ρ y₂' y₂ *
          mhAcceptProb π₁' π₁ := by ring

/-- Target lognormal coordinate density on the hyperplane `∑ i, x_i = -v`, defined via
`TauCeti.Probability.logNormalPDFReal μ v (a - x)` (incorporating the change-of-variables Jacobian
`(a - x)⁻¹` from `x = a - exp(y)` on `x < a` and vanishing on `a ≤ x`). -/
noncomputable def lognormalHyperplaneWeight (a μ : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  TauCeti.Probability.logNormalPDFReal μ v (a - x)

/-- Definitional equality for `lognormalHyperplaneWeight`. -/
lemma lognormalHyperplaneWeight_def (a μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    lognormalHyperplaneWeight a μ v x = TauCeti.Probability.logNormalPDFReal μ v (a - x) := by
  unfold lognormalHyperplaneWeight; rfl

/-- Pointwise evaluation of `lognormalHyperplaneWeight`. -/
@[simp] lemma lognormalHyperplaneWeight_apply (a μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    lognormalHyperplaneWeight a μ v x = TauCeti.Probability.logNormalPDFReal μ v (a - x) := by
  unfold lognormalHyperplaneWeight; rfl

/-- `lognormalHyperplaneWeight` vanishes outside the feasible support `x < a`. -/
theorem lognormalHyperplaneWeight_of_le {a μ : ℝ} {v : ℝ≥0} {x : ℝ} (hx : a ≤ x) :
    lognormalHyperplaneWeight a μ v x = 0 := by
  rw [lognormalHyperplaneWeight_apply]
  exact TauCeti.Probability.logNormalPDFReal_of_nonpos (sub_nonpos.mpr hx) μ v

/-- Closed-form ratio `gaussianPDFReal μ v (Real.log (a - x)) / (a - x)` on `x < a`. -/
theorem lognormalHyperplaneWeight_eq_div {a μ : ℝ} {v : ℝ≥0} {x : ℝ} (hx : x < a) :
    lognormalHyperplaneWeight a μ v x = gaussianPDFReal μ v (Real.log (a - x)) / (a - x) := by
  rw [lognormalHyperplaneWeight_apply,
    TauCeti.Probability.logNormalPDFReal_eq_gaussianPDFReal (sub_pos.mpr hx), div_eq_inv_mul]

/-- Positivity of `lognormalHyperplaneWeight` on the feasible domain `x < a` for `v ≠ 0`. -/
theorem lognormalHyperplaneWeight_pos {a μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {x : ℝ} (hx : x < a) :
    0 < lognormalHyperplaneWeight a μ v x := by
  rw [lognormalHyperplaneWeight_apply]
  exact TauCeti.Probability.logNormalPDFReal_pos μ hv (sub_pos.mpr hx)

/-- Exact detailed balance for a pairwise lognormal MCMC step proposing `y₂' ~ AR(1)` and
compensating coordinate `k₁` with target weight `lognormalHyperplaneWeight a₁ μ₁ v₁`. -/
theorem mcmcPairwiseMove_lognormal_detailed_balance (a₁ μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0)
    (hv₁ : v₁ ≠ 0) {ρ : ℝ} (hρ : |ρ| < 1) (x₁ x₁' y₂ y₂' : ℝ)
    (hx₁ : x₁ < a₁) (hx₁' : x₁' < a₁) :
    (lognormalHyperplaneWeight a₁ μ₁ v₁ x₁ * gaussianPDFReal μ₂ v₂ y₂) *
        correlatedGaussianKernel μ₂ v₂ ρ y₂ y₂' *
        mhAcceptProb (lognormalHyperplaneWeight a₁ μ₁ v₁ x₁)
          (lognormalHyperplaneWeight a₁ μ₁ v₁ x₁') =
      (lognormalHyperplaneWeight a₁ μ₁ v₁ x₁' * gaussianPDFReal μ₂ v₂ y₂') *
        correlatedGaussianKernel μ₂ v₂ ρ y₂' y₂ *
        mhAcceptProb (lognormalHyperplaneWeight a₁ μ₁ v₁ x₁')
          (lognormalHyperplaneWeight a₁ μ₁ v₁ x₁) :=
  mcmcPairwiseMove_detailed_balance μ₂ v₂ hρ y₂ y₂'
    (lognormalHyperplaneWeight_pos hv₁ hx₁) (lognormalHyperplaneWeight_pos hv₁ hx₁')

/-- Example 5 MCMC detailed balance (`ρ = 0.3 = 3 / 10`): the pairwise lognormal move with
AR(1) correlation `3 / 10` satisfies exact detailed balance with respect to
`lognormalHyperplaneWeight a₁ μ₁ v₁`. -/
theorem ex5_mcmc_lognormal_detailed_balance (a₁ μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0)
    (hv₁ : v₁ ≠ 0) (x₁ x₁' y₂ y₂' : ℝ) (hx₁ : x₁ < a₁) (hx₁' : x₁' < a₁) :
    (lognormalHyperplaneWeight a₁ μ₁ v₁ x₁ * gaussianPDFReal μ₂ v₂ y₂) *
        correlatedGaussianKernel μ₂ v₂ (3 / 10) y₂ y₂' *
        mhAcceptProb (lognormalHyperplaneWeight a₁ μ₁ v₁ x₁)
          (lognormalHyperplaneWeight a₁ μ₁ v₁ x₁') =
      (lognormalHyperplaneWeight a₁ μ₁ v₁ x₁' * gaussianPDFReal μ₂ v₂ y₂') *
        correlatedGaussianKernel μ₂ v₂ (3 / 10) y₂' y₂ *
        mhAcceptProb (lognormalHyperplaneWeight a₁ μ₁ v₁ x₁')
          (lognormalHyperplaneWeight a₁ μ₁ v₁ x₁) :=
  mcmcPairwiseMove_lognormal_detailed_balance a₁ μ₁ μ₂ v₁ v₂ hv₁ (by norm_num) x₁ x₁' y₂ y₂'
    hx₁ hx₁'

/-- One step of the MCMC chain on portfolio states: either the current state is retained
(rejection) or a distinct pair of coordinates `(k₁, k₂)` is updated via `mcmcProposalAsset`
(acceptance). -/
def IsValidMCMCStep {ι : Type*} [DecidableEq ι] (x x' : ι → ℝ) : Prop :=
  x' = x ∨ ∃ (k₁ k₂ : ι) (x₂_new : ℝ), k₁ ≠ k₂ ∧ x' = mcmcProposalAsset x k₁ k₂ x₂_new

/-- Definitional equality for `IsValidMCMCStep`. -/
lemma isValidMCMCStep_def {ι : Type*} [DecidableEq ι] (x x' : ι → ℝ) :
    IsValidMCMCStep x x' =
      (x' = x ∨ ∃ (k₁ k₂ : ι) (x₂_new : ℝ), k₁ ≠ k₂ ∧ x' = mcmcProposalAsset x k₁ k₂ x₂_new) := by
  unfold IsValidMCMCStep; rfl

/-- Pointwise characterization of `IsValidMCMCStep`. -/
@[simp] lemma isValidMCMCStep_iff {ι : Type*} [DecidableEq ι] {x x' : ι → ℝ} :
    IsValidMCMCStep x x' ↔
      (x' = x ∨ ∃ (k₁ k₂ : ι) (x₂_new : ℝ), k₁ ≠ k₂ ∧ x' = mcmcProposalAsset x k₁ k₂ x₂_new) := by
  unfold IsValidMCMCStep; exact Iff.rfl

/-- Refutation of omitting the change-of-variables Jacobian `(a - x)⁻¹` in the Metropolis--Hastings
acceptance ratio (`capital-allocation-2024.tex:694`): on the hyperplane `x₀ + x₁ = 3` (`v = -3`,
`a ≡ 3`), the valid AR(1) pairwise move `(x₀, x₁) = (2, 1) ↦ (1, 2)` induced by
`(y₂, y₂') = (Real.log 2, 0)` keeps both states on `OnVaRHyperplane` via `mcmcProposalAsset`, yet
replacing `lognormalHyperplaneWeight` by the raw log-driver density
`gaussianPDFReal 0 1 (Real.log (3 - x))` inside `mhAcceptProb` violates detailed balance with
respect to `lognormalHyperplaneWeight 3 0 1` (`μ₁ = μ₂ = 0`, `v₁ = v₂ = 1`, `ρ = 0`). -/
theorem mcmcPairwiseMove_without_jacobian_not_detailed_balance :
    let x : Fin 2 → ℝ := ![2, 1]
    let x₂' : ℝ := 3 - Real.exp 0
    let x' : Fin 2 → ℝ := mcmcProposalAsset x 0 1 x₂'
    OnVaRHyperplane (fun _ ↦ 3) (-3) x ∧ OnVaRHyperplane (fun _ ↦ 3) (-3) x' ∧
      IsValidMCMCStep x x' ∧ x 1 = 3 - Real.exp (Real.log 2) ∧ x' 0 = 1 ∧
      (lognormalHyperplaneWeight 3 0 1 (x 0) * gaussianPDFReal 0 1 (Real.log 2)) *
          correlatedGaussianKernel 0 1 0 (Real.log 2) 0 *
          mhAcceptProb (gaussianPDFReal 0 1 (Real.log (3 - x 0)))
            (gaussianPDFReal 0 1 (Real.log (3 - x' 0))) ≠
        (lognormalHyperplaneWeight 3 0 1 (x' 0) * gaussianPDFReal 0 1 0) *
          correlatedGaussianKernel 0 1 0 0 (Real.log 2) *
          mhAcceptProb (gaussianPDFReal 0 1 (Real.log (3 - x' 0)))
            (gaussianPDFReal 0 1 (Real.log (3 - x 0))) := by
  dsimp only
  set x : Fin 2 → ℝ := ![2, 1]
  set x₂' : ℝ := 3 - Real.exp 0
  set x' : Fin 2 → ℝ := mcmcProposalAsset x 0 1 x₂'
  have hx_hyp : OnVaRHyperplane (fun _ ↦ 3) (-3) x := by
    rw [onVaRHyperplane_iff]
    refine ⟨by simp [x, Fin.sum_univ_two]; norm_num, fun i ↦ ?_⟩
    fin_cases i <;> norm_num [x]
  have hx₂'_eq : x₂' = 2 := by simp [x₂', Real.exp_zero]; norm_num
  have hx₁_eq : x 1 = 3 - Real.exp (Real.log 2) := by
    simp [x, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hx'0_eq : x' 0 = 1 := by
    simp [x', x, mcmcProposalAsset_apply, hx₂'_eq]
  have hx'_hyp : OnVaRHyperplane (fun _ ↦ 3) (-3) x' := by
    refine onVaRHyperplane_mcmcProposalAsset hx_hyp (by decide) ?_ ?_
    · rw [hx₂'_eq]; norm_num
    · simp [x, hx₂'_eq]
  have hstep : IsValidMCMCStep x x' := by
    rw [isValidMCMCStep_iff]
    exact Or.inr ⟨0, 1, x₂', by decide, rfl⟩
  refine ⟨hx_hyp, hx'_hyp, hstep, hx₁_eq, hx'0_eq, ?_⟩
  have hx0_eq : x 0 = 2 := rfl
  rw [hx0_eq, hx'0_eq]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_lt : Real.exp (-(Real.log 2 - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hsq : 0 < (Real.log 2) ^ 2 := sq_pos_of_pos hlog2_pos
    norm_num
    linarith
  have h32 : (3 : ℝ) - 2 = 1 := by norm_num
  have h31 : (3 : ℝ) - 1 = 2 := by norm_num
  have hg0_pos : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hg2_pos : 0 < gaussianPDFReal 0 1 (Real.log 2) :=
    gaussianPDFReal_pos 0 1 (Real.log 2) one_ne_zero
  have hg2_lt_hg0 : gaussianPDFReal 0 1 (Real.log 2) < gaussianPDFReal 0 1 0 := by
    simp only [gaussianPDFReal_def]
    have hc_pos : 0 < (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ := by positivity
    have hexp0 : Real.exp (-(0 - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) = 1 := by norm_num
    rw [hexp0, mul_one]
    exact mul_lt_of_lt_one_right hc_pos hexp_lt
  have hkern_pos : 0 < gaussianPDFReal 0 1 (Real.log 2) * gaussianPDFReal 0 1 0 :=
    mul_pos hg2_pos hg0_pos
  have hkern0 : correlatedGaussianKernel 0 1 0 (Real.log 2) 0 = gaussianPDFReal 0 1 0 := by
    simp [correlatedGaussianKernel_apply]
  have hkern2 : correlatedGaussianKernel 0 1 0 0 (Real.log 2) =
      gaussianPDFReal 0 1 (Real.log 2) := by
    simp [correlatedGaussianKernel_apply]
  have hfwd : mhAcceptProb (gaussianPDFReal 0 1 0) (gaussianPDFReal 0 1 (Real.log 2)) =
      gaussianPDFReal 0 1 (Real.log 2) / gaussianPDFReal 0 1 0 := by
    rw [mhAcceptProb_apply]
    exact min_eq_right ((div_le_one hg0_pos).mpr (le_of_lt hg2_lt_hg0))
  have hbwd : mhAcceptProb (gaussianPDFReal 0 1 (Real.log 2)) (gaussianPDFReal 0 1 0) = 1 := by
    rw [mhAcceptProb_apply]
    exact min_eq_left ((one_le_div hg2_pos).mpr (le_of_lt hg2_lt_hg0))
  rw [lognormalHyperplaneWeight_eq_div (by norm_num : (2 : ℝ) < 3),
    lognormalHyperplaneWeight_eq_div (by norm_num : (1 : ℝ) < 3), h32, h31,
    Real.log_one, div_one, hkern0, hkern2, hfwd, hbwd]
  have hlhs : (gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 (Real.log 2)) *
      gaussianPDFReal 0 1 0 *
      (gaussianPDFReal 0 1 (Real.log 2) / gaussianPDFReal 0 1 0) =
      (gaussianPDFReal 0 1 (Real.log 2) * gaussianPDFReal 0 1 0) *
        gaussianPDFReal 0 1 (Real.log 2) := by
    field_simp [ne_of_gt hg0_pos]
  have hrhs : (gaussianPDFReal 0 1 (Real.log 2) / 2 * gaussianPDFReal 0 1 0) *
      gaussianPDFReal 0 1 (Real.log 2) * 1 =
      (gaussianPDFReal 0 1 (Real.log 2) * gaussianPDFReal 0 1 0) *
        (gaussianPDFReal 0 1 (Real.log 2) / 2) := by
    ring
  rw [hlhs, hrhs]
  intro heq
  have hhalf := mul_left_cancel₀ (ne_of_gt hkern_pos) heq
  linarith [hg2_pos]

/-- Every MCMC trajectory initialized on the hyperplane `∑ i, x 0 i = -v` remains on the
hyperplane `∑ i, x t i = -v` at every step `t : ℕ`. -/
theorem mcmcTrajectory_sum_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ℕ → ι → ℝ} {v : ℝ} (h0 : ∑ i : ι, x 0 i = -v)
    (hstep : ∀ t : ℕ, IsValidMCMCStep (x t) (x (t + 1))) (t : ℕ) :
    ∑ i : ι, x t i = -v := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    rcases isValidMCMCStep_iff.mp (hstep t) with hstay | ⟨k₁, k₂, x₂_new, hne, hmove⟩
    · rw [hstay, ih]
    · rw [hmove, sum_mcmcProposalAsset (x t) hne x₂_new, ih]

/-- Thinned MCMC Euler VaR allocation estimator `-m⁻¹ * ∑_{j=1}^m X_i^{j n}` sampling every `n`-th
state along an `m * n`-step chain. -/
noncomputable def mcmcEulerVaREstimator {ι : Type*} (x : ℕ → ι → ℝ) (n m : ℕ) (i : ι) : ℝ :=
  -((m : ℝ)⁻¹) * ∑ j ∈ Finset.Icc 1 m, x (j * n) i

/-- Definitional equality for `mcmcEulerVaREstimator`. -/
lemma mcmcEulerVaREstimator_def {ι : Type*} (x : ℕ → ι → ℝ) (n m : ℕ) (i : ι) :
    mcmcEulerVaREstimator x n m i = -((m : ℝ)⁻¹) * ∑ j ∈ Finset.Icc 1 m, x (j * n) i := by
  unfold mcmcEulerVaREstimator; rfl

/-- Pointwise evaluation of `mcmcEulerVaREstimator`. -/
@[simp] lemma mcmcEulerVaREstimator_apply {ι : Type*} (x : ℕ → ι → ℝ) (n m : ℕ) (i : ι) :
    mcmcEulerVaREstimator x n m i = -((m : ℝ)⁻¹) * ∑ j ∈ Finset.Icc 1 m, x (j * n) i := by
  unfold mcmcEulerVaREstimator; rfl

/-- Exact full-allocation property of the thinned MCMC Euler VaR estimator: for any trajectory
initialized on `∑ i, x 0 i = -v` and evolving via valid MCMC steps, the estimated asset
allocations sum identically to `v` for every positive sample count `0 < m` and thinning stride `n`.
-/
theorem mcmcEulerVaREstimator_full_allocation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ℕ → ι → ℝ} {v : ℝ} {n m : ℕ} (hm : 0 < m)
    (h0 : ∑ i : ι, x 0 i = -v)
    (hstep : ∀ t : ℕ, IsValidMCMCStep (x t) (x (t + 1))) :
    ∑ i : ι, mcmcEulerVaREstimator x n m i = v := by
  simp only [mcmcEulerVaREstimator_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinv : ∀ j ∈ Finset.Icc 1 m, ∑ i : ι, x (j * n) i = -v :=
    fun j _ ↦ mcmcTrajectory_sum_invariant h0 hstep (j * n)
  rw [Finset.sum_congr rfl hinv, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  field_simp

end MCMCOnVaRHyperplane

end Papers.arxiv_2405_00606
