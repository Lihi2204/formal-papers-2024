module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djemel Ziou, Issam Fakir, "Deriving Lehmer
   and H\"older means as maximum weighted likelihood estimates for the multivariate exponential
   family", arXiv:2405.00964, https://arxiv.org/abs/2405.00964. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.ExponentialFamily.Basic
public import Papers.arxiv_2405_00964.CentralTendencies
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
# Weighted Maximum Likelihood for Multivariate Exponential Families

This module formalizes Section 3 ("Maximum likelihood estimates") and Appendices A–B
("The MWLE" and "Estimator uniqueness") of Djemel Ziou and Issam Fakir, *"Deriving Lehmer and
Hölder means as maximum weighted likelihood estimates for the multivariate exponential family"*
(`arXiv:2405.00964`), verified under standard Lean axioms.

## Main declarations

1. **Weighted likelihood and log-weighted likelihood**:
   * `weightedExpFamilyLik`: weighted product likelihood over a finite sample `s`, with
     `weightedExpFamilyLik_pos` and `log_weightedExpFamilyLik_eq_weightedExpFamilyLogLik`.
2. **Gradient, partial derivatives, and critical-point score characterization**:
   * `hasFDerivAt_weightedExpFamilyLogLik` and `partialDeriv_weightedExpFamilyLogLik`.
   * `fderiv_weightedExpFamilyLogLik_eq_zero_iff` and
     `isMaxOn_weightedExpFamilyLogLik_iff_critical`.
3. **Second-order optimality, Hessian, and reparameterized uniqueness**:
   * `weightedExpFamilyLogLikHess`: Hessian matrix `-(∑ m ∈ s, w m) * expFamilyCovMatrix`, with
     `hasFDerivAt_partialDeriv_weightedExpFamilyLogLik`,
     `partialDeriv_partialDeriv_weightedExpFamilyLogLik`, `weightedExpFamilyLogLikHess_symm`,
     `weightedExpFamilyLogLikHess_negSemidef`, and `weightedExpFamilyLogLikHess_negDef_of_minimal`.
   * `reparam_isMaxOn_weightedExpFamilyLogLik_iff`,
     `existsUnique_reparam_isMaxOn_weightedExpFamilyLogLik`, and `reparam_wmle_eq_inv`.
4. **Hölder and Lehmer weighted exponential-family subclasses**:
   * `holderExpFamilySubclass_score_eq` and `lehmerExpFamilySubclass_score_eq`.
5. **Multinomial non-identifiability on `TauCeti.Probability.multinomialMeasure`**:
   * `multinomialCarrier`, `multinomialSuffStat`, `multinomialBaseMeasure`,
     `partitionFn_multinomial`, `logPartition_multinomial`,
     `multinomialMeasure_eq_expFamilyMeasure`, `multinomial_not_minimal`,
     `multinomial_cov_mulVec_ones`, `multinomial_cov_const_eq_zero`,
     `multinomial_weightedLogLik_shift_invariant`, and a concrete `Fin 3`, `N = 2` witness.

## Source correspondence

All references are to `MLE_HL_nd.tex` (`arXiv:2405.00964`):

* Section 3, Eqs. `(6)`–`(11)` (lines 148–212): `weightedExpFamilyLik`,
  `log_weightedExpFamilyLik_eq_weightedExpFamilyLogLik`, `hasFDerivAt_weightedExpFamilyLogLik`,
  `fderiv_weightedExpFamilyLogLik_eq_zero_iff`, `weightedExpFamilyLogLikHess`,
  `existsUnique_reparam_isMaxOn_weightedExpFamilyLogLik`, `holderExpFamilySubclass_score_eq`,
  `lehmerExpFamilySubclass_score_eq`, and the multinomial non-identifiability analysis.
* Appendix A, Eqs. `(20)`–`(22)` (lines 347–411): `partialDeriv_weightedExpFamilyLogLik`,
  `hasFDerivAt_partialDeriv_weightedExpFamilyLogLik`,
  `partialDeriv_partialDeriv_weightedExpFamilyLogLik`, `weightedExpFamilyLogLikHess_symm`, and
  `weightedExpFamilyLogLikHess_negSemidef`.
* Appendix B (lines 415–456): `weightedExpFamilyLogLikHess_negDef_of_minimal` and
  `existsUnique_reparam_isMaxOn_weightedExpFamilyLogLik`.
-/

public section

namespace Papers.arxiv_2405_00964

open Convexity Filter MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped Topology ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ}

/-! ### 1. Weighted Likelihood and Log-Weighted Likelihood -/

section WeightedLikelihood

/-- Weighted likelihood `∏ i ∈ s, (expFamilyPDFReal μ a T η (x i)) ^ (w i)` of observations
`x : ι → 𝒳` with weights `w : ι → ℝ` over a finite index set `s`. -/
noncomputable def weightedExpFamilyLik {ι : Type*} (μ : Measure 𝒳) (a : 𝒳 → ℝ)
    (T : 𝒳 → Fin q → ℝ) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι) (η : Fin q → ℝ) : ℝ :=
  ∏ i ∈ s, (expFamilyPDFReal μ a T η (x i)) ^ (w i)

/-- Definitional expansion of `weightedExpFamilyLik` as a function of `η`. -/
theorem weightedExpFamilyLik_def {ι : Type*} (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι) :
    weightedExpFamilyLik μ a T w x s =
      fun η ↦ ∏ i ∈ s, (expFamilyPDFReal μ a T η (x i)) ^ (w i) := by rfl

/-- Product-of-densities formula for `weightedExpFamilyLik` at a natural parameter `η`. -/
theorem weightedExpFamilyLik_eq_prod {ι : Type*} (μ : Measure 𝒳) (a : 𝒳 → ℝ)
    (T : 𝒳 → Fin q → ℝ) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι) (η : Fin q → ℝ) :
    weightedExpFamilyLik μ a T w x s η =
      ∏ i ∈ s, (expFamilyPDFReal μ a T η (x i)) ^ (w i) := by rfl

/-- Pointwise evaluation formula for `weightedExpFamilyLik` in terms of `a`, `T`, and
`logPartition`. -/
@[simp, grind =]
theorem weightedExpFamilyLik_apply {ι : Type*} (μ : Measure 𝒳) (a : 𝒳 → ℝ)
    (T : 𝒳 → Fin q → ℝ) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι) (η : Fin q → ℝ) :
    weightedExpFamilyLik μ a T w x s η =
      ∏ i ∈ s, (a (x i) * Real.exp (∑ j : Fin q, η j * T (x i) j - logPartition μ a T η)) ^
        (w i) := by rfl

/-- Positivity of `weightedExpFamilyLik` whenever the carrier density is strictly positive on
every sample point in `s`. -/
theorem weightedExpFamilyLik_pos {ι : Type*} (μ : Measure 𝒳) {a : 𝒳 → ℝ}
    (T : 𝒳 → Fin q → ℝ) (w : ι → ℝ) (x : ι → 𝒳) {s : Finset ι}
    (ha_pos : ∀ i ∈ s, 0 < a (x i)) (η : Fin q → ℝ) :
    0 < weightedExpFamilyLik μ a T w x s η := by
  rw [weightedExpFamilyLik_apply]
  refine Finset.prod_pos fun i hi ↦ ?_
  exact Real.rpow_pos_of_pos (mul_pos (ha_pos i hi) (Real.exp_pos _)) _

/-- Taking the natural logarithm of `weightedExpFamilyLik` recovers `weightedExpFamilyLogLik`
whenever the carrier density is strictly positive on `s`. -/
theorem log_weightedExpFamilyLik_eq_weightedExpFamilyLogLik {ι : Type*} (μ : Measure 𝒳)
    {a : 𝒳 → ℝ} (T : 𝒳 → Fin q → ℝ) (w : ι → ℝ) (x : ι → 𝒳) {s : Finset ι}
    (ha_pos : ∀ i ∈ s, 0 < a (x i)) (η : Fin q → ℝ) :
    Real.log (weightedExpFamilyLik μ a T w x s η) =
      weightedExpFamilyLogLik μ a T w x s η := by
  rw [weightedExpFamilyLik_apply, weightedExpFamilyLogLik_apply]
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpdf : 0 < a (x i) *
        Real.exp (∑ j : Fin q, η j * T (x i) j - logPartition μ a T η) :=
      mul_pos (ha_pos i hi) (Real.exp_pos _)
    rw [Real.log_rpow hpdf, Real.log_mul (ha_pos i hi).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  · intro i hi
    exact (Real.rpow_pos_of_pos (mul_pos (ha_pos i hi) (Real.exp_pos _)) _).ne'

end WeightedLikelihood

/-! ### 2. Gradient, Partial Derivatives, and Critical-Point Score Theorem -/

section FirstOrderOptimality

/-- Fréchet differentiability of `weightedExpFamilyLogLik` on any open subset
`Ω ⊆ naturalParamDomain μ a T`. -/
theorem hasFDerivAt_weightedExpFamilyLogLik {ι : Type*} {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z) {T : 𝒳 → Fin q → ℝ}
    (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι)
    {η : Fin q → ℝ} (hη : η ∈ Ω) :
    HasFDerivAt (weightedExpFamilyLogLik μ a T w x s)
      (∑ j : Fin q, ((∑ i ∈ s, w i * T (x i) j) -
        (∑ i ∈ s, w i) * expFamilyMeanParam μ a T η j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j) η := by
  let proj : Fin q → (Fin q → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j
  have hlog := hasFDerivAt_logPartition ha_meas ha_nn hT hΩ hΩ_sub hη
  have h_term : ∀ i : ι, HasFDerivAt
      (fun η' : Fin q → ℝ ↦
        w i * (Real.log (a (x i)) + (∑ j : Fin q, η' j * T (x i) j) - logPartition μ a T η'))
      (w i • (∑ j : Fin q, (T (x i) j - expFamilyMeanParam μ a T η j) • proj j)) η := by
    intro i
    have hlin : HasFDerivAt (fun η' : Fin q → ℝ ↦ ∑ j : Fin q, η' j * T (x i) j)
        (∑ j : Fin q, T (x i) j • proj j) η := by
      have h_eq : (fun η' : Fin q → ℝ ↦ ∑ j : Fin q, η' j * T (x i) j) =
          fun η' ↦ (∑ j : Fin q, T (x i) j • proj j) η' := by
        ext η'
        simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, proj, smul_eq_mul,
          mul_comm]
      rw [h_eq]
      exact ContinuousLinearMap.hasFDerivAt _
    have h_inner := ((hasFDerivAt_const (Real.log (a (x i))) η).add hlin).sub hlog
    have h_const := h_inner.const_mul (w i)
    refine h_const.congr_fderiv ?_
    rw [zero_add, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
  have h_sum : HasFDerivAt
      (∑ i ∈ s, fun η' : Fin q → ℝ ↦
        w i * (Real.log (a (x i)) + (∑ j : Fin q, η' j * T (x i) j) - logPartition μ a T η'))
      (∑ i ∈ s, w i • (∑ j : Fin q, (T (x i) j - expFamilyMeanParam μ a T η j) • proj j)) η :=
    HasFDerivAt.sum fun i _ ↦ h_term i
  have h_fn : (∑ i ∈ s, fun η' : Fin q → ℝ ↦ w i *
      (Real.log (a (x i)) + (∑ j : Fin q, η' j * T (x i) j) - logPartition μ a T η')) =
      weightedExpFamilyLogLik μ a T w x s := by
    ext η'
    simp [Finset.sum_apply, weightedExpFamilyLogLik_apply]
  rw [h_fn] at h_sum
  refine h_sum.congr_fderiv ?_
  ext v
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, proj, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := s) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [← Finset.sum_mul]
    ring

/-- Coordinate partial derivative of `weightedExpFamilyLogLik` along `η_j`. -/
theorem partialDeriv_weightedExpFamilyLogLik {ι : Type*} {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z) {T : 𝒳 → Fin q → ℝ}
    (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι)
    {η : Fin q → ℝ} (hη : η ∈ Ω) (j : Fin q) :
    HasDerivAt (fun t ↦ weightedExpFamilyLogLik μ a T w x s (Function.update η j t))
      ((∑ i ∈ s, w i * T (x i) j) - (∑ i ∈ s, w i) * expFamilyMeanParam μ a T η j) (η j) := by
  have hf := hasFDerivAt_weightedExpFamilyLogLik ha_meas ha_nn hT hΩ hΩ_sub w x s hη
  rw [← Function.update_eq_self j η] at hf
  refine (hf.comp (η j) (hasFDerivAt_update η (η j))).hasDerivAt.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
    (fun hm ↦ absurd (Finset.mem_univ j) hm)]
  simp

/-- Vanishing of the Fréchet derivative of `weightedExpFamilyLogLik` at `η ∈ Ω` is equivalent
to the score / moment-matching equation whenever total sample weight is nonzero. -/
theorem fderiv_weightedExpFamilyLogLik_eq_zero_iff {ι : Type*} {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z) {T : 𝒳 → Fin q → ℝ}
    (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (w : ι → ℝ) (x : ι → 𝒳) {s : Finset ι}
    (hW : ∑ i ∈ s, w i ≠ 0) {η : Fin q → ℝ} (hη : η ∈ Ω) :
    fderiv ℝ (weightedExpFamilyLogLik μ a T w x s) η = 0 ↔
      expFamilyMeanParam μ a T η =
        fun j ↦ (∑ i ∈ s, w i * T (x i) j) / ∑ i ∈ s, w i := by
  have hf := (hasFDerivAt_weightedExpFamilyLogLik ha_meas ha_nn hT hΩ hΩ_sub w x s hη).fderiv
  rw [hf]
  constructor
  · intro h0
    ext j
    have hj := DFunLike.congr_fun h0 (Pi.single j 1)
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, zero_apply,
      smul_eq_mul] at hj
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hm ↦ absurd (Finset.mem_univ j) hm)] at hj
    simp only [Pi.single_apply, ↓reduceIte, mul_one] at hj
    exact eq_div_of_mul_eq hW (by linarith)
  · intro h_eq
    ext v
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, zero_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := congrFun h_eq j
    rw [hj, mul_div_cancel₀ _ hW, sub_self, zero_mul]

/-- Global maximization of `weightedExpFamilyLogLik` on an open convex domain
`Ω ⊆ naturalParamDomain μ a T` is equivalent to vanishing of its Fréchet derivative. -/
theorem isMaxOn_weightedExpFamilyLogLik_iff_critical {ι : Type*} {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z) {T : 𝒳 → Fin q → ℝ}
    (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (w : ι → ℝ) (x : ι → 𝒳) {s : Finset ι}
    (hW : 0 < ∑ i ∈ s, w i) {η₀ : Fin q → ℝ} (hη₀ : η₀ ∈ Ω) :
    IsMaxOn (weightedExpFamilyLogLik μ a T w x s) Ω η₀ ↔
      fderiv ℝ (weightedExpFamilyLogLik μ a T w x s) η₀ = 0 :=
  (isMaxOn_weightedExpFamilyLogLik_iff_meanParam_eq ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub
    w x s hW hη₀).trans
    (fderiv_weightedExpFamilyLogLik_eq_zero_iff ha_meas ha_nn hT hΩ hΩ_sub w x hW.ne' hη₀).symm

end FirstOrderOptimality

/-! ### 3. Hessian Matrix, Second-Order Optimality, and Uniqueness -/

section SecondOrderAndUniqueness

/-- Hessian matrix entries `-(∑ m ∈ s, w m) * expFamilyCovMatrix μ a T η i j` of the weighted
log-likelihood function. -/
noncomputable def weightedExpFamilyLogLikHess {ι : Type*} (μ : Measure 𝒳) (a : 𝒳 → ℝ)
    (T : 𝒳 → Fin q → ℝ) (w : ι → ℝ) (s : Finset ι) (η : Fin q → ℝ) (i j : Fin q) : ℝ :=
  -(∑ m ∈ s, w m) * expFamilyCovMatrix μ a T η i j

/-- Definitional matrix formula for `weightedExpFamilyLogLikHess`. -/
theorem weightedExpFamilyLogLikHess_def {ι : Type*} (μ : Measure 𝒳) (a : 𝒳 → ℝ)
    (T : 𝒳 → Fin q → ℝ) (w : ι → ℝ) (s : Finset ι) (η : Fin q → ℝ) :
    weightedExpFamilyLogLikHess μ a T w s η =
      fun i j ↦ -(∑ m ∈ s, w m) * expFamilyCovMatrix μ a T η i j := by rfl

/-- Pointwise evaluation formula for `weightedExpFamilyLogLikHess`. -/
@[simp, grind =]
theorem weightedExpFamilyLogLikHess_apply {ι : Type*} (μ : Measure 𝒳) (a : 𝒳 → ℝ)
    (T : 𝒳 → Fin q → ℝ) (w : ι → ℝ) (s : Finset ι) (η : Fin q → ℝ) (i j : Fin q) :
    weightedExpFamilyLogLikHess μ a T w s η i j =
      -(∑ m ∈ s, w m) * expFamilyCovMatrix μ a T η i j := by rfl

/-- Fréchet differentiability of the `j`-th partial derivative of `weightedExpFamilyLogLik` on
any open subset `Ω ⊆ naturalParamDomain μ a T`, with derivative given by the `j`-th column of
`weightedExpFamilyLogLikHess`. -/
theorem hasFDerivAt_partialDeriv_weightedExpFamilyLogLik {ι : Type*} {μ : Measure 𝒳}
    {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z) {T : 𝒳 → Fin q → ℝ}
    (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι)
    {η : Fin q → ℝ} (hη : η ∈ Ω) (j : Fin q) :
    HasFDerivAt
      (fun η' ↦ fderiv ℝ (weightedExpFamilyLogLik μ a T w x s) η' (Pi.single j 1))
      (∑ i : Fin q, weightedExpFamilyLogLikHess μ a T w s η i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) i) η := by
  have hmean := hasFDerivAt_expFamilyMeanParam ha_meas ha_nn hT hΩ hΩ_sub hη j
  have hsub : HasFDerivAt
      (fun η' ↦ (∑ m ∈ s, w m * T (x m) j) -
        (∑ m ∈ s, w m) * expFamilyMeanParam μ a T η' j)
      (0 - (∑ m ∈ s, w m) • ∑ i : Fin q, expFamilyCovMatrix μ a T η i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) i) η :=
    (hasFDerivAt_const (∑ m ∈ s, w m * T (x m) j) η).sub (hmean.const_mul (∑ m ∈ s, w m))
  have h_ev : (fun η' ↦ fderiv ℝ (weightedExpFamilyLogLik μ a T w x s) η' (Pi.single j 1)) =ᶠ[𝓝 η]
      fun η' ↦ (∑ m ∈ s, w m * T (x m) j) -
        (∑ m ∈ s, w m) * expFamilyMeanParam μ a T η' j := by
    filter_upwards [hΩ.mem_nhds hη] with η' hη'
    rw [(hasFDerivAt_weightedExpFamilyLogLik ha_meas ha_nn hT hΩ hΩ_sub w x s hη').fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hm ↦ absurd (Finset.mem_univ j) hm)]
    simp
  refine (hsub.congr_of_eventuallyEq h_ev).congr_fderiv ?_
  rw [zero_sub, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_smul, smul_smul, weightedExpFamilyLogLikHess_apply]

/-- Second-order partial derivative of `weightedExpFamilyLogLik`: differentiating the `j`-th
partial derivative with respect to `η_i` yields `weightedExpFamilyLogLikHess μ a T w s η i j`. -/
theorem partialDeriv_partialDeriv_weightedExpFamilyLogLik {ι : Type*} {μ : Measure 𝒳}
    {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z) {T : 𝒳 → Fin q → ℝ}
    (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι)
    {η : Fin q → ℝ} (hη : η ∈ Ω) (i j : Fin q) :
    HasDerivAt
      (fun t ↦ fderiv ℝ (weightedExpFamilyLogLik μ a T w x s)
        (Function.update η i t) (Pi.single j 1))
      (weightedExpFamilyLogLikHess μ a T w s η i j) (η i) := by
  have hcov := partialDeriv_expFamilyMeanParam_eq_cov ha_meas ha_nn hT hΩ hΩ_sub hη i j
  have hsub : HasDerivAt
      (fun t ↦ (∑ m ∈ s, w m * T (x m) j) -
        (∑ m ∈ s, w m) * expFamilyMeanParam μ a T (Function.update η i t) j)
      (0 - (∑ m ∈ s, w m) * expFamilyCovMatrix μ a T η i j) (η i) :=
    (hasDerivAt_const (η i) (∑ m ∈ s, w m * T (x m) j)).sub (hcov.const_mul (∑ m ∈ s, w m))
  have h_cont : ContinuousAt (Function.update η i) (η i) := by
    rw [continuousAt_pi]
    intro k
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      exact continuousAt_id
    · simp [hk, continuousAt_const]
  have h_mem : ∀ᶠ t in 𝓝 (η i), Function.update η i t ∈ Ω := by
    refine h_cont.tendsto.eventually ?_
    simpa [Function.update_eq_self] using hΩ.mem_nhds hη
  have h_ev : (fun t ↦ fderiv ℝ (weightedExpFamilyLogLik μ a T w x s)
        (Function.update η i t) (Pi.single j 1)) =ᶠ[𝓝 (η i)]
      fun t ↦ (∑ m ∈ s, w m * T (x m) j) -
        (∑ m ∈ s, w m) * expFamilyMeanParam μ a T (Function.update η i t) j := by
    filter_upwards [h_mem] with t ht
    rw [(hasFDerivAt_weightedExpFamilyLogLik ha_meas ha_nn hT hΩ hΩ_sub w x s ht).fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hm ↦ absurd (Finset.mem_univ j) hm)]
    simp
  refine (hsub.congr_of_eventuallyEq h_ev).congr_deriv ?_
  rw [weightedExpFamilyLogLikHess_apply]
  ring

/-- Symmetry of the weighted log-likelihood Hessian matrix. -/
theorem weightedExpFamilyLogLikHess_symm {ι : Type*} (μ : Measure 𝒳) (a : 𝒳 → ℝ)
    (T : 𝒳 → Fin q → ℝ) (w : ι → ℝ) (s : Finset ι) (η : Fin q → ℝ) (i j : Fin q) :
    weightedExpFamilyLogLikHess μ a T w s η i j =
      weightedExpFamilyLogLikHess μ a T w s η j i := by
  simp only [weightedExpFamilyLogLikHess_apply, expFamilyCovMatrix_comm]

/-- Negative semidefiniteness of the weighted log-likelihood Hessian on any open subset
`Ω ⊆ naturalParamDomain μ a T` when the total sample weight is nonnegative. -/
theorem weightedExpFamilyLogLikHess_negSemidef {ι : Type*} {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z) {T : 𝒳 → Fin q → ℝ}
    (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (w : ι → ℝ) (s : Finset ι)
    (hW : 0 ≤ ∑ m ∈ s, w m) {η : Fin q → ℝ} (hη : η ∈ Ω) (y : Fin q → ℝ) :
    ∑ i : Fin q, ∑ j : Fin q, y i * weightedExpFamilyLogLikHess μ a T w s η i j * y j ≤ 0 := by
  have hcov := dotProduct_mulVec_expFamilyCovMatrix_nonneg ha_meas ha_nn hT hΩ hΩ_sub hη y
  have h_eq : (∑ i : Fin q, ∑ j : Fin q, y i * weightedExpFamilyLogLikHess μ a T w s η i j * y j) =
      -(∑ m ∈ s, w m) * ∑ i : Fin q, ∑ j : Fin q, y i * expFamilyCovMatrix μ a T η i j * y j := by
    simp_rw [weightedExpFamilyLogLikHess_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h_eq]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hW) hcov

/-- Strict negative definiteness of the weighted log-likelihood Hessian on an open minimal
exponential-family domain `Ω` when the total sample weight is strictly positive. -/
theorem weightedExpFamilyLogLikHess_negDef_of_minimal {ι : Type*} {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z) {T : 𝒳 → Fin q → ℝ}
    (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (hmin : IsMinimalExpFamily μ a T Ω)
    (w : ι → ℝ) (s : Finset ι) (hW : 0 < ∑ m ∈ s, w m) {η : Fin q → ℝ} (hη : η ∈ Ω)
    {y : Fin q → ℝ} (hy : y ≠ 0) :
    ∑ i : Fin q, ∑ j : Fin q, y i * weightedExpFamilyLogLikHess μ a T w s η i j * y j < 0 := by
  have hcov := posDef_expFamilyCovMatrix_of_minimal ha_meas ha_nn hT hΩ hΩ_sub hmin hη hy
  have h_eq : (∑ i : Fin q, ∑ j : Fin q, y i * weightedExpFamilyLogLikHess μ a T w s η i j * y j) =
      -(∑ m ∈ s, w m) * ∑ i : Fin q, ∑ j : Fin q, y i * expFamilyCovMatrix μ a T η i j * y j := by
    simp_rw [weightedExpFamilyLogLikHess_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h_eq]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hW) hcov

/-- Score-equation characterization for a reparameterized weighted log-likelihood objective
`θ ↦ weightedExpFamilyLogLik μ a T w x s (ηMap θ)` on `Θ` with `ηMap '' Θ = Ω`. -/
theorem reparam_isMaxOn_weightedExpFamilyLogLik_iff {P : Type*} {ι : Type*} {μ : Measure 𝒳}
    {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z) {T : 𝒳 → Fin q → ℝ}
    (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {Θ : Set P} {ηMap : P → (Fin q → ℝ)}
    (hη_img : ηMap '' Θ = Ω) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι) (hW : 0 < ∑ i ∈ s, w i)
    {θ₀ : P} (hθ₀ : θ₀ ∈ Θ) :
    IsMaxOn (fun θ ↦ weightedExpFamilyLogLik μ a T w x s (ηMap θ)) Θ θ₀ ↔
      expFamilyMeanParam μ a T (ηMap θ₀) =
        fun j ↦ (∑ i ∈ s, w i * T (x i) j) / ∑ i ∈ s, w i := by
  have hη₀ : ηMap θ₀ ∈ Ω := hη_img ▸ ⟨θ₀, hθ₀, rfl⟩
  rw [← isMaxOn_weightedExpFamilyLogLik_iff_meanParam_eq ha_meas ha_nn hT hΩ hΩ_conv
    hΩ_sub w x s hW hη₀]
  constructor
  · intro hmax η hη
    rw [← hη_img] at hη
    obtain ⟨θ, hθ, rfl⟩ := hη
    exact hmax hθ
  · intro hmax θ hθ
    exact hmax (hη_img ▸ ⟨θ, hθ, rfl⟩)

/-- Existence and uniqueness of the reparameterized weighted maximum likelihood estimator on `Θ`
when the family is minimal on `Ω = ηMap '' Θ`, `ηMap` is injective on `Θ`, and the weighted
empirical sufficient statistic lies in the mean-parameter image `expFamilyMeanParam μ a T '' Ω`. -/
theorem existsUnique_reparam_isMaxOn_weightedExpFamilyLogLik {P : Type*} {ι : Type*}
    {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    (hmin : IsMinimalExpFamily μ a T Ω) {Θ : Set P} {ηMap : P → (Fin q → ℝ)}
    (hη_inj : Set.InjOn ηMap Θ) (hη_img : ηMap '' Θ = Ω)
    (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι) (hW : 0 < ∑ i ∈ s, w i)
    (h_sol : (fun j ↦ (∑ i ∈ s, w i * T (x i) j) / ∑ i ∈ s, w i) ∈
      expFamilyMeanParam μ a T '' Ω) :
    ∃! θ ∈ Θ, IsMaxOn (fun θ' ↦ weightedExpFamilyLogLik μ a T w x s (ηMap θ')) Θ θ := by
  obtain ⟨η₀, hη₀, hmean₀⟩ := h_sol
  have hη₀' : η₀ ∈ ηMap '' Θ := hη_img.symm ▸ hη₀
  obtain ⟨θ₀, hθ₀, rfl⟩ := hη₀'
  refine ⟨θ₀, ⟨hθ₀, ?_⟩, ?_⟩
  · exact (reparam_isMaxOn_weightedExpFamilyLogLik_iff ha_meas ha_nn hT hΩ hΩ_conv
      hΩ_sub hη_img w x s hW hθ₀).mpr hmean₀
  · rintro θ₁ ⟨hθ₁, hmax₁⟩
    have hmean₁ := (reparam_isMaxOn_weightedExpFamilyLogLik_iff ha_meas ha_nn hT hΩ hΩ_conv
      hΩ_sub hη_img w x s hW hθ₁).mp hmax₁
    have hη_eq : ηMap θ₁ = ηMap θ₀ :=
      injOn_expFamilyMeanParam ha_meas ha_nn hT hΩ hΩ_sub hmin
        (hη_img ▸ ⟨θ₁, hθ₁, rfl⟩) hη₀ (hmean₁.trans hmean₀.symm)
    exact hη_inj hθ₁ hθ₀ hη_eq

/-- Explicit inverse-composition formula `θ₀ = ηMap⁻¹(r⁻¹(tbar))` for a reparameterized weighted
maximum likelihood estimator under minimality and parameter injectivity. -/
theorem reparam_wmle_eq_inv {P : Type*} [Nonempty P] {ι : Type*} {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z) {T : 𝒳 → Fin q → ℝ}
    (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (hmin : IsMinimalExpFamily μ a T Ω)
    {Θ : Set P} {ηMap : P → (Fin q → ℝ)} (hη_inj : Set.InjOn ηMap Θ)
    (hη_img : ηMap '' Θ = Ω) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι) (hW : 0 < ∑ i ∈ s, w i)
    {θ₀ : P} (hθ₀ : θ₀ ∈ Θ)
    (hmax : IsMaxOn (fun θ ↦ weightedExpFamilyLogLik μ a T w x s (ηMap θ)) Θ θ₀) :
    θ₀ = Function.invFunOn ηMap Θ (Function.invFunOn (expFamilyMeanParam μ a T) Ω
      (fun j ↦ (∑ i ∈ s, w i * T (x i) j) / ∑ i ∈ s, w i)) := by
  have hmean := (reparam_isMaxOn_weightedExpFamilyLogLik_iff ha_meas ha_nn hT hΩ hΩ_conv
    hΩ_sub hη_img w x s hW hθ₀).mp hmax
  have hη₀ : ηMap θ₀ ∈ Ω := hη_img ▸ ⟨θ₀, hθ₀, rfl⟩
  have hr_inj := injOn_expFamilyMeanParam ha_meas ha_nn hT hΩ hΩ_sub hmin
  have h_inner : Function.invFunOn (expFamilyMeanParam μ a T) Ω
      (fun j ↦ (∑ i ∈ s, w i * T (x i) j) / ∑ i ∈ s, w i) = ηMap θ₀ := by
    rw [← hmean]
    exact hr_inj.leftInvOn_invFunOn hη₀
  rw [h_inner]
  exact (hη_inj.leftInvOn_invFunOn hθ₀).symm

end SecondOrderAndUniqueness

/-! ### 4. Hölder and Lehmer Weighted Exponential-Family Subclasses -/

section HolderAndLehmerSubclasses

/-- In the power-transformed exponential family `T z j = z j ^ α j` with sample weights `w`, any
maximizer `η₀ ∈ Ω` matches the `α j`-th power of the weighted Hölder central tendency. -/
theorem holderExpFamilySubclass_score_eq {n : ℕ} {μ : Measure (Fin q → ℝ)}
    {a : (Fin q → ℝ) → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z) (α : Fin q → ℝ)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a (fun z j ↦ z j ^ α j))
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i : Fin n, w i)
    {x : Fin n → Fin q → ℝ} (hx : ∀ i j, 0 ≤ x i j) {η₀ : Fin q → ℝ} (hη₀ : η₀ ∈ Ω)
    (hmax : IsMaxOn
      (weightedExpFamilyLogLik μ a (fun z j ↦ z j ^ α j) w x Finset.univ) Ω η₀)
    {j : Fin q} (hα : α j ≠ 0) :
    expFamilyMeanParam μ a (fun z j ↦ z j ^ α j) η₀ j =
      holderCentrality n w (fun i ↦ x i j) (α j) ^ (α j) := by
  have hT_meas : Measurable (fun (z : Fin q → ℝ) (k : Fin q) ↦ z k ^ α k) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).pow_const (α k)
  have hscore := (isMaxOn_weightedExpFamilyLogLik_iff_meanParam_eq ha_meas ha_nn hT_meas hΩ
    hΩ_conv hΩ_sub w x Finset.univ hW hη₀).mp hmax
  have hj := congrFun hscore j
  rw [hj, holderCentrality_apply_of_ne_zero n w (fun i ↦ x i j) hα]
  have hbase_nn : 0 ≤ (∑ i : Fin n, w i * x i j ^ α j) / ∑ i : Fin n, w i :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hw i) (Real.rpow_nonneg (hx i j) _)) hW.le
  rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hα, Real.rpow_one]

/-- Extracting the weighted Hölder central tendency directly from the `j`-th mean parameter at
any maximizer `η₀ ∈ Ω`. -/
theorem holderCentrality_eq_rpow_expFamilyMeanParam {n : ℕ} {μ : Measure (Fin q → ℝ)}
    {a : (Fin q → ℝ) → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z) (α : Fin q → ℝ)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a (fun z j ↦ z j ^ α j))
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i : Fin n, w i)
    {x : Fin n → Fin q → ℝ} (hx : ∀ i j, 0 ≤ x i j) {η₀ : Fin q → ℝ} (hη₀ : η₀ ∈ Ω)
    (hmax : IsMaxOn
      (weightedExpFamilyLogLik μ a (fun z j ↦ z j ^ α j) w x Finset.univ) Ω η₀)
    {j : Fin q} (hα : α j ≠ 0) :
    holderCentrality n w (fun i ↦ x i j) (α j) =
      (expFamilyMeanParam μ a (fun z j ↦ z j ^ α j) η₀ j) ^ (1 / α j) := by
  have hscore := holderExpFamilySubclass_score_eq ha_meas ha_nn α hΩ hΩ_conv hΩ_sub hw hW hx
    hη₀ hmax hα
  have hH_nn : 0 ≤ holderCentrality n w (fun i ↦ x i j) (α j) := by
    rw [holderCentrality_apply_of_ne_zero n w (fun i ↦ x i j) hα]
    exact Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hw i) (Real.rpow_nonneg (hx i j) _)) hW.le) _
  rw [hscore, ← Real.rpow_mul hH_nn, mul_one_div_cancel hα, Real.rpow_one]

/-- In the natural exponential family `T z = z` with coordinatewise value-dependent observation
weights `u_j i = w i * x i j ^ (α j - 1)`, any maximizer `η₀ ∈ Ω` has `j`-th mean parameter
equal to the weighted Lehmer central tendency `lehmerCentrality n w (fun i ↦ x i j) (α j)`. -/
theorem lehmerExpFamilySubclass_score_eq {n : ℕ} {μ : Measure (Fin q → ℝ)}
    {a : (Fin q → ℝ) → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ z, 0 ≤ a z) (α : Fin q → ℝ)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a id)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i : Fin n, w i)
    {x : Fin n → Fin q → ℝ} (hx : ∀ i j, 0 < x i j) (j : Fin q)
    {η₀ : Fin q → ℝ} (hη₀ : η₀ ∈ Ω)
    (hmax : IsMaxOn (weightedExpFamilyLogLik μ a id
      (fun i ↦ w i * x i j ^ (α j - 1)) x Finset.univ) Ω η₀) :
    expFamilyMeanParam μ a id η₀ j = lehmerCentrality n w (fun i ↦ x i j) (α j) := by
  have h_pos_i : ∃ i₀ : Fin n, 0 < w i₀ := by
    by_contra! hle
    have hsum : ∑ i : Fin n, w i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hle i
    linarith
  obtain ⟨i₀, hi₀⟩ := h_pos_i
  have hu_nn : ∀ i : Fin n, 0 ≤ w i * x i j ^ (α j - 1) :=
    fun i ↦ mul_nonneg (hw i) (Real.rpow_pos_of_pos (hx i j) _).le
  have hu_pos : 0 < ∑ i : Fin n, w i * x i j ^ (α j - 1) := by
    refine lt_of_lt_of_le (mul_pos hi₀ (Real.rpow_pos_of_pos (hx i₀ j) (α j - 1))) ?_
    exact Finset.single_le_sum (fun i _ ↦ hu_nn i) (Finset.mem_univ i₀)
  have hscore := (isMaxOn_weightedExpFamilyLogLik_iff_meanParam_eq ha_meas ha_nn measurable_id
    hΩ hΩ_conv hΩ_sub (fun i ↦ w i * x i j ^ (α j - 1)) x Finset.univ hu_pos hη₀).mp hmax
  have hj := congrFun hscore j
  dsimp only [id_eq] at hj
  rw [hj, lehmerCentrality_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, ← Real.rpow_add_one (hx i j).ne', sub_add_cancel]

/-- The normalized coordinatewise weight `u_j i / ∑ m, u_j m` in `lehmerExpFamilySubclass_score_eq`
equals the Lehmer value-selection weight `lehmerVWeight n w (fun i ↦ x i j) (α j) i`. -/
theorem lehmerExpFamilySubclass_vWeight_eq {n : ℕ} (w : Fin n → ℝ) (x : Fin n → Fin q → ℝ)
    (α : Fin q → ℝ) (j : Fin q) (i : Fin n) :
    (w i * x i j ^ (α j - 1)) / (∑ m : Fin n, w m * x m j ^ (α j - 1)) =
      lehmerVWeight n w (fun m ↦ x m j) (α j) i := by
  rw [lehmerVWeight_apply]

end HolderAndLehmerSubclasses

/-! ### 5. Multinomial Non-Identifiability on `TauCeti.Probability.multinomialMeasure` -/

section MultinomialNonIdentifiability

/-- Carrier function `a(x) = N! / ∏ j, (x j)!` of the `k`-category, `N`-trial multinomial
exponential family. -/
noncomputable def multinomialCarrier {k : ℕ} (N : ℕ) (x : Fin k → ℕ) : ℝ :=
  (N.factorial : ℝ) / ∏ j : Fin k, ((x j).factorial : ℝ)

/-- Definitional expansion of `multinomialCarrier` as a function of `x`. -/
theorem multinomialCarrier_def {k : ℕ} (N : ℕ) :
    multinomialCarrier (k := k) N =
      fun x ↦ (N.factorial : ℝ) / ∏ j : Fin k, ((x j).factorial : ℝ) := by rfl

/-- Pointwise evaluation formula for `multinomialCarrier`. -/
@[simp, grind =]
theorem multinomialCarrier_apply {k : ℕ} (N : ℕ) (x : Fin k → ℕ) :
    multinomialCarrier N x = (N.factorial : ℝ) / ∏ j : Fin k, ((x j).factorial : ℝ) := by rfl

/-- Strict positivity of `multinomialCarrier N x`. -/
theorem multinomialCarrier_pos {k : ℕ} (N : ℕ) (x : Fin k → ℕ) :
    0 < multinomialCarrier N x := by
  rw [multinomialCarrier_apply]
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))
    (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (x j)))

/-- Nonnegativity of `multinomialCarrier N x`. -/
theorem multinomialCarrier_nonneg {k : ℕ} (N : ℕ) (x : Fin k → ℕ) :
    0 ≤ multinomialCarrier N x := (multinomialCarrier_pos N x).le

/-- On count vectors summing to `N`, `multinomialCarrier N x` agrees with the multinomial
coefficient `(Nat.multinomial Finset.univ x : ℝ)`. -/
theorem multinomialCarrier_eq_natMultinomial {k N : ℕ} {x : Fin k → ℕ}
    (hx : ∑ j : Fin k, x j = N) :
    multinomialCarrier N x = (Nat.multinomial Finset.univ x : ℝ) := by
  rw [multinomialCarrier_apply]
  have hprod : (∏ j : Fin k, ((x j).factorial : ℝ)) ≠ 0 := by positivity
  symm
  apply (eq_div_iff hprod).2
  rw [mul_comm, ← hx]
  exact_mod_cast Nat.multinomial_spec Finset.univ x

/-- Sufficient statistic `T(x)_j = (x_j : ℝ)` for the multinomial exponential family. -/
def multinomialSuffStat {k : ℕ} (x : Fin k → ℕ) (j : Fin k) : ℝ := (x j : ℝ)

/-- Definitional expansion of `multinomialSuffStat`. -/
theorem multinomialSuffStat_def {k : ℕ} :
    (multinomialSuffStat (k := k)) = fun x j ↦ (x j : ℝ) := by rfl

/-- Pointwise evaluation formula for `multinomialSuffStat`. -/
@[simp, grind =]
theorem multinomialSuffStat_apply {k : ℕ} (x : Fin k → ℕ) (j : Fin k) :
    multinomialSuffStat x j = (x j : ℝ) := by rfl

/-- Counting base measure restricted to count vectors `x : Fin k → ℕ` summing to `N`. -/
noncomputable def multinomialBaseMeasure (k N : ℕ) : Measure (Fin k → ℕ) :=
  Measure.count.restrict {x : Fin k → ℕ | ∑ j : Fin k, x j = N}

/-- Definitional formula for `multinomialBaseMeasure`. -/
theorem multinomialBaseMeasure_def (k N : ℕ) :
    multinomialBaseMeasure k N =
      Measure.count.restrict {x : Fin k → ℕ | ∑ j : Fin k, x j = N} := by rfl

/-- Decomposition of `multinomialBaseMeasure k N` as a finite sum of Dirac measures over the
antidiagonal `Finset.piAntidiag Finset.univ N`. -/
theorem multinomialBaseMeasure_eq_sum_dirac (k N : ℕ) :
    multinomialBaseMeasure k N =
      ∑ x ∈ Finset.piAntidiag Finset.univ N, Measure.dirac x := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [multinomialBaseMeasure_def, Measure.restrict_apply (MeasurableSet.singleton x),
    _root_.sum_apply]
  simp only [Measure.dirac_apply' _ (MeasurableSet.singleton x), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply]
  have hsum_ite : (∑ y ∈ Finset.piAntidiag Finset.univ N,
      if y = x then (1 : ℝ≥0∞) else 0) =
      if x ∈ Finset.piAntidiag Finset.univ N then 1 else 0 := by
    rw [Finset.sum_ite_eq']
  rw [hsum_ite]
  by_cases hx : ∑ j : Fin k, x j = N
  · have h_inter : ({x} ∩ {y : Fin k → ℕ | ∑ j : Fin k, y j = N}) = {x} := by
      ext y; simp [hx]
    have hx_mem : x ∈ Finset.piAntidiag Finset.univ N :=
      Finset.mem_piAntidiag.mpr ⟨hx, fun _ _ ↦ Finset.mem_univ _⟩
    rw [h_inter, Measure.count_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hx_mem h]
  · have h_inter : ({x} ∩ {y : Fin k → ℕ | ∑ j : Fin k, y j = N}) = ∅ := by
      ext y; simp [hx]
    have hx_nmem : x ∉ Finset.piAntidiag Finset.univ N :=
      fun h ↦ hx (Finset.mem_piAntidiag.mp h).1
    rw [h_inter, measure_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hx_nmem]

/-- Integration against `multinomialBaseMeasure k N` is finite summation over the antidiagonal. -/
theorem integral_multinomialBaseMeasure {k N : ℕ} (f : (Fin k → ℕ) → ℝ) :
    ∫ x, f x ∂multinomialBaseMeasure k N =
      ∑ x ∈ Finset.piAntidiag Finset.univ N, f x := by
  rw [multinomialBaseMeasure_eq_sum_dirac, integral_finsetSum_measure]
  · simp
  · exact fun x _ ↦ integrable_dirac eNorm_lt_top

/-- Exact partition function of the multinomial exponential family:
`partitionFn = (∑ j, Real.exp (η j)) ^ N`. -/
theorem partitionFn_multinomial (k N : ℕ) (η : Fin k → ℝ) :
    partitionFn (multinomialBaseMeasure k N) (multinomialCarrier N) multinomialSuffStat η =
      (∑ j : Fin k, Real.exp (η j)) ^ N := by
  rw [partitionFn_def, integral_multinomialBaseMeasure]
  calc ∑ x ∈ Finset.piAntidiag Finset.univ N,
        expFamilyIntegrand (multinomialCarrier N) multinomialSuffStat η x
      = ∑ x ∈ Finset.piAntidiag Finset.univ N,
          (Nat.multinomial Finset.univ x : ℝ) * ∏ j : Fin k, Real.exp (η j) ^ x j := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hsum : ∑ j : Fin k, x j = N := (Finset.mem_piAntidiag.mp hx).1
        rw [expFamilyIntegrand_apply, multinomialCarrier_eq_natMultinomial hsum]
        congr 1
        simp_rw [multinomialSuffStat_apply, Real.exp_sum, ← Real.exp_nat_mul]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        ring_nf
    _ = (∑ j : Fin k, Real.exp (η j)) ^ N := by
        symm
        simpa using Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun j : Fin k ↦ Real.exp (η j)) N

/-- For `0 < k`, the natural parameter domain of the multinomial exponential family is all of
`Fin k → ℝ`. -/
theorem naturalParamDomain_multinomial {k : ℕ} (hk : 0 < k) (N : ℕ) :
    naturalParamDomain (multinomialBaseMeasure k N) (multinomialCarrier N) multinomialSuffStat =
      Set.univ := by
  ext η
  simp only [mem_naturalParamDomain_iff, Set.mem_univ, iff_true]
  refine ⟨?_, ?_⟩
  · rw [multinomialBaseMeasure_eq_sum_dirac]
    exact integrable_finsetSum_measure.mpr fun _ _ ↦ integrable_dirac eNorm_lt_top
  · rw [partitionFn_multinomial]
    refine pow_pos ?_ N
    refine Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩

/-- Exact log-partition function of the multinomial exponential family:
`logPartition = N * Real.log (∑ j, Real.exp (η j))`. -/
theorem logPartition_multinomial (k N : ℕ) (η : Fin k → ℝ) :
    logPartition (multinomialBaseMeasure k N) (multinomialCarrier N) multinomialSuffStat η =
      (N : ℝ) * Real.log (∑ j : Fin k, Real.exp (η j)) := by
  rw [logPartition_apply, partitionFn_multinomial, Real.log_pow]

/-- On the natural parameter image `η j = Real.log (p.weights j)` of any positive probability
vector `p : StdSimplex NNReal (Fin k)`, the log-partition vanishes identically (`H(η(p)) = 0`). -/
theorem logPartition_multinomial_simplex_eq_zero {k : ℕ} (N : ℕ) (p : StdSimplex NNReal (Fin k))
    (hp : ∀ j : Fin k, 0 < p.weights j) :
    logPartition (multinomialBaseMeasure k N) (multinomialCarrier N) multinomialSuffStat
      (fun j ↦ Real.log (p.weights j : ℝ)) = 0 := by
  have hsum_nn : ∑ j : Fin k, p.weights j = 1 := by simp
  rw [logPartition_multinomial]
  have hexp_sum : (∑ j : Fin k, Real.exp (Real.log (p.weights j : ℝ))) = 1 := by
    calc ∑ j : Fin k, Real.exp (Real.log (p.weights j : ℝ))
        = ∑ j : Fin k, (p.weights j : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ Real.exp_log (NNReal.coe_pos.mpr (hp j))
      _ = 1 := by exact_mod_cast hsum_nn
  rw [hexp_sum, Real.log_one, mul_zero]

/-- Pointwise PDF equality between the exponential-family density at `η j = Real.log (p.weights j)`
and `multinomialWeightReal p.weights x` for `∑ j, x j = N`. -/
theorem expFamilyPDFReal_multinomial_log {k : ℕ} (N : ℕ) (p : StdSimplex NNReal (Fin k))
    (hp : ∀ j : Fin k, 0 < p.weights j) {x : Fin k → ℕ} (hx : ∑ j : Fin k, x j = N) :
    expFamilyPDFReal (multinomialBaseMeasure k N) (multinomialCarrier N) multinomialSuffStat
      (fun j ↦ Real.log (p.weights j : ℝ)) x =
      multinomialWeightReal p.weights x := by
  rw [expFamilyPDFReal_apply, logPartition_multinomial_simplex_eq_zero N p hp, sub_zero,
    multinomialCarrier_eq_natMultinomial hx, multinomialWeightReal_def]
  congr 1
  simp_rw [multinomialSuffStat_apply, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (NNReal.coe_pos.mpr (hp j))]

/-- Bridge theorem identifying `TauCeti.Probability.multinomialMeasure N p` with `expFamilyMeasure`
at the canonical natural parameter `η j = Real.log (p.weights j)` for every strictly positive
simplex vector `p`. -/
theorem multinomialMeasure_eq_expFamilyMeasure {k : ℕ} (N : ℕ) (p : StdSimplex NNReal (Fin k))
    (hp : ∀ j : Fin k, 0 < p.weights j) :
    multinomialMeasure N p =
      expFamilyMeasure (multinomialBaseMeasure k N) (multinomialCarrier N) multinomialSuffStat
        (fun j ↦ Real.log (p.weights j : ℝ)) := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [expFamilyMeasure_def, withDensity_apply _ (MeasurableSet.singleton x),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    multinomialBaseMeasure_eq_sum_dirac, _root_.sum_apply, multinomialMeasure_singleton]
  simp only [Measure.dirac_apply' _ (MeasurableSet.singleton x), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply]
  have hsum_ite : (∑ y ∈ Finset.piAntidiag Finset.univ N,
      if y = x then (1 : ℝ≥0∞) else 0) =
      if x ∈ Finset.piAntidiag Finset.univ N then 1 else 0 := by
    rw [Finset.sum_ite_eq']
  rw [hsum_ite]
  by_cases hx : ∑ j : Fin k, x j = N
  · have hx_mem : x ∈ Finset.piAntidiag Finset.univ N :=
      Finset.mem_piAntidiag.mpr ⟨hx, fun _ _ ↦ Finset.mem_univ _⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hx_mem h,
      one_smul, ← multinomialBaseMeasure_eq_sum_dirac,
      expFamilyPDFReal_multinomial_log N p hp hx, ← multinomialWeight_toReal,
      ENNReal.ofReal_toReal (multinomialWeight_ne_top _ _)]
  · have hx_nmem : x ∉ Finset.piAntidiag Finset.univ N :=
      fun h ↦ hx (Finset.mem_piAntidiag.mp h).1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx_nmem, zero_smul]

/-- Closed-form mean parameter of the multinomial exponential family for `0 < k`:
`expFamilyMeanParam ... η j = N * Real.exp (η j) / ∑ m, Real.exp (η m)`. -/
theorem expFamilyMeanParam_multinomial {k : ℕ} (hk : 0 < k) (N : ℕ) (η : Fin k → ℝ)
    (j : Fin k) :
    expFamilyMeanParam (multinomialBaseMeasure k N) (multinomialCarrier N)
      multinomialSuffStat η j =
      (N : ℝ) * Real.exp (η j) / ∑ m : Fin k, Real.exp (η m) := by
  have hlog : HasDerivAt
      (fun t ↦ logPartition (multinomialBaseMeasure k N) (multinomialCarrier N)
        multinomialSuffStat (Function.update η j t))
      (expFamilyMeanParam (multinomialBaseMeasure k N) (multinomialCarrier N)
        multinomialSuffStat η j) (η j) :=
    partialDeriv_logPartition_eq_meanParam (measurable_of_countable _)
      (multinomialCarrier_nonneg N) (measurable_of_countable _) isOpen_univ
      (naturalParamDomain_multinomial hk N).ge (Set.mem_univ η) j
  have hsum_pos : 0 < ∑ m : Fin k, Real.exp (η m) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hS : HasDerivAt (fun t ↦ ∑ m : Fin k, Real.exp (Function.update η j t m))
      (Real.exp (η j)) (η j) := by
    have h_fn : (fun t ↦ ∑ m : Fin k, Real.exp (Function.update η j t m)) =
        fun t ↦ (∑ m ∈ Finset.univ.erase j, Real.exp (η m)) + Real.exp t := by
      ext t
      rw [← Finset.add_sum_erase Finset.univ (fun m ↦ Real.exp (Function.update η j t m))
        (Finset.mem_univ j), Function.update_self, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
    rw [h_fn]
    exact (Real.hasDerivAt_exp (η j)).const_add _
  have h_eq : (fun t ↦ logPartition (multinomialBaseMeasure k N) (multinomialCarrier N)
        multinomialSuffStat (Function.update η j t)) =
      fun t ↦ (N : ℝ) * Real.log (∑ m : Fin k, Real.exp (Function.update η j t m)) := by
    ext t
    exact logPartition_multinomial k N (Function.update η j t)
  have hlog2 : HasDerivAt
      (fun t ↦ (N : ℝ) * Real.log (∑ m : Fin k, Real.exp (Function.update η j t m)))
      ((N : ℝ) * (Real.exp (η j) / ∑ m : Fin k, Real.exp (η m))) (η j) := by
    have hsum_eq : (∑ m : Fin k, Real.exp (Function.update η j (η j) m)) =
        ∑ m : Fin k, Real.exp (η m) := by simp
    exact ((hS.log (by rw [hsum_eq]; exact hsum_pos.ne')).const_mul (N : ℝ)).congr_deriv (by
      rw [hsum_eq, div_eq_mul_inv])
  rw [← h_eq] at hlog2
  exact (hlog.unique hlog2).trans (by ring)

/-- Non-minimality of the overparameterized `k`-parameter multinomial exponential family for
`0 < k` on any nonempty parameter domain `Ω`, caused by the linear constraint
`∑ j, 1 * T x j = N` almost everywhere. -/
theorem multinomial_not_minimal {k : ℕ} (hk : 0 < k) (N : ℕ) {Ω : Set (Fin k → ℝ)}
    (hΩ : Ω.Nonempty) :
    ¬ IsMinimalExpFamily (multinomialBaseMeasure k N) (multinomialCarrier N)
      multinomialSuffStat Ω := by
  intro hmin
  obtain ⟨η, hη⟩ := hΩ
  have hae_base : ∀ᵐ x ∂multinomialBaseMeasure k N, ∑ j : Fin k, x j = N :=
    ae_restrict_mem (measurableSet_eq_fun (measurable_of_countable _) measurable_const)
  have hae_exp : ∀ᵐ x ∂expFamilyMeasure (multinomialBaseMeasure k N) (multinomialCarrier N)
      multinomialSuffStat η, ∑ j : Fin k, (1 : ℝ) * multinomialSuffStat x j = (N : ℝ) := by
    filter_upwards [withDensity_absolutelyContinuous _ _ hae_base] with x hx
    simp only [one_mul, multinomialSuffStat_apply]
    exact_mod_cast hx
  have h0 : (fun _ : Fin k ↦ (1 : ℝ)) = 0 := hmin η hη (fun _ ↦ 1) ⟨(N : ℝ), hae_exp⟩
  have h0' := congrFun h0 ⟨0, hk⟩
  norm_num at h0'

/-- The multinomial covariance matrix `K_{T,T}(η)` annihilates the all-ones vector:
`∑ j, expFamilyCovMatrix ... η i j = 0`. -/
theorem multinomial_cov_mulVec_ones {k : ℕ} (hk : 0 < k) (N : ℕ) (η : Fin k → ℝ) (i : Fin k) :
    ∑ j : Fin k, expFamilyCovMatrix (multinomialBaseMeasure k N) (multinomialCarrier N)
      multinomialSuffStat η i j = 0 := by
  have hη : η ∈ naturalParamDomain (multinomialBaseMeasure k N) (multinomialCarrier N)
      multinomialSuffStat := (naturalParamDomain_multinomial hk N).symm ▸ Set.mem_univ η
  have hprob := isProbabilityMeasure_expFamilyMeasure (multinomialCarrier_nonneg N) hη
  have hae_base : ∀ᵐ x ∂multinomialBaseMeasure k N, ∑ j : Fin k, x j = N :=
    ae_restrict_mem (measurableSet_eq_fun (measurable_of_countable _) measurable_const)
  have hae_sum : ∀ᵐ x ∂expFamilyMeasure (multinomialBaseMeasure k N) (multinomialCarrier N)
      multinomialSuffStat η, ∑ j : Fin k, multinomialSuffStat x j = (N : ℝ) := by
    filter_upwards [withDensity_absolutelyContinuous _ _ hae_base] with x hx
    simp only [multinomialSuffStat_apply]
    exact_mod_cast hx
  have h_mean_sum : ∑ j : Fin k, expFamilyMeanParam (multinomialBaseMeasure k N)
      (multinomialCarrier N) multinomialSuffStat η j = (N : ℝ) := by
    have hsum_pos : 0 < ∑ m : Fin k, Real.exp (η m) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    simp_rw [expFamilyMeanParam_multinomial hk N η, ← Finset.sum_div, ← Finset.mul_sum]
    rw [mul_div_cancel_right₀ _ hsum_pos.ne']
  have hint_j : ∀ j : Fin k, Integrable
      (fun x ↦ (multinomialSuffStat x i - expFamilyMeanParam (multinomialBaseMeasure k N)
        (multinomialCarrier N) multinomialSuffStat η i) *
        (multinomialSuffStat x j - expFamilyMeanParam (multinomialBaseMeasure k N)
        (multinomialCarrier N) multinomialSuffStat η j))
      (expFamilyMeasure (multinomialBaseMeasure k N) (multinomialCarrier N)
        multinomialSuffStat η) := by
    intro j
    rw [integrable_expFamilyMeasure_iff (measurable_of_countable _)
      (multinomialCarrier_nonneg N) (measurable_of_countable _) η,
      multinomialBaseMeasure_eq_sum_dirac]
    exact integrable_finsetSum_measure.mpr fun _ _ ↦ integrable_dirac eNorm_lt_top
  simp_rw [expFamilyCovMatrix_apply]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae_sum] with x hx
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hx, h_mean_sum, sub_self, mul_zero]
  rfl

/-- Quadratic-form annihilation `1ᵀ K_{T,T}(η) 1 = 0` for the multinomial exponential family. -/
theorem multinomial_cov_const_eq_zero {k : ℕ} (hk : 0 < k) (N : ℕ) (η : Fin k → ℝ) :
    ∑ i : Fin k, ∑ j : Fin k, (1 : ℝ) * expFamilyCovMatrix (multinomialBaseMeasure k N)
      (multinomialCarrier N) multinomialSuffStat η i j * 1 = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [one_mul, mul_one]
  exact multinomial_cov_mulVec_ones hk N η i

/-- Shift invariance of the multinomial weighted log-likelihood: shifting `η ↦ η + fun _ ↦ c`
leaves `weightedExpFamilyLogLik` unchanged whenever all observations in `s` sum to `N`. -/
theorem multinomial_weightedLogLik_shift_invariant {ι : Type*} {k : ℕ} (hk : 0 < k) (N : ℕ)
    (w : ι → ℝ) (x : ι → Fin k → ℕ) {s : Finset ι}
    (hx : ∀ i ∈ s, ∑ j : Fin k, x i j = N) (η : Fin k → ℝ) (c : ℝ) :
    weightedExpFamilyLogLik (multinomialBaseMeasure k N) (multinomialCarrier N)
      multinomialSuffStat w x s (η + fun _ ↦ c) =
      weightedExpFamilyLogLik (multinomialBaseMeasure k N) (multinomialCarrier N)
        multinomialSuffStat w x s η := by
  have hsum_pos : 0 < ∑ j : Fin k, Real.exp (η j) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hA : logPartition (multinomialBaseMeasure k N) (multinomialCarrier N)
      multinomialSuffStat (η + fun _ ↦ c) =
      (N : ℝ) * c + logPartition (multinomialBaseMeasure k N) (multinomialCarrier N)
        multinomialSuffStat η := by
    rw [logPartition_multinomial, logPartition_multinomial]
    have hexp : (∑ j : Fin k, Real.exp (η j + c)) =
        Real.exp c * ∑ j : Fin k, Real.exp (η j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.exp_add, mul_comm]
    simp only [Pi.add_apply, hexp, Real.log_mul (Real.exp_pos c).ne' hsum_pos.ne', Real.log_exp]
    ring
  rw [weightedExpFamilyLogLik_apply, weightedExpFamilyLogLik_apply]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  have hsum_i : (∑ j : Fin k, (η j + c) * multinomialSuffStat (x i) j) =
      (∑ j : Fin k, η j * multinomialSuffStat (x i) j) + (N : ℝ) * c := by
    simp_rw [add_mul, Finset.sum_add_distrib, multinomialSuffStat_apply]
    congr 1
    rw [← Finset.mul_sum, mul_comm, ← Nat.cast_sum, hx i hi]
  dsimp only [Pi.add_apply]
  rw [hsum_i, hA]
  ring

/-- Non-uniqueness of maximizers in the overparameterized multinomial model: any global maximizer
`η₀` produces an entire affine line `η₀ + fun _ ↦ c` of distinct maximizers when `0 < k`. -/
theorem multinomial_isMaxOn_shift_invariant {ι : Type*} {k : ℕ} (hk : 0 < k) (N : ℕ)
    (w : ι → ℝ) (x : ι → Fin k → ℕ) {s : Finset ι}
    (hx : ∀ i ∈ s, ∑ j : Fin k, x i j = N) {η₀ : Fin k → ℝ}
    (hmax : IsMaxOn (weightedExpFamilyLogLik (multinomialBaseMeasure k N) (multinomialCarrier N)
      multinomialSuffStat w x s) Set.univ η₀) (c : ℝ) :
    IsMaxOn (weightedExpFamilyLogLik (multinomialBaseMeasure k N) (multinomialCarrier N)
      multinomialSuffStat w x s) Set.univ (η₀ + fun _ ↦ c) := by
  intro η _
  rw [multinomial_weightedLogLik_shift_invariant hk N w x hx η₀ c]
  exact hmax (Set.mem_univ η)

/-- Uniform probability simplex on `Fin 3` (`p_j = 1 / 3`). -/
noncomputable def uniformSimplex3 : StdSimplex NNReal (Fin 3) where
  weights := Finsupp.onFinset Finset.univ (fun _ ↦ (1 / 3 : NNReal))
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.onFinset_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num

/-- Definitional bridge for `uniformSimplex3`. -/
theorem uniformSimplex3_def :
    uniformSimplex3 =
      ⟨Finsupp.onFinset Finset.univ (fun _ ↦ (1 / 3 : NNReal))
        (fun _ _ ↦ Finset.mem_univ _), zero_le,
        by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          simp only [Finsupp.onFinset_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          norm_num⟩ :=
  by rfl

/-- Pointwise evaluation formula for `uniformSimplex3.weights`. -/
@[simp, grind =]
theorem uniformSimplex3_weights_apply (j : Fin 3) :
    uniformSimplex3.weights j = (1 / 3 : NNReal) := by
  rw [uniformSimplex3_def]
  simp

/-- Concrete `Fin 3`, `N = 2` witness identifying `multinomialMeasure 2 uniformSimplex3` with the
corresponding `expFamilyMeasure`. -/
theorem multinomialMeasure_uniform3_eq :
    multinomialMeasure 2 uniformSimplex3 =
      expFamilyMeasure (multinomialBaseMeasure 3 2) (multinomialCarrier 2) multinomialSuffStat
        (fun _ ↦ Real.log (1 / 3 : ℝ)) := by
  have hp : ∀ j : Fin 3, 0 < uniformSimplex3.weights j := fun _ ↦ by norm_num
  simpa using multinomialMeasure_eq_expFamilyMeasure 2 uniformSimplex3 hp

/-- Concrete `Fin 3`, `N = 2` non-minimality witness for the multinomial exponential family. -/
theorem multinomial_uniform3_not_minimal :
    ¬ IsMinimalExpFamily (multinomialBaseMeasure 3 2) (multinomialCarrier 2)
      multinomialSuffStat Set.univ :=
  multinomial_not_minimal (by decide) 2 (Set.univ_nonempty)

/-- Concrete `Fin 3`, `N = 2` witness that `expFamilyCovMatrix` annihilates the constant vector
`1` in the uniform simplex model. -/
theorem multinomial_uniform3_cov_mulVec_ones (i : Fin 3) :
    ∑ j : Fin 3, expFamilyCovMatrix (multinomialBaseMeasure 3 2) (multinomialCarrier 2)
      multinomialSuffStat (fun _ ↦ Real.log (1 / 3 : ℝ)) i j = 0 :=
  multinomial_cov_mulVec_ones (by decide) 2 _ i

/-- Concrete `Fin 3`, `N = 2` quadratic-form witness `1ᵀ K_{T,T} 1 = 0` in the uniform simplex
model. -/
theorem multinomial_uniform3_cov_const_eq_zero :
    ∑ i : Fin 3, ∑ j : Fin 3, (1 : ℝ) * expFamilyCovMatrix (multinomialBaseMeasure 3 2)
      (multinomialCarrier 2) multinomialSuffStat (fun _ ↦ Real.log (1 / 3 : ℝ)) i j * 1 = 0 :=
  multinomial_cov_const_eq_zero (by decide) 2 _

end MultinomialNonIdentifiability

end Papers.arxiv_2405_00964
