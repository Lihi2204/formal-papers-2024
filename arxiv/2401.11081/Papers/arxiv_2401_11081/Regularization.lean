module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Lin Chen, Vahab Mirrokni,
   Ashwinkumar Badanidiyuru, Gang Fu, "Learning from Aggregate responses: Instance Level versus
   Bag Level Loss Functions", arXiv:2401.11081 (v1), https://arxiv.org/abs/2401.11081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11081.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Regularization Identities, Normal Equations, and Finite-Sample Bias-Variance

This module proves the instance-versus-bag regularization identities (Lemmas 2.1 and 2.2), the
bagging-matrix and weighted least-squares normal-equation characterizations, and the finite-sample
conditional risk, squared-bias, and variance formulas from `arXiv:2401.11081v1`:

1. **Pairwise variance and quadratic regularization (`Lemma 2.1`, `\label{lem:regularization}`)**:
   `sum_sq_sub_mean_eq_pairwise`, `withinBagPenalty_eq_mean_sq_dev`,
   `instanceLevelLoss_sqLoss_eq_add_withinBagPenalty`, `interpolatingLoss_sqLoss_eq_convex_comb`,
   endpoint and unit-bag specializations, and `half_interpolatingLoss_linearPredictor_eq`.
2. **Smooth second-order upper bound and convex Jensen lower bound (`Lemma 2.2`,
   `\label{lem:reg-gen}`)**:
   `instanceLevelLoss_le_bagLevelLoss_add_half_mul_withinBagPenalty`,
   `instanceLevelLoss_le_bagLevelLoss_add_mul_withinBagPenalty`, and
   `bagLevelLoss_le_instanceLevelLoss_of_convex`.
3. **Bagging projection matrices, closed-form minimizer, and finite-sample risk decomposition**:
   orthogonality and idempotence of `baggingMatrix`, quadratic loss matrix norms
   `bagLevelLoss_linear_eq_norm_sq` and `instanceLevelLoss_linear_eq_norm_sq`, global optimality of
   `interpolatingEstimator` (`isMinOn_interpolatingLoss_linear_iff`), Gaussian test-point risk
   identity `conditionalRisk_eq_testGaussian_expectation`, bias-variance decomposition
   `conditionalRisk_eq_add_bias_var`, and finite-sample bias and Frobenius-norm variance formulas
   `conditionalBias_interpolatingEstimator_eq`, `conditionalBias_interpolatingEstimator_eq_lambda`,
   `conditionalBias_eq_zero_of_rho_zero_or_bagSize_one`, and
   `conditionalVar_linear_map_eq_frobenius`.

## Source correspondence

* `ICLR.tex` (`arXiv:2401.11081v1`):
  Lemma 2.1 (`\label{lem:regularization}`, lines 159–177, 379–413),
  Lemma 2.2 (`\label{lem:reg-gen}`, lines 182–188, 414–442),
  Equations (`\label{eq:risk}`, `\label{eq:lint_LR}`, lines 198–215).
* `main_thm_proof.tex`: lines 4–63 and 80.
-/

public section

namespace Papers.arxiv_2401_11081

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Interval Matrix ENNReal

/-! ### Pairwise variance identity and Lemma 2.1 -/

section PairwiseVarianceAndQuadraticLoss

/-- Pairwise squared-difference identity (`\label{eq:pairwise}`, `ICLR.tex:399-401`): for a
nonempty finite set $s$, the sum of squared deviations from the empirical mean equals $(2|s|)^{-1}$
times the double sum of ordered pairwise squared differences. -/
theorem sum_sq_sub_mean_eq_pairwise {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ) :
    ∑ i ∈ s, (g i - (s.card : ℝ)⁻¹ * ∑ j ∈ s, g j) ^ 2 =
      (2 * (s.card : ℝ))⁻¹ * ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  set S : ℝ := ∑ j ∈ s, g j
  set Q : ℝ := ∑ i ∈ s, g i ^ 2
  have hlhs :
      ∑ i ∈ s, (g i - (s.card : ℝ)⁻¹ * S) ^ 2 = Q - (s.card : ℝ)⁻¹ * S ^ 2 := by
    have h1 :
        ∑ i ∈ s, (g i - (s.card : ℝ)⁻¹ * S) ^ 2 =
          (∑ i ∈ s, g i ^ 2) - 2 * ((s.card : ℝ)⁻¹ * S) * (∑ i ∈ s, g i) +
            ∑ _i ∈ s, ((s.card : ℝ)⁻¹ * S) ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 2
      have hmul :
          ∀ i : ι, 2 * g i * ((s.card : ℝ)⁻¹ * S) = 2 * ((s.card : ℝ)⁻¹ * S) * g i := fun _ ↦ by
        ring
      simp_rw [hmul, ← Finset.mul_sum]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    change Q - 2 * ((s.card : ℝ)⁻¹ * S) * S + (s.card : ℝ) * ((s.card : ℝ)⁻¹ * S) ^ 2 =
      Q - (s.card : ℝ)⁻¹ * S ^ 2
    field_simp [hc]
    ring
  have hrhs :
      ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 = 2 * (s.card : ℝ) * Q - 2 * S ^ 2 := by
    have hinner :
        ∀ i : ι, ∑ j ∈ s, (g i - g j) ^ 2 = (s.card : ℝ) * g i ^ 2 - (2 * S) * g i + Q := by
      intro i
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
      change (s.card : ℝ) * g i ^ 2 - 2 * g i * S + Q =
        (s.card : ℝ) * g i ^ 2 - (2 * S) * g i + Q
      ring
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    change (s.card : ℝ) * Q - (2 * S) * S + (s.card : ℝ) * Q = 2 * (s.card : ℝ) * Q - 2 * S ^ 2
    ring
  rw [hlhs, hrhs]
  field_simp [hc]

/-- Representation of `withinBagPenalty` as normalized mean squared deviation from within-bag
prediction averages (`ICLR.tex:394-397`). -/
theorem withinBagPenalty_eq_mean_sq_dev {Θ X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ)
    (hm : 0 < m) (hk : 0 < k) (hcard : ∀ a : Fin m, (B a).card = k) :
    withinBagPenalty B k f x θ =
      ((m : ℝ) * (k : ℝ))⁻¹ *
        ∑ a : Fin m, ∑ i ∈ B a, (f θ (x i) - bagMean B k (fun j ↦ f θ (x j)) a) ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hbag : ∀ a : Fin m,
      ∑ i ∈ B a, (f θ (x i) - bagMean B k (fun j ↦ f θ (x j)) a) ^ 2 =
        (2 * (k : ℝ))⁻¹ * ∑ i ∈ B a, ∑ j ∈ B a, (f θ (x i) - f θ (x j)) ^ 2 := by
    intro a
    have hne : (B a).Nonempty := Finset.card_pos.mp (by rw [hcard a]; exact hk)
    simpa [bagMean_apply, hcard a] using sum_sq_sub_mean_eq_pairwise (B a) hne (fun j ↦ f θ (x j))
  rw [withinBagPenalty_apply]
  simp_rw [hbag, ← Finset.mul_sum]
  apply mul_left_cancel₀ (by positivity : (2 : ℝ) * (m : ℝ) * (k : ℝ) ^ 2 ≠ 0)
  field_simp [hm0, hk0]

/-- Nonnegativity of the within-bag prediction variation penalty $\mathcal{R}(\theta) \ge 0$. -/
theorem withinBagPenalty_nonneg {Θ X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ) :
    0 ≤ withinBagPenalty B k f x θ := by
  rw [withinBagPenalty_apply]
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_sub_mean_eq_zero {ι : Type*} {s : Finset ι} {k : ℕ}
    (hk : 0 < k) (hs : s.card = k) (g : ι → ℝ) :
    ∑ i ∈ s, (g i - (k : ℝ)⁻¹ * ∑ j ∈ s, g j) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, hs, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hk0, one_mul, sub_self]

private lemma sum_sub_bagMean_eq_zero {m n : ℕ} (B : Fin m → Finset (Fin n)) {k : ℕ}
    (hk : 0 < k) {a : Fin m} (ha : (B a).card = k) (v : Fin n → ℝ) :
    ∑ i ∈ B a, (v i - bagMean B k v a) = 0 := by
  rw [bagMean_apply]
  exact sum_sub_mean_eq_zero hk ha v

/-- **Lemma 2.1** (`\label{lem:regularization}`, `ICLR.tex:159-168, 379-413`): for quadratic loss
`sqLoss`, the instance-level empirical loss decomposes as the bag-level empirical loss plus the
within-bag prediction variation penalty `withinBagPenalty`. -/
theorem instanceLevelLoss_sqLoss_eq_add_withinBagPenalty {Θ X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X)
    (θ : Θ) (hm : 0 < m) (hk : 0 < k) (hcard : ∀ a : Fin m, (B a).card = k) :
    instanceLevelLoss B k sqLoss y f x θ =
      bagLevelLoss B k sqLoss y f x θ + withinBagPenalty B k f x θ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [withinBagPenalty_eq_mean_sq_dev B k f x θ hm hk hcard, instanceLevelLoss_apply,
    bagLevelLoss_apply]
  have hbag : ∀ a : Fin m,
      ∑ i ∈ B a, sqLoss (bagMean B k y a) (f θ (x i)) =
        (k : ℝ) * sqLoss (bagMean B k y a) (bagMean B k (fun j ↦ f θ (x j)) a) +
          ∑ i ∈ B a, (f θ (x i) - bagMean B k (fun j ↦ f θ (x j)) a) ^ 2 := by
    intro a
    set ya := bagMean B k y a
    set fa := bagMean B k (fun j ↦ f θ (x j)) a
    have hsplit : ∀ i : Fin n,
        sqLoss ya (f θ (x i)) =
          (ya - fa) ^ 2 + (f θ (x i) - fa) ^ 2 - 2 * (ya - fa) * (f θ (x i) - fa) := by
      intro i
      simp only [sqLoss_apply]
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      hcard a, nsmul_eq_mul, ← Finset.mul_sum]
    have hzero : ∑ i ∈ B a, (f θ (x i) - fa) = 0 :=
      sum_sub_bagMean_eq_zero B hk (hcard a) (fun j ↦ f θ (x j))
    rw [hzero, mul_zero, sub_zero, sqLoss_apply]
  simp_rw [hbag, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp [hm0, hk0]

/-- Convex-combination form of the quadratic interpolating loss (`\label{eq:lint_LR}`,
`ICLR.tex:209-210`): $\mathcal{L}_{\mathrm{int}}(\theta) =
(1 - \rho)\mathcal{L}_{\mathrm{bag}}(\theta) + \rho \mathcal{L}_{\mathrm{ins}}(\theta)$. -/
theorem interpolatingLoss_sqLoss_eq_convex_comb {Θ X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X)
    (ρ : ℝ) (θ : Θ) (hm : 0 < m) (hk : 0 < k) (hcard : ∀ a : Fin m, (B a).card = k) :
    interpolatingLoss B k sqLoss y f x ρ θ =
      (1 - ρ) * bagLevelLoss B k sqLoss y f x θ +
        ρ * instanceLevelLoss B k sqLoss y f x θ := by
  rw [interpolatingLoss_apply,
    instanceLevelLoss_sqLoss_eq_add_withinBagPenalty B k y f x θ hm hk hcard]
  ring

/-- At regularization parameter $\rho = 0$, the interpolating loss coincides with the bag-level
loss. -/
@[simp]
theorem interpolatingLoss_zero_eq_bagLevelLoss {Θ X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (ell : ℝ → ℝ → ℝ) (y : Fin n → ℝ)
    (f : Θ → X → ℝ) (x : Fin n → X) :
    interpolatingLoss B k ell y f x 0 = bagLevelLoss B k ell y f x := by
  ext θ
  simp

/-- Applied form of `interpolatingLoss_zero_eq_bagLevelLoss` at a parameter $\theta$. -/
theorem interpolatingLoss_zero_apply {Θ X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (ell : ℝ → ℝ → ℝ) (y : Fin n → ℝ)
    (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ) :
    interpolatingLoss B k ell y f x 0 θ = bagLevelLoss B k ell y f x θ := by
  simp

/-- At regularization parameter $\rho = 1$, the quadratic interpolating loss coincides with the
instance-level loss. -/
theorem interpolatingLoss_sqLoss_one_eq_instanceLevelLoss {Θ X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X)
    (θ : Θ) (hm : 0 < m) (hk : 0 < k) (hcard : ∀ a : Fin m, (B a).card = k) :
    interpolatingLoss B k sqLoss y f x 1 θ = instanceLevelLoss B k sqLoss y f x θ := by
  rw [interpolatingLoss_sqLoss_eq_convex_comb B k y f x 1 θ hm hk hcard]
  ring

/-- For bags of size $k = 1$, the within-bag prediction variation penalty vanishes identically. -/
theorem withinBagPenalty_bagSize_one {Θ X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ)
    (hk : k = 1) (hcard : ∀ a : Fin m, (B a).card = 1) :
    withinBagPenalty B k f x θ = 0 := by
  subst hk
  rw [withinBagPenalty_apply]
  suffices hsum :
      (∑ a : Fin m, ∑ i ∈ B a, ∑ j ∈ B a, (f θ (x i) - f θ (x j)) ^ 2) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hcard a)
  simp [hi₀]

/-- For bags of size $1$, the instance-level loss equals the bag-level loss for any scalar loss
$\ell$. -/
theorem instanceLevelLoss_bagSize_one_eq_bagLevelLoss {Θ X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (ell : ℝ → ℝ → ℝ) (y : Fin n → ℝ)
    (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ)
    (hm : 0 < m) (hcard : ∀ a : Fin m, (B a).card = 1) :
    instanceLevelLoss B 1 ell y f x θ = bagLevelLoss B 1 ell y f x θ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [instanceLevelLoss_apply, bagLevelLoss_apply]
  apply mul_left_cancel₀ hm0
  have hbag : ∀ a : Fin m,
      ∑ i ∈ B a, ell (bagMean B 1 y a) (f θ (x i)) =
        ell (bagMean B 1 y a) (bagMean B 1 (fun j ↦ f θ (x j)) a) := by
    intro a
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hcard a)
    simp [hi₀]
  simp_rw [hbag]
  field_simp [hm0]
  simp

/-- Inner product with `bagFeatureMean` equals the bag average of `linearPredictor` over
`featureRow X`. -/
theorem inner_bagFeatureMean_eq_bagMean {m n d : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (X : Matrix (Fin n) (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (a : Fin m) :
    ⟪bagFeatureMean B k X a, θ⟫_ℝ =
      bagMean B k (fun i ↦ linearPredictor θ (featureRow X i)) a := by
  simp [bagFeatureMean_apply, bagMean_apply, real_inner_smul_left, sum_inner]

/-- Explicit double-sum expansion of half the linear quadratic interpolating loss
(`\label{eq:lint_LR}`, `ICLR.tex:211-212`). -/
theorem half_interpolatingLoss_linearPredictor_eq {m n d : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hm : 0 < m) (hk : 0 < k) (hcard : ∀ a : Fin m, (B a).card = k) :
    (1 / 2 : ℝ) * interpolatingLoss B k sqLoss y linearPredictor (featureRow X) ρ θ =
      ((2 : ℝ) * (m : ℝ) * (k : ℝ))⁻¹ *
        ∑ a : Fin m, ∑ i ∈ B a,
          ((1 - ρ) * (bagMean B k y a - ⟪bagFeatureMean B k X a, θ⟫_ℝ) ^ 2 +
            ρ * (bagMean B k y a - ⟪featureRow X i, θ⟫_ℝ) ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [interpolatingLoss_sqLoss_eq_convex_comb B k y linearPredictor (featureRow X) ρ θ hm hk hcard,
    bagLevelLoss_apply, instanceLevelLoss_apply]
  have hbag : ∀ a : Fin m,
      sqLoss (bagMean B k y a) (bagMean B k (fun i ↦ linearPredictor θ (featureRow X i)) a) =
        (k : ℝ)⁻¹ *
          ∑ _i ∈ B a, (bagMean B k y a - ⟪bagFeatureMean B k X a, θ⟫_ℝ) ^ 2 := by
    intro a
    rw [Finset.sum_const, hcard a, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk0, one_mul,
      inner_bagFeatureMean_eq_bagMean, sqLoss_apply]
  simp_rw [hbag, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [sqLoss_apply, linearPredictor_apply, ← Finset.mul_sum]
  field_simp [hm0, hk0]

end PairwiseVarianceAndQuadraticLoss

/-! ### Lemma 2.2: general smooth and convex scalar losses -/

section GeneralSmoothAndConvexLosses

private lemma quadratic_upper_bound_of_iteratedDeriv_two_le {g : ℝ → ℝ} {C : ℝ}
    (hg : ContDiff ℝ 2 g) (hC : ∀ b : ℝ, |iteratedDeriv 2 g b| ≤ C) (x₀ x : ℝ) :
    g x ≤ g x₀ + deriv g x₀ * (x - x₀) + (C / 2) * (x - x₀) ^ 2 := by
  rcases eq_or_ne x₀ x with rfl | hx
  · simp
  · have hu : UniqueDiffOn ℝ (uIcc x₀ x) := uniqueDiffOn_uIcc hx
    have hcont : ContDiffOn ℝ ((1 : ℕ) + 1) g (uIcc x₀ x) := hg.contDiffOn
    obtain ⟨ξ, _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx hcont
    have hd1 : iteratedDerivWithin 1 g (uIcc x₀ x) x₀ = deriv g x₀ := by
      rw [iteratedDerivWithin_one]
      exact (hg.differentiable (by norm_num) x₀).derivWithin (hu x₀ left_mem_uIcc)
    have htaylor : taylorWithinEval g 1 (uIcc x₀ x) x₀ x = g x₀ + deriv g x₀ * (x - x₀) := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, hd1]
      simp [Nat.factorial, smul_eq_mul]
      ring
    have hbound_rem :
        iteratedDeriv 2 g ξ * (x - x₀) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤
          (C / 2) * (x - x₀) ^ 2 := by
      have hle : iteratedDeriv 2 g ξ ≤ C := (le_abs_self _).trans (hC ξ)
      have hsq : 0 ≤ (x - x₀) ^ 2 := sq_nonneg (x - x₀)
      have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [hfac, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) hsq
    have hrem' :
        g x = g x₀ + deriv g x₀ * (x - x₀) +
          iteratedDeriv 2 g ξ * (x - x₀) ^ 2 / ((2 : ℕ).factorial : ℝ) := by
      linarith [hrem, htaylor]
    linarith

/-- Sharp second-order Taylor bound in **Lemma 2.2** (`\label{lem:reg-gen}`, `ICLR.tex:415-433`):
when $b \mapsto \ell(a, b)$ is $C^2$ with $|\partial_b^2 \ell(a, b)| \le C$, the instance-level
loss exceeds the bag-level loss by at most $(C / 2) \mathcal{R}(\theta)$. -/
theorem instanceLevelLoss_le_bagLevelLoss_add_half_mul_withinBagPenalty {Θ X : Type*}
    {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ell : ℝ → ℝ → ℝ) (C : ℝ)
    (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ)
    (hm : 0 < m) (hk : 0 < k) (hcard : ∀ a : Fin m, (B a).card = k)
    (hDiff : ∀ a : ℝ, ContDiff ℝ 2 (ell a))
    (hBound : ∀ a b : ℝ, |iteratedDeriv 2 (ell a) b| ≤ C) :
    instanceLevelLoss B k ell y f x θ ≤
      bagLevelLoss B k ell y f x θ + (C / 2) * withinBagPenalty B k f x θ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [withinBagPenalty_eq_mean_sq_dev B k f x θ hm hk hcard, instanceLevelLoss_apply,
    bagLevelLoss_apply]
  have hbag : ∀ a : Fin m,
      ∑ i ∈ B a, ell (bagMean B k y a) (f θ (x i)) ≤
        (k : ℝ) * ell (bagMean B k y a) (bagMean B k (fun j ↦ f θ (x j)) a) +
          (C / 2) * ∑ i ∈ B a, (f θ (x i) - bagMean B k (fun j ↦ f θ (x j)) a) ^ 2 := by
    intro a
    set ya := bagMean B k y a
    set fa := bagMean B k (fun j ↦ f θ (x j)) a
    have hpt : ∀ i ∈ B a,
        ell ya (f θ (x i)) ≤
          ell ya fa + deriv (ell ya) fa * (f θ (x i) - fa) +
            (C / 2) * (f θ (x i) - fa) ^ 2 := fun i _ ↦
      quadratic_upper_bound_of_iteratedDeriv_two_le (hDiff ya) (hBound ya) fa (f θ (x i))
    calc
      ∑ i ∈ B a, ell ya (f θ (x i))
          ≤ ∑ i ∈ B a,
              (ell ya fa + deriv (ell ya) fa * (f θ (x i) - fa) +
                (C / 2) * (f θ (x i) - fa) ^ 2) := Finset.sum_le_sum hpt
      _ = (k : ℝ) * ell ya fa + deriv (ell ya) fa * (∑ i ∈ B a, (f θ (x i) - fa)) +
            (C / 2) * ∑ i ∈ B a, (f θ (x i) - fa) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, hcard a, nsmul_eq_mul,
              ← Finset.mul_sum]
      _ = (k : ℝ) * ell ya fa + (C / 2) * ∑ i ∈ B a, (f θ (x i) - fa) ^ 2 := by
            have hzero : ∑ i ∈ B a, (f θ (x i) - fa) = 0 :=
              sum_sub_bagMean_eq_zero B hk (hcard a) (fun j ↦ f θ (x j))
            rw [hzero, mul_zero, add_zero]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hbag a
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hpos : 0 < ((m : ℝ) * (k : ℝ))⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum hpos.le
  have hrhs :
      ((m : ℝ) * (k : ℝ))⁻¹ *
          ((k : ℝ) * ∑ a : Fin m,
              ell (bagMean B k y a) (bagMean B k (fun j ↦ f θ (x j)) a) +
            C / 2 * ∑ a : Fin m, ∑ i ∈ B a,
              (f θ (x i) - bagMean B k (fun j ↦ f θ (x j)) a) ^ 2) =
        (m : ℝ)⁻¹ *
            (∑ a : Fin m, ell (bagMean B k y a) (bagMean B k (fun j ↦ f θ (x j)) a)) +
          C / 2 * (((m : ℝ) * (k : ℝ))⁻¹ *
            ∑ a : Fin m, ∑ i ∈ B a,
              (f θ (x i) - bagMean B k (fun j ↦ f θ (x j)) a) ^ 2) := by
    field_simp [hm0, hk0]
  linarith

/-- **Lemma 2.2, first inequality** (`\label{eq:reg-gen}`, `ICLR.tex:184-186`): under bounded
continuous second derivative $|\partial_b^2 \ell(a, b)| \le C$,
$\mathcal{L}_{\mathrm{ins}}(\theta) \le \mathcal{L}_{\mathrm{bag}}(\theta) + C \mathcal{R}(\theta)$.
-/
theorem instanceLevelLoss_le_bagLevelLoss_add_mul_withinBagPenalty {Θ X : Type*}
    {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ell : ℝ → ℝ → ℝ) (C : ℝ)
    (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ)
    (hm : 0 < m) (hk : 0 < k) (hcard : ∀ a : Fin m, (B a).card = k)
    (hDiff : ∀ a : ℝ, ContDiff ℝ 2 (ell a))
    (hBound : ∀ a b : ℝ, |iteratedDeriv 2 (ell a) b| ≤ C) :
    instanceLevelLoss B k ell y f x θ ≤
      bagLevelLoss B k ell y f x θ + C * withinBagPenalty B k f x θ := by
  have hhalf := instanceLevelLoss_le_bagLevelLoss_add_half_mul_withinBagPenalty
    B k ell C y f x θ hm hk hcard hDiff hBound
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hBound 0 0)
  have hR0 : 0 ≤ withinBagPenalty B k f x θ := withinBagPenalty_nonneg B k f x θ
  have hle : (C / 2) * withinBagPenalty B k f x θ ≤ C * withinBagPenalty B k f x θ :=
    mul_le_mul_of_nonneg_right (by linarith) hR0
  linarith

/-- **Lemma 2.2, second inequality** (`\label{lem:reg-gen}`, `ICLR.tex:187-188, 435-441`): if
$b \mapsto \ell(a, b)$ is convex on $\mathbb{R}$ for every $a$, then
$\mathcal{L}_{\mathrm{bag}}(\theta) \le \mathcal{L}_{\mathrm{ins}}(\theta)$ by Jensen's inequality.
-/
theorem bagLevelLoss_le_instanceLevelLoss_of_convex {Θ X : Type*} {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (ell : ℝ → ℝ → ℝ)
    (y : Fin n → ℝ) (f : Θ → X → ℝ) (x : Fin n → X) (θ : Θ)
    (hm : 0 < m) (hk : 0 < k) (hcard : ∀ a : Fin m, (B a).card = k)
    (hConv : ∀ a : ℝ, ConvexOn ℝ Set.univ (ell a)) :
    bagLevelLoss B k ell y f x θ ≤ instanceLevelLoss B k ell y f x θ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [bagLevelLoss_apply, instanceLevelLoss_apply]
  have hjensen : ∀ a : Fin m,
      ell (bagMean B k y a) (bagMean B k (fun i ↦ f θ (x i)) a) ≤
        (k : ℝ)⁻¹ * ∑ i ∈ B a, ell (bagMean B k y a) (f θ (x i)) := by
    intro a
    have hw0 : ∀ _i ∈ B a, (0 : ℝ) ≤ (k : ℝ)⁻¹ := fun _ _ ↦ by positivity
    have hw1 : ∑ _i ∈ B a, (k : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, hcard a, nsmul_eq_mul, mul_inv_cancel₀ hk0]
    have hmem : ∀ i ∈ B a, f θ (x i) ∈ (Set.univ : Set ℝ) := fun _ _ ↦ Set.mem_univ _
    have hmap := (hConv (bagMean B k y a)).map_sum_le hw0 hw1 hmem
    simpa [bagMean_apply, smul_eq_mul, Finset.mul_sum] using hmap
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ hjensen a
  rw [← Finset.mul_sum] at hsum
  have hpos : 0 < (m : ℝ)⁻¹ := by positivity
  have hmul := (mul_le_mul_iff_right₀ hpos).mpr hsum
  have hrhs :
      (m : ℝ)⁻¹ * ((k : ℝ)⁻¹ * ∑ a : Fin m, ∑ i ∈ B a, ell (bagMean B k y a) (f θ (x i))) =
        ((m : ℝ) * (k : ℝ))⁻¹ * ∑ a : Fin m, ∑ i ∈ B a, ell (bagMean B k y a) (f θ (x i)) := by
    field_simp [hm0, hk0]
  linarith

end GeneralSmoothAndConvexLosses

/-! ### Bagging matrices and closed-form interpolating least-squares minimizer -/

section BaggingMatricesAndNormalEquations

/-- Row-orthogonality $S S^\top = I_m$ of `baggingMatrix` under a uniform non-overlapping bag
partition (`main_thm_proof.tex:80`). -/
theorem baggingMatrix_mul_transpose {m n : ℕ} {B : Fin m → Finset (Fin n)} {k : ℕ}
    (hB : IsBagPartition B k) (hk : 0 < k) :
    baggingMatrix B k * (baggingMatrix B k)ᵀ = 1 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hsq : (Real.sqrt (k : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹ = (k : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg k)]
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  split_ifs with hab
  · subst hab
    have hterm : ∀ i : Fin n,
        baggingMatrix B k a i * (baggingMatrix B k)ᵀ i a =
          if i ∈ B a then (k : ℝ)⁻¹ else 0 := by
      intro i
      by_cases hi : i ∈ B a <;> simp [baggingMatrix_apply, hi, hsq]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const,
      hB.card_eq a, nsmul_eq_mul, mul_inv_cancel₀ hk0]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : i ∈ B a
    · have hib : i ∉ B b := Finset.disjoint_left.mp (hB.pairwise_disjoint hab) hia
      simp [baggingMatrix_apply, hia, hib]
    · simp [baggingMatrix_apply, hia]

/-- Symmetry of $S^\top S$ for `baggingMatrix`. -/
theorem transpose_baggingMatrix_mul_isSymm {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) :
    ((baggingMatrix B k)ᵀ * baggingMatrix B k)ᵀ = (baggingMatrix B k)ᵀ * baggingMatrix B k := by
  simp [Matrix.transpose_mul]

/-- Idempotence $(S^\top S)^2 = S^\top S$ of the within-bag averaging projector
(`main_thm_proof.tex:80`). -/
theorem transpose_baggingMatrix_mul_idem {m n : ℕ} {B : Fin m → Finset (Fin n)} {k : ℕ}
    (hB : IsBagPartition B k) (hk : 0 < k) :
    ((baggingMatrix B k)ᵀ * baggingMatrix B k) * ((baggingMatrix B k)ᵀ * baggingMatrix B k) =
      (baggingMatrix B k)ᵀ * baggingMatrix B k := by
  calc
    ((baggingMatrix B k)ᵀ * baggingMatrix B k) * ((baggingMatrix B k)ᵀ * baggingMatrix B k)
        = (baggingMatrix B k)ᵀ * (baggingMatrix B k * (baggingMatrix B k)ᵀ) *
            baggingMatrix B k := by simp only [Matrix.mul_assoc]
    _ = (baggingMatrix B k)ᵀ * baggingMatrix B k := by
          rw [baggingMatrix_mul_transpose hB hk, Matrix.mul_one]

/-- Action of `baggingMatrix` on a vector: $(S v)_a = \sqrt{k} \, \bar{v}_a$. -/
theorem baggingMatrix_mulVec_eq {m n : ℕ} (B : Fin m → Finset (Fin n)) {k : ℕ}
    (hk : 0 < k) (v : Fin n → ℝ) (a : Fin m) :
    (baggingMatrix B k *ᵥ v) a = Real.sqrt (k : ℝ) * bagMean B k v a := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hsqrt : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
  have hinv : Real.sqrt (k : ℝ) * (k : ℝ)⁻¹ = (Real.sqrt (k : ℝ))⁻¹ := by
    apply mul_right_cancel₀ hsqrt
    rw [inv_mul_cancel₀ hsqrt, mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg k),
      mul_inv_cancel₀ hk0]
  rw [Matrix.mulVec, dotProduct, bagMean_apply]
  have hterm : ∀ i : Fin n,
      baggingMatrix B k a i * v i = if i ∈ B a then (Real.sqrt (k : ℝ))⁻¹ * v i else 0 := by
    intro i
    by_cases hi : i ∈ B a <;> simp [baggingMatrix_apply, hi]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_univ_mem, ← Finset.mul_sum, ← mul_assoc, hinv]

/-- Action of the projector $S^\top S$: for $i \in B_a$, $((S^\top S) v)_i = \bar{v}_a$. -/
theorem transpose_baggingMatrix_mul_baggingMatrix_mulVec {m n : ℕ}
    {B : Fin m → Finset (Fin n)} {k : ℕ} (hB : IsBagPartition B k) (hk : 0 < k)
    (v : Fin n → ℝ) {a : Fin m} {i : Fin n} (hi : i ∈ B a) :
    (((baggingMatrix B k)ᵀ * baggingMatrix B k) *ᵥ v) i = bagMean B k v a := by
  have hsqrt : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single a]
  · simp [baggingMatrix_apply, hi, baggingMatrix_mulVec_eq B hk v a, ← mul_assoc,
      inv_mul_cancel₀ hsqrt]
  · intro b _ hba
    have hib : i ∉ B b := Finset.disjoint_left.mp (hB.pairwise_disjoint hba.symm) hi
    simp [baggingMatrix_apply, hib]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Symmetry of the normal-equation weight matrix $E = \rho I_n + (1 - \rho) S^\top S$. -/
theorem interpWeightMatrix_isSymm {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ) :
    (interpWeightMatrix B k ρ)ᵀ = interpWeightMatrix B k ρ := by
  simp [interpWeightMatrix_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul]

/-- Positive semidefiniteness of `interpWeightMatrix B k ρ` for $\rho \in [0, 1]$. -/
theorem interpWeightMatrix_posSemidef {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (interpWeightMatrix B k ρ).PosSemidef := by
  rw [interpWeightMatrix_def]
  exact (Matrix.PosSemidef.one.smul hρ0).add
    ((Matrix.posSemidef_conjTranspose_mul_self (baggingMatrix B k)).smul (sub_nonneg.mpr hρ1))

/-- Strict positive definiteness (hence invertibility) of `interpWeightMatrix B k ρ` for
$\rho \in (0, 1]$ (`main_thm_proof.tex:33`). -/
theorem interpWeightMatrix_posDef {m n : ℕ} (B : Fin m → Finset (Fin n)) (k : ℕ) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (interpWeightMatrix B k ρ).PosDef := by
  rw [interpWeightMatrix_def]
  exact (Matrix.PosDef.one.smul hρ0).add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self (baggingMatrix B k)).smul (sub_nonneg.mpr hρ1))

/-- Algebraic identity $S^\top S - E = -\Lambda$ (`main_thm_proof.tex:58-60`). -/
theorem sub_interpWeightMatrix_eq_neg_interpLambdaMatrix {m n : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ) :
    (baggingMatrix B k)ᵀ * baggingMatrix B k - interpWeightMatrix B k ρ =
      -interpLambdaMatrix B k ρ := by
  ext i j
  simp only [interpWeightMatrix_def, interpLambdaMatrix_def, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

private lemma linearPredictor_featureRow_eq_mulVec {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    linearPredictor θ (featureRow X i) = (X *ᵥ θ.ofLp) i := by
  simp only [linearPredictor_apply, featureRow_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma norm_sq_toLp_eq_dotProduct {r : ℕ} (u : Fin r → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Matrix-norm representation of the linear quadratic bag-level loss (`main_thm_proof.tex:9-10`):
$\mathcal{L}_{\mathrm{bag}}(\theta) = \frac{1}{k m} \|S(y - X\theta)\|_2^2$. -/
theorem bagLevelLoss_linear_eq_norm_sq {m n d : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hm : 0 < m) (hk : 0 < k) :
    bagLevelLoss B k sqLoss y linearPredictor (featureRow X) θ =
      ((k : ℝ) * (m : ℝ))⁻¹ *
        ‖WithLp.toLp 2 (baggingMatrix B k *ᵥ (y - X *ᵥ θ.ofLp))‖ ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [bagLevelLoss_apply, norm_sq_toLp_eq_dotProduct, dotProduct]
  have hterm : ∀ a : Fin m,
      (baggingMatrix B k *ᵥ (y - X *ᵥ θ.ofLp)) a *
          (baggingMatrix B k *ᵥ (y - X *ᵥ θ.ofLp)) a =
        (k : ℝ) *
          sqLoss (bagMean B k y a)
            (bagMean B k (fun i ↦ linearPredictor θ (featureRow X i)) a) := by
    intro a
    rw [baggingMatrix_mulVec_eq B hk _ a]
    have hmean :
        bagMean B k (y - X *ᵥ θ.ofLp) a =
          bagMean B k y a - bagMean B k (fun i ↦ linearPredictor θ (featureRow X i)) a := by
      simp only [bagMean_apply, Pi.sub_apply, Finset.sum_sub_distrib,
        linearPredictor_featureRow_eq_mulVec]
      ring
    rw [hmean, sqLoss_apply]
    calc
      (Real.sqrt (k : ℝ) * (bagMean B k y a -
          bagMean B k (fun i ↦ linearPredictor θ (featureRow X i)) a)) *
          (Real.sqrt (k : ℝ) * (bagMean B k y a -
            bagMean B k (fun i ↦ linearPredictor θ (featureRow X i)) a))
          = (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) *
              (bagMean B k y a -
                bagMean B k (fun i ↦ linearPredictor θ (featureRow X i)) a) ^ 2 := by ring
      _ = (k : ℝ) *
            (bagMean B k y a -
              bagMean B k (fun i ↦ linearPredictor θ (featureRow X i)) a) ^ 2 := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg k)]
  simp_rw [hterm, ← Finset.mul_sum]
  field_simp [hm0, hk0]

/-- Matrix-norm representation of the linear quadratic instance-level loss
(`main_thm_proof.tex:11`): $\mathcal{L}_{\mathrm{ins}}(\theta) =
\frac{1}{k m} \|S^\top S y - X\theta\|_2^2$. -/
theorem instanceLevelLoss_linear_eq_norm_sq {m n d : ℕ}
    {B : Fin m → Finset (Fin n)} {k : ℕ} (y : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hm : 0 < m) (hk : 0 < k) (hB : IsBagPartition B k) :
    instanceLevelLoss B k sqLoss y linearPredictor (featureRow X) θ =
      ((k : ℝ) * (m : ℝ))⁻¹ *
        ‖WithLp.toLp 2 (((baggingMatrix B k)ᵀ * baggingMatrix B k) *ᵥ y - X *ᵥ θ.ofLp)‖ ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [instanceLevelLoss_apply, norm_sq_toLp_eq_dotProduct, dotProduct]
  have huniv :
      ∑ i : Fin n,
          ((((baggingMatrix B k)ᵀ * baggingMatrix B k) *ᵥ y - X *ᵥ θ.ofLp) i *
            (((baggingMatrix B k)ᵀ * baggingMatrix B k) *ᵥ y - X *ᵥ θ.ofLp) i) =
        ∑ a : Fin m, ∑ i ∈ B a, sqLoss (bagMean B k y a) (linearPredictor θ (featureRow X i)) := by
    conv_lhs => rw [← hB.biUnion_eq_univ]
    rw [Finset.sum_biUnion (fun a _ b _ hab ↦ hB.pairwise_disjoint hab)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Pi.sub_apply, transpose_baggingMatrix_mul_baggingMatrix_mulVec hB hk y hi,
      ← linearPredictor_featureRow_eq_mulVec, sqLoss_apply, sq]
  rw [huniv]
  apply mul_left_cancel₀ (by positivity : (m : ℝ) * (k : ℝ) ≠ 0)
  field_simp [hm0, hk0]

private lemma mulVec_dotProduct_mulVec {p q r : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin p) (Fin r) ℝ)
    (u : Fin q → ℝ) (w : Fin r → ℝ) :
    (A *ᵥ u) ⬝ᵥ (B *ᵥ w) = u ⬝ᵥ ((Aᵀ * B) *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec]

private lemma interpolatingLoss_linear_sub_estimator {m n d : ℕ}
    {B : Fin m → Finset (Fin n)} {k : ℕ} (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hm : 0 < m) (hk : 0 < k) (hB : IsBagPartition B k)
    (hPos : (Xᵀ * interpWeightMatrix B k ρ * X).PosDef) :
    interpolatingLoss B k sqLoss y linearPredictor (featureRow X) ρ θ -
        interpolatingLoss B k sqLoss y linearPredictor (featureRow X) ρ
          (interpolatingEstimator B k ρ X y) =
      ((k : ℝ) * (m : ℝ))⁻¹ *
        ((θ.ofLp - (interpolatingEstimator B k ρ X y).ofLp) ⬝ᵥ
          ((Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ
            (θ.ofLp - (interpolatingEstimator B k ρ X y).ofLp))) := by
  set S := baggingMatrix B k
  set E := interpWeightMatrix B k ρ
  set G := Xᵀ * E * X
  set b := (Xᵀ * Sᵀ * S) *ᵥ y
  set vStar := (interpolatingEstimator B k ρ X y).ofLp
  have hquad : ∀ φ : EuclideanSpace ℝ (Fin d),
      interpolatingLoss B k sqLoss y linearPredictor (featureRow X) ρ φ =
        ((k : ℝ) * (m : ℝ))⁻¹ *
          (φ.ofLp ⬝ᵥ (G *ᵥ φ.ofLp) - 2 * (φ.ofLp ⬝ᵥ b) + y ⬝ᵥ ((Sᵀ * S) *ᵥ y)) := by
    intro φ
    set v := φ.ofLp
    rw [interpolatingLoss_sqLoss_eq_convex_comb B k y linearPredictor (featureRow X) ρ φ
        hm hk hB.card_eq,
      bagLevelLoss_linear_eq_norm_sq B k y X φ hm hk,
      instanceLevelLoss_linear_eq_norm_sq y X φ hm hk hB,
      norm_sq_toLp_eq_dotProduct, norm_sq_toLp_eq_dotProduct]
    have hProj : (Sᵀ * S) * (Sᵀ * S) = Sᵀ * S := transpose_baggingMatrix_mul_idem hB hk
    have hProjSymm : (Sᵀ * S)ᵀ = Sᵀ * S := transpose_baggingMatrix_mul_isSymm B k
    have ht1 : (S *ᵥ (y - X *ᵥ v)) ⬝ᵥ (S *ᵥ (y - X *ᵥ v)) =
        y ⬝ᵥ ((Sᵀ * S) *ᵥ y) - 2 * (v ⬝ᵥ b) + v ⬝ᵥ ((Xᵀ * (Sᵀ * S) * X) *ᵥ v) := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      have hyy : (S *ᵥ y) ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ ((Sᵀ * S) *ᵥ y) :=
        mulVec_dotProduct_mulVec S S y y
      have hvy : (S *ᵥ (X *ᵥ v)) ⬝ᵥ (S *ᵥ y) = v ⬝ᵥ b := by
        rw [Matrix.mulVec_mulVec, mulVec_dotProduct_mulVec, Matrix.transpose_mul]
      have hyv : (S *ᵥ y) ⬝ᵥ (S *ᵥ (X *ᵥ v)) = v ⬝ᵥ b := by
        rw [dotProduct_comm, hvy]
      have hvv : (S *ᵥ (X *ᵥ v)) ⬝ᵥ (S *ᵥ (X *ᵥ v)) = v ⬝ᵥ ((Xᵀ * (Sᵀ * S) * X) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, mulVec_dotProduct_mulVec, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [hyy, hvy, hyv, hvv]
      ring
    have ht2 : ((Sᵀ * S) *ᵥ y - X *ᵥ v) ⬝ᵥ ((Sᵀ * S) *ᵥ y - X *ᵥ v) =
        y ⬝ᵥ ((Sᵀ * S) *ᵥ y) - 2 * (v ⬝ᵥ b) + v ⬝ᵥ ((Xᵀ * X) *ᵥ v) := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]
      have hyy : ((Sᵀ * S) *ᵥ y) ⬝ᵥ ((Sᵀ * S) *ᵥ y) = y ⬝ᵥ ((Sᵀ * S) *ᵥ y) := by
        rw [mulVec_dotProduct_mulVec, hProjSymm, hProj]
      have hvy : (X *ᵥ v) ⬝ᵥ ((Sᵀ * S) *ᵥ y) = v ⬝ᵥ b := by
        rw [mulVec_dotProduct_mulVec, ← Matrix.mul_assoc]
      have hyv : ((Sᵀ * S) *ᵥ y) ⬝ᵥ (X *ᵥ v) = v ⬝ᵥ b := by
        rw [dotProduct_comm, hvy]
      have hvv : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = v ⬝ᵥ ((Xᵀ * X) *ᵥ v) :=
        mulVec_dotProduct_mulVec X X v v
      rw [hyy, hvy, hyv, hvv]
      ring
    have hG : (1 - ρ) * (v ⬝ᵥ ((Xᵀ * (Sᵀ * S) * X) *ᵥ v)) + ρ * (v ⬝ᵥ ((Xᵀ * X) *ᵥ v)) =
        v ⬝ᵥ (G *ᵥ v) := by
      have hmat : G = ρ • (Xᵀ * X) + (1 - ρ) • (Xᵀ * (Sᵀ * S) * X) := by
        dsimp [G, E]
        rw [interpWeightMatrix_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
      rw [hmat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [ht1, ht2, ← hG]
    ring
  have hGsymm : Gᵀ = G := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPos.isHermitian.eq
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hPos.isUnit
  have hGv : G *ᵥ vStar = b := by
    have hmul : G * interpEstimatorMatrix B k ρ X = Xᵀ * Sᵀ * S := by
      rw [interpEstimatorMatrix_def, interpGainMatrix_def]
      change G * (G⁻¹ * Xᵀ * Sᵀ * S) = Xᵀ * Sᵀ * S
      calc
        G * (G⁻¹ * Xᵀ * Sᵀ * S) = (G * G⁻¹) * (Xᵀ * Sᵀ * S) := by
          simp only [Matrix.mul_assoc]
        _ = Xᵀ * Sᵀ * S := by rw [Matrix.mul_nonsing_inv G hGdet, Matrix.one_mul]
    calc
      G *ᵥ vStar = G *ᵥ (interpEstimatorMatrix B k ρ X *ᵥ y) := by
        dsimp only [vStar]
        rw [ofLp_interpolatingEstimator]
      _ = (G * interpEstimatorMatrix B k ρ X) *ᵥ y := Matrix.mulVec_mulVec _ _ _
      _ = b := by rw [hmul]
  rw [hquad θ, hquad (interpolatingEstimator B k ρ X y), ← mul_sub]
  congr 1
  set v := θ.ofLp
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hGv]
  have hsym : vStar ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ b := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGsymm, hGv, dotProduct_comm]
  rw [hsym]
  ring

/-- Unique global optimality of `interpolatingEstimator` (`main_thm_proof.tex:29-34`): when
$X^\top E X$ is positive definite, $\theta$ minimizes the linear quadratic `interpolatingLoss` on
$\mathbb{R}^d$ if and only if $\theta = \hat{\theta}_{\mathrm{int}}$. -/
theorem isMinOn_interpolatingLoss_linear_iff {m n d : ℕ}
    {B : Fin m → Finset (Fin n)} {k : ℕ} (y : Fin n → ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (ρ : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hm : 0 < m) (hk : 0 < k) (hB : IsBagPartition B k)
    (hPos : (Xᵀ * interpWeightMatrix B k ρ * X).PosDef) :
    IsMinOn (interpolatingLoss B k sqLoss y linearPredictor (featureRow X) ρ) Set.univ θ ↔
      θ = interpolatingEstimator B k ρ X y := by
  set θStar := interpolatingEstimator B k ρ X y
  have hscale : 0 < ((k : ℝ) * (m : ℝ))⁻¹ := by positivity
  constructor
  · intro hmin
    have hle :
        interpolatingLoss B k sqLoss y linearPredictor (featureRow X) ρ θ ≤
          interpolatingLoss B k sqLoss y linearPredictor (featureRow X) ρ θStar :=
      hmin (Set.mem_univ θStar)
    have hdiff :
        interpolatingLoss B k sqLoss y linearPredictor (featureRow X) ρ θ -
            interpolatingLoss B k sqLoss y linearPredictor (featureRow X) ρ θStar =
          ((k : ℝ) * (m : ℝ))⁻¹ *
            ((θ.ofLp - θStar.ofLp) ⬝ᵥ
              ((Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ (θ.ofLp - θStar.ofLp))) :=
      interpolatingLoss_linear_sub_estimator y X ρ θ hm hk hB hPos
    have hnonpos :
        (θ.ofLp - θStar.ofLp) ⬝ᵥ
          ((Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ (θ.ofLp - θStar.ofLp)) ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hpos_prod := mul_pos hscale hgt
      linarith
    by_contra hne
    have hne_vec : θ.ofLp - θStar.ofLp ≠ 0 := by
      intro hsub
      exact hne (WithLp.ofLp_injective 2 (sub_eq_zero.mp hsub))
    have hgt :
        0 < star (θ.ofLp - θStar.ofLp) ⬝ᵥ
          ((Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ (θ.ofLp - θStar.ofLp)) :=
      hPos.dotProduct_mulVec_pos hne_vec
    rw [star_trivial] at hgt
    linarith
  · rintro rfl φ _
    change interpolatingLoss B k sqLoss y linearPredictor (featureRow X) ρ θStar ≤
      interpolatingLoss B k sqLoss y linearPredictor (featureRow X) ρ φ
    have hdiff :
        interpolatingLoss B k sqLoss y linearPredictor (featureRow X) ρ φ -
            interpolatingLoss B k sqLoss y linearPredictor (featureRow X) ρ θStar =
          ((k : ℝ) * (m : ℝ))⁻¹ *
            ((φ.ofLp - θStar.ofLp) ⬝ᵥ
              ((Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ (φ.ofLp - θStar.ofLp))) :=
      interpolatingLoss_linear_sub_estimator y X ρ φ hm hk hB hPos
    have hnn :
        0 ≤ star (φ.ofLp - θStar.ofLp) ⬝ᵥ
          ((Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ (φ.ofLp - θStar.ofLp)) :=
      hPos.posSemidef.dotProduct_mulVec_nonneg (φ.ofLp - θStar.ofLp)
    rw [star_trivial] at hnn
    have hprod := mul_nonneg hscale.le hnn
    linarith

/-- Evaluating `dpInterpolatingEstimator` on the noiseless unclipped bag means `bagMean B k y`
recovers `interpolatingEstimator B k ρ X y`. -/
theorem dpInterpolatingEstimator_bagMean_eq {m n d : ℕ}
    (B : Fin m → Finset (Fin n)) {k : ℕ} (ρ : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) (hk : 0 < k) :
    dpInterpolatingEstimator B k ρ X (bagMean B k y) = interpolatingEstimator B k ρ X y := by
  apply WithLp.ofLp_injective 2
  rw [ofLp_dpInterpolatingEstimator, ofLp_interpolatingEstimator, interpEstimatorMatrix_def]
  have hvec : Real.sqrt (k : ℝ) • bagMean B k y = baggingMatrix B k *ᵥ y := by
    ext a
    exact (baggingMatrix_mulVec_eq B hk y a).symm
  rw [hvec, Matrix.mulVec_mulVec]

/-- When every bag has size $k = 1$ in a partition of $\mathrm{Fin}\,n$, the projector $S^\top S$
equals the identity matrix $I_n$. -/
theorem transpose_baggingMatrix_mul_eq_one_of_bagSize_one {m n : ℕ}
    {B : Fin m → Finset (Fin n)} (hB : IsBagPartition B 1) :
    (baggingMatrix B 1)ᵀ * baggingMatrix B 1 = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  obtain ⟨a, hia, ha_uniq⟩ := hB.existsUnique_mem i
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp (hB.card_eq a)
  have hi_eq : i = x₀ := Finset.mem_singleton.mp (by rwa [hx₀] at hia)
  have hBa : B a = {i} := by rw [hx₀, hi_eq]
  rw [Finset.sum_eq_single a]
  · by_cases hij : i = j
    · subst hij
      simp [baggingMatrix_apply, hia]
    · have hja : j ∉ B a := by simp [hBa, Ne.symm hij]
      simp [baggingMatrix_apply, hja, hij]
  · intro b _ hba
    have hib : i ∉ B b := fun hb ↦ hba (ha_uniq b hb)
    simp [baggingMatrix_apply, hib]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- For bag size $k = 1$, the bag-level estimator and instance-level estimator coincide
(`ICLR.tex:288`). -/
theorem bagEstimator_eq_instanceEstimator_of_bagSize_one {m n d : ℕ}
    {B : Fin m → Finset (Fin n)} (hB : IsBagPartition B 1)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : Fin n → ℝ) :
    bagEstimator B 1 X y = instanceEstimator B 1 X y := by
  have hE : ∀ ρ : ℝ, interpWeightMatrix B 1 ρ = 1 := by
    intro ρ
    rw [interpWeightMatrix_def, transpose_baggingMatrix_mul_eq_one_of_bagSize_one hB,
      ← add_smul]
    simp
  simp only [bagEstimator_def, instanceEstimator_def, interpolatingEstimator_def,
    interpEstimatorMatrix_def, interpGainMatrix_def, hE]

end BaggingMatricesAndNormalEquations

/-! ### Conditional prediction risk, bias, and variance -/

section ConditionalRiskBiasVariance

private lemma integral_inner_sq_stdGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), (⟪z, v⟫_ℝ) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = ‖v‖ ^ 2 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ v
  have hL_mem : MemLp L 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d))) L 2 (by norm_num)
  have hvar := variance_eq_sub hL_mem
  have hmean : (stdGaussian (EuclideanSpace ℝ (Fin d)))[L] = 0 :=
    integral_strongDual_stdGaussian L
  rw [variance_dual_stdGaussian L, hmean] at hvar
  have hnorm : ‖L‖ = ‖v‖ := innerSL_apply_norm ℝ v
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ (⟪z, v⟫_ℝ) ^ 2) = L ^ 2 := by
    ext z
    simp [L, Pi.pow_apply, real_inner_comm]
  rw [hfun]
  linarith [sq_eq_sq_iff_eq_or_eq_neg.mpr (Or.inl hnorm)]

private lemma integrable_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hsum : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) =
      fun z ↦ ∑ i : Fin d, (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) z) ^ 2 := by
    ext z
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [EuclideanSpace.inner_single_left, Real.norm_eq_abs, sq_abs]
  rw [hsum]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  exact (IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) 2 (by norm_num)).integrable_sq

/-- Gaussian test-point characterization of conditional prediction risk (`ICLR.tex:198-199`):
for independent $x_{\mathrm{test}} \sim \mathcal{N}(0, I_d)$,
$\mathbb{E}[(\langle x_{\mathrm{test}}, \hat{\theta}\rangle -
\langle x_{\mathrm{test}}, \theta_0\rangle)^2 \mid X = X_0] =
\mathbb{E}[\|\hat{\theta} - \theta_0\|_2^2 \mid X = X_0]$. -/
theorem conditionalRisk_eq_testGaussian_expectation {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (est : Matrix (Fin n) (Fin d) ℝ → α → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (μη : Measure α) [IsProbabilityMeasure μη]
    (X₀ : Matrix (Fin n) (Fin d) ℝ) (hMem : MemLp (fun u ↦ est X₀ u) 2 μη) :
    ∫ p : α × EuclideanSpace ℝ (Fin d),
        (⟪p.2, est X₀ p.1⟫_ℝ - ⟪p.2, θ₀⟫_ℝ) ^ 2
        ∂(μη.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      conditionalRisk est θ₀ μη X₀ := by
  rw [multivariateGaussian_zero_one, conditionalRisk_def]
  set μZ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hDiff : MemLp (fun u ↦ est X₀ u - θ₀) 2 μη := hMem.sub (memLp_const θ₀)
  have hIntU : Integrable (fun u ↦ ‖est X₀ u - θ₀‖ ^ 2) μη := by
    simpa using hDiff.integrable_norm_pow (by norm_num)
  have hIntZ : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) μZ :=
    integrable_norm_sq_stdGaussian d
  have hDom : Integrable
      (fun p : α × EuclideanSpace ℝ (Fin d) ↦ ‖est X₀ p.1 - θ₀‖ ^ 2 * ‖p.2‖ ^ 2)
      (μη.prod μZ) := hIntU.mul_prod hIntZ
  have hMeas : AEStronglyMeasurable
      (fun p : α × EuclideanSpace ℝ (Fin d) ↦ (⟪p.2, est X₀ p.1⟫_ℝ - ⟪p.2, θ₀⟫_ℝ) ^ 2)
      (μη.prod μZ) := by
    have h1 : AEStronglyMeasurable (fun p : α × EuclideanSpace ℝ (Fin d) ↦ est X₀ p.1 - θ₀)
        (μη.prod μZ) :=
      hDiff.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : AEStronglyMeasurable (fun p : α × EuclideanSpace ℝ (Fin d) ↦ p.2) (μη.prod μZ) :=
      measurable_snd.aestronglyMeasurable
    have hinner : AEStronglyMeasurable
        (fun p : α × EuclideanSpace ℝ (Fin d) ↦ ⟪p.2, est X₀ p.1 - θ₀⟫_ℝ) (μη.prod μZ) :=
      continuous_inner.comp_aestronglyMeasurable (h2.prodMk h1)
    have heq : (fun p : α × EuclideanSpace ℝ (Fin d) ↦ (⟪p.2, est X₀ p.1⟫_ℝ - ⟪p.2, θ₀⟫_ℝ) ^ 2) =
        fun p ↦ (⟪p.2, est X₀ p.1 - θ₀⟫_ℝ) ^ 2 := by
      ext p
      rw [inner_sub_right]
    rw [heq]
    exact (continuous_pow 2).comp_aestronglyMeasurable hinner
  have hIntProd : Integrable
      (fun p : α × EuclideanSpace ℝ (Fin d) ↦ (⟪p.2, est X₀ p.1⟫_ℝ - ⟪p.2, θ₀⟫_ℝ) ^ 2)
      (μη.prod μZ) := by
    refine hDom.mono' hMeas (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← inner_sub_right]
    have hcs := abs_real_inner_le_norm p.2 (est X₀ p.1 - θ₀)
    have hsq := mul_self_le_mul_self (abs_nonneg _) hcs
    calc
      (⟪p.2, est X₀ p.1 - θ₀⟫_ℝ) ^ 2 =
          |⟪p.2, est X₀ p.1 - θ₀⟫_ℝ| * |⟪p.2, est X₀ p.1 - θ₀⟫_ℝ| := by
        rw [← sq, sq_abs]
      _ ≤ (‖p.2‖ * ‖est X₀ p.1 - θ₀‖) * (‖p.2‖ * ‖est X₀ p.1 - θ₀‖) := hsq
      _ = ‖est X₀ p.1 - θ₀‖ ^ 2 * ‖p.2‖ ^ 2 := by ring
  rw [MeasureTheory.integral_prod _ hIntProd]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp_rw [← inner_sub_right]
  exact integral_inner_sq_stdGaussian (est X₀ u - θ₀)

/-- Conditional bias-variance decomposition (`\label{eq:risk}`, `ICLR.tex:202-205`):
$\mathsf{Risk}_X(\hat{\theta}) = \mathsf{Bias}_X(\hat{\theta}) + \mathsf{Var}_X(\hat{\theta})$. -/
theorem conditionalRisk_eq_add_bias_var {α : Type*} [MeasurableSpace α] {n d : ℕ}
    (est : Matrix (Fin n) (Fin d) ℝ → α → EuclideanSpace ℝ (Fin d))
    (θ₀ : EuclideanSpace ℝ (Fin d)) (μη : Measure α) [IsProbabilityMeasure μη]
    (X₀ : Matrix (Fin n) (Fin d) ℝ) (hMem : MemLp (fun u ↦ est X₀ u) 2 μη) :
    conditionalRisk est θ₀ μη X₀ =
      conditionalBias est θ₀ μη X₀ + conditionalVar est μη X₀ := by
  rw [conditionalRisk_def, conditionalBias_def, conditionalVar_def]
  set μ₀ := conditionalMean est μη X₀
  have hInt : Integrable (fun u ↦ est X₀ u) μη := hMem.integrable one_le_two
  have hSubMem : MemLp (fun u ↦ est X₀ u - μ₀) 2 μη := hMem.sub (memLp_const μ₀)
  have hVarInt : Integrable (fun u ↦ ‖est X₀ u - μ₀‖ ^ 2) μη := by
    simpa using hSubMem.integrable_norm_pow (by norm_num)
  have hSubInt : Integrable (fun u ↦ est X₀ u - μ₀) μη := hInt.sub (integrable_const μ₀)
  have heq : (fun u ↦ 2 * ⟪est X₀ u - μ₀, μ₀ - θ₀⟫_ℝ) =
      fun u ↦ 2 * innerSL ℝ (μ₀ - θ₀) (est X₀ u - μ₀) := by
    ext u
    rw [innerSL_apply_apply, real_inner_comm]
  have hCrossInt : Integrable (fun u ↦ 2 * ⟪est X₀ u - μ₀, μ₀ - θ₀⟫_ℝ) μη := by
    rw [heq]
    exact ((innerSL ℝ (μ₀ - θ₀)).integrable_comp hSubInt).const_mul 2
  have hVC : Integrable (fun u ↦ ‖est X₀ u - μ₀‖ ^ 2 + 2 * ⟪est X₀ u - μ₀, μ₀ - θ₀⟫_ℝ) μη :=
    hVarInt.add hCrossInt
  have hDecomp : ∀ u : α,
      ‖est X₀ u - θ₀‖ ^ 2 =
        ‖est X₀ u - μ₀‖ ^ 2 + 2 * ⟪est X₀ u - μ₀, μ₀ - θ₀⟫_ℝ + ‖θ₀ - μ₀‖ ^ 2 := by
    intro u
    have hsplit : est X₀ u - θ₀ = (est X₀ u - μ₀) + (μ₀ - θ₀) := by abel
    rw [hsplit, norm_add_sq_real, norm_sub_rev μ₀ θ₀]
  simp_rw [hDecomp]
  rw [integral_add hVC (integrable_const _), integral_add hVarInt hCrossInt,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hCrossZero : ∫ u, 2 * ⟪est X₀ u - μ₀, μ₀ - θ₀⟫_ℝ ∂μη = 0 := by
    rw [heq, integral_const_mul, (innerSL ℝ (μ₀ - θ₀)).integral_comp_comm hSubInt,
      integral_sub hInt (integrable_const μ₀), integral_const, probReal_univ, one_smul]
    dsimp only [μ₀]
    rw [conditionalMean_def, sub_self, map_zero, mul_zero]
  linarith

private lemma toLp_eq_sum_single {d : ℕ} (v : Fin d → ℝ) :
    WithLp.toLp 2 v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

private lemma integrable_and_integral_toLp_mulVec_eq_zero {m d : ℕ}
    (A : Matrix (Fin d) (Fin m) ℝ) (μξ : Measure (Fin m → ℝ))
    (hInt : ∀ a : Fin m, Integrable (fun ξ ↦ ξ a) μξ)
    (hMean : ∀ a : Fin m, ∫ ξ, ξ a ∂μξ = 0) :
    Integrable (fun ξ ↦ WithLp.toLp 2 (A *ᵥ ξ)) μξ ∧
      ∫ ξ, WithLp.toLp 2 (A *ᵥ ξ) ∂μξ = 0 := by
  have hrepr : (fun ξ : Fin m → ℝ ↦ WithLp.toLp 2 (A *ᵥ ξ)) =
      fun ξ ↦ ∑ j : Fin d, ∑ a : Fin m,
        (A j a * ξ a) • EuclideanSpace.single j (1 : ℝ) := by
    ext ξ : 1
    rw [toLp_eq_sum_single]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [hrepr]
  have hint_term : ∀ (j : Fin d) (a : Fin m),
      Integrable (fun ξ : Fin m → ℝ ↦ (A j a * ξ a) • EuclideanSpace.single j (1 : ℝ)) μξ :=
    fun j a ↦ ((hInt a).const_mul (A j a)).smul_const _
  refine ⟨integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦ hint_term j a, ?_⟩
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦ hint_term j a]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint_term j a]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [integral_smul_const, integral_const_mul, hMean a, mul_zero, zero_smul]

private lemma conditionalMean_affine_eq {n m d : ℕ}
    (c₀ : Fin d → ℝ) (A : Matrix (Fin d) (Fin m) ℝ) (μξ : Measure (Fin m → ℝ))
    [IsProbabilityMeasure μξ]
    (hInt : ∀ a : Fin m, Integrable (fun ξ ↦ ξ a) μξ)
    (hMean : ∀ a : Fin m, ∫ ξ, ξ a ∂μξ = 0)
    (X₀ : Matrix (Fin n) (Fin d) ℝ) :
    conditionalMean (fun _ ξ ↦ WithLp.toLp 2 (c₀ + A *ᵥ ξ)) μξ X₀ = WithLp.toLp 2 c₀ := by
  rw [conditionalMean_def]
  obtain ⟨hA_int, hA_zero⟩ := integrable_and_integral_toLp_mulVec_eq_zero A μξ hInt hMean
  have hadd' :
      ∀ ξ : Fin m → ℝ,
        WithLp.toLp 2 (c₀ + A *ᵥ ξ) = WithLp.toLp 2 c₀ + WithLp.toLp 2 (A *ᵥ ξ) := by
    intro ξ
    ext j
    simp
  simp_rw [hadd']
  rw [integral_add (integrable_const _) hA_int, integral_const, probReal_univ, one_smul, hA_zero,
    add_zero]

/-- General finite-sample squared-bias formula for `interpolatingEstimator` under zero-mean
response noise (`main_thm_proof.tex:37`):
$\mathsf{Bias}_X(\hat{\theta}_{\mathrm{int}}) = \|(B_{\mathrm{est}} X_0 - I_d)\theta_0\|_2^2$. -/
theorem conditionalBias_interpolatingEstimator_eq {m n d : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (μw : Measure (Fin n → ℝ)) [IsProbabilityMeasure μw]
    (X₀ : Matrix (Fin n) (Fin d) ℝ)
    (hInt : ∀ i : Fin n, Integrable (fun w ↦ w i) μw)
    (hMean : ∀ i : Fin n, ∫ w, w i ∂μw = 0) :
    conditionalBias
        (fun X w ↦ interpolatingEstimator B k ρ X (X *ᵥ θ₀.ofLp + w)) θ₀ μw X₀ =
      ‖WithLp.toLp 2 ((interpEstimatorMatrix B k ρ X₀ * X₀ - 1) *ᵥ θ₀.ofLp)‖ ^ 2 := by
  set Best := interpEstimatorMatrix B k ρ X₀
  have hfun : ∀ w : Fin n → ℝ,
      interpolatingEstimator B k ρ X₀ (X₀ *ᵥ θ₀.ofLp + w) =
        WithLp.toLp 2 (Best *ᵥ (X₀ *ᵥ θ₀.ofLp) + Best *ᵥ w) := by
    intro w
    ext j
    simp [interpolatingEstimator_def, Best, Matrix.mulVec_add]
  rw [conditionalBias_def]
  have hmean :
      conditionalMean (fun X w ↦ interpolatingEstimator B k ρ X (X *ᵥ θ₀.ofLp + w)) μw X₀ =
        WithLp.toLp 2 (Best *ᵥ (X₀ *ᵥ θ₀.ofLp)) := by
    rw [conditionalMean_def]
    simp_rw [hfun]
    have haff := conditionalMean_affine_eq (Best *ᵥ (X₀ *ᵥ θ₀.ofLp)) Best μw hInt hMean X₀
    rwa [conditionalMean_def] at haff
  rw [hmean, norm_sub_rev]
  congr 2
  ext j
  simp [Best, Matrix.sub_mulVec, Matrix.mulVec_mulVec]

/-- Nonsingular finite-sample squared-bias formula in terms of `interpLambdaMatrix`
(`main_thm_proof.tex:38-39, 57-60`): when $X_0^\top E X_0$ is nonsingular,
$\mathsf{Bias}_X(\hat{\theta}_{\mathrm{int}}) = \|M \Lambda X_0 \theta_0\|_2^2$. -/
theorem conditionalBias_interpolatingEstimator_eq_lambda {m n d : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (μw : Measure (Fin n → ℝ)) [IsProbabilityMeasure μw]
    (X₀ : Matrix (Fin n) (Fin d) ℝ)
    (hInt : ∀ i : Fin n, Integrable (fun w ↦ w i) μw)
    (hMean : ∀ i : Fin n, ∫ w, w i ∂μw = 0)
    (hDet : IsUnit (X₀ᵀ * interpWeightMatrix B k ρ * X₀).det) :
    conditionalBias
        (fun X w ↦ interpolatingEstimator B k ρ X (X *ᵥ θ₀.ofLp + w)) θ₀ μw X₀ =
      ‖WithLp.toLp 2
        ((interpGainMatrix B k ρ X₀ * interpLambdaMatrix B k ρ * X₀) *ᵥ θ₀.ofLp)‖ ^ 2 := by
  rw [conditionalBias_interpolatingEstimator_eq B k ρ θ₀ μw X₀ hInt hMean]
  set E := interpWeightMatrix B k ρ
  set S := baggingMatrix B k
  set M := interpGainMatrix B k ρ X₀
  have hMEX : M * E * X₀ = 1 := by
    dsimp only [M]
    rw [interpGainMatrix_def]
    change (X₀ᵀ * E * X₀)⁻¹ * X₀ᵀ * E * X₀ = 1
    calc
      (X₀ᵀ * E * X₀)⁻¹ * X₀ᵀ * E * X₀
          = (X₀ᵀ * E * X₀)⁻¹ * (X₀ᵀ * E * X₀) := by simp only [Matrix.mul_assoc]
      _ = 1 := Matrix.nonsing_inv_mul _ hDet
  have hsub : interpEstimatorMatrix B k ρ X₀ * X₀ - 1 =
      -(M * interpLambdaMatrix B k ρ * X₀) := by
    rw [interpEstimatorMatrix_def, ← hMEX]
    calc
      M * Sᵀ * S * X₀ - M * E * X₀
          = M * (Sᵀ * S - E) * X₀ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = -(M * interpLambdaMatrix B k ρ * X₀) := by
            rw [sub_interpWeightMatrix_eq_neg_interpLambdaMatrix, Matrix.mul_neg, Matrix.neg_mul]
  rw [hsub, Matrix.neg_mulVec]
  have hneg :
      WithLp.toLp 2 (-((M * interpLambdaMatrix B k ρ * X₀) *ᵥ θ₀.ofLp)) =
        -WithLp.toLp 2 ((M * interpLambdaMatrix B k ρ * X₀) *ᵥ θ₀.ofLp) := rfl
  rw [hneg, norm_neg]

/-- Unbiasedness of `interpolatingEstimator` when $\rho = 0$ or $k = 1$ (`ICLR.tex:242`). -/
theorem conditionalBias_eq_zero_of_rho_zero_or_bagSize_one {m n d : ℕ}
    {B : Fin m → Finset (Fin n)} {k : ℕ} {ρ : ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin d)) (μw : Measure (Fin n → ℝ)) [IsProbabilityMeasure μw]
    (X₀ : Matrix (Fin n) (Fin d) ℝ)
    (hInt : ∀ i : Fin n, Integrable (fun w ↦ w i) μw)
    (hMean : ∀ i : Fin n, ∫ w, w i ∂μw = 0)
    (hB : IsBagPartition B k)
    (hDet : IsUnit (X₀ᵀ * interpWeightMatrix B k ρ * X₀).det)
    (hZero : ρ = 0 ∨ k = 1) :
    conditionalBias
        (fun X w ↦ interpolatingEstimator B k ρ X (X *ᵥ θ₀.ofLp + w)) θ₀ μw X₀ = 0 := by
  rw [conditionalBias_interpolatingEstimator_eq_lambda B k ρ θ₀ μw X₀ hInt hMean hDet]
  have hLambda : interpLambdaMatrix B k ρ = 0 := by
    rcases hZero with rfl | rfl
    · simp [interpLambdaMatrix_def]
    · simp [interpLambdaMatrix_def, transpose_baggingMatrix_mul_eq_one_of_bagSize_one hB]
  simp [hLambda]

/-- Squared Frobenius norm identity $\mathrm{tr}(A^\top A) = \sum_{i, j} A_{i, j}^2$. -/
theorem trace_transpose_mul_self_eq_sum_sq {m d : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    (Aᵀ * A).trace = ∑ i : Fin d, ∑ j : Fin m, (A i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.sum_comm

/-- Conditional variance of an affine map $c_0 + A \xi$ of uncorrelated zero-mean coordinates with
common variance $\tau^2$ equals $\tau^2 \mathrm{tr}(A^\top A)$ (`main_thm_proof.tex:40-42`). -/
theorem conditionalVar_linear_map_eq_frobenius {n m d : ℕ}
    (c₀ : Fin d → ℝ) (A : Matrix (Fin d) (Fin m) ℝ) (τSq : ℝ)
    (μξ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μξ]
    (X₀ : Matrix (Fin n) (Fin d) ℝ)
    (hL2 : ∀ a : Fin m, MemLp (fun ξ ↦ ξ a) 2 μξ)
    (hMean : ∀ a : Fin m, ∫ ξ, ξ a ∂μξ = 0)
    (hUncorr : Pairwise fun a b : Fin m ↦ ∫ ξ, ξ a * ξ b ∂μξ = 0)
    (hVar : ∀ a : Fin m, ∫ ξ, (ξ a) ^ 2 ∂μξ = τSq) :
    conditionalVar (fun _ ξ ↦ WithLp.toLp 2 (c₀ + A *ᵥ ξ)) μξ X₀ =
      τSq * (Aᵀ * A).trace := by
  have hInt : ∀ a : Fin m, Integrable (fun ξ ↦ ξ a) μξ := fun a ↦ (hL2 a).integrable one_le_two
  rw [conditionalVar_def, conditionalMean_affine_eq c₀ A μξ hInt hMean X₀]
  have hsub : ∀ ξ : Fin m → ℝ,
      ‖WithLp.toLp 2 (c₀ + A *ᵥ ξ) - WithLp.toLp 2 c₀‖ ^ 2 =
        ∑ i : Fin d, ∑ a : Fin m, ∑ b : Fin m, (A i a * A i b) * (ξ a * ξ b) := by
    intro ξ
    have hvec : WithLp.toLp 2 (c₀ + A *ᵥ ξ) - WithLp.toLp 2 c₀ = WithLp.toLp 2 (A *ᵥ ξ) := by
      ext i
      simp
    rw [hvec, norm_sq_toLp_eq_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp_rw [hsub]
  have hIntProd : ∀ (i : Fin d) (a b : Fin m),
      Integrable (fun ξ : Fin m → ℝ ↦ (A i a * A i b) * (ξ a * ξ b)) μξ :=
    fun i a b ↦ ((hL2 a).integrable_mul (hL2 b)).const_mul (A i a * A i b)
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hIntProd i a b]
  have hcoord : ∀ i : Fin d,
      ∫ ξ, (∑ a : Fin m, ∑ b : Fin m, (A i a * A i b) * (ξ a * ξ b)) ∂μξ =
        ∑ a : Fin m, (A i a) ^ 2 * τSq := by
    intro i
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hIntProd i a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦ hIntProd i a b]
    rw [Finset.sum_eq_single a]
    · rw [integral_const_mul, ← sq (A i a)]
      congr 1
      simpa [sq] using hVar a
    · intro b _ hba
      rw [integral_const_mul, hUncorr hba.symm, mul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  simp_rw [hcoord, ← Finset.sum_mul, ← trace_transpose_mul_self_eq_sum_sq]
  ring

/-- Finite-sample conditional variance of `interpolatingEstimator` under uncorrelated zero-mean
noise of variance $\sigma^2$ (`main_thm_proof.tex:40-41`):
$\mathsf{Var}_X(\hat{\theta}_{\mathrm{int}}) =
\sigma^2 \mathrm{tr}(B_{\mathrm{est}}^\top B_{\mathrm{est}})$. -/
theorem conditionalVar_interpolatingEstimator_eq {m n d : ℕ}
    (B : Fin m → Finset (Fin n)) (k : ℕ) (ρ σ : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin d)) (μw : Measure (Fin n → ℝ)) [IsProbabilityMeasure μw]
    (X₀ : Matrix (Fin n) (Fin d) ℝ)
    (hL2 : ∀ i : Fin n, MemLp (fun w ↦ w i) 2 μw)
    (hMean : ∀ i : Fin n, ∫ w, w i ∂μw = 0)
    (hUncorr : Pairwise fun i j : Fin n ↦ ∫ w, w i * w j ∂μw = 0)
    (hVar : ∀ i : Fin n, ∫ w, (w i) ^ 2 ∂μw = σ ^ 2) :
    conditionalVar
        (fun X w ↦ interpolatingEstimator B k ρ X (X *ᵥ θ₀.ofLp + w)) μw X₀ =
      σ ^ 2 * ((interpEstimatorMatrix B k ρ X₀)ᵀ * interpEstimatorMatrix B k ρ X₀).trace := by
  set Best := interpEstimatorMatrix B k ρ X₀
  have hfun : ∀ w : Fin n → ℝ,
      interpolatingEstimator B k ρ X₀ (X₀ *ᵥ θ₀.ofLp + w) =
        WithLp.toLp 2 (Best *ᵥ (X₀ *ᵥ θ₀.ofLp) + Best *ᵥ w) := by
    intro w
    ext j
    simp [interpolatingEstimator_def, Best, Matrix.mulVec_add]
  have hvar_eq :
      conditionalVar (fun X w ↦ interpolatingEstimator B k ρ X (X *ᵥ θ₀.ofLp + w)) μw X₀ =
        conditionalVar (fun _ w ↦ WithLp.toLp 2 (Best *ᵥ (X₀ *ᵥ θ₀.ofLp) + Best *ᵥ w)) μw X₀ := by
    simp only [conditionalVar_def, conditionalMean_def]
    simp_rw [hfun]
  rw [hvar_eq]
  exact conditionalVar_linear_map_eq_frobenius
    (Best *ᵥ (X₀ *ᵥ θ₀.ofLp)) Best (σ ^ 2) μw X₀ hL2 hMean hUncorr hVar

/-- Under `IsBagPartition B k` and $0 < k$, row-orthogonality $S S^\top = I_m$ gives
$\|M S^\top S\|_F^2 = \|M S^\top\|_F^2$ (`main_thm_proof.tex:80`). -/
theorem trace_transpose_interpEstimatorMatrix_mul_self {m n d : ℕ}
    {B : Fin m → Finset (Fin n)} {k : ℕ} (ρ : ℝ) (X₀ : Matrix (Fin n) (Fin d) ℝ)
    (hB : IsBagPartition B k) (hk : 0 < k) :
    ((interpEstimatorMatrix B k ρ X₀)ᵀ * interpEstimatorMatrix B k ρ X₀).trace =
      ((interpGainMatrix B k ρ X₀ * (baggingMatrix B k)ᵀ)ᵀ *
        (interpGainMatrix B k ρ X₀ * (baggingMatrix B k)ᵀ)).trace := by
  set M := interpGainMatrix B k ρ X₀
  set S := baggingMatrix B k
  rw [interpEstimatorMatrix_def, Matrix.trace_mul_comm, Matrix.trace_mul_comm (M * Sᵀ)ᵀ]
  congr 1
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    (M * Sᵀ * S) * (Sᵀ * (S * Mᵀ))
        = M * Sᵀ * (S * Sᵀ) * (S * Mᵀ) := by simp only [Matrix.mul_assoc]
    _ = (M * Sᵀ) * (S * Mᵀ) := by
          rw [baggingMatrix_mul_transpose hB hk, Matrix.mul_one]

end ConditionalRiskBiasVariance

end Papers.arxiv_2401_11081
