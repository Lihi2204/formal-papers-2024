module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour Jamoussi, Giuseppe Serra, Photios A.
   Stavrou, Marios Kountouris, "Information-Geometric Barycenters for Bayesian Federated
   Learning", arXiv:2412.11646 (v1), https://arxiv.org/abs/2412.11646. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11646.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi

/-!
# $\alpha$-Divergence Barycenters, $\alpha \to 0$ Limit, Non-Gaussianity, and RKL Closure

This module formalizes the $\alpha$-divergence barycenter density analysis and its comparison
with the reverse Kullback--Leibler (`RKLB`) Gaussian barycenter in Jamoussi, Serra, Stavrou, and
Kountouris (`arXiv:2412.11646v1`):

* `alphaBarycenterUnnorm`, `alphaBarycenterDensity`: unnormalized and normalized
  $\alpha$-divergence barycenter densities
  $p^*_{D_\alpha}(x) \propto \left(\sum_{k=1}^N w_k p_k(x)^\alpha\right)^{1/\alpha}$.
* `rklBarycenterDensityUnnorm`, `rklBarycenterDensity`: weighted geometric mean density
  $p^*_{\mathrm{RKL}}(x) \propto \prod_{k=1}^N p_k(x)^{w_k}$.
* `tendsto_alphaBarycenterUnnorm_zero`: exact pointwise limit
  $\lim_{\alpha \to 0} \left(\sum_{k=1}^N w_k c_k^\alpha\right)^{1/\alpha} =
  \prod_{k=1}^N c_k^{w_k}$, recovering the weighted geometric mean as $\alpha \to 0$.
* `alphaBarycenterDensity_rpow` and `not_isGaussian_alphaBarycenter_two_point`: for $\alpha \ne 0$,
  $(p^*_{D_\alpha})^\alpha \propto \sum_{k=1}^N w_k p_k^\alpha$ and the $\alpha$-barycenter of two
  distinct 1D Gaussians $\mathcal{N}(-1, 1)$ and $\mathcal{N}(1, 1)$ with equal weights is not a
  Gaussian density.
* `exists_pos_weighted_prod_pdfReal_eq_rklBarycenter` and `rklBarycenterDensity_gaussian_eq`:
  closure of mean-field Gaussians under weighted geometric averaging, matching `rklBarycenter`.

## Source correspondence

* `main.tex`:
  - Eq. (`\label{eq:barycenter:alpha}`, `main.tex:279-282`): `alphaBarycenterUnnorm`,
    `alphaBarycenterDensity`.
  - Eq. (`\label{eq:barycenter:KL}`, `main.tex:284-287`): `rklBarycenterDensityUnnorm`,
    `rklBarycenterDensity`, `tendsto_alphaBarycenterUnnorm_zero`.
  - Remark 1 (`main.tex:293-294`): `alphaBarycenterDensity_rpow`,
    `not_isGaussian_alphaBarycenter_two_point`, `exists_pos_weighted_prod_pdfReal_eq_rklBarycenter`,
    `rklBarycenterDensity_gaussian_eq`.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2412_11646

public section

/-! ### $\alpha$-Barycenter and RKL Barycenter Densities -/

/-- Unnormalized $\alpha$-power-mean density
$\left(\sum_{k \in \kappa} w_k p_k(x)^\gamma\right)^{1/\gamma}$. -/
@[expose] noncomputable def alphaBarycenterUnnorm {α κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → α → ℝ) (γ : ℝ) (x : α) : ℝ :=
  (∑ k, w.weights k * (p k x) ^ γ) ^ γ⁻¹

theorem alphaBarycenterUnnorm_def {α κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → α → ℝ) (γ : ℝ) :
    alphaBarycenterUnnorm w p γ = fun x ↦ (∑ k, w.weights k * (p k x) ^ γ) ^ γ⁻¹ :=
  rfl

@[simp]
theorem alphaBarycenterUnnorm_apply {α κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → α → ℝ) (γ : ℝ) (x : α) :
    alphaBarycenterUnnorm w p γ x = (∑ k, w.weights k * (p k x) ^ γ) ^ γ⁻¹ :=
  rfl

/-- Strict positivity of `alphaBarycenterUnnorm` when all client densities are positive at `x`. -/
theorem alphaBarycenterUnnorm_pos {α κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) {p : κ → α → ℝ} {x : α} (hp : ∀ k, 0 < p k x) (γ : ℝ) :
    0 < alphaBarycenterUnnorm w p γ x := by
  rw [alphaBarycenterUnnorm_apply]
  exact Real.rpow_pos_of_pos (w.sum_mul_pos fun k ↦ Real.rpow_pos_of_pos (hp k) γ) _

/-- Normalized $\alpha$-divergence barycenter density
$p^*_{D_\gamma}(x) = \frac{(\sum_k w_k p_k(x)^\gamma)^{1/\gamma}}
{\int (\sum_k w_k p_k(y)^\gamma)^{1/\gamma} \, d\mu(y)}$. -/
@[expose] noncomputable def alphaBarycenterDensity {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → α → ℝ) (γ : ℝ) (μ : Measure α) (x : α) : ℝ :=
  alphaBarycenterUnnorm w p γ x / ∫ y, alphaBarycenterUnnorm w p γ y ∂μ

theorem alphaBarycenterDensity_def {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → α → ℝ) (γ : ℝ) (μ : Measure α) :
    alphaBarycenterDensity w p γ μ =
      fun x ↦ alphaBarycenterUnnorm w p γ x / ∫ y, alphaBarycenterUnnorm w p γ y ∂μ :=
  rfl

@[simp]
theorem alphaBarycenterDensity_apply {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → α → ℝ) (γ : ℝ) (μ : Measure α) (x : α) :
    alphaBarycenterDensity w p γ μ x =
      alphaBarycenterUnnorm w p γ x / ∫ y, alphaBarycenterUnnorm w p γ y ∂μ :=
  rfl

/-- Unnormalized weighted geometric mean density $\prod_{k \in \kappa} p_k(x)^{w_k}$. -/
@[expose] noncomputable def rklBarycenterDensityUnnorm {α κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → α → ℝ) (x : α) : ℝ :=
  ∏ k, (p k x) ^ (w.weights k)

theorem rklBarycenterDensityUnnorm_def {α κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → α → ℝ) :
    rklBarycenterDensityUnnorm w p = fun x ↦ ∏ k, (p k x) ^ (w.weights k) :=
  rfl

@[simp]
theorem rklBarycenterDensityUnnorm_apply {α κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → α → ℝ) (x : α) :
    rklBarycenterDensityUnnorm w p x = ∏ k, (p k x) ^ (w.weights k) :=
  rfl

/-- Strict positivity of `rklBarycenterDensityUnnorm` when all client densities are positive. -/
theorem rklBarycenterDensityUnnorm_pos {α κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) {p : κ → α → ℝ} {x : α} (hp : ∀ k, 0 < p k x) :
    0 < rklBarycenterDensityUnnorm w p x := by
  rw [rklBarycenterDensityUnnorm_apply]
  exact Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hp k) _

/-- Normalized weighted geometric mean (`RKL` barycenter) density
$p^*_{\mathrm{RKL}}(x) = \frac{\prod_k p_k(x)^{w_k}}{\int \prod_k p_k(y)^{w_k} \, d\mu(y)}$. -/
@[expose] noncomputable def rklBarycenterDensity {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → α → ℝ) (μ : Measure α) (x : α) : ℝ :=
  rklBarycenterDensityUnnorm w p x / ∫ y, rklBarycenterDensityUnnorm w p y ∂μ

theorem rklBarycenterDensity_def {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → α → ℝ) (μ : Measure α) :
    rklBarycenterDensity w p μ =
      fun x ↦ rklBarycenterDensityUnnorm w p x / ∫ y, rklBarycenterDensityUnnorm w p y ∂μ :=
  rfl

@[simp]
theorem rklBarycenterDensity_apply {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → α → ℝ) (μ : Measure α) (x : α) :
    rklBarycenterDensity w p μ x =
      rklBarycenterDensityUnnorm w p x / ∫ y, rklBarycenterDensityUnnorm w p y ∂μ :=
  rfl

/-! ### Pointwise $\alpha \to 0$ Limit Recovering the Weighted Geometric Mean -/

private theorem hasDerivAt_weighted_rpow_zero {κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) {c : κ → ℝ} (hc : ∀ k, 0 < c k) :
    HasDerivAt (fun γ : ℝ ↦ ∑ k, w.weights k * (c k) ^ γ)
      (∑ k, w.weights k * Real.log (c k)) 0 := by
  have hterm : ∀ k ∈ (Finset.univ : Finset κ),
      HasDerivAt (fun γ : ℝ ↦ w.weights k * (c k) ^ γ) (w.weights k * Real.log (c k)) 0 := by
    intro k _
    have h1 : HasDerivAt (fun γ : ℝ ↦ Real.log (c k) * γ) (Real.log (c k)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.log (c k))
    have h2 : HasDerivAt (fun γ : ℝ ↦ Real.exp (Real.log (c k) * γ)) (Real.log (c k)) 0 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (Real.log (c k) * 0)).comp 0 h1
    have h3 : (fun γ : ℝ ↦ Real.exp (Real.log (c k) * γ)) = fun γ : ℝ ↦ (c k) ^ γ := by
      ext γ
      exact (Real.rpow_def_of_pos (hc k) γ).symm
    rw [h3] at h2
    exact h2.const_mul (w.weights k)
  have hsum : (∑ i, fun γ : ℝ ↦ w.weights i * (c i) ^ γ) =
      fun γ : ℝ ↦ ∑ k, w.weights k * (c k) ^ γ := by
    ext γ
    exact Finset.sum_apply γ Finset.univ _
  rw [← hsum]
  exact HasDerivAt.sum hterm

/-- As $\gamma \to 0$ along $\gamma \ne 0$, the weighted $\gamma$-power mean
$\left(\sum_{k \in \kappa} w_k c_k^\gamma\right)^{1/\gamma}$ converges to the weighted geometric
mean $\prod_{k \in \kappa} c_k^{w_k}$. -/
theorem tendsto_alphaBarycenterUnnorm_zero {κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) {c : κ → ℝ} (hc : ∀ k, 0 < c k) :
    Filter.Tendsto (fun γ : ℝ ↦ (∑ k, w.weights k * (c k) ^ γ) ^ γ⁻¹)
      (nhdsWithin 0 {0}ᶜ) (nhds (∏ k, (c k) ^ (w.weights k))) := by
  let g : ℝ → ℝ := fun γ ↦ ∑ k, w.weights k * (c k) ^ γ
  have hg0 : g 0 = 1 := by
    simp [g, w.sum_eq_one]
  have hderiv_g : HasDerivAt g (∑ k, w.weights k * Real.log (c k)) 0 :=
    hasDerivAt_weighted_rpow_zero w hc
  have hderiv_log :
      HasDerivAt (fun γ ↦ Real.log (g γ)) (∑ k, w.weights k * Real.log (c k)) 0 := by
    have hne : g 0 ≠ 0 := by rw [hg0]; exact one_ne_zero
    simpa [hg0] using hderiv_g.log hne
  have hslope :
      Filter.Tendsto (fun γ : ℝ ↦ γ⁻¹ • (Real.log (g (0 + γ)) - Real.log (g 0)))
        (nhdsWithin 0 {0}ᶜ) (nhds (∑ k, w.weights k * Real.log (c k))) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hderiv_log
  have hlog0 : Real.log (g 0) = 0 := by
    rw [hg0, Real.log_one]
  have hquot :
      Filter.Tendsto (fun γ : ℝ ↦ Real.log (g γ) * γ⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds (∑ k, w.weights k * Real.log (c k))) := by
    refine hslope.congr fun γ ↦ ?_
    simp [hlog0, smul_eq_mul, mul_comm]
  have hexp :
      Filter.Tendsto (fun γ : ℝ ↦ Real.exp (Real.log (g γ) * γ⁻¹))
        (nhdsWithin 0 {0}ᶜ) (nhds (Real.exp (∑ k, w.weights k * Real.log (c k)))) :=
    (Real.continuous_exp.continuousAt.tendsto).comp hquot
  have hlim_eq : Real.exp (∑ k, w.weights k * Real.log (c k)) = ∏ k, (c k) ^ (w.weights k) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Real.rpow_def_of_pos (hc k), mul_comm]
  rw [hlim_eq] at hexp
  refine hexp.congr fun γ ↦ ?_
  have hg_pos : 0 < g γ := w.sum_mul_pos fun k ↦ Real.rpow_pos_of_pos (hc k) γ
  exact (Real.rpow_def_of_pos hg_pos γ⁻¹).symm

/-- Pointwise convergence of `alphaBarycenterUnnorm` to `rklBarycenterDensityUnnorm` as
$\gamma \to 0$. -/
theorem tendsto_alphaBarycenterUnnorm_apply_zero {α κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) {p : κ → α → ℝ} {x : α} (hp : ∀ k, 0 < p k x) :
    Filter.Tendsto (fun γ : ℝ ↦ alphaBarycenterUnnorm w p γ x)
      (nhdsWithin 0 {0}ᶜ) (nhds (rklBarycenterDensityUnnorm w p x)) :=
  tendsto_alphaBarycenterUnnorm_zero w hp

/-! ### Power-Mixture Identity and Non-Gaussianity for $\alpha \ne 0$ -/

/-- General power-mixture identity for positive densities: raising `alphaBarycenterDensity` to the
power $\gamma \ne 0$ yields $(Z^\gamma)^{-1} \sum_k w_k p_k(x)^\gamma$. -/
theorem alphaBarycenterDensity_rpow_of_pos {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (w : SimplexWeights κ) {p : κ → α → ℝ} (μ : Measure α) {γ : ℝ} (hγ : γ ≠ 0) {x : α}
    (hp : ∀ k, 0 < p k x) (hZ : 0 < ∫ y, alphaBarycenterUnnorm w p γ y ∂μ) :
    (alphaBarycenterDensity w p γ μ x) ^ γ =
      ((∫ y, alphaBarycenterUnnorm w p γ y ∂μ) ^ γ)⁻¹ * ∑ k, w.weights k * (p k x) ^ γ := by
  let S : ℝ := ∑ k, w.weights k * (p k x) ^ γ
  have hS_pos : 0 < S := w.sum_mul_pos fun k ↦ Real.rpow_pos_of_pos (hp k) γ
  rw [alphaBarycenterDensity_apply, alphaBarycenterUnnorm_apply]
  change (S ^ γ⁻¹ / ∫ y, alphaBarycenterUnnorm w p γ y ∂μ) ^ γ = _
  rw [Real.div_rpow (Real.rpow_nonneg hS_pos.le _) hZ.le,
    Real.rpow_inv_rpow hS_pos.le hγ, div_eq_inv_mul]

/-- Power-mixture identity for mean-field Gaussian densities (Remark 1): when $Z > 0$ and
$\gamma \ne 0$, $(p^*_{D_\gamma}(x))^\gamma = Z^{-\gamma} \sum_{k \in \kappa} w_k p_k(x)^\gamma$. -/
theorem alphaBarycenterDensity_rpow {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) {γ : ℝ} (hγ : γ ≠ 0)
    (x : ι → ℝ)
    (hZ : 0 < ∫ y, alphaBarycenterUnnorm w (fun k ↦ (p k).pdfReal) γ y) :
    (alphaBarycenterDensity w (fun k ↦ (p k).pdfReal) γ volume x) ^ γ =
      ((∫ y, alphaBarycenterUnnorm w (fun k ↦ (p k).pdfReal) γ y) ^ γ)⁻¹ *
        ∑ k, w.weights k * ((p k).pdfReal x) ^ γ :=
  alphaBarycenterDensity_rpow_of_pos w volume hγ (fun k ↦ (p k).pdfReal_pos x) hZ

/-- Equal simplex weights $(1/2, 1/2)$ on two clients `Fin 2`. -/
@[expose] noncomputable def twoPointEqualWeights : SimplexWeights (Fin 2) where
  weights := fun _ ↦ (1 : ℝ) / 2
  nonneg := fun _ ↦ by norm_num
  sum_eq_one := by
    simp only [Fin.sum_univ_two]
    norm_num

@[simp]
theorem twoPointEqualWeights_weights (k : Fin 2) :
    twoPointEqualWeights.weights k = (1 : ℝ) / 2 :=
  rfl

/-- Two symmetric 1D unit-variance Gaussians $\mathcal{N}(-1, 1)$ and $\mathcal{N}(1, 1)$. -/
@[expose] def symmetricUnitGaussians : Fin 2 → MeanFieldGaussianParams (Fin 1) :=
  fun k ↦
    if k = 0 then MeanFieldGaussianParams.isotropic (fun _ ↦ -1) zero_lt_one
    else MeanFieldGaussianParams.isotropic (fun _ ↦ 1) zero_lt_one

@[simp]
theorem symmetricUnitGaussians_zero :
    symmetricUnitGaussians 0 = MeanFieldGaussianParams.isotropic (fun _ ↦ -1) zero_lt_one :=
  rfl

@[simp]
theorem symmetricUnitGaussians_one :
    symmetricUnitGaussians 1 = MeanFieldGaussianParams.isotropic (fun _ ↦ 1) zero_lt_one :=
  rfl

private theorem cosh_two_mul_eq_sq (y : ℝ) :
    Real.cosh (2 * y) = 2 * (Real.cosh y) ^ 2 - 1 := by
  have h1 : Real.cosh (2 * y) = (Real.exp (2 * y) + Real.exp (-(2 * y))) / 2 :=
    Real.cosh_eq (2 * y)
  have h2 : Real.cosh y = (Real.exp y + Real.exp (-y)) / 2 :=
    Real.cosh_eq y
  have he1 : Real.exp (2 * y) = (Real.exp y) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have he2 : Real.exp (-(2 * y)) = (Real.exp (-y)) ^ 2 := by
    have : -(2 * y) = -y + -y := by ring
    rw [this, Real.exp_add, sq]
  have hprod : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1, h2, he1, he2]
  linear_combination -hprod

private theorem eq_zero_of_cosh_two_mul_eq_pow_four {γ : ℝ}
    (h : Real.cosh (2 * γ) = (Real.cosh γ) ^ 4) : γ = 0 := by
  rw [cosh_two_mul_eq_sq] at h
  have hsq : ((Real.cosh γ) ^ 2 - 1) ^ 2 = 0 := by
    linear_combination -h
  have hsq0 : (Real.cosh γ) ^ 2 - 1 = 0 := sq_eq_zero_iff.mp hsq
  have hfac : (Real.cosh γ - 1) * (Real.cosh γ + 1) = 0 := by
    linear_combination hsq0
  have hpos : 0 < Real.cosh γ + 1 := by
    linarith [Real.cosh_pos γ]
  have hcosh1 : Real.cosh γ = 1 := by
    rcases mul_eq_zero.mp hfac with h0 | h0
    · linarith
    · linarith
  rw [Real.cosh_eq] at hcosh1
  have hexp_inv : Real.exp (-γ) = (Real.exp γ)⁻¹ := Real.exp_neg γ
  rw [hexp_inv] at hcosh1
  have hne : Real.exp γ ≠ 0 := (Real.exp_pos γ).ne'
  have hexp_sq : (Real.exp γ - 1) ^ 2 = 0 := by
    have hmul : Real.exp γ + (Real.exp γ)⁻¹ = 2 := by linarith
    have hmul' : Real.exp γ * (Real.exp γ + (Real.exp γ)⁻¹) = Real.exp γ * 2 :=
      congrArg (fun u ↦ Real.exp γ * u) hmul
    rw [mul_add, mul_inv_cancel₀ hne] at hmul'
    linear_combination hmul'
  have hexp1 : Real.exp γ = 1 := by
    have : Real.exp γ - 1 = 0 := sq_eq_zero_iff.mp hexp_sq
    linarith
  exact Real.exp_injective (hexp1.trans Real.exp_zero.symm)

private theorem two_point_unnorm_eval (γ t : ℝ) :
    ∑ k, twoPointEqualWeights.weights k *
      ((symmetricUnitGaussians k).pdfReal (fun _ : Fin 1 ↦ t)) ^ γ =
    ((√(2 * π))⁻¹ * Real.exp (-(t ^ 2 + 1) / 2)) ^ γ * Real.cosh (γ * t) := by
  let A : ℝ := (√(2 * π))⁻¹ * Real.exp (-(t ^ 2 + 1) / 2)
  have hA_pos : 0 < A := by positivity
  have hp0 : (symmetricUnitGaussians 0).pdfReal (fun _ : Fin 1 ↦ t) = A * Real.exp (-t) := by
    simp only [symmetricUnitGaussians_zero, MeanFieldGaussianParams.pdfReal_def,
      Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      ProbabilityTheory.gaussianPDFReal, MeanFieldGaussianParams.isotropic_mean,
      MeanFieldGaussianParams.coe_nnVar, MeanFieldGaussianParams.isotropic_var, mul_one, A]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hp1 : (symmetricUnitGaussians 1).pdfReal (fun _ : Fin 1 ↦ t) = A * Real.exp t := by
    simp only [symmetricUnitGaussians_one, MeanFieldGaussianParams.pdfReal_def,
      Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      ProbabilityTheory.gaussianPDFReal, MeanFieldGaussianParams.isotropic_mean,
      MeanFieldGaussianParams.coe_nnVar, MeanFieldGaussianParams.isotropic_var, mul_one, A]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [Fin.sum_univ_two, twoPointEqualWeights_weights, twoPointEqualWeights_weights, hp0, hp1]
  rw [Real.mul_rpow hA_pos.le (Real.exp_pos _).le,
    Real.mul_rpow hA_pos.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul, Real.cosh_eq]
  have hneg : -t * γ = -(γ * t) := by ring
  have hpos : t * γ = γ * t := by ring
  rw [hneg, hpos]
  ring

/-- Non-Gaussianity of the $\alpha$-barycenter for $\alpha \ne 0$ (Remark 1): for any
$\gamma \ne 0$, the $\gamma$-barycenter of $\mathcal{N}(-1, 1)$ and $\mathcal{N}(1, 1)$ with equal
weights $(1/2, 1/2)$ is not proportional to any 1D Gaussian density. -/
theorem not_isGaussian_alphaBarycenter_two_point {γ : ℝ} (hγ : γ ≠ 0) :
    ¬ ∃ (q : MeanFieldGaussianParams (Fin 1)) (C : ℝ), 0 < C ∧
      ∀ x : Fin 1 → ℝ,
        (∑ k, twoPointEqualWeights.weights k *
          ((symmetricUnitGaussians k).pdfReal x) ^ γ) ^ γ⁻¹ = C * q.pdfReal x := by
  rintro ⟨q, C, hC, hEq⟩
  let μ : ℝ := q.mean 0
  let v : ℝ := q.var 0
  have hv : 0 < v := q.var_pos 0
  let Q : ℝ → ℝ := fun t ↦
    γ * (Real.log C - Real.log (√(2 * π * v)) + Real.log (√(2 * π)) +
      (t ^ 2 + 1) / 2 - (t - μ) ^ 2 / (2 * v))
  have hlog_cosh : ∀ t : ℝ, Real.log (Real.cosh (γ * t)) = Q t := by
    intro t
    have hxt := hEq (fun _ : Fin 1 ↦ t)
    rw [two_point_unnorm_eval γ t] at hxt
    let A : ℝ := (√(2 * π))⁻¹ * Real.exp (-(t ^ 2 + 1) / 2)
    have hA_pos : 0 < A := by positivity
    have hL_pos : 0 < A ^ γ * Real.cosh (γ * t) :=
      mul_pos (Real.rpow_pos_of_pos hA_pos γ) (Real.cosh_pos _)
    have hpow := congrArg (fun u : ℝ ↦ u ^ γ) hxt
    rw [Real.rpow_inv_rpow hL_pos.le hγ,
      Real.mul_rpow hC.le (q.pdfReal_pos _).le] at hpow
    have hlog := congrArg Real.log hpow
    have hq_pos : 0 < q.pdfReal (fun _ : Fin 1 ↦ t) := q.pdfReal_pos _
    rw [Real.log_mul (Real.rpow_pos_of_pos hA_pos γ).ne' (Real.cosh_pos _).ne',
      Real.log_rpow hA_pos,
      Real.log_mul (Real.rpow_pos_of_pos hC γ).ne' (Real.rpow_pos_of_pos hq_pos γ).ne',
      Real.log_rpow hC, Real.log_rpow hq_pos] at hlog
    have hlogA : Real.log A = -Real.log (√(2 * π)) - (t ^ 2 + 1) / 2 := by
      rw [Real.log_mul (inv_ne_zero (by positivity)) (Real.exp_pos _).ne',
        Real.log_inv, Real.log_exp]
      ring
    have hlogq : Real.log (q.pdfReal (fun _ : Fin 1 ↦ t)) =
        -Real.log (√(2 * π * v)) - (t - μ) ^ 2 / (2 * v) := by
      simp only [MeanFieldGaussianParams.pdfReal_def, Finset.univ_unique,
        Fin.default_eq_zero, Finset.prod_singleton, ProbabilityTheory.gaussianPDFReal,
        MeanFieldGaussianParams.coe_nnVar, μ, v]
      rw [Real.log_mul (inv_ne_zero (by positivity)) (Real.exp_pos _).ne',
        Real.log_inv, Real.log_exp]
      ring
    rw [hlogA, hlogq] at hlog
    dsimp only [Q]
    linear_combination hlog
  have hQ_diff : Q 2 - 2 * Q 1 + Q 0 = Q 1 - 2 * Q 0 + Q (-1) := by
    dsimp only [Q]
    field_simp [hv.ne']
    ring
  have h0 := hlog_cosh 0
  have h1 := hlog_cosh 1
  have hm1 := hlog_cosh (-1)
  have h2 := hlog_cosh 2
  simp only [mul_zero, Real.cosh_zero, Real.log_one, mul_one, mul_neg,
    Real.cosh_neg] at h0 h1 hm1 h2
  have hlog2 : Real.log (Real.cosh (2 * γ)) = 4 * Real.log (Real.cosh γ) := by
    have : γ * 2 = 2 * γ := mul_comm γ 2
    rw [this] at h2
    linarith
  have hexp2 : Real.cosh (2 * γ) = (Real.cosh γ) ^ 4 := by
    have := congrArg Real.exp hlog2
    rw [Real.exp_log (Real.cosh_pos _), mul_comm 4, Real.exp_mul,
      Real.exp_log (Real.cosh_pos _)] at this
    exact_mod_cast this
  exact hγ (eq_zero_of_cosh_two_mul_eq_pow_four hexp2)

/-! ### Closure of Mean-Field Gaussians under Weighted Geometric Product (`RKLB`) -/

/-- Per-coordinate normalization factor $C_j > 0$ for the weighted geometric product of 1D
Gaussian densities along coordinate $j \in \iota$. -/
@[expose] noncomputable def rklCoordConst {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (j : ι) : ℝ :=
  let q := rklBarycenter w p
  let R := (∑ k, w.weights k * ((p k).var j)⁻¹ * ((p k).mean j) ^ 2) -
    (q.var j)⁻¹ * (q.mean j) ^ 2
  (∏ k, ((√(2 * π * (p k).var j))⁻¹) ^ (w.weights k)) *
    Real.exp (-R / 2) * √(2 * π * q.var j)

private theorem rklCoordConst_pos {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (j : ι) :
    0 < rklCoordConst w p j := by
  dsimp only [rklCoordConst]
  have hprod : 0 < ∏ k, ((√(2 * π * (p k).var j))⁻¹) ^ (w.weights k) := by
    refine Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos ?_ _
    have hv := (p k).var_pos j
    positivity
  have hq := (rklBarycenter w p).var_pos j
  positivity

private theorem rklCoord_quad_identity {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (j : ι) (y : ℝ) :
    ∑ k, w.weights k * ((p k).var j)⁻¹ * (y - (p k).mean j) ^ 2 =
      ((rklBarycenter w p).var j)⁻¹ * (y - (rklBarycenter w p).mean j) ^ 2 +
        ((∑ k, w.weights k * ((p k).var j)⁻¹ * ((p k).mean j) ^ 2) -
          ((rklBarycenter w p).var j)⁻¹ * ((rklBarycenter w p).mean j) ^ 2) := by
  have hvar : ((rklBarycenter w p).var j)⁻¹ = ∑ k, w.weights k * ((p k).var j)⁻¹ :=
    rklBarycenter_inv_var w p j
  have hmean : ((rklBarycenter w p).var j)⁻¹ * (rklBarycenter w p).mean j =
      ∑ k, w.weights k * ((p k).var j)⁻¹ * (p k).mean j := by
    rw [rklBarycenter_mean]
    have hv_ne : (rklBarycenter w p).var j ≠ 0 := ((rklBarycenter w p).var_pos j).ne'
    field_simp [hv_ne]
  have hexpand : ∑ k, w.weights k * ((p k).var j)⁻¹ * (y - (p k).mean j) ^ 2 =
      (∑ k, w.weights k * ((p k).var j)⁻¹) * y ^ 2 -
        2 * y * (∑ k, w.weights k * ((p k).var j)⁻¹ * (p k).mean j) +
        ∑ k, w.weights k * ((p k).var j)⁻¹ * ((p k).mean j) ^ 2 := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hexpand, ← hvar, ← hmean]
  ring

private theorem rklCoord_prod_rpow {ι κ : Type*} [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (j : ι) (y : ℝ) :
    ∏ k, (ProbabilityTheory.gaussianPDFReal ((p k).mean j) ((p k).nnVar j) y) ^ (w.weights k) =
      rklCoordConst w p j *
        ProbabilityTheory.gaussianPDFReal
          ((rklBarycenter w p).mean j) ((rklBarycenter w p).nnVar j) y := by
  have hfactor : ∀ k ∈ (Finset.univ : Finset κ),
      (ProbabilityTheory.gaussianPDFReal ((p k).mean j) ((p k).nnVar j) y) ^ (w.weights k) =
        ((√(2 * π * (p k).var j))⁻¹) ^ (w.weights k) *
          Real.exp (-(w.weights k * ((p k).var j)⁻¹ * (y - (p k).mean j) ^ 2) / 2) := by
    intro k _
    have hv := (p k).var_pos j
    simp only [ProbabilityTheory.gaussianPDFReal, MeanFieldGaussianParams.coe_nnVar]
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    field_simp [hv.ne']
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hsum_exp :
      (∑ k, -(w.weights k * ((p k).var j)⁻¹ * (y - (p k).mean j) ^ 2) / 2) =
        -(∑ k, w.weights k * ((p k).var j)⁻¹ * (y - (p k).mean j) ^ 2) / 2 := by
    simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [hsum_exp, rklCoord_quad_identity w p j y]
  let q := rklBarycenter w p
  have hq := q.var_pos j
  dsimp only [rklCoordConst]
  simp only [ProbabilityTheory.gaussianPDFReal, MeanFieldGaussianParams.coe_nnVar]
  have hsplit :
      -((q.var j)⁻¹ * (y - q.mean j) ^ 2 +
          ((∑ k, w.weights k * ((p k).var j)⁻¹ * ((p k).mean j) ^ 2) -
            (q.var j)⁻¹ * (q.mean j) ^ 2)) / 2 =
        -(((∑ k, w.weights k * ((p k).var j)⁻¹ * ((p k).mean j) ^ 2) -
            (q.var j)⁻¹ * (q.mean j) ^ 2)) / 2 +
          -(y - q.mean j) ^ 2 / (2 * q.var j) := by
    field_simp [hq.ne']
    ring
  rw [hsplit, Real.exp_add]
  have hcancel : √(2 * π * q.var j) * (√(2 * π * q.var j))⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  calc (∏ k, ((√(2 * π * (p k).var j))⁻¹) ^ (w.weights k)) *
        (Real.exp (-((∑ k, w.weights k * ((p k).var j)⁻¹ * ((p k).mean j) ^ 2) -
            (q.var j)⁻¹ * (q.mean j) ^ 2) / 2) *
          Real.exp (-(y - q.mean j) ^ 2 / (2 * q.var j)))
      = ((∏ k, ((√(2 * π * (p k).var j))⁻¹) ^ (w.weights k)) *
          Real.exp (-((∑ k, w.weights k * ((p k).var j)⁻¹ * ((p k).mean j) ^ 2) -
              (q.var j)⁻¹ * (q.mean j) ^ 2) / 2) *
          (√(2 * π * q.var j) * (√(2 * π * q.var j))⁻¹)) *
          Real.exp (-(y - q.mean j) ^ 2 / (2 * q.var j)) := by
          rw [hcancel, mul_one, mul_assoc]
    _ = ((∏ k, ((√(2 * π * (p k).var j))⁻¹) ^ (w.weights k)) *
          Real.exp (-((∑ k, w.weights k * ((p k).var j)⁻¹ * ((p k).mean j) ^ 2) -
              (q.var j)⁻¹ * (q.mean j) ^ 2) / 2) * √(2 * π * q.var j)) *
          ((√(2 * π * q.var j))⁻¹ * Real.exp (-(y - q.mean j) ^ 2 / (2 * q.var j))) := by
          ring

private theorem finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Normalization factor $C > 0$ relating the weighted geometric mean of mean-field Gaussian
densities $\prod_{k \in \kappa} p_k(x)^{w_k}$ to the `RKLB` Gaussian density. -/
@[expose] noncomputable def rklGaussianProdConst {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) : ℝ :=
  ∏ j : ι, rklCoordConst w p j

theorem rklGaussianProdConst_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) :
    rklGaussianProdConst w p = ∏ j : ι, rklCoordConst w p j :=
  rfl

theorem rklGaussianProdConst_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) :
    0 < rklGaussianProdConst w p :=
  Finset.prod_pos fun j _ ↦ rklCoordConst_pos w p j

/-- Explicit identity relating the weighted geometric product of mean-field Gaussian densities to
`(rklBarycenter w p).pdfReal`. -/
theorem weighted_prod_pdfReal_eq_rklBarycenter {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (x : ι → ℝ) :
    ∏ k, ((p k).pdfReal x) ^ (w.weights k) =
      rklGaussianProdConst w p * (rklBarycenter w p).pdfReal x := by
  have hk : ∀ k ∈ (Finset.univ : Finset κ),
      ((p k).pdfReal x) ^ (w.weights k) =
        ∏ j : ι,
          (ProbabilityTheory.gaussianPDFReal ((p k).mean j) ((p k).nnVar j) (x j)) ^
            (w.weights k) := by
    intro k _
    rw [MeanFieldGaussianParams.pdfReal_def]
    exact finset_prod_rpow_of_nonneg Finset.univ _ _ fun j _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  rw [Finset.prod_congr rfl hk, Finset.prod_comm]
  simp_rw [rklCoord_prod_rpow w p]
  rw [Finset.prod_mul_distrib, rklGaussianProdConst_def, MeanFieldGaussianParams.pdfReal_def]

/-- Closure of mean-field Gaussians under weighted geometric averaging (Remark 1): there exists a
strictly positive constant $C > 0$ such that $\prod_{k \in \kappa} p_k(x)^{w_k} =
C \cdot p_{\mathrm{RKL}}(x)$ for all $x \in \mathbb{R}^\iota$. -/
theorem exists_pos_weighted_prod_pdfReal_eq_rklBarycenter {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x : ι → ℝ, ∏ k, ((p k).pdfReal x) ^ (w.weights k) = C * (rklBarycenter w p).pdfReal x :=
  ⟨rklGaussianProdConst w p, rklGaussianProdConst_pos w p,
    weighted_prod_pdfReal_eq_rklBarycenter w p⟩

/-- The joint Lebesgue density `ψ.pdfReal` integrates to `1` on `ι → ℝ`. -/
theorem MeanFieldGaussianParams.integral_pdfReal_eq_one {ι : Type*} [Fintype ι]
    (ψ : MeanFieldGaussianParams ι) :
    ∫ x : ι → ℝ, ψ.pdfReal x = 1 := by
  simp_rw [MeanFieldGaussianParams.pdfReal_def]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_eq_one fun j _ ↦
    ProbabilityTheory.integral_gaussianPDFReal_eq_one (ψ.mean j) (ψ.nnVar_ne_zero j)

/-- With respect to any measure $\mu$ normalizing `(rklBarycenter w p).pdfReal` to total mass $1$,
the normalized weighted geometric mean density `rklBarycenterDensity` coincides everywhere with
`(rklBarycenter w p).pdfReal`. -/
theorem rklBarycenterDensity_gaussian_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (μ : Measure (ι → ℝ))
    (hnorm : ∫ y, (rklBarycenter w p).pdfReal y ∂μ = 1) (x : ι → ℝ) :
    rklBarycenterDensity w (fun k ↦ (p k).pdfReal) μ x = (rklBarycenter w p).pdfReal x := by
  have hC_pos := rklGaussianProdConst_pos w p
  have hunnorm :
      rklBarycenterDensityUnnorm w (fun k ↦ (p k).pdfReal) =
        fun y ↦ rklGaussianProdConst w p * (rklBarycenter w p).pdfReal y := by
    ext y
    exact weighted_prod_pdfReal_eq_rklBarycenter w p y
  rw [rklBarycenterDensity_apply, hunnorm, integral_const_mul, hnorm, mul_one]
  exact mul_div_cancel_left₀ _ hC_pos.ne'

/-- With respect to Lebesgue `volume` on `ι → ℝ`, the normalized weighted geometric mean density
`rklBarycenterDensity` of mean-field Gaussian densities equals `(rklBarycenter w p).pdfReal`
everywhere. -/
theorem rklBarycenterDensity_gaussian_volume_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : SimplexWeights κ) (p : κ → MeanFieldGaussianParams ι) (x : ι → ℝ) :
    rklBarycenterDensity w (fun k ↦ (p k).pdfReal) volume x = (rklBarycenter w p).pdfReal x :=
  rklBarycenterDensity_gaussian_eq w p volume (rklBarycenter w p).integral_pdfReal_eq_one x

end

end Papers.arxiv_2412_11646
