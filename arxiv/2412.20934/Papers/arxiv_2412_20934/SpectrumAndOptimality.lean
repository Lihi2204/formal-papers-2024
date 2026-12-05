module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Optimal Diffusion
   Processes", arXiv:2412.20934 (v1), https://arxiv.org/abs/2412.20934, DOI:
   https://doi.org/10.1109/LCSYS.2018.2843172. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2412_20934.DomainsAndDensities

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Reversible Diffusions, Sturm–Liouville Spectrum, and Optimality Conditions

This module formalizes the reversible diffusion, Sturm–Liouville spectral, Rayleigh variational,
and Euler–Lagrange / Appendix A algebraic derivations of Saber Jafarizadeh, "Optimal Diffusion
Processes" (`arXiv:2412.20934v1`, `Diffusion_Process_ArXiv_Format.tex`, Sections 2–4 and
Appendix A), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Reversible one-dimensional diffusions and detailed balance**: `varianceFn`,
   `IsReversibleDiffusionOn`, `averageVariance`, automatic boundary flux vanishing at $\pm\infty$,
   the detailed-balance drift formula, zero mean drift, and the symmetric divergence-form
   identity for `ProbabilityTheory.itoGenerator`.
2. **Sturm–Liouville eigenpairs and Rayleigh spectral gap**: `IsSturmLiouvilleEigenpair`,
   `IsGeneratorEigenpair`, equivalence of generator and Sturm–Liouville eigenpairs, the ground
   state $(\lambda_0 = 0, \phi_0 = 1)$, integration-by-parts energy identity,
   `IsAdmissibleTestFn`, `rayleighQuotient`, and `spectralGap`.
3. **Euler–Lagrange and Appendix A optimality derivations**: vanishing of the mean-zero Lagrange
   multiplier $\gamma = 0$, affine structure $\phi_1(x) = \sqrt{\nu}\,x + c$, proportionality
   $\mu(x) = (-\lambda_1 / \sqrt{\nu})\,\phi_1(x)$, eigenvalue energy relation
   $\lambda_1 = \nu\,\widehat{\sigma}^2 / 2$, and closed-form determination of $\nu$, $c$,
   $\phi_1(x)$, $\lambda_1$, and $\mu(x)$.

## Main declarations

* `Papers.arxiv_2412_20934.varianceFn`, `Papers.arxiv_2412_20934.IsReversibleDiffusionOn`,
  `Papers.arxiv_2412_20934.averageVariance`,
  `Papers.arxiv_2412_20934.drift_eq_detailedBalance_deriv`,
  `Papers.arxiv_2412_20934.integral_drift_mul_density_eq_zero`,
  `Papers.arxiv_2412_20934.itoGenerator_eq_divergence_form`: reversible diffusions, detailed
  balance, and symmetric generator divergence form.
* `Papers.arxiv_2412_20934.IsSturmLiouvilleEigenpair`,
  `Papers.arxiv_2412_20934.IsGeneratorEigenpair`,
  `Papers.arxiv_2412_20934.IsAdmissibleTestFn`, `Papers.arxiv_2412_20934.rayleighQuotient`,
  `Papers.arxiv_2412_20934.spectralGap`: Sturm–Liouville spectral formulation and Rayleigh
  variational characterization.
* `Papers.arxiv_2412_20934.eulerLagrange_multiplier_eq_zero`,
  `Papers.arxiv_2412_20934.optimal_eigenfn_eq`, `Papers.arxiv_2412_20934.optimal_drift_eq`,
  `Papers.arxiv_2412_20934.optimal_eigenvalue_eq`: Euler–Lagrange and Appendix A optimality
  identities.

## Source correspondence

Corresponds to `Diffusion_Process_ArXiv_Format.tex`
(`arXiv:2412.20934v1`):
* Section 2.1:
  `IsReversibleDiffusionOn.detailed_balance`, `drift_eq_detailedBalance_deriv`,
  `integral_drift_mul_density_eq_zero`, and `itoGenerator_eq_divergence_form`.
* Section 2.1: `IsSturmLiouvilleEigenpair`, `IsGeneratorEigenpair`,
  `isSturmLiouvilleEigenpair_of_isGeneratorEigenpair`,
  `isGeneratorEigenpair_of_isSturmLiouvilleEigenpair`, `isSturmLiouvilleEigenpair_groundState`,
  and `isGeneratorEigenpair_groundState`.
* Section 3: `averageVariance`, `integral_neg_mul_deriv_flux_eq_energy`,
  `IsAdmissibleTestFn`, `rayleighQuotient`, `spectralGap`, `rayleighQuotient_nonneg`,
  `spectralGap_nonneg`, `spectralGap_le_rayleighQuotient`, and
  `rayleighQuotient_eq_eigenvalue_of_isSturmLiouvilleEigenpair`.
* Section 3:
  `eulerLagrange_multiplier_eq_zero`, `optimal_eigenfn_eq_affine_of_deriv_eq_sqrt`,
  `optimal_drift_eq_mul_eigenfn`, and `eigenvalue_eq_nu_mul_averageVariance`.
* Section 4 & Appendix A: `affine_orthogonality_eq`, `affine_normalization_eq`,
  `optimal_nu_and_const_eq`, `optimal_eigenfn_eq`, `optimal_eigenvalue_eq`, `optimal_drift_eq`,
  and `integral_optimal_drift_mul_density_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2412_20934

section ReversibleDiffusionsAndSpectrum

/-- Diffusion variance function $\frac{1}{2}\sigma^2(x)$ associated with volatility $\sigma$. -/
noncomputable def varianceFn (σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * σ x ^ 2

/-- Definitional function equality for `varianceFn`. -/
lemma varianceFn_def (σ : ℝ → ℝ) :
    varianceFn σ = fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 := rfl

/-- Pointwise evaluation of `varianceFn`. -/
@[simp, grind =] lemma varianceFn_apply (σ : ℝ → ℝ) (x : ℝ) :
    varianceFn σ x = (1 / 2 : ℝ) * σ x ^ 2 := rfl

/-- Time-homogeneous reversible one-dimensional diffusion process on $(x_1, x_2)$ with drift
$\mu$, volatility $\sigma$, and stationary density $\pi$. -/
structure IsReversibleDiffusionOn (x₁ x₂ : EReal) (μ σ π : ℝ → ℝ) : Prop where
  /-- The stationary density $\pi$ on $(x_1, x_2)$. -/
  stationary : IsStationaryDensityOn x₁ x₂ π
  /-- Continuity of the volatility $\sigma$ on $(x_1, x_2)$. -/
  continuousOn_sigma : ContinuousOn σ (openInterval x₁ x₂)
  /-- Integrability of the weighted variance $\frac{1}{2}\sigma^2(x)\pi(x)$ on $(x_1, x_2)$. -/
  integrableOn_variance : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x) (openInterval x₁ x₂)
  /-- Detailed-balance identity $\frac{\mathrm{d}}{\mathrm{d}x}(\frac{1}{2}\sigma^2\pi)(x)
  = \mu(x)\pi(x)$ on $(x_1, x_2)$. -/
  detailed_balance :
    ∀ x ∈ openInterval x₁ x₂, HasDerivAt (fun y ↦ (1 / 2 : ℝ) * σ y ^ 2 * π y) (μ x * π x) x
  /-- Vanishing of the boundary probability flux at the left endpoint $x_1^+$. -/
  tendsto_right_zero :
    Tendsto (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x) (rightFilter x₁) (nhds 0)
  /-- Vanishing of the boundary probability flux at the right endpoint $x_2^-$. -/
  tendsto_left_zero :
    Tendsto (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x) (leftFilter x₂) (nhds 0)

/-- Logical equivalence unfolding `IsReversibleDiffusionOn`. -/
lemma isReversibleDiffusionOn_iff (x₁ x₂ : EReal) (μ σ π : ℝ → ℝ) :
    IsReversibleDiffusionOn x₁ x₂ μ σ π ↔
      IsStationaryDensityOn x₁ x₂ π ∧ ContinuousOn σ (openInterval x₁ x₂) ∧
        IntegrableOn (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x) (openInterval x₁ x₂) ∧
        (∀ x ∈ openInterval x₁ x₂,
          HasDerivAt (fun y ↦ (1 / 2 : ℝ) * σ y ^ 2 * π y) (μ x * π x) x) ∧
        Tendsto (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x) (rightFilter x₁) (nhds 0) ∧
        Tendsto (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x) (leftFilter x₂) (nhds 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Automatic boundary vanishing at `leftFilter ⊤` ($+\infty$) when `f` and `f'` are integrable. -/
theorem tendsto_zero_leftFilter_top_of_hasDerivAt_integrable {a : ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ioi a, HasDerivAt f (f' x) x)
    (hf : IntegrableOn f (Set.Ioi a)) (hf' : IntegrableOn f' (Set.Ioi a)) :
    Tendsto f (leftFilter ⊤) (nhds 0) := by
  rw [leftFilter_top]
  exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv hf' hf

/-- Automatic boundary vanishing at `rightFilter ⊥` ($-\infty$) when `f` and `f'` are integrable. -/
theorem tendsto_zero_rightFilter_bot_of_hasDerivAt_integrable {b : ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Iio b, HasDerivAt f (f' x) x)
    (hf : IntegrableOn f (Set.Iio b)) (hf' : IntegrableOn f' (Set.Iio b)) :
    Tendsto f (rightFilter ⊥) (nhds 0) := by
  rw [rightFilter_bot]
  have hsub : Set.Iic (b - 1) ⊆ Set.Iio b :=
    fun x hx ↦ lt_of_le_of_lt (Set.mem_Iic.mp hx) (sub_one_lt b)
  exact tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := b - 1)
    (fun x hx ↦ hderiv x (hsub hx)) (hf'.mono_set hsub) (hf.mono_set hsub)

/-- Average variance $\frac{1}{2}\widehat{\sigma}^2 =
\int_{x_1}^{x_2} \frac{1}{2}\sigma^2(x)\pi(x)\,\mathrm{d}x$ of a diffusion process. -/
noncomputable def averageVariance (x₁ x₂ : EReal) (σ π : ℝ → ℝ) : ℝ :=
  ∫ x in openInterval x₁ x₂, (1 / 2 : ℝ) * σ x ^ 2 * π x

/-- Definitional equation for `averageVariance`. -/
lemma averageVariance_def (x₁ x₂ : EReal) (σ π : ℝ → ℝ) :
    averageVariance x₁ x₂ σ π = ∫ x in openInterval x₁ x₂, (1 / 2 : ℝ) * σ x ^ 2 * π x := rfl

/-- Nonnegativity of `averageVariance` for any stationary density $\pi$. -/
theorem averageVariance_nonneg {x₁ x₂ : EReal} {σ π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    0 ≤ averageVariance x₁ x₂ σ π := by
  rw [averageVariance_def]
  exact setIntegral_nonneg (measurableSet_openInterval x₁ x₂) fun x hx ↦
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hπ.pos_on x hx).le

/-- Detailed-balance drift formula: for a reversible diffusion on $(x_1, x_2)$,
$\mu(x) = \frac{1}{2\pi(x)} \frac{\mathrm{d}}{\mathrm{d}x}(\sigma^2(x)\pi(x))$ for every
$x \in (x_1, x_2)$. -/
theorem drift_eq_detailedBalance_deriv {x₁ x₂ : EReal} {μ σ π : ℝ → ℝ} {x : ℝ}
    (h : IsReversibleDiffusionOn x₁ x₂ μ σ π) (hx : x ∈ openInterval x₁ x₂) :
    μ x = (1 / (2 * π x)) * deriv (fun y ↦ σ y ^ 2 * π y) x := by
  have hd : HasDerivAt (fun y ↦ σ y ^ 2 * π y) (2 * (μ x * π x)) x := by
    have hfun : (fun y ↦ σ y ^ 2 * π y) = fun y ↦ 2 * ((1 / 2 : ℝ) * σ y ^ 2 * π y) := by
      ext y; ring
    rw [hfun]; exact (h.detailed_balance x hx).const_mul 2
  rw [hd.deriv]
  have hpi : π x ≠ 0 := (h.stationary.pos_on x hx).ne'
  field_simp [hpi]

/-- Zero mean drift under the stationary density: for a reversible diffusion on $(x_1, x_2)$
with integrable $\mu \pi$, $\int_{x_1}^{x_2} \mu(x)\pi(x)\,\mathrm{d}x = 0$. -/
theorem integral_drift_mul_density_eq_zero {x₁ x₂ : EReal} {μ σ π : ℝ → ℝ}
    (h : IsReversibleDiffusionOn x₁ x₂ μ σ π)
    (hint : IntegrableOn (fun x ↦ μ x * π x) (openInterval x₁ x₂)) :
    ∫ x in openInterval x₁ x₂, μ x * π x = 0 := by
  rw [integral_openInterval_of_hasDerivAt_of_tendsto h.stationary.lt h.detailed_balance hint
    h.tendsto_right_zero h.tendsto_left_zero, sub_self]

/-- Symmetric Sturm–Liouville divergence-form identity for the Itô diffusion generator:
$(L_{\mu,\sigma} \phi)(x) =
\frac{1}{2\pi(x)} \frac{\mathrm{d}}{\mathrm{d}x}(\sigma^2(x)\pi(x)\phi'(x))$. -/
theorem itoGenerator_eq_divergence_form {x₁ x₂ : EReal} {μ σ π φ : ℝ → ℝ} {x : ℝ}
    (h : IsReversibleDiffusionOn x₁ x₂ μ σ π) (hx : x ∈ openInterval x₁ x₂)
    (hφ : DifferentiableAt ℝ (deriv φ) x) :
    ProbabilityTheory.itoGenerator μ σ φ x =
      (1 / (2 * π x)) * deriv (fun y ↦ σ y ^ 2 * π y * deriv φ y) x := by
  have hd_w : HasDerivAt (fun y ↦ σ y ^ 2 * π y) (2 * (μ x * π x)) x := by
    have hfun : (fun y ↦ σ y ^ 2 * π y) = fun y ↦ 2 * ((1 / 2 : ℝ) * σ y ^ 2 * π y) := by
      ext y; ring
    rw [hfun]; exact (h.detailed_balance x hx).const_mul 2
  have hd_prod : HasDerivAt (fun y ↦ σ y ^ 2 * π y * deriv φ y)
      ((2 * (μ x * π x)) * deriv φ x + (σ x ^ 2 * π x) * deriv (deriv φ) x) x := by
    simpa [Pi.mul_def] using hd_w.mul hφ.hasDerivAt
  rw [hd_prod.deriv, ProbabilityTheory.itoGenerator_apply]
  have hpi : π x ≠ 0 := (h.stationary.pos_on x hx).ne'
  field_simp [hpi]

/-- Sturm–Liouville eigenpair $(\lambda, \phi)$ on $(x_1, x_2)$ satisfying
$\frac{1}{2}\frac{\mathrm{d}}{\mathrm{d}x}(\sigma^2(x)\pi(x)\phi'(x)) + \lambda\pi(x)\phi(x) = 0$
together with self-adjoint boundary flux vanishing and finite $L^2(\pi)$ and Dirichlet norms. -/
structure IsSturmLiouvilleEigenpair (x₁ x₂ : EReal) (σ π : ℝ → ℝ) (lam : ℝ) (φ : ℝ → ℝ) : Prop
    where
  /-- Differentiability of $\phi$ on $(x_1, x_2)$. -/
  differentiableOn_phi : ∀ x ∈ openInterval x₁ x₂, DifferentiableAt ℝ φ x
  /-- Sturm–Liouville differential equation on $(x_1, x_2)$. -/
  ode : ∀ x ∈ openInterval x₁ x₂,
    HasDerivAt (fun y ↦ (1 / 2 : ℝ) * σ y ^ 2 * π y * deriv φ y) (-lam * π x * φ x) x
  /-- Boundary flux vanishing at $x_1^+$. -/
  tendsto_right_zero :
    Tendsto (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ x) (rightFilter x₁) (nhds 0)
  /-- Boundary flux vanishing at $x_2^-$. -/
  tendsto_left_zero :
    Tendsto (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ x) (leftFilter x₂) (nhds 0)
  /-- Lagrange boundary bracket vanishing at $x_1^+$. -/
  tendsto_mul_right_zero :
    Tendsto (fun x ↦ φ x * ((1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ x)) (rightFilter x₁) (nhds 0)
  /-- Lagrange boundary bracket vanishing at $x_2^-$. -/
  tendsto_mul_left_zero :
    Tendsto (fun x ↦ φ x * ((1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ x)) (leftFilter x₂) (nhds 0)
  /-- Square-integrability of $\phi$ with respect to $\pi$ on $(x_1, x_2)$. -/
  integrableOn_sq : IntegrableOn (fun x ↦ π x * φ x ^ 2) (openInterval x₁ x₂)
  /-- Integrability of the Dirichlet energy on $(x_1, x_2)$. -/
  integrableOn_energy :
    IntegrableOn (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ x ^ 2) (openInterval x₁ x₂)
  /-- Nonvanishing of $\phi$ at some interior point of $(x_1, x_2)$. -/
  nontrivial : ∃ x ∈ openInterval x₁ x₂, φ x ≠ 0

/-- Generator eigenpair $(\lambda, \phi)$ on $(x_1, x_2)$ satisfying
$(L_{\mu,\sigma}\phi)(x) = -\lambda \phi(x)$ with boundary flux vanishing and finite $L^2(\pi)$
and Dirichlet norms. -/
structure IsGeneratorEigenpair (x₁ x₂ : EReal) (μ σ π : ℝ → ℝ) (lam : ℝ) (φ : ℝ → ℝ) : Prop
    where
  /-- Differentiability of $\phi$ on $(x_1, x_2)$. -/
  differentiableOn_phi : ∀ x ∈ openInterval x₁ x₂, DifferentiableAt ℝ φ x
  /-- Differentiability of $\phi'$ on $(x_1, x_2)$. -/
  differentiableOn_deriv_phi : ∀ x ∈ openInterval x₁ x₂, DifferentiableAt ℝ (deriv φ) x
  /-- Generator eigenvalue equation $(L_{\mu,\sigma}\phi)(x) = -\lambda \phi(x)$ on $(x_1, x_2)$. -/
  eigen_eq : ∀ x ∈ openInterval x₁ x₂, ProbabilityTheory.itoGenerator μ σ φ x = -lam * φ x
  /-- Boundary flux vanishing at $x_1^+$. -/
  tendsto_right_zero :
    Tendsto (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ x) (rightFilter x₁) (nhds 0)
  /-- Boundary flux vanishing at $x_2^-$. -/
  tendsto_left_zero :
    Tendsto (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ x) (leftFilter x₂) (nhds 0)
  /-- Lagrange boundary bracket vanishing at $x_1^+$. -/
  tendsto_mul_right_zero :
    Tendsto (fun x ↦ φ x * ((1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ x)) (rightFilter x₁) (nhds 0)
  /-- Lagrange boundary bracket vanishing at $x_2^-$. -/
  tendsto_mul_left_zero :
    Tendsto (fun x ↦ φ x * ((1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ x)) (leftFilter x₂) (nhds 0)
  /-- Square-integrability of $\phi$ with respect to $\pi$ on $(x_1, x_2)$. -/
  integrableOn_sq : IntegrableOn (fun x ↦ π x * φ x ^ 2) (openInterval x₁ x₂)
  /-- Integrability of the Dirichlet energy on $(x_1, x_2)$. -/
  integrableOn_energy :
    IntegrableOn (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ x ^ 2) (openInterval x₁ x₂)
  /-- Nonvanishing of $\phi$ at some interior point of $(x_1, x_2)$. -/
  nontrivial : ∃ x ∈ openInterval x₁ x₂, φ x ≠ 0

/-- Every `IsGeneratorEigenpair` of a reversible diffusion is a `IsSturmLiouvilleEigenpair`. -/
theorem isSturmLiouvilleEigenpair_of_isGeneratorEigenpair {x₁ x₂ : EReal}
    {μ σ π φ : ℝ → ℝ} {lam : ℝ}
    (h : IsReversibleDiffusionOn x₁ x₂ μ σ π)
    (heig : IsGeneratorEigenpair x₁ x₂ μ σ π lam φ) :
    IsSturmLiouvilleEigenpair x₁ x₂ σ π lam φ where
  differentiableOn_phi := heig.differentiableOn_phi
  ode := fun x hx ↦ by
    have hd_prod := (h.detailed_balance x hx).mul (heig.differentiableOn_deriv_phi x hx).hasDerivAt
    have hgen := heig.eigen_eq x hx
    rw [ProbabilityTheory.itoGenerator_apply] at hgen
    have heq : (μ x * π x) * deriv φ x +
        ((1 / 2 : ℝ) * σ x ^ 2 * π x) * deriv (deriv φ) x = -lam * π x * φ x := by
      calc (μ x * π x) * deriv φ x + ((1 / 2 : ℝ) * σ x ^ 2 * π x) * deriv (deriv φ) x
          = π x * (μ x * deriv φ x + (1 / 2 : ℝ) * σ x ^ 2 * deriv (deriv φ) x) := by ring
        _ = π x * (-lam * φ x) := by rw [hgen]
        _ = -lam * π x * φ x := by ring
    rwa [heq] at hd_prod
  tendsto_right_zero := heig.tendsto_right_zero
  tendsto_left_zero := heig.tendsto_left_zero
  tendsto_mul_right_zero := heig.tendsto_mul_right_zero
  tendsto_mul_left_zero := heig.tendsto_mul_left_zero
  integrableOn_sq := heig.integrableOn_sq
  integrableOn_energy := heig.integrableOn_energy
  nontrivial := heig.nontrivial

/-- Conversely, every `IsSturmLiouvilleEigenpair` of a reversible diffusion whose derivative is
differentiable on $(x_1, x_2)$ is a `IsGeneratorEigenpair`. -/
theorem isGeneratorEigenpair_of_isSturmLiouvilleEigenpair {x₁ x₂ : EReal}
    {μ σ π φ : ℝ → ℝ} {lam : ℝ}
    (h : IsReversibleDiffusionOn x₁ x₂ μ σ π)
    (heig : IsSturmLiouvilleEigenpair x₁ x₂ σ π lam φ)
    (hφ₂ : ∀ x ∈ openInterval x₁ x₂, DifferentiableAt ℝ (deriv φ) x) :
    IsGeneratorEigenpair x₁ x₂ μ σ π lam φ where
  differentiableOn_phi := heig.differentiableOn_phi
  differentiableOn_deriv_phi := hφ₂
  eigen_eq := fun x hx ↦ by
    have huniq := ((h.detailed_balance x hx).mul (hφ₂ x hx).hasDerivAt).unique (heig.ode x hx)
    rw [ProbabilityTheory.itoGenerator_apply]
    have hpi : π x ≠ 0 := (h.stationary.pos_on x hx).ne'
    have hmul : π x * (μ x * deriv φ x + (1 / 2 : ℝ) * σ x ^ 2 * deriv (deriv φ) x) =
        π x * (-lam * φ x) := by
      calc π x * (μ x * deriv φ x + (1 / 2 : ℝ) * σ x ^ 2 * deriv (deriv φ) x)
          = (μ x * π x) * deriv φ x +
            ((1 / 2 : ℝ) * σ x ^ 2 * π x) * deriv (deriv φ) x := by ring
        _ = -lam * π x * φ x := huniq
        _ = π x * (-lam * φ x) := by ring
    exact mul_left_cancel₀ hpi hmul
  tendsto_right_zero := heig.tendsto_right_zero
  tendsto_left_zero := heig.tendsto_left_zero
  tendsto_mul_right_zero := heig.tendsto_mul_right_zero
  tendsto_mul_left_zero := heig.tendsto_mul_left_zero
  integrableOn_sq := heig.integrableOn_sq
  integrableOn_energy := heig.integrableOn_energy
  nontrivial := heig.nontrivial

/-- Ground state $(\lambda_0 = 0, \phi_0 \equiv 1)$ as a Sturm–Liouville eigenpair. -/
theorem isSturmLiouvilleEigenpair_groundState {x₁ x₂ : EReal} {σ π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    IsSturmLiouvilleEigenpair x₁ x₂ σ π 0 (fun _ ↦ 1) where
  differentiableOn_phi := fun _ _ ↦ differentiableAt_const 1
  ode := fun x _ ↦ by
    have hd : (fun y : ℝ ↦ (1 / 2 : ℝ) * σ y ^ 2 * π y * deriv (fun _ : ℝ ↦ (1 : ℝ)) y) =
        fun _ ↦ 0 := by ext y; simp
    rw [hd]; simpa using hasDerivAt_const x (0 : ℝ)
  tendsto_right_zero := by
    have hd : (fun x : ℝ ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv (fun _ : ℝ ↦ (1 : ℝ)) x) =
        fun _ ↦ 0 := by ext x; simp
    rw [hd]; exact tendsto_const_nhds
  tendsto_left_zero := by
    have hd : (fun x : ℝ ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv (fun _ : ℝ ↦ (1 : ℝ)) x) =
        fun _ ↦ 0 := by ext x; simp
    rw [hd]; exact tendsto_const_nhds
  tendsto_mul_right_zero := by
    have hd : (fun x : ℝ ↦
        (1 : ℝ) * ((1 / 2 : ℝ) * σ x ^ 2 * π x * deriv (fun _ : ℝ ↦ (1 : ℝ)) x)) =
        fun _ ↦ 0 := by ext x; simp
    rw [hd]; exact tendsto_const_nhds
  tendsto_mul_left_zero := by
    have hd : (fun x : ℝ ↦
        (1 : ℝ) * ((1 / 2 : ℝ) * σ x ^ 2 * π x * deriv (fun _ : ℝ ↦ (1 : ℝ)) x)) =
        fun _ ↦ 0 := by ext x; simp
    rw [hd]; exact tendsto_const_nhds
  integrableOn_sq := by simpa using hπ.integrableOn_pi
  integrableOn_energy := by
    have hd : (fun x : ℝ ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv (fun _ : ℝ ↦ (1 : ℝ)) x ^ 2) =
        fun _ ↦ 0 := by ext x; simp
    rw [hd]; exact integrableOn_zero
  nontrivial := by obtain ⟨x, hx⟩ := nonempty_openInterval hπ.lt; exact ⟨x, hx, one_ne_zero⟩

/-- Ground state $(\lambda_0 = 0, \phi_0 \equiv 1)$ as a generator eigenpair. -/
theorem isGeneratorEigenpair_groundState {x₁ x₂ : EReal} {μ σ π : ℝ → ℝ}
    (h : IsReversibleDiffusionOn x₁ x₂ μ σ π) :
    IsGeneratorEigenpair x₁ x₂ μ σ π 0 (fun _ ↦ 1) :=
  isGeneratorEigenpair_of_isSturmLiouvilleEigenpair h
    (isSturmLiouvilleEigenpair_groundState h.stationary) fun x _ ↦ by
      have hd : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by ext y; simp
      rw [hd]; exact differentiableAt_const 0

/-- Integration-by-parts Dirichlet energy identity on $(x_1, x_2)$:
$-\int_{x_1}^{x_2} Q(x) \frac{\mathrm{d}}{\mathrm{d}x}(\frac{1}{2}\sigma^2(x)\pi(x)Q'(x))\,
\mathrm{d}x = \int_{x_1}^{x_2} \frac{1}{2}\sigma^2(x)\pi(x)(Q'(x))^2\,\mathrm{d}x$. -/
theorem integral_neg_mul_deriv_flux_eq_energy {x₁ x₂ : EReal} {σ π Q J' : ℝ → ℝ}
    (hx : x₁ < x₂)
    (hQ : ∀ x ∈ openInterval x₁ x₂, DifferentiableAt ℝ Q x)
    (hJ : ∀ x ∈ openInterval x₁ x₂,
      HasDerivAt (fun y ↦ (1 / 2 : ℝ) * σ y ^ 2 * π y * deriv Q y) (J' x) x)
    (hint₁ : IntegrableOn (fun x ↦ Q x * J' x) (openInterval x₁ x₂))
    (hint₂ : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x ^ 2)
      (openInterval x₁ x₂))
    (hlim₁ : Tendsto (fun x ↦ Q x * ((1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x))
      (rightFilter x₁) (nhds 0))
    (hlim₂ : Tendsto (fun x ↦ Q x * ((1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x))
      (leftFilter x₂) (nhds 0)) :
    -∫ x in openInterval x₁ x₂, Q x * J' x =
      ∫ x in openInterval x₁ x₂, (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x ^ 2 := by
  have hprod : ∀ x ∈ openInterval x₁ x₂,
      HasDerivAt (fun y ↦ Q y * ((1 / 2 : ℝ) * σ y ^ 2 * π y * deriv Q y))
        ((1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x ^ 2 + Q x * J' x) x := by
    intro x hx'
    have hm := (hQ x hx').hasDerivAt.mul (hJ x hx')
    have heq : deriv Q x * ((1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x) + Q x * J' x =
        (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x ^ 2 + Q x * J' x := by ring
    rwa [heq] at hm
  have hftc := integral_openInterval_of_hasDerivAt_of_tendsto hx hprod (hint₂.add hint₁)
    hlim₁ hlim₂
  have hsum : (∫ x in openInterval x₁ x₂, (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x ^ 2 + Q x * J' x)
      = (∫ x in openInterval x₁ x₂, (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x ^ 2) +
        (∫ x in openInterval x₁ x₂, Q x * J' x) :=
    integral_add hint₂ hint₁
  linarith

/-- Admissible test function $Q$ in the Rayleigh variational principle for $\lambda_1$. -/
structure IsAdmissibleTestFn (x₁ x₂ : EReal) (σ π Q : ℝ → ℝ) : Prop where
  /-- Differentiability of $Q$ on $(x_1, x_2)$. -/
  differentiableOn_test : ∀ x ∈ openInterval x₁ x₂, DifferentiableAt ℝ Q x
  /-- Integrability of $\pi Q$ on $(x_1, x_2)$. -/
  integrableOn_mul : IntegrableOn (fun x ↦ π x * Q x) (openInterval x₁ x₂)
  /-- Integrability of $\pi Q^2$ on $(x_1, x_2)$. -/
  integrableOn_sq : IntegrableOn (fun x ↦ π x * Q x ^ 2) (openInterval x₁ x₂)
  /-- Integrability of the Dirichlet energy on $(x_1, x_2)$. -/
  integrableOn_energy :
    IntegrableOn (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x ^ 2) (openInterval x₁ x₂)
  /-- Unit $L^2(\pi)$ norm $\int_{x_1}^{x_2} \pi(x) Q(x)^2\,\mathrm{d}x = 1$. -/
  integral_sq_eq_one : ∫ x in openInterval x₁ x₂, π x * Q x ^ 2 = 1
  /-- Orthogonality to constants $\int_{x_1}^{x_2} \pi(x) Q(x)\,\mathrm{d}x = 0$. -/
  integral_mul_eq_zero : ∫ x in openInterval x₁ x₂, π x * Q x = 0
  /-- Boundary flux vanishing at $x_1^+$. -/
  tendsto_right_zero :
    Tendsto (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x) (rightFilter x₁) (nhds 0)
  /-- Boundary flux vanishing at $x_2^-$. -/
  tendsto_left_zero :
    Tendsto (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x) (leftFilter x₂) (nhds 0)

/-- Rayleigh quotient $\mathcal{R}(Q) = \frac{\int_{x_1}^{x_2} \frac{1}{2}\sigma^2\pi (Q')^2}
{\int_{x_1}^{x_2} \pi Q^2}$ on $(x_1, x_2)$. -/
noncomputable def rayleighQuotient (x₁ x₂ : EReal) (σ π Q : ℝ → ℝ) : ℝ :=
  (∫ x in openInterval x₁ x₂, (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x ^ 2) /
    (∫ x in openInterval x₁ x₂, π x * Q x ^ 2)

/-- Definitional equation for `rayleighQuotient`. -/
lemma rayleighQuotient_def (x₁ x₂ : EReal) (σ π Q : ℝ → ℝ) :
    rayleighQuotient x₁ x₂ σ π Q =
      (∫ x in openInterval x₁ x₂, (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x ^ 2) /
        (∫ x in openInterval x₁ x₂, π x * Q x ^ 2) := rfl

/-- Variational spectral gap $\lambda_1 = \inf \{ \mathcal{R}(Q) \mid Q \text{ admissible} \}$. -/
noncomputable def spectralGap (x₁ x₂ : EReal) (σ π : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ Q, IsAdmissibleTestFn x₁ x₂ σ π Q ∧ rayleighQuotient x₁ x₂ σ π Q = r}

/-- Definitional equation for `spectralGap`. -/
lemma spectralGap_def (x₁ x₂ : EReal) (σ π : ℝ → ℝ) :
    spectralGap x₁ x₂ σ π =
      sInf {r : ℝ | ∃ Q, IsAdmissibleTestFn x₁ x₂ σ π Q ∧ rayleighQuotient x₁ x₂ σ π Q = r} :=
  rfl

/-- For any normalized admissible test function, `rayleighQuotient` reduces to its energy. -/
theorem rayleighQuotient_eq_energy_of_isAdmissibleTestFn {x₁ x₂ : EReal} {σ π Q : ℝ → ℝ}
    (hQ : IsAdmissibleTestFn x₁ x₂ σ π Q) :
    rayleighQuotient x₁ x₂ σ π Q =
      ∫ x in openInterval x₁ x₂, (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv Q x ^ 2 := by
  rw [rayleighQuotient_def, hQ.integral_sq_eq_one, div_one]

/-- Nonnegativity of `rayleighQuotient` for any stationary density $\pi$. -/
theorem rayleighQuotient_nonneg {x₁ x₂ : EReal} {σ π Q : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    0 ≤ rayleighQuotient x₁ x₂ σ π Q := by
  rw [rayleighQuotient_def]
  refine div_nonneg ?_ ?_
  · exact setIntegral_nonneg (measurableSet_openInterval x₁ x₂) fun x hx ↦
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (hπ.pos_on x hx).le)
        (sq_nonneg _)
  · exact setIntegral_nonneg (measurableSet_openInterval x₁ x₂) fun x hx ↦
      mul_nonneg (hπ.pos_on x hx).le (sq_nonneg _)

/-- Nonnegativity of the variational spectral gap `spectralGap x₁ x₂ σ π`. -/
theorem spectralGap_nonneg {x₁ x₂ : EReal} {σ π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    0 ≤ spectralGap x₁ x₂ σ π := by
  rw [spectralGap_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨Q, _, rfl⟩
  exact rayleighQuotient_nonneg hπ

/-- Variational upper bound: `spectralGap x₁ x₂ σ π ≤ rayleighQuotient x₁ x₂ σ π Q`. -/
theorem spectralGap_le_rayleighQuotient {x₁ x₂ : EReal} {σ π Q : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hQ : IsAdmissibleTestFn x₁ x₂ σ π Q) :
    spectralGap x₁ x₂ σ π ≤ rayleighQuotient x₁ x₂ σ π Q := by
  rw [spectralGap_def]
  refine csInf_le ⟨0, ?_⟩ ⟨Q, hQ, rfl⟩
  rintro r ⟨Q', _, rfl⟩
  exact rayleighQuotient_nonneg hπ

/-- For any Sturm–Liouville eigenpair $(\lambda, \phi)$, the Rayleigh quotient equals $\lambda$. -/
theorem rayleighQuotient_eq_eigenvalue_of_isSturmLiouvilleEigenpair {x₁ x₂ : EReal}
    {σ π φ : ℝ → ℝ} {lam : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π)
    (heig : IsSturmLiouvilleEigenpair x₁ x₂ σ π lam φ) :
    rayleighQuotient x₁ x₂ σ π φ = lam := by
  have hint_prod : IntegrableOn (fun x ↦ φ x * (-lam * π x * φ x)) (openInterval x₁ x₂) := by
    have hfun : (fun x ↦ φ x * (-lam * π x * φ x)) = fun x ↦ (-lam) * (π x * φ x ^ 2) := by
      ext x; ring
    rw [hfun]; exact heig.integrableOn_sq.const_mul (-lam)
  have hibp := integral_neg_mul_deriv_flux_eq_energy hπ.lt heig.differentiableOn_phi heig.ode
    hint_prod heig.integrableOn_energy heig.tendsto_mul_right_zero heig.tendsto_mul_left_zero
  have hnum : ∫ x in openInterval x₁ x₂, (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ x ^ 2 =
      lam * ∫ x in openInterval x₁ x₂, π x * φ x ^ 2 := by
    have hfun : (fun x ↦ φ x * (-lam * π x * φ x)) = fun x ↦ (-lam) * (π x * φ x ^ 2) := by
      ext x; ring
    rw [← hibp, hfun, integral_const_mul]; ring
  have hden_pos : 0 < ∫ x in openInterval x₁ x₂, π x * φ x ^ 2 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem (measurableSet_openInterval x₁ x₂) fun x hx ↦
        mul_nonneg (hπ.pos_on x hx).le (sq_nonneg _)) heig.integrableOn_sq]
    obtain ⟨x₀, hx₀, hφ₀⟩ := heig.nontrivial
    have hcont_phi : ContinuousOn φ (openInterval x₁ x₂) :=
      fun x hx ↦ (heig.differentiableOn_phi x hx).continuousAt.continuousWithinAt
    have hopen_ne : IsOpen (openInterval x₁ x₂ ∩ φ ⁻¹' {0}ᶜ) :=
      hcont_phi.isOpen_inter_preimage (isOpen_openInterval x₁ x₂) isClosed_singleton.isOpen_compl
    have hsub : openInterval x₁ x₂ ∩ φ ⁻¹' {0}ᶜ ⊆
        Function.support (fun x ↦ π x * φ x ^ 2) ∩ openInterval x₁ x₂ :=
      fun x ⟨hx, hne⟩ ↦ ⟨Function.mem_support.mpr
        (mul_ne_zero (hπ.pos_on x hx).ne' (pow_ne_zero 2 hne)), hx⟩
    exact lt_of_lt_of_le (hopen_ne.measure_pos volume ⟨x₀, hx₀, hφ₀⟩) (measure_mono hsub)
  rw [rayleighQuotient_def, hnum, mul_div_cancel_right₀ lam hden_pos.ne']

/-- Every normalized Sturm–Liouville eigenpair with $\lambda \neq 0$ is admissible. -/
theorem IsSturmLiouvilleEigenpair.isAdmissibleTestFn {x₁ x₂ : EReal} {σ π φ : ℝ → ℝ} {lam : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π)
    (heig : IsSturmLiouvilleEigenpair x₁ x₂ σ π lam φ)
    (hlam : lam ≠ 0) (hnorm : ∫ x in openInterval x₁ x₂, π x * φ x ^ 2 = 1) :
    IsAdmissibleTestFn x₁ x₂ σ π φ := by
  have hint_mul : IntegrableOn (fun x ↦ π x * φ x) (openInterval x₁ x₂) := by
    have hcont_phi : ContinuousOn φ (openInterval x₁ x₂) :=
      fun x hx ↦ (heig.differentiableOn_phi x hx).continuousAt.continuousWithinAt
    have hmeas_phi : Measurable ((openInterval x₁ x₂).indicator φ) :=
      measurable_of_continuousOn_open_of_eq_zero_off (isOpen_openInterval x₁ x₂)
        (hcont_phi.congr fun x hx ↦ Set.indicator_of_mem hx φ)
        fun x hx ↦ Set.indicator_of_notMem hx φ
    have haesm_phi : AEStronglyMeasurable φ (volume.restrict (openInterval x₁ x₂)) :=
      hmeas_phi.aestronglyMeasurable.restrict.congr
        (ae_restrict_of_forall_mem (measurableSet_openInterval x₁ x₂) fun x hx ↦
          Set.indicator_of_mem hx φ)
    exact integrableOn_mul_of_integrableOn_sq (measurableSet_openInterval x₁ x₂)
      (fun x hx ↦ (hπ.pos_on x hx).le) hπ.integrableOn_pi heig.integrableOn_sq haesm_phi
  refine ⟨heig.differentiableOn_phi, hint_mul, heig.integrableOn_sq, heig.integrableOn_energy,
    hnorm, ?_, heig.tendsto_right_zero, heig.tendsto_left_zero⟩
  have hfun : (fun x ↦ -lam * π x * φ x) = fun x ↦ (-lam) * (π x * φ x) := by ext x; ring
  have hftc := integral_openInterval_of_hasDerivAt_of_tendsto hπ.lt heig.ode
    (by rw [hfun]; exact hint_mul.const_mul (-lam)) heig.tendsto_right_zero heig.tendsto_left_zero
  rw [hfun, integral_const_mul, sub_self] at hftc
  exact mul_eq_zero.mp hftc |>.resolve_left (neg_ne_zero.mpr hlam)

end ReversibleDiffusionsAndSpectrum

section EulerLagrangeAndAppendixA

/-- Vanishing of the mean-zero Lagrange multiplier $\gamma = 0$. -/
theorem eulerLagrange_multiplier_eq_zero {x₁ x₂ : EReal} {σ π φ₁ : ℝ → ℝ} {lam₁ γ : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π)
    (hode : ∀ x ∈ openInterval x₁ x₂,
      HasDerivAt (fun y ↦ (1 / 2 : ℝ) * σ y ^ 2 * π y * deriv φ₁ y)
        (-lam₁ * π x * φ₁ x - γ * π x) x)
    (hlim₁ : Tendsto (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ₁ x) (rightFilter x₁) (nhds 0))
    (hlim₂ : Tendsto (fun x ↦ (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ₁ x) (leftFilter x₂) (nhds 0))
    (hint : IntegrableOn (fun x ↦ π x * φ₁ x) (openInterval x₁ x₂))
    (horth : ∫ x in openInterval x₁ x₂, π x * φ₁ x = 0) :
    γ = 0 := by
  have hfun : (fun x ↦ -lam₁ * π x * φ₁ x - γ * π x) =
      fun x ↦ (-lam₁) * (π x * φ₁ x) - γ * π x := by ext x; ring
  have hint_sub : IntegrableOn (fun x ↦ -lam₁ * π x * φ₁ x - γ * π x) (openInterval x₁ x₂) := by
    rw [hfun]; exact (hint.const_mul (-lam₁)).sub (hπ.integrableOn_pi.const_mul γ)
  have hftc := integral_openInterval_of_hasDerivAt_of_tendsto hπ.lt hode hint_sub hlim₁ hlim₂
  have hlin : ∫ x in openInterval x₁ x₂, -lam₁ * π x * φ₁ x - γ * π x =
      (-lam₁) * (∫ x in openInterval x₁ x₂, π x * φ₁ x) -
        γ * (∫ x in openInterval x₁ x₂, π x) := by
    rw [hfun, integral_sub (hint.const_mul (-lam₁)) (hπ.integrableOn_pi.const_mul γ),
      integral_const_mul, integral_const_mul]
  rw [hlin, horth, hπ.integral_eq_one] at hftc
  linarith

/-- Integrating $\phi_1'(x) = \sqrt{\nu}$ on $(x_1, x_2)$ gives $\phi_1(x) = \sqrt{\nu}\,x + c$. -/
theorem optimal_eigenfn_eq_affine_of_deriv_eq_sqrt {x₁ x₂ : EReal} {φ₁ : ℝ → ℝ} {ν : ℝ}
    (hx : x₁ < x₂)
    (hdiff : ∀ x ∈ openInterval x₁ x₂, DifferentiableAt ℝ φ₁ x)
    (hderiv : ∀ x ∈ openInterval x₁ x₂, deriv φ₁ x = Real.sqrt ν) :
    ∃ c : ℝ, ∀ x ∈ openInterval x₁ x₂, φ₁ x = Real.sqrt ν * x + c := by
  set g : ℝ → ℝ := fun x ↦ φ₁ x - Real.sqrt ν * x
  have hg_diff : DifferentiableOn ℝ g (openInterval x₁ x₂) := fun x hx' ↦
    ((hdiff x hx').sub (differentiableAt_id.const_mul (Real.sqrt ν))).differentiableWithinAt
  have hg_cont : ContinuousOn g (openInterval x₁ x₂) := hg_diff.continuousOn
  have hg_deriv : ∀ x ∈ interior (openInterval x₁ x₂), deriv g x = 0 := by
    rw [(isOpen_openInterval x₁ x₂).interior_eq]
    intro x hx'
    have h1 : HasDerivAt φ₁ (deriv φ₁ x) x := (hdiff x hx').hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.sqrt ν * y) (Real.sqrt ν) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.sqrt ν)
    have hsub : HasDerivAt (fun y ↦ φ₁ y - Real.sqrt ν * y) (deriv φ₁ x - Real.sqrt ν) x :=
      h1.sub h2
    rw [hsub.deriv, hderiv x hx', sub_self]
  obtain ⟨x₀, hx₀⟩ := nonempty_openInterval hx
  refine ⟨g x₀, fun x hx' ↦ ?_⟩
  have hconv := convex_openInterval x₁ x₂
  have hconst : g x = g x₀ := by
    rcases le_total x₀ x with hle | hge
    · have h1 := hconv.mul_sub_le_image_sub_of_le_deriv hg_cont (hg_diff.mono interior_subset)
        (fun y hy ↦ (hg_deriv y hy).ge) x₀ hx₀ x hx' hle
      have h2 := hconv.image_sub_le_mul_sub_of_deriv_le hg_cont (hg_diff.mono interior_subset)
        (fun y hy ↦ (hg_deriv y hy).le) x₀ hx₀ x hx' hle
      linarith
    · have h1 := hconv.mul_sub_le_image_sub_of_le_deriv hg_cont (hg_diff.mono interior_subset)
        (fun y hy ↦ (hg_deriv y hy).ge) x hx' x₀ hx₀ hge
      have h2 := hconv.image_sub_le_mul_sub_of_deriv_le hg_cont (hg_diff.mono interior_subset)
        (fun y hy ↦ (hg_deriv y hy).le) x hx' x₀ hx₀ hge
      linarith
  dsimp [g] at hconst
  linarith

/-- Proportionality of optimal drift and first eigenfunction:
$\mu(x) = \frac{-\lambda_1}{\sqrt{\nu}}\phi_1(x)$ on $(x_1, x_2)$. -/
theorem optimal_drift_eq_mul_eigenfn {x₁ x₂ : EReal} {μ σ π φ₁ : ℝ → ℝ} {lam₁ ν : ℝ}
    (h : IsReversibleDiffusionOn x₁ x₂ μ σ π) (hν : 0 < ν)
    (hode : ∀ x ∈ openInterval x₁ x₂,
      HasDerivAt (fun y ↦ (1 / 2 : ℝ) * σ y ^ 2 * π y * deriv φ₁ y) (-lam₁ * π x * φ₁ x) x)
    (hderiv : ∀ x ∈ openInterval x₁ x₂, deriv φ₁ x = Real.sqrt ν) :
    ∀ x ∈ openInterval x₁ x₂, μ x = (-lam₁ / Real.sqrt ν) * φ₁ x := by
  intro x hx
  have heq : (fun y ↦ (1 / 2 : ℝ) * σ y ^ 2 * π y * deriv φ₁ y) =ᶠ[𝓝 x]
      fun y ↦ Real.sqrt ν * ((1 / 2 : ℝ) * σ y ^ 2 * π y) := by
    filter_upwards [(isOpen_openInterval x₁ x₂).mem_nhds hx] with y hy
    rw [hderiv y hy]; ring
  have hd_const := ((h.detailed_balance x hx).const_mul (Real.sqrt ν)).congr_of_eventuallyEq heq
  have huniq := hd_const.unique (hode x hx)
  have hpi : π x ≠ 0 := (h.stationary.pos_on x hx).ne'
  have hsqrt : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
  have hmul : Real.sqrt ν * μ x * π x = (-lam₁ * φ₁ x) * π x := by linarith
  have hmul2 : Real.sqrt ν * μ x = -lam₁ * φ₁ x := mul_right_cancel₀ hpi hmul
  field_simp [hsqrt]
  linarith

/-- Eigenvalue energy identity $\lambda_1 = \nu \cdot \mathrm{averageVariance}(x_1, x_2, \sigma,
\pi)$ when $\phi_1'(x) = \sqrt{\nu}$ ($\nu \ge 0$) and $\int_{x_1}^{x_2}\pi\phi_1^2 = 1$. -/
theorem eigenvalue_eq_nu_mul_averageVariance {x₁ x₂ : EReal} {σ π φ₁ : ℝ → ℝ} {lam₁ ν : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π)
    (heig : IsSturmLiouvilleEigenpair x₁ x₂ σ π lam₁ φ₁)
    (hnorm : ∫ x in openInterval x₁ x₂, π x * φ₁ x ^ 2 = 1)
    (hν : 0 ≤ ν)
    (hderiv : ∀ x ∈ openInterval x₁ x₂, deriv φ₁ x = Real.sqrt ν) :
    lam₁ = ν * averageVariance x₁ x₂ σ π := by
  have hray := rayleighQuotient_eq_eigenvalue_of_isSturmLiouvilleEigenpair hπ heig
  rw [rayleighQuotient_def, hnorm, div_one] at hray
  have hcongr : ∫ x in openInterval x₁ x₂, (1 / 2 : ℝ) * σ x ^ 2 * π x * deriv φ₁ x ^ 2 =
      ∫ x in openInterval x₁ x₂, ν * ((1 / 2 : ℝ) * σ x ^ 2 * π x) := by
    refine setIntegral_congr_fun (measurableSet_openInterval x₁ x₂) fun x hx ↦ ?_
    rw [hderiv x hx, Real.sq_sqrt hν]; ring
  rw [hcongr, integral_const_mul, ← averageVariance_def] at hray
  exact hray.symm

/-- Eigenvalue formula $\lambda_1 = \nu (\widehat{\sigma}^2 / 2)$. -/
theorem eigenvalue_eq_nu_mul_half_sigma_sq {x₁ x₂ : EReal} {σ π φ₁ : ℝ → ℝ}
    {lam₁ ν σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π)
    (heig : IsSturmLiouvilleEigenpair x₁ x₂ σ π lam₁ φ₁)
    (hnorm : ∫ x in openInterval x₁ x₂, π x * φ₁ x ^ 2 = 1)
    (hν : 0 ≤ ν)
    (hderiv : ∀ x ∈ openInterval x₁ x₂, deriv φ₁ x = Real.sqrt ν)
    (havg : averageVariance x₁ x₂ σ π = σ_hat_sq / 2) :
    lam₁ = ν * (σ_hat_sq / 2) := by
  rw [eigenvalue_eq_nu_mul_averageVariance hπ heig hnorm hν hderiv, havg]

/-- Appendix A orthogonality equation: $\sqrt{\nu}\,m_1 + c = 0$. -/
theorem affine_orthogonality_eq {x₁ x₂ : EReal} {π φ₁ : ℝ → ℝ} {ν c : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π)
    (haff : ∀ x ∈ openInterval x₁ x₂, φ₁ x = Real.sqrt ν * x + c)
    (horth : ∫ x in openInterval x₁ x₂, π x * φ₁ x = 0) :
    Real.sqrt ν * firstMoment x₁ x₂ π + c = 0 := by
  have hcongr : ∫ x in openInterval x₁ x₂, π x * φ₁ x =
      ∫ x in openInterval x₁ x₂, (Real.sqrt ν * (x * π x) + c * π x) := by
    refine setIntegral_congr_fun (measurableSet_openInterval x₁ x₂) fun x hx ↦ ?_
    rw [haff x hx]; ring
  rw [hcongr, integral_add ((integrableOn_id_mul_density hπ).const_mul (Real.sqrt ν))
    (hπ.integrableOn_pi.const_mul c), integral_const_mul, integral_const_mul,
    ← firstMoment_def, hπ.integral_eq_one, mul_one] at horth
  exact horth

/-- Appendix A normalization equation: $\nu m_2 + 2 c \sqrt{\nu} m_1 + c^2 = 1$. -/
theorem affine_normalization_eq {x₁ x₂ : EReal} {π φ₁ : ℝ → ℝ} {ν c : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hν : 0 ≤ ν)
    (haff : ∀ x ∈ openInterval x₁ x₂, φ₁ x = Real.sqrt ν * x + c)
    (hnorm : ∫ x in openInterval x₁ x₂, π x * φ₁ x ^ 2 = 1) :
    ν * secondMoment x₁ x₂ π + 2 * c * Real.sqrt ν * firstMoment x₁ x₂ π + c ^ 2 = 1 := by
  have h0 := hπ.integrableOn_pi
  have h1 := integrableOn_id_mul_density hπ
  have h2 := hπ.integrableOn_sq_mul_pi
  have hcongr : ∫ x in openInterval x₁ x₂, π x * φ₁ x ^ 2 =
      ∫ x in openInterval x₁ x₂,
        (ν * (x ^ 2 * π x) + (2 * c * Real.sqrt ν) * (x * π x) + c ^ 2 * π x) := by
    refine setIntegral_congr_fun (measurableSet_openInterval x₁ x₂) fun x hx ↦ ?_
    rw [haff x hx]
    have hsq : Real.sqrt ν ^ 2 = ν := Real.sq_sqrt hν
    calc π x * (Real.sqrt ν * x + c) ^ 2
        = Real.sqrt ν ^ 2 * (x ^ 2 * π x) + (2 * c * Real.sqrt ν) * (x * π x) + c ^ 2 * π x := by
          ring
      _ = ν * (x ^ 2 * π x) + (2 * c * Real.sqrt ν) * (x * π x) + c ^ 2 * π x := by rw [hsq]
  have hadd1 := integral_add ((h2.const_mul ν).add (h1.const_mul (2 * c * Real.sqrt ν)))
    (h0.const_mul (c ^ 2))
  have hadd2 := integral_add (h2.const_mul ν) (h1.const_mul (2 * c * Real.sqrt ν))
  simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2
  rw [hcongr, hadd1, hadd2, ← secondMoment_def, ← firstMoment_def, hπ.integral_eq_one,
    mul_one] at hnorm
  exact hnorm

/-- Appendix A solution for $\nu$ and $c$: $\nu = 1/(m_2 - m_1^2)$ and
$c = -m_1/\sqrt{m_2 - m_1^2}$. -/
theorem optimal_nu_and_const_eq {x₁ x₂ : EReal} {π : ℝ → ℝ} {ν c : ℝ} (hν : 0 ≤ ν)
    (heq₁ : Real.sqrt ν * firstMoment x₁ x₂ π + c = 0)
    (heq₂ : ν * secondMoment x₁ x₂ π + 2 * c * Real.sqrt ν * firstMoment x₁ x₂ π + c ^ 2 = 1) :
    ν = 1 / stationaryVariance x₁ x₂ π ∧
      c = -firstMoment x₁ x₂ π / Real.sqrt (stationaryVariance x₁ x₂ π) := by
  set m₁ := firstMoment x₁ x₂ π
  set m₂ := secondMoment x₁ x₂ π
  set v := stationaryVariance x₁ x₂ π
  have hc : c = -Real.sqrt ν * m₁ := by linarith
  have hprod : ν * v = 1 := by
    have hsub := heq₂
    rw [hc] at hsub
    have halg : ν * m₂ + 2 * (-Real.sqrt ν * m₁) * Real.sqrt ν * m₁ + (-Real.sqrt ν * m₁) ^ 2 =
        ν * m₂ - (Real.sqrt ν * Real.sqrt ν) * m₁ ^ 2 := by ring
    rw [halg, Real.mul_self_sqrt hν] at hsub
    dsimp [v]; rw [stationaryVariance_def]; linarith
  have hν_eq : ν = 1 / v := eq_one_div_of_mul_eq_one_left hprod
  have hsqrt_v : Real.sqrt ν = 1 / Real.sqrt v := by
    rw [hν_eq, Real.sqrt_div zero_le_one, Real.sqrt_one]
  refine ⟨hν_eq, ?_⟩
  rw [hc, hsqrt_v]; ring

/-- Closed-form optimal first eigenfunction $\phi_1(x) = \frac{x - m_1}{\sqrt{m_2 - m_1^2}}$. -/
theorem optimal_eigenfn_eq {x₁ x₂ : EReal} {π φ₁ : ℝ → ℝ} {ν c : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (hν : 0 ≤ ν)
    (haff : ∀ x ∈ openInterval x₁ x₂, φ₁ x = Real.sqrt ν * x + c)
    (horth : ∫ x in openInterval x₁ x₂, π x * φ₁ x = 0)
    (hnorm : ∫ x in openInterval x₁ x₂, π x * φ₁ x ^ 2 = 1) :
    ∀ x ∈ openInterval x₁ x₂,
      φ₁ x = (x - firstMoment x₁ x₂ π) / Real.sqrt (stationaryVariance x₁ x₂ π) := by
  obtain ⟨hν_eq, hc_eq⟩ := optimal_nu_and_const_eq hν
    (affine_orthogonality_eq hπ haff horth) (affine_normalization_eq hπ hν haff hnorm)
  have hsqrt_v : Real.sqrt ν = 1 / Real.sqrt (stationaryVariance x₁ x₂ π) := by
    rw [hν_eq, Real.sqrt_div zero_le_one, Real.sqrt_one]
  intro x hx
  rw [haff x hx, hsqrt_v, hc_eq]; ring

/-- Closed-form optimal eigenvalue $\lambda_1 = \frac{\widehat{\sigma}^2}{2(m_2 - m_1^2)}$. -/
theorem optimal_eigenvalue_eq {x₁ x₂ : EReal} {σ π φ₁ : ℝ → ℝ} {lam₁ ν c σ_hat_sq : ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π)
    (heig : IsSturmLiouvilleEigenpair x₁ x₂ σ π lam₁ φ₁) (hν : 0 ≤ ν)
    (hderiv : ∀ x ∈ openInterval x₁ x₂, deriv φ₁ x = Real.sqrt ν)
    (haff : ∀ x ∈ openInterval x₁ x₂, φ₁ x = Real.sqrt ν * x + c)
    (horth : ∫ x in openInterval x₁ x₂, π x * φ₁ x = 0)
    (hnorm : ∫ x in openInterval x₁ x₂, π x * φ₁ x ^ 2 = 1)
    (havg : averageVariance x₁ x₂ σ π = σ_hat_sq / 2) :
    lam₁ = σ_hat_sq / (2 * stationaryVariance x₁ x₂ π) := by
  have hlam := eigenvalue_eq_nu_mul_half_sigma_sq hπ heig hnorm hν hderiv havg
  obtain ⟨hν_eq, _⟩ := optimal_nu_and_const_eq hν
    (affine_orthogonality_eq hπ haff horth) (affine_normalization_eq hπ hν haff hnorm)
  rw [hlam, hν_eq]; ring

/-- Closed-form optimal linear drift $\mu(x) = \frac{\widehat{\sigma}^2 (m_1 - x)}{2(m_2 - m_1^2)}$
on $(x_1, x_2)$. -/
theorem optimal_drift_eq {x₁ x₂ : EReal} {μ σ π φ₁ : ℝ → ℝ} {lam₁ ν c σ_hat_sq : ℝ}
    (h : IsReversibleDiffusionOn x₁ x₂ μ σ π)
    (heig : IsSturmLiouvilleEigenpair x₁ x₂ σ π lam₁ φ₁) (hν : 0 ≤ ν)
    (hderiv : ∀ x ∈ openInterval x₁ x₂, deriv φ₁ x = Real.sqrt ν)
    (haff : ∀ x ∈ openInterval x₁ x₂, φ₁ x = Real.sqrt ν * x + c)
    (horth : ∫ x in openInterval x₁ x₂, π x * φ₁ x = 0)
    (hnorm : ∫ x in openInterval x₁ x₂, π x * φ₁ x ^ 2 = 1)
    (havg : averageVariance x₁ x₂ σ π = σ_hat_sq / 2) :
    ∀ x ∈ openInterval x₁ x₂,
      μ x = σ_hat_sq * (firstMoment x₁ x₂ π - x) / (2 * stationaryVariance x₁ x₂ π) := by
  have hπ := h.stationary
  have hv_pos : 0 < stationaryVariance x₁ x₂ π := stationaryVariance_pos hπ
  obtain ⟨hν_eq, _⟩ := optimal_nu_and_const_eq hν
    (affine_orthogonality_eq hπ haff horth) (affine_normalization_eq hπ hν haff hnorm)
  have hν_pos : 0 < ν := by rw [hν_eq]; exact one_div_pos.mpr hv_pos
  have hμ_prop := optimal_drift_eq_mul_eigenfn h hν_pos heig.ode hderiv
  have hφ_eq := optimal_eigenfn_eq hπ hν haff horth hnorm
  have hlam_eq := optimal_eigenvalue_eq hπ heig hν hderiv haff horth hnorm havg
  have hsqrt_v : Real.sqrt ν = 1 / Real.sqrt (stationaryVariance x₁ x₂ π) := by
    rw [hν_eq, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsqrt_ne : Real.sqrt (stationaryVariance x₁ x₂ π) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
  have hv_ne : stationaryVariance x₁ x₂ π ≠ 0 := hv_pos.ne'
  intro x hx
  rw [hμ_prop x hx, hlam_eq, hsqrt_v, hφ_eq x hx]
  have hsq : Real.sqrt (stationaryVariance x₁ x₂ π) *
      Real.sqrt (stationaryVariance x₁ x₂ π) = stationaryVariance x₁ x₂ π :=
    Real.mul_self_sqrt hv_pos.le
  field_simp [hsqrt_ne, hv_ne]; nlinarith [hsq]

/-- Zero mean drift of the optimal drift $\mu(x) = \frac{-\lambda_1}{\sqrt{\nu}}\phi_1(x)$. -/
theorem integral_optimal_drift_mul_density_eq_zero {x₁ x₂ : EReal} {μ π φ₁ : ℝ → ℝ}
    {lam₁ ν : ℝ}
    (hμ : ∀ x ∈ openInterval x₁ x₂, μ x = (-lam₁ / Real.sqrt ν) * φ₁ x)
    (horth : ∫ x in openInterval x₁ x₂, π x * φ₁ x = 0) :
    ∫ x in openInterval x₁ x₂, μ x * π x = 0 := by
  have hcongr : ∫ x in openInterval x₁ x₂, μ x * π x =
      ∫ x in openInterval x₁ x₂, (-lam₁ / Real.sqrt ν) * (π x * φ₁ x) := by
    refine setIntegral_congr_fun (measurableSet_openInterval x₁ x₂) fun x hx ↦ ?_
    rw [hμ x hx]; ring
  rw [hcongr, integral_const_mul, horth, mul_zero]

end EulerLagrangeAndAppendixA

end Papers.arxiv_2412_20934
