module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Wacker, "Perspectives on locally
   weighted ensemble Kalman methods", arXiv:2402.00027, https://arxiv.org/abs/2402.00027.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Kernels, Locally Weighted Moments, and Linear EKI Gradient Structure

Radial kernels, normalized particle weight fields, bandwidth-parameterized kernel families,
unweighted and locally weighted empirical means and covariance operators, the fundamental centering
identity, linear ensemble Kalman inversion (EKI) gradient-descent equivalence, and symmetric
quadratic covariance collapse.

## Main declarations

* `Papers.arxiv_2402_00027.IsRadialKernel`, `Papers.arxiv_2402_00027.radialKernel`,
  `Papers.arxiv_2402_00027.gaussianKernel`, `Papers.arxiv_2402_00027.normalizedGaussianKernel`:
  radial distance kernels and Gaussian bandwidth kernels.
* `Papers.arxiv_2402_00027.ensembleWeights`, `Papers.arxiv_2402_00027.IsKernelBandwidthFamily`,
  `Papers.arxiv_2402_00027.isKernelBandwidthFamily_normalizedGaussianKernel`:
  normalized particle weight fields and bandwidth kernel families.
* `Papers.arxiv_2402_00027.integral_printedGaussianPrefactor_euclidean`,
  `Papers.arxiv_2402_00027.not_exists_const_integral_printedGaussianPrefactor`:
  exact integral $r^{-d/2}$ and $r$-dependence of the printed prefactor
  $(2\pi)^{-d/2} r^{-d} \exp(-\|x - z\|^2 / (2r))$ for $d \ge 1$.
* `Papers.arxiv_2402_00027.tendsto_integral_norm_sq_normalizedGaussianKernel_of_le_two`,
  `Papers.arxiv_2402_00027.exists_absCont_probMeasure_not_tendsto_secondMoment_dim_three`:
  unconditional vanishing of $\int \|x - z\|^2 k_r(x, z)\,d\nu(z)$ for all finite measures in
  $d \le 2$, and explicit $3$-dimensional absolutely continuous probability counterexample with
  limit $(4\pi)^{-1} \ne 0$ when density boundedness is omitted.
* `Papers.arxiv_2402_00027.empiricalMean`, `Papers.arxiv_2402_00027.empiricalCovOp`,
  `Papers.arxiv_2402_00027.empiricalCrossCovOp`,
  `Papers.arxiv_2402_00027.empiricalFeatureParamCovOp`: unweighted ensemble moments and
  covariance operators.
* `Papers.arxiv_2402_00027.weightedMean`, `Papers.arxiv_2402_00027.weightedFeatureMean`,
  `Papers.arxiv_2402_00027.weightedCovOp`, `Papers.arxiv_2402_00027.weightedCrossCovOp`,
  `Papers.arxiv_2402_00027.weightedFeatureParamCovOp`: locally weighted ensemble mean fields
  and covariance operator fields.
* `Papers.arxiv_2402_00027.sum_weighted_sub_weightedMean_eq_zero`: the fundamental centering
  identity $\sum_j \kappa^{(j)}(x)(u^{(j)} - \mu^\kappa(x)) = 0$.
* `Papers.arxiv_2402_00027.linear_eki_rhs_eq_preconditioned_grad`: equivalence between linear
  EKI dynamics and preconditioned gradient descent on the quadratic misfit functional.
* `Papers.arxiv_2402_00027.empiricalCrossCovOp_sq_symmetric_two_eq_zero`: vanishing of the
  parameter-feature covariance for a symmetric two-particle ensemble under $A(u) = u^2$.

## Source correspondence

Corresponds to `article_v4.tex` (`arXiv:2402.00027v3`):
* Section 1 (`eq:EK_evolution`, `eq:EK_evolution_loc`) & Section 2.1 (`eq:EK_evolution_gradient`):
  `misfitFunctional`, `linear_eki_rhs_eq_preconditioned_grad`,
  `weighted_linear_eki_rhs_eq_preconditioned_grad`.
* Section 2.2 (`def:kernel`, `eq:weights`, `eq:locally_weighted_moments`, `eq:fundamental`):
  `IsRadialKernel`, `ensembleWeights`, `IsKernelBandwidthFamily`,
  `isKernelBandwidthFamily_normalizedGaussianKernel`,
  `tendsto_integral_norm_sq_normalizedGaussianKernel_of_le_two`,
  `exists_absCont_probMeasure_not_tendsto_secondMoment_dim_three`,
  `integral_printedGaussianPrefactor_euclidean`,
  `not_exists_const_integral_printedGaussianPrefactor`, `weightedMean`,
  `weightedFeatureMean`, `weightedCovOp`, `weightedCrossCovOp`, `weightedFeatureParamCovOp`,
  `sum_weighted_sub_weightedMean_eq_zero`, `empiricalCrossCovOp_sq_symmetric_two_eq_zero`.

## Formalization notes

* In Section 3.3 (lines 460 and 497), the Gaussian kernel with variance $r$ is written with
  prefactor $(2\pi)^{-d/2} r^{-d} \exp(-\|x - z\|^2 / (2r))$; its Lebesgue integral equals
  $r^{-d/2}$ (`integral_printedGaussianPrefactor_euclidean`), which depends on $r$ for $d \ge 1$
  (`not_exists_const_integral_printedGaussianPrefactor`), whereas $(2\pi r)^{-d/2}$
  (`normalizedGaussianKernel`) integrates to $1$
  (`isKernelBandwidthFamily_normalizedGaussianKernel`) and induces identical normalized weights.
* In Definition 1(3) (line 143), $\lim_{r \searrow 0} \int \|x - z\|^2 k_r(x, z)\,d\nu(z) = 0$
  holds unconditionally for every finite measure in dimensions $d \le 2$
  (`tendsto_integral_norm_sq_normalizedGaussianKernel_of_le_two`), but fails in dimension $d = 3$
  for the unbounded integrable probability density
  $\rho(z) = (4\pi)^{-1}\|z\|^{-2}\mathbf{1}_{\|z\|\le 1}$, where the integral converges to
  $(4\pi)^{-1} \ne 0$ (`exists_absCont_probMeasure_not_tendsto_secondMoment_dim_three`),
  motivating the bounded-density hypothesis in `IsKernelBandwidthFamily`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2402_00027

/-! ### Radial Kernels and Particle Weight Fields -/

section Kernels

variable {E : Type*} [NormedAddCommGroup E]

/-- A kernel `k : E → E → ℝ` has radial structure if `k u v = K ‖u - v‖` for a symmetric
nonnegative profile `K : ℝ → ℝ`. -/
def IsRadialKernel (k : E → E → ℝ) : Prop :=
  ∃ K : ℝ → ℝ, (∀ r : ℝ, K (-r) = K r) ∧ (∀ r : ℝ, 0 ≤ K r) ∧ ∀ u v : E, k u v = K ‖u - v‖

/-- Definitional equation for `IsRadialKernel`. -/
theorem isRadialKernel_def (k : E → E → ℝ) :
    IsRadialKernel k =
      (∃ K : ℝ → ℝ, (∀ r : ℝ, K (-r) = K r) ∧ (∀ r : ℝ, 0 ≤ K r) ∧ ∀ u v : E, k u v = K ‖u - v‖) :=
  rfl

@[simp, grind =]
theorem isRadialKernel_iff {k : E → E → ℝ} :
    IsRadialKernel k ↔
      ∃ K : ℝ → ℝ, (∀ r : ℝ, K (-r) = K r) ∧ (∀ r : ℝ, 0 ≤ K r) ∧ ∀ u v : E, k u v = K ‖u - v‖ :=
  Iff.rfl

/-- Radial kernel induced by a profile function `K : ℝ → ℝ`. -/
def radialKernel (K : ℝ → ℝ) (u v : E) : ℝ :=
  K ‖u - v‖

/-- Definitional equation for `radialKernel`. -/
theorem radialKernel_def (K : ℝ → ℝ) :
    radialKernel (E := E) K = fun u v ↦ K ‖u - v‖ := rfl

@[simp, grind =]
theorem radialKernel_apply (K : ℝ → ℝ) (u v : E) :
    radialKernel K u v = K ‖u - v‖ := rfl

/-- Any even nonnegative profile `K : ℝ → ℝ` induces a radial kernel. -/
theorem radialKernel_isRadialKernel {K : ℝ → ℝ} (heven : ∀ r : ℝ, K (-r) = K r)
    (hnonneg : ∀ r : ℝ, 0 ≤ K r) :
    IsRadialKernel (radialKernel (E := E) K) :=
  ⟨K, heven, hnonneg, fun _ _ ↦ rfl⟩

/-- Every radial kernel is symmetric in its two arguments. -/
theorem IsRadialKernel.symm {k : E → E → ℝ} (hk : IsRadialKernel k) (u v : E) :
    k u v = k v u := by
  rcases hk with ⟨K, _, _, hK⟩
  rw [hK u v, hK v u, norm_sub_rev]

/-- Every radial kernel takes nonnegative values. -/
theorem IsRadialKernel.nonneg {k : E → E → ℝ} (hk : IsRadialKernel k) (u v : E) :
    0 ≤ k u v := by
  rcases hk with ⟨K, _, hnonneg, hK⟩
  rw [hK u v]
  exact hnonneg _

/-- Unnormalized Gaussian radial kernel `exp(-‖u - v‖ ^ 2 / (2 * r))`. -/
def gaussianKernel (r : ℝ) (u v : E) : ℝ :=
  Real.exp (-‖u - v‖ ^ 2 / (2 * r))

/-- Definitional equation for `gaussianKernel`. -/
theorem gaussianKernel_def (r : ℝ) :
    gaussianKernel (E := E) r = fun u v ↦ Real.exp (-‖u - v‖ ^ 2 / (2 * r)) := rfl

@[simp, grind =]
theorem gaussianKernel_apply (r : ℝ) (u v : E) :
    gaussianKernel r u v = Real.exp (-‖u - v‖ ^ 2 / (2 * r)) := rfl

/-- The Gaussian kernel `gaussianKernel r` is a radial kernel for every `r : ℝ`. -/
theorem isRadialKernel_gaussianKernel (r : ℝ) :
    IsRadialKernel (gaussianKernel (E := E) r) :=
  ⟨fun t ↦ Real.exp (-t ^ 2 / (2 * r)), fun t ↦ by simp, fun _ ↦ Real.exp_nonneg _,
    fun _ _ ↦ rfl⟩

/-- Normalized `d`-dimensional Gaussian kernel
`(2 * π * r) ^ (-d / 2) * exp(-‖u - v‖ ^ 2 / (2 * r))` integrating to `1` over
`EuclideanSpace ℝ (Fin d)` for `r > 0`. -/
def normalizedGaussianKernel (d : ℕ) (r : ℝ) (u v : E) : ℝ :=
  (2 * Real.pi * r) ^ (-(d : ℝ) / 2) * Real.exp (-‖u - v‖ ^ 2 / (2 * r))

/-- Definitional equation for `normalizedGaussianKernel`. -/
theorem normalizedGaussianKernel_def (d : ℕ) (r : ℝ) :
    normalizedGaussianKernel (E := E) d r =
      fun u v ↦ (2 * Real.pi * r) ^ (-(d : ℝ) / 2) * Real.exp (-‖u - v‖ ^ 2 / (2 * r)) := rfl

@[simp, grind =]
theorem normalizedGaussianKernel_apply (d : ℕ) (r : ℝ) (u v : E) :
    normalizedGaussianKernel d r u v =
      (2 * Real.pi * r) ^ (-(d : ℝ) / 2) * Real.exp (-‖u - v‖ ^ 2 / (2 * r)) := rfl

/-- The normalized Gaussian kernel is a radial kernel for every `d : ℕ` and `r > 0`. -/
theorem isRadialKernel_normalizedGaussianKernel (d : ℕ) {r : ℝ} (hr : 0 < r) :
    IsRadialKernel (normalizedGaussianKernel (E := E) d r) :=
  ⟨fun t ↦ (2 * Real.pi * r) ^ (-(d : ℝ) / 2) * Real.exp (-t ^ 2 / (2 * r)),
    fun t ↦ by simp,
    fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _),
    fun _ _ ↦ rfl⟩

end Kernels

section Weights

variable {E ι : Type*} [Fintype ι]

/-- Normalized local particle weight field `κ^{(i)}(x) = k(x, u^{(i)}) / ∑_j k(x, u^{(j)})`. -/
def ensembleWeights (k : E → E → ℝ) (u : ι → E) (i : ι) (x : E) : ℝ :=
  k x (u i) / ∑ j, k x (u j)

/-- Definitional equation for `ensembleWeights`. -/
theorem ensembleWeights_def (k : E → E → ℝ) (u : ι → E) :
    ensembleWeights k u = fun i x ↦ k x (u i) / ∑ j, k x (u j) := rfl

@[simp, grind =]
theorem ensembleWeights_apply (k : E → E → ℝ) (u : ι → E) (i : ι) (x : E) :
    ensembleWeights k u i x = k x (u i) / ∑ j, k x (u j) := rfl

/-- Particle weights induced by a nonnegative kernel are nonnegative. -/
theorem ensembleWeights_nonneg {k : E → E → ℝ}
    (hk : ∀ u v, 0 ≤ k u v) (u : ι → E) (i : ι) (x : E) :
    0 ≤ ensembleWeights k u i x :=
  div_nonneg (hk x (u i)) (Finset.sum_nonneg fun j _ ↦ hk x (u j))

/-- Particle weights sum to `1` whenever the total kernel weight `∑ j, k x (u j)` is nonzero. -/
theorem sum_ensembleWeights_eq_one (k : E → E → ℝ) (u : ι → E) (x : E)
    (hsum : ∑ j, k x (u j) ≠ 0) :
    ∑ i, ensembleWeights k u i x = 1 := by
  simp only [ensembleWeights_apply, ← Finset.sum_div]
  exact div_self hsum

/-- A flat constant kernel `k(u, v) = 1` produces uniform particle weights `1 / card ι`. -/
theorem ensembleWeights_flat (u : ι → E) (i : ι) (x : E) :
    ensembleWeights (fun _ _ ↦ (1 : ℝ)) u i x = 1 / (Fintype.card ι : ℝ) := by
  simp [ensembleWeights_apply]

end Weights

/-! ### Bandwidth-Parameterized Kernel Families -/

section BandwidthFamily

/-- A bandwidth-parameterized kernel family `(k_r)_{r > 0}` on `EuclideanSpace ℝ (Fin d)`
consists of radial kernels with constant Lebesgue integral independent of `r > 0` and `x`, whose
second moment vanishes as `r ↘ 0` against any bounded-density absolutely continuous probability
measure. -/
def IsKernelBandwidthFamily {d : ℕ}
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ r : ℝ, 0 < r → IsRadialKernel (k r)) ∧
  (∃ C : ℝ, ∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ (Fin d), ∫ z, k r x z = C) ∧
  (∀ (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
    (∃ (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ),
      Measurable ρ ∧ (∀ z, 0 ≤ ρ z ∧ ρ z ≤ M) ∧
        ν = volume.withDensity fun z ↦ ENNReal.ofReal (ρ z)) →
    ∀ x : EuclideanSpace ℝ (Fin d),
      Tendsto (fun r ↦ ∫ z, ‖x - z‖ ^ 2 * k r x z ∂ν) (𝓝[>] 0) (𝓝 0))

/-- Definitional equation for `IsKernelBandwidthFamily`. -/
theorem isKernelBandwidthFamily_def {d : ℕ}
    (k : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsKernelBandwidthFamily k =
      ((∀ r : ℝ, 0 < r → IsRadialKernel (k r)) ∧
      (∃ C : ℝ, ∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ (Fin d), ∫ z, k r x z = C) ∧
      (∀ (ν : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure ν →
        (∃ (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ),
          Measurable ρ ∧ (∀ z, 0 ≤ ρ z ∧ ρ z ≤ M) ∧
            ν = volume.withDensity fun z ↦ ENNReal.ofReal (ρ z)) →
        ∀ x : EuclideanSpace ℝ (Fin d),
          Tendsto (fun r ↦ ∫ z, ‖x - z‖ ^ 2 * k r x z ∂ν) (𝓝[>] 0) (𝓝 0))) := rfl

private lemma integral_gaussianKernel_euclidean (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), gaussianKernel r x z = (2 * Real.pi * r) ^ ((d : ℝ) / 2) := by
  have htrans : ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-‖x - z‖ ^ 2 / (2 * r)) =
      ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-‖z‖ ^ 2 / (2 * r)) := by
    have h1 : ∀ z : EuclideanSpace ℝ (Fin d),
        Real.exp (-‖x - z‖ ^ 2 / (2 * r)) = Real.exp (-‖z + (-x)‖ ^ 2 / (2 * r)) := by
      intro z
      rw [norm_sub_rev, ← sub_eq_add_neg]
    simp_rw [h1]
    exact integral_add_right_eq_self (fun z : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖z‖ ^ 2 / (2 * r))) (-x)
  simp_rw [gaussianKernel_apply]
  rw [htrans, ← (PiLp.volume_preserving_toLp (Fin d)).map_eq,
    integral_map (Continuous.measurable (by fun_prop) :
      Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  have hnorm : ∀ y : Fin d → ℝ,
      Real.exp (-‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (2 * r)) =
        ∏ i : Fin d, Real.exp (-(2 * r)⁻¹ * y i ^ 2) := by
    intro y
    have hsq : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ i : Fin d, y i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, ← Real.exp_sum]
    congr 1
    rw [neg_div, div_eq_inv_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hnorm]
  change ∫ y : Fin d → ℝ, ∏ i : Fin d, Real.exp (-(2 * r)⁻¹ * y i ^ 2)
      ∂Measure.pi (fun _ ↦ volume) = (2 * Real.pi * r) ^ ((d : ℝ) / 2)
  rw [integral_fintype_prod_eq_prod (f := fun _ (t : ℝ) ↦ Real.exp (-(2 * r)⁻¹ * t ^ 2))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1d : ∫ t : ℝ, Real.exp (-(2 * r)⁻¹ * t ^ 2) = Real.sqrt (2 * Real.pi * r) := by
    rw [integral_gaussian]
    congr 1
    field_simp
  rw [h1d, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

private lemma integral_normalizedGaussianKernel_euclidean (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), normalizedGaussianKernel d r x z = 1 := by
  simp_rw [normalizedGaussianKernel_apply, ← gaussianKernel_apply]
  rw [integral_const_mul, integral_gaussianKernel_euclidean d hr x]
  rw [← Real.rpow_add (by positivity)]
  have hexp : -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero]

private def toLpMeasurableEquiv (d : ℕ) : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) where
  toEquiv := (WithLp.equiv 2 (Fin d → ℝ)).symm
  measurable_toFun :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable
  measurable_invFun :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearEquiv.continuous.measurable

private lemma coord_sq_mul_normalizedGaussianKernel_eq_prod (d : ℕ) {r : ℝ} (hr : 0 < r)
    (i : Fin d) (y : Fin d → ℝ) :
    y i ^ 2 * normalizedGaussianKernel d r 0 (WithLp.toLp 2 y) =
      ∏ j : Fin d,
        (if j = i then y j ^ 2 * ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
            Real.exp (-(2 * r)⁻¹ * y j ^ 2))
          else (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * r)⁻¹ * y j ^ 2)) := by
  simp only [normalizedGaussianKernel_apply, zero_sub, norm_neg]
  have hsq : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ j : Fin d, y j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hexp_arg : (-∑ j : Fin d, y j ^ 2) / (2 * r) = ∑ j : Fin d, -(2 * r)⁻¹ * y j ^ 2 := by
    simp only [div_eq_inv_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsq, hexp_arg, Real.exp_sum]
  have hprod : (∏ j : Fin d, (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
      Real.exp (-(2 * r)⁻¹ * y j ^ 2)) =
      (2 * Real.pi * r) ^ (-(d : ℝ) / 2) *
        ∏ j : Fin d, Real.exp (-(2 * r)⁻¹ * y j ^ 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    ring_nf
  calc y i ^ 2 * ((2 * Real.pi * r) ^ (-(d : ℝ) / 2) *
        ∏ j : Fin d, Real.exp (-(2 * r)⁻¹ * y j ^ 2))
      = y i ^ 2 * ∏ j : Fin d, (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(2 * r)⁻¹ * y j ^ 2) := by rw [hprod]
    _ = (y i ^ 2 * ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * r)⁻¹ * y i ^ 2))) *
          ∏ j ∈ Finset.univ.erase i,
            ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * r)⁻¹ * y j ^ 2)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        ring
    _ = ∏ j : Fin d,
          (if j = i then y j ^ 2 * ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
              Real.exp (-(2 * r)⁻¹ * y j ^ 2))
            else (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * r)⁻¹ * y j ^ 2)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]

private lemma integrable_coord_sq_mul_normalizedGaussianKernel (d : ℕ) {r : ℝ} (hr : 0 < r)
    (i : Fin d) :
    Integrable (fun y : Fin d → ℝ ↦ y i ^ 2 * normalizedGaussianKernel d r 0 (WithLp.toLp 2 y))
      volume := by
  have hfactor : (fun y : Fin d → ℝ ↦
        y i ^ 2 * normalizedGaussianKernel d r 0 (WithLp.toLp 2 y)) =
      fun y ↦ ∏ j : Fin d,
        (if j = i then y j ^ 2 * ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
            Real.exp (-(2 * r)⁻¹ * y j ^ 2))
          else (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * r)⁻¹ * y j ^ 2)) :=
    funext (coord_sq_mul_normalizedGaussianKernel_eq_prod d hr i)
  rw [hfactor]
  change Integrable (fun y : Fin d → ℝ ↦ ∏ j : Fin d,
      (if j = i then y j ^ 2 * ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(2 * r)⁻¹ * y j ^ 2))
        else (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * r)⁻¹ * y j ^ 2)))
    (Measure.pi (fun _ ↦ volume))
  refine Integrable.fintype_prod
    (f := fun j (t : ℝ) ↦
      if j = i then t ^ 2 * ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(2 * r)⁻¹ * t ^ 2))
        else (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * r)⁻¹ * t ^ 2))
    fun j ↦ ?_
  split_ifs
  · have hint_j : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-(2 * r)⁻¹ * t ^ 2)) volume := by
      have h2 : (fun t : ℝ ↦ t ^ 2 * Real.exp (-(2 * r)⁻¹ * t ^ 2)) =
          fun t : ℝ ↦ t ^ (2 : ℝ) * Real.exp (-(2 * r)⁻¹ * t ^ 2) := by
        ext t; norm_cast
      rw [h2]
      exact integrable_rpow_mul_exp_neg_mul_sq (by positivity) (by norm_num)
    exact (hint_j.const_mul ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2))).congr
      (Eventually.of_forall fun t ↦ by ring)
  · exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

private lemma integrable_finset_sum_univ {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] (f : ι → α → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i, f i x) μ := by
  classical
  have h : ∀ s : Finset ι, Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a).add ih
  exact h Finset.univ

private lemma integrable_norm_sq_mul_normalizedGaussianKernel (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z) volume := by
  have htrans : (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z) =
      fun z ↦ ‖z - x‖ ^ 2 * normalizedGaussianKernel d r 0 (z - x) := by
    ext z
    simp [norm_sub_rev]
  rw [htrans]
  have hint0 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ ^ 2 * normalizedGaussianKernel d r 0 z) volume := by
    rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
      (toLpMeasurableEquiv d).measurableEmbedding]
    have hexpand : ((fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖z‖ ^ 2 * normalizedGaussianKernel d r 0 z) ∘ WithLp.toLp 2) =
        fun y : Fin d → ℝ ↦
          ∑ i : Fin d, y i ^ 2 * normalizedGaussianKernel d r 0 (WithLp.toLp 2 y) := by
      ext y
      simp only [Function.comp_apply]
      have hsq : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ i : Fin d, y i ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs, sq_abs]
      rw [hsq, Finset.sum_mul]
    rw [hexpand]
    exact integrable_finset_sum_univ _ (integrable_coord_sq_mul_normalizedGaussianKernel d hr)
  exact hint0.comp_sub_right x

private lemma integral_finset_sum_univ {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype ι] (f : ι → α → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    ∫ x, ∑ i, f i x ∂μ = ∑ i, ∫ x, f i x ∂μ := by
  classical
  have h : ∀ s : Finset ι, ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      have hint_s : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
        clear ha ih heq
        induction s using Finset.induction_on with
        | empty => simp
        | insert b s' hb ih' =>
          have heq' : (fun x ↦ ∑ i ∈ insert b s', f i x) = fun x ↦ f b x + ∑ i ∈ s', f i x := by
            ext x; exact Finset.sum_insert hb
          rw [heq']
          exact (hf b).add ih'
      rw [heq, integral_add (hf a) hint_s]
      simp only [Finset.sum_insert ha, ih]
  exact h Finset.univ

private lemma integral_norm_sq_mul_normalizedGaussianKernel_eq (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d), ‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z =
      (d : ℝ) * r := by
  have htrans : ∫ z : EuclideanSpace ℝ (Fin d), ‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z =
      ∫ z : EuclideanSpace ℝ (Fin d), ‖z‖ ^ 2 * normalizedGaussianKernel d r 0 z := by
    have h1 : ∀ z : EuclideanSpace ℝ (Fin d),
        ‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z =
          ‖z + (-x)‖ ^ 2 * normalizedGaussianKernel d r 0 (z + (-x)) := by
      intro z
      simp only [normalizedGaussianKernel_apply, zero_sub, norm_neg, ← sub_eq_add_neg,
        norm_sub_rev]
    simp_rw [h1]
    exact integral_add_right_eq_self (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖z‖ ^ 2 * normalizedGaussianKernel d r 0 z) (-x)
  rw [htrans, ← (PiLp.volume_preserving_toLp (Fin d)).map_eq,
    integral_map (Continuous.measurable (by fun_prop) :
      Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))).aemeasurable
      (Continuous.aestronglyMeasurable (by unfold normalizedGaussianKernel; fun_prop))]
  have hexpand : ∀ y : Fin d → ℝ,
      ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
          normalizedGaussianKernel d r 0 (WithLp.toLp 2 y) =
        ∑ i : Fin d, (y i ^ 2 * normalizedGaussianKernel d r 0 (WithLp.toLp 2 y)) := by
    intro y
    have hsq : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ∑ i : Fin d, y i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, Finset.sum_mul]
  simp_rw [hexpand]
  rw [integral_finset_sum_univ _ (integrable_coord_sq_mul_normalizedGaussianKernel d hr)]
  have heval_term : ∀ i : Fin d,
      (∫ y : Fin d → ℝ, y i ^ 2 * normalizedGaussianKernel d r 0 (WithLp.toLp 2 y)) = r := by
    intro i
    have hfactor : (fun y : Fin d → ℝ ↦
          y i ^ 2 * normalizedGaussianKernel d r 0 (WithLp.toLp 2 y)) =
        fun y ↦ ∏ j : Fin d,
          (if j = i then y j ^ 2 * ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
              Real.exp (-(2 * r)⁻¹ * y j ^ 2))
            else (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * r)⁻¹ * y j ^ 2)) :=
      funext (coord_sq_mul_normalizedGaussianKernel_eq_prod d hr i)
    rw [hfactor]
    change ∫ y : Fin d → ℝ, ∏ j : Fin d,
        (if j = i then y j ^ 2 * ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
            Real.exp (-(2 * r)⁻¹ * y j ^ 2))
          else (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * r)⁻¹ * y j ^ 2))
      ∂Measure.pi (fun _ ↦ volume) = r
    rw [integral_fintype_prod_eq_prod
      (f := fun j (t : ℝ) ↦
        if j = i then t ^ 2 * ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
            Real.exp (-(2 * r)⁻¹ * t ^ 2))
          else (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * r)⁻¹ * t ^ 2))]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hother : ∀ j ∈ Finset.univ.erase i,
        (∫ t : ℝ, (if j = i then t ^ 2 * ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
            Real.exp (-(2 * r)⁻¹ * t ^ 2))
          else (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * r)⁻¹ * t ^ 2))) = 1 := by
      intro j hj
      simp only [Finset.ne_of_mem_erase hj, ↓reduceIte, integral_const_mul, integral_gaussian]
      have hsqrt : Real.sqrt (Real.pi / (2 * r)⁻¹) = (2 * Real.pi * r) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
        congr 1
        field_simp
      rw [hsqrt, ← Real.rpow_add (by positivity)]
      norm_num
    rw [Finset.prod_eq_one hother, mul_one]
    have h1d_sq : ∫ t : ℝ, t ^ 2 * Real.exp (-(2 * r)⁻¹ * t ^ 2) =
        r * Real.sqrt (2 * Real.pi * r) := by
      have hibp : ∫ t : ℝ, (t * (t * Real.exp (-(2 * r)⁻¹ * t ^ 2))) =
          ∫ t : ℝ, r * Real.exp (-(2 * r)⁻¹ * t ^ 2) := by
        have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -r * s * Real.exp (-(2 * r)⁻¹ * s ^ 2))
            (-r * Real.exp (-(2 * r)⁻¹ * t ^ 2) + t * (t * Real.exp (-(2 * r)⁻¹ * t ^ 2))) t := by
          intro t
          have h1 : HasDerivAt (fun s : ℝ ↦ -r * s) (-r) t := by
            simpa using (hasDerivAt_id t).const_mul (-r)
          have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(2 * r)⁻¹ * s ^ 2))
              (Real.exp (-(2 * r)⁻¹ * t ^ 2) * (-(2 * r)⁻¹ * (2 * t))) t := by
            simpa [Function.comp_def] using
              (Real.hasDerivAt_exp (-(2 * r)⁻¹ * t ^ 2)).comp t
                ((hasDerivAt_pow 2 t).const_mul (-(2 * r)⁻¹))
          convert h1.mul h2 using 1
          field_simp
        have hint1 : Integrable (fun t : ℝ ↦ -r * Real.exp (-(2 * r)⁻¹ * t ^ 2)) volume :=
          (integrable_exp_neg_mul_sq (by positivity)).const_mul _
        have hint2 : Integrable (fun t : ℝ ↦ t * (t * Real.exp (-(2 * r)⁻¹ * t ^ 2))) volume := by
          have h2 : (fun t : ℝ ↦ t * (t * Real.exp (-(2 * r)⁻¹ * t ^ 2))) =
              fun t : ℝ ↦ t ^ (2 : ℝ) * Real.exp (-(2 * r)⁻¹ * t ^ 2) := by
            ext t; norm_cast; ring
          rw [h2]
          exact integrable_rpow_mul_exp_neg_mul_sq (by positivity) (by norm_num)
        have hf_int : Integrable (fun s : ℝ ↦ -r * s * Real.exp (-(2 * r)⁻¹ * s ^ 2)) volume := by
          have h1 : (fun s : ℝ ↦ -r * s * Real.exp (-(2 * r)⁻¹ * s ^ 2)) =
              fun s : ℝ ↦ -r * (s ^ (1 : ℝ) * Real.exp (-(2 * r)⁻¹ * s ^ 2)) := by
            ext s; simp; ring
          rw [h1]
          exact (integrable_rpow_mul_exp_neg_mul_sq (by positivity) (by norm_num)).const_mul (-r)
        have hzero : ∫ t : ℝ, (-r * Real.exp (-(2 * r)⁻¹ * t ^ 2) +
            t * (t * Real.exp (-(2 * r)⁻¹ * t ^ 2))) = 0 :=
          integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hint1.add hint2) hf_int
        rw [integral_add hint1 hint2] at hzero
        have hneg : (∫ t : ℝ, -r * Real.exp (-(2 * r)⁻¹ * t ^ 2)) =
            -∫ t : ℝ, r * Real.exp (-(2 * r)⁻¹ * t ^ 2) := by
          simp_rw [neg_mul]
          exact integral_neg _
        linarith
      have hsq_eq : (fun t : ℝ ↦ t ^ 2 * Real.exp (-(2 * r)⁻¹ * t ^ 2)) =
          fun t : ℝ ↦ t * (t * Real.exp (-(2 * r)⁻¹ * t ^ 2)) := by ext t; ring
      rw [hsq_eq, hibp, integral_const_mul, integral_gaussian]
      congr 2
      field_simp
    calc ∫ t : ℝ, t ^ 2 * ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * Real.exp (-(2 * r)⁻¹ * t ^ 2))
        = (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
            ∫ t : ℝ, t ^ 2 * Real.exp (-(2 * r)⁻¹ * t ^ 2) := by
          rw [← integral_const_mul]
          congr 1; ext t; ring
      _ = (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * (r * Real.sqrt (2 * Real.pi * r)) := by
          rw [h1d_sq]
      _ = r * ((2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * (2 * Real.pi * r) ^ ((1 : ℝ) / 2)) := by
          rw [Real.sqrt_eq_rpow]; ring
      _ = r := by
          rw [← Real.rpow_add (by positivity)]
          norm_num
  simp_rw [heval_term]
  simp

/-- The normalized Gaussian kernel family `normalizedGaussianKernel d` is a valid bandwidth
kernel family on `EuclideanSpace ℝ (Fin d)` with constant integral `1`. -/
theorem isKernelBandwidthFamily_normalizedGaussianKernel (d : ℕ) :
    IsKernelBandwidthFamily (normalizedGaussianKernel (E := EuclideanSpace ℝ (Fin d)) d) := by
  refine ⟨fun r hr ↦ isRadialKernel_normalizedGaussianKernel d hr,
    ⟨1, fun r hr x ↦ integral_normalizedGaussianKernel_euclidean d hr x⟩, ?_⟩
  intro ν _ ⟨ρ, M, hρ_meas, hρ_bdd, hν⟩ x
  have hM_nonneg : 0 ≤ M := by
    have h0 := hρ_bdd x
    linarith
  have hbound : ∀ r : ℝ, 0 < r →
      ‖∫ z, ‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z ∂ν‖ ≤ M * ((d : ℝ) * r) := by
    intro r hr
    have hmeas : Measurable (fun z ↦ ENNReal.ofReal (ρ z)) := ENNReal.measurable_ofReal.comp hρ_meas
    rw [hν, integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hρ_bdd _).1]
    have hnonneg_int : 0 ≤ ∫ z, ρ z • (‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z) := by
      refine integral_nonneg fun z ↦ ?_
      simp only [smul_eq_mul]
      exact mul_nonneg (hρ_bdd z).1 (mul_nonneg (sq_nonneg _)
        ((isRadialKernel_normalizedGaussianKernel d hr).nonneg x z))
    rw [Real.norm_of_nonneg hnonneg_int]
    have hint_g : Integrable (fun z ↦ M * (‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z))
        volume :=
      (integrable_norm_sq_mul_normalizedGaussianKernel d hr x).const_mul M
    have hle : ∀ z, ρ z • (‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z) ≤
        M * (‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z) := by
      intro z
      simp only [smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hρ_bdd z).2
        (mul_nonneg (sq_nonneg _) ((isRadialKernel_normalizedGaussianKernel d hr).nonneg x z))
    have hint_f : Integrable (fun z ↦ ρ z • (‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z))
        volume := by
      refine hint_g.mono' (hρ_meas.aestronglyMeasurable.smul
        (integrable_norm_sq_mul_normalizedGaussianKernel d hr x).aestronglyMeasurable) ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (by
        simp only [smul_eq_mul]
        exact mul_nonneg (hρ_bdd z).1 (mul_nonneg (sq_nonneg _)
          ((isRadialKernel_normalizedGaussianKernel d hr).nonneg x z)))]
      exact hle z
    calc ∫ z, ρ z • (‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z)
        ≤ ∫ z, M * (‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z) :=
          integral_mono hint_f hint_g hle
      _ = M * ((d : ℝ) * r) := by
          rw [integral_const_mul, integral_norm_sq_mul_normalizedGaussianKernel_eq d hr x]
  refine squeeze_zero_norm' (a := fun r : ℝ ↦ M * ((d : ℝ) * r)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact hbound r hr
  · have hlim : Tendsto (fun r : ℝ ↦ M * ((d : ℝ) * r)) (𝓝[>] 0) (𝓝 (M * ((d : ℝ) * 0))) :=
      ((tendsto_id.const_mul (d : ℝ)).const_mul M).mono_left nhdsWithin_le_nhds
    simpa using hlim

/-- Lebesgue integral of the printed prefactor kernel
`(2 * π)^(-d / 2) * r^(-d) * exp(-‖x - z‖^2 / (2 * r))` (`article_v4.tex`, lines 460 and 497):
because the exponent denominator is `2 * r` (variance `r` rather than `r^2`), the integral over
`EuclideanSpace ℝ (Fin d)` equals `r ^ (-(d : ℝ) / 2)`. -/
theorem integral_printedGaussianPrefactor_euclidean (d : ℕ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ z : EuclideanSpace ℝ (Fin d),
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ)) * gaussianKernel r x z =
      r ^ (-(d : ℝ) / 2) := by
  rw [integral_const_mul, integral_gaussianKernel_euclidean d hr x]
  rw [Real.mul_rpow (by positivity) hr.le, ← mul_assoc,
    mul_comm ((2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ))), ← mul_assoc]
  have hpi : (2 * Real.pi) ^ ((d : ℝ) / 2) * (2 * Real.pi) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]
    have hexp : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  rw [hpi, one_mul, ← Real.rpow_add hr]
  congr 1
  ring

/-- For `d ≥ 1`, the printed Gaussian prefactor `(2 * π)^(-d / 2) * r^(-d) * gaussianKernel r x z`
does not have an `r`-independent Lebesgue integral, violating Definition 1(2) unless normalized as
`(2 * π * r)^(-d / 2)` (`normalizedGaussianKernel`). -/
theorem not_exists_const_integral_printedGaussianPrefactor {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ¬ ∃ C : ℝ, ∀ r : ℝ, 0 < r →
      ∫ z : EuclideanSpace ℝ (Fin d),
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ (-(d : ℝ)) * gaussianKernel r x z = C := by
  rintro ⟨C, hC⟩
  have h1 := hC 1 zero_lt_one
  have h4 := hC 4 (by norm_num)
  rw [integral_printedGaussianPrefactor_euclidean d zero_lt_one x, Real.one_rpow] at h1
  rw [integral_printedGaussianPrefactor_euclidean d (by norm_num) x] at h4
  have hneg : -(d : ℝ) / 2 < 0 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
    linarith
  have hlt : (4 : ℝ) ^ (-(d : ℝ) / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
  linarith

private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  calc u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma exp_neg_le_four_div_sq {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 4 / u ^ 2 := by
  have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith [Real.add_one_le_exp (u / 2)]
  have hsq : u ^ 2 / 4 ≤ Real.exp u := by
    calc u ^ 2 / 4 = (u / 2) ^ 2 := by ring
      _ ≤ (Real.exp (u / 2)) ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
          exact h1)
      _ = Real.exp u := by rw [sq, ← Real.exp_add]; ring_nf
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (by positivity)]
  nlinarith

/-- In dimensions `d ≤ 2`, Definition 1(3) holds unconditionally for every finite measure `ν`
(including every absolutely continuous probability measure without any boundedness condition on its
density). -/
theorem tendsto_integral_norm_sq_normalizedGaussianKernel_of_le_two {d : ℕ} (hd : d ≤ 2)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r ↦ ∫ z, ‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z ∂ν)
      (𝓝[>] 0) (𝓝 0) := by
  suffices h : Tendsto (fun r ↦ ∫ z, ‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) ∂ν)) by
    simpa using h
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ))
    ?_ ?_ (integrable_const (μ := ν) (2 : ℝ)) ?_
  · refine Eventually.of_forall fun r ↦ ?_
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z) := by
      simp only [normalizedGaussianKernel_apply]; fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
    refine Eventually.of_forall fun z ↦ ?_
    have hnn : 0 ≤ ‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z :=
      mul_nonneg (sq_nonneg _) ((isRadialKernel_normalizedGaussianKernel d hr0).nonneg x z)
    rw [Real.norm_of_nonneg hnn, normalizedGaussianKernel_apply]
    have hexp_le : ‖x - z‖ ^ 2 * Real.exp (-‖x - z‖ ^ 2 / (2 * r)) ≤ 2 * r := by
      have hu := mul_exp_neg_le_one (‖x - z‖ ^ 2 / (2 * r))
      have hrew : -(‖x - z‖ ^ 2 / (2 * r)) = -‖x - z‖ ^ 2 / (2 * r) := by ring
      rw [hrew, div_mul_eq_mul_div, div_le_one (by positivity)] at hu
      exact hu
    interval_cases d
    · have hsub : x = z := Subsingleton.elim x z
      simp [hsub]
    · calc ‖x - z‖ ^ 2 * ((2 * Real.pi * r) ^ (-(1 : ℕ) / 2 : ℝ) *
            Real.exp (-‖x - z‖ ^ 2 / (2 * r)))
          = (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) *
              (‖x - z‖ ^ 2 * Real.exp (-‖x - z‖ ^ 2 / (2 * r))) := by push_cast; ring
        _ ≤ (2 * Real.pi * r) ^ (-(1 : ℝ) / 2) * (2 * r) :=
            mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg (by positivity) _)
        _ = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * r ^ ((1 : ℝ) / 2) := by
            rw [Real.mul_rpow (by positivity) hr0.le]
            have hr_eq : r ^ (-(1 : ℝ) / 2) * r = r ^ ((1 : ℝ) / 2) := by
              conv_lhs => arg 2; rw [← Real.rpow_one r]
              rw [← Real.rpow_add hr0]
              norm_num
            calc ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * r ^ (-(1 : ℝ) / 2)) * (2 * r)
                = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * (r ^ (-(1 : ℝ) / 2) * r) := by ring
              _ = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * r ^ ((1 : ℝ) / 2) := by rw [hr_eq]
        _ ≤ 1 * 2 * 1 := by
            have hpi1 : (2 * Real.pi) ^ (-(1 : ℝ) / 2) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by norm_num)
            have hr_le1 : r ^ ((1 : ℝ) / 2) ≤ 1 :=
              Real.rpow_le_one hr0.le hr1.le (by norm_num)
            nlinarith [Real.rpow_nonneg hr0.le ((1 : ℝ) / 2)]
        _ = 2 := by ring
    · calc ‖x - z‖ ^ 2 * ((2 * Real.pi * r) ^ (-(2 : ℕ) / 2 : ℝ) *
            Real.exp (-‖x - z‖ ^ 2 / (2 * r)))
          = (2 * Real.pi * r)⁻¹ *
              (‖x - z‖ ^ 2 * Real.exp (-‖x - z‖ ^ 2 / (2 * r))) := by
            push_cast
            have hexp2 : -(2 : ℝ) / 2 = -1 := by norm_num
            rw [hexp2, Real.rpow_neg_one]
            ring
        _ ≤ (2 * Real.pi * r)⁻¹ * (2 * r) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = Real.pi⁻¹ := by field_simp
        _ ≤ 2 := by
            rw [inv_eq_one_div, div_le_iff₀ Real.pi_pos]
            linarith [Real.two_le_pi]
  · refine Eventually.of_forall fun z ↦ ?_
    by_cases hxz : x = z
    · simp [hxz]
    · have hc_pos : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxz)
      refine squeeze_zero_norm'
        (a := fun r : ℝ ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * (16 / ‖x - z‖ ^ 2) * r) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r ⟨hr0, hr1⟩
        have hnn : 0 ≤ ‖x - z‖ ^ 2 * normalizedGaussianKernel d r x z :=
          mul_nonneg (sq_nonneg _) ((isRadialKernel_normalizedGaussianKernel d hr0).nonneg x z)
        rw [Real.norm_of_nonneg hnn, normalizedGaussianKernel_apply]
        have hu_pos : 0 < ‖x - z‖ ^ 2 / (2 * r) := div_pos hc_pos (by positivity)
        have hexp4 := exp_neg_le_four_div_sq hu_pos
        have hrew : -(‖x - z‖ ^ 2 / (2 * r)) = -‖x - z‖ ^ 2 / (2 * r) := by ring
        rw [hrew] at hexp4
        have hr_pow : r ^ (-(d : ℝ) / 2) ≤ r⁻¹ := by
          rw [← Real.rpow_neg_one]
          refine Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le ?_
          have hd_le : (d : ℝ) ≤ 2 := Nat.cast_le.mpr hd
          linarith
        calc ‖x - z‖ ^ 2 * ((2 * Real.pi * r) ^ (-(d : ℝ) / 2) *
              Real.exp (-‖x - z‖ ^ 2 / (2 * r)))
            ≤ ‖x - z‖ ^ 2 * (((2 * Real.pi) ^ (-(d : ℝ) / 2) * r⁻¹) *
                (4 / (‖x - z‖ ^ 2 / (2 * r)) ^ 2)) := by
              rw [Real.mul_rpow (by positivity) hr0.le]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              exact mul_le_mul (mul_le_mul_of_nonneg_left hr_pow (by positivity))
                hexp4 (Real.exp_nonneg _) (by positivity)
          _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (16 / ‖x - z‖ ^ 2) * r := by
              field_simp; ring
      · have hlim : Tendsto
            (fun r : ℝ ↦ ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (16 / ‖x - z‖ ^ 2)) * r)
            (𝓝[>] (0 : ℝ))
            (𝓝 (((2 * Real.pi) ^ (-(d : ℝ) / 2) * (16 / ‖x - z‖ ^ 2)) * 0)) :=
          (tendsto_id.const_mul
            ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (16 / ‖x - z‖ ^ 2))).mono_left nhdsWithin_le_nhds
        simpa using hlim

private def singularBallDensity3D (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ‖z‖ ≤ 1 then (4 * Real.pi)⁻¹ * (‖z‖ ^ 2)⁻¹ else 0

private lemma measurable_singularBallDensity3D : Measurable singularBallDensity3D := by
  unfold singularBallDensity3D
  exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    (measurable_const.mul ((continuous_norm.measurable.pow_const 2).inv)) measurable_const

private lemma singularBallDensity3D_nonneg (z : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ singularBallDensity3D z := by
  unfold singularBallDensity3D
  split_ifs <;> positivity

private lemma integral_singularBallDensity3D_eq_one :
    ∫ z : EuclideanSpace ℝ (Fin 3), singularBallDensity3D z = 1 := by
  let f : ℝ → ℝ := fun t ↦ if t ≤ 1 then (4 * Real.pi)⁻¹ * (t ^ 2)⁻¹ else 0
  have hfun : singularBallDensity3D = fun z : EuclideanSpace ℝ (Fin 3) ↦ f ‖z‖ := rfl
  rw [hfun, integral_fun_norm_addHaar (μ := volume) (f := f)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      Real.pi * 4 / 3 := by
    simp only [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  have hrad : ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * f t = (4 * Real.pi)⁻¹ := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ t ^ 2 * f t)
        (Set.indicator (Set.Ioc 0 1) (fun _ ↦ (4 * Real.pi)⁻¹)) (Set.Ioi 0) := by
      intro t ht
      simp only [Set.mem_Ioi] at ht
      simp only [f, Set.indicator_apply, Set.mem_Ioc, ht, true_and]
      split_ifs with ht1
      · have hne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
        field_simp [hne]
      · simp
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 1 = Set.Ioc 0 1 :=
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioc, hinter]
    simp [Measure.real]
  rw [hvol, hrad]
  push_cast
  field_simp

/-- Counterexample in dimension `d = 3` demonstrating that Definition 1(3) (`article_v4.tex`,
line 143) fails if boundedness of the density `ρ` is omitted: for the absolutely continuous
probability density `ρ(z) = (4 * π)⁻¹ * ‖z‖⁻² * 1_{‖z‖ ≤ 1}` on `EuclideanSpace ℝ (Fin 3)` and
`x = 0`, `∫ z, ‖0 - z‖^2 * normalizedGaussianKernel 3 r 0 z ∂ν` converges to `(4 * π)⁻¹ ≠ 0`
as `r ↘ 0` rather than `0`. -/
theorem exists_absCont_probMeasure_not_tendsto_secondMoment_dim_three :
    ∃ (ρ : EuclideanSpace ℝ (Fin 3) → ℝ),
      Measurable ρ ∧ (∀ z, 0 ≤ ρ z) ∧ Integrable ρ volume ∧
      let ν := volume.withDensity (fun z ↦ ENNReal.ofReal (ρ z))
      IsProbabilityMeasure ν ∧ ν ≪ volume ∧
      Tendsto (fun r ↦ ∫ z, ‖(0 : EuclideanSpace ℝ (Fin 3)) - z‖ ^ 2 *
          normalizedGaussianKernel 3 r 0 z ∂ν)
        (𝓝[>] 0) (𝓝 (4 * Real.pi)⁻¹) ∧
      ¬ Tendsto (fun r ↦ ∫ z, ‖(0 : EuclideanSpace ℝ (Fin 3)) - z‖ ^ 2 *
          normalizedGaussianKernel 3 r 0 z ∂ν)
        (𝓝[>] 0) (𝓝 0) := by
  have hρ_int : Integrable singularBallDensity3D volume := by
    by_contra h
    have h0 := integral_undef h
    rw [integral_singularBallDensity3D_eq_one] at h0
    norm_num at h0
  let ν : Measure (EuclideanSpace ℝ (Fin 3)) :=
    volume.withDensity (fun z ↦ ENNReal.ofReal (singularBallDensity3D z))
  have hprob : IsProbabilityMeasure ν := by
    constructor
    dsimp [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int
        (Eventually.of_forall singularBallDensity3D_nonneg),
      integral_singularBallDensity3D_eq_one, ENNReal.ofReal_one]
  have habs : ν ≪ volume := withDensity_absolutelyContinuous volume _
  have hlim : Tendsto (fun r ↦ ∫ z, ‖(0 : EuclideanSpace ℝ (Fin 3)) - z‖ ^ 2 *
      normalizedGaussianKernel 3 r 0 z ∂ν) (𝓝[>] 0) (𝓝 (4 * Real.pi)⁻¹) := by
    have hev : (fun r ↦ ∫ z, ‖(0 : EuclideanSpace ℝ (Fin 3)) - z‖ ^ 2 *
        normalizedGaussianKernel 3 r 0 z ∂ν) =ᶠ[𝓝[>] 0]
        fun r ↦ (4 * Real.pi)⁻¹ *
          (1 - ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ,
            normalizedGaussianKernel 3 r 0 z) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hmeas : Measurable (fun z ↦ ENNReal.ofReal (singularBallDensity3D z)) :=
        ENNReal.measurable_ofReal.comp measurable_singularBallDensity3D
      dsimp only [ν]
      rw [integral_withDensity_eq_integral_toReal_smul hmeas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have hae : (fun z : EuclideanSpace ℝ (Fin 3) ↦
          (ENNReal.ofReal (singularBallDensity3D z)).toReal •
            (‖(0 : EuclideanSpace ℝ (Fin 3)) - z‖ ^ 2 *
              normalizedGaussianKernel 3 r 0 z)) =ᵐ[volume]
          Set.indicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
            (fun z ↦ (4 * Real.pi)⁻¹ * normalizedGaussianKernel 3 r 0 z) := by
        have h0_null : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _) ∈ ae volume :=
          compl_mem_ae_iff.mpr (measure_singleton 0)
        filter_upwards [h0_null] with z hz
        rw [ENNReal.toReal_ofReal (singularBallDensity3D_nonneg z), smul_eq_mul, zero_sub, norm_neg]
        change singularBallDensity3D z * (‖z‖ ^ 2 * normalizedGaussianKernel 3 r 0 z) =
          (Metric.closedBall 0 1).indicator
            (fun w ↦ (4 * Real.pi)⁻¹ * normalizedGaussianKernel 3 r 0 w) z
        rw [singularBallDensity3D]
        by_cases hz1 : ‖z‖ ≤ 1
        · have hmem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simpa using hz1
          simp only [hz1, ↓reduceIte, Set.indicator_of_mem hmem]
          have hne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
          field_simp [hne]
        · have hnmem : z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simpa using hz1
          simp only [hz1, ↓reduceIte, Set.indicator_of_notMem hnmem]
          ring
      rw [integral_congr_ae hae, integral_indicator measurableSet_closedBall,
        integral_const_mul]
      congr 1
      have hint_k :
          Integrable (normalizedGaussianKernel (E := EuclideanSpace ℝ (Fin 3)) 3 r 0) volume := by
        by_contra h
        have hu := integral_undef h
        rw [integral_normalizedGaussianKernel_euclidean 3 hr 0] at hu
        norm_num at hu
      have hsplit := integral_add_compl
        (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) measurableSet_closedBall hint_k
      rw [integral_normalizedGaussianKernel_euclidean 3 hr 0] at hsplit
      linarith
    rw [tendsto_congr' hev]
    have htail : Tendsto (fun r ↦ ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ,
        normalizedGaussianKernel 3 r 0 z) (𝓝[>] 0) (𝓝 0) := by
      have hint_g1 : Integrable (gaussianKernel (E := EuclideanSpace ℝ (Fin 3)) 1 0) volume := by
        by_contra h
        have hu := integral_undef h
        rw [integral_gaussianKernel_euclidean 3 zero_lt_one 0] at hu
        have hpos : (0 : ℝ) < (2 * Real.pi * 1) ^ ((3 : ℕ) / 2 : ℝ) := by positivity
        linarith
      refine squeeze_zero_norm'
        (a := fun r : ℝ ↦ (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (16 * 16) * (4 : ℝ) ^ 4 *
          ((2 * Real.pi * 1) ^ ((3 : ℕ) / 2 : ℝ)) * (r ^ ((5 : ℝ) / 2))) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with r ⟨hr0, hr4⟩
        have hnn : 0 ≤ ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ,
            normalizedGaussianKernel 3 r 0 z :=
          integral_nonneg fun z ↦ (isRadialKernel_normalizedGaussianKernel 3 hr0).nonneg 0 z
        rw [Real.norm_of_nonneg hnn]
        set c_r : ℝ := (2 * Real.pi * r) ^ (-(3 : ℝ) / 2) * Real.exp (-1 / (4 * r))
        have hint_k :
            Integrable (normalizedGaussianKernel (E := EuclideanSpace ℝ (Fin 3)) 3 r 0) volume := by
          by_contra h
          have hu := integral_undef h
          rw [integral_normalizedGaussianKernel_euclidean 3 hr0 0] at hu
          norm_num at hu
        have hpt : ∀ z ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ,
            normalizedGaussianKernel 3 r 0 z ≤ c_r * gaussianKernel 1 0 z := by
          intro z hz
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
          have hz2 : 1 ≤ ‖z‖ ^ 2 := by nlinarith
          simp only [normalizedGaussianKernel_apply, gaussianKernel_apply, zero_sub, norm_neg,
            mul_one, c_r, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
          rw [← Real.exp_add, Real.exp_le_exp]
          have h1 : -‖z‖ ^ 2 / (2 * r) = -‖z‖ ^ 2 / (4 * r) + -‖z‖ ^ 2 / (4 * r) := by ring
          have h2 : -‖z‖ ^ 2 / (4 * r) ≤ -1 / (4 * r) := by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_right hz2 (by positivity)
          have h3 : -‖z‖ ^ 2 / (4 * r) ≤ -‖z‖ ^ 2 / 2 := by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
          linarith
        have hcr_le : c_r ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (16 * 16) * (4 : ℝ) ^ 4 *
            r ^ ((5 : ℝ) / 2) := by
          dsimp [c_r]
          have hexp_split : Real.exp (-1 / (4 * r)) =
              Real.exp (-(1 / (8 * r))) * Real.exp (-(1 / (8 * r))) := by
            rw [← Real.exp_add]; congr 1; ring
          have he8 := exp_neg_le_four_div_sq (by positivity : (0 : ℝ) < 1 / (8 * r))
          have hexp_bound : Real.exp (-1 / (4 * r)) ≤ (16 * 16) * (4 : ℝ) ^ 4 * r ^ 4 := by
            rw [hexp_split]
            calc Real.exp (-(1 / (8 * r))) * Real.exp (-(1 / (8 * r)))
                ≤ (4 / (1 / (8 * r)) ^ 2) * (4 / (1 / (8 * r)) ^ 2) :=
                  mul_le_mul he8 he8 (Real.exp_nonneg _) (by positivity)
              _ = (16 * 16) * (4 : ℝ) ^ 4 * r ^ 4 := by field_simp; ring
          rw [Real.mul_rpow (by positivity) hr0.le]
          calc (2 * Real.pi) ^ (-(3 : ℝ) / 2) * r ^ (-(3 : ℝ) / 2) * Real.exp (-1 / (4 * r))
              ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) * r ^ (-(3 : ℝ) / 2) *
                  ((16 * 16) * (4 : ℝ) ^ 4 * r ^ 4) :=
                mul_le_mul_of_nonneg_left hexp_bound (by positivity)
            _ = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (16 * 16) * (4 : ℝ) ^ 4 *
                  (r ^ (-(3 : ℝ) / 2) * r ^ (4 : ℝ)) := by norm_cast; ring
            _ = (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (16 * 16) * (4 : ℝ) ^ 4 *
                  r ^ ((5 : ℝ) / 2) := by
                rw [← Real.rpow_add hr0]; norm_num
        calc ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ,
              normalizedGaussianKernel 3 r 0 z
            ≤ ∫ z in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)ᶜ,
                c_r * gaussianKernel 1 0 z :=
              setIntegral_mono_on hint_k.integrableOn (hint_g1.const_mul c_r).integrableOn
                measurableSet_closedBall.compl hpt
          _ ≤ ∫ z, c_r * gaussianKernel 1 0 z :=
              setIntegral_le_integral (hint_g1.const_mul c_r)
                (Eventually.of_forall fun z ↦ mul_nonneg (by dsimp [c_r]; positivity)
                  (by simp only [gaussianKernel_apply]; positivity))
          _ = c_r * ((2 * Real.pi * 1) ^ ((3 : ℕ) / 2 : ℝ)) := by
              rw [integral_const_mul, integral_gaussianKernel_euclidean 3 zero_lt_one 0]
          _ ≤ (2 * Real.pi) ^ (-(3 : ℝ) / 2) * (16 * 16) * (4 : ℝ) ^ 4 *
                ((2 * Real.pi * 1) ^ ((3 : ℕ) / 2 : ℝ)) * (r ^ ((5 : ℝ) / 2)) := by
              have hpos_g : (0 : ℝ) ≤ (2 * Real.pi * 1) ^ ((3 : ℕ) / 2 : ℝ) := by positivity
              nlinarith
      · have hrpow0 : Tendsto (fun r : ℝ ↦ r ^ ((5 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
          simpa using (Real.continuousAt_rpow_const 0 ((5 : ℝ) / 2)
            (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using hrpow0.const_mul
          ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * (16 * 16) * (4 : ℝ) ^ 4 *
            ((2 * Real.pi * 1) ^ ((3 : ℕ) / 2 : ℝ)))
    have hlim' := ((tendsto_const_nhds (x := (1 : ℝ))).sub htail).const_mul (4 * Real.pi)⁻¹
    simpa using hlim'
  refine ⟨singularBallDensity3D, measurable_singularBallDensity3D,
    singularBallDensity3D_nonneg, hρ_int, hprob, habs, hlim, ?_⟩
  intro hlim0
  have heq := tendsto_nhds_unique hlim hlim0
  have hne : (4 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  exact hne heq

end BandwidthFamily

/-! ### Unweighted and Locally Weighted Ensemble Moments -/

section EmpiricalMeans

variable {E F ι : Type*} [AddCommMonoid E] [Module ℝ E]
  [AddCommMonoid F] [Module ℝ F] [Fintype ι]

/-- Unweighted empirical ensemble mean `μ = (1 / J) ∑_j u^{(j)}`. -/
def empiricalMean (u : ι → E) : E :=
  ((Fintype.card ι : ℝ)⁻¹) • ∑ j, u j

/-- Definitional equation for `empiricalMean`. -/
theorem empiricalMean_def (u : ι → E) :
    empiricalMean u = ((Fintype.card ι : ℝ)⁻¹) • ∑ j, u j := rfl

/-- Unweighted empirical feature mean `μ_A = (1 / J) ∑_j A(u^{(j)})`. -/
def empiricalFeatureMean (A : E → F) (u : ι → E) : F :=
  empiricalMean (fun j ↦ A (u j))

omit [AddCommMonoid E] [Module ℝ E] in
/-- Definitional equation for `empiricalFeatureMean`. -/
theorem empiricalFeatureMean_def (A : E → F) (u : ι → E) :
    empiricalFeatureMean A u = ((Fintype.card ι : ℝ)⁻¹) • ∑ j, A (u j) := rfl

/-- Locally weighted ensemble mean field `μ^κ(x) = ∑_j κ^{(j)}(x) u^{(j)}`. -/
def weightedMean (κ : ι → E → ℝ) (u : ι → E) (x : E) : E :=
  ∑ j, κ j x • u j

/-- Definitional equation for `weightedMean`. -/
theorem weightedMean_def (κ : ι → E → ℝ) (u : ι → E) :
    weightedMean κ u = fun x ↦ ∑ j, κ j x • u j := rfl

@[simp, grind =]
theorem weightedMean_apply (κ : ι → E → ℝ) (u : ι → E) (x : E) :
    weightedMean κ u x = ∑ j, κ j x • u j := rfl

/-- Locally weighted feature mean field `μ_A^κ(x) = ∑_j κ^{(j)}(x) A(u^{(j)})`. -/
def weightedFeatureMean (κ : ι → E → ℝ) (A : E → F) (u : ι → E) (x : E) : F :=
  ∑ j, κ j x • A (u j)

omit [AddCommMonoid E] [Module ℝ E] in
/-- Definitional equation for `weightedFeatureMean`. -/
theorem weightedFeatureMean_def (κ : ι → E → ℝ) (A : E → F) (u : ι → E) :
    weightedFeatureMean κ A u = fun x ↦ ∑ j, κ j x • A (u j) := rfl

omit [AddCommMonoid E] [Module ℝ E] in
@[simp, grind =]
theorem weightedFeatureMean_apply (κ : ι → E → ℝ) (A : E → F) (u : ι → E) (x : E) :
    weightedFeatureMean κ A u x = ∑ j, κ j x • A (u j) := rfl

end EmpiricalMeans

section CovarianceOperators

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Fintype ι]

/-- Unweighted empirical parameter covariance operator
`C_{u,u} v = (1 / (J - 1)) ∑_j ⟪u^{(j)} - μ, v⟫ (u^{(j)} - μ)`. -/
def empiricalCovOp (u : ι → E) : E →L[ℝ] E :=
  ((Fintype.card ι - 1 : ℝ)⁻¹) •
    ∑ j, (innerSL ℝ (u j - empiricalMean u)).smulRight (u j - empiricalMean u)

/-- Definitional equation for `empiricalCovOp`. -/
theorem empiricalCovOp_def (u : ι → E) :
    empiricalCovOp u = ((Fintype.card ι - 1 : ℝ)⁻¹) •
      ∑ j, (innerSL ℝ (u j - empiricalMean u)).smulRight (u j - empiricalMean u) := rfl

@[simp, grind =]
theorem empiricalCovOp_apply (u : ι → E) (v : E) :
    empiricalCovOp u v =
      ((Fintype.card ι - 1 : ℝ)⁻¹) •
        ∑ j, ⟪u j - empiricalMean u, v⟫_ℝ • (u j - empiricalMean u) := by
  simp [empiricalCovOp_def, inner_sub_left]

/-- Unweighted empirical parameter-feature cross-covariance operator
`C_{u,A} w = (1 / (J - 1)) ∑_j ⟪A(u^{(j)}) - μ_A, w⟫ (u^{(j)} - μ)`. -/
def empiricalCrossCovOp (u : ι → E) (A : E → F) : F →L[ℝ] E :=
  ((Fintype.card ι - 1 : ℝ)⁻¹) •
    ∑ j, (innerSL ℝ (A (u j) - empiricalFeatureMean A u)).smulRight (u j - empiricalMean u)

/-- Definitional equation for `empiricalCrossCovOp`. -/
theorem empiricalCrossCovOp_def (u : ι → E) (A : E → F) :
    empiricalCrossCovOp u A = ((Fintype.card ι - 1 : ℝ)⁻¹) •
      ∑ j, (innerSL ℝ (A (u j) - empiricalFeatureMean A u)).smulRight (u j - empiricalMean u) :=
  rfl

@[simp, grind =]
theorem empiricalCrossCovOp_apply (u : ι → E) (A : E → F) (w : F) :
    empiricalCrossCovOp u A w =
      ((Fintype.card ι - 1 : ℝ)⁻¹) •
        ∑ j, ⟪A (u j) - empiricalFeatureMean A u, w⟫_ℝ • (u j - empiricalMean u) := by
  simp [empiricalCrossCovOp_def, inner_sub_left]

/-- Unweighted empirical feature-parameter cross-covariance operator
`C_{A,u} v = (1 / (J - 1)) ∑_j ⟪u^{(j)} - μ, v⟫ (A(u^{(j)}) - μ_A)`. -/
def empiricalFeatureParamCovOp (u : ι → E) (A : E → F) : E →L[ℝ] F :=
  ((Fintype.card ι - 1 : ℝ)⁻¹) •
    ∑ j, (innerSL ℝ (u j - empiricalMean u)).smulRight (A (u j) - empiricalFeatureMean A u)

/-- Definitional equation for `empiricalFeatureParamCovOp`. -/
theorem empiricalFeatureParamCovOp_def (u : ι → E) (A : E → F) :
    empiricalFeatureParamCovOp u A = ((Fintype.card ι - 1 : ℝ)⁻¹) •
      ∑ j, (innerSL ℝ (u j - empiricalMean u)).smulRight (A (u j) - empiricalFeatureMean A u) :=
  rfl

@[simp, grind =]
theorem empiricalFeatureParamCovOp_apply (u : ι → E) (A : E → F) (v : E) :
    empiricalFeatureParamCovOp u A v =
      ((Fintype.card ι - 1 : ℝ)⁻¹) •
        ∑ j, ⟪u j - empiricalMean u, v⟫_ℝ • (A (u j) - empiricalFeatureMean A u) := by
  simp [empiricalFeatureParamCovOp_def, inner_sub_left]

/-- Locally weighted ensemble parameter covariance operator field
`C_{u,u}^κ(x) v = ∑_j κ^{(j)}(x) ⟪u^{(j)} - μ^κ(x), v⟫ (u^{(j)} - μ^κ(x))`. -/
def weightedCovOp (κ : ι → E → ℝ) (u : ι → E) (x : E) : E →L[ℝ] E :=
  ∑ j, κ j x • (innerSL ℝ (u j - weightedMean κ u x)).smulRight (u j - weightedMean κ u x)

/-- Definitional equation for `weightedCovOp`. -/
theorem weightedCovOp_def (κ : ι → E → ℝ) (u : ι → E) (x : E) :
    weightedCovOp κ u x =
      ∑ j, κ j x • (innerSL ℝ (u j - weightedMean κ u x)).smulRight (u j - weightedMean κ u x) :=
  rfl

@[simp, grind =]
theorem weightedCovOp_apply (κ : ι → E → ℝ) (u : ι → E) (x v : E) :
    weightedCovOp κ u x v =
      ∑ j, κ j x • ⟪u j - weightedMean κ u x, v⟫_ℝ • (u j - weightedMean κ u x) := by
  simp [weightedCovOp_def, inner_sub_left, sum_inner, inner_smul_left]

/-- Locally weighted parameter-feature cross-covariance operator field
`C_{u,A}^κ(x) w = ∑_j κ^{(j)}(x) ⟪A(u^{(j)}) - μ_A^κ(x), w⟫ (u^{(j)} - μ^κ(x))`. -/
def weightedCrossCovOp (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x : E) : F →L[ℝ] E :=
  ∑ j, κ j x •
    (innerSL ℝ (A (u j) - weightedFeatureMean κ A u x)).smulRight (u j - weightedMean κ u x)

/-- Definitional equation for `weightedCrossCovOp`. -/
theorem weightedCrossCovOp_def (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x : E) :
    weightedCrossCovOp κ u A x = ∑ j, κ j x •
      (innerSL ℝ (A (u j) - weightedFeatureMean κ A u x)).smulRight (u j - weightedMean κ u x) :=
  rfl

@[simp, grind =]
theorem weightedCrossCovOp_apply (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x : E) (w : F) :
    weightedCrossCovOp κ u A x w =
      ∑ j, κ j x • ⟪A (u j) - weightedFeatureMean κ A u x, w⟫_ℝ • (u j - weightedMean κ u x) := by
  simp only [weightedCrossCovOp_def, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- Locally weighted feature-parameter cross-covariance operator field
`C_{A,u}^κ(x) v = ∑_j κ^{(j)}(x) ⟪u^{(j)} - μ^κ(x), v⟫ (A(u^{(j)}) - μ_A^κ(x))`. -/
def weightedFeatureParamCovOp (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x : E) : E →L[ℝ] F :=
  ∑ j, κ j x •
    (innerSL ℝ (u j - weightedMean κ u x)).smulRight (A (u j) - weightedFeatureMean κ A u x)

/-- Definitional equation for `weightedFeatureParamCovOp`. -/
theorem weightedFeatureParamCovOp_def (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x : E) :
    weightedFeatureParamCovOp κ u A x = ∑ j, κ j x •
      (innerSL ℝ (u j - weightedMean κ u x)).smulRight (A (u j) - weightedFeatureMean κ A u x) :=
  rfl

@[simp, grind =]
theorem weightedFeatureParamCovOp_apply (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x v : E) :
    weightedFeatureParamCovOp κ u A x v =
      ∑ j, κ j x • ⟪u j - weightedMean κ u x, v⟫_ℝ • (A (u j) - weightedFeatureMean κ A u x) := by
  simp [weightedFeatureParamCovOp_def, inner_sub_left, sum_inner, inner_smul_left]

/-- Fundamental centering identity: whenever the particle weights sum to `1` at `x`,
`∑_j κ^{(j)}(x) (u^{(j)} - μ^κ(x)) = 0`. -/
theorem sum_weighted_sub_weightedMean_eq_zero {κ : ι → E → ℝ} {x : E}
    (hsum : ∑ j, κ j x = 1) (u : ι → E) :
    ∑ j, κ j x • (u j - weightedMean κ u x) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul,
    weightedMean_apply, sub_self]

/-- Centering invariance in the feature slot: for any shift `b : F`, replacing `μ_A^κ(x)` by `b`
does not change `weightedCrossCovOp` when weights sum to `1`. -/
theorem weightedCrossCovOp_apply_eq_sub_const {κ : ι → E → ℝ} {x : E}
    (hsum : ∑ j, κ j x = 1) (u : ι → E) (A : E → F) (b : F) (w : F) :
    weightedCrossCovOp κ u A x w =
      ∑ j, κ j x • ⟪A (u j) - b, w⟫_ℝ • (u j - weightedMean κ u x) := by
  rw [weightedCrossCovOp_apply]
  have hdiff : ∀ j,
      κ j x • ⟪A (u j) - weightedFeatureMean κ A u x, w⟫_ℝ • (u j - weightedMean κ u x) =
        κ j x • ⟪A (u j) - b, w⟫_ℝ • (u j - weightedMean κ u x) +
          ⟪b - weightedFeatureMean κ A u x, w⟫_ℝ • (κ j x • (u j - weightedMean κ u x)) := by
    intro j
    have hsub : A (u j) - weightedFeatureMean κ A u x =
        (A (u j) - b) + (b - weightedFeatureMean κ A u x) := by abel
    rw [hsub, inner_add_left, add_smul, smul_add]
    congr 1
    rw [smul_smul, smul_smul, mul_comm]
  simp_rw [hdiff]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, sum_weighted_sub_weightedMean_eq_zero hsum u,
    smul_zero, add_zero]

/-- Centering invariance in the feature slot for `weightedFeatureParamCovOp`: for any shift
`b : F`, replacing `μ_A^κ(x)` by `b` does not change `weightedFeatureParamCovOp` when weights sum
to `1`. -/
theorem weightedFeatureParamCovOp_apply_eq_sub_const {κ : ι → E → ℝ} {x : E}
    (hsum : ∑ j, κ j x = 1) (u : ι → E) (A : E → F) (b : F) (v : E) :
    weightedFeatureParamCovOp κ u A x v =
      ∑ j, κ j x • ⟪u j - weightedMean κ u x, v⟫_ℝ • (A (u j) - b) := by
  rw [weightedFeatureParamCovOp_apply]
  have hdiff : ∀ j,
      κ j x • ⟪u j - weightedMean κ u x, v⟫_ℝ • (A (u j) - weightedFeatureMean κ A u x) =
        κ j x • ⟪u j - weightedMean κ u x, v⟫_ℝ • (A (u j) - b) +
          ⟪κ j x • (u j - weightedMean κ u x), v⟫_ℝ • (b - weightedFeatureMean κ A u x) := by
    intro j
    have hsub : A (u j) - weightedFeatureMean κ A u x =
        (A (u j) - b) + (b - weightedFeatureMean κ A u x) := by abel
    rw [hsub, smul_add, smul_add]
    congr 1
    rw [inner_smul_left, RCLike.conj_to_real, smul_smul]
  simp_rw [hdiff]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← sum_inner,
    sum_weighted_sub_weightedMean_eq_zero hsum u, inner_zero_left, zero_smul, add_zero]

/-- Symmetry of the locally weighted covariance operator `weightedCovOp κ u x`. -/
theorem isSymmetric_weightedCovOp (κ : ι → E → ℝ) (u : ι → E) (x : E) :
    (weightedCovOp κ u x : E →ₗ[ℝ] E).IsSymmetric := by
  intro v w
  simp only [ContinuousLinearMap.coe_coe, weightedCovOp_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (u j - weightedMean κ u x) v, real_inner_comm w (u j - weightedMean κ u x)]
  ring

/-- Quadratic form identity `⟪C_{u,u}^κ(x) v, v⟫ = ∑_j κ^{(j)}(x) ⟪u^{(j)} - μ^κ(x), v⟫^2`. -/
theorem inner_weightedCovOp_self_eq (κ : ι → E → ℝ) (u : ι → E) (x v : E) :
    ⟪weightedCovOp κ u x v, v⟫_ℝ =
      ∑ j, κ j x * ⟪u j - weightedMean κ u x, v⟫_ℝ ^ 2 := by
  simp only [weightedCovOp_apply, sum_inner, inner_smul_left, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- When all particle weights at `x` are nonnegative, `weightedCovOp κ u x` is positive
semidefinite (`0 ≤ ⟪C_{u,u}^κ(x) v, v⟫`). -/
theorem inner_weightedCovOp_self_nonneg {κ : ι → E → ℝ} {x : E}
    (hnonneg : ∀ j, 0 ≤ κ j x) (u : ι → E) (v : E) :
    0 ≤ ⟪weightedCovOp κ u x v, v⟫_ℝ := by
  rw [inner_weightedCovOp_self_eq]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnonneg j) (sq_nonneg _)

/-- Self-adjointness of `weightedCovOp κ u x` on a complete inner product space. -/
theorem isSelfAdjoint_weightedCovOp [CompleteSpace E] (κ : ι → E → ℝ) (u : ι → E) (x : E) :
    IsSelfAdjoint (weightedCovOp κ u x) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact isSymmetric_weightedCovOp κ u x

/-- The adjoint of `C_{A,u}^κ(x)` is `C_{u,A}^κ(x)`. -/
theorem adjoint_weightedFeatureParamCovOp_eq_weightedCrossCovOp [CompleteSpace E] [CompleteSpace F]
    (κ : ι → E → ℝ) (u : ι → E) (A : E → F) (x : E) :
    (weightedFeatureParamCovOp κ u A x).adjoint = weightedCrossCovOp κ u A x := by
  ext w
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [weightedFeatureParamCovOp_apply, weightedCrossCovOp_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm w (A (u j) - weightedFeatureMean κ A u x)]
  ring

end CovarianceOperators

/-! ### Linear EKI Gradient Descent Equivalence & Quadratic Symmetry Collapse -/

section MisfitAndLinearEKI

/-- Quadratic data-misfit functional `Φ(u) = (1 / 2) * ‖y - A(u)‖ ^ 2`. -/
def misfitFunctional {E F : Type*} [NormedAddCommGroup F] (A : E → F) (y : F) (u : E) : ℝ :=
  (1 / 2 : ℝ) * ‖y - A u‖ ^ 2

/-- Definitional equation for `misfitFunctional`. -/
theorem misfitFunctional_def {E F : Type*} [NormedAddCommGroup F] (A : E → F) (y : F) :
    misfitFunctional A y = fun u ↦ (1 / 2 : ℝ) * ‖y - A u‖ ^ 2 := rfl

@[simp, grind =]
theorem misfitFunctional_apply {E F : Type*} [NormedAddCommGroup F] (A : E → F) (y : F) (u : E) :
    misfitFunctional A y u = (1 / 2 : ℝ) * ‖y - A u‖ ^ 2 := rfl

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [Fintype ι]

/-- For a continuous linear forward operator `L : E →L[ℝ] F`, the Fréchet derivative of
`Φ(u) = (1 / 2) * ‖y - L(u)‖ ^ 2` at `u₀` is `v ↦ ⟪L*(L(u₀) - y), v⟫`. -/
theorem hasFDerivAt_misfitFunctional_linear (L : E →L[ℝ] F) (y : F) (u₀ : E) :
    HasFDerivAt (misfitFunctional L y) (innerSL ℝ (L.adjoint (L u₀ - y))) u₀ := by
  have h1 : HasFDerivAt (fun x : E ↦ L x - y) L u₀ := L.hasFDerivAt.sub_const y
  have hinner : HasFDerivAt (fun x : E ↦ ⟪L x - y, L x - y⟫_ℝ)
      ((fderivInnerCLM ℝ (L u₀ - y, L u₀ - y)).comp (L.prod L)) u₀ :=
    h1.inner ℝ h1
  have hhalf : HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * ⟪L x - y, L x - y⟫_ℝ)
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (L u₀ - y, L u₀ - y)).comp (L.prod L))) u₀ :=
    hinner.const_mul (1 / 2 : ℝ)
  have hfun : misfitFunctional L y = fun x : E ↦ (1 / 2 : ℝ) * ⟪L x - y, L x - y⟫_ℝ := by
    ext x
    simp [misfitFunctional_apply, norm_sub_rev]
  rw [hfun]
  convert hhalf using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul, innerSL_apply_apply,
    ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_comm (L v) (L u₀ - y)]
  ring

/-- Linear EKI gradient-descent equivalence: when `L : E →L[ℝ] F` is linear, the EKI vector field
`-C_{u,L}(L u^{(i)} - y)` equals the empirical-covariance-preconditioned gradient
`-C_{u,u} L*(L u^{(i)} - y)`. -/
theorem linear_eki_rhs_eq_preconditioned_grad (L : E →L[ℝ] F) (y : F) (u : ι → E) (i : ι) :
    -(empiricalCrossCovOp u L (L (u i) - y)) =
      -(empiricalCovOp u (L.adjoint (L (u i) - y))) := by
  congr 1
  simp only [empiricalCrossCovOp_apply, empiricalCovOp_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmean : empiricalFeatureMean L u = L (empiricalMean u) := by
    simp [empiricalFeatureMean_def, empiricalMean_def, map_smul, map_sum]
  rw [hmean, ← map_sub, ContinuousLinearMap.adjoint_inner_right]

/-- Locally weighted version of linear EKI gradient-descent equivalence: for linear `L`,
`-C_{u,L}^κ(x)(L u^{(i)} - y) = -C_{u,u}^κ(x) L*(L u^{(i)} - y)`. -/
theorem weighted_linear_eki_rhs_eq_preconditioned_grad (κ : ι → E → ℝ) (x : E)
    (L : E →L[ℝ] F) (y : F) (u : ι → E) (i : ι) :
    -(weightedCrossCovOp κ u L x (L (u i) - y)) =
      -(weightedCovOp κ u x (L.adjoint (L (u i) - y))) := by
  congr 1
  simp only [weightedCrossCovOp_apply, weightedCovOp_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmean : weightedFeatureMean κ L u x = L (weightedMean κ u x) := by
    simp [weightedFeatureMean_apply, weightedMean_apply, map_smul, map_sum]
  rw [hmean, ← map_sub, ContinuousLinearMap.adjoint_inner_right]

/-- Symmetric quadratic collapse: for `A(u) = u ^ 2` on `ℝ` and a symmetric two-particle
ensemble `![-a, a]`, the empirical cross-covariance operator `C_{u,A}` vanishes identically,
causing standard EKI to stall regardless of the observation `y`. -/
theorem empiricalCrossCovOp_sq_symmetric_two_eq_zero (a : ℝ) :
    empiricalCrossCovOp (![-a, a] : Fin 2 → ℝ) (fun t : ℝ ↦ t ^ 2) = 0 := by
  ext
  simp [empiricalCrossCovOp_apply, empiricalMean_def, empiricalFeatureMean_def, Fin.sum_univ_two]

end MisfitAndLinearEKI

end Papers.arxiv_2402_00027
