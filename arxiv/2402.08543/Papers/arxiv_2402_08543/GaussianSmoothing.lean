module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad, Arian Maleki, "Theoretical Analysis of Leave-one-out
Cross Validation for Non-differentiable Penalties under High-dimensional Settings",
arXiv:2402.08543 (v2), https://arxiv.org/abs/2402.08543. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multivariate Gaussian Smoothing of Non-Smooth Regularizers (`arXiv:2402.08543v2`)

Formalization of the multivariate Gaussian smoothing construction, regularity and uniform
approximation properties, remarks, and counterexamples from Section 3.1 and Appendix D.1 of Haolin
Zou, Arnab Auddy, Kamiar Rahnama Rad, and Arian Maleki, *Theoretical Analysis of Leave-one-out
Cross Validation for Non-differentiable Penalties under High-dimensional Settings*
(`arXiv:2402.08543v2`), built on `Mathlib`, `TauCeti`, and `Optimization`:

1. **Expectation and Lebesgue-kernel representations (`eq:gaussian_ralpha`)**:
   - Standard $p$-dimensional Gaussian density `stdGaussianDensity` with unit integral
     `integral_stdGaussianDensity` and expectation-based smoothing
     `gaussianSmooth r₀ α β = 𝔼_{u ~ N(0, I_p)}[r₀(β - α⁻¹ u)]`.
   - Change-of-variables identities `gaussianSmooth_eq_integral_density` and
     `gaussianSmooth_eq_mul_integral_density_sub` with the normalized $p$-variate kernel
     `α ^ p * stdGaussianDensity p (α • z)`.
2. **Structural preservation, uniform approximation, and analytic smoothness
   (`lem:gaussian_smooth`)**:
   - Nonnegativity (`gaussianSmooth_nonneg`), convexity (`convexOn_gaussianSmooth`,
     `convexOn_gaussianSmooth_of_polyBound`), and Lipschitz preservation
     (`lipschitzWith_gaussianSmooth`).
   - Uniform $L^\infty$ approximation for global $(L, k)$-Hölder functions with $k \in (0, 1]$
     (`abs_gaussianSmooth_sub_le`, `tendsto_iSup_abs_gaussianSmooth_sub`,
     `tendsto_iSup_subtype_abs_gaussianSmooth_sub`) and canonical metric-projection extension
     `r₀ ∘ Optimization.metricProj Θ` for $\Theta$-restricted $(L, k)$-Hölder functions on nonempty
     closed convex $\Theta$ (`tendsto_iSup_subtype_abs_gaussianSmooth_metricProj_sub`).
   - Real-analytic / $C^k$ smoothness under polynomial growth, $(L, k)$-Hölder continuity, or
     single-point Gaussian integrability for $\alpha > 1$
     (`contDiff_gaussianSmooth_of_polyBound`, `contDiff_gaussianSmooth`,
     `contDiff_gaussianSmooth_of_holder`, `contDiff_gaussianSmooth_of_integrable_gt_one`,
     `contDiffOn_gaussianSmooth_of_integrable_gt_one`).
3. **Appendix D.1 remarks on $(L, k)$-Hölder convex functions and seminorm regularizers**:
   - Global constancy of convex $(L, k)$-Hölder functions for $k \in (0, 1)$
     (`eq_const_of_convexOn_of_holder_lt_one`).
   - Automatic Lipschitz continuity, Gaussian integrability, $C^\infty$ smoothing, and uniform
     $L^\infty$ approximation for every `Seminorm ℝ (EuclideanSpace ℝ (Fin p))`
     (`exists_lipschitzWith_seminorm`, `integrable_seminorm_stdGaussian`,
     `contDiff_gaussianSmooth_seminorm`, `tendsto_iSup_abs_gaussianSmooth_seminorm`).

## Main declarations

- `Papers.«arxiv-2402.08543».stdGaussianDensity`,
  `Papers.«arxiv-2402.08543».integral_stdGaussianDensity`,
  `Papers.«arxiv-2402.08543».gaussianSmooth`,
  `Papers.«arxiv-2402.08543».gaussianSmooth_eq_integral_density`,
  `Papers.«arxiv-2402.08543».gaussianSmooth_eq_mul_integral_density_sub`,
  `Papers.«arxiv-2402.08543».gaussianSmooth_nonneg`,
  `Papers.«arxiv-2402.08543».convexOn_gaussianSmooth`,
  `Papers.«arxiv-2402.08543».convexOn_gaussianSmooth_of_polyBound`,
  `Papers.«arxiv-2402.08543».lipschitzWith_gaussianSmooth`,
  `Papers.«arxiv-2402.08543».abs_gaussianSmooth_sub_le`,
  `Papers.«arxiv-2402.08543».tendsto_iSup_abs_gaussianSmooth_sub`,
  `Papers.«arxiv-2402.08543».tendsto_iSup_subtype_abs_gaussianSmooth_sub`,
  `Papers.«arxiv-2402.08543».tendsto_iSup_subtype_abs_gaussianSmooth_metricProj_sub`,
  `Papers.«arxiv-2402.08543».contDiff_gaussianSmooth_of_polyBound`,
  `Papers.«arxiv-2402.08543».contDiff_gaussianSmooth`,
  `Papers.«arxiv-2402.08543».contDiff_gaussianSmooth_of_holder`,
  `Papers.«arxiv-2402.08543».contDiff_gaussianSmooth_of_integrable_gt_one`,
  `Papers.«arxiv-2402.08543».contDiffOn_gaussianSmooth_of_integrable_gt_one`.
- `Papers.«arxiv-2402.08543».exists_counterexample_gaussian_smooth_unnormalized`,
  `Papers.«arxiv-2402.08543».exists_counterexample_gaussian_smooth_restricted_domain`,
  `Papers.«arxiv-2402.08543».exists_counterexample_gaussian_smooth_holder_on_subset_not_integrable`,
  `Papers.«arxiv-2402.08543».exists_counterexample_gaussian_smooth_integrable_le_one`.
- `Papers.«arxiv-2402.08543».eq_const_of_convexOn_of_holder_lt_one`,
  `Papers.«arxiv-2402.08543».exists_lipschitzWith_seminorm`,
  `Papers.«arxiv-2402.08543».integrable_seminorm_stdGaussian`,
  `Papers.«arxiv-2402.08543».contDiff_gaussianSmooth_seminorm`,
  `Papers.«arxiv-2402.08543».tendsto_iSup_abs_gaussianSmooth_seminorm`.

## Source correspondence

Anchored to `Consistency_LO.tex` (`arXiv:2402.08543v2`):
- Eq. (3) (`\label{eq:gaussian_ralpha}`), `\label{lem:gaussian_smooth}` (lines 422–443), and
  Appendix `\label{subsec: approx_r}` (lines 1206–1267).
- Appendix D.1 remark on convex $(L, k)$-Hölder functions with $k \in (0, 1)$ (lines 1270–1278)
  and remark on norm/seminorm regularizers (lines 1285–1287).

## Formalization notes

Statement discrepancies in `arXiv:2402.08543v2` repaired and witnessed here:
- **Multivariate Jacobian $\alpha^p$, $\mathbb{R}^p$ vs. $\Theta$ domain, and global vs.
  $\Theta$-restricted Hölder continuity**: Eq. (3) writes $\int_\Theta r_0(\beta - z) \alpha
  \phi(\alpha z)\,dz$, Appendix D.1 (line 1216) extends $r_0$ by $0$ outside $\Theta$, and
  `\label{lem:gaussian_smooth}` (2) states Hölder continuity only on $\Theta$. Witnessed by
  `exists_counterexample_gaussian_smooth_unnormalized` ($p = 2$ unnormalized factor $\alpha$),
  `exists_counterexample_gaussian_smooth_restricted_domain` ($\Theta = [0, 1]$, $r_0 \equiv 1$ at
  boundary point $\beta = 1$), and
  `exists_counterexample_gaussian_smooth_holder_on_subset_not_integrable` ($\Theta$-restricted
  Hölder $r_0$ failing Gaussian integrability), with canonical metric-projection extension
  `tendsto_iSup_subtype_abs_gaussianSmooth_metricProj_sub`.
- **Integrability threshold $\alpha > 1$ in `\label{lem:gaussian_smooth}` (1)**: single-point
  Gaussian integrability yields smoothness for $\alpha > 1$
  (`contDiff_gaussianSmooth_of_integrable_gt_one`,
  `contDiffOn_gaussianSmooth_of_integrable_gt_one`), whereas at $\alpha = 1$ the convolution
  integral can diverge (`exists_counterexample_gaussian_smooth_integrable_le_one`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2402_08543

/-! ### 1. Gaussian Smoothing (`lem:gaussian_smooth`) -/

section GaussianSmoothing

/-- Standard $p$-dimensional multivariate Gaussian density
$\phi(z) = (2\pi)^{-p/2} \exp(-\|z\|_2^2 / 2)$ on `EuclideanSpace ℝ (Fin p)`. -/
def stdGaussianDensity (p : ℕ) (z : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (2 * Real.pi) ^ (-(p : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)

/-- Definitional unfolding of `stdGaussianDensity`. -/
theorem stdGaussianDensity_def (p : ℕ) (z : EuclideanSpace ℝ (Fin p)) :
    stdGaussianDensity p z =
      (2 * Real.pi) ^ (-(p : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2) := rfl

/-- Nonnegativity of `stdGaussianDensity`. -/
theorem stdGaussianDensity_nonneg (p : ℕ) (z : EuclideanSpace ℝ (Fin p)) :
    0 ≤ stdGaussianDensity p z := by
  rw [stdGaussianDensity_def]; positivity

/-- Strict positivity of `stdGaussianDensity`. -/
theorem stdGaussianDensity_pos (p : ℕ) (z : EuclideanSpace ℝ (Fin p)) :
    0 < stdGaussianDensity p z := by
  rw [stdGaussianDensity_def]; positivity

private lemma stdGaussian_eq_withDensity_density (p : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin p)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (stdGaussianDensity p z)) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  refine withDensity_congr_ae (.of_forall fun z ↦ congrArg ENNReal.ofReal ?_)
  rw [stdGaussianDensity_def, Fintype.card_fin]
  ring_nf

/-- Total Lebesgue integral of `stdGaussianDensity p` equals `1`. -/
theorem integral_stdGaussianDensity (p : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin p), stdGaussianDensity p z ∂volume = 1 := by
  have hprob :
      ∫ _z : EuclideanSpace ℝ (Fin p), (1 : ℝ) ∂stdGaussian (EuclideanSpace ℝ (Fin p)) = 1 := by
    simp
  rw [stdGaussian_eq_withDensity_density,
    integral_withDensity_eq_integral_toReal_smul
      (by unfold stdGaussianDensity; fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hprob
  simpa only [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg p _), smul_eq_mul, mul_one] using
    hprob

/-- Expectation-based Gaussian smoothing
$r_0^\alpha(\beta) = \mathbb{E}[r_0(\beta - \alpha^{-1} u)]$ with $u \sim \mathcal{N}(0, I_p)$
on `EuclideanSpace ℝ (Fin p)`. -/
def gaussianSmooth {p : ℕ} (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (α : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∫ u, r₀ (β - α⁻¹ • u) ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))

/-- Definitional unfolding of `gaussianSmooth`. -/
theorem gaussianSmooth_def {p : ℕ} (r₀ : EuclideanSpace ℝ (Fin p) → ℝ) (α : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    gaussianSmooth r₀ α β =
      ∫ u, r₀ (β - α⁻¹ • u) ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) := rfl

private lemma gaussianSmooth_eq_integral_mul_density {p : ℕ} (r₀ : EuclideanSpace ℝ (Fin p) → ℝ)
    (α : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    gaussianSmooth r₀ α β =
      ∫ u, stdGaussianDensity p u * r₀ (β - α⁻¹ • u) ∂volume := by
  rw [gaussianSmooth_def, stdGaussian_eq_withDensity_density,
    integral_withDensity_eq_integral_toReal_smul
      (by unfold stdGaussianDensity; fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg p u), smul_eq_mul]

/-- Lebesgue-integral form of `gaussianSmooth`: for `α > 0`, `gaussianSmooth r₀ α β` equals
`∫ z, r₀ (β - z) * (α ^ p * stdGaussianDensity p (α • z)) ∂volume`. -/
theorem gaussianSmooth_eq_integral_density {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {α : ℝ} (hα : 0 < α) (β : EuclideanSpace ℝ (Fin p)) :
    gaussianSmooth r₀ α β =
      ∫ z, r₀ (β - z) * (α ^ p * stdGaussianDensity p (α • z)) ∂volume := by
  rw [gaussianSmooth_eq_integral_mul_density]
  have hsub := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun u : EuclideanSpace ℝ (Fin p) ↦ stdGaussianDensity p u * r₀ (β - α⁻¹ • u)) α
    (hR := hα.le)
  rw [finrank_euclideanSpace_fin] at hsub
  have hmul : ∫ z, r₀ (β - z) * (α ^ p * stdGaussianDensity p (α • z)) ∂volume =
      α ^ p * ∫ z, stdGaussianDensity p (α • z) * r₀ (β - α⁻¹ • (α • z)) ∂volume := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
    ring
  rw [hmul, hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero p hα.ne'), one_mul]

/-- Shifted Lebesgue-integral form of `gaussianSmooth`: for `α > 0`, `gaussianSmooth r₀ α β` equals
`α ^ p * ∫ z, r₀ z * stdGaussianDensity p (α • (β - z)) ∂volume`. -/
theorem gaussianSmooth_eq_mul_integral_density_sub {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {α : ℝ} (hα : 0 < α) (β : EuclideanSpace ℝ (Fin p)) :
    gaussianSmooth r₀ α β =
      α ^ p * ∫ z, r₀ z * stdGaussianDensity p (α • (β - z)) ∂volume := by
  rw [gaussianSmooth_eq_integral_density hα β]
  have htrans := integral_sub_left_eq_self
    (fun z : EuclideanSpace ℝ (Fin p) ↦ r₀ z * stdGaussianDensity p (α • (β - z))) volume β
  calc ∫ z, r₀ (β - z) * (α ^ p * stdGaussianDensity p (α • z)) ∂volume
      = α ^ p * ∫ z, r₀ (β - z) * stdGaussianDensity p (α • (β - (β - z))) ∂volume := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        rw [sub_sub_cancel]
        ring
    _ = α ^ p * ∫ z, r₀ z * stdGaussianDensity p (α • (β - z)) ∂volume := by rw [htrans]

/-- Nonnegativity preservation under `gaussianSmooth`. -/
theorem gaussianSmooth_nonneg {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} (hr₀ : ∀ z, 0 ≤ r₀ z)
    (α : ℝ) (β : EuclideanSpace ℝ (Fin p)) : 0 ≤ gaussianSmooth r₀ α β :=
  integral_nonneg fun u ↦ hr₀ (β - α⁻¹ • u)

/-- Convexity preservation under `gaussianSmooth`. -/
theorem convexOn_gaussianSmooth {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {α : ℝ}
    (hr₀_conv : ConvexOn ℝ Set.univ r₀)
    (hr₀_int : ∀ β, Integrable (fun u ↦ r₀ (β - α⁻¹ • u))
      (stdGaussian (EuclideanSpace ℝ (Fin p)))) :
    ConvexOn ℝ Set.univ (gaussianSmooth r₀ α) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, gaussianSmooth_def]
  have hpt : ∀ u : EuclideanSpace ℝ (Fin p),
      r₀ ((a • x + b • y) - α⁻¹ • u) ≤ a * r₀ (x - α⁻¹ • u) + b * r₀ (y - α⁻¹ • u) := fun u ↦ by
    have hsplit : (a • x + b • y) - α⁻¹ • u = a • (x - α⁻¹ • u) + b • (y - α⁻¹ • u) := by
      have h1 : α⁻¹ • u = (a + b) • (α⁻¹ • u) := by rw [hab, one_smul]
      calc (a • x + b • y) - α⁻¹ • u = a • x + b • y - (a • (α⁻¹ • u) + b • (α⁻¹ • u)) := by
            rw [← add_smul, ← h1]
        _ = a • (x - α⁻¹ • u) + b • (y - α⁻¹ • u) := by simp only [smul_sub]; abel
    rw [hsplit]
    exact hr₀_conv.2 (mem_univ _) (mem_univ _) ha hb hab
  calc ∫ u, r₀ ((a • x + b • y) - α⁻¹ • u) ∂stdGaussian (EuclideanSpace ℝ (Fin p))
      ≤ ∫ u, (a * r₀ (x - α⁻¹ • u) + b * r₀ (y - α⁻¹ • u))
          ∂stdGaussian (EuclideanSpace ℝ (Fin p)) :=
        integral_mono (hr₀_int _) (((hr₀_int x).const_mul a).add ((hr₀_int y).const_mul b)) hpt
    _ = a * ∫ u, r₀ (x - α⁻¹ • u) ∂stdGaussian (EuclideanSpace ℝ (Fin p)) +
          b * ∫ u, r₀ (y - α⁻¹ • u) ∂stdGaussian (EuclideanSpace ℝ (Fin p)) := by
        rw [integral_add ((hr₀_int x).const_mul a) ((hr₀_int y).const_mul b),
          integral_const_mul, integral_const_mul]

private lemma continuous_of_holder {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {L k : ℝ}
    (hk : 0 < k) (hr₀ : ∀ x y, |r₀ x - r₀ y| ≤ L * ‖x - y‖ ^ k) :
    Continuous r₀ := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun y : EuclideanSpace ℝ (Fin p) ↦ L * ‖y - x‖ ^ k) (𝓝 x) (𝓝 0) := by
    have ht : Tendsto (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y - x‖) (𝓝 x) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id
    simpa [Real.zero_rpow hk.ne'] using (ht.rpow_const (.inr hk.le)).const_mul L
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hlim
  simpa only [Real.norm_eq_abs] using hr₀ y x

private lemma rpow_le_one_add_of_Ioc {r k : ℝ} (hr : 0 ≤ r) (hk : k ∈ Set.Ioc (0 : ℝ) 1) :
    r ^ k ≤ 1 + r := by
  rcases le_total r 1 with hle | hge
  · exact (Real.rpow_le_one hr hle hk.1.le).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le hge hk.2).trans (by rw [Real.rpow_one]; linarith)

private lemma integrable_comp_sub_smul_of_holder {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {L k : ℝ} (hL : 0 ≤ L) (hk : k ∈ Set.Ioc (0 : ℝ) 1)
    (hr₀ : ∀ x y, |r₀ x - r₀ y| ≤ L * ‖x - y‖ ^ k) (α : ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun u ↦ r₀ (β - α⁻¹ • u)) (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin p) ↦ r₀ (β - α⁻¹ • u)) :=
    (continuous_of_holder hk.1 hr₀).comp (continuous_const.sub (continuous_const_smul α⁻¹))
  have hnorm_int : Integrable (fun u : EuclideanSpace ℝ (Fin p) ↦ ‖u‖)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := IsGaussian.integrable_fun_id.norm
  have hbound : Integrable (fun u : EuclideanSpace ℝ (Fin p) ↦
      (|r₀ β| + L * |α⁻¹| ^ k) + (L * |α⁻¹| ^ k) * ‖u‖)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
    (integrable_const _).add (hnorm_int.const_mul _)
  refine hbound.mono' hcont.aestronglyMeasurable (.of_forall fun u ↦ ?_)
  have h1 : |r₀ (β - α⁻¹ • u) - r₀ β| ≤ L * |α⁻¹| ^ k * ‖u‖ ^ k := by
    have hsub := hr₀ (β - α⁻¹ • u) β
    rwa [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _), ← mul_assoc] at hsub
  have h2 : |r₀ (β - α⁻¹ • u)| ≤ |r₀ β| + L * |α⁻¹| ^ k * ‖u‖ ^ k := by
    linarith [abs_sub_abs_le_abs_sub (r₀ (β - α⁻¹ • u)) (r₀ β)]
  have h3 : ‖u‖ ^ k ≤ 1 + ‖u‖ := rpow_le_one_add_of_Ioc (norm_nonneg u) hk
  rw [Real.norm_eq_abs]
  nlinarith [mul_nonneg hL (Real.rpow_nonneg (abs_nonneg α⁻¹) k)]

/-- Lipschitz continuity preservation under `gaussianSmooth`. -/
theorem lipschitzWith_gaussianSmooth {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {L : ℝ≥0}
    (hr₀ : LipschitzWith L r₀) (α : ℝ) :
    LipschitzWith L (gaussianSmooth r₀ α) := by
  have hholder : ∀ x y, |r₀ x - r₀ y| ≤ (L : ℝ) * ‖x - y‖ ^ (1 : ℝ) := fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using hr₀.dist_le_mul x y
  have hint : ∀ β, Integrable (fun u ↦ r₀ (β - α⁻¹ • u))
      (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
    fun β ↦ integrable_comp_sub_smul_of_holder L.coe_nonneg ⟨zero_lt_one, le_rfl⟩ hholder α β
  refine LipschitzWith.of_dist_le_mul fun β₁ β₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, gaussianSmooth_def, gaussianSmooth_def,
    ← integral_sub (hint β₁) (hint β₂)]
  calc |∫ u, (r₀ (β₁ - α⁻¹ • u) - r₀ (β₂ - α⁻¹ • u)) ∂stdGaussian (EuclideanSpace ℝ (Fin p))|
      ≤ ∫ u, |r₀ (β₁ - α⁻¹ • u) - r₀ (β₂ - α⁻¹ • u)| ∂stdGaussian (EuclideanSpace ℝ (Fin p)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _u : EuclideanSpace ℝ (Fin p), (L : ℝ) * ‖β₁ - β₂‖
          ∂stdGaussian (EuclideanSpace ℝ (Fin p)) := by
        refine integral_mono (((hint β₁).sub (hint β₂)).abs) (integrable_const _) fun u ↦ ?_
        simpa [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] using
          hr₀.dist_le_mul (β₁ - α⁻¹ • u) (β₂ - α⁻¹ • u)
    _ = (L : ℝ) * ‖β₁ - β₂‖ := by simp [integral_const]

/-- Pointwise uniform approximation bound for Gaussian smoothing of a $(L, k)$-Hölder function
with $L \ge 0$, $k \in (0, 1]$, and $\alpha > 0$. -/
theorem abs_gaussianSmooth_sub_le {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {L k : ℝ}
    (hL : 0 ≤ L) (hk : k ∈ Set.Ioc (0 : ℝ) 1) (hr₀ : ∀ x y, |r₀ x - r₀ y| ≤ L * ‖x - y‖ ^ k)
    {α : ℝ} (hα : 0 < α) (β : EuclideanSpace ℝ (Fin p)) :
    |gaussianSmooth r₀ α β - r₀ β| ≤
      (L / α ^ k) * ∫ u : EuclideanSpace ℝ (Fin p), ‖u‖ ^ k
        ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  have hint : Integrable (fun u ↦ r₀ (β - α⁻¹ • u)) (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
    integrable_comp_sub_smul_of_holder hL hk hr₀ α β
  have hrpow_int : Integrable (fun u : EuclideanSpace ℝ (Fin p) ↦ ‖u‖ ^ k)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    have hnorm_int : Integrable (fun u : EuclideanSpace ℝ (Fin p) ↦ ‖u‖)
        (stdGaussian (EuclideanSpace ℝ (Fin p))) := IsGaussian.integrable_fun_id.norm
    refine ((integrable_const (1 : ℝ)).add hnorm_int).mono'
      (continuous_norm.rpow_const fun _ ↦ .inr hk.1.le).aestronglyMeasurable
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) k)]
    exact rpow_le_one_add_of_Ioc (norm_nonneg u) hk
  have hconst : ∫ _u : EuclideanSpace ℝ (Fin p), r₀ β ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) =
      r₀ β := by simp
  rw [gaussianSmooth_def, ← hconst, ← integral_sub hint (integrable_const (r₀ β))]
  calc |∫ u, (r₀ (β - α⁻¹ • u) - r₀ β) ∂stdGaussian (EuclideanSpace ℝ (Fin p))|
      ≤ ∫ u, |r₀ (β - α⁻¹ • u) - r₀ β| ∂stdGaussian (EuclideanSpace ℝ (Fin p)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ u, (L / α ^ k) * ‖u‖ ^ k ∂stdGaussian (EuclideanSpace ℝ (Fin p)) := by
        refine integral_mono (hint.sub (integrable_const _)).abs (hrpow_int.const_mul _) fun u ↦ ?_
        have hpt := hr₀ (β - α⁻¹ • u) β
        rwa [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hα.le),
          Real.mul_rpow (inv_nonneg.2 hα.le) (norm_nonneg u), Real.inv_rpow hα.le,
          ← mul_assoc, ← div_eq_mul_inv] at hpt
    _ = (L / α ^ k) * ∫ u, ‖u‖ ^ k ∂stdGaussian (EuclideanSpace ℝ (Fin p)) :=
        integral_const_mul _ _

/-- Uniform $L^\infty$ convergence $\sup_\beta |r_0^\alpha(\beta) - r_0(\beta)| \to 0$ as
$\alpha \to \infty$ for any $(L, k)$-Hölder function with $L \ge 0$ and $k \in (0, 1]$. -/
theorem tendsto_iSup_abs_gaussianSmooth_sub {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {L k : ℝ}
    (hL : 0 ≤ L) (hk : k ∈ Set.Ioc (0 : ℝ) 1) (hr₀ : ∀ x y, |r₀ x - r₀ y| ≤ L * ‖x - y‖ ^ k) :
    Filter.Tendsto (fun α ↦ ⨆ β : EuclideanSpace ℝ (Fin p), |gaussianSmooth r₀ α β - r₀ β|)
      Filter.atTop (𝓝 0) := by
  set M := ∫ u : EuclideanSpace ℝ (Fin p), ‖u‖ ^ k ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
  have hbound : ∀ α > 0,
      0 ≤ (⨆ β : EuclideanSpace ℝ (Fin p), |gaussianSmooth r₀ α β - r₀ β|) ∧
        (⨆ β : EuclideanSpace ℝ (Fin p), |gaussianSmooth r₀ α β - r₀ β|) ≤ (L / α ^ k) * M := by
    intro α hα
    have hbdd : BddAbove (Set.range fun β ↦ |gaussianSmooth r₀ α β - r₀ β|) :=
      ⟨(L / α ^ k) * M, by rintro _ ⟨β, rfl⟩; exact abs_gaussianSmooth_sub_le hL hk hr₀ hα β⟩
    exact ⟨le_ciSup_of_le hbdd 0 (abs_nonneg _),
      ciSup_le fun β ↦ abs_gaussianSmooth_sub_le hL hk hr₀ hα β⟩
  have hlim_rhs : Tendsto (fun α : ℝ ↦ (L / α ^ k) * M) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun α : ℝ ↦ L / α ^ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hk.1)
    simpa using hdiv.mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα using (hbound α hα).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα using (hbound α hα).2

/-- Uniform $L^\infty$ convergence $\sup_{\beta \in \Theta} |r_0^\alpha(\beta) - r_0(\beta)| \to 0$
as $\alpha \to \infty$ over any nonempty subset $\Theta \subseteq \mathbb{R}^p$ for any
$(L, k)$-Hölder function on $\mathbb{R}^p$ with $L \ge 0$ and $k \in (0, 1]$. -/
theorem tendsto_iSup_subtype_abs_gaussianSmooth_sub {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))} (hΘ : Θ.Nonempty) {L k : ℝ} (hL : 0 ≤ L)
    (hk : k ∈ Set.Ioc (0 : ℝ) 1) (hr₀ : ∀ x y, |r₀ x - r₀ y| ≤ L * ‖x - y‖ ^ k) :
    Filter.Tendsto (fun α ↦ ⨆ β : Θ, |gaussianSmooth r₀ α β - r₀ β|) Filter.atTop (𝓝 0) := by
  have : Nonempty Θ := hΘ.to_subtype
  obtain ⟨β₀, hβ₀⟩ := hΘ
  set M := ∫ u : EuclideanSpace ℝ (Fin p), ‖u‖ ^ k ∂(stdGaussian (EuclideanSpace ℝ (Fin p)))
  have hbound : ∀ α > 0,
      0 ≤ (⨆ β : Θ, |gaussianSmooth r₀ α β - r₀ β|) ∧
        (⨆ β : Θ, |gaussianSmooth r₀ α β - r₀ β|) ≤ (L / α ^ k) * M := by
    intro α hα
    have hbdd : BddAbove (Set.range fun β : Θ ↦ |gaussianSmooth r₀ α β - r₀ β|) :=
      ⟨(L / α ^ k) * M, by rintro _ ⟨β, rfl⟩; exact abs_gaussianSmooth_sub_le hL hk hr₀ hα β⟩
    exact ⟨le_ciSup_of_le hbdd ⟨β₀, hβ₀⟩ (abs_nonneg _),
      ciSup_le fun β ↦ abs_gaussianSmooth_sub_le hL hk hr₀ hα β⟩
  have hlim_rhs : Tendsto (fun α : ℝ ↦ (L / α ^ k) * M) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun α : ℝ ↦ L / α ^ k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hk.1)
    simpa using hdiv.mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα using (hbound α hα).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα using (hbound α hα).2

private lemma integrable_comp_sub_smul_of_polyBound {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hr₀_cont : Continuous r₀) {C : ℝ} {m : ℕ} (hpoly : ∀ z, |r₀ z| ≤ C * (1 + ‖z‖ ^ m))
    (α : ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun u ↦ r₀ (β - α⁻¹ • u)) (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin p))
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin p) ↦ r₀ (β - α⁻¹ • u)) :=
    hr₀_cont.comp (continuous_const.sub (continuous_const_smul α⁻¹))
  have hm_int : Integrable (fun u : EuclideanSpace ℝ (Fin p) ↦ ‖u‖ ^ m) μ :=
    (IsGaussian.memLp_id μ (m : ℝ≥0∞) (by simp)).integrable_norm_pow'
  have hbound : Integrable (fun u : EuclideanSpace ℝ (Fin p) ↦
      |C| * (1 + (2 : ℝ) ^ m * ‖β‖ ^ m) + (|C| * (2 : ℝ) ^ m * |α⁻¹| ^ m) * ‖u‖ ^ m) μ :=
    (integrable_const _).add (hm_int.const_mul _)
  refine hbound.mono' hcont.aestronglyMeasurable (.of_forall fun u ↦ ?_)
  have hC : 0 ≤ C := by
    have h0 := hpoly 0
    have h1 : (0 : ℝ) < 1 + ‖(0 : EuclideanSpace ℝ (Fin p))‖ ^ m := by positivity
    nlinarith [abs_nonneg (r₀ 0)]
  have hpow : ‖β - α⁻¹ • u‖ ^ m ≤ (2 : ℝ) ^ m * (‖β‖ ^ m + |α⁻¹| ^ m * ‖u‖ ^ m) := by
    have htri : ‖β - α⁻¹ • u‖ ≤ 2 * max ‖β‖ (|α⁻¹| * ‖u‖) := by
      calc ‖β - α⁻¹ • u‖ ≤ ‖β‖ + ‖α⁻¹ • u‖ := norm_sub_le β _
        _ = ‖β‖ + |α⁻¹| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 2 * max ‖β‖ (|α⁻¹| * ‖u‖) := by
            linarith [le_max_left ‖β‖ (|α⁻¹| * ‖u‖), le_max_right ‖β‖ (|α⁻¹| * ‖u‖)]
    have hmax : (max ‖β‖ (|α⁻¹| * ‖u‖)) ^ m ≤ ‖β‖ ^ m + |α⁻¹| ^ m * ‖u‖ ^ m := by
      rcases le_total ‖β‖ (|α⁻¹| * ‖u‖) with hle | hge
      · rw [max_eq_right hle, mul_pow]
        exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg β) m)
      · rw [max_eq_left hge]
        exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (abs_nonneg α⁻¹) m)
          (pow_nonneg (norm_nonneg u) m))
    calc ‖β - α⁻¹ • u‖ ^ m ≤ (2 * max ‖β‖ (|α⁻¹| * ‖u‖)) ^ m :=
          pow_le_pow_left₀ (norm_nonneg _) htri m
      _ = (2 : ℝ) ^ m * (max ‖β‖ (|α⁻¹| * ‖u‖)) ^ m := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ m * (‖β‖ ^ m + |α⁻¹| ^ m * ‖u‖ ^ m) := by gcongr
  rw [Real.norm_eq_abs]
  calc |r₀ (β - α⁻¹ • u)| ≤ C * (1 + ‖β - α⁻¹ • u‖ ^ m) := hpoly _
    _ = |C| * (1 + ‖β - α⁻¹ • u‖ ^ m) := by rw [abs_of_nonneg hC]
    _ ≤ |C| * (1 + (2 : ℝ) ^ m * (‖β‖ ^ m + |α⁻¹| ^ m * ‖u‖ ^ m)) := by gcongr
    _ = |C| * (1 + (2 : ℝ) ^ m * ‖β‖ ^ m) + (|C| * (2 : ℝ) ^ m * |α⁻¹| ^ m) * ‖u‖ ^ m := by ring

/-- Convexity preservation under `gaussianSmooth` for any continuous convex function with
polynomial growth. -/
theorem convexOn_gaussianSmooth_of_polyBound {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hr₀_cont : Continuous r₀) (hr₀_conv : ConvexOn ℝ Set.univ r₀)
    (hpoly : ∃ (C : ℝ) (m : ℕ), ∀ z, |r₀ z| ≤ C * (1 + ‖z‖ ^ m)) (α : ℝ) :
    ConvexOn ℝ Set.univ (gaussianSmooth r₀ α) :=
  let ⟨_, _, hpm⟩ := hpoly
  convexOn_gaussianSmooth hr₀_conv fun β ↦ integrable_comp_sub_smul_of_polyBound hr₀_cont hpm α β

private lemma integrable_poly_exp_linear_sub_sq {p : ℕ} {c : ℝ} (hc : 0 < c) (B C : ℝ) (hC : 0 ≤ C)
    (m : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦
      C * (1 + ‖z‖ ^ m) * Real.exp (B * ‖z‖ - c * ‖z‖ ^ 2)) volume := by
  have hgauss_c : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦
      Complex.exp (-((c / 2) * ‖z‖ ^ 2 : ℝ))) volume :=
    TauCeti.integrable_cexp_neg_mul_sq_norm (by positivity)
  have hgauss : Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦
      Real.exp (-(c / 2) * ‖z‖ ^ 2)) volume := by
    refine hgauss_c.re.congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [RCLike.re_to_complex,
      show (-(((c / 2) * ‖z‖ ^ 2 : ℝ) : ℂ)) = ((-(c / 2) * ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  set K₁ : ℝ := (m.factorial : ℝ) / ((c / 4) / 2) ^ m * Real.exp (c / 4)
  set K₂ : ℝ := Real.exp (B ^ 2 / c)
  have hmeas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin p) ↦
      C * (1 + ‖z‖ ^ m) * Real.exp (B * ‖z‖ - c * ‖z‖ ^ 2)) volume := by fun_prop
  refine (hgauss.const_mul (C * 2 * K₁ * K₂)).mono' hmeas (.of_forall fun z ↦ ?_)
  have hpoly : 1 + ‖z‖ ^ m ≤ 2 * (1 + ‖z‖) ^ m := by
    have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg z])
    have h2 : ‖z‖ ^ m ≤ (1 + ‖z‖) ^ m :=
      pow_le_pow_left₀ (norm_nonneg z) (by linarith) m
    linarith
  have hc4 : 0 < c / 4 := by positivity
  have h1 : (1 + ‖z‖) ^ m * Real.exp (-(c / 4) * ‖z‖ ^ 2) ≤ K₁ :=
    TauCeti.one_add_pow_mul_exp_neg_mul_sq_le hc4 m
  have h2 : Real.exp (B * ‖z‖ - (c / 4) * ‖z‖ ^ 2) ≤ K₂ := by
    refine Real.exp_le_exp.2 ?_
    have hsq : 0 ≤ (B - (c / 2) * ‖z‖) ^ 2 := sq_nonneg _
    have hle : c * (B * ‖z‖ - (c / 4) * ‖z‖ ^ 2) ≤ B ^ 2 := by nlinarith
    exact (le_div_iff₀ hc).2 (by linarith)
  have hexp_split : Real.exp (B * ‖z‖ - c * ‖z‖ ^ 2) =
      Real.exp (-(c / 4) * ‖z‖ ^ 2) * Real.exp (B * ‖z‖ - (c / 4) * ‖z‖ ^ 2) *
        Real.exp (-(c / 2) * ‖z‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hK₂ : 0 ≤ K₂ := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (by positivity), hexp_split]
  calc C * (1 + ‖z‖ ^ m) * (Real.exp (-(c / 4) * ‖z‖ ^ 2) *
        Real.exp (B * ‖z‖ - (c / 4) * ‖z‖ ^ 2) * Real.exp (-(c / 2) * ‖z‖ ^ 2))
      ≤ C * (2 * (1 + ‖z‖) ^ m) * (Real.exp (-(c / 4) * ‖z‖ ^ 2) *
          K₂ * Real.exp (-(c / 2) * ‖z‖ ^ 2)) := by
        gcongr
    _ = C * 2 * ((1 + ‖z‖) ^ m * Real.exp (-(c / 4) * ‖z‖ ^ 2)) * K₂ *
          Real.exp (-(c / 2) * ‖z‖ ^ 2) := by ring
    _ ≤ C * 2 * K₁ * K₂ * Real.exp (-(c / 2) * ‖z‖ ^ 2) := by
        gcongr

private lemma analyticAt_integral_gaussian_tilt {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hr₀_cont : Continuous r₀) {α : ℝ}
    (hint : ∀ B : ℝ,
      Integrable (fun z ↦ |r₀ z| * Real.exp (B * ‖z‖ - (α ^ 2 / 2) * ‖z‖ ^ 2)) volume)
    (β₀ : EuclideanSpace ℝ (Fin p)) :
    AnalyticAt ℝ
      (fun β : EuclideanSpace ℝ (Fin p) ↦
        ∫ z, (r₀ z * Real.exp (-(α ^ 2 / 2) * ‖z‖ ^ 2)) * Real.exp (α ^ 2 * ⟪β, z⟫_ℝ) ∂volume)
      β₀ := by
  let E := EuclideanSpace ℝ (Fin p)
  set c : ℝ := α ^ 2 / 2
  let w₀ : E → ℝ := fun z ↦ r₀ z * Real.exp (-c * ‖z‖ ^ 2) * Real.exp (α ^ 2 * ⟪β₀, z⟫_ℝ)
  let ℓ : E → E →L[ℝ] ℝ := fun z ↦ (α ^ 2) • InnerProductSpace.toDual ℝ E z
  let Q : E → (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ :=
    fun z n ↦ (n.factorial : ℝ)⁻¹ •
      ((ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (1 : ℝ)).compContinuousLinearMap fun _ ↦ ℓ z)
  let M : E → (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℝ :=
    fun z n ↦ w₀ z • Q z n
  have hℓ_cont : Continuous ℓ :=
    (InnerProductSpace.toDual ℝ E).continuous.const_smul (α ^ 2)
  have hw₀_cont : Continuous w₀ := by
    refine (hr₀_cont.mul (Real.continuous_exp.comp ?_)).mul (Real.continuous_exp.comp ?_)
    · fun_prop
    · exact continuous_const.mul (continuous_const.inner continuous_id)
  have hM_cont : ∀ n : ℕ, Continuous (fun z : E ↦ M z n) := fun n ↦ by
    refine hw₀_cont.smul (Continuous.const_smul ?_ (n.factorial : ℝ)⁻¹)
    exact ((ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (1 : ℝ)).compContinuousLinearMapLRight
      ).cont.comp (continuous_pi fun _ ↦ hℓ_cont)
  have hQ_norm : ∀ z : E, ∀ n : ℕ, ‖Q z n‖ ≤ (n.factorial : ℝ)⁻¹ * (α ^ 2 * ‖z‖) ^ n :=
    fun z n ↦ by
      have hℓ_norm : ‖ℓ z‖ ≤ α ^ 2 * ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg α),
          (InnerProductSpace.toDual ℝ E).norm_map]
      have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (1 : ℝ)) (fun _ : Fin n ↦ ℓ z)
      rw [ContinuousMultilinearMap.norm_mkPiRing, norm_one, one_mul, Finset.prod_const,
        Finset.card_fin] at hcomp
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hcomp.trans (pow_le_pow_left₀ (norm_nonneg _) hℓ_norm n))
        (inv_nonneg.2 (Nat.cast_nonneg _))
  have hw₀_bound : ∀ z : E,
      |w₀ z| ≤ |r₀ z| * Real.exp (α ^ 2 * ‖β₀‖ * ‖z‖ - c * ‖z‖ ^ 2) :=
    fun z ↦ by
      have h1 : α ^ 2 * ⟪β₀, z⟫_ℝ ≤ α ^ 2 * ‖β₀‖ * ‖z‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (real_inner_le_norm β₀ z) (sq_nonneg α)
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
        mul_assoc (|r₀ z|), ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (abs_nonneg _)
  have hM_norm_le : ∀ (z : E) (n : ℕ) (r : ℝ), 0 ≤ r →
      ‖M z n‖ * r ^ n ≤ |r₀ z| * Real.exp (α ^ 2 * (‖β₀‖ + r) * ‖z‖ - c * ‖z‖ ^ 2) := by
    intro z n r hr
    have hterm : (n.factorial : ℝ)⁻¹ * (α ^ 2 * r * ‖z‖) ^ n ≤ Real.exp (α ^ 2 * r * ‖z‖) := by
      rw [← div_eq_inv_mul]
      exact Real.pow_div_factorial_le_exp _ (by positivity) n
    calc ‖M z n‖ * r ^ n = (|w₀ z| * ‖Q z n‖) * r ^ n := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |w₀ z| * ((n.factorial : ℝ)⁻¹ * (α ^ 2 * ‖z‖) ^ n) * r ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hQ_norm z n) (abs_nonneg _)) (pow_nonneg hr n)
      _ = |w₀ z| * ((n.factorial : ℝ)⁻¹ * (α ^ 2 * r * ‖z‖) ^ n) := by
          rw [mul_assoc (α ^ 2) r ‖z‖, mul_comm r ‖z‖, ← mul_assoc (α ^ 2) ‖z‖ r, mul_pow]; ring
      _ ≤ (|r₀ z| * Real.exp (α ^ 2 * ‖β₀‖ * ‖z‖ - c * ‖z‖ ^ 2)) *
            Real.exp (α ^ 2 * r * ‖z‖) :=
          mul_le_mul (hw₀_bound z) hterm (by positivity) (by positivity)
      _ = |r₀ z| * Real.exp (α ^ 2 * (‖β₀‖ + r) * ‖z‖ - c * ‖z‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hM_int : ∀ n : ℕ, Integrable (fun z : E ↦ M z n) volume := fun n ↦ by
    refine (hint (α ^ 2 * (‖β₀‖ + 1))).mono'
      (hM_cont n).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    simpa only [one_pow, mul_one] using hM_norm_le z n 1 zero_le_one
  have hsum_majorant : ∀ (r : ℝ), 0 ≤ r →
      Summable (fun n : ℕ ↦ ∫ z : E, ‖M z n‖ * r ^ n ∂volume) := by
    intro r hr
    have hmajor := hint (α ^ 2 * (‖β₀‖ + r))
    refine summable_of_sum_range_le
      (c := ∫ z : E, |r₀ z| * Real.exp (α ^ 2 * (‖β₀‖ + r) * ‖z‖ - c * ‖z‖ ^ 2) ∂volume)
      (fun n ↦ integral_nonneg fun z ↦ by positivity) fun N ↦ ?_
    have hint_n : ∀ n : ℕ, Integrable (fun z : E ↦ ‖M z n‖ * r ^ n) volume :=
      fun n ↦ (hM_int n).norm.mul_const _
    rw [← integral_finsetSum _ fun n _ ↦ hint_n n]
    refine integral_mono (integrable_finsetSum _ fun n _ ↦ hint_n n) hmajor fun z ↦ ?_
    have hsum_exp : ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (α ^ 2 * r * ‖z‖) ^ n ≤
        Real.exp (α ^ 2 * r * ‖z‖) := by
      have hle := Real.sum_le_exp_of_nonneg (x := α ^ 2 * r * ‖z‖) (by positivity) N
      refine hle.trans_eq' (Finset.sum_congr rfl fun n _ ↦ ?_)
      rw [div_eq_inv_mul, mul_comm]
    calc ∑ n ∈ Finset.range N, ‖M z n‖ * r ^ n
        = ∑ n ∈ Finset.range N, |w₀ z| * ‖Q z n‖ * r ^ n := by
          refine Finset.sum_congr rfl fun n _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ n ∈ Finset.range N, |w₀ z| * ((n.factorial : ℝ)⁻¹ * (α ^ 2 * r * ‖z‖) ^ n) := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hpow_eq : (α ^ 2 * ‖z‖) ^ n * r ^ n = (α ^ 2 * r * ‖z‖) ^ n := by
            rw [← mul_pow]; congr 1; ring
          calc |w₀ z| * ‖Q z n‖ * r ^ n
              ≤ |w₀ z| * ((n.factorial : ℝ)⁻¹ * (α ^ 2 * ‖z‖) ^ n) * r ^ n :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hQ_norm z n) (abs_nonneg _)) (pow_nonneg hr n)
            _ = |w₀ z| * ((n.factorial : ℝ)⁻¹ * (α ^ 2 * r * ‖z‖) ^ n) := by
                rw [← hpow_eq]; ring
      _ = |w₀ z| * ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ * (α ^ 2 * r * ‖z‖) ^ n := by
          rw [← Finset.mul_sum]
      _ ≤ (|r₀ z| * Real.exp (α ^ 2 * ‖β₀‖ * ‖z‖ - c * ‖z‖ ^ 2)) *
            Real.exp (α ^ 2 * r * ‖z‖) :=
          mul_le_mul (hw₀_bound z) hsum_exp
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = |r₀ z| * Real.exp (α ^ 2 * (‖β₀‖ + r) * ‖z‖ - c * ‖z‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  let P : FormalMultilinearSeries ℝ E ℝ := fun n ↦ ∫ z : E, M z n ∂volume
  have hP_rad : P.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ P.le_radius_of_summable ?_
    refine (hsum_majorant (r : ℝ) r.2).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hnorm := norm_integral_le_integral_norm (μ := (volume : Measure E)) (fun z : E ↦ M z n)
    have hmul := mul_le_mul_of_nonneg_right hnorm (pow_nonneg r.2 n)
    rwa [← integral_mul_const] at hmul
  have hball : HasFPowerSeriesOnBall
      (fun β : E ↦ ∫ z, (r₀ z * Real.exp (-c * ‖z‖ ^ 2)) * Real.exp (α ^ 2 * ⟪β, z⟫_ℝ) ∂volume)
      P β₀ ⊤ := by
    refine ⟨hP_rad.ge, WithTop.top_pos, fun {h} _ ↦ ?_⟩
    have hP_apply : ∀ n : ℕ, P n (fun _ ↦ h) = ∫ z : E, (M z n) (fun _ ↦ h) ∂volume := fun n ↦
      ContinuousMultilinearMap.integral_apply (hM_int n) (fun _ ↦ h)
    have hMn_int : ∀ n : ℕ, Integrable (fun z : E ↦ (M z n) (fun _ ↦ h)) volume := fun n ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) ℝ (fun _ ↦ h)).integrable_comp
        (hM_int n)
    have hMn_sum : Summable (fun n : ℕ ↦ ∫ z : E, ‖(M z n) (fun _ ↦ h)‖ ∂volume) := by
      refine (hsum_majorant ‖h‖ (norm_nonneg h)).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
      refine integral_mono (hMn_int n).norm ((hM_int n).norm.mul_const _) fun z ↦ ?_
      simpa only [Finset.prod_const, Finset.card_fin] using
        (M z n).le_opNorm (fun _ : Fin n ↦ h)
    have hhasSum := hasSum_integral_of_summable_integral_norm hMn_int hMn_sum
    have htsum_pt : ∀ z : E, (∑' n : ℕ, (M z n) (fun _ ↦ h)) =
        (r₀ z * Real.exp (-c * ‖z‖ ^ 2)) * Real.exp (α ^ 2 * ⟪β₀ + h, z⟫_ℝ) := fun z ↦ by
      have hterm : ∀ n : ℕ, (M z n) (fun _ ↦ h) =
          w₀ z * ((n.factorial : ℝ)⁻¹ * (α ^ 2 * ⟪h, z⟫_ℝ) ^ n) := fun n ↦ by
        simp only [M, Q, ℓ, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousMultilinearMap.mkPiRing_apply, InnerProductSpace.toDual_apply_apply,
          real_inner_comm z h, smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin]
      simp_rw [hterm, tsum_mul_left]
      have hexp_tsum : ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * (α ^ 2 * ⟪h, z⟫_ℝ) ^ n =
          Real.exp (α ^ 2 * ⟪h, z⟫_ℝ) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
        rfl
      rw [hexp_tsum]
      dsimp only [w₀]
      rw [mul_assoc (r₀ z * Real.exp (-c * ‖z‖ ^ 2)), ← Real.exp_add, inner_add_left, mul_add]
    simp_rw [hP_apply]
    convert hhasSum using 1
    exact integral_congr_ae (.of_forall fun z ↦ (htsum_pt z).symm)
  exact ⟨P, ⊤, hball⟩

private lemma contDiff_gaussianSmooth_of_tilt_integrable {p : ℕ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} (hr₀_cont : Continuous r₀) {α : ℝ} (hα : 0 < α)
    (hint : ∀ B : ℝ,
      Integrable (fun z ↦ |r₀ z| * Real.exp (B * ‖z‖ - (α ^ 2 / 2) * ‖z‖ ^ 2)) volume) :
    ContDiff ℝ ⊤ (gaussianSmooth r₀ α) := by
  let E := EuclideanSpace ℝ (Fin p)
  set c : ℝ := α ^ 2 / 2
  let pref : E → ℝ :=
    fun β ↦ α ^ p * (2 * Real.pi) ^ (-(p : ℝ) / 2) * Real.exp (-c * ‖β‖ ^ 2)
  let G : E → ℝ :=
    fun β ↦ ∫ z : E, (r₀ z * Real.exp (-c * ‖z‖ ^ 2)) * Real.exp (α ^ 2 * ⟪β, z⟫_ℝ) ∂volume
  have heq : gaussianSmooth r₀ α = fun β ↦ pref β * G β := by
    ext β
    rw [gaussianSmooth_eq_mul_integral_density_sub hα β]
    have hsplit : ∀ z : E,
        r₀ z * stdGaussianDensity p (α • (β - z)) =
          ((2 * Real.pi) ^ (-(p : ℝ) / 2) * Real.exp (-c * ‖β‖ ^ 2)) *
            ((r₀ z * Real.exp (-c * ‖z‖ ^ 2)) * Real.exp (α ^ 2 * ⟪β, z⟫_ℝ)) := fun z ↦ by
      rw [stdGaussianDensity_def, norm_smul, Real.norm_of_nonneg hα.le, mul_pow,
        norm_sub_sq_real β z]
      have hexp : -(1 / 2 : ℝ) * (α ^ 2 * (‖β‖ ^ 2 - 2 * ⟪β, z⟫_ℝ + ‖z‖ ^ 2)) =
          -c * ‖β‖ ^ 2 + (-c * ‖z‖ ^ 2 + α ^ 2 * ⟪β, z⟫_ℝ) := by
        dsimp only [c]; ring
      rw [hexp, Real.exp_add, Real.exp_add]
      ring
    simp_rw [hsplit, integral_const_mul]
    dsimp only [pref, G]
    ring
  have hpref : ContDiff ℝ ⊤ pref := by
    have hnorm : ContDiff ℝ ⊤ (fun β : E ↦ ‖β‖ ^ 2) := contDiff_norm_sq ℝ
    exact contDiff_const.mul (contDiff_const.mul hnorm).exp
  have hG_an : AnalyticOnNhd ℝ G Set.univ := fun β₀ _ ↦
    analyticAt_integral_gaussian_tilt hr₀_cont hint β₀
  rw [heq]
  exact hpref.mul hG_an.contDiff

/-- **Smoothness of Gaussian smoothing** (analytic form): for any continuous $r_0$ of polynomial
growth $|r_0(z)| \le C(1 + \|z\|^m)$ and every $\alpha > 0$, $r_0^\alpha$ is smooth
(`ContDiff ℝ ⊤`). -/
theorem contDiff_gaussianSmooth_of_polyBound {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hr₀_cont : Continuous r₀) (hpoly : ∃ (C : ℝ) (m : ℕ), ∀ z, |r₀ z| ≤ C * (1 + ‖z‖ ^ m))
    {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ ⊤ (gaussianSmooth r₀ α) := by
  obtain ⟨C, m, hpoly⟩ := hpoly
  have hc : 0 < α ^ 2 / 2 := by positivity
  have hC : 0 ≤ C := by
    have h0 := hpoly 0
    have h1 : (0 : ℝ) < 1 + ‖(0 : EuclideanSpace ℝ (Fin p))‖ ^ m := by positivity
    nlinarith [abs_nonneg (r₀ 0)]
  refine contDiff_gaussianSmooth_of_tilt_integrable hr₀_cont hα fun B ↦ ?_
  have hmeas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin p) ↦
        |r₀ z| * Real.exp (B * ‖z‖ - (α ^ 2 / 2) * ‖z‖ ^ 2)) volume := by
    refine hr₀_cont.abs.aestronglyMeasurable.mul ?_
    exact (Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  refine (integrable_poly_exp_linear_sub_sq hc B C hC m).mono' hmeas (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (hpoly z) (Real.exp_pos _).le

/-- Finite- or infinite-order smoothness specialization (`ContDiff ℝ k`) of
`contDiff_gaussianSmooth_of_polyBound`. -/
theorem contDiff_gaussianSmooth {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hr₀_cont : Continuous r₀) (hpoly : ∃ (C : ℝ) (m : ℕ), ∀ z, |r₀ z| ≤ C * (1 + ‖z‖ ^ m))
    {α : ℝ} (hα : 0 < α) (k : WithTop ℕ∞) :
    ContDiff ℝ k (gaussianSmooth r₀ α) :=
  (contDiff_gaussianSmooth_of_polyBound hr₀_cont hpoly hα).of_le le_top

/-- Smoothness (`ContDiff ℝ ⊤`) of Gaussian smoothing for any $(L, k)$-Hölder continuous function
with $L \ge 0$, $k \in (0, 1]$, and $\alpha > 0$. -/
theorem contDiff_gaussianSmooth_of_holder {p : ℕ} {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {L k : ℝ}
    (hL : 0 ≤ L) (hk : k ∈ Set.Ioc (0 : ℝ) 1) (hr₀ : ∀ x y, |r₀ x - r₀ y| ≤ L * ‖x - y‖ ^ k)
    {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ ⊤ (gaussianSmooth r₀ α) := by
  have hcont : Continuous r₀ := continuous_of_holder hk.1 hr₀
  have hpoly : ∃ (C : ℝ) (m : ℕ), ∀ z, |r₀ z| ≤ C * (1 + ‖z‖ ^ m) := by
    refine ⟨|r₀ 0| + L, 1, fun z ↦ ?_⟩
    have h0 : |r₀ z - r₀ 0| ≤ L * ‖z‖ ^ k := by simpa using hr₀ z 0
    have hz : |r₀ z| ≤ |r₀ 0| + L * ‖z‖ ^ k := by linarith [abs_sub_abs_le_abs_sub (r₀ z) (r₀ 0)]
    have hk_le : ‖z‖ ^ k ≤ 1 + ‖z‖ ^ 1 := by
      simpa only [pow_one] using rpow_le_one_add_of_Ioc (norm_nonneg z) hk
    have h1 : L * ‖z‖ ^ k ≤ L * (1 + ‖z‖ ^ 1) := mul_le_mul_of_nonneg_left hk_le hL
    have h2 : 0 ≤ |r₀ 0| * ‖z‖ ^ 1 := mul_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg z) 1)
    linarith
  exact contDiff_gaussianSmooth_of_polyBound hcont hpoly hα

/-- Canonical metric-projection extension for a function $r_0$ that is $(L, k)$-Hölder continuous
only on a nonempty closed convex set $\Theta \subseteq \mathbb{R}^p$ with $L \ge 0$ and
$k \in (0, 1]$: $r_0 \circ \Pi_\Theta$ agrees with $r_0$ on $\Theta$, its Gaussian smoothing is
`ContDiff ℝ ⊤` for every $\alpha > 0$, and
$\sup_{\beta \in \Theta} |(r_0 \circ \Pi_\Theta)^\alpha(\beta) - r_0(\beta)| \to 0$ as
$\alpha \to \infty$. -/
theorem tendsto_iSup_subtype_abs_gaussianSmooth_metricProj_sub {p : ℕ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hΘ_ne : Θ.Nonempty) (hΘ_cl : IsClosed Θ) (hΘ_conv : Convex ℝ Θ) {L k : ℝ}
    (hL : 0 ≤ L) (hk : k ∈ Set.Ioc (0 : ℝ) 1)
    (hr₀ : ∀ x ∈ Θ, ∀ y ∈ Θ, |r₀ x - r₀ y| ≤ L * ‖x - y‖ ^ k) :
    (∀ β ∈ Θ, (r₀ ∘ Optimization.metricProj Θ) β = r₀ β) ∧
      (∀ α : ℝ, 0 < α → ContDiff ℝ ⊤ (gaussianSmooth (r₀ ∘ Optimization.metricProj Θ) α)) ∧
      Filter.Tendsto
        (fun α ↦ ⨆ β : Θ, |gaussianSmooth (r₀ ∘ Optimization.metricProj Θ) α β - r₀ β|)
        Filter.atTop (𝓝 0) := by
  have hglobal : ∀ x y : EuclideanSpace ℝ (Fin p),
      |(r₀ ∘ Optimization.metricProj Θ) x - (r₀ ∘ Optimization.metricProj Θ) y| ≤
        L * ‖x - y‖ ^ k := by
    intro x y
    have hx := Optimization.metricProj_mem hΘ_ne hΘ_cl hΘ_conv x
    have hy := Optimization.metricProj_mem hΘ_ne hΘ_cl hΘ_conv y
    have hlip : ‖Optimization.metricProj Θ x - Optimization.metricProj Θ y‖ ≤ ‖x - y‖ := by
      simpa [dist_eq_norm] using (Optimization.lipschitzWith_one_metricProj Θ).dist_le_mul x y
    exact (hr₀ _ hx _ hy).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hlip hk.1.le) hL)
  have hagree : ∀ β ∈ Θ, (r₀ ∘ Optimization.metricProj Θ) β = r₀ β := fun β hβ ↦ by
    simp [Optimization.metricProj_eq_self hβ]
  refine ⟨hagree, fun α hα ↦ contDiff_gaussianSmooth_of_holder hL hk hglobal hα, ?_⟩
  have hlim := tendsto_iSup_subtype_abs_gaussianSmooth_sub hΘ_ne hL hk hglobal
  refine hlim.congr fun α ↦ ?_
  exact iSup_congr fun β ↦ by rw [hagree β.1 β.2]

/-- **Smoothness of Gaussian smoothing under single-point Gaussian integrability**
(threshold $\alpha > 1$): if $r_0$ is continuous and
$z \mapsto r_0(z) \|z\|_2^k \exp(-\|\beta_0 - z\|_2^2 / 2)$ is Lebesgue integrable for some
$\beta_0 \in \mathbb{R}^p$ and $k \in \mathbb{N}$, then for every $\alpha > 1$, $r_0^\alpha$ is
smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_gaussianSmooth_of_integrable_gt_one {p k : ℕ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} (hr₀_cont : Continuous r₀)
    {β₀ : EuclideanSpace ℝ (Fin p)}
    (hint : Integrable
      (fun z ↦ r₀ z * ‖z‖ ^ k * Real.exp (-(1 / 2 : ℝ) * ‖β₀ - z‖ ^ 2)) volume)
    {α : ℝ} (hα : 1 < α) :
    ContDiff ℝ ⊤ (gaussianSmooth r₀ α) := by
  let E := EuclideanSpace ℝ (Fin p)
  let f₀ : E → ℝ := fun z ↦ |r₀ z| * Real.exp (-(1 / 2 : ℝ) * ‖β₀ - z‖ ^ 2)
  have hf₀_cont : Continuous f₀ := by
    refine hr₀_cont.abs.mul (Real.continuous_exp.comp ?_)
    fun_prop
  have hbase : Integrable f₀ volume := by
    let S₀ : Set E := Metric.closedBall 0 1
    have hS₀_int : Integrable (S₀.indicator f₀) volume :=
      (integrable_indicator_iff measurableSet_closedBall).2
        (hf₀_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
    refine (hS₀_int.add hint.norm).mono' hf₀_cont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have hf₀_nn : 0 ≤ f₀ z := by dsimp only [f₀]; positivity
    rw [Real.norm_of_nonneg hf₀_nn, Pi.add_apply]
    by_cases hz : z ∈ S₀
    · rw [Set.indicator_of_mem hz]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [Set.indicator_of_notMem hz, zero_add]
      have hz1 : 1 < ‖z‖ := by simpa [S₀, Metric.mem_closedBall, dist_zero_right] using hz
      have hpow : (1 : ℝ) ≤ ‖z‖ ^ k := one_le_pow₀ hz1.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg z) k),
        abs_of_pos (Real.exp_pos _)]
      calc |r₀ z| * Real.exp (-(1 / 2 : ℝ) * ‖β₀ - z‖ ^ 2)
          = |r₀ z| * 1 * Real.exp (-(1 / 2 : ℝ) * ‖β₀ - z‖ ^ 2) := by ring
        _ ≤ |r₀ z| * ‖z‖ ^ k * Real.exp (-(1 / 2 : ℝ) * ‖β₀ - z‖ ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) (Real.exp_pos _).le
  refine contDiff_gaussianSmooth_of_tilt_integrable hr₀_cont (zero_lt_one.trans hα) fun B ↦ ?_
  set δ : ℝ := (α ^ 2 - 1) / 2
  have hδ : 0 < δ := by
    have hα2 : 1 < α ^ 2 := one_lt_pow₀ hα two_ne_zero
    dsimp only [δ]; linarith
  set A : ℝ := B + ‖β₀‖
  set K : ℝ := A ^ 2 / (4 * δ) + (1 / 2 : ℝ) * ‖β₀‖ ^ 2
  have hmeas : AEStronglyMeasurable
      (fun z : E ↦ |r₀ z| * Real.exp (B * ‖z‖ - (α ^ 2 / 2) * ‖z‖ ^ 2)) volume := by
    refine hr₀_cont.abs.aestronglyMeasurable.mul ?_
    exact (Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  refine (hbase.const_mul (Real.exp K)).mono' hmeas (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hsub_sq : ‖β₀ - z‖ ^ 2 ≤ (‖β₀‖ + ‖z‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le β₀ z) 2
  have hquad : A * ‖z‖ - δ * ‖z‖ ^ 2 ≤ A ^ 2 / (4 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (A - 2 * δ * ‖z‖)]
  have hexp_le : B * ‖z‖ - (α ^ 2 / 2) * ‖z‖ ^ 2 ≤ K + (-(1 / 2 : ℝ) * ‖β₀ - z‖ ^ 2) := by
    dsimp only [K, A, δ] at hquad ⊢
    nlinarith
  calc |r₀ z| * Real.exp (B * ‖z‖ - (α ^ 2 / 2) * ‖z‖ ^ 2)
      ≤ |r₀ z| * Real.exp (K + (-(1 / 2 : ℝ) * ‖β₀ - z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) (abs_nonneg _)
    _ = Real.exp K * f₀ z := by
        dsimp only [f₀]; rw [Real.exp_add]; ring

/-- Restriction of `contDiff_gaussianSmooth_of_integrable_gt_one` to $C^k(\mathrm{int}(\Theta))$
for $\alpha > 1$. -/
theorem contDiffOn_gaussianSmooth_of_integrable_gt_one {p k : ℕ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} (hr₀_cont : Continuous r₀)
    {β₀ : EuclideanSpace ℝ (Fin p)}
    (hint : Integrable
      (fun z ↦ r₀ z * ‖z‖ ^ k * Real.exp (-(1 / 2 : ℝ) * ‖β₀ - z‖ ^ 2)) volume)
    {α : ℝ} (hα : 1 < α) (Θ : Set (EuclideanSpace ℝ (Fin p))) :
    ContDiffOn ℝ k (gaussianSmooth r₀ α) (interior Θ) :=
  ((contDiff_gaussianSmooth_of_integrable_gt_one hr₀_cont hint hα).of_le le_top).contDiffOn

/-! ### 2. Smoothing Counterexamples (`eq:gaussian_ralpha`, `lem:gaussian_smooth`) -/

private def finOneMeasurableEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ))

private lemma measurePreserving_finOneMeasurableEquiv :
    MeasurePreserving finOneMeasurableEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1)).trans
    (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ))

/-- Counterexample witnessing the missing $\alpha^p$ normalization in the literal $p$-dimensional
integral $\int r_0(\beta - z) \alpha \phi(\alpha z)\,dz$: in dimension $p = 2$ with $r_0 \equiv 1$,
the integral equals $\alpha^{-1}$ for every $\alpha > 0$ and converges to $0 \ne 1 = r_0(\beta)$ as
$\alpha \to \infty$. -/
theorem exists_counterexample_gaussian_smooth_unnormalized :
    ∃ (r₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (β : EuclideanSpace ℝ (Fin 2)),
      Continuous r₀ ∧ ConvexOn ℝ Set.univ r₀ ∧ LipschitzWith 0 r₀ ∧ (∀ z, 0 ≤ r₀ z) ∧
        (∀ α : ℝ, 0 < α →
          ∫ z : EuclideanSpace ℝ (Fin 2),
            r₀ (β - z) * (α * stdGaussianDensity 2 (α • z)) ∂volume = α⁻¹) ∧
        Filter.Tendsto
          (fun α : ℝ ↦ ∫ z : EuclideanSpace ℝ (Fin 2),
            r₀ (β - z) * (α * stdGaussianDensity 2 (α • z)) ∂volume)
          Filter.atTop (nhds 0) ∧
        (0 : ℝ) ≠ r₀ β := by
  have hval : ∀ α : ℝ, 0 < α →
      ∫ z : EuclideanSpace ℝ (Fin 2),
        (1 : ℝ) * (α * stdGaussianDensity 2 (α • z)) ∂volume = α⁻¹ := by
    intro α hα
    have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume)
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ stdGaussianDensity 2 z) α (hR := hα.le)
    rw [finrank_euclideanSpace_fin, integral_stdGaussianDensity 2, smul_eq_mul, mul_one] at hcomp
    calc ∫ z : EuclideanSpace ℝ (Fin 2), (1 : ℝ) * (α * stdGaussianDensity 2 (α • z)) ∂volume
        = α * ∫ z : EuclideanSpace ℝ (Fin 2), stdGaussianDensity 2 (α • z) ∂volume := by
          simp_rw [one_mul]; exact integral_const_mul _ _
      _ = α * (α ^ 2)⁻¹ := by rw [hcomp]
      _ = α⁻¹ := by field_simp [hα.ne']
  refine ⟨fun _ ↦ 1, 0, continuous_const, convexOn_const 1 convex_univ, LipschitzWith.const 1,
    fun _ ↦ zero_le_one, hval, ?_, zero_ne_one⟩
  have hcongr : (fun α : ℝ ↦ ∫ z : EuclideanSpace ℝ (Fin 2),
      (1 : ℝ) * (α * stdGaussianDensity 2 (α • z)) ∂volume) =ᶠ[atTop] fun α ↦ α⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα using hval α hα
  exact tendsto_inv_atTop_zero.congr' hcongr.symm

/-- Counterexample showing that restricting the Gaussian smoothing integral to $\Theta$ (or
extending $r_0$ by $0$ outside $\Theta$) fails uniform convergence at boundary points: in dimension
$p = 1$, for $\Theta = [0, 1]$, $r_0 \equiv 1$, and $\beta = e_0 \in \Theta$, both the
$\Theta$-restricted integral and `gaussianSmooth (Set.indicator Θ r₀) α β` are at most $1 / 2$ for
every $\alpha > 0$, leaving an error of at least $1 / 2$ from $r_0(\beta) = 1$. -/
theorem exists_counterexample_gaussian_smooth_restricted_domain :
    ∃ (Θ : Set (EuclideanSpace ℝ (Fin 1))) (r₀ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (β : EuclideanSpace ℝ (Fin 1)),
      IsClosed Θ ∧ Convex ℝ Θ ∧ β ∈ Θ ∧ LipschitzWith 0 r₀ ∧ ConvexOn ℝ Set.univ r₀ ∧
        (∀ x, 0 ≤ r₀ x) ∧
        ∀ α : ℝ, 0 < α →
          ∫ z in Θ, r₀ z * (α ^ 1 * stdGaussianDensity 1 (α • (β - z))) ∂volume ≤ 1 / 2 ∧
          (1 / 2 : ℝ) ≤ |gaussianSmooth (Set.indicator Θ r₀) α β - r₀ β| := by
  let E := EuclideanSpace ℝ (Fin 1)
  let Θ : Set E := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  let r₀ : E → ℝ := fun _ ↦ 1
  let β : E := EuclideanSpace.single 0 1
  have hproj_cont : Continuous (fun x : E ↦ x 0) := PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
  have hΘ_cl : IsClosed Θ := isClosed_Icc.preimage hproj_cont
  have hΘ_conv : Convex ℝ Θ :=
    (convex_Icc (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap
  have hβ_mem : β ∈ Θ := by simp [Θ, β]
  have hg_int : Integrable (stdGaussianDensity 1) volume := by
    have hbase := integrable_poly_exp_linear_sub_sq (p := 1) (c := 1 / 2) (by norm_num) 0
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) / 2) (by positivity) 0
    refine hbase.congr (.of_forall fun z ↦ ?_)
    dsimp only [stdGaussianDensity]
    rw [Nat.cast_one, pow_zero]
    ring_nf
  let Hpos : Set E := {u | 0 ≤ u 0}
  let Hneg : Set E := {u | u 0 ≤ 0}
  have hHpos_meas : MeasurableSet Hpos := (isClosed_Ici.preimage hproj_cont).measurableSet
  have hHneg_meas : MeasurableSet Hneg := (isClosed_Iic.preimage hproj_cont).measurableSet
  let f₁ : E → ℝ := Hpos.indicator (stdGaussianDensity 1)
  let f₂ : E → ℝ := Hneg.indicator (stdGaussianDensity 1)
  have hf₁_int : Integrable f₁ volume :=
    (integrable_indicator_iff hHpos_meas).2 hg_int.integrableOn
  have hf₂_int : Integrable f₂ volume :=
    (integrable_indicator_iff hHneg_meas).2 hg_int.integrableOn
  have hf₂_eq : f₂ = fun u ↦ f₁ (-u) := by
    ext u
    have hmem : u ∈ Hneg ↔ -u ∈ Hpos := by
      change u.ofLp 0 ≤ 0 ↔ 0 ≤ -(u.ofLp 0)
      simp
    dsimp only [f₁, f₂]
    by_cases hu : u ∈ Hneg
    · rw [indicator_of_mem hu, indicator_of_mem (hmem.1 hu), stdGaussianDensity_def,
        stdGaussianDensity_def, norm_neg]
    · rw [indicator_of_notMem hu, indicator_of_notMem (mt hmem.2 hu)]
  have hf₁_half : ∫ u : E, f₁ u ∂volume = 1 / 2 := by
    have hsymm : ∫ u : E, f₂ u ∂volume = ∫ u : E, f₁ u ∂volume := by
      rw [hf₂_eq, integral_neg_eq_self]
    have hzero_null : volume ({u : E | u 0 = 0} : Set E) = 0 := by
      have hpre : ({u : E | u 0 = 0} : Set E) = finOneMeasurableEquiv ⁻¹' ({0} : Set ℝ) := by
        ext u; simp [finOneMeasurableEquiv]
      rw [hpre, measurePreserving_finOneMeasurableEquiv.measure_preimage
        (measurableSet_singleton (0 : ℝ)).nullMeasurableSet, Real.volume_singleton]
    have hae : f₁ + f₂ =ᵐ[volume] stdGaussianDensity 1 := by
      filter_upwards [compl_mem_ae_iff.2 hzero_null] with u hu
      simp only [mem_compl_iff, Set.mem_ofPred_eq] at hu
      rcases lt_or_gt_of_ne hu with hlt | hgt
      · have hu1 : u ∉ Hpos := not_le.2 hlt
        have hu2 : u ∈ Hneg := hlt.le
        simp [f₁, f₂, hu1, hu2]
      · have hu1 : u ∈ Hpos := hgt.le
        have hu2 : u ∉ Hneg := not_le.2 hgt
        simp [f₁, f₂, hu1, hu2]
    have hsum : ∫ u : E, f₁ u ∂volume + ∫ u : E, f₂ u ∂volume = 1 := by
      rw [← integral_add hf₁_int hf₂_int]
      change ∫ u : E, (f₁ + f₂) u ∂volume = 1
      rw [integral_congr_ae hae, integral_stdGaussianDensity 1]
    linarith
  refine ⟨Θ, r₀, β, hΘ_cl, hΘ_conv, hβ_mem, LipschitzWith.const 1, convexOn_const 1 convex_univ,
    fun _ ↦ zero_le_one, fun α hα ↦ ?_⟩
  have hs_nonneg : 0 ≤ gaussianSmooth (Θ.indicator r₀) α β :=
    gaussianSmooth_nonneg (fun z ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) z) α β
  have hs_le : gaussianSmooth (Θ.indicator r₀) α β ≤ 1 / 2 := by
    rw [gaussianSmooth_eq_integral_mul_density]
    have hmeas_ind : Measurable (fun u : E ↦ Θ.indicator r₀ (β - α⁻¹ • u)) :=
      (measurable_const.indicator hΘ_cl.measurableSet).comp
        (continuous_const.sub (continuous_const_smul α⁻¹)).measurable
    have hint_prod : Integrable
        (fun u : E ↦ stdGaussianDensity 1 u * Θ.indicator r₀ (β - α⁻¹ • u)) volume := by
      refine hg_int.mono' (hg_int.aestronglyMeasurable.mul hmeas_ind.aestronglyMeasurable)
        (.of_forall fun u ↦ ?_)
      by_cases hu : β - α⁻¹ • u ∈ Θ
      · simp [hu, r₀, abs_of_nonneg (stdGaussianDensity_nonneg 1 u)]
      · simp only [hu, not_false_eq_true, indicator_of_notMem, mul_zero, norm_zero]
        exact stdGaussianDensity_nonneg 1 u
    refine (integral_mono hint_prod hf₁_int fun u ↦ ?_).trans_eq hf₁_half
    by_cases hu : β - α⁻¹ • u ∈ Θ
    · have hu_le : (β - α⁻¹ • u) 0 ≤ 1 := hu.2
      have hβ0 : (β - α⁻¹ • u) 0 = 1 - α⁻¹ * u 0 := rfl
      have hpos : 0 ≤ α⁻¹ * u 0 := by linarith
      have hu0 : 0 ≤ u 0 := nonneg_of_mul_nonneg_right hpos (inv_pos.2 hα)
      have huH : u ∈ Hpos := hu0
      simp [f₁, hu, huH, r₀]
    · simp only [hu, not_false_eq_true, indicator_of_notMem, mul_zero]
      exact indicator_nonneg (fun v _ ↦ stdGaussianDensity_nonneg 1 v) u
  have hint_eq : ∫ z in Θ, r₀ z * (α ^ 1 * stdGaussianDensity 1 (α • (β - z))) ∂volume =
      gaussianSmooth (Θ.indicator r₀) α β := by
    rw [gaussianSmooth_eq_mul_integral_density_sub hα β, ← integral_const_mul,
      ← integral_indicator hΘ_cl.measurableSet]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Θ <;> simp [hz, mul_left_comm]
  refine ⟨hint_eq.trans_le hs_le, ?_⟩
  have hdiff : 1 / 2 ≤ r₀ β - gaussianSmooth (Θ.indicator r₀) α β := by dsimp [r₀]; linarith
  exact hdiff.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))

/-- Counterexample showing that $(L, k)$-Hölder continuity restricted to $\Theta$ does not suffice
for Gaussian integrability of $u \mapsto r_0(\beta - \alpha^{-1} u)$ on $\mathbb{R}^p$: on $p = 1$
with $\Theta = [-1, 1]$ and $r_0(x) = \max(0, |x_0| - 1) \exp(\|x\|_2^2)$, $r_0$ is continuous,
nonnegative, and $0$-Lipschitz on $\Theta$, yet $u \mapsto r_0(0 - 1^{-1} u)$ is not integrable
under `stdGaussian`. -/
theorem exists_counterexample_gaussian_smooth_holder_on_subset_not_integrable :
    ∃ (Θ : Set (EuclideanSpace ℝ (Fin 1))) (r₀ : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsClosed Θ ∧ Convex ℝ Θ ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ Θ ∧ Continuous r₀ ∧
        (∀ x, 0 ≤ r₀ x) ∧
        (∀ x ∈ Θ, ∀ y ∈ Θ, |r₀ x - r₀ y| ≤ 0 * ‖x - y‖ ^ (1 : ℝ)) ∧
        ¬ Integrable (fun u ↦ r₀ (0 - (1 : ℝ)⁻¹ • u))
          (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let Θ : Set E := {x | |x 0| ≤ 1}
  let r₀ : E → ℝ := fun x ↦ max 0 (|x 0| - 1) * Real.exp (‖x‖ ^ 2)
  have hproj_cont : Continuous (fun x : E ↦ x 0) := PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
  have hΘ_eq : Θ = {x : E | x 0 ∈ Set.Icc (-1 : ℝ) 1} := by
    ext x; simp [Θ, abs_le]
  have hΘ_cl : IsClosed Θ := isClosed_le (continuous_abs.comp hproj_cont) continuous_const
  have hΘ_conv : Convex ℝ Θ := by
    rw [hΘ_eq]
    exact (convex_Icc (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap
  have h0_mem : (0 : E) ∈ Θ := by simp [Θ]
  have hr₀_cont : Continuous r₀ := by
    refine ((continuous_const.max ((continuous_abs.comp hproj_cont).sub continuous_const)).mul ?_)
    exact Real.continuous_exp.comp (continuous_norm.pow 2)
  have hr₀_nn : ∀ x : E, 0 ≤ r₀ x :=
    fun x ↦ mul_nonneg (le_max_left 0 _) (Real.exp_pos _).le
  have hr₀_Θ : ∀ x ∈ Θ, ∀ y ∈ Θ, |r₀ x - r₀ y| ≤ 0 * ‖x - y‖ ^ (1 : ℝ) := by
    intro x hx y hy
    have hx0 : r₀ x = 0 := by
      have hle : |x 0| - 1 ≤ 0 := sub_nonpos.2 hx
      simp [r₀, max_eq_left hle]
    have hy0 : r₀ y = 0 := by
      have hle : |y 0| - 1 ≤ 0 := sub_nonpos.2 hy
      simp [r₀, max_eq_left hle]
    simp [hx0, hy0]
  have hnot_int : ¬ Integrable (fun u : E ↦ r₀ (0 - (1 : ℝ)⁻¹ • u)) (stdGaussian E) := by
    intro hint
    rw [stdGaussian_eq_withDensity_density,
      integrable_withDensity_iff (by unfold stdGaussianDensity; fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
    let S : Set E := finOneMeasurableEquiv ⁻¹' Set.Ici (2 : ℝ)
    have hS_meas : MeasurableSet S := measurableSet_Ici.preimage finOneMeasurableEquiv.measurable
    have hS_vol : volume S = ⊤ := by
      rw [measurePreserving_finOneMeasurableEquiv.measure_preimage
        measurableSet_Ici.nullMeasurableSet, Real.volume_Ici]
    set c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hconst_int : IntegrableOn (fun _ : E ↦ c) S volume := by
      refine hint.integrableOn.mono' measurable_const.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hS_meas] with u hu
      have hu2 : (2 : ℝ) ≤ u 0 := hu
      rw [Real.norm_of_nonneg hc_pos.le,
        ENNReal.toReal_ofReal (stdGaussianDensity_nonneg 1 u)]
      have harg : (0 : E) - (1 : ℝ)⁻¹ • u = -u := by simp
      rw [harg]
      have hmax_ge : (1 : ℝ) ≤ max 0 (|(-u) 0| - 1) := by
        have h1 : (1 : ℝ) ≤ |(-u) 0| - 1 := by
          rw [PiLp.neg_apply, abs_neg, abs_of_nonneg (by linarith)]
          linarith
        exact h1.trans (le_max_right 0 _)
      have hexp_ge : (1 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2) * Real.exp (‖-u‖ ^ 2) := by
        rw [norm_neg, ← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [sq_nonneg ‖u‖])
      dsimp only [r₀, c]
      rw [stdGaussianDensity_def, Nat.cast_one]
      calc (2 * Real.pi) ^ (-(1 : ℝ) / 2)
          = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (1 * 1) := by ring
        _ ≤ (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
              (max 0 (|(-u) 0| - 1) *
                (Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2) * Real.exp (‖-u‖ ^ 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hmax_ge hexp_ge zero_le_one (le_max_left 0 _)
        _ = (max 0 (|(-u) 0| - 1) * Real.exp (‖-u‖ ^ 2)) *
              ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ‖u‖ ^ 2)) := by ring
    rw [integrableOn_const_iff, hS_vol] at hconst_int
    rcases hconst_int with hc0 | hlt
    · rw [eNorm_eq_zero] at hc0
      exact hc_pos.ne' hc0
    · exact lt_irrefl ⊤ hlt
  exact ⟨Θ, r₀, hΘ_cl, hΘ_conv, h0_mem, hr₀_cont, hr₀_nn, hr₀_Θ, hnot_int⟩

/-- Counterexample showing that $\alpha > 0$ in the single-point Gaussian integrability smoothing
statement must be strengthened to $\alpha > 1$: for $p = 1$, $\alpha = 1$, $k = 0$, $\beta_0 = 0$,
$r_0(z) = \exp(\|z\|_2^2 / 2 - 2\|z\|_2)$, and $\beta = 3 e_0$, $r_0$ is continuous, nonnegative,
and satisfies $\int r_0(z) \|z\|_2^0 \exp(-\|\beta_0 - z\|_2^2 / 2)\,dz < \infty$, yet
$z \mapsto r_0(z) \phi(\alpha(\beta - z))$ is not Lebesgue integrable. -/
theorem exists_counterexample_gaussian_smooth_integrable_le_one :
    ∃ (r₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (β₀ β : EuclideanSpace ℝ (Fin 1)) (α : ℝ),
      0 < α ∧ α ≤ 1 ∧ Continuous r₀ ∧ (∀ z, 0 ≤ r₀ z) ∧
        Integrable (fun z ↦ r₀ z * ‖z‖ ^ 0 * Real.exp (-(1 / 2 : ℝ) * ‖β₀ - z‖ ^ 2)) volume ∧
        ¬ Integrable (fun z ↦ r₀ z * stdGaussianDensity 1 (α • (β - z))) volume := by
  let r₀ : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun z ↦ Real.exp ((1 / 2 : ℝ) * ‖z‖ ^ 2 - 2 * ‖z‖)
  let β : EuclideanSpace ℝ (Fin 1) := 3 • EuclideanSpace.single 0 1
  have hr₀_cont : Continuous r₀ := by
    refine Real.continuous_exp.comp ?_
    fun_prop
  have hint0 :
      Integrable
        (fun z : EuclideanSpace ℝ (Fin 1) ↦
          r₀ z * ‖z‖ ^ 0 * Real.exp (-(1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1)) - z‖ ^ 2))
        volume := by
    have hexp : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(2 * ‖z‖))) volume :=
      TauCeti.integrable_exp_neg_mul_norm volume zero_lt_two
    refine hexp.congr (.of_forall fun z ↦ ?_)
    dsimp only [r₀]
    rw [pow_zero, mul_one, zero_sub, norm_neg, ← Real.exp_add]
    congr 1
    ring
  have hnot_int :
      ¬ Integrable
        (fun z : EuclideanSpace ℝ (Fin 1) ↦ r₀ z * stdGaussianDensity 1 ((1 : ℝ) • (β - z)))
        volume := by
    intro hint
    let S : Set (EuclideanSpace ℝ (Fin 1)) := finOneMeasurableEquiv ⁻¹' Set.Ici 0
    have hS_meas : MeasurableSet S := measurableSet_Ici.preimage finOneMeasurableEquiv.measurable
    have hS_vol : volume S = ⊤ := by
      rw [measurePreserving_finOneMeasurableEquiv.measure_preimage
        measurableSet_Ici.nullMeasurableSet, Real.volume_Ici]
    set c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(9 / 2 : ℝ))
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c) S volume := by
      refine hint.integrableOn.mono' measurable_const.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hS_meas] with z hz
      have hz0 : 0 ≤ z 0 := hz
      rw [Real.norm_of_nonneg hc_pos.le, one_smul]
      have hz_sq : ‖z‖ ^ 2 = (z 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      have hz_norm : ‖z‖ = z 0 := by
        have hsq : ‖z‖ ^ 2 = |z 0| ^ 2 := by rw [hz_sq, sq_abs]
        rw [(sq_eq_sq₀ (norm_nonneg z) (abs_nonneg (z 0))).1 hsq, abs_of_nonneg hz0]
      have hβz_sq : ‖β - z‖ ^ 2 = (3 - z 0) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
        have hβ0 : (β - z) 0 = 3 - z 0 := by simp [β, EuclideanSpace.single]
        rw [hβ0]
      dsimp only [r₀, c]
      rw [stdGaussianDensity_def, Nat.cast_one, hz_sq, hz_norm, hβz_sq,
        mul_left_comm (Real.exp _), ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      linarith
    rw [integrableOn_const_iff, hS_vol] at hconst_int
    rcases hconst_int with hc0 | hlt
    · rw [eNorm_eq_zero] at hc0
      exact hc_pos.ne' hc0
    · exact lt_irrefl ⊤ hlt
  exact ⟨r₀, 0, β, 1, zero_lt_one, le_rfl, hr₀_cont, fun _ ↦ (Real.exp_pos _).le, hint0, hnot_int⟩

/-! ### 3. Appendix D.1 Remarks: $(L, k)$-Hölder Convex Functions and Seminorm Regularizers -/

/-- **Constancy of convex $(L, k)$-Hölder functions for $k \in (0, 1)$**: any globally convex
function $r_0$ on a real normed space satisfying $|r_0(x) - r_0(y)| \le L \|x - y\|^k$ with
$L \ge 0$ and $0 < k < 1$ is constant. -/
theorem eq_const_of_convexOn_of_holder_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r₀ : E → ℝ} {L k : ℝ} (hr₀_conv : ConvexOn ℝ Set.univ r₀)
    (hk0 : 0 < k) (hk1 : k < 1) (hL : 0 ≤ L) (hr₀ : ∀ x y, |r₀ x - r₀ y| ≤ L * ‖x - y‖ ^ k) :
    ∀ x y, r₀ x = r₀ y := by
  suffices hle : ∀ x y : E, r₀ y ≤ r₀ x from fun x y ↦ le_antisymm (hle y x) (hle x y)
  intro x y
  rcases eq_or_ne y x with hxy | hxy
  · have h0 := hr₀ y x
    rw [sub_eq_zero.2 hxy, norm_zero, Real.zero_rpow hk0.ne', mul_zero] at h0
    exact sub_nonpos.1 ((le_abs_self (r₀ y - r₀ x)).trans h0)
  · have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    have hsub_le : r₀ y - r₀ x ≤ 0 := by
      have hlim : Tendsto (fun t : ℝ ↦ (|L| * |‖y - x‖| ^ k) * (t ^ (1 - k))⁻¹) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun t : ℝ ↦ (t ^ (1 - k))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (sub_pos.2 hk1))
        simpa only [mul_zero] using hcomp.const_mul (|L| * |‖y - x‖| ^ k)
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      have ht_inv_pos : 0 < t⁻¹ := inv_pos.2 ht0
      have ht_inv_lt : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ ht
      set z : E := x + t • (y - x)
      have hcomb_eq : (1 - t⁻¹) • x + t⁻¹ • z = y := by
        dsimp only [z]
        rw [smul_add, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
        module
      have hconv := hr₀_conv.2 (mem_univ x) (mem_univ z)
        (sub_nonneg.2 ht_inv_lt.le) ht_inv_pos.le (sub_add_cancel 1 t⁻¹)
      rw [hcomb_eq, smul_eq_mul, smul_eq_mul] at hconv
      have hslope : r₀ y - r₀ x ≤ t⁻¹ * |r₀ z - r₀ x| := by
        have h1 : r₀ y - r₀ x ≤ t⁻¹ * (r₀ z - r₀ x) := by linarith
        exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) ht_inv_pos.le)
      have hhz : |r₀ z - r₀ x| ≤ |L| * (t ^ k * |‖y - x‖| ^ k) := by
        have h0 := hr₀ z x
        have hz_sub : z - x = t • (y - x) := by dsimp only [z]; abel
        rw [hz_sub, norm_smul, Real.norm_of_nonneg ht0.le,
          Real.mul_rpow ht0.le hyx_pos.le, ← abs_of_nonneg hL, ← abs_of_pos hyx_pos] at h0
        exact h0
      have hrpow_id : t⁻¹ * t ^ k = (t ^ (1 - k))⁻¹ := by
        have hpos1k : t ^ (1 - k) ≠ 0 := (Real.rpow_pos_of_pos ht0 (1 - k)).ne'
        have hprod : t ^ (1 - k) * (t⁻¹ * t ^ k) = 1 := by
          calc t ^ (1 - k) * (t⁻¹ * t ^ k)
              = t⁻¹ * (t ^ (1 - k) * t ^ k) := by ring
            _ = t⁻¹ * t ^ (1 - k + k) := by rw [← Real.rpow_add ht0]
            _ = t⁻¹ * t := by rw [sub_add_cancel, Real.rpow_one]
            _ = 1 := inv_mul_cancel₀ ht0.ne'
        exact mul_left_cancel₀ hpos1k (hprod.trans (mul_inv_cancel₀ hpos1k).symm)
      calc r₀ y - r₀ x
          ≤ t⁻¹ * |r₀ z - r₀ x| := hslope
        _ ≤ t⁻¹ * (|L| * (t ^ k * |‖y - x‖| ^ k)) :=
            mul_le_mul_of_nonneg_left hhz ht_inv_pos.le
        _ = (|L| * |‖y - x‖| ^ k) * (t⁻¹ * t ^ k) := by ring
        _ = (|L| * |‖y - x‖| ^ k) * (t ^ (1 - k))⁻¹ := by rw [hrpow_id]
    linarith

/-- Every seminorm on `EuclideanSpace ℝ (Fin p)` is globally Lipschitz continuous. -/
theorem exists_lipschitzWith_seminorm {p : ℕ}
    (r₀ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) :
    ∃ L : ℝ≥0, LipschitzWith L r₀ := by
  let L : ℝ≥0 :=
    ⟨∑ i : Fin p, r₀ (EuclideanSpace.single i 1), Finset.sum_nonneg fun _ _ ↦ apply_nonneg r₀ _⟩
  have hmap_sum : ∀ (s : Finset (Fin p)) (f : Fin p → EuclideanSpace ℝ (Fin p)),
      r₀ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, r₀ (f i) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [map_zero]
    | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (map_add_le_add r₀ _ _).trans (by gcongr)
  have hle_norm : ∀ z : EuclideanSpace ℝ (Fin p), r₀ z ≤ (L : ℝ) * ‖z‖ := by
    intro z
    have hz_eq : z = ∑ i : Fin p, z i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [EuclideanSpace.single, Pi.single_apply]
    calc r₀ z = r₀ (∑ i : Fin p, z i • EuclideanSpace.single i (1 : ℝ)) :=
          congrArg r₀ hz_eq
      _ ≤ ∑ i : Fin p, r₀ (z i • EuclideanSpace.single i (1 : ℝ)) :=
          hmap_sum Finset.univ _
      _ = ∑ i : Fin p, ‖z i‖ * r₀ (EuclideanSpace.single i (1 : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ r₀.smul' (z i) _
      _ ≤ ∑ i : Fin p, ‖z‖ * r₀ (EuclideanSpace.single i (1 : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le z i) (apply_nonneg r₀ _)
      _ = (L : ℝ) * ‖z‖ := by
          rw [← Finset.mul_sum, mul_comm]; rfl
  refine ⟨L, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, ← Real.norm_eq_abs]
  exact (r₀.norm_sub_map_le_sub x y).trans (hle_norm (x - y))

/-- Every seminorm on `EuclideanSpace ℝ (Fin p)` is integrable under the standard multivariate
Gaussian measure `stdGaussian`. -/
theorem integrable_seminorm_stdGaussian {p : ℕ}
    (r₀ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) :
    Integrable r₀ (stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_seminorm r₀
  have hnorm_int : Integrable (fun u : EuclideanSpace ℝ (Fin p) ↦ (L : ℝ) * ‖u‖)
      (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
    IsGaussian.integrable_fun_id.norm.const_mul (L : ℝ)
  refine hnorm_int.mono' hL.continuous.aestronglyMeasurable (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (apply_nonneg r₀ u)]
  simpa [Real.dist_eq, dist_eq_norm, map_zero, abs_of_nonneg (apply_nonneg r₀ u)] using
    hL.dist_le_mul u 0

/-- Smoothness (`ContDiff ℝ ⊤`) of Gaussian smoothing `gaussianSmooth r₀ α` for any seminorm `r₀`
on `EuclideanSpace ℝ (Fin p)` and every $\alpha > 0$. -/
theorem contDiff_gaussianSmooth_seminorm {p : ℕ}
    (r₀ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ ⊤ (gaussianSmooth r₀ α) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_seminorm r₀
  exact contDiff_gaussianSmooth_of_holder L.coe_nonneg ⟨zero_lt_one, le_rfl⟩
    (fun x y ↦ by simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul x y) hα

/-- Uniform $L^\infty$ convergence $\sup_\beta |r_0^\alpha(\beta) - r_0(\beta)| \to 0$ as
$\alpha \to \infty$ for any seminorm `r₀` on `EuclideanSpace ℝ (Fin p)`. -/
theorem tendsto_iSup_abs_gaussianSmooth_seminorm {p : ℕ}
    (r₀ : Seminorm ℝ (EuclideanSpace ℝ (Fin p))) :
    Filter.Tendsto (fun α ↦ ⨆ β : EuclideanSpace ℝ (Fin p), |gaussianSmooth r₀ α β - r₀ β|)
      Filter.atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_seminorm r₀
  exact tendsto_iSup_abs_gaussianSmooth_sub L.coe_nonneg ⟨zero_lt_one, le_rfl⟩
    (fun x y ↦ by simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul x y)

end GaussianSmoothing

end Papers.arxiv_2402_08543

end
