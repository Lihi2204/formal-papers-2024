module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phuc Hau Luu, Hanlin Yu, Bernardo
   Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami,
   "Non-geodesically-convex optimization in the Wasserstein space", arXiv:2406.00502v1,
   https://arxiv.org/abs/2406.00502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Papers.arxiv_2406_00502.Defs
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InteractionEnergy
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Applications: Maximum Mean Discrepancy, Infinite-Width Neural Networks, and Smooth Kernels

This module formalizes the interaction-energy and kernel-based difference-of-convex (DC)
optimization models over $\mathcal{P}_2(\mathbb{R}^d)$ studied in `arXiv:2406.00502v1`: Maximum Mean
Discrepancy (MMD) free energies, infinite-width one-hidden-layer neural network population risk,
and DC splittings of $L$-smooth kernels with generalized geodesic convexity.

## Main declarations

* `Papers.«arxiv-2406.00502».mmdWitness`, `Papers.«arxiv-2406.00502».mmd`,
  `Papers.«arxiv-2406.00502».half_mmd_sq_eq_free_energy`: MMD witness, RKHS norm, and free energy.
* `Papers.«arxiv-2406.00502».nnPredictor`, `Papers.«arxiv-2406.00502».nnPopulationLoss`,
  `Papers.«arxiv-2406.00502».nnKernel`, `Papers.«arxiv-2406.00502».IsWellSpecifiedNN`,
  `Papers.«arxiv-2406.00502».IsWellSpecifiedNN.nnPopulationLoss_eq`: infinite-width neural network
  risk reduction under well-specified conditional expectations.
* `Papers.«arxiv-2406.00502».mmdRegKernel`, `Papers.«arxiv-2406.00502».mmdRegPotential`,
  `Papers.«arxiv-2406.00502».mmdInteractionFunctional`,
  `Papers.«arxiv-2406.00502».mmdInteractionFunctional_eq_interactionEnergy`,
  `Papers.«arxiv-2406.00502».lipschitz_gradient_kernel_iff_partial`,
  `Papers.«arxiv-2406.00502».lipschitz_gradient_integral_kernel_wMeasure`,
  `Papers.«arxiv-2406.00502».isConvexAlongGeneralizedGeodesics_mmdInteractionFunctional`,
  `Papers.«arxiv-2406.00502».mmd_free_energy_eq_reg_dc`: canonical `TauCeti.interactionEnergy`
  bridge, DC regularization, and generalized geodesic convexity for $L$-smooth kernels.

## Source correspondence

* `arXiv:2406.00502v1` (`plain.tex`, Section 4 and Appendix A.2): `\label{MMDsect}`,
  `\label{subsubdefMMD}`, `\label{eq:wellspecified}`, `\label{subsec:dcmaxmeandis}`.
-/

public section

namespace Papers.arxiv_2406_00502

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Gradient InnerProductSpace

/-! ### Section 1: Maximum Mean Discrepancy and free-energy decomposition -/

/-- Witness function $f_{\mu,\nu}(z) := \int k(x, z)\,d\nu(x) - \int k(x, z)\,d\mu(x)$ associated
with a kernel $k : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ and measures $\mu, \nu$. -/
noncomputable def mmdWitness {d : ℕ} (k : EucSpace d → EucSpace d → ℝ)
    (μ ν : Measure (EucSpace d)) (z : EucSpace d) : ℝ :=
  ∫ x, k x z ∂ν - ∫ x, k x z ∂μ

theorem mmdWitness_def {d : ℕ} (k : EucSpace d → EucSpace d → ℝ) (μ ν : Measure (EucSpace d)) :
    mmdWitness k μ ν = fun z ↦ ∫ x, k x z ∂ν - ∫ x, k x z ∂μ := by rfl

@[simp]
theorem mmdWitness_apply {d : ℕ} (k : EucSpace d → EucSpace d → ℝ) (μ ν : Measure (EucSpace d))
    (z : EucSpace d) :
    mmdWitness k μ ν z = ∫ x, k x z ∂ν - ∫ x, k x z ∂μ := by rfl

/-- Maximum Mean Discrepancy $\mathrm{MMD}(\mu, \nu) := \|m_\nu - m_\mu\|_{\mathcal{K}}$ between
Borel measures $\mu$ and $\nu$ on $\mathbb{R}^d$ in the Kolmogorov RKHS of $k$. -/
noncomputable def mmd {d : ℕ} {k : EucSpace d → EucSpace d → ℝ} (hk : Matrix.PosSemidef k)
    (μ ν : Measure (EucSpace d)) : ℝ :=
  ‖hk.kernelMeanEmbedding ν - hk.kernelMeanEmbedding μ‖

theorem mmd_def {d : ℕ} {k : EucSpace d → EucSpace d → ℝ} (hk : Matrix.PosSemidef k)
    (μ ν : Measure (EucSpace d)) :
    mmd hk μ ν = ‖hk.kernelMeanEmbedding ν - hk.kernelMeanEmbedding μ‖ := by rfl

/-- Nonnegativity of the Maximum Mean Discrepancy $\mathrm{MMD}(\mu, \nu) \ge 0$. -/
theorem mmd_nonneg {d : ℕ} {k : EucSpace d → EucSpace d → ℝ} (hk : Matrix.PosSemidef k)
    (μ ν : Measure (EucSpace d)) : 0 ≤ mmd hk μ ν := norm_nonneg _

@[simp]
theorem mmd_self {d : ℕ} {k : EucSpace d → EucSpace d → ℝ} (hk : Matrix.PosSemidef k)
    (μ : Measure (EucSpace d)) : mmd hk μ μ = 0 := by simp [mmd]

/-- Symmetry of the Maximum Mean Discrepancy $\mathrm{MMD}(\mu, \nu) = \mathrm{MMD}(\nu, \mu)$. -/
theorem mmd_symm {d : ℕ} {k : EucSpace d → EucSpace d → ℝ} (hk : Matrix.PosSemidef k)
    (μ ν : Measure (EucSpace d)) : mmd hk μ ν = mmd hk ν μ := norm_sub_rev _ _

/-- Reproducing identity linking the RKHS mean-embedding difference $m_\nu - m_\mu$ to the
pointwise MMD witness function $f_{\mu,\nu}$. -/
theorem inner_kolmogorovFeature_sub_kernelMeanEmbedding_eq_mmdWitness {d : ℕ}
    {k : EucSpace d → EucSpace d → ℝ} (hk : Matrix.PosSemidef k) {μ ν : Measure (EucSpace d)}
    (hμ : Integrable hk.kolmogorovFeature μ) (hν : Integrable hk.kolmogorovFeature ν)
    (z : EucSpace d) :
    ⟪hk.kolmogorovFeature z, hk.kernelMeanEmbedding ν - hk.kernelMeanEmbedding μ⟫_ℝ =
      mmdWitness k μ ν z := by
  have hsymm (x : EucSpace d) : k z x = k x z := by simpa using hk.isHermitian.apply x z
  rw [inner_sub_right, hk.inner_kolmogorovFeature_kernelMeanEmbedding hν z,
    hk.inner_kolmogorovFeature_kernelMeanEmbedding hμ z, mmdWitness_apply]
  simp_rw [hsymm]

/-- Free-energy decomposition of the half-squared Maximum Mean Discrepancy:
$\frac{1}{2}\mathrm{MMD}(\mu, \mu^*)^2 = \int \left(-\int k(x, x')\,d\mu^*(x')\right)d\mu(x) +
\frac{1}{2}\iint k(x, x')\,d\mu(x)\,d\mu(x') +
\frac{1}{2}\iint k(x, x')\,d\mu^*(x)\,d\mu^*(x')$. -/
theorem half_mmd_sq_eq_free_energy {d : ℕ} {k : EucSpace d → EucSpace d → ℝ}
    (hk : Matrix.PosSemidef k) {μ μ_star : Measure (EucSpace d)}
    (hμ : Integrable hk.kolmogorovFeature μ) (hμ_star : Integrable hk.kolmogorovFeature μ_star) :
    (1 / 2 : ℝ) * mmd hk μ μ_star ^ 2 =
      ∫ x, (-(∫ x', k x x' ∂μ_star)) ∂μ + (1 / 2 : ℝ) * ∫ x', ∫ x, k x x' ∂μ ∂μ +
        (1 / 2 : ℝ) * ∫ x', ∫ x, k x x' ∂μ_star ∂μ_star := by
  have hcross : ∫ x, ∫ x', k x' x ∂μ_star ∂μ = ∫ x, ∫ x', k x x' ∂μ_star ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun x' ↦ by
      simpa using hk.isHermitian.apply x x'))
  rw [mmd_def, hk.norm_kernelMeanEmbedding_sub_sq hμ_star hμ, hcross, integral_neg]
  ring

/-! ### Section 2: Infinite-width one-hidden-layer neural network reduction -/

/-- Mean-field predictor $f_\mu(x) := \int \psi(x, z)\,d\mu(z)$ of an infinite-width
one-hidden-layer neural network parameterized by $\mu \in \mathcal{P}_2(\mathbb{R}^d)$. -/
noncomputable def nnPredictor {X : Type*} {d : ℕ} (ψ : X → EucSpace d → ℝ) (μ : WSpace d)
    (x : X) : ℝ := ∫ z, ψ x z ∂(wMeasure μ)

theorem nnPredictor_def {X : Type*} {d : ℕ} (ψ : X → EucSpace d → ℝ) (μ : WSpace d) :
    nnPredictor ψ μ = fun x ↦ ∫ z, ψ x z ∂(wMeasure μ) := by rfl

@[simp]
theorem nnPredictor_apply {X : Type*} {d : ℕ} (ψ : X → EucSpace d → ℝ) (μ : WSpace d) (x : X) :
    nnPredictor ψ μ x = ∫ z, ψ x z ∂(wMeasure μ) := by rfl

/-- Quadratic population risk $\mathcal{L}(\mu) := \mathbb{E}_{(x, y) \sim p}[(y - f_\mu(x))^2]$. -/
noncomputable def nnPopulationLoss {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : Measure (X × ℝ)) (ψ : X → EucSpace d → ℝ) (μ : WSpace d) : ℝ :=
  ∫ xy, (xy.2 - nnPredictor ψ μ xy.1) ^ 2 ∂p

theorem nnPopulationLoss_def {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : Measure (X × ℝ)) (ψ : X → EucSpace d → ℝ) (μ : WSpace d) :
    nnPopulationLoss p ψ μ = ∫ xy, (xy.2 - nnPredictor ψ μ xy.1) ^ 2 ∂p := by rfl

/-- Induced neuron feature kernel
$k(z, z') := \mathbb{E}_{(x, y) \sim p}[\psi(x, z)\psi(x, z')]$. -/
noncomputable def nnKernel {X : Type*} [MeasurableSpace X] {d : ℕ} (p : Measure (X × ℝ))
    (ψ : X → EucSpace d → ℝ) (z z' : EucSpace d) : ℝ :=
  ∫ xy, ψ xy.1 z * ψ xy.1 z' ∂p

theorem nnKernel_def {X : Type*} [MeasurableSpace X] {d : ℕ} (p : Measure (X × ℝ))
    (ψ : X → EucSpace d → ℝ) :
    nnKernel p ψ = fun z z' ↦ ∫ xy, ψ xy.1 z * ψ xy.1 z' ∂p := by rfl

@[simp]
theorem nnKernel_apply {X : Type*} [MeasurableSpace X] {d : ℕ} (p : Measure (X × ℝ))
    (ψ : X → EucSpace d → ℝ) (z z' : EucSpace d) :
    nnKernel p ψ z z' = ∫ xy, ψ xy.1 z * ψ xy.1 z' ∂p := by rfl

/-- Marginal representation $k(z, z') = \int \psi(x, z)\psi(x, z')\,dp_X(x)$ under
$p_X = p.\mathrm{fst}$. -/
theorem nnKernel_eq_integral_fst {X : Type*} [MeasurableSpace X] {d : ℕ} (p : Measure (X × ℝ))
    {ψ : X → EucSpace d → ℝ} (hψ : ∀ z, Measurable fun x ↦ ψ x z) (z z' : EucSpace d) :
    nnKernel p ψ z z' = ∫ x, ψ x z * ψ x z' ∂p.fst := by
  have hm : Measurable fun x : X ↦ ψ x z * ψ x z' := (hψ z).mul (hψ z')
  rw [Measure.fst, integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable, nnKernel_apply]

/-- Positive semidefiniteness of `nnKernel p ψ` when each neuron section lies in $L^2(p)$. -/
theorem posSemidef_nnKernel {X : Type*} [MeasurableSpace X] {d : ℕ} (p : Measure (X × ℝ))
    {ψ : X → EucSpace d → ℝ} (hψ : ∀ z, MemLp (fun xy : X × ℝ ↦ ψ xy.1 z) 2 p) :
    Matrix.PosSemidef (nnKernel p ψ) := by
  have hsymm (z z' : EucSpace d) : nnKernel p ψ z z' = nnKernel p ψ z' z := by
    simpa [nnKernel_apply] using integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  refine TauCeti.posSemidef_of_support_posSemidef (nnKernel p ψ)
    (Matrix.IsHermitian.ext fun z z' ↦ by simpa using hsymm z' z) fun x ↦ ?_
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j ↦ by simpa using hsymm j i, fun c ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
    Finset.mul_sum, ← mul_assoc, nnKernel_apply]
  have hint (i j : x.support) :
      Integrable (fun xy : X × ℝ ↦ c i * (ψ xy.1 i.1 * ψ xy.1 j.1) * c j) p :=
    (((hψ i.1).integrable_mul (hψ j.1)).const_mul (c i)).mul_const (c j)
  have hsum :
      ∑ i : x.support, ∑ j : x.support, c i * (∫ xy, ψ xy.1 i.1 * ψ xy.1 j.1 ∂p) * c j =
        ∫ xy, (∑ i : x.support, c i * ψ xy.1 i.1) ^ 2 ∂p := by
    symm
    calc ∫ xy, (∑ i : x.support, c i * ψ xy.1 i.1) ^ 2 ∂p
        = ∫ xy, ∑ i : x.support, ∑ j : x.support,
            c i * (ψ xy.1 i.1 * ψ xy.1 j.1) * c j ∂p :=
          integral_congr_ae (.of_forall fun xy ↦ by
            simp only [sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
      _ = ∑ i : x.support, ∫ xy, ∑ j : x.support,
            c i * (ψ xy.1 i.1 * ψ xy.1 j.1) * c j ∂p :=
          integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j
      _ = ∑ i : x.support, ∑ j : x.support,
            c i * (∫ xy, ψ xy.1 i.1 * ψ xy.1 j.1 ∂p) * c j :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [integral_finsetSum _ fun j _ ↦ hint i j]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, integral_const_mul]
  exact hsum ▸ integral_nonneg fun _ ↦ sq_nonneg _

/-- Pointwise conditional-mean well-specified model condition
$\mathbb{E}_{(x, y) \sim p}[y \mid x] = \int \psi(x, z)\,d\mu^*(z)$ $p$-almost everywhere. -/
def IsWellSpecifiedNN {X : Type*} [mX : MeasurableSpace X] {d : ℕ} (p : Measure (X × ℝ))
    (ψ : X → EucSpace d → ℝ) (μ_star : WSpace d) : Prop :=
  p[Prod.snd | MeasurableSpace.comap Prod.fst mX] =ᵐ[p] fun xy ↦ nnPredictor ψ μ_star xy.1

theorem isWellSpecifiedNN_def {X : Type*} [mX : MeasurableSpace X] {d : ℕ} (p : Measure (X × ℝ))
    (ψ : X → EucSpace d → ℝ) (μ_star : WSpace d) :
    IsWellSpecifiedNN p ψ μ_star =
      (p[Prod.snd | MeasurableSpace.comap Prod.fst mX] =ᵐ[p]
        fun xy ↦ nnPredictor ψ μ_star xy.1) := by rfl

@[simp]
theorem isWellSpecifiedNN_iff {X : Type*} [mX : MeasurableSpace X] {d : ℕ} {p : Measure (X × ℝ)}
    {ψ : X → EucSpace d → ℝ} {μ_star : WSpace d} :
    IsWellSpecifiedNN p ψ μ_star ↔
      p[Prod.snd | MeasurableSpace.comap Prod.fst mX] =ᵐ[p]
        fun xy ↦ nnPredictor ψ μ_star xy.1 := by rfl

/-- Orthogonal projection consequence of `IsWellSpecifiedNN`:
$\mathbb{E}[y\,\psi(x, z)] = \mathbb{E}[f_{\mu^*}(x)\,\psi(x, z)]$ under $p$. -/
theorem IsWellSpecifiedNN.integral_mul_eq {X : Type*} [mX : MeasurableSpace X] {d : ℕ}
    {p : Measure (X × ℝ)} [IsProbabilityMeasure p] {ψ : X → EucSpace d → ℝ} {μ_star : WSpace d}
    (hwell : IsWellSpecifiedNN p ψ μ_star) (hy : MemLp Prod.snd 2 p)
    (hψ_meas : ∀ z, Measurable fun x ↦ ψ x z)
    (hψ_p : ∀ z, MemLp (fun xy : X × ℝ ↦ ψ xy.1 z) 2 p) (z : EucSpace d) :
    ∫ xy, xy.2 * ψ xy.1 z ∂p =
      ∫ xy, (∫ z', ψ xy.1 z' ∂(wMeasure μ_star)) * ψ xy.1 z ∂p := by
  set m := MeasurableSpace.comap (Prod.fst : X × ℝ → X) mX
  have hm : m ≤ Prod.instMeasurableSpace := measurable_fst.comap_le
  have : IsFiniteMeasure (p.trim hm) := isFiniteMeasure_trim hm
  have hg_sm : StronglyMeasurable[m] (fun xy : X × ℝ ↦ ψ xy.1 z) :=
    (hψ_meas z).stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  change ∫ xy, ((Prod.snd : X × ℝ → ℝ) * fun xy : X × ℝ ↦ ψ xy.1 z) xy ∂p = _
  rw [← integral_condExp hm]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_right hg_sm (hy.integrable_mul (hψ_p z))
    (hy.integrable one_le_two), hwell] with xy h1 h2
  rw [h1]
  simp only [Pi.mul_apply, nnPredictor_apply] at h2 ⊢
  rw [h2]

private lemma integrable_nn_pair {X : Type*} [MeasurableSpace X] {d : ℕ}
    {p : Measure (X × ℝ)} {ψ : X → EucSpace d → ℝ} {μ₁ μ₂ : WSpace d}
    (hψ₁ : MemLp (fun w : (X × ℝ) × EucSpace d ↦ ψ w.1.1 w.2) 2 (p.prod (wMeasure μ₁)))
    (hψ₂ : MemLp (fun w : (X × ℝ) × EucSpace d ↦ ψ w.1.1 w.2) 2 (p.prod (wMeasure μ₂))) :
    Integrable (fun w : (X × ℝ) × (EucSpace d × EucSpace d) ↦ ψ w.1.1 w.2.1 * ψ w.1.1 w.2.2)
      (p.prod ((wMeasure μ₁).prod (wMeasure μ₂))) := by
  have hm₁ : MeasurePreserving (Prod.map (id : X × ℝ → X × ℝ)
      (Prod.fst : EucSpace d × EucSpace d → EucSpace d))
      (p.prod ((wMeasure μ₁).prod (wMeasure μ₂))) (p.prod (wMeasure μ₁)) :=
    ⟨measurable_id.prodMap measurable_fst,
      (Measure.map_prod_map p ((wMeasure μ₁).prod (wMeasure μ₂)) measurable_id
        measurable_fst).symm.trans (by
          rw [Measure.map_id, (measurePreserving_fst (μ := wMeasure μ₁)
            (ν := wMeasure μ₂)).map_eq])⟩
  have hm₂ : MeasurePreserving (Prod.map (id : X × ℝ → X × ℝ)
      (Prod.snd : EucSpace d × EucSpace d → EucSpace d))
      (p.prod ((wMeasure μ₁).prod (wMeasure μ₂))) (p.prod (wMeasure μ₂)) :=
    ⟨measurable_id.prodMap measurable_snd,
      (Measure.map_prod_map p ((wMeasure μ₁).prod (wMeasure μ₂)) measurable_id
        measurable_snd).symm.trans (by
          rw [Measure.map_id, (measurePreserving_snd (μ := wMeasure μ₁)
            (ν := wMeasure μ₂)).map_eq])⟩
  exact (hψ₁.comp_measurePreserving hm₁).integrable_mul (hψ₂.comp_measurePreserving hm₂)

/-- Joint Fubini corollary of `IsWellSpecifiedNN`:
$\int k(z, z')\,d\mu^*(z') = \mathbb{E}_{(x, y) \sim p}[y\,\psi(x, z)]$. -/
theorem IsWellSpecifiedNN.integral_nnKernel_eq {X : Type*} [MeasurableSpace X] {d : ℕ}
    {p : Measure (X × ℝ)} [IsProbabilityMeasure p] {ψ : X → EucSpace d → ℝ} {μ_star : WSpace d}
    (hwell : IsWellSpecifiedNN p ψ μ_star) (hψ_meas : ∀ z, Measurable fun x ↦ ψ x z)
    (hy : MemLp Prod.snd 2 p) (hψ_p : ∀ z, MemLp (fun xy : X × ℝ ↦ ψ xy.1 z) 2 p)
    (hψ_star : MemLp (fun w : (X × ℝ) × EucSpace d ↦ ψ w.1.1 w.2) 2 (p.prod (wMeasure μ_star)))
    (z : EucSpace d) :
    ∫ z', nnKernel p ψ z z' ∂(wMeasure μ_star) = ∫ xy, xy.2 * ψ xy.1 z ∂p := by
  have hprod : Integrable (fun w : (X × ℝ) × EucSpace d ↦ ψ w.1.1 z * ψ w.1.1 w.2)
      (p.prod (wMeasure μ_star)) :=
    ((hψ_p z).comp_measurePreserving
      (measurePreserving_fst (μ := p) (ν := wMeasure μ_star))).integrable_mul hψ_star
  simp_rw [nnKernel_apply]
  rw [← integral_prod_symm _ hprod, integral_prod _ hprod]
  simp_rw [integral_const_mul]
  rw [hwell.integral_mul_eq hy hψ_meas hψ_p z]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

/-- Unconditional quadratic expansion of the infinite-width neural network population risk. -/
theorem nnPopulationLoss_eq_expanded {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : Measure (X × ℝ)) [IsProbabilityMeasure p] {ψ : X → EucSpace d → ℝ} (μ : WSpace d)
    (hy : MemLp Prod.snd 2 p)
    (hψ_μ : MemLp (fun w : (X × ℝ) × EucSpace d ↦ ψ w.1.1 w.2) 2 (p.prod (wMeasure μ))) :
    nnPopulationLoss p ψ μ =
      -2 * ∫ z, (∫ xy, xy.2 * ψ xy.1 z ∂p) ∂(wMeasure μ) +
        ∫ z, ∫ z', nnKernel p ψ z z' ∂(wMeasure μ) ∂(wMeasure μ) + ∫ xy, xy.2 ^ 2 ∂p := by
  have hy2 : Integrable (fun xy : X × ℝ ↦ xy.2 ^ 2) p := by
    simpa using (memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).1 hy
  have hcross : Integrable (fun w : (X × ℝ) × EucSpace d ↦ w.1.2 * ψ w.1.1 w.2)
      (p.prod (wMeasure μ)) :=
    (hy.comp_measurePreserving
      (measurePreserving_fst (μ := p) (ν := wMeasure μ))).integrable_mul hψ_μ
  have hpair := integrable_nn_pair hψ_μ hψ_μ
  have hcross_x : Integrable (fun xy : X × ℝ ↦ xy.2 * nnPredictor ψ μ xy.1) p :=
    hcross.integral_prod_left.congr (.of_forall fun xy ↦ by
      simp [nnPredictor_apply, ← integral_const_mul])
  have hneg2_cross : Integrable (fun xy : X × ℝ ↦ -2 * (xy.2 * nnPredictor ψ μ xy.1)) p :=
    hcross_x.const_mul (-2)
  have hpred_sq : Integrable (fun xy : X × ℝ ↦ nnPredictor ψ μ xy.1 ^ 2) p :=
    hpair.integral_prod_left.congr (.of_forall fun xy ↦ by
      dsimp only; rw [integral_prod_mul, sq, nnPredictor_apply])
  have hsum12 : Integrable
      (fun xy : X × ℝ ↦ -2 * (xy.2 * nnPredictor ψ μ xy.1) + nnPredictor ψ μ xy.1 ^ 2) p :=
    hneg2_cross.add hpred_sq
  have hpt (xy : X × ℝ) : (xy.2 - nnPredictor ψ μ xy.1) ^ 2 =
      (-2 * (xy.2 * nnPredictor ψ μ xy.1) + nnPredictor ψ μ xy.1 ^ 2) + xy.2 ^ 2 := by ring
  rw [nnPopulationLoss_def]
  simp_rw [hpt]
  rw [integral_add hsum12 hy2, integral_add hneg2_cross hpred_sq, integral_const_mul]
  congr 2
  · congr 1
    simp_rw [nnPredictor_apply, ← integral_const_mul]
    rw [← integral_prod _ hcross, integral_prod_symm _ hcross]
  · calc ∫ xy, nnPredictor ψ μ xy.1 ^ 2 ∂p
        = ∫ xy, ∫ zz, ψ xy.1 zz.1 * ψ xy.1 zz.2 ∂((wMeasure μ).prod (wMeasure μ)) ∂p :=
          integral_congr_ae (.of_forall fun xy ↦ by
            dsimp only; rw [integral_prod_mul, sq, nnPredictor_apply])
      _ = ∫ z, ∫ z', nnKernel p ψ z z' ∂(wMeasure μ) ∂(wMeasure μ) := by
          rw [← integral_prod _ hpair, integral_prod_symm _ hpair]
          exact integral_prod _ hpair.integral_prod_right

/-- Exact expansion of the quadratic population risk from the joint first-moment identity. -/
theorem nnPopulationLoss_eq_of_integral_mul_eq {X : Type*} [MeasurableSpace X] {d : ℕ}
    (p : Measure (X × ℝ)) [IsProbabilityMeasure p] {ψ : X → EucSpace d → ℝ}
    (μ μ_star : WSpace d) (hy : MemLp Prod.snd 2 p)
    (hψ_p : ∀ z, MemLp (fun xy : X × ℝ ↦ ψ xy.1 z) 2 p)
    (hψ_μ : MemLp (fun w : (X × ℝ) × EucSpace d ↦ ψ w.1.1 w.2) 2 (p.prod (wMeasure μ)))
    (hψ_star : MemLp (fun w : (X × ℝ) × EucSpace d ↦ ψ w.1.1 w.2) 2 (p.prod (wMeasure μ_star)))
    (hwell : ∀ z : EucSpace d,
      ∫ xy, xy.2 * ψ xy.1 z ∂p = ∫ xy, (∫ z', ψ xy.1 z' ∂(wMeasure μ_star)) * ψ xy.1 z ∂p) :
    nnPopulationLoss p ψ μ =
      -2 * ∫ z, (∫ z', nnKernel p ψ z z' ∂(wMeasure μ_star)) ∂(wMeasure μ) +
        ∫ z, ∫ z', nnKernel p ψ z z' ∂(wMeasure μ) ∂(wMeasure μ) + ∫ xy, xy.2 ^ 2 ∂p := by
  rw [nnPopulationLoss_eq_expanded p μ hy hψ_μ]
  congr 2
  congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have hprod : Integrable (fun w : (X × ℝ) × EucSpace d ↦ ψ w.1.1 z * ψ w.1.1 w.2)
      (p.prod (wMeasure μ_star)) :=
    ((hψ_p z).comp_measurePreserving
      (measurePreserving_fst (μ := p) (ν := wMeasure μ_star))).integrable_mul hψ_star
  rw [hwell z]
  simp_rw [nnKernel_apply]
  rw [← integral_prod_symm _ hprod, integral_prod _ hprod]
  simp_rw [integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

/-- Exact reduction of the infinite-width neural network population risk under
`IsWellSpecifiedNN`. -/
theorem IsWellSpecifiedNN.nnPopulationLoss_eq {X : Type*} [MeasurableSpace X] {d : ℕ}
    {p : Measure (X × ℝ)} [IsProbabilityMeasure p] {ψ : X → EucSpace d → ℝ}
    {μ_star : WSpace d} (hwell : IsWellSpecifiedNN p ψ μ_star) (μ : WSpace d)
    (hψ_meas : ∀ z, Measurable fun x ↦ ψ x z) (hy : MemLp Prod.snd 2 p)
    (hψ_p : ∀ z, MemLp (fun xy : X × ℝ ↦ ψ xy.1 z) 2 p)
    (hψ_μ : MemLp (fun w : (X × ℝ) × EucSpace d ↦ ψ w.1.1 w.2) 2 (p.prod (wMeasure μ)))
    (hψ_star : MemLp (fun w : (X × ℝ) × EucSpace d ↦ ψ w.1.1 w.2) 2 (p.prod (wMeasure μ_star))) :
    nnPopulationLoss p ψ μ =
      -2 * ∫ z, (∫ z', nnKernel p ψ z z' ∂(wMeasure μ_star)) ∂(wMeasure μ) +
        ∫ z, ∫ z', nnKernel p ψ z z' ∂(wMeasure μ) ∂(wMeasure μ) + ∫ xy, xy.2 ^ 2 ∂p :=
  nnPopulationLoss_eq_of_integral_mul_eq p μ μ_star hy hψ_p hψ_μ hψ_star fun z ↦
    hwell.integral_mul_eq hy hψ_meas hψ_p z

/-! ### Section 3: DC structure of $L$-smooth kernels -/

/-- Quadratically regularized kernel $W(x, y) := \alpha \|x\|^2 + \alpha \|y\|^2 + k(x, y)$. -/
noncomputable def mmdRegKernel {d : ℕ} (k : EucSpace d → EucSpace d → ℝ) (α : ℝ)
    (x y : EucSpace d) : ℝ :=
  α * ‖x‖ ^ 2 + α * ‖y‖ ^ 2 + k x y

theorem mmdRegKernel_def {d : ℕ} (k : EucSpace d → EucSpace d → ℝ) (α : ℝ) :
    mmdRegKernel k α = fun x y ↦ α * ‖x‖ ^ 2 + α * ‖y‖ ^ 2 + k x y := by rfl

@[simp]
theorem mmdRegKernel_apply {d : ℕ} (k : EucSpace d → EucSpace d → ℝ) (α : ℝ) (x y : EucSpace d) :
    mmdRegKernel k α x y = α * ‖x‖ ^ 2 + α * ‖y‖ ^ 2 + k x y := by rfl

/-- Regularized concave potential
$F(x) := -2\left(\alpha \|x\|^2 + \int k(x, y)\,d\mu^*(y)\right)$. -/
noncomputable def mmdRegPotential {d : ℕ} (k : EucSpace d → EucSpace d → ℝ) (μ_star : WSpace d)
    (α : ℝ) (x : EucSpace d) : ℝ :=
  -2 * (α * ‖x‖ ^ 2 + ∫ y, k x y ∂(wMeasure μ_star))

theorem mmdRegPotential_def {d : ℕ} (k : EucSpace d → EucSpace d → ℝ) (μ_star : WSpace d)
    (α : ℝ) :
    mmdRegPotential k μ_star α =
      fun x ↦ -2 * (α * ‖x‖ ^ 2 + ∫ y, k x y ∂(wMeasure μ_star)) := by rfl

@[simp]
theorem mmdRegPotential_apply {d : ℕ} (k : EucSpace d → EucSpace d → ℝ) (μ_star : WSpace d)
    (α : ℝ) (x : EucSpace d) :
    mmdRegPotential k μ_star α x = -2 * (α * ‖x‖ ^ 2 + ∫ y, k x y ∂(wMeasure μ_star)) := by rfl

/-- Interaction functional $\mathscr{H}_W(\mu) := \iint W(x, y)\,d\mu(y)\,d\mu(x)$ in `EReal`. -/
noncomputable def mmdInteractionFunctional {d : ℕ} (W : EucSpace d → EucSpace d → ℝ)
    (μ : WSpace d) : EReal :=
  ((∫ x, ∫ y, W x y ∂(wMeasure μ) ∂(wMeasure μ) : ℝ) : EReal)

theorem mmdInteractionFunctional_def {d : ℕ} (W : EucSpace d → EucSpace d → ℝ) :
    mmdInteractionFunctional W =
      fun μ ↦ ((∫ x, ∫ y, W x y ∂(wMeasure μ) ∂(wMeasure μ) : ℝ) : EReal) := by rfl

@[simp]
theorem mmdInteractionFunctional_apply {d : ℕ} (W : EucSpace d → EucSpace d → ℝ) (μ : WSpace d) :
    mmdInteractionFunctional W μ =
      ((∫ x, ∫ y, W x y ∂(wMeasure μ) ∂(wMeasure μ) : ℝ) : EReal) := by rfl

/-- Bridge identifying `mmdInteractionFunctional W μ` with the canonical interaction energy
`TauCeti.interactionEnergy` of $2 W$ on `wMeasure μ` whenever $W \in L^1(\mu \otimes \mu)$. -/
theorem mmdInteractionFunctional_eq_interactionEnergy {d : ℕ} {W : EucSpace d → EucSpace d → ℝ}
    {μ : WSpace d} (hW : Integrable (uncurry W) ((wMeasure μ).prod (wMeasure μ))) :
    mmdInteractionFunctional W μ =
      TauCeti.interactionEnergy (fun z ↦ 2 * W z.1 z.2) (wMeasure μ) := by
  have h2W : Integrable (fun z : EucSpace d × EucSpace d ↦ 2 * W z.1 z.2)
      ((wMeasure μ).prod (wMeasure μ)) := hW.const_mul 2
  rw [TauCeti.interactionEnergy_of_integrable h2W, integral_const_mul,
    mul_div_cancel_left₀ _ two_ne_zero, mmdInteractionFunctional_apply]
  congr 1
  exact (integral_prod (uncurry W) hW).symm

section SmoothKernel

private noncomputable def inlProdLp (d : ℕ) :
    EucSpace d →L[ℝ] WithLp 2 (EucSpace d × EucSpace d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EucSpace d) (EucSpace d)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ (EucSpace d) (EucSpace d)

private noncomputable def inrProdLp (d : ℕ) :
    EucSpace d →L[ℝ] WithLp 2 (EucSpace d × EucSpace d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EucSpace d) (EucSpace d)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ (EucSpace d) (EucSpace d)

private lemma hasGradientAt_kernel_fst {d : ℕ} {k : EucSpace d → EucSpace d → ℝ}
    (hk : Differentiable ℝ fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
    (x y : EucSpace d) :
    HasGradientAt (fun z ↦ k z y)
      (gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
        (WithLp.toLp 2 (x, y))).fst x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hinj : HasFDerivAt (fun z : EucSpace d ↦ WithLp.toLp 2 (z, y)) (inlProdLp d) x :=
    (((inlProdLp d).hasFDerivAt (x := x)).add_const (WithLp.toLp 2 (0, y))).congr_of_eventuallyEq
      (.of_forall fun z ↦ by
        change WithLp.toLp 2 (z, y) = WithLp.toLp 2 (z, 0) + WithLp.toLp 2 (0, y)
        rw [← WithLp.toLp_add]
        congr 1; ext <;> simp)
  have hfd : fderiv ℝ (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
      (WithLp.toLp 2 (x, y)) ∘L inlProdLp d =
      toDual ℝ (EucSpace d)
        (gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
          (WithLp.toLp 2 (x, y))).fst := by
    ext u
    rw [ContinuousLinearMap.comp_apply,
      ← toDual_gradient (f := fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd),
      toDual_apply_apply, toDual_apply_apply]
    change ⟪gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
      (WithLp.toLp 2 (x, y)), WithLp.toLp 2 (u, 0)⟫_ℝ = _
    rw [WithLp.prod_inner_apply]
    simp
  exact ((hk (WithLp.toLp 2 (x, y))).hasFDerivAt.comp x hinj).congr_fderiv hfd

private lemma hasGradientAt_kernel_snd {d : ℕ} {k : EucSpace d → EucSpace d → ℝ}
    (hk : Differentiable ℝ fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
    (x y : EucSpace d) :
    HasGradientAt (fun z ↦ k x z)
      (gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
        (WithLp.toLp 2 (x, y))).snd y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hinj : HasFDerivAt (fun z : EucSpace d ↦ WithLp.toLp 2 (x, z)) (inrProdLp d) y :=
    (((inrProdLp d).hasFDerivAt (x := y)).add_const (WithLp.toLp 2 (x, 0))).congr_of_eventuallyEq
      (.of_forall fun z ↦ by
        change WithLp.toLp 2 (x, z) = WithLp.toLp 2 (0, z) + WithLp.toLp 2 (x, 0)
        rw [← WithLp.toLp_add]
        congr 1; ext <;> simp)
  have hfd : fderiv ℝ (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
      (WithLp.toLp 2 (x, y)) ∘L inrProdLp d =
      toDual ℝ (EucSpace d)
        (gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
          (WithLp.toLp 2 (x, y))).snd := by
    ext u
    rw [ContinuousLinearMap.comp_apply,
      ← toDual_gradient (f := fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd),
      toDual_apply_apply, toDual_apply_apply]
    change ⟪gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
      (WithLp.toLp 2 (x, y)), WithLp.toLp 2 (0, u)⟫_ℝ = _
    rw [WithLp.prod_inner_apply]
    simp
  exact ((hk (WithLp.toLp 2 (x, y))).hasFDerivAt.comp y hinj).congr_fderiv hfd

/-- Decomposition of the joint Euclidean gradient $\nabla k(x, y)$ on
$\mathbb{R}^d \times_2 \mathbb{R}^d$ into $(\nabla_x k(x, y), \nabla_y k(x, y))$. -/
theorem gradient_kernel_prodLp {d : ℕ} {k : EucSpace d → EucSpace d → ℝ}
    (hk : Differentiable ℝ fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
    (x y : EucSpace d) :
    gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
        (WithLp.toLp 2 (x, y)) =
      WithLp.toLp 2 (gradient (fun z ↦ k z y) x, gradient (fun z ↦ k x z) y) := by
  rw [(hasGradientAt_kernel_fst hk x y).gradient, (hasGradientAt_kernel_snd hk x y).gradient]
  rfl

/-- Equivalence between joint $L$-Lipschitz continuity of $\nabla k$ on
$\mathbb{R}^d \times_2 \mathbb{R}^d$ and the squared partial-gradient Lipschitz bound. -/
theorem lipschitz_gradient_kernel_iff_partial {d : ℕ} {k : EucSpace d → EucSpace d → ℝ}
    (hk : Differentiable ℝ fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
    {L : ℝ} (hL : 0 < L) :
    (∀ x x' y y' : EucSpace d,
      ‖gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
          (WithLp.toLp 2 (x, y)) -
        gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
          (WithLp.toLp 2 (x', y'))‖ ≤
        L * Real.sqrt (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2)) ↔
      (∀ x x' y y' : EucSpace d,
        ‖gradient (fun z ↦ k z y) x - gradient (fun z ↦ k z y') x'‖ ^ 2 +
          ‖gradient (fun z ↦ k x z) y - gradient (fun z ↦ k x' z) y'‖ ^ 2 ≤
          L ^ 2 * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2)) := by
  refine forall₄_congr fun x x' y y' ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), gradient_kernel_prodLp hk x y,
    gradient_kernel_prodLp hk x' y', WithLp.prod_norm_sq_eq_of_L2, mul_pow,
    Real.sq_sqrt (by positivity)]
  rfl

private lemma quad_growth_of_lipschitz_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : Differentiable ℝ f) {L : ℝ}
    (hL : 0 < L) (hlip : ∀ u v : E, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) :
    ∃ a > (0 : ℝ), ∀ u : E, |f u| ≤ a * (‖u‖ ^ 2 + 1) := by
  refine ⟨|f 0| + ‖gradient f 0‖ + L + 1, by positivity, fun u ↦ ?_⟩
  have hball : ∀ q ∈ Metric.closedBall (0 : E) ‖u‖, ‖fderiv ℝ f q‖ ≤ ‖gradient f 0‖ + L * ‖u‖ := by
    intro q hq
    have hq_norm : ‖q‖ ≤ ‖u‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    have h1 := norm_le_insert' (gradient f q) (gradient f 0)
    have h2 : ‖gradient f q - gradient f 0‖ ≤ L * ‖u‖ :=
      (hlip q 0).trans (by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hq_norm hL.le)
    linarith
  have hsub := Convex.norm_image_sub_le_of_norm_fderiv_le (x := (0 : E)) (y := u)
    (fun q _ ↦ hf q) hball (convex_closedBall 0 ‖u‖) (by simp [Metric.mem_closedBall])
    (by simp [Metric.mem_closedBall, dist_zero_right])
  rw [Real.norm_eq_abs, sub_zero] at hsub
  nlinarith [abs_sub_abs_le_abs_sub (f u) (f 0), sq_nonneg (‖u‖ - 1),
    norm_nonneg (gradient f 0), abs_nonneg (f 0), sq_nonneg ‖u‖]

private lemma lipschitz_gradient_prodLp {d : ℕ} {k : EucSpace d → EucSpace d → ℝ} {L : ℝ}
    (hlip : ∀ x x' y y' : EucSpace d,
      ‖gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
          (WithLp.toLp 2 (x, y)) -
        gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
          (WithLp.toLp 2 (x', y'))‖ ≤
        L * Real.sqrt (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2))
    (p q : WithLp 2 (EucSpace d × EucSpace d)) :
    ‖gradient (fun r : WithLp 2 (EucSpace d × EucSpace d) ↦ k r.fst r.snd) p -
        gradient (fun r : WithLp 2 (EucSpace d × EucSpace d) ↦ k r.fst r.snd) q‖ ≤
      L * ‖p - q‖ := by
  have hnorm : Real.sqrt (‖p.fst - q.fst‖ ^ 2 + ‖p.snd - q.snd‖ ^ 2) = ‖p - q‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (p - q)), WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hp : WithLp.toLp 2 (p.fst, p.snd) = p := rfl
  have hq : WithLp.toLp 2 (q.fst, q.snd) = q := rfl
  rw [← hnorm, ← hp, ← hq]
  exact hlip p.fst q.fst p.snd q.snd

private lemma continuous_partial_grad {d : ℕ} {k : EucSpace d → EucSpace d → ℝ}
    (hk : Differentiable ℝ fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x x' y y' : EucSpace d,
      ‖gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
          (WithLp.toLp 2 (x, y)) -
        gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
          (WithLp.toLp 2 (x', y'))‖ ≤
        L * Real.sqrt (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2))
    (u : EucSpace d) : Continuous fun y ↦ gradient (fun z ↦ k z y) u := by
  have hcont_gk : Continuous
      (gradient fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd) :=
    (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun p q ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le]
      exact lipschitz_gradient_prodLp hlip p q).continuous
  have heq : (fun y ↦ gradient (fun z ↦ k z y) u) = fun y ↦
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EucSpace d) (EucSpace d)
        (gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
          (WithLp.toLp 2 (u, y)))).1 := by
    ext y; rw [gradient_kernel_prodLp hk u y]; rfl
  rw [heq]
  exact continuous_fst.comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EucSpace d) (EucSpace d)).continuous.comp <|
      hcont_gk.comp <|
        ((WithLp.prodContinuousLinearEquiv 2 ℝ (EucSpace d) (EucSpace d)).symm.continuous).comp
          (continuous_const.prodMk continuous_id)

private lemma hasGradientAt_integral_kernel_wMeasure {d : ℕ} {k : EucSpace d → EucSpace d → ℝ}
    (hk : Differentiable ℝ fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
    {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x x' y y' : EucSpace d,
      ‖gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
          (WithLp.toLp 2 (x, y)) -
        gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
          (WithLp.toLp 2 (x', y'))‖ ≤
        L * Real.sqrt (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2))
    (μ_star : WSpace d) (x₀ : EucSpace d) :
    HasGradientAt (fun x ↦ ∫ y, k x y ∂(wMeasure μ_star))
      (∫ y, gradient (fun z ↦ k z y) x₀ ∂(wMeasure μ_star)) x₀ := by
  obtain ⟨a, ha, hqg⟩ := quad_growth_of_lipschitz_gradient hk hL (lipschitz_gradient_prodLp hlip)
  have hpart := (lipschitz_gradient_kernel_iff_partial hk hL).1 hlip
  have hcont_k (x : EucSpace d) : Continuous fun y ↦ k x y :=
    hk.continuous.comp
      (((WithLp.prodContinuousLinearEquiv 2 ℝ (EucSpace d) (EucSpace d)).symm.continuous).comp
        (continuous_const.prodMk continuous_id))
  have hF_int : Integrable (fun y ↦ k x₀ y) (wMeasure μ_star) := by
    refine HasQuadraticGrowth.integrable (hasQuadraticGrowth_iff.2 ⟨a * (‖x₀‖ ^ 2 + 1),
      by positivity, fun y ↦ ?_⟩) μ_star (hcont_k x₀).aestronglyMeasurable
    have h1 := hqg (WithLp.toLp 2 (x₀, y))
    rw [WithLp.prod_norm_sq_eq_of_L2] at h1
    change |k x₀ y| ≤ a * ((‖x₀‖ ^ 2 + ‖y‖ ^ 2) + 1) at h1
    nlinarith [mul_nonneg ha.le (mul_nonneg (sq_nonneg ‖x₀‖) (sq_nonneg ‖y‖)),
      sq_nonneg ‖x₀‖, sq_nonneg ‖y‖]
  set g₀ := ‖gradient (fun z ↦ k z 0) 0‖
  have hbound_int : Integrable (fun y : EucSpace d ↦ g₀ + L * (‖x₀‖ + 1 + ‖y‖))
      (wMeasure μ_star) :=
    (integrable_const g₀).add <|
      ((integrable_const (‖x₀‖ + 1)).add
        ((memLp_id_wMeasure μ_star).integrable one_le_two).norm).const_mul L
  have hgrad_le (y x : EucSpace d) (hx : x ∈ Metric.ball x₀ 1) :
      ‖gradient (fun z ↦ k z y) x‖ ≤ g₀ + L * (‖x₀‖ + 1 + ‖y‖) := by
    have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have hlt : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      linarith [norm_sub_norm_le x x₀]
    have hsq := hpart x 0 y 0
    simp only [sub_zero] at hsq
    have hdiff_le : ‖gradient (fun z ↦ k z y) x - gradient (fun z ↦ k z 0) 0‖ ≤
        L * (‖x‖ + ‖y‖) := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow]
      have hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg y]
      linarith [mul_le_mul_of_nonneg_left hxy (sq_nonneg L),
        sq_nonneg ‖gradient (fun z ↦ k x z) y - gradient (fun z ↦ k 0 z) 0‖]
    linarith [norm_le_insert' (gradient (fun z ↦ k z y) x) (gradient (fun z ↦ k z 0) 0),
      mul_le_mul_of_nonneg_left (add_le_add_right hx_norm ‖y‖) hL.le]
  have hint_grad : Integrable (fun y ↦ gradient (fun z ↦ k z y) x₀) (wMeasure μ_star) :=
    hbound_int.mono' (continuous_partial_grad hk hL hlip x₀).aestronglyMeasurable
      (.of_forall fun y ↦ hgrad_le y x₀ (Metric.mem_ball_self zero_lt_one))
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y ↦ k x y) (F' := fun x y ↦ fderiv ℝ (fun z ↦ k z y) x)
    (Metric.ball_mem_nhds x₀ zero_lt_one)
    (.of_forall fun x ↦ (hcont_k x).aestronglyMeasurable) hF_int
    (by
      have heq : (fun y ↦ fderiv ℝ (fun z ↦ k z y) x₀) =
          fun y ↦ toDual ℝ (EucSpace d) (gradient (fun z ↦ k z y) x₀) :=
        funext fun _ ↦ toDual_gradient.symm
      rw [heq]
      exact ((toDual ℝ (EucSpace d)).continuous.comp
        (continuous_partial_grad hk hL hlip x₀)).aestronglyMeasurable)
    (.of_forall fun y x hx ↦ by
      rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
      exact hgrad_le y x hx)
    hbound_int
    (.of_forall fun y x _ ↦ (hasGradientAt_kernel_fst hk x y).differentiableAt.hasFDerivAt)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hderiv using 1
  exact (((toDual ℝ (EucSpace d)).toContinuousLinearMap.integral_comp_comm hint_grad).symm).trans
    (integral_congr_ae (.of_forall fun _ ↦ toDual_gradient))

variable {d : ℕ} {k : EucSpace d → EucSpace d → ℝ}
  (hk : Differentiable ℝ fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
  {L : ℝ} (hL : 0 < L)
  (hlip : ∀ x x' y y' : EucSpace d,
    ‖gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
        (WithLp.toLp 2 (x, y)) -
      gradient (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦ k p.fst p.snd)
        (WithLp.toLp 2 (x', y'))‖ ≤
      L * Real.sqrt (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2))

include hk hL hlip in
/-- Differentiability of the marginal kernel potential $x \mapsto \int k(x, y)\,d\mu^*(y)$. -/
theorem differentiable_integral_kernel_wMeasure (μ_star : WSpace d) :
    Differentiable ℝ fun x ↦ ∫ y, k x y ∂(wMeasure μ_star) :=
  fun x ↦ (hasGradientAt_integral_kernel_wMeasure hk hL hlip μ_star x).differentiableAt

include hk hL hlip in
/-- Gradient commutation $\nabla_x \int k(x, y)\,d\mu^*(y) = \int \nabla_x k(x, y)\,d\mu^*(y)$. -/
theorem gradient_integral_kernel_wMeasure (μ_star : WSpace d) (x : EucSpace d) :
    gradient (fun z ↦ ∫ y, k z y ∂(wMeasure μ_star)) x =
      ∫ y, gradient (fun z ↦ k z y) x ∂(wMeasure μ_star) :=
  (hasGradientAt_integral_kernel_wMeasure hk hL hlip μ_star x).gradient

include hk hL hlip in
/-- $L$-Lipschitz continuity of the gradient of $x \mapsto \int k(x, y)\,d\mu^*(y)$. -/
theorem lipschitz_gradient_integral_kernel_wMeasure (μ_star : WSpace d) (x x' : EucSpace d) :
    ‖gradient (fun z ↦ ∫ y, k z y ∂(wMeasure μ_star)) x -
        gradient (fun z ↦ ∫ y, k z y ∂(wMeasure μ_star)) x'‖ ≤ L * ‖x - x'‖ := by
  have hpart := (lipschitz_gradient_kernel_iff_partial hk hL).1 hlip
  have hint_g (u : EucSpace d) :
      Integrable (fun y ↦ gradient (fun z ↦ k z y) u) (wMeasure μ_star) := by
    set g₀ := ‖gradient (fun z ↦ k z 0) u‖
    refine ((integrable_const g₀).add (((memLp_id_wMeasure μ_star).integrable
      one_le_two).norm.const_mul L)).mono' (continuous_partial_grad hk hL hlip
        u).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply, id_eq]
    have hsq := hpart u u y 0
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, sub_zero] at hsq
    have h1 : ‖gradient (fun z ↦ k z y) u - gradient (fun z ↦ k z 0) u‖ ≤ L * ‖y‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by
        rw [mul_pow]
        linarith [sq_nonneg ‖gradient (fun z ↦ k u z) y - gradient (fun z ↦ k u z) 0‖])
    linarith [norm_le_insert' (gradient (fun z ↦ k z y) u) (gradient (fun z ↦ k z 0) u)]
  rw [gradient_integral_kernel_wMeasure hk hL hlip μ_star x,
    gradient_integral_kernel_wMeasure hk hL hlip μ_star x', ← integral_sub (hint_g x) (hint_g x')]
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono
    ((hint_g x).sub (hint_g x')).norm (integrable_const (L * ‖x - x'‖)) fun y ↦ ?_).trans_eq
    (by simp)
  dsimp only [Pi.sub_apply]
  have hsq := hpart x x' y y
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by
    rw [mul_pow]; linarith [sq_nonneg ‖gradient (fun z ↦ k x z) y - gradient (fun z ↦ k x' z) y‖])

private lemma convexOn_half_norm_sq_add_of_lipschitz_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : Differentiable ℝ f) {L₀ α : ℝ}
    (hlip₀ : ∀ u v : E, ‖gradient f u - gradient f v‖ ≤ L₀ * ‖u - v‖)
    (hα : L₀ ≤ α) :
    ConvexOn ℝ Set.univ (fun u : E ↦ (α / 2) * ‖u‖ ^ 2 + f u) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set φ : ℝ → ℝ := fun t ↦ (α / 2) * ‖x + t • (y - x)‖ ^ 2 + f (x + t • (y - x))
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hnorm_sq (t : ℝ) : HasDerivAt (fun s : ℝ ↦ ‖x + s • (y - x)‖ ^ 2)
      (2 * ⟪x + t • (y - x), y - x⟫_ℝ) t := by
    have hpoly : (fun s : ℝ ↦ ‖x + s • (y - x)‖ ^ 2) =
        fun s ↦ ‖x‖ ^ 2 + s * (2 * ⟪x, y - x⟫_ℝ) + s ^ 2 * ‖y - x‖ ^ 2 := by
      ext s
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
      ring
    rw [hpoly]
    have hd1 := ((hasDerivAt_id t).mul_const (2 * ⟪x, y - x⟫_ℝ)).const_add (‖x‖ ^ 2)
    have hd2 := (hasDerivAt_pow 2 t).mul_const (‖y - x‖ ^ 2)
    exact (hd1.add hd2).congr_deriv (by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      push_cast; ring)
  have hφ_deriv (t : ℝ) : HasDerivAt φ
      (α * ⟪x + t • (y - x), y - x⟫_ℝ + ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ) t := by
    have hf_t : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)))
        ⟪gradient f (x + t • (y - x)), y - x⟫_ℝ t := by
      have hc := (hf (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t (hline t)
      rwa [← toDual_gradient, toDual_apply_apply] at hc
    have hmul := (hnorm_sq t).const_mul (α / 2)
    rw [show α / 2 * (2 * ⟪x + t • (y - x), y - x⟫_ℝ) = α * ⟪x + t • (y - x), y - x⟫_ℝ by ring]
      at hmul
    exact hmul.add hf_t
  have hmono : Monotone (deriv φ) := by
    intro t₁ t₂ ht
    rw [(hφ_deriv t₁).deriv, (hφ_deriv t₂).deriv]
    set u₁ := x + t₁ • (y - x)
    set u₂ := x + t₂ • (y - x)
    have hu_sub : u₂ - u₁ = (t₂ - t₁) • (y - x) := by simp only [u₁, u₂, sub_smul]; abel
    have hinner1 : ⟪u₂, y - x⟫_ℝ - ⟪u₁, y - x⟫_ℝ = (t₂ - t₁) * ‖y - x‖ ^ 2 := by
      rw [← inner_sub_left, hu_sub, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq]
    have hcs : |⟪gradient f u₂ - gradient f u₁, y - x⟫_ℝ| ≤ L₀ * (t₂ - t₁) * ‖y - x‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right (hlip₀ u₂ u₁) (norm_nonneg _)).trans_eq ?_
      rw [hu_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht)]; ring
    have hinner2 : -L₀ * (t₂ - t₁) * ‖y - x‖ ^ 2 ≤
        ⟪gradient f u₂, y - x⟫_ℝ - ⟪gradient f u₁, y - x⟫_ℝ := by
      rw [← inner_sub_left]; linarith [(abs_le.1 hcs).1]
    have hα_mul : α * ⟪u₂, y - x⟫_ℝ - α * ⟪u₁, y - x⟫_ℝ = α * (t₂ - t₁) * ‖y - x‖ ^ 2 := by
      linear_combination α * hinner1
    have hnn : 0 ≤ (α - L₀) * (t₂ - t₁) * ‖y - x‖ ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 hα) (sub_nonneg.2 ht)) (sq_nonneg ‖y - x‖)
    linarith
  have hstep := (hmono.convexOn_univ_of_deriv fun t ↦ (hφ_deriv t).differentiableAt).2
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
  have hb_pt : x + (a * (0 : ℝ) + b * (1 : ℝ)) • (y - x) = a • x + b • y := by
    have ha_eq : a = 1 - b := by linarith
    simp only [mul_zero, mul_one, zero_add, ha_eq, smul_sub, sub_smul, one_smul]; abel
  dsimp only [φ, smul_eq_mul] at hstep ⊢
  rwa [hb_pt, show x + (0 : ℝ) • (y - x) = x by simp, show x + (1 : ℝ) • (y - x) = y by simp]
    at hstep

include hk hL hlip in
/-- Convexity of $W(x, y) = \alpha \|x\|^2 + \alpha \|y\|^2 + k(x, y)$ for $\alpha \ge L$. -/
theorem convexOn_mmdRegKernel {α : ℝ} (hα : L ≤ α) :
    ConvexOn ℝ Set.univ (fun p : EucSpace d × EucSpace d ↦ mmdRegKernel k α p.1 p.2) := by
  have hconv_lp := convexOn_half_norm_sq_add_of_lipschitz_gradient hk
    (lipschitz_gradient_prodLp hlip) (α := 2 * α) (by linarith)
  have heq : (fun p : WithLp 2 (EucSpace d × EucSpace d) ↦
      (2 * α / 2) * ‖p‖ ^ 2 + k p.fst p.snd) = fun p ↦ mmdRegKernel k α p.fst p.snd := by
    ext p; rw [WithLp.prod_norm_sq_eq_of_L2, mmdRegKernel_apply]; ring
  rw [heq] at hconv_lp
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have h := hconv_lp.2 (mem_univ (WithLp.toLp 2 p)) (mem_univ (WithLp.toLp 2 q)) ha hb hab
  have hlin : a • WithLp.toLp 2 p + b • WithLp.toLp 2 q = WithLp.toLp 2 (a • p + b • q) := rfl
  rw [hlin] at h
  exact h

include hk hL hlip in
/-- Quadratic growth of $W(x, y)$ on $\mathbb{R}^d \times_2 \mathbb{R}^d$. -/
theorem quadGrowth_mmdRegKernel (α : ℝ) :
    ∃ a > (0 : ℝ), ∀ p : WithLp 2 (EucSpace d × EucSpace d),
      |mmdRegKernel k α p.fst p.snd| ≤ a * (‖p‖ ^ 2 + 1) := by
  obtain ⟨b, hb, hqg⟩ := quad_growth_of_lipschitz_gradient hk hL (lipschitz_gradient_prodLp hlip)
  refine ⟨|α| + b, by positivity, fun p ↦ ?_⟩
  have h1 : |mmdRegKernel k α p.fst p.snd| ≤ |α| * ‖p‖ ^ 2 + |k p.fst p.snd| := by
    rw [mmdRegKernel_apply, show α * ‖p.fst‖ ^ 2 + α * ‖p.snd‖ ^ 2 = α * ‖p‖ ^ 2 by
      rw [WithLp.prod_norm_sq_eq_of_L2]; ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖p‖)])
  nlinarith [hqg p, abs_nonneg α, sq_nonneg ‖p‖]

include hk hL hlip in
/-- Convexity of $x \mapsto \alpha \|x\|^2 + \int k(x, y)\,d\mu^*(y)$ for $\alpha \ge L$. -/
theorem convexOn_norm_sq_add_integral_kernel {α : ℝ} (hα : L ≤ α) (μ_star : WSpace d) :
    ConvexOn ℝ Set.univ (fun x : EucSpace d ↦ α * ‖x‖ ^ 2 + ∫ y, k x y ∂(wMeasure μ_star)) := by
  have hconv := convexOn_half_norm_sq_add_of_lipschitz_gradient
    (differentiable_integral_kernel_wMeasure hk hL hlip μ_star)
    (lipschitz_gradient_integral_kernel_wMeasure hk hL hlip μ_star) (α := 2 * α) (by linarith)
  have heq : (fun x : EucSpace d ↦ (2 * α / 2) * ‖x‖ ^ 2 + ∫ y, k x y ∂(wMeasure μ_star)) =
      fun x ↦ α * ‖x‖ ^ 2 + ∫ y, k x y ∂(wMeasure μ_star) := by ext x; ring
  rwa [heq] at hconv

include hk hL hlip in
/-- Quadratic growth of $x \mapsto \alpha \|x\|^2 + \int k(x, y)\,d\mu^*(y)$ on $\mathbb{R}^d$. -/
theorem hasQuadraticGrowth_norm_sq_add_integral_kernel (μ_star : WSpace d) (α : ℝ) :
    HasQuadraticGrowth (fun x : EucSpace d ↦ α * ‖x‖ ^ 2 + ∫ y, k x y ∂(wMeasure μ_star)) := by
  rw [hasQuadraticGrowth_iff]
  obtain ⟨b, hb, hqg⟩ := quad_growth_of_lipschitz_gradient
    (differentiable_integral_kernel_wMeasure hk hL hlip μ_star) hL
    (lipschitz_gradient_integral_kernel_wMeasure hk hL hlip μ_star)
  refine ⟨|α| + b, by positivity, fun x ↦ ?_⟩
  have h1 : |α * ‖x‖ ^ 2 + ∫ y, k x y ∂(wMeasure μ_star)| ≤
      |α| * ‖x‖ ^ 2 + |∫ y, k x y ∂(wMeasure μ_star)| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)])
  nlinarith [hqg x, abs_nonneg α, sq_nonneg ‖x‖]

include hk hL hlip in
/-- Concavity of $F(x) = -2\left(\alpha \|x\|^2 + \int k(x, y)\,d\mu^*(y)\right)$
for $\alpha \ge L$. -/
theorem concaveOn_mmdRegPotential {α : ℝ} (hα : L ≤ α) (μ_star : WSpace d) :
    ConcaveOn ℝ Set.univ (mmdRegPotential k μ_star α) := by
  have hconv := (convexOn_norm_sq_add_integral_kernel hk hL hlip hα μ_star).smul
    (c := (2 : ℝ)) zero_le_two
  have heq : mmdRegPotential k μ_star α =
      -fun x ↦ (2 : ℝ) • (α * ‖x‖ ^ 2 + ∫ y, k x y ∂(wMeasure μ_star)) := by
    ext x; simp only [mmdRegPotential_apply, Pi.neg_apply, smul_eq_mul]; ring
  rw [heq]
  exact hconv.neg

private lemma integrable_comp_kernel_push {W : EucSpace d → EucSpace d → ℝ}
    (hW_cont : Continuous (uncurry W)) {a : ℝ} (_ha : 0 < a)
    (hW_qg : ∀ x y : EucSpace d, |W x y| ≤ a * (‖x‖ ^ 2 + ‖y‖ ^ 2 + 1))
    (ν : WSpace d) {T : EucSpace d → EucSpace d} (hT : AEMeasurable T (wMeasure ν))
    (hL2 : MemLp T 2 (wMeasure ν)) :
    (∀ u : EucSpace d, Integrable (fun v ↦ W (T u) (T v)) (wMeasure ν)) ∧
      Integrable (fun u ↦ ∫ v, W (T u) (T v) ∂(wMeasure ν)) (wMeasure ν) := by
  have hT_sq : Integrable (fun v : EucSpace d ↦ ‖T v‖ ^ 2) (wMeasure ν) :=
    (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2
  have hdom (u : EucSpace d) :
      Integrable (fun v : EucSpace d ↦ a * (‖T u‖ ^ 2 + 1) + a * ‖T v‖ ^ 2) (wMeasure ν) :=
    (integrable_const (a * (‖T u‖ ^ 2 + 1))).add (hT_sq.const_mul a)
  have hslice (u : EucSpace d) : Integrable (fun v ↦ W (T u) (T v)) (wMeasure ν) :=
    (hdom u).mono'
      ((hW_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.comp_aemeasurable
        hT)
      (.of_forall fun v ↦ by rw [Real.norm_eq_abs]; linarith [hW_qg (T u) (T v)])
  refine ⟨hslice, ?_⟩
  set C := ∫ v, ‖T v‖ ^ 2 ∂(wMeasure ν)
  refine ((hT_sq.const_mul a).add (integrable_const (a * (C + 1)))).mono'
    (hW_cont.aestronglyMeasurable.comp_aemeasurable (hT.prodMap hT)).integral_prod_right'
    (.of_forall fun u ↦ ?_)
  dsimp only [Pi.add_apply]
  refine (norm_integral_le_integral_norm _).trans <|
    (integral_mono (hslice u).norm (hdom u) fun v ↦ ?_).trans_eq ?_
  · rw [Real.norm_eq_abs]; linarith [hW_qg (T u) (T v)]
  · rw [integral_add (integrable_const (a * (‖T u‖ ^ 2 + 1))) (hT_sq.const_mul a),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    ring

private lemma double_integral_map_eq {W : EucSpace d → EucSpace d → ℝ}
    (hW_cont : Continuous (uncurry W)) (ν : WSpace d) {T : EucSpace d → EucSpace d}
    (hT : AEMeasurable T (wMeasure ν)) :
    ∫ x, ∫ y, W x y ∂((wMeasure ν).map T) ∂((wMeasure ν).map T) =
      ∫ u, ∫ v, W (T u) (T v) ∂(wMeasure ν) ∂(wMeasure ν) := by
  have hinner (x : EucSpace d) :
      ∫ y, W x y ∂((wMeasure ν).map T) = ∫ v, W x (T v) ∂(wMeasure ν) :=
    integral_map hT (hW_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  simp_rw [hinner]
  exact integral_map hT ((hW_cont.aestronglyMeasurable.comp_aemeasurable
    (measurable_id.aemeasurable.prodMap hT)).integral_prod_right')

include hk hL hlip in
/-- Generalized geodesic convexity of $\mathscr{H}_W(\mu) = \iint W(x, y)\,d\mu(y)\,d\mu(x)$ for
$W(x, y) = \alpha \|x\|^2 + \alpha \|y\|^2 + k(x, y)$ whenever $\alpha \ge L$. -/
theorem isConvexAlongGeneralizedGeodesics_mmdInteractionFunctional {α : ℝ} (hα : L ≤ α) :
    IsConvexAlongGeneralizedGeodesics (mmdInteractionFunctional (mmdRegKernel k α)) := by
  have hconv := convexOn_mmdRegKernel hk hL hlip hα
  obtain ⟨a, ha, hqg_lp⟩ := quadGrowth_mmdRegKernel hk hL hlip α
  have hqg (x y : EucSpace d) : |mmdRegKernel k α x y| ≤ a * (‖x‖ ^ 2 + ‖y‖ ^ 2 + 1) := by
    simpa [WithLp.prod_norm_sq_eq_of_L2] using hqg_lp (WithLp.toLp 2 (x, y))
  have hW_cont : Continuous (uncurry (mmdRegKernel k α)) :=
    (((continuous_fst.norm.pow 2).const_mul α).add ((continuous_snd.norm.pow 2).const_mul α)).add
      (hk.continuous.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (EucSpace d) (EucSpace d)).symm.continuous)
  rw [isConvexAlongGeneralizedGeodesics_def]
  intro μ π ν hν t ht
  simp only [mmdInteractionFunctional_apply, wMeasure_pushforwardWSpace]
  set T₁ := optimalTransportMap ν μ
  set T₂ := optimalTransportMap ν π
  set Tt : EucSpace d → EucSpace d := fun x ↦ t • T₁ x + (1 - t) • T₂ x
  have hT₁_m : AEMeasurable T₁ (wMeasure ν) := (measurable_optimalTransportMap ν μ).aemeasurable
  have hT₂_m : AEMeasurable T₂ (wMeasure ν) := (measurable_optimalTransportMap ν π).aemeasurable
  have hTt_m : AEMeasurable Tt (wMeasure ν) :=
    (measurable_smul_optimalTransportMap_add ν μ π t).aemeasurable
  have hT₁_int :=
    integrable_comp_kernel_push hW_cont ha hqg ν hT₁_m (hν.memLp_optimalTransportMap μ)
  have hT₂_int :=
    integrable_comp_kernel_push hW_cont ha hqg ν hT₂_m (hν.memLp_optimalTransportMap π)
  have hTt_int := integrable_comp_kernel_push hW_cont ha hqg ν hTt_m
    (hν.memLp_smul_optimalTransportMap_add μ π t)
  rw [← hν.map_optimalTransportMap μ, ← hν.map_optimalTransportMap π,
    double_integral_map_eq hW_cont ν hTt_m, double_integral_map_eq hW_cont ν hT₁_m,
    double_integral_map_eq hW_cont ν hT₂_m, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hT₁_int.2.const_mul t) (hT₂_int.2.const_mul (1 - t))]
  refine integral_mono hTt_int.2 ((hT₁_int.2.const_mul t).add (hT₂_int.2.const_mul (1 - t)))
    fun u ↦ ?_
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hT₁_int.1 u).const_mul t) ((hT₂_int.1 u).const_mul (1 - t))]
  refine integral_mono (hTt_int.1 u)
    (((hT₁_int.1 u).const_mul t).add ((hT₂_int.1 u).const_mul (1 - t))) fun v ↦ ?_
  simpa [Tt, smul_eq_mul] using
    hconv.2 (mem_univ (T₁ u, T₁ v)) (mem_univ (T₂ u, T₂ v)) ht.1 (sub_nonneg.2 ht.2) (by ring)

include hk hL hlip in
/-- Exact DC cancellation identity rewriting the MMD interaction-plus-potential functional as the
sum of the regularized interaction functional and the regularized concave potential energy. -/
theorem mmd_free_energy_eq_reg_dc (μ μ_star : WSpace d) (α : ℝ) :
    ∫ x, ∫ y, k x y ∂(wMeasure μ) ∂(wMeasure μ) -
        2 * ∫ x, ∫ y, k x y ∂(wMeasure μ_star) ∂(wMeasure μ) =
      ∫ x, ∫ y, mmdRegKernel k α x y ∂(wMeasure μ) ∂(wMeasure μ) +
        ∫ x, mmdRegPotential k μ_star α x ∂(wMeasure μ) := by
  obtain ⟨a, ha, hqg_lp⟩ := quad_growth_of_lipschitz_gradient hk hL (lipschitz_gradient_prodLp hlip)
  have hqg (x y : EucSpace d) : |k x y| ≤ a * (‖x‖ ^ 2 + ‖y‖ ^ 2 + 1) := by
    simpa [WithLp.prod_norm_sq_eq_of_L2] using hqg_lp (WithLp.toLp 2 (x, y))
  have hcont_k : Continuous (uncurry k) :=
    hk.continuous.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EucSpace d) (EucSpace d)).symm.continuous
  have hk_int := integrable_comp_kernel_push hcont_k ha hqg μ measurable_id.aemeasurable
    (memLp_id_wMeasure μ)
  dsimp only [id_eq] at hk_int
  have hnorm_int : Integrable (fun x : EucSpace d ↦ α * ‖x‖ ^ 2) (wMeasure μ) :=
    (integrable_norm_sq_wMeasure μ).const_mul α
  have hv_int : Integrable (fun x : EucSpace d ↦ ∫ y, k x y ∂(wMeasure μ_star)) (wMeasure μ) := by
    have h0 := (hasQuadraticGrowth_norm_sq_add_integral_kernel hk hL hlip μ_star 0).integrable μ
      (((continuous_const.mul (continuous_norm.pow 2)).add
        (differentiable_integral_kernel_wMeasure hk hL hlip
          μ_star).continuous).aestronglyMeasurable)
    exact h0.congr (.of_forall fun x ↦ by simp)
  set Cμ := ∫ y, α * ‖y‖ ^ 2 ∂(wMeasure μ)
  have hW_inner (x : EucSpace d) :
      ∫ y, mmdRegKernel k α x y ∂(wMeasure μ) =
        (α * ‖x‖ ^ 2 + Cμ) + ∫ y, k x y ∂(wMeasure μ) := by
    simp_rw [mmdRegKernel_apply]
    have hsum_y : Integrable (fun y : EucSpace d ↦ α * ‖x‖ ^ 2 + α * ‖y‖ ^ 2) (wMeasure μ) :=
      (integrable_const (α * ‖x‖ ^ 2)).add hnorm_int
    rw [integral_add hsum_y (hk_int.1 x),
      integral_add (integrable_const (α * ‖x‖ ^ 2)) hnorm_int]
    simp [Cμ]
  simp_rw [hW_inner, mmdRegPotential_apply]
  have hsum_x : Integrable (fun x : EucSpace d ↦ α * ‖x‖ ^ 2 + Cμ) (wMeasure μ) :=
    hnorm_int.add (integrable_const Cμ)
  rw [integral_add hsum_x hk_int.2, integral_add hnorm_int (integrable_const Cμ)]
  simp only [Cμ, integral_const_mul, integral_add hnorm_int hv_int, integral_const, probReal_univ,
    one_smul]
  ring

end SmoothKernel

end Papers.arxiv_2406_00502
