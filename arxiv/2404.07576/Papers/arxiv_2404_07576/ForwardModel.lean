module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias S. Feinler, Bernadette N. Hahn,
   "GAN-based iterative motion estimation in HASTE MRI", arXiv:2404.07576,
   https://arxiv.org/abs/2404.07576v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mathias S. Feinler and Bernadette N. Hahn,
"GAN-based iterative motion estimation in HASTE MRI", arXiv:2404.07576 (arXiv:2404.07576v1),
https://arxiv.org/abs/2404.07576v1. Original paper copyright (c) 2024 Mathias S. Feinler and
Bernadette N. Hahn, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2404_07576/README.md.
-/

public import PaperLib.Analysis.Fourier.RectangularDFT
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

/-!
# Forward Imaging Model, HASTE Trajectory, and Partial Reconstruction Theory

Lean 4 formalization of the dynamic multishot MRI forward imaging model, HASTE sampling
trajectory, variational data-consistency inverse problem, zero-residual static replicability, and
ground-truth partial reconstruction properties from Sections 2 and 3.1 of Mathias S. Feinler and
Bernadette N. Hahn, *GAN-based iterative motion estimation in HASTE MRI* (`arXiv:2404.07576v1`).

## Main declarations

* **Field of view and pullback image warping**:
  - `Papers.arxiv_2404_07576.fovRect`, `Papers.arxiv_2404_07576.fovRect_def`,
    `Papers.arxiv_2404_07576.mem_fovRect_iff`, `Papers.arxiv_2404_07576.convex_fovRect`,
    `Papers.arxiv_2404_07576.isClosed_fovRect`, `Papers.arxiv_2404_07576.nonempty_fovRect`
  - `Papers.arxiv_2404_07576.warpImage`, `Papers.arxiv_2404_07576.warpImage_def`,
    `Papers.arxiv_2404_07576.warpImage_apply`, `Papers.arxiv_2404_07576.warpImage_id`,
    `Papers.arxiv_2404_07576.warpImage_comp`, `Papers.arxiv_2404_07576.warpImage_equiv_symm`,
    `Papers.arxiv_2404_07576.warpImage_symm_equiv`, `Papers.arxiv_2404_07576.warpImage_zero`,
    `Papers.arxiv_2404_07576.warpImage_add_image`,
    `Papers.arxiv_2404_07576.warpImage_smul_image`
  - `Papers.arxiv_2404_07576.warpImageLinearMap`,
    `Papers.arxiv_2404_07576.warpImageLinearMap_def`,
    `Papers.arxiv_2404_07576.warpImageLinearMap_apply`,
    `Papers.arxiv_2404_07576.exists_warpImage_add_ne`
* **Continuous multishot Batchelor forward operator and Gaussian noise likelihood**:
  - `Papers.arxiv_2404_07576.batchelorForward`, `Papers.arxiv_2404_07576.batchelorForward_def`,
    `Papers.arxiv_2404_07576.batchelorForward_apply`,
    `Papers.arxiv_2404_07576.batchelorForward_zero_image`,
    `Papers.arxiv_2404_07576.batchelorForward_smul_image`,
    `Papers.arxiv_2404_07576.batchelorForward_add_image`
  - `Papers.arxiv_2404_07576.noisyBatchelorData`,
    `Papers.arxiv_2404_07576.noisyBatchelorData_def`,
    `Papers.arxiv_2404_07576.noisyBatchelorData_apply`,
    `Papers.arxiv_2404_07576.isotropicGaussianDensity`,
    `Papers.arxiv_2404_07576.isotropicGaussianLogLikelihood`,
    `Papers.arxiv_2404_07576.log_isotropicGaussianDensity`,
    `Papers.arxiv_2404_07576.integral_isotropicGaussianDensity_eq_one`,
    `Papers.arxiv_2404_07576.isotropicGaussianLogLikelihood_le_iff`,
    `Papers.arxiv_2404_07576.isotropicGaussianDensity_le_iff`
* **Discrete multishot forward operator and variational inverse problem**:
  - `Papers.arxiv_2404_07576.discreteForward`, `Papers.arxiv_2404_07576.discreteForward_def`,
    `Papers.arxiv_2404_07576.discreteForward_apply`,
    `Papers.arxiv_2404_07576.discreteForwardLinearMap`,
    `Papers.arxiv_2404_07576.discreteWarpForward`
  - `Papers.arxiv_2404_07576.discreteResidualSq`,
    `Papers.arxiv_2404_07576.discreteResidualSq_nonneg`,
    `Papers.arxiv_2404_07576.discreteResidualSq_eq_zero_iff`,
    `Papers.arxiv_2404_07576.IsJointMotionReco`,
    `Papers.arxiv_2404_07576.IsStaticMotionReco`,
    `Papers.arxiv_2404_07576.isJointMotionReco_groundTruth`
* **HASTE sampling trajectory and zero-residual static replicability**:
  - `Papers.arxiv_2404_07576.hasteTime`, `Papers.arxiv_2404_07576.hastePhaseFreq`,
    `Papers.arxiv_2404_07576.hasteMask`, `Papers.arxiv_2404_07576.hasteTime_zero`,
    `Papers.arxiv_2404_07576.hasteTime_half`, `Papers.arxiv_2404_07576.hasteTime_mem_Icc`,
    `Papers.arxiv_2404_07576.strictMono_hasteTime`,
    `Papers.arxiv_2404_07576.hastePhaseFreq_hasteTime`,
    `Papers.arxiv_2404_07576.hasteMask_mul_eq_zero_of_ne`
  - `Papers.arxiv_2404_07576.discreteHasteMask`,
    `Papers.arxiv_2404_07576.discreteHasteMask_mul_eq_zero_of_ne`,
    `Papers.arxiv_2404_07576.stitchedHasteSpectrum`,
    `Papers.arxiv_2404_07576.hasteStaticReplicant`,
    `Papers.arxiv_2404_07576.discreteResidualSq_hasteStaticReplicant`,
    `Papers.arxiv_2404_07576.isStaticMotionReco_hasteStaticReplicant`,
    `Papers.arxiv_2404_07576.exists_hasteStaticReplicant_zero_residual_ne_ref`
* **Ground-truth partial reconstructions: non-commutation and convergence**:
  - `Papers.arxiv_2404_07576.partialStaticReco`, `Papers.arxiv_2404_07576.shotPartialReco`
  - `Papers.arxiv_2404_07576.rot90LIE`, `Papers.arxiv_2404_07576.rot90CLE`,
    `Papers.arxiv_2404_07576.fourier_warpImage_continuousLinearEquiv`,
    `Papers.arxiv_2404_07576.fourier_warpImage_rot90CLE`,
    `Papers.arxiv_2404_07576.anisotropicGaussian`,
    `Papers.arxiv_2404_07576.fourier_anisotropicGaussian`,
    `Papers.arxiv_2404_07576.hasteMask_fourier_rot90CLE_ne`,
    `Papers.arxiv_2404_07576.warpImage_rot90CLE_fourierInv_stripe_ne`
  - `Papers.arxiv_2404_07576.uRot90`,
    `Papers.arxiv_2404_07576.exists_warpImage_uRot90_shotPartialReco_ne`,
    `Papers.arxiv_2404_07576.tendsto_shotPartialReco`,
    `Papers.arxiv_2404_07576.tendsto_batchelorForward_of_eLpNorm_tendsto_zero`

## Source correspondence

* `templateArxiv.tex` (`arXiv:2404.07576v1`):
  - Section 2.1 (`lines 125–140`) and Section 3.3 (`lines 218–231`):
    `fovRect`, `warpImage`, `warpImageLinearMap`, `exists_warpImage_add_ne`, `batchelorForward`,
    `noisyBatchelorData`.
  - Section 2.2 (`lines 145–155`): `hasteTime`, `hastePhaseFreq`,
    `hasteMask`, `hasteMask_mul_eq_zero_of_ne`, `discreteHasteMask`.
  - Section 1 (`lines 100–101`) and Section 2.3 (`lines 159–169`):
    `isotropicGaussianDensity`, `isotropicGaussianLogLikelihood`,
    `isotropicGaussianLogLikelihood_le_iff`, `discreteForward`, `discreteResidualSq`,
    `IsJointMotionReco`, `IsStaticMotionReco`, `hasteStaticReplicant`,
    `discreteResidualSq_hasteStaticReplicant`, `isStaticMotionReco_hasteStaticReplicant`,
    `exists_hasteStaticReplicant_zero_residual_ne_ref`.
  - Section 3.1 (`lines 172–189`): `partialStaticReco`,
    `shotPartialReco`, `rot90CLE`, `fourier_warpImage_rot90CLE`, `anisotropicGaussian`,
    `hasteMask_fourier_rot90CLE_ne`, `warpImage_rot90CLE_fourierInv_stripe_ne`, `uRot90`,
    `exists_warpImage_uRot90_shotPartialReco_ne`, `tendsto_shotPartialReco`,
    `tendsto_batchelorForward_of_eLpNorm_tendsto_zero`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal FourierTransform Real RealInnerProductSpace Topology

namespace Papers.arxiv_2404_07576

/-! ### 1. Field of View and Pullback Image Warping -/

section FieldOfViewAndWarping

/-- Two-dimensional rectangular field of view $[a_1, b_1] \times [a_2, b_2] \subseteq \mathbb{R}^2$
in Euclidean coordinates. -/
def fovRect (a₁ b₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂}

/-- Definitional formula for `fovRect`. -/
theorem fovRect_def (a₁ b₁ a₂ b₂ : ℝ) :
    fovRect a₁ b₁ a₂ b₂ = {x | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂} := by rfl

@[simp, grind =]
theorem mem_fovRect_iff (a₁ b₁ a₂ b₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fovRect a₁ b₁ a₂ b₂ ↔ x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂ := by rfl

/-- Every rectangular field of view `fovRect a₁ b₁ a₂ b₂` is convex in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_fovRect (a₁ b₁ a₂ b₂ : ℝ) : Convex ℝ (fovRect a₁ b₁ a₂ b₂) :=
  ((convex_Icc a₁ b₁).linear_preimage (EuclideanSpace.proj 0).toLinearMap).inter
    ((convex_Icc a₂ b₂).linear_preimage (EuclideanSpace.proj 1).toLinearMap)

/-- Every rectangular field of view `fovRect a₁ b₁ a₂ b₂` is closed in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_fovRect (a₁ b₁ a₂ b₂ : ℝ) : IsClosed (fovRect a₁ b₁ a₂ b₂) :=
  (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)

/-- When $a_1 \le b_1$ and $a_2 \le b_2$, `fovRect a₁ b₁ a₂ b₂` is nonempty. -/
theorem nonempty_fovRect {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    (fovRect a₁ b₁ a₂ b₂).Nonempty :=
  ⟨WithLp.toLp 2 ![a₁, a₂], ⟨le_rfl, h₁⟩, ⟨le_rfl, h₂⟩⟩

/-- Pullback image warping $U[s](x) = s(u(x))$ evaluating an image $s \colon Y \to V$ along a
spatial deformation map $u \colon X \to Y$. -/
def warpImage {X Y V : Type*} (u : X → Y) (s : Y → V) (x : X) : V := s (u x)

/-- Function-level definitional formula for `warpImage`. -/
theorem warpImage_def {X Y V : Type*} (u : X → Y) (s : Y → V) :
    warpImage u s = fun x ↦ s (u x) := by rfl

@[simp, grind =]
theorem warpImage_apply {X Y V : Type*} (u : X → Y) (s : Y → V) (x : X) :
    warpImage u s x = s (u x) := by rfl

@[simp, grind =]
theorem warpImage_id {X V : Type*} (s : X → V) : warpImage id s = s := by rfl

/-- Contravariant functoriality of pullback image warping under composition of deformations. -/
theorem warpImage_comp {X Y Z V : Type*} (u₁ : X → Y) (u₂ : Y → Z) (s : Z → V) :
    warpImage u₁ (warpImage u₂ s) = warpImage (u₂ ∘ u₁) s := by rfl

@[simp]
theorem warpImage_equiv_symm {X Y V : Type*} (e : X ≃ Y) (s : X → V) :
    warpImage e (warpImage e.symm s) = s := by ext x; simp

@[simp]
theorem warpImage_symm_equiv {X Y V : Type*} (e : X ≃ Y) (s : Y → V) :
    warpImage e.symm (warpImage e s) = s := by ext y; simp

@[simp]
theorem warpImage_zero {X Y V : Type*} [Zero V] (u : X → Y) :
    warpImage u (0 : Y → V) = 0 := by rfl

/-- Pullback image warping is additive in the warped image. -/
theorem warpImage_add_image {X Y V : Type*} [Add V] (u : X → Y) (s₁ s₂ : Y → V) :
    warpImage u (s₁ + s₂) = warpImage u s₁ + warpImage u s₂ := by rfl

/-- Pullback image warping commutes with scalar multiplication of the warped image. -/
theorem warpImage_smul_image {R X Y V : Type*} [SMul R V] (u : X → Y) (r : R) (s : Y → V) :
    warpImage u (r • s) = r • warpImage u s := by rfl

/-- Pullback image warping along $u \colon X \to Y$ bundled as an $R$-linear map
$(Y \to V) \to_R (X \to V)$. -/
def warpImageLinearMap (R : Type*) {X Y V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (u : X → Y) : (Y → V) →ₗ[R] (X → V) where
  toFun := warpImage u
  map_add' := warpImage_add_image u
  map_smul' := warpImage_smul_image u

/-- Function-level definitional formula for `warpImageLinearMap`. -/
theorem warpImageLinearMap_def (R : Type*) {X Y V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (u : X → Y) (s : Y → V) :
    warpImageLinearMap R u s = warpImage u s := by rfl

@[simp, grind =]
theorem warpImageLinearMap_apply (R : Type*) {X Y V : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] (u : X → Y) (s : Y → V) (x : X) :
    warpImageLinearMap R u s x = s (u x) := by rfl

/-- Smooth two-dimensional anisotropic Gaussian phantom
$s(x_0, x_1) = \exp(-\pi (x_0^2 + 2 x_1^2))$ on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def anisotropicGaussian (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((Real.exp (-(Real.pi * (x 0 ^ 2 + 2 * x 1 ^ 2))) : ℝ) : ℂ)

/-- Definitional formula for `anisotropicGaussian`. -/
theorem anisotropicGaussian_def (x : EuclideanSpace ℝ (Fin 2)) :
    anisotropicGaussian x = ((Real.exp (-(Real.pi * (x 0 ^ 2 + 2 * x 1 ^ 2))) : ℝ) : ℂ) := by rfl

private lemma contDiff_coord (i : Fin 2) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff : ContDiff ℝ ⊤ _)

/-- `anisotropicGaussian` is infinitely differentiable (`C^∞`) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_anisotropicGaussian : ContDiff ℝ ⊤ anisotropicGaussian := by
  have hexp : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-(Real.pi * (x 0 ^ 2 + 2 * x 1 ^ 2)))) :=
    Real.contDiff_exp.comp ((contDiff_const.mul
      (((contDiff_coord 0).pow 2).add (contDiff_const.mul ((contDiff_coord 1).pow 2)))).neg)
  exact Complex.ofRealCLM.contDiff.comp hexp

/-- `anisotropicGaussian` is Lebesgue integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_anisotropicGaussian : Integrable anisotropicGaussian := by
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have hb : ∀ i : Fin 2, 0 < ((![(Real.pi : ℂ), 2 * (Real.pi : ℂ)] i)).re := by
    intro i; fin_cases i <;> simp [Real.pi_pos]
  refine (GaussianFourier.integrable_cexp_neg_sum_mul_add hb (0 : Fin 2 → ℂ)).congr
    (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [Function.comp_apply, anisotropicGaussian_def, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, zero_mul, add_zero,
    Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- Pullback image warping is nonlinear in the deformation parameters: there exist vector fields
$u_1, u_2$ on $\mathbb{R}^2$ and a smooth integrable image $s \in C^\infty(\mathbb{R}^2, \mathbb{C})
\cap L^1(\mathbb{R}^2, \mathbb{C})$ such that $(u_1 + u_2)[s] \neq u_1[s] + u_2[s]$. -/
theorem exists_warpImage_add_ne :
    ∃ (u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (s : EuclideanSpace ℝ (Fin 2) → ℂ),
      ContDiff ℝ ⊤ s ∧ Integrable s ∧ warpImage (u₁ + u₂) s ≠ warpImage u₁ s + warpImage u₂ s := by
  refine ⟨id, id, anisotropicGaussian, contDiff_anisotropicGaussian,
    integrable_anisotropicGaussian, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  simp only [warpImage_apply, Pi.add_apply, id_eq, add_zero, anisotropicGaussian_def,
    PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
    Real.exp_zero, Complex.ofReal_one] at h0
  norm_num at h0

end FieldOfViewAndWarping

/-! ### 2. Continuous Multishot Batchelor Forward Operator and Gaussian Likelihood -/

section ContinuousForwardModel

section BatchelorOperator

variable {nCoils : ℕ} (M : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
  (S : Fin nCoils → EuclideanSpace ℝ (Fin 2) → ℂ)
  (U : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))

/-- Continuous multishot MRI forward operator mapping coil-weighted, motion-warped images
$x \mapsto S_c(x) s(U_t(x))$ to k-space measurements via the two-dimensional Fourier integral `𝓕`
and sampling mask $M_t$. -/
noncomputable def batchelorForward (s : EuclideanSpace ℝ (Fin 2) → ℂ) (t : ℝ) (c : Fin nCoils)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (M t ξ : ℂ) * 𝓕 (fun x ↦ S c x * warpImage (U t) s x) ξ

/-- Function-level definitional formula for `batchelorForward`. -/
theorem batchelorForward_def (s : EuclideanSpace ℝ (Fin 2) → ℂ) :
    batchelorForward M S U s =
      fun t c ξ ↦ (M t ξ : ℂ) * 𝓕 (fun x ↦ S c x * warpImage (U t) s x) ξ := by rfl

@[simp, grind =]
theorem batchelorForward_apply (s : EuclideanSpace ℝ (Fin 2) → ℂ) (t : ℝ) (c : Fin nCoils)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    batchelorForward M S U s t c ξ =
      (M t ξ : ℂ) * 𝓕 (fun x ↦ S c x * warpImage (U t) s x) ξ := by rfl

@[simp]
theorem batchelorForward_zero_image : batchelorForward M S U 0 = 0 := by
  ext t c ξ; simp [batchelorForward_apply, Real.fourier_eq]

/-- `batchelorForward` is $\mathbb{C}$-homogeneous in the reference image $s$. -/
theorem batchelorForward_smul_image (α : ℂ) (s : EuclideanSpace ℝ (Fin 2) → ℂ) (t : ℝ)
    (c : Fin nCoils) (ξ : EuclideanSpace ℝ (Fin 2)) :
    batchelorForward M S U (α • s) t c ξ = α * batchelorForward M S U s t c ξ := by
  have hfun : (fun x ↦ S c x * warpImage (U t) (α • s) x) =
      α • (fun x ↦ S c x * warpImage (U t) s x) := by ext x; simp [Pi.smul_apply, mul_left_comm]
  rw [batchelorForward_apply, hfun, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
    batchelorForward_apply, mul_left_comm]

/-- On coil-weighted integrable warped images, `batchelorForward` is additive in the reference
image. -/
theorem batchelorForward_add_image {s₁ s₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {t : ℝ}
    {c : Fin nCoils} (ξ : EuclideanSpace ℝ (Fin 2))
    (h₁ : Integrable (fun x ↦ S c x * warpImage (U t) s₁ x))
    (h₂ : Integrable (fun x ↦ S c x * warpImage (U t) s₂ x)) :
    batchelorForward M S U (s₁ + s₂) t c ξ =
      batchelorForward M S U s₁ t c ξ + batchelorForward M S U s₂ t c ξ := by
  have hfun : (fun x ↦ S c x * warpImage (U t) (s₁ + s₂) x) =
      (fun x ↦ S c x * warpImage (U t) s₁ x) + (fun x ↦ S c x * warpImage (U t) s₂ x) := by
    ext x; simp [mul_add]
  rw [batchelorForward_apply, hfun, h₁.fourier_add h₂, Pi.add_apply, mul_add,
    batchelorForward_apply, batchelorForward_apply]

/-- Additive noisy continuous multishot k-space measurement
$y_{t, c}(\xi) = \mathcal{A}_{t, c}(U, s)(\xi) + \eta_{t, c}(\xi)$. -/
noncomputable def noisyBatchelorData (s : EuclideanSpace ℝ (Fin 2) → ℂ)
    (η : ℝ → Fin nCoils → EuclideanSpace ℝ (Fin 2) → ℂ) (t : ℝ) (c : Fin nCoils)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  batchelorForward M S U s t c ξ + η t c ξ

/-- Function-level definitional formula for `noisyBatchelorData`. -/
theorem noisyBatchelorData_def (s : EuclideanSpace ℝ (Fin 2) → ℂ)
    (η : ℝ → Fin nCoils → EuclideanSpace ℝ (Fin 2) → ℂ) :
    noisyBatchelorData M S U s η =
      fun t c ξ ↦ batchelorForward M S U s t c ξ + η t c ξ := by rfl

@[simp, grind =]
theorem noisyBatchelorData_apply (s : EuclideanSpace ℝ (Fin 2) → ℂ)
    (η : ℝ → Fin nCoils → EuclideanSpace ℝ (Fin 2) → ℂ) (t : ℝ) (c : Fin nCoils)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    noisyBatchelorData M S U s η t c ξ = batchelorForward M S U s t c ξ + η t c ξ := by rfl

end BatchelorOperator

/-- Isotropic $d$-dimensional Gaussian probability density with noise standard deviation $\sigma$
evaluated on the measurement residual $y - \hat{y}$:
$(2 \pi \sigma^2)^{-d / 2} \exp(-\|y - \hat{y}\|^2 / (2 \sigma^2))$. -/
noncomputable def isotropicGaussianDensity {E : Type*} [SeminormedAddCommGroup E]
    (d : ℕ) (σ : ℝ) (y yHat : E) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - yHat‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional formula for `isotropicGaussianDensity`. -/
theorem isotropicGaussianDensity_def {E : Type*} [SeminormedAddCommGroup E]
    (d : ℕ) (σ : ℝ) (y yHat : E) :
    isotropicGaussianDensity d σ y yHat =
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - yHat‖ ^ 2 / (2 * σ ^ 2)) := by rfl

/-- Isotropic $d$-dimensional Gaussian log-likelihood on the measurement residual $y - \hat{y}$:
$-\frac{d}{2} \log(2 \pi \sigma^2) - \frac{\|y - \hat{y}\|^2}{2 \sigma^2}$. -/
noncomputable def isotropicGaussianLogLikelihood {E : Type*} [SeminormedAddCommGroup E]
    (d : ℕ) (σ : ℝ) (y yHat : E) : ℝ :=
  -(d : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) - ‖y - yHat‖ ^ 2 / (2 * σ ^ 2)

/-- Definitional formula for `isotropicGaussianLogLikelihood`. -/
theorem isotropicGaussianLogLikelihood_def {E : Type*} [SeminormedAddCommGroup E]
    (d : ℕ) (σ : ℝ) (y yHat : E) :
    isotropicGaussianLogLikelihood d σ y yHat =
      -(d : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) - ‖y - yHat‖ ^ 2 / (2 * σ ^ 2) := by rfl

/-- For $\sigma > 0$, `isotropicGaussianDensity` is strictly positive everywhere. -/
theorem isotropicGaussianDensity_pos {E : Type*} [SeminormedAddCommGroup E]
    (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (y yHat : E) :
    0 < isotropicGaussianDensity d σ y yHat := by
  rw [isotropicGaussianDensity_def]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- For $\sigma > 0$, the natural logarithm of `isotropicGaussianDensity` equals
`isotropicGaussianLogLikelihood`. -/
theorem log_isotropicGaussianDensity {E : Type*} [SeminormedAddCommGroup E]
    (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (y yHat : E) :
    Real.log (isotropicGaussianDensity d σ y yHat) =
      isotropicGaussianLogLikelihood d σ y yHat := by
  have hbase : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  rw [isotropicGaussianDensity_def, isotropicGaussianLogLikelihood_def,
    Real.log_mul (Real.rpow_pos_of_pos hbase _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hbase, Real.log_exp]
  ring

/-- `isotropicGaussianDensity d σ · yHat` integrates to $1$ with respect to Lebesgue measure on
`EuclideanSpace ℝ (Fin d)` for every $\sigma > 0$ and mean vector `yHat`. -/
theorem integral_isotropicGaussianDensity_eq_one (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (yHat : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), isotropicGaussianDensity d σ y yHat = 1 := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have hbase : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  simp_rw [isotropicGaussianDensity_def]
  rw [integral_const_mul,
    show (fun a : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖a - yHat‖ ^ 2 / (2 * σ ^ 2))) =
      fun a ↦ Real.exp (-(2 * σ ^ 2)⁻¹ * ‖a - yHat‖ ^ 2) by ext a; ring_nf,
    integral_sub_right_eq_self (fun v : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(2 * σ ^ 2)⁻¹ * ‖v‖ ^ 2)) yHat,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb,
    finrank_euclideanSpace, Fintype.card_fin, div_inv_eq_mul,
    show Real.pi * (2 * σ ^ 2) = 2 * Real.pi * σ ^ 2 by ring,
    ← Real.rpow_add hbase, neg_div, neg_add_cancel, Real.rpow_zero]

/-- Maximizing the isotropic Gaussian log-likelihood for $\sigma > 0$ is strictly equivalent to
minimizing the squared residual norm $\|y - \hat{y}\|^2$. -/
theorem isotropicGaussianLogLikelihood_le_iff {E : Type*} [SeminormedAddCommGroup E]
    (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (y yHat₁ yHat₂ : E) :
    isotropicGaussianLogLikelihood d σ y yHat₁ ≤
      isotropicGaussianLogLikelihood d σ y yHat₂ ↔
      ‖y - yHat₂‖ ^ 2 ≤ ‖y - yHat₁‖ ^ 2 := by
  have hden : 0 < 2 * σ ^ 2 := by positivity
  rw [isotropicGaussianLogLikelihood_def, isotropicGaussianLogLikelihood_def,
    sub_le_sub_iff_left, div_le_div_iff_of_pos_right hden]

/-- Maximizing the isotropic Gaussian density for $\sigma > 0$ is strictly equivalent to minimizing
the squared residual norm $\|y - \hat{y}\|^2$. -/
theorem isotropicGaussianDensity_le_iff {E : Type*} [SeminormedAddCommGroup E]
    (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (y yHat₁ yHat₂ : E) :
    isotropicGaussianDensity d σ y yHat₁ ≤ isotropicGaussianDensity d σ y yHat₂ ↔
      ‖y - yHat₂‖ ^ 2 ≤ ‖y - yHat₁‖ ^ 2 := by
  rw [← Real.log_le_log_iff (isotropicGaussianDensity_pos d hσ y yHat₁)
    (isotropicGaussianDensity_pos d hσ y yHat₂),
    log_isotropicGaussianDensity d hσ, log_isotropicGaussianDensity d hσ,
    isotropicGaussianLogLikelihood_le_iff d hσ]

end ContinuousForwardModel

/-! ### 3. Discrete Multishot Forward Operator and Variational Inverse Problem -/

section DiscreteForwardAndInverseProblem

/-- Flattening of multishot k-space data into Euclidean $\ell^2$ (`PiLp 2`) for Gaussian
log-likelihood comparison. -/
noncomputable def flattenKSpaceL2 {N nShots nCoils : ℕ}
    (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ) :
    PiLp 2 (fun _ : Fin nShots × Fin nCoils × (ZMod N × ZMod N) ↦ ℂ) :=
  WithLp.toLp 2 (fun idx ↦ y idx.1 idx.2.1 idx.2.2)

/-- Definitional formula for `flattenKSpaceL2`. -/
theorem flattenKSpaceL2_def {N nShots nCoils : ℕ}
    (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ) :
    flattenKSpaceL2 y = WithLp.toLp 2 (fun idx ↦ y idx.1 idx.2.1 idx.2.2) := by rfl

section NeZeroGrid

variable {N nShots nCoils : ℕ} [NeZero N]

/-- Discrete multishot MRI forward operator on $\mathbb{Z}/N\mathbb{Z} \times
\mathbb{Z}/N\mathbb{Z}$, mapping a reference image $s$ through shot deformation operators $W_j$,
coil sensitivity maps $S_c$, the two-dimensional DFT `ZMod.dft2D`, and k-space masks $M_j$. -/
noncomputable def discreteForward (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s : ZMod N × ZMod N → ℂ) (j : Fin nShots) (c : Fin nCoils) (k : ZMod N × ZMod N) : ℂ :=
  (M j k : ℂ) * ZMod.dft2D (fun p ↦ S c p * W j s p) k

/-- Function-level definitional formula for `discreteForward`. -/
theorem discreteForward_def (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s : ZMod N × ZMod N → ℂ) :
    discreteForward M S W s =
      fun j c k ↦ (M j k : ℂ) * ZMod.dft2D (fun p ↦ S c p * W j s p) k := by rfl

@[simp, grind =]
theorem discreteForward_apply (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s : ZMod N × ZMod N → ℂ) (j : Fin nShots) (c : Fin nCoils) (k : ZMod N × ZMod N) :
    discreteForward M S W s j c k = (M j k : ℂ) * ZMod.dft2D (fun p ↦ S c p * W j s p) k := by rfl

@[simp]
theorem discreteForward_zero_image (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ)) :
    discreteForward M S W 0 = 0 := by ext j c k; simp [discreteForward_apply]

/-- `discreteForward` is additive in the reference image $s$. -/
theorem discreteForward_add_image (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s₁ s₂ : ZMod N × ZMod N → ℂ) :
    discreteForward M S W (s₁ + s₂) = discreteForward M S W s₁ + discreteForward M S W s₂ := by
  ext j c k
  have hfun : (fun p ↦ S c p * W j (s₁ + s₂) p) =
      (fun p ↦ S c p * W j s₁ p) + (fun p ↦ S c p * W j s₂ p) := by ext p; simp [mul_add]
  rw [discreteForward_apply, hfun, map_add, Pi.add_apply, mul_add]; rfl

/-- `discreteForward` is $\mathbb{C}$-homogeneous in the reference image $s$. -/
theorem discreteForward_smul_image (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (α : ℂ) (s : ZMod N × ZMod N → ℂ) :
    discreteForward M S W (α • s) = α • discreteForward M S W s := by
  ext j c k
  have hfun : (fun p ↦ S c p * W j (α • s) p) = α • (fun p ↦ S c p * W j s p) := by
    ext p; simp [Pi.smul_apply, mul_left_comm]
  rw [discreteForward_apply, hfun, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, discreteForward_apply]
  ring

/-- `discreteForward` bundled as a $\mathbb{C}$-linear map in the reference image $s$. -/
noncomputable def discreteForwardLinearMap (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ)) :
    (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ) where
  toFun := discreteForward M S W
  map_add' := discreteForward_add_image M S W
  map_smul' := discreteForward_smul_image M S W

/-- Function-level definitional formula for `discreteForwardLinearMap`. -/
theorem discreteForwardLinearMap_def (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s : ZMod N × ZMod N → ℂ) :
    discreteForwardLinearMap M S W s = discreteForward M S W s := by rfl

@[simp, grind =]
theorem discreteForwardLinearMap_apply (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s : ZMod N × ZMod N → ℂ) (j : Fin nShots) (c : Fin nCoils) (k : ZMod N × ZMod N) :
    discreteForwardLinearMap M S W s j c k =
      (M j k : ℂ) * ZMod.dft2D (fun p ↦ S c p * W j s p) k := by rfl

/-- Specialization of `discreteForward` to coordinate-pullback deformations
$W_j = \mathrm{warpImageLinearMap}\;\mathbb{C}\;(U_j)$. -/
noncomputable def discreteWarpForward (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (U : Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N)
    (s : ZMod N × ZMod N → ℂ) (j : Fin nShots) (c : Fin nCoils) (k : ZMod N × ZMod N) : ℂ :=
  discreteForward M S (fun j' ↦ warpImageLinearMap ℂ (U j')) s j c k

/-- Function-level definitional formula for `discreteWarpForward`. -/
theorem discreteWarpForward_def (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (U : Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N) (s : ZMod N × ZMod N → ℂ) :
    discreteWarpForward M S U s =
      discreteForward M S (fun j' ↦ warpImageLinearMap ℂ (U j')) s := by rfl

@[simp, grind =]
theorem discreteWarpForward_apply (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (U : Fin nShots → ZMod N × ZMod N → ZMod N × ZMod N)
    (s : ZMod N × ZMod N → ℂ) (j : Fin nShots) (c : Fin nCoils) (k : ZMod N × ZMod N) :
    discreteWarpForward M S U s j c k =
      (M j k : ℂ) * ZMod.dft2D (fun p ↦ S c p * s (U j p)) k := by rfl

/-- Squared $\ell^2$ k-space data-consistency residual
$\sum_{j, c, k} \|y_{j, c}(k) - \mathcal{A}_{j, c}(W, s)(k)\|^2$. -/
noncomputable def discreteResidualSq (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ) (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s : ZMod N × ZMod N → ℂ) : ℝ :=
  ∑ j : Fin nShots, ∑ c : Fin nCoils, ∑ k : ZMod N × ZMod N,
    ‖y j c k - discreteForward M S W s j c k‖ ^ 2

/-- Definitional formula for `discreteResidualSq`. -/
theorem discreteResidualSq_def (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ) (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s : ZMod N × ZMod N → ℂ) :
    discreteResidualSq y M S W s =
      ∑ j : Fin nShots, ∑ c : Fin nCoils, ∑ k : ZMod N × ZMod N,
        ‖y j c k - discreteForward M S W s j c k‖ ^ 2 := by rfl

/-- The squared $\ell^2$ data-consistency residual is nonnegative. -/
theorem discreteResidualSq_nonneg (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ) (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s : ZMod N × ZMod N → ℂ) :
    0 ≤ discreteResidualSq y M S W s :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem discreteResidualSq_eq_zero_iff (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ) (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s : ZMod N × ZMod N → ℂ) :
    discreteResidualSq y M S W s = 0 ↔ discreteForward M S W s = y := by
  rw [discreteResidualSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _, Finset.mem_univ, forall_true_left,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ by ext j c k; exact (h j c k).symm, fun h j c k ↦ by rw [h]⟩

/-- The squared `PiLp 2` norm between flattened k-space measurements and `discreteForward M S W s`
equals `discreteResidualSq y M S W s`. -/
theorem norm_flattenKSpaceL2_sub_sq_eq_discreteResidualSq
    (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ) (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s : ZMod N × ZMod N → ℂ) :
    ‖flattenKSpaceL2 y - flattenKSpaceL2 (discreteForward M S W s)‖ ^ 2 =
      discreteResidualSq y M S W s := by
  rw [PiLp.norm_sq_eq_of_L2, discreteResidualSq_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type]; rfl

/-- Maximizing the isotropic Gaussian log-likelihood on flattened k-space measurements for
$\sigma > 0$ is strictly equivalent to minimizing `discreteResidualSq`. -/
theorem isotropicGaussianLogLikelihood_flattenKSpaceL2_le_iff (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ) (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (W₁ W₂ : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (s₁ s₂ : ZMod N × ZMod N → ℂ) :
    isotropicGaussianLogLikelihood d σ (flattenKSpaceL2 y)
        (flattenKSpaceL2 (discreteForward M S W₁ s₁)) ≤
      isotropicGaussianLogLikelihood d σ (flattenKSpaceL2 y)
        (flattenKSpaceL2 (discreteForward M S W₂ s₂)) ↔
      discreteResidualSq y M S W₂ s₂ ≤ discreteResidualSq y M S W₁ s₁ := by
  rw [isotropicGaussianLogLikelihood_le_iff d hσ,
    norm_flattenKSpaceL2_sub_sq_eq_discreteResidualSq,
    norm_flattenKSpaceL2_sub_sq_eq_discreteResidualSq]

/-- Constrained joint MRI reconstruction and motion estimation: $(W^*, s^*)$ minimizes
`discreteResidualSq y M S W s` over admissible deformations $W \in \mathcal{D}_U$ and admissible
images $s \in \mathcal{D}_s$. -/
def IsJointMotionReco (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ) (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (admissibleMotion : Set (Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ)))
    (admissibleImages : Set (ZMod N × ZMod N → ℂ))
    (WStar : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sStar : ZMod N × ZMod N → ℂ) : Prop :=
  WStar ∈ admissibleMotion ∧ sStar ∈ admissibleImages ∧
    ∀ W ∈ admissibleMotion, ∀ s ∈ admissibleImages,
      discreteResidualSq y M S WStar sStar ≤ discreteResidualSq y M S W s

/-- Definitional formula for `IsJointMotionReco`. -/
theorem isJointMotionReco_def (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ) (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (admissibleMotion : Set (Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ)))
    (admissibleImages : Set (ZMod N × ZMod N → ℂ))
    (WStar : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sStar : ZMod N × ZMod N → ℂ) :
    IsJointMotionReco y M S admissibleMotion admissibleImages WStar sStar ↔
      WStar ∈ admissibleMotion ∧ sStar ∈ admissibleImages ∧
        ∀ W ∈ admissibleMotion, ∀ s ∈ admissibleImages,
          discreteResidualSq y M S WStar sStar ≤ discreteResidualSq y M S W s := by rfl

/-- Unconstrained static MRI reconstruction: $s^{\mathrm{stat}}$ globally minimizes
`discreteResidualSq` with fixed identity deformations $W_j = \mathrm{id}$ over all candidate
images $s$. -/
def IsStaticMotionReco (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ) (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (sStat : ZMod N × ZMod N → ℂ) : Prop :=
  ∀ s : ZMod N × ZMod N → ℂ,
    discreteResidualSq y M S (fun _ ↦ LinearMap.id) sStat ≤
      discreteResidualSq y M S (fun _ ↦ LinearMap.id) s

/-- Definitional formula for `IsStaticMotionReco`. -/
theorem isStaticMotionReco_def (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ) (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (sStat : ZMod N × ZMod N → ℂ) :
    IsStaticMotionReco y M S sStat =
      ∀ s : ZMod N × ZMod N → ℂ,
        discreteResidualSq y M S (fun _ ↦ LinearMap.id) sStat ≤
          discreteResidualSq y M S (fun _ ↦ LinearMap.id) s := by rfl

@[simp, grind =]
theorem isStaticMotionReco_iff (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ) (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (sStat : ZMod N × ZMod N → ℂ) :
    IsStaticMotionReco y M S sStat ↔
      ∀ s : ZMod N × ZMod N → ℂ,
        discreteResidualSq y M S (fun _ ↦ LinearMap.id) sStat ≤
          discreteResidualSq y M S (fun _ ↦ LinearMap.id) s := by rfl

/-- Unconstrained static reconstruction is the specialization of `IsJointMotionReco` to singleton
identity motion `{(fun _ ↦ LinearMap.id)}` and `admissibleImages = Set.univ`. -/
theorem isJointMotionReco_singleton_id_univ_iff
    (y : Fin nShots → Fin nCoils → ZMod N × ZMod N → ℂ)
    (M : Fin nShots → ZMod N × ZMod N → ℝ) (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    (sStat : ZMod N × ZMod N → ℂ) :
    IsJointMotionReco y M S {fun _ ↦ LinearMap.id} Set.univ (fun _ ↦ LinearMap.id) sStat ↔
      IsStaticMotionReco y M S sStat := by simp [IsJointMotionReco]

/-- For noiseless measurements $y = \mathcal{A}(W^{\mathrm{ref}}, s^{\mathrm{ref}})$ generated by
an admissible pair $(W^{\mathrm{ref}}, s^{\mathrm{ref}}) \in \mathcal{D}_U \times \mathcal{D}_s$,
the ground truth achieves global minimum residual $0$ and satisfies `IsJointMotionReco`. -/
theorem isJointMotionReco_groundTruth (M : Fin nShots → ZMod N × ZMod N → ℝ)
    (S : Fin nCoils → ZMod N × ZMod N → ℂ)
    {admissibleMotion : Set (Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))}
    {admissibleImages : Set (ZMod N × ZMod N → ℂ)}
    {WRef : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ)}
    {sRef : ZMod N × ZMod N → ℂ}
    (hW : WRef ∈ admissibleMotion) (hs : sRef ∈ admissibleImages) :
    discreteResidualSq (discreteForward M S WRef sRef) M S WRef sRef = 0 ∧
      IsJointMotionReco (discreteForward M S WRef sRef) M S
        admissibleMotion admissibleImages WRef sRef := by
  have hzero : discreteResidualSq (discreteForward M S WRef sRef) M S WRef sRef = 0 := by simp
  exact ⟨hzero, hW, hs, fun W _ s _ ↦ hzero ▸ discreteResidualSq_nonneg _ M S W s⟩

end NeZeroGrid

end DiscreteForwardAndInverseProblem

/-! ### 4. HASTE Sampling Trajectory and Zero-Residual Static Replicability -/

section HASTESamplingAndDegeneracy

/-- Acquisition time $t_j = 2 j T / N$ of the $j$-th HASTE shot over total acquisition duration
$T$ and grid size $N$. -/
noncomputable def hasteTime (T : ℝ) (N j : ℕ) : ℝ := 2 * (j : ℝ) * T / (N : ℝ)

/-- Definitional formula for `hasteTime`. -/
theorem hasteTime_def (T : ℝ) (N j : ℕ) : hasteTime T N j = 2 * (j : ℝ) * T / (N : ℝ) := by rfl

@[simp]
theorem hasteTime_zero (T : ℝ) (N : ℕ) : hasteTime T N 0 = 0 := by simp [hasteTime_def]

/-- At the Half-Fourier endpoint $j = m$ of an even grid $N = 2 m$ ($m > 0$), `hasteTime` reaches
the total acquisition duration $T$. -/
theorem hasteTime_half (T : ℝ) {m : ℕ} (hm : 0 < m) : hasteTime T (2 * m) m = T := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [hasteTime_def, Nat.cast_mul, Nat.cast_ofNat]; field_simp

/-- For $T > 0$, $N > 0$, and $2 j \le N$, the HASTE shot time $t_j$ lies in $[0, T]$. -/
theorem hasteTime_mem_Icc {T : ℝ} {N j : ℕ} (hT : 0 < T) (hN : 0 < N) (hj : 2 * j ≤ N) :
    hasteTime T N j ∈ Set.Icc 0 T := by
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hj' : 2 * (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
  rw [hasteTime_def]
  exact ⟨by positivity, (div_le_iff₀ hN').mpr (by nlinarith)⟩

/-- For $T > 0$ and $N > 0$, the HASTE shot time `j ↦ hasteTime T N j` is strictly increasing. -/
theorem strictMono_hasteTime {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    StrictMono (hasteTime T N) := by
  intro j₁ j₂ hj
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hj' : (j₁ : ℝ) < (j₂ : ℝ) := Nat.cast_lt.mpr hj
  rw [hasteTime_def, hasteTime_def]
  exact div_lt_div_of_pos_right (by nlinarith) hN'

/-- Phase-encoding frequency $\xi_1(t) = \pi t / T$ extracted by HASTE at time $t$. -/
noncomputable def hastePhaseFreq (t T : ℝ) : ℝ := Real.pi * t / T

/-- Definitional formula for `hastePhaseFreq`. -/
theorem hastePhaseFreq_def (t T : ℝ) : hastePhaseFreq t T = Real.pi * t / T := by rfl

@[simp]
theorem hastePhaseFreq_zero (T : ℝ) : hastePhaseFreq 0 T = 0 := by simp [hastePhaseFreq_def]

/-- Evaluating `hastePhaseFreq` at `hasteTime T N j` for $T \neq 0$ yields $2 \pi j / N$. -/
theorem hastePhaseFreq_hasteTime {T : ℝ} (hT : T ≠ 0) (N j : ℕ) :
    hastePhaseFreq (hasteTime T N j) T = 2 * Real.pi * (j : ℝ) / (N : ℝ) := by
  rw [hastePhaseFreq_def, hasteTime_def]; field_simp

/-- Horizontal k-space line segment $\{(\xi_0, \xi_1) \in [-\pi, \pi]^2 \mid \xi_1 = \pi t / T\}$
acquired by HASTE at time $t$. -/
noncomputable def hasteLineSet (t T : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | ξ 0 ∈ Set.Icc (-Real.pi) Real.pi ∧ ξ 1 ∈ Set.Icc (-Real.pi) Real.pi ∧
    ξ 1 = hastePhaseFreq t T}

/-- Characteristic k-space mask $M_t(\xi)$ of the continuous HASTE trajectory on $[-\pi, \pi]^2$,
taking value $1$ on `hasteLineSet t T` and $0$ elsewhere. -/
noncomputable def hasteMask (t T : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (hasteLineSet t T).indicator 1 ξ

/-- Definitional formula for `hasteMask`. -/
theorem hasteMask_def (t T : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    hasteMask t T ξ = (hasteLineSet t T).indicator 1 ξ := by rfl

/-- `hasteMask t T ξ = 1` whenever $\xi \in [-\pi, \pi]^2$ satisfies $\xi_1 = \pi t / T$. -/
theorem hasteMask_eq_one_of_mem {t T : ℝ} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ hasteLineSet t T) : hasteMask t T ξ = 1 :=
  Set.indicator_of_mem hξ 1

/-- `hasteMask t T ξ = 0` whenever $\xi \notin \mathrm{hasteLineSet}\;t\;T$. -/
theorem hasteMask_eq_zero_of_notMem {t T : ℝ} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∉ hasteLineSet t T) : hasteMask t T ξ = 0 :=
  Set.indicator_of_notMem hξ 1

/-- Pairwise k-space disjointness of distinct HASTE shots: for $T > 0$, $N > 0$, and $j_1 \neq j_2$,
the k-space masks at $t_{j_1}$ and $t_{j_2}$ have identically zero pointwise product. -/
theorem hasteMask_mul_eq_zero_of_ne {T : ℝ} {N j₁ j₂ : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hne : j₁ ≠ j₂) (ξ : EuclideanSpace ℝ (Fin 2)) :
    hasteMask (hasteTime T N j₁) T ξ * hasteMask (hasteTime T N j₂) T ξ = 0 := by
  by_cases h₁ : ξ ∈ hasteLineSet (hasteTime T N j₁) T
  · have h₂ : ξ ∉ hasteLineSet (hasteTime T N j₂) T := fun h₂ ↦ hne <| by
      have heq := h₁.2.2.symm.trans h₂.2.2
      rwa [hastePhaseFreq_hasteTime hT.ne', hastePhaseFreq_hasteTime hT.ne',
        div_left_inj₀ (Nat.cast_ne_zero.mpr hN.ne'),
        mul_right_inj' (mul_ne_zero two_ne_zero Real.pi_ne_zero), Nat.cast_inj] at heq
    rw [hasteMask_eq_zero_of_notMem h₂, mul_zero]
  · rw [hasteMask_eq_zero_of_notMem h₁, zero_mul]

/-- Discrete Cartesian HASTE line mask on $\mathbb{Z}/N\mathbb{Z} \times \mathbb{Z}/N\mathbb{Z}$,
extracting the full frequency-encoding line at phase-encoding index `peLine j`. -/
def discreteHasteMask {N nShots : ℕ} (peLine : Fin nShots → ZMod N) (j : Fin nShots)
    (k : ZMod N × ZMod N) : ℝ :=
  if k.2 = peLine j then 1 else 0

/-- Function-level definitional formula for `discreteHasteMask`. -/
theorem discreteHasteMask_def {N nShots : ℕ} (peLine : Fin nShots → ZMod N) :
    discreteHasteMask peLine = fun j k ↦ if k.2 = peLine j then 1 else 0 := by rfl

@[simp, grind =]
theorem discreteHasteMask_apply {N nShots : ℕ} (peLine : Fin nShots → ZMod N) (j : Fin nShots)
    (k : ZMod N × ZMod N) :
    discreteHasteMask peLine j k = if k.2 = peLine j then 1 else 0 := by rfl

/-- Pairwise disjointness of discrete HASTE line masks for any injective schedule `peLine`. -/
theorem discreteHasteMask_mul_eq_zero_of_ne {N nShots : ℕ} {peLine : Fin nShots → ZMod N}
    (hpe : Function.Injective peLine) {j₁ j₂ : Fin nShots} (hne : j₁ ≠ j₂)
    (k : ZMod N × ZMod N) :
    discreteHasteMask peLine j₁ k * discreteHasteMask peLine j₂ k = 0 := by
  simp only [discreteHasteMask_apply]
  split_ifs with h₁ h₂
  · exact absurd (hpe (h₁.symm.trans h₂)) hne
  · ring
  · ring
  · ring

/-- Stitched multishot HASTE k-space array assembling the motion-corrupted DFT lines
$\sum_j M_j(k) (\mathrm{dft2D}(W_j s^{\mathrm{ref}}))(k)$. -/
noncomputable def stitchedHasteSpectrum {N nShots : ℕ} [NeZero N] (peLine : Fin nShots → ZMod N)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sRef : ZMod N × ZMod N → ℂ) (k : ZMod N × ZMod N) : ℂ :=
  ∑ j : Fin nShots, (discreteHasteMask peLine j k : ℂ) * ZMod.dft2D (W j sRef) k

/-- Definitional formula for `stitchedHasteSpectrum`. -/
theorem stitchedHasteSpectrum_def {N nShots : ℕ} [NeZero N] (peLine : Fin nShots → ZMod N)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sRef : ZMod N × ZMod N → ℂ) :
    stitchedHasteSpectrum peLine W sRef =
      fun k ↦ ∑ j : Fin nShots, (discreteHasteMask peLine j k : ℂ) * ZMod.dft2D (W j sRef) k := by
  rfl

@[simp, grind =]
theorem stitchedHasteSpectrum_apply {N nShots : ℕ} [NeZero N] (peLine : Fin nShots → ZMod N)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sRef : ZMod N × ZMod N → ℂ) (k : ZMod N × ZMod N) :
    stitchedHasteSpectrum peLine W sRef k =
      ∑ j : Fin nShots, (discreteHasteMask peLine j k : ℂ) * ZMod.dft2D (W j sRef) k := by rfl

/-- Explicit static image `ZMod.dft2D.symm (stitchedHasteSpectrum peLine W sRef)` whose static
forward projection exactly replicates all non-redundant HASTE measurements. -/
noncomputable def hasteStaticReplicant {N nShots : ℕ} [NeZero N] (peLine : Fin nShots → ZMod N)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sRef : ZMod N × ZMod N → ℂ) : ZMod N × ZMod N → ℂ :=
  ZMod.dft2D.symm (stitchedHasteSpectrum peLine W sRef)

/-- Definitional formula for `hasteStaticReplicant`. -/
theorem hasteStaticReplicant_def {N nShots : ℕ} [NeZero N] (peLine : Fin nShots → ZMod N)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sRef : ZMod N × ZMod N → ℂ) :
    hasteStaticReplicant peLine W sRef = ZMod.dft2D.symm (stitchedHasteSpectrum peLine W sRef) := by
  rfl

/-- Under any injective phase-encoding schedule `peLine` and unit coil sensitivity, the static
forward operator evaluated at `hasteStaticReplicant peLine W sRef` reproduces the exact
motion-corrupted multishot data. -/
theorem discreteForward_id_hasteStaticReplicant {N nShots nCoils : ℕ} [NeZero N]
    {peLine : Fin nShots → ZMod N} (hpe : Function.Injective peLine)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sRef : ZMod N × ZMod N → ℂ) :
    discreteForward (discreteHasteMask peLine) (fun (_ : Fin nCoils) _ ↦ (1 : ℂ))
        (fun _ ↦ LinearMap.id) (hasteStaticReplicant peLine W sRef) =
      discreteForward (discreteHasteMask peLine) (fun (_ : Fin nCoils) _ ↦ (1 : ℂ)) W sRef := by
  ext j c k
  simp only [discreteForward_apply, LinearMap.id_coe, id_eq, one_mul, hasteStaticReplicant_def,
    ZMod.dft2D.apply_symm_apply, stitchedHasteSpectrum_apply, discreteHasteMask_apply]
  split_ifs with hkj
  · simp only [Complex.ofReal_one, one_mul]
    rw [Finset.sum_eq_single j]
    · simp [hkj]
    · intro j' _ hj'
      have hne : k.2 ≠ peLine j' := fun h' ↦ hj' (hpe (h'.symm.trans hkj))
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · simp

/-- **HASTE Zero-Residual Static Replicability Theorem**: for any injective phase-encoding line
schedule `peLine`, unit coil sensitivity, any ground-truth image `sRef`, and any sequence of shot
deformation operators `W`, the static image `hasteStaticReplicant peLine W sRef` achieves
identically zero static data-consistency residual. -/
theorem discreteResidualSq_hasteStaticReplicant {N nShots nCoils : ℕ} [NeZero N]
    {peLine : Fin nShots → ZMod N} (hpe : Function.Injective peLine)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sRef : ZMod N × ZMod N → ℂ) :
    discreteResidualSq
      (discreteForward (discreteHasteMask peLine) (fun (_ : Fin nCoils) _ ↦ (1 : ℂ)) W sRef)
      (discreteHasteMask peLine) (fun (_ : Fin nCoils) _ ↦ (1 : ℂ)) (fun _ ↦ LinearMap.id)
      (hasteStaticReplicant peLine W sRef) = 0 := by
  rw [discreteResidualSq_eq_zero_iff]
  exact discreteForward_id_hasteStaticReplicant hpe W sRef

/-- Under any injective phase-encoding schedule `peLine` and unit coil sensitivity,
`hasteStaticReplicant peLine W sRef` is a global minimizer (`IsStaticMotionReco`) of the
unconstrained static reconstruction problem. -/
theorem isStaticMotionReco_hasteStaticReplicant {N nShots nCoils : ℕ} [NeZero N]
    {peLine : Fin nShots → ZMod N} (hpe : Function.Injective peLine)
    (W : Fin nShots → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sRef : ZMod N × ZMod N → ℂ) :
    IsStaticMotionReco
      (discreteForward (discreteHasteMask peLine) (fun (_ : Fin nCoils) _ ↦ (1 : ℂ)) W sRef)
      (discreteHasteMask peLine) (fun (_ : Fin nCoils) _ ↦ (1 : ℂ))
      (hasteStaticReplicant peLine W sRef) := fun s ↦ by
  rw [discreteResidualSq_hasteStaticReplicant hpe W sRef]
  exact discreteResidualSq_nonneg _ _ _ _ s

/-- Three-shot Half-Fourier HASTE phase-encoding schedule `0, 1, 2` on `ZMod 4`. -/
def hasteSchedule4 (j : Fin 3) : ZMod 4 := (j.val : ZMod 4)

/-- `hasteSchedule4` is injective on `Fin 3`. -/
theorem injective_hasteSchedule4 : Function.Injective hasteSchedule4 := by
  intro j₁ j₂ h
  have hval := congrArg ZMod.val h
  simp only [hasteSchedule4, ZMod.val_natCast,
    Nat.mod_eq_of_lt (lt_trans j₁.isLt (by decide : 3 < 4)),
    Nat.mod_eq_of_lt (lt_trans j₂.isLt (by decide : 3 < 4))] at hval
  exact Fin.ext hval

private lemma stdAddChar_two_four : (ZMod.stdAddChar (2 : ZMod 4) : ℂ) = -1 := by
  rw [show (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) by rfl, ZMod.stdAddChar_coe]
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(2 : ℤ) / ↑(4 : ℕ) = ↑Real.pi * Complex.I by
    push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- Concrete non-degenerate motion-corrupted HASTE witness on `ZMod 4 × ZMod 4`: there exist a
ground-truth image `sRef`, the injective Half-Fourier schedule `hasteSchedule4` (`0, 1, 2`), and a
non-identity rigid translation motion `U` such that `hasteStaticReplicant` achieves zero static
data-consistency residual (`IsStaticMotionReco`) yet differs from `sRef`. -/
theorem exists_hasteStaticReplicant_zero_residual_ne_ref :
    ∃ (sRef : ZMod 4 × ZMod 4 → ℂ) (U : Fin 3 → ZMod 4 × ZMod 4 → ZMod 4 × ZMod 4),
      U ≠ (fun _ ↦ id) ∧
      discreteResidualSq
        (discreteWarpForward (discreteHasteMask hasteSchedule4) (fun (_ : Fin 1) _ ↦ (1 : ℂ))
          U sRef)
        (discreteHasteMask hasteSchedule4) (fun (_ : Fin 1) _ ↦ (1 : ℂ)) (fun _ ↦ LinearMap.id)
        (hasteStaticReplicant hasteSchedule4 (fun j ↦ warpImageLinearMap ℂ (U j)) sRef) = 0 ∧
      IsStaticMotionReco
        (discreteWarpForward (discreteHasteMask hasteSchedule4) (fun (_ : Fin 1) _ ↦ (1 : ℂ))
          U sRef)
        (discreteHasteMask hasteSchedule4) (fun (_ : Fin 1) _ ↦ (1 : ℂ))
        (hasteStaticReplicant hasteSchedule4 (fun j ↦ warpImageLinearMap ℂ (U j)) sRef) ∧
      hasteStaticReplicant hasteSchedule4 (fun j ↦ warpImageLinearMap ℂ (U j)) sRef ≠ sRef := by
  let sRef : ZMod 4 × ZMod 4 → ℂ := fun p ↦ if p = (0, 0) then 1 else 0
  let U : Fin 3 → ZMod 4 × ZMod 4 → ZMod 4 × ZMod 4 :=
    fun j ↦ if j = 1 then fun p ↦ (p.1, p.2 + 2) else id
  refine ⟨sRef, U, ?_, ?_, ?_, ?_⟩
  · intro hU
    have h1 := congrFun (congrFun hU 1) (0, 0)
    simp only [U, ↓reduceIte, id_eq, Prod.mk.injEq, true_and, zero_add] at h1
    exact (by decide : (2 : ZMod 4) ≠ 0) h1
  · rw [discreteWarpForward_def]
    exact discreteResidualSq_hasteStaticReplicant injective_hasteSchedule4 _ sRef
  · rw [discreteWarpForward_def]
    exact isStaticMotionReco_hasteStaticReplicant injective_hasteSchedule4 _ sRef
  · intro heq
    have hk := congrFun (congrArg ZMod.dft2D heq) (0, 1)
    rw [hasteStaticReplicant_def, ZMod.dft2D.apply_symm_apply, stitchedHasteSpectrum_apply,
      Fin.sum_univ_three] at hk
    have hm0 : discreteHasteMask hasteSchedule4 0 ((0 : ZMod 4), (1 : ZMod 4)) = 0 := by
      rw [discreteHasteMask_apply]
      split_ifs with h0
      · exact absurd h0 (by decide)
      · rfl
    have hm1 : discreteHasteMask hasteSchedule4 1 ((0 : ZMod 4), (1 : ZMod 4)) = 1 := by
      rw [discreteHasteMask_apply]
      split_ifs with h1
      · rfl
      · exact absurd rfl h1
    have hm2 : discreteHasteMask hasteSchedule4 2 ((0 : ZMod 4), (1 : ZMod 4)) = 0 := by
      rw [discreteHasteMask_apply]
      split_ifs with h2
      · exact absurd h2 (by decide)
      · rfl
    rw [hm0, hm1, hm2] at hk
    simp only [Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, add_zero,
      zero_add] at hk
    have hlhs : ZMod.dft2D (warpImageLinearMap ℂ (U 1) sRef) (0, 1) = -1 := by
      rw [ZMod.dft2D_apply, Finset.sum_eq_single ((0 : ZMod 4), (2 : ZMod 4))]
      · simp only [warpImageLinearMap_apply, U, ↓reduceIte, sRef,
          show ((0 : ZMod 4), (2 : ZMod 4) + 2) = (0, 0) by decide, mul_zero, neg_zero,
          AddChar.map_zero_eq_one, mul_one, show -((2 : ZMod 4)) = (2 : ZMod 4) by decide,
          smul_eq_mul]
        simpa using stdAddChar_two_four
      · intro p _ hp
        have hp' : (p.1, p.2 + 2) ≠ ((0 : ZMod 4), (0 : ZMod 4)) := by
          intro h; apply hp; ext
          · exact (Prod.mk.inj h).1
          · have h2 := (Prod.mk.inj h).2
            calc p.2 = p.2 + (2 + 2) := by simp [show (2 : ZMod 4) + 2 = 0 by decide]
              _ = (p.2 + 2) + 2 := by abel
              _ = 2 := by rw [h2, zero_add]
        simp [warpImageLinearMap_apply, U, sRef, hp']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs : ZMod.dft2D sRef (0, 1) = 1 := by
      rw [ZMod.dft2D_apply, Finset.sum_eq_single ((0 : ZMod 4), (0 : ZMod 4))]
      · simp [sRef]
      · intro p _ hp; simp [sRef, hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, hrhs] at hk
    norm_num at hk

end HASTESamplingAndDegeneracy

/-! ### 5. Ground-Truth Partial Reconstructions: Non-Commutation and Convergence -/

section PartialReconstructions

/-- Single-shot zero-filled static reconstruction operator $\mathcal{R}^{\mathrm{stat}}$ applying
the inverse two-dimensional discrete Fourier transform `ZMod.dft2D.symm`. -/
noncomputable def partialStaticReco {N : ℕ} [NeZero N]
    (yShot : ZMod N × ZMod N → ℂ) : ZMod N × ZMod N → ℂ :=
  ZMod.dft2D.symm yShot

/-- Definitional formula for `partialStaticReco`. -/
theorem partialStaticReco_def {N : ℕ} [NeZero N] (yShot : ZMod N × ZMod N → ℂ) :
    partialStaticReco yShot = ZMod.dft2D.symm yShot := by rfl

@[simp, grind =]
theorem partialStaticReco_apply {N : ℕ} [NeZero N] (yShot : ZMod N × ZMod N → ℂ)
    (p : ZMod N × ZMod N) : partialStaticReco yShot p = ZMod.dft2D.symm yShot p := by rfl

/-- Single-shot partial static reconstruction mapping ground truth $s^{\mathrm{ref}}$ through shot
operator $W_{\mathrm{shot}}$, coil sensitivity $S_{\mathrm{shot}}$, mask $M_{\mathrm{shot}}$, and
`partialStaticReco`. -/
noncomputable def shotPartialReco {N : ℕ} [NeZero N] (MShot : ZMod N × ZMod N → ℝ)
    (SShot : ZMod N × ZMod N → ℂ)
    (WShot : (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sRef : ZMod N × ZMod N → ℂ) : ZMod N × ZMod N → ℂ :=
  partialStaticReco (fun k ↦ (MShot k : ℂ) * ZMod.dft2D (fun p ↦ SShot p * WShot sRef p) k)

/-- Definitional formula for `shotPartialReco`. -/
theorem shotPartialReco_def {N : ℕ} [NeZero N] (MShot : ZMod N × ZMod N → ℝ)
    (SShot : ZMod N × ZMod N → ℂ)
    (WShot : (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sRef : ZMod N × ZMod N → ℂ) :
    shotPartialReco MShot SShot WShot sRef =
      partialStaticReco
        (fun k ↦ (MShot k : ℂ) * ZMod.dft2D (fun p ↦ SShot p * WShot sRef p) k) := by rfl

@[simp, grind =]
theorem shotPartialReco_apply {N : ℕ} [NeZero N] (MShot : ZMod N × ZMod N → ℝ)
    (SShot : ZMod N × ZMod N → ℂ)
    (WShot : (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sRef : ZMod N × ZMod N → ℂ) (q : ZMod N × ZMod N) :
    shotPartialReco MShot SShot WShot sRef q =
      partialStaticReco
        (fun k ↦ (MShot k : ℂ) * ZMod.dft2D (fun p ↦ SShot p * WShot sRef p) k) q := by rfl

/-- Counterclockwise $90^\circ$ rotation $(x_0, x_1) \mapsto (-x_1, x_0)$ on
`EuclideanSpace ℝ (Fin 2)` as a linear isometry equivalence. -/
noncomputable def rot90LIE : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-x 1, x 0]
  map_add' x y := by
    ext i; fin_cases i
    · simp; ring
    · simp
  map_smul' r x := by ext i; fin_cases i <;> simp [mul_neg]
  invFun x := WithLp.toLp 2 ![x 1, -x 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    dsimp only
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    congr 1; simp; ring

/-- Counterclockwise $90^\circ$ rotation $(x_0, x_1) \mapsto (-x_1, x_0)$ on
`EuclideanSpace ℝ (Fin 2)` as a continuous linear equivalence. -/
noncomputable def rot90CLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  rot90LIE.toContinuousLinearEquiv

/-- Definitional formula for `rot90CLE`. -/
theorem rot90CLE_def : rot90CLE = rot90LIE.toContinuousLinearEquiv := by rfl

@[simp, grind =]
theorem rot90CLE_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : rot90CLE x 0 = -x 1 := by rfl

@[simp, grind =]
theorem rot90CLE_apply_one (x : EuclideanSpace ℝ (Fin 2)) : rot90CLE x 1 = x 0 := by rfl

@[simp]
theorem rot90CLE_symm_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : rot90CLE.symm x 0 = x 1 := by rfl

@[simp]
theorem rot90CLE_symm_apply_one (x : EuclideanSpace ℝ (Fin 2)) : rot90CLE.symm x 1 = -x 0 := by rfl

/-- Fourier change-of-variables law for pullback image warping by any continuous linear
automorphism $A \colon \mathbb{R}^2 \simeq_L \mathbb{R}^2$: warping in image space rescales the
Fourier transform by $|\det A|^{-1}$ and transforms frequencies by $(A^{-1})^*$. -/
theorem fourier_warpImage_continuousLinearEquiv
    (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 2) → ℂ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (warpImage A s) ξ = |A.toLinearEquiv.toLinearMap.det|⁻¹ •
      𝓕 s (ContinuousLinearMap.adjoint
        (A.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ξ) :=
  A.fourier_comp s ξ

private lemma adjoint_rot90CLE_symm :
    ContinuousLinearMap.adjoint
      (rot90CLE.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (rot90CLE : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  ext ξ i
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪x, ContinuousLinearMap.adjoint
        (rot90CLE.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ξ⟫ =
      ⟪x, rot90CLE ξ⟫ := fun x ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      ContinuousLinearEquiv.coe_coe, rot90CLE_symm_apply_zero, rot90CLE_symm_apply_one,
      rot90CLE_apply_zero, rot90CLE_apply_one]
    ring
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (ext_inner_left ℝ hinner)

private lemma abs_det_rot90CLE : |rot90CLE.toLinearEquiv.toLinearMap.det| = 1 := by
  let L : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) := rot90CLE.toLinearEquiv.toLinearMap
  have hL4 : L ^ 4 = 1 := by
    ext x i; change L (L (L (L x))) i = x i; fin_cases i <;> simp [L, rot90CLE_def, rot90LIE]
  have hd4 : |L.det| ^ 4 = 1 := by rw [← abs_pow, ← map_pow, hL4, map_one, abs_one]
  have hnonneg : 0 ≤ |L.det| := abs_nonneg _
  have hfac : (|L.det| - 1) * ((|L.det| + 1) * (|L.det| ^ 2 + 1)) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by positivity))

/-- Fourier rotation law for `rot90CLE` derived via `ContinuousLinearEquiv.fourier_comp`:
warping an image $s$ by `rot90CLE` rotates its two-dimensional Fourier transform by `rot90CLE`. -/
theorem fourier_warpImage_rot90CLE (s : EuclideanSpace ℝ (Fin 2) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (warpImage rot90CLE s) ξ = 𝓕 s (rot90CLE ξ) := by
  rw [fourier_warpImage_continuousLinearEquiv, abs_det_rot90CLE, adjoint_rot90CLE_symm,
    inv_one, one_smul]; rfl

/-- Closed-form two-dimensional Fourier transform of `anisotropicGaussian`:
$\mathcal{F}[s](\xi_0, \xi_1) = 2^{-1/2} \exp(-\pi (\xi_0^2 + \xi_1^2 / 2))$. -/
theorem fourier_anisotropicGaussian (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 anisotropicGaussian ξ =
      (((Real.sqrt 2)⁻¹ * Real.exp (-(Real.pi * (ξ 0 ^ 2 + ξ 1 ^ 2 / 2))) : ℝ) : ℂ) := by
  rw [Real.fourier_eq',
    ← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have hprod :
      (fun v : Fin 2 → ℝ ↦
        Complex.exp (↑(-2 * Real.pi * ⟪WithLp.toLp 2 v, ξ⟫) * Complex.I) •
          anisotropicGaussian (WithLp.toLp 2 v)) =
      fun v : Fin 2 → ℝ ↦
        ∏ i : Fin 2,
          ![fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * ξ 0) * Complex.I) •
              Complex.exp (-↑Real.pi * (1 : ℂ) * (t : ℂ) ^ 2),
            fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * ξ 1) * Complex.I) •
              Complex.exp (-↑Real.pi * (2 : ℂ) * (t : ℂ) ^ 2)] i (v i) := by
    ext v
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      anisotropicGaussian_def, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hprod]
  rw [integral_fintype_prod_volume_eq_prod, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Real.fourier_real_eq_integral_exp_smul]
  have fg0 := congrFun (fourier_gaussian_pi (b := (1 : ℂ)) (by simp)) (ξ 0)
  have fg1 := congrFun (fourier_gaussian_pi (b := (2 : ℂ)) (by simp)) (ξ 1)
  rw [fg0, fg1]
  have hsqrt : ((2 : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have h2 : ((2 : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) = (((2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
      (Complex.ofReal_cpow zero_le_two (1 / 2)).symm
    rw [Real.sqrt_eq_rpow]
    simpa using h2
  rw [Complex.one_cpow, div_one, one_mul, div_one, hsqrt, one_div, ← Complex.ofReal_inv,
    mul_left_comm (Complex.exp _), ← Complex.exp_add]
  have hexp :
      -↑Real.pi * (ξ 0 : ℂ) ^ 2 + -↑Real.pi / 2 * (ξ 1 : ℂ) ^ 2 =
        ((-(Real.pi * (ξ 0 ^ 2 + ξ 1 ^ 2 / 2)) : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_mul]

/-- Continuous frequency-domain non-commutation on `EuclideanSpace ℝ (Fin 2)`: rotating the
centrally masked HASTE spectrum of `anisotropicGaussian` by `rot90CLE` does not equal centrally
masking the spectrum of `warpImage rot90CLE anisotropicGaussian`. -/
theorem hasteMask_fourier_rot90CLE_ne (T : ℝ) :
    (fun ξ ↦ (hasteMask 0 T (rot90CLE ξ) : ℂ) * 𝓕 anisotropicGaussian (rot90CLE ξ)) ≠
      (fun ξ ↦ (hasteMask 0 T ξ : ℂ) * 𝓕 (warpImage rot90CLE anisotropicGaussian) ξ) := by
  intro h
  let ξ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hξ := congrFun h ξ₀
  have hmem : ξ₀ ∈ hasteLineSet 0 T := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · change -Real.pi ≤ 1; linarith [Real.two_le_pi]
    · change (1 : ℝ) ≤ Real.pi; linarith [Real.two_le_pi]
    · simp [ξ₀, Real.pi_nonneg]
    · simp [ξ₀, Real.pi_nonneg]
    · simp [ξ₀, hastePhaseFreq_zero]
  have hnotmem : rot90CLE ξ₀ ∉ hasteLineSet 0 T := by
    intro hm; have h1 := hm.2.2; simp [ξ₀, hastePhaseFreq_zero] at h1
  rw [hasteMask_eq_zero_of_notMem hnotmem, hasteMask_eq_one_of_mem hmem,
    fourier_warpImage_rot90CLE, fourier_anisotropicGaussian] at hξ
  simp only [Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul] at hξ
  have hpos : 0 < (Real.sqrt 2)⁻¹ * Real.exp (-(Real.pi * ((rot90CLE ξ₀ 0) ^ 2 +
      (rot90CLE ξ₀ 1) ^ 2 / 2))) := by positivity
  exact hpos.ne' (Complex.ofReal_eq_zero.mp hξ.symm)

/-- Continuous image-domain non-commutation ($U^{\mathrm{ref}}[\mathcal{R}^{\mathrm{stat}}
(\mathcal{A}(I, s^{\mathrm{ref}}))] \neq \mathcal{R}^{\mathrm{stat}}(\mathcal{A}(U^{\mathrm{ref}},
s^{\mathrm{ref}}))$) on `EuclideanSpace ℝ (Fin 2)`: for every horizontal k-space stripe
`fovRect (-π) π (-δ) δ` of half-width $0 < \delta < \pi$, warping the zero-filled inverse Fourier
reconstruction of `anisotropicGaussian` by `rot90CLE` differs from the zero-filled inverse Fourier
reconstruction of `warpImage rot90CLE anisotropicGaussian`. -/
theorem warpImage_rot90CLE_fourierInv_stripe_ne {δ : ℝ} (hδ₀ : 0 < δ) (hδπ : δ < Real.pi) :
    warpImage rot90CLE
        (𝓕⁻ (fun ξ ↦
          ((fovRect (-Real.pi) Real.pi (-δ) δ).indicator 1 ξ : ℂ) * 𝓕 anisotropicGaussian ξ)) ≠
      𝓕⁻ (fun ξ ↦
        ((fovRect (-Real.pi) Real.pi (-δ) δ).indicator 1 ξ : ℂ) *
          𝓕 (warpImage rot90CLE anisotropicGaussian) ξ) := by
  intro heq
  have h0 := congrFun heq 0
  simp only [warpImage_apply, map_zero, Real.fourierInv_eq, inner_zero_right,
    AddChar.map_zero_eq_one, one_smul] at h0
  simp_rw [fourier_warpImage_rot90CLE, fourier_anisotropicGaussian] at h0
  let R := fovRect (-Real.pi) Real.pi (-δ) δ
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ξ ↦ (Real.sqrt 2)⁻¹ * Real.exp (-(Real.pi * (ξ 0 ^ 2 + ξ 1 ^ 2 / 2)))
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ξ ↦ (Real.sqrt 2)⁻¹ * Real.exp (-(Real.pi * ((rot90CLE ξ 0) ^ 2 + (rot90CLE ξ 1) ^ 2 / 2)))
  have hind₁ : (fun ξ ↦ (R.indicator 1 ξ : ℂ) * (g₁ ξ : ℂ)) =
      fun ξ ↦ ((R.indicator g₁ ξ : ℝ) : ℂ) := by ext ξ; by_cases hξ : ξ ∈ R <;> simp [hξ]
  have hind₂ : (fun ξ ↦ (R.indicator 1 ξ : ℂ) * (g₂ ξ : ℂ)) =
      fun ξ ↦ ((R.indicator g₂ ξ : ℝ) : ℂ) := by ext ξ; by_cases hξ : ξ ∈ R <;> simp [hξ]
  change (∫ ξ, (R.indicator 1 ξ : ℂ) * (g₁ ξ : ℂ)) =
    ∫ ξ, (R.indicator 1 ξ : ℂ) * (g₂ ξ : ℂ) at h0
  rw [hind₁, hind₂, integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at h0
  have hMeasR : MeasurableSet R := (isClosed_fovRect _ _ _ _).measurableSet
  rw [integral_indicator hMeasR, integral_indicator hMeasR] at h0
  let S := fovRect (-δ) δ (-δ) δ
  have hMeasS : MeasurableSet S := (isClosed_fovRect _ _ _ _).measurableSet
  have hSR : S ⊆ R := fun ξ hξ ↦ ⟨⟨by linarith [hξ.1.1], by linarith [hξ.1.2]⟩, hξ.2⟩
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := (contDiff_coord 0).continuous
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := (contDiff_coord 1).continuous
  have hCont₁ : Continuous g₁ := by fun_prop
  have hCont₂ : Continuous g₂ := hCont₁.comp rot90CLE.continuous
  have hCompR : IsCompact R := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_univ_pi fun _ : Fin 2 ↦ isCompact_Icc (a := -Real.pi) (b := Real.pi)).image
        (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous)
      (isClosed_fovRect _ _ _ _) fun x hx ↦ ⟨x.ofLp, fun i _ ↦ ?_, WithLp.toLp_ofLp 2 x⟩
    fin_cases i
    · dsimp only; exact hx.1
    · change -Real.pi ≤ x 1 ∧ x 1 ≤ Real.pi
      exact ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hIntR₁ : IntegrableOn g₁ R := hCont₁.continuousOn.integrableOn_compact hCompR
  have hIntR₂ : IntegrableOn g₂ R := hCont₂.continuousOn.integrableOn_compact hCompR
  have hSplit₁ : ∫ ξ in R, g₁ ξ = (∫ ξ in S, g₁ ξ) + ∫ ξ in R \ S, g₁ ξ := by
    rw [← setIntegral_union disjoint_sdiff_self_right (hMeasR.diff hMeasS)
      (hIntR₁.mono_set hSR) (hIntR₁.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hSR]
  have hSplit₂ : ∫ ξ in R, g₂ ξ = (∫ ξ in S, g₂ ξ) + ∫ ξ in R \ S, g₂ ξ := by
    rw [← setIntegral_union disjoint_sdiff_self_right (hMeasR.diff hMeasS)
      (hIntR₂.mono_set hSR) (hIntR₂.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hSR]
  have hEqS : (∫ ξ in S, g₂ ξ) = ∫ ξ in S, g₁ ξ := by
    have hpre : rot90LIE ⁻¹' S = S := by
      ext ξ; simp only [Set.mem_preimage, S, mem_fovRect_iff, Set.mem_Icc]
      change (-δ ≤ -ξ 1 ∧ -ξ 1 ≤ δ) ∧ (-δ ≤ ξ 0 ∧ ξ 0 ≤ δ) ↔
        (-δ ≤ ξ 0 ∧ ξ 0 ≤ δ) ∧ (-δ ≤ ξ 1 ∧ ξ 1 ≤ δ)
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    calc (∫ ξ in S, g₂ ξ)
        = ∫ ξ in rot90LIE ⁻¹' S, g₁ (rot90LIE ξ) := by rw [hpre]; rfl
      _ = ∫ ξ in S, g₁ ξ :=
          rot90LIE.measurePreserving.setIntegral_preimage_emb
            rot90LIE.toHomeomorph.measurableEmbedding g₁ S
  let Uopen : Set (EuclideanSpace ℝ (Fin 2)) :=
    {ξ | ξ 0 ∈ Set.Ioo δ Real.pi ∧ ξ 1 ∈ Set.Ioo (-δ) δ}
  have hOpenU : IsOpen Uopen := (isOpen_Ioo.preimage hc0).inter (isOpen_Ioo.preimage hc1)
  have hUSub : Uopen ⊆ R \ S := fun ξ ⟨h0u, h1u⟩ ↦
    ⟨⟨⟨by linarith [h0u.1], h0u.2.le⟩, ⟨h1u.1.le, h1u.2.le⟩⟩,
      fun hS ↦ by linarith [hS.1.2, h0u.1]⟩
  have hUNonempty : Uopen.Nonempty :=
    ⟨WithLp.toLp 2 ![(δ + Real.pi) / 2, 0],
      ⟨by change δ < (δ + Real.pi) / 2; linarith,
       by change (δ + Real.pi) / 2 < Real.pi; linarith⟩,
      ⟨neg_lt_zero.mpr hδ₀, hδ₀⟩⟩
  have hle_diff : ∀ ξ ∈ R \ S, g₁ ξ ≤ g₂ ξ := fun ξ ⟨hRξ, hnotS⟩ ↦ by
    have hsq : ξ 1 ^ 2 ≤ ξ 0 ^ 2 := by
      by_contra hlt; push Not at hlt
      exact hnotS ⟨abs_le.mp ((sq_lt_sq.mp hlt).le.trans (abs_le.mpr hRξ.2)), hRξ.2⟩
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    simp only [rot90CLE_apply_zero, rot90CLE_apply_one, neg_sq]; nlinarith [Real.pi_pos]
  have hlt_U : ∀ ξ ∈ Uopen, g₁ ξ < g₂ ξ := fun ξ ⟨h0u, h1u⟩ ↦ by
    have hsq : ξ 1 ^ 2 < ξ 0 ^ 2 :=
      sq_lt_sq.mpr ((abs_lt.mpr h1u).trans (lt_of_lt_of_le h0u.1 (le_abs_self _)))
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
    simp only [rot90CLE_apply_zero, rot90CLE_apply_one, neg_sq]; nlinarith [Real.pi_pos]
  have hIntDiff : IntegrableOn (fun ξ ↦ g₂ ξ - g₁ ξ) (R \ S) :=
    (hIntR₂.sub hIntR₁).mono_set Set.sdiff_subset
  have hNonnegAE : 0 ≤ᵐ[volume.restrict (R \ S)] fun ξ ↦ g₂ ξ - g₁ ξ :=
    (ae_restrict_iff' (hMeasR.diff hMeasS)).mpr
      (Filter.Eventually.of_forall fun ξ hξ ↦ sub_nonneg.mpr (hle_diff ξ hξ))
  have hPosDiff : 0 < ∫ ξ in R \ S, (g₂ ξ - g₁ ξ) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hNonnegAE hIntDiff]
    exact (hOpenU.measure_pos volume hUNonempty).trans_le
      (measure_mono fun ξ hξ ↦ ⟨ne_of_gt (sub_pos.mpr (hlt_U ξ hξ)), hUSub hξ⟩)
  rw [integral_sub (hIntR₂.mono_set Set.sdiff_subset) (hIntR₁.mono_set Set.sdiff_subset),
    sub_pos] at hPosDiff
  linarith [hSplit₁, hSplit₂, hEqS, h0, hPosDiff]

/-- Discrete counterclockwise $90^\circ$ rotation $(m, n) \mapsto (-n, m)$ on
$\mathbb{Z}/N\mathbb{Z} \times \mathbb{Z}/N\mathbb{Z}$. -/
def uRot90 {N : ℕ} (p : ZMod N × ZMod N) : ZMod N × ZMod N := (-p.2, p.1)

/-- Definitional formula for `uRot90`. -/
theorem uRot90_def {N : ℕ} (p : ZMod N × ZMod N) : uRot90 p = (-p.2, p.1) := by rfl

@[simp, grind =]
theorem uRot90_apply {N : ℕ} (p : ZMod N × ZMod N) : uRot90 p = (-p.2, p.1) := by rfl

/-- Discrete non-commutation of deformation and fixed-mask partial reconstruction on
`ZMod 4 × ZMod 4`: for the central horizontal HASTE line mask `discreteHasteMask hasteSchedule4 0`
and `uRot90`, there exists a ground-truth image `sRef` such that
`warpImage uRot90 (shotPartialReco M_0 1 id sRef) ≠
  shotPartialReco M_0 1 (warpImageLinearMap ℂ uRot90) sRef`. -/
theorem exists_warpImage_uRot90_shotPartialReco_ne :
    ∃ sRef : ZMod 4 × ZMod 4 → ℂ,
      warpImage uRot90
          (shotPartialReco (discreteHasteMask hasteSchedule4 0) (fun _ ↦ 1) LinearMap.id sRef) ≠
        shotPartialReco (discreteHasteMask hasteSchedule4 0) (fun _ ↦ 1)
          (warpImageLinearMap ℂ uRot90) sRef := by
  let sRef : ZMod 4 × ZMod 4 → ℂ := fun p ↦ if p = (0, 1) then 1 else 0
  refine ⟨sRef, fun h ↦ ?_⟩
  have h00 := congrFun h (0, 0)
  simp only [warpImage_apply, uRot90_apply, neg_zero, shotPartialReco_apply,
    partialStaticReco_apply, ZMod.dft2D_symm_apply, zero_mul, AddChar.map_zero_eq_one, mul_one,
    one_smul, LinearMap.id_coe, id_eq, one_mul] at h00
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right] at h00
  simp only [discreteHasteMask_apply, hasteSchedule4, Fin.val_zero, Nat.cast_zero,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] at h00
  have hlhs_sum :
      (∑ x : ZMod 4, ∑ y : ZMod 4,
        (if x = 0 then (1 : ℂ) else 0) * ZMod.dft2D (fun p ↦ sRef p) (y, x)) = 4 := by
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, one_mul]
      have hdft : ∀ y : ZMod 4, ZMod.dft2D (fun p ↦ sRef p) (y, 0) = 1 := fun y ↦ by
        rw [ZMod.dft2D_apply, Finset.sum_eq_single ((0 : ZMod 4), (1 : ZMod 4))]
        · simp [sRef]
        · intro p _ hp; simp [sRef, hp]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp [hdft]
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hrhs_sum :
      (∑ x : ZMod 4, ∑ y : ZMod 4,
        (if x = 0 then (1 : ℂ) else 0) *
          ZMod.dft2D (fun p ↦ warpImageLinearMap ℂ uRot90 sRef p) (y, x)) = 0 := by
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, one_mul]
      have hdft : ∀ y : ZMod 4,
          ZMod.dft2D (fun p ↦ warpImageLinearMap ℂ uRot90 sRef p) (y, 0) =
            (ZMod.stdAddChar (-y) : ℂ) := fun y ↦ by
        rw [ZMod.dft2D_apply, Finset.sum_eq_single ((1 : ZMod 4), (0 : ZMod 4))]
        · simp [warpImageLinearMap_apply, uRot90_apply, sRef]
        · intro p _ hp
          have hp' : (-p.2, p.1) ≠ ((0 : ZMod 4), (1 : ZMod 4)) := by
            intro he; apply hp; ext
            · exact (Prod.mk.inj he).2
            · exact neg_eq_zero.mp (Prod.mk.inj he).1
          simp [warpImageLinearMap_apply, uRot90_apply, sRef, hp']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hdft]
      rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
      simp only [Finset.sum_insert (by decide : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4))),
        Finset.sum_insert (by decide : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4))),
        Finset.sum_insert (by decide : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4))),
        Finset.sum_singleton, neg_zero, AddChar.map_zero_eq_one,
        show -(1 : ZMod 4) = 2 + 1 by decide, show -(2 : ZMod 4) = 2 by decide,
        show -(3 : ZMod 4) = 1 by decide, AddChar.map_add_eq_mul, stdAddChar_two_four]
      ring
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hlhs_sum, hrhs_sum] at h00
  norm_num at h00

/-- Convergence of discrete partial reconstructions: as deformed images $W_n[s^{\mathrm{ref}}]$
converge to $W^{\mathrm{ref}}[s^{\mathrm{ref}}]$, the single-shot partial static reconstructions
`shotPartialReco MShot SShot (WSeq n) sRef` converge to `partialStaticReco yShot`. -/
theorem tendsto_shotPartialReco {N : ℕ} [NeZero N] (MShot : ZMod N × ZMod N → ℝ)
    (SShot : ZMod N × ZMod N → ℂ)
    (WSeq : ℕ → (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (WRef : (ZMod N × ZMod N → ℂ) →ₗ[ℂ] (ZMod N × ZMod N → ℂ))
    (sRef : ZMod N × ZMod N → ℂ) {yShot : ZMod N × ZMod N → ℂ}
    (hW : Tendsto (fun n ↦ WSeq n sRef) atTop (𝓝 (WRef sRef)))
    (hyShot : yShot = fun k ↦ (MShot k : ℂ) * ZMod.dft2D (fun p ↦ SShot p * WRef sRef p) k) :
    Tendsto (fun n ↦ shotPartialReco MShot SShot (WSeq n) sRef) atTop
      (𝓝 (partialStaticReco yShot)) := by
  have hContMulS : Continuous (fun x : ZMod N × ZMod N → ℂ ↦ fun p ↦ SShot p * x p) :=
    continuous_pi fun p ↦ continuous_const.mul (continuous_apply p)
  have hContDFT : Continuous (ZMod.dft2D : (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ)) :=
    (ZMod.dft2D (N₁ := N) (N₂ := N) (E := ℂ)).toLinearMap.continuous_of_finiteDimensional
  have hContMulM : Continuous (fun Y : ZMod N × ZMod N → ℂ ↦ fun k ↦ (MShot k : ℂ) * Y k) :=
    continuous_pi fun k ↦ continuous_const.mul (continuous_apply k)
  have hContInv : Continuous (partialStaticReco : (ZMod N × ZMod N → ℂ) → (ZMod N × ZMod N → ℂ)) :=
    (ZMod.dft2D (N₁ := N) (N₂ := N) (E := ℂ)).symm.toLinearMap.continuous_of_finiteDimensional
  have hCont : Continuous (fun x : ZMod N × ZMod N → ℂ ↦
      partialStaticReco (fun k ↦ (MShot k : ℂ) * ZMod.dft2D (fun p ↦ SShot p * x p) k)) :=
    hContInv.comp (hContMulM.comp (hContDFT.comp hContMulS))
  rw [hyShot]
  exact (hCont.tendsto (WRef sRef)).comp hW

/-- Continuous Fourier convergence of `batchelorForward`: if the coil-weighted warped images
$S_c \cdot U_t^{(n)}[s^{\mathrm{ref}}]$ converge in $L^1(\mathbb{R}^2)$ to
$S_c \cdot U_t^{\mathrm{ref}}[s^{\mathrm{ref}}]$, then the continuous k-space measurements
`batchelorForward M S (USeq n) sRef t c ξ` converge to `batchelorForward M S URef sRef t c ξ`. -/
theorem tendsto_batchelorForward_of_eLpNorm_tendsto_zero {nCoils : ℕ}
    (M : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (S : Fin nCoils → EuclideanSpace ℝ (Fin 2) → ℂ)
    (USeq : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (URef : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (sRef : EuclideanSpace ℝ (Fin 2) → ℂ) (t : ℝ) (c : Fin nCoils) (ξ : EuclideanSpace ℝ (Fin 2))
    (hIntRef : Integrable (fun x ↦ S c x * warpImage (URef t) sRef x))
    (hIntSeq : ∀ n, Integrable (fun x ↦ S c x * warpImage (USeq n t) sRef x))
    (hL1 : Tendsto (fun n ↦
      eLpNorm (fun x ↦ S c x * warpImage (USeq n t) sRef x -
        S c x * warpImage (URef t) sRef x) 1 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ batchelorForward M S (USeq n) sRef t c ξ) atTop
      (𝓝 (batchelorForward M S URef sRef t c ξ)) :=
  ((hIntRef.tendstoUniformly_fourier hIntSeq hL1).tendsto_at ξ).const_mul (M t ξ : ℂ)

end PartialReconstructions

end Papers.arxiv_2404_07576
