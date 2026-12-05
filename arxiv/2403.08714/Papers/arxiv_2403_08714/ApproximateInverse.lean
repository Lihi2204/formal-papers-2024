module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gesa Sarnighausen, Anne Wald, Alexander
   Meaney, "Dynamic computerized tomography using inexact models and motion estimation",
   arXiv:2403.08714 (v1), https://arxiv.org/abs/2403.08714v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2403_08714.LandmarkMotion

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Method of the Approximate Inverse and Dynamic Filtered Backprojection

This module formalizes under standard Lean axioms the Hilbert-space method of the approximate
inverse, $L^2$ mollifier families, the two-dimensional planar Gaussian mollifier, the intertwining
simplification principle for reconstruction kernels, the affine dynamic planar Radon backprojection
operator $(R^\Gamma)^*$, shift-invariance intertwining, exact $L^2$/Fubini Radon--backprojection
adjoint duality, and the dynamic filtered backprojection reconstruction formula from
`arXiv:2403.08714v1`.

## Main declarations

- `Papers.arxiv_2403_08714.mollifiedEval`, `Papers.arxiv_2403_08714.mollifiedEvalCLM`,
  `Papers.arxiv_2403_08714.mollifiedEval_lp_eq_integral`,
  `Papers.arxiv_2403_08714.IsMollifierFamily`: Hilbert-space smoothed evaluation
  $f^\gamma(x) = \langle f, \delta^\gamma(\cdot, x) \rangle_X$, specialization to
  `MeasureTheory.Lp ℝ 2`, and $L^2$ mollifier families over $\Omega_1 \subseteq \mathbb{R}^{n_1}$.
- `Papers.arxiv_2403_08714.gaussianMollifier2D`,
  `Papers.arxiv_2403_08714.gaussianMollifierOrigin`,
  `Papers.arxiv_2403_08714.integrable_gaussianMollifier2D`,
  `Papers.arxiv_2403_08714.integral_gaussianMollifier2D`,
  `Papers.arxiv_2403_08714.integral_sq_gaussianMollifier2D`,
  `Papers.arxiv_2403_08714.memLp_gaussianMollifier2D`,
  `Papers.arxiv_2403_08714.planarRadonTransform_gaussianMollifier2D`: planar 2D Gaussian
  mollifier $\delta_G^\gamma(y, x)$, strict positivity, symmetry, shift generation from the origin
  profile, Lebesgue integrability, unit total mass, exact $L^2$-norm squared $(4\pi\gamma^2)^{-1}$,
  square-integrability on $\mathbb{R} \times \mathbb{R}$, and closed-form planar Radon projection.
- `Papers.arxiv_2403_08714.IsReconstructionKernelAt`,
  `Papers.arxiv_2403_08714.mollifiedEval_eq_inner_reconstructionKernel`,
  `Papers.arxiv_2403_08714.existsUnique_isReconstructionKernelAt`,
  `Papers.arxiv_2403_08714.approxInverse`, `Papers.arxiv_2403_08714.approxInverseLinear`,
  `Papers.arxiv_2403_08714.isReconstructionKernelAt_of_intertwining`,
  `Papers.arxiv_2403_08714.isReconstructionKernelAt_of_intertwining_clm`,
  `Papers.arxiv_2403_08714.approxInverse_of_intertwining`: auxiliary problem
  $\mathcal{A}^* \Psi^\gamma(x) = \delta^\gamma(\cdot, x)$, duality evaluation, well-definedness on
  $\mathrm{range}\,\mathcal{A}$, unique solvability for boundedly invertible $\mathcal{A}$,
  approximate inverse operator $\tilde{\mathcal{A}}_\gamma$, and linear/continuous-linear
  intertwining simplification from a reference point $x^*$.
- `Papers.arxiv_2403_08714.affineInvProj`, `Papers.arxiv_2403_08714.linearInvProj`,
  `Papers.arxiv_2403_08714.affineDynamicBackproj`, `Papers.arxiv_2403_08714.planarTranslate`,
  `Papers.arxiv_2403_08714.sinogramShift`,
  `Papers.arxiv_2403_08714.planarTranslate_affineDynamicBackproj`,
  `Papers.arxiv_2403_08714.dynamicPlanarRadon_adjoint_duality`,
  `Papers.arxiv_2403_08714.dynamicPlanarRadon_adjoint_duality_of_bdd`,
  `Papers.arxiv_2403_08714.dynamicPlanarRadon_adjoint_duality_of_hasCompactSupport`,
  `Papers.arxiv_2403_08714.dynamicFBPRec`,
  `Papers.arxiv_2403_08714.dynamicFBPRec_dynamicPlanarRadon_eq_integral`: inverse-motion ray
  projections, dynamic Radon backprojection $(R^\Gamma)^*$, spatial/sinogram shift intertwining
  $T^x (R^\Gamma)^* = (R^\Gamma)^* T^{(0, (C_\theta^{-1} x)^\top \theta)}$, exact Fubini/Jacobian
  adjoint duality, and dynamic filtered backprojection reconstruction.

## Source correspondence

From `SWM_arxiv.tex` (`arXiv:2403.08714v1`, Section 2.3
`\label{ss:dynFBP}`):
- Lines 1704--1747 (`\label{eq:f_gamma}`, Definition of Mollifier) & line 2224:
  `mollifiedEval`, `mollifiedEvalCLM`, `mollifiedEval_lp_eq_integral`,
  `mollifiedEval_restrict_eq_setIntegral`, `IsMollifierFamily`, `isMollifierFamily_def`,
  `isMollifierFamily_iff`, `exists_open_bounded_isMollifierFamily`, `gaussianMollifier2D`,
  `gaussianMollifierOrigin`, `gaussianMollifier2D_pos`, `gaussianMollifier2D_symm`,
  `gaussianMollifier2D_eq_origin_sub`, `integrable_gaussianMollifier2D`,
  `integral_gaussianMollifier2D`, `integral_sq_gaussianMollifier2D`,
  `memLp_gaussianMollifier2D`, `planarRadonTransform_gaussianMollifier2D`.
- Lines 1772--1895 (`\label{eq:auxiliaryProblem}`, Remark 2.10, Definition 2.11):
  `IsReconstructionKernelAt`, `isReconstructionKernelAt_iff_inner`,
  `mollifiedEval_eq_inner_reconstructionKernel`, `inner_reconstructionKernel_eq_of_apply_eq`,
  `adjoint_symm_adjoint_apply`, `mem_range_adjoint_of_equiv`,
  `existsUnique_isReconstructionKernelAt`, `approxInverse`, `approxInverseLinear`,
  `approxInverse_apply_eq_mollifiedEval`, `approxInverse_lp_eq_integral`,
  `isReconstructionKernelAt_of_intertwining`, `isReconstructionKernelAt_of_intertwining_on`,
  `isReconstructionKernelAt_of_intertwining_clm`, `approxInverse_of_intertwining`,
  `approxInverse_of_intertwining_clm`.
- Lines 2213--2235: `affineInvProj`, `linearInvProj`, `affineInvProj_sub`,
  `affineInvProj_planarAffineMap`, `affineDynamicBackproj`, `planarTranslate`, `sinogramShift`,
  `planarTranslate_affineDynamicBackproj`, `dynamicPlanarRadon_slice_duality`,
  `dynamicPlanarRadon_adjoint_duality`, `dynamicPlanarRadon_adjoint_duality_of_bdd`,
  `dynamicPlanarRadon_adjoint_duality_of_hasCompactSupport`, `dynamicFBPRec`,
  `affineDynamicBackproj_sinogramShift_eq_planarTranslate`,
  `dynamicFBPRec_dynamicPlanarRadon_eq_integral`,
  `dynamicFBPRec_dynamicPlanarRadon_eq_integral_of_bdd`,
  `dynamicFBPRec_dynamicPlanarRadon_eq_integral_of_hasCompactSupport`,
  `dynamicFBPRec_dynamicPlanarRadon_gaussian_eq_integral`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_08714

open MeasureTheory InnerProductSpace
open scoped ENNReal Matrix

/-! ### Hilbert-Space Smoothed Evaluation, $L^2$ Mollifier Families, and 2D Gaussian Mollifier -/

section MollifiersAndGaussian

/-- Smoothed evaluation $f^\gamma(x) = \langle f, \delta_x \rangle_X$ of $f \in X$ against an
evaluation-kernel family $\delta_{\mathrm{fam}} : \alpha \to X$. -/
def mollifiedEval {X α : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (f : X)
    (δ_fam : α → X) (x : α) : ℝ := inner ℝ f (δ_fam x)

/-- Function-level unfolding of `mollifiedEval`. -/
lemma mollifiedEval_def {X α : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (f : X)
    (δ_fam : α → X) : mollifiedEval f δ_fam = fun x : α ↦ inner ℝ f (δ_fam x) := rfl

/-- Pointwise evaluation of `mollifiedEval`. -/
@[simp, grind =]
theorem mollifiedEval_apply {X α : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (f : X)
    (δ_fam : α → X) (x : α) : mollifiedEval f δ_fam x = inner ℝ f (δ_fam x) := rfl

/-- Evaluating `mollifiedEval` at `0` yields `0`. -/
@[grind =]
theorem mollifiedEval_zero {X α : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (δ_fam : α → X) (x : α) : mollifiedEval (0 : X) δ_fam x = 0 := inner_zero_left (δ_fam x)

theorem mollifiedEval_add {X α : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f₁ f₂ : X) (δ_fam : α → X) (x : α) :
    mollifiedEval (f₁ + f₂) δ_fam x = mollifiedEval f₁ δ_fam x + mollifiedEval f₂ δ_fam x :=
  inner_add_left f₁ f₂ (δ_fam x)

theorem mollifiedEval_smul {X α : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (c : ℝ) (f : X) (δ_fam : α → X) (x : α) :
    mollifiedEval (c • f) δ_fam x = c * mollifiedEval f δ_fam x := by
  rw [mollifiedEval_apply, inner_smul_left, RCLike.conj_to_real, mollifiedEval_apply]

/-- Negation linearity of `mollifiedEval`. -/
theorem mollifiedEval_neg {X α : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : X) (δ_fam : α → X) (x : α) :
    mollifiedEval (-f) δ_fam x = -mollifiedEval f δ_fam x := inner_neg_left f (δ_fam x)

theorem mollifiedEval_sub {X α : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f₁ f₂ : X) (δ_fam : α → X) (x : α) :
    mollifiedEval (f₁ - f₂) δ_fam x = mollifiedEval f₁ δ_fam x - mollifiedEval f₂ δ_fam x :=
  inner_sub_left f₁ f₂ (δ_fam x)

/-- Cauchy--Schwarz bound $|f^\gamma(x)| \le \|f\|_X \|\delta_x\|_X$ for `mollifiedEval`. -/
theorem abs_mollifiedEval_le {X α : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f : X) (δ_fam : α → X) (x : α) : |mollifiedEval f δ_fam x| ≤ ‖f‖ * ‖δ_fam x‖ :=
  abs_real_inner_le_norm f (δ_fam x)

/-- Continuous $\mathbb{R}$-linear functional $f \mapsto \langle f, \delta_x \rangle_X$ at $x$. -/
noncomputable def mollifiedEvalCLM {X α : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (δ_fam : α → X) (x : α) : X →L[ℝ] ℝ := innerSL ℝ (δ_fam x)

lemma mollifiedEvalCLM_def {X α : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (δ_fam : α → X) (x : α) : mollifiedEvalCLM δ_fam x = innerSL ℝ (δ_fam x) := rfl

@[simp, grind =]
theorem mollifiedEvalCLM_apply {X α : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (δ_fam : α → X) (x : α) (f : X) : mollifiedEvalCLM δ_fam x f = mollifiedEval f δ_fam x := by
  rw [mollifiedEvalCLM_def, innerSL_apply_apply, real_inner_comm, mollifiedEval_apply]

/-- Integral representation of `mollifiedEval` on `MeasureTheory.Lp ℝ 2 μ`:
$f^\gamma(x) = \int f(y)\,\delta_x(y)\,d\mu(y)$. -/
theorem mollifiedEval_lp_eq_integral {β α : Type*} [MeasurableSpace β] (μ : Measure β)
    (f : Lp ℝ 2 μ) (δ_fam : α → Lp ℝ 2 μ) (x : α) :
    mollifiedEval f δ_fam x = ∫ y, f y * δ_fam x y ∂μ := by
  rw [mollifiedEval_apply, L2.inner_def]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

/-- Specialization of `mollifiedEval` on $L^2(\Omega_1, \mu_1|_{\Omega_1})$ to a kernel
$\delta_{\mathrm{ker}}(x, \cdot) \in L^2(\mu_1)$ restricted to $\Omega_1$. -/
theorem mollifiedEval_restrict_eq_setIntegral {β α : Type*} [MeasurableSpace β] (μ₁ : Measure β)
    (Ω₁ : Set β) (f : Lp ℝ 2 (μ₁.restrict Ω₁)) (δ_ker : α → β → ℝ)
    (hδ : ∀ x, MemLp (fun y ↦ δ_ker x y) 2 μ₁) (x : α) :
    mollifiedEval f (fun z ↦ ((hδ z).restrict Ω₁).toLp (fun y ↦ δ_ker z y)) x =
      ∫ y in Ω₁, f y * δ_ker x y ∂μ₁ := by
  rw [mollifiedEval_lp_eq_integral]
  refine integral_congr_ae ((((hδ x).restrict Ω₁).coeFn_toLp).mono fun y hy ↦ ?_)
  dsimp only at hy ⊢; rw [hy]

/-- A kernel family $\delta^\gamma : \mathbb{R}^{n_1} \times \mathbb{R}^{n_1} \to \mathbb{R}$
($\gamma > 0$) is an $L^2$ mollifier family with respect to measure $\mu_1$ on $\mathbb{R}^{n_1}$
and domain $\Omega_1 \subseteq \mathbb{R}^{n_1}$ if each slice $y \mapsto \delta^\gamma(y, x)$ lies
in $L^2(\mu_1)$ with unit integral $\int \delta^\gamma(y, x)\,d\mu_1(y) = 1$, and for every
$f \in L^2(\Omega_1, \mu_1|_{\Omega_1})$ the smoothed family
$x \mapsto \int_{\Omega_1} f(y)\,\delta^\gamma(y, x)\,d\mu_1(y)$ belongs to
$L^2(\Omega_1, \mu_1|_{\Omega_1})$ for $\gamma > 0$ and converges to $f$ as $\gamma \to 0^+$. -/
def IsMollifierFamily {n₁ : ℕ} (μ₁ : Measure (EuclideanSpace ℝ (Fin n₁)))
    (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁)))
    (δ_ker : ℝ → EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) → ℝ) : Prop :=
  (∀ γ > 0, ∀ x, MemLp (fun y ↦ δ_ker γ y x) 2 μ₁) ∧
  (∀ γ > 0, ∀ x, ∫ y, δ_ker γ y x ∂μ₁ = 1) ∧
  ∀ f : Lp ℝ 2 (μ₁.restrict Ω₁),
    ∃ hmem : ∀ γ > 0, MemLp (fun x ↦ ∫ y in Ω₁, f y * δ_ker γ y x ∂μ₁) 2 (μ₁.restrict Ω₁),
      Filter.Tendsto
        (fun γ : ℝ ↦ if hγ : 0 < γ then
          (hmem γ hγ).toLp (fun x ↦ ∫ y in Ω₁, f y * δ_ker γ y x ∂μ₁) else 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds f)

/-- Definitional unfolding of `IsMollifierFamily`. -/
lemma isMollifierFamily_def {n₁ : ℕ} (μ₁ : Measure (EuclideanSpace ℝ (Fin n₁)))
    (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁)))
    (δ_ker : ℝ → EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) → ℝ) :
    IsMollifierFamily μ₁ Ω₁ δ_ker ↔
      (∀ γ > 0, ∀ x, MemLp (fun y ↦ δ_ker γ y x) 2 μ₁) ∧
      (∀ γ > 0, ∀ x, ∫ y, δ_ker γ y x ∂μ₁ = 1) ∧
      ∀ f : Lp ℝ 2 (μ₁.restrict Ω₁),
        ∃ hmem : ∀ γ > 0, MemLp (fun x ↦ ∫ y in Ω₁, f y * δ_ker γ y x ∂μ₁) 2 (μ₁.restrict Ω₁),
          Filter.Tendsto
            (fun γ : ℝ ↦ if hγ : 0 < γ then
              (hmem γ hγ).toLp (fun x ↦ ∫ y in Ω₁, f y * δ_ker γ y x ∂μ₁) else 0)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds f) := Iff.rfl

/-- Logical characterization of `IsMollifierFamily`. -/
@[simp, grind =]
theorem isMollifierFamily_iff {n₁ : ℕ} (μ₁ : Measure (EuclideanSpace ℝ (Fin n₁)))
    (Ω₁ : Set (EuclideanSpace ℝ (Fin n₁)))
    (δ_ker : ℝ → EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) → ℝ) :
    IsMollifierFamily μ₁ Ω₁ δ_ker ↔
      (∀ γ > 0, ∀ x, MemLp (fun y ↦ δ_ker γ y x) 2 μ₁) ∧
      (∀ γ > 0, ∀ x, ∫ y, δ_ker γ y x ∂μ₁ = 1) ∧
      ∀ f : Lp ℝ 2 (μ₁.restrict Ω₁),
        ∃ hmem : ∀ γ > 0, MemLp (fun x ↦ ∫ y in Ω₁, f y * δ_ker γ y x ∂μ₁) 2 (μ₁.restrict Ω₁),
          Filter.Tendsto
            (fun γ : ℝ ↦ if hγ : 0 < γ then
              (hmem γ hγ).toLp (fun x ↦ ∫ y in Ω₁, f y * δ_ker γ y x ∂μ₁) else 0)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds f) := Iff.rfl

theorem IsMollifierFamily.memLp {n₁ : ℕ} {μ₁ : Measure (EuclideanSpace ℝ (Fin n₁))}
    {Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))}
    {δ_ker : ℝ → EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) → ℝ}
    (h : IsMollifierFamily μ₁ Ω₁ δ_ker) {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin n₁)) :
    MemLp (fun y ↦ δ_ker γ y x) 2 μ₁ := h.1 γ hγ x

theorem IsMollifierFamily.integral_eq_one {n₁ : ℕ} {μ₁ : Measure (EuclideanSpace ℝ (Fin n₁))}
    {Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))}
    {δ_ker : ℝ → EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) → ℝ}
    (h : IsMollifierFamily μ₁ Ω₁ δ_ker) {γ : ℝ} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin n₁)) :
    ∫ y, δ_ker γ y x ∂μ₁ = 1 := h.2.1 γ hγ x

theorem IsMollifierFamily.memLp_smoothed {n₁ : ℕ} {μ₁ : Measure (EuclideanSpace ℝ (Fin n₁))}
    {Ω₁ : Set (EuclideanSpace ℝ (Fin n₁))}
    {δ_ker : ℝ → EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) → ℝ}
    (h : IsMollifierFamily μ₁ Ω₁ δ_ker) (f : Lp ℝ 2 (μ₁.restrict Ω₁)) {γ : ℝ} (hγ : 0 < γ) :
    MemLp (fun x ↦ ∫ y in Ω₁, f y * δ_ker γ y x ∂μ₁) 2 (μ₁.restrict Ω₁) := (h.2.2 f).1 γ hγ

/-- Non-vacuity witness on the open unit ball $\Omega_1 = B(0, 1) \subset \mathbb{R}^2$ exhibiting
an open bounded nonempty domain with nontrivial $L^2(\Omega_1, \mu_1|_{\Omega_1})$ and a kernel
satisfying `IsMollifierFamily`. -/
theorem exists_open_bounded_isMollifierFamily :
    ∃ (μ₁ : Measure (EuclideanSpace ℝ (Fin 2))) (Ω₁ : Set (EuclideanSpace ℝ (Fin 2)))
      (δ_ker : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen Ω₁ ∧ Bornology.IsBounded Ω₁ ∧ Ω₁.Nonempty ∧
        Nontrivial (Lp ℝ 2 (μ₁.restrict Ω₁)) ∧ IsMollifierFamily μ₁ Ω₁ δ_ker := by
  let z₀ : EuclideanSpace ℝ (Fin 2) := 0
  let Ω₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball z₀ 1
  let μ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac z₀
  have hz₀ : z₀ ∈ Ω₁ := Metric.mem_ball_self zero_lt_one
  have hrest : μ₁.restrict Ω₁ = μ₁ :=
    Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff Metric.isOpen_ball.measurableSet).mpr hz₀)
  refine ⟨μ₁, Ω₁, fun _ _ _ ↦ 1, Metric.isOpen_ball, Metric.isBounded_ball, ⟨z₀, hz₀⟩, ?_, ?_⟩
  · refine ⟨(memLp_const (0 : ℝ)).toLp _, (memLp_const (1 : ℝ)).toLp _, fun heq ↦ ?_⟩
    have h_ae : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) =ᵐ[μ₁.restrict Ω₁]
        (fun _ ↦ (1 : ℝ)) := by
      have h0 := (memLp_const (μ := μ₁.restrict Ω₁) (p := 2) (0 : ℝ)).coeFn_toLp
      have h1 := (memLp_const (μ := μ₁.restrict Ω₁) (p := 2) (1 : ℝ)).coeFn_toLp
      exact h0.symm.trans (Filter.EventuallyEq.trans (heq ▸ Filter.EventuallyEq.rfl) h1)
    have hint01 : (∫ _ : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ∂μ₁.restrict Ω₁) =
        ∫ _ : EuclideanSpace ℝ (Fin 2), (1 : ℝ) ∂μ₁.restrict Ω₁ := integral_congr_ae h_ae
    rw [hrest] at hint01; simp [μ₁] at hint01
  · refine ⟨fun _ _ _ ↦ memLp_const 1, fun _ _ _ ↦ by simp [μ₁], fun f ↦ ?_⟩
    let fn : EuclideanSpace ℝ (Fin 2) → ℝ := f
    have hint : ∀ (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
        ∫ y in Ω₁, f y * ((fun _ _ _ ↦ (1 : ℝ)) γ y x) ∂μ₁ = fn z₀ := fun _ _ ↦ by
      change ∫ y, fn y * 1 ∂(μ₁.restrict Ω₁) = fn z₀
      rw [hrest]; simp [μ₁]
    have hmem : ∀ (γ : ℝ), 0 < γ → MemLp
        (fun x ↦ ∫ y in Ω₁, f y * ((fun _ _ _ ↦ (1 : ℝ)) γ y x) ∂μ₁)
        2 (μ₁.restrict Ω₁) := by
      intro γ _
      have hfeq : (fun x ↦ ∫ y in Ω₁, f y * ((fun _ _ _ ↦ (1 : ℝ)) γ y x) ∂μ₁) =
          fun _ ↦ fn z₀ := funext fun x ↦ hint γ x
      rw [hfeq]
      exact memLp_const (fn z₀)
    refine ⟨hmem, ?_⟩
    have htoLp : ∀ (γ : ℝ) (hγ : 0 < γ),
        (hmem γ hγ).toLp
          (fun x ↦ ∫ y in Ω₁, f y * ((fun _ _ _ ↦ (1 : ℝ)) γ y x) ∂μ₁) = f := by
      intro γ hγ
      apply Lp.ext_iff.mpr
      refine ((hmem γ hγ).coeFn_toLp).trans ?_
      let S : Set (EuclideanSpace ℝ (Fin 2)) :=
        {x | (∫ y in Ω₁, f y * ((fun _ _ _ ↦ (1 : ℝ)) γ y x) ∂μ₁) = fn x}
      have hsub : {z₀} ⊆ S := by
        intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hint γ z₀
      have hS_ae : S ∈ ae (μ₁.restrict Ω₁) := by
        rw [mem_ae_iff]
        refine measure_mono_null (Set.compl_subset_compl.mpr hsub) ?_
        rw [hrest]; simp [μ₁]
      exact Filter.eventually_of_mem hS_ae fun _ hx ↦ hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    split_ifs; exact (htoLp γ hγ).symm

/-- Concrete planar 2D Gaussian mollifier
$\delta_G^\gamma(y, x) = \frac{1}{2\pi\gamma^2}
\exp\!\left(-\frac{(y_1 - x_1)^2 + (y_2 - x_2)^2}{2\gamma^2}\right)$ on
$(\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})$. -/
noncomputable def gaussianMollifier2D (γ : ℝ) (y x : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi * γ ^ 2)) * Real.exp (-(((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) / (2 * γ ^ 2)))

lemma gaussianMollifier2D_def (γ : ℝ) :
    gaussianMollifier2D γ = fun y x : ℝ × ℝ ↦
      (1 / (2 * Real.pi * γ ^ 2)) *
        Real.exp (-(((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) / (2 * γ ^ 2))) := rfl

@[simp, grind =]
theorem gaussianMollifier2D_apply (γ : ℝ) (y x : ℝ × ℝ) :
    gaussianMollifier2D γ y x =
      (1 / (2 * Real.pi * γ ^ 2)) *
        Real.exp (-(((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) / (2 * γ ^ 2))) := rfl

/-- Origin profile $\delta_G^\gamma(y, 0)$ of the planar 2D Gaussian mollifier. -/
noncomputable def gaussianMollifierOrigin (γ : ℝ) (y : ℝ × ℝ) : ℝ :=
  gaussianMollifier2D γ y (0, 0)

lemma gaussianMollifierOrigin_def (γ : ℝ) :
    gaussianMollifierOrigin γ = fun y : ℝ × ℝ ↦ gaussianMollifier2D γ y (0, 0) := rfl

@[simp, grind =]
theorem gaussianMollifierOrigin_apply (γ : ℝ) (y : ℝ × ℝ) :
    gaussianMollifierOrigin γ y =
      (1 / (2 * Real.pi * γ ^ 2)) * Real.exp (-((y.1 ^ 2 + y.2 ^ 2) / (2 * γ ^ 2))) := by
  simp [gaussianMollifierOrigin_def]

/-- Bridge expressing `gaussianMollifier2D` via the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem gaussianMollifier2D_eq_norm_planarEuclideanEquiv (γ : ℝ) (y x : ℝ × ℝ) :
    gaussianMollifier2D γ y x =
      (1 / (2 * Real.pi * γ ^ 2)) *
        Real.exp (-(‖MeasureTheory.planarEuclideanEquiv (y - x)‖ ^ 2 / (2 * γ ^ 2))) := by
  rw [gaussianMollifier2D_apply, MeasureTheory.norm_planarEuclideanEquiv_pair_sq]; rfl

/-- Bridge expressing `gaussianMollifierOrigin` as a scaled `MeasureTheory.planarGaussian`. -/
theorem gaussianMollifierOrigin_eq_planarGaussian (γ : ℝ) (y : ℝ × ℝ) :
    gaussianMollifierOrigin γ y =
      (1 / (2 * Real.pi * γ ^ 2)) * MeasureTheory.planarGaussian (1 / (2 * γ ^ 2)) y := by
  rw [gaussianMollifierOrigin_apply, MeasureTheory.planarGaussian_apply]; congr 2; ring

/-- Strict positivity $0 < \delta_G^\gamma(y, x)$ of `gaussianMollifier2D` for $\gamma > 0$. -/
theorem gaussianMollifier2D_pos {γ : ℝ} (hγ : 0 < γ) (y x : ℝ × ℝ) :
    0 < gaussianMollifier2D γ y x :=
  mul_pos (div_pos one_pos (by positivity)) (Real.exp_pos _)

/-- Strict positivity $0 < \delta_G^\gamma(y, 0)$ of `gaussianMollifierOrigin` for $\gamma > 0$. -/
theorem gaussianMollifierOrigin_pos {γ : ℝ} (hγ : 0 < γ) (y : ℝ × ℝ) :
    0 < gaussianMollifierOrigin γ y := gaussianMollifier2D_pos hγ y (0, 0)

theorem gaussianMollifier2D_nonneg (γ : ℝ) (y x : ℝ × ℝ) : 0 ≤ gaussianMollifier2D γ y x :=
  mul_nonneg (div_nonneg zero_le_one (by positivity)) (Real.exp_pos _).le

/-- Totalized value of `gaussianMollifier2D` at parameter $\gamma = 0$. -/
theorem gaussianMollifier2D_zero_param (y x : ℝ × ℝ) : gaussianMollifier2D 0 y x = 0 := by
  simp [gaussianMollifier2D_apply]

/-- Exchange symmetry $\delta_G^\gamma(y, x) = \delta_G^\gamma(x, y)$ of `gaussianMollifier2D`. -/
theorem gaussianMollifier2D_symm (γ : ℝ) (y x : ℝ × ℝ) :
    gaussianMollifier2D γ y x = gaussianMollifier2D γ x y := by
  rw [gaussianMollifier2D_apply, gaussianMollifier2D_apply]; congr 3; ring

/-- Shift generation identity $\delta_G^\gamma(y, x) = \delta_G^\gamma(y - x, 0)$. -/
theorem gaussianMollifier2D_eq_origin_sub (γ : ℝ) (y x : ℝ × ℝ) :
    gaussianMollifier2D γ y x = gaussianMollifierOrigin γ (y.1 - x.1, y.2 - x.2) := by simp

/-- Separable one-dimensional Gaussian factorization of `gaussianMollifier2D`. -/
theorem gaussianMollifier2D_eq_mul_exp (γ : ℝ) (y x : ℝ × ℝ) :
    gaussianMollifier2D γ y x =
      (1 / (2 * Real.pi * γ ^ 2)) *
        (Real.exp (-(1 / (2 * γ ^ 2)) * (y.1 - x.1) ^ 2) *
          Real.exp (-(1 / (2 * γ ^ 2)) * (y.2 - x.2) ^ 2)) := by
  rw [gaussianMollifier2D_apply, ← Real.exp_add]; congr 2; ring

theorem continuous_gaussianMollifier2D_left (γ : ℝ) (x : ℝ × ℝ) :
    Continuous (fun y : ℝ × ℝ ↦ gaussianMollifier2D γ y x) := by
  simp only [gaussianMollifier2D_apply]; fun_prop

/-- Lebesgue integrability of $y \mapsto \delta_G^\gamma(y, x)$ on $\mathbb{R} \times \mathbb{R}$
for $\gamma > 0$. -/
theorem integrable_gaussianMollifier2D {γ : ℝ} (hγ : 0 < γ) (x : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ ↦ gaussianMollifier2D γ y x) volume := by
  have ha : 0 < 1 / (2 * γ ^ 2) := by positivity
  have h1 := (integrable_exp_neg_mul_sq ha).comp_sub_right x.1
  have h2 := (integrable_exp_neg_mul_sq ha).comp_sub_right x.2
  have hprod : Integrable
      (fun y : ℝ × ℝ ↦ Real.exp (-(1 / (2 * γ ^ 2)) * (y.1 - x.1) ^ 2) *
        Real.exp (-(1 / (2 * γ ^ 2)) * (y.2 - x.2) ^ 2)) volume := by
    rw [Measure.volume_eq_prod]; exact h1.smul_prod h2
  simp_rw [gaussianMollifier2D_eq_mul_exp]
  exact hprod.const_mul (1 / (2 * Real.pi * γ ^ 2))

/-- Exact unit mass $\int_{\mathbb{R} \times \mathbb{R}} \delta_G^\gamma(y, x)\,dy = 1$ of
`gaussianMollifier2D` for $\gamma > 0$. -/
theorem integral_gaussianMollifier2D {γ : ℝ} (hγ : 0 < γ) (x : ℝ × ℝ) :
    (∫ y : ℝ × ℝ, gaussianMollifier2D γ y x) = 1 := by
  let a : ℝ := 1 / (2 * γ ^ 2)
  have ha : 0 < a := by positivity
  have h1D : ∀ c : ℝ, (∫ t : ℝ, Real.exp (-a * (t - c) ^ 2)) = Real.sqrt (Real.pi / a) := fun c ↦ by
    rw [integral_sub_right_eq_self (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) c, integral_gaussian a]
  simp_rw [gaussianMollifier2D_eq_mul_exp, integral_const_mul]
  rw [Measure.volume_eq_prod,
    integral_prod_mul (fun t : ℝ ↦ Real.exp (-a * (t - x.1) ^ 2))
      (fun t : ℝ ↦ Real.exp (-a * (t - x.2) ^ 2)),
    h1D x.1, h1D x.2, Real.mul_self_sqrt (div_nonneg Real.pi_pos.le ha.le)]
  have hden : 2 * Real.pi * γ ^ 2 ≠ 0 := by positivity
  have ha_eq : Real.pi / a = 2 * Real.pi * γ ^ 2 := by dsimp [a]; field_simp [hγ.ne']
  rw [ha_eq, one_div_mul_cancel hden]

/-- Pointwise squaring identity $(\delta_G^\gamma(y, x))^2 =
(4\pi\gamma^2)^{-1}\,\delta_G^{\gamma / \sqrt{2}}(y, x)$ for $\gamma > 0$. -/
theorem sq_gaussianMollifier2D {γ : ℝ} (hγ : 0 < γ) (y x : ℝ × ℝ) :
    (gaussianMollifier2D γ y x) ^ 2 =
      (1 / (4 * Real.pi * γ ^ 2)) * gaussianMollifier2D (γ / Real.sqrt 2) y x := by
  have hsq2 : (γ / Real.sqrt 2) ^ 2 = γ ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  rw [gaussianMollifier2D_apply, gaussianMollifier2D_apply, hsq2, mul_pow, ← Real.exp_nat_mul]
  have hexp : ((2 : ℕ) : ℝ) * -(((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) / (2 * γ ^ 2)) =
      -(((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) / (2 * (γ ^ 2 / 2))) := by
    push_cast; field_simp [hγ.ne']
  rw [hexp, ← mul_assoc]; congr 1
  field_simp [Real.pi_ne_zero, hγ.ne']; ring

theorem integrable_sq_gaussianMollifier2D {γ : ℝ} (hγ : 0 < γ) (x : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ ↦ (gaussianMollifier2D γ y x) ^ 2) volume := by
  have hγ2 : 0 < γ / Real.sqrt 2 := div_pos hγ (Real.sqrt_pos.mpr zero_lt_two)
  simp_rw [sq_gaussianMollifier2D hγ]
  exact (integrable_gaussianMollifier2D hγ2 x).const_mul (1 / (4 * Real.pi * γ ^ 2))

/-- Exact $L^2$-norm squared $\int_{\mathbb{R} \times \mathbb{R}} (\delta_G^\gamma(y, x))^2\,dy =
\frac{1}{4\pi\gamma^2}$ of `gaussianMollifier2D` for $\gamma > 0$. -/
theorem integral_sq_gaussianMollifier2D {γ : ℝ} (hγ : 0 < γ) (x : ℝ × ℝ) :
    (∫ y : ℝ × ℝ, (gaussianMollifier2D γ y x) ^ 2) = 1 / (4 * Real.pi * γ ^ 2) := by
  have hγ2 : 0 < γ / Real.sqrt 2 := div_pos hγ (Real.sqrt_pos.mpr zero_lt_two)
  simp_rw [sq_gaussianMollifier2D hγ]
  rw [integral_const_mul, integral_gaussianMollifier2D hγ2 x, mul_one]

/-- Square-integrability $y \mapsto \delta_G^\gamma(y, x) \in L^2(\mathbb{R} \times \mathbb{R})$ of
`gaussianMollifier2D` for $\gamma > 0$. -/
theorem memLp_gaussianMollifier2D {γ : ℝ} (hγ : 0 < γ) (x : ℝ × ℝ) :
    MemLp (fun y : ℝ × ℝ ↦ gaussianMollifier2D γ y x) 2 volume :=
  (memLp_two_iff_integrable_sq (continuous_gaussianMollifier2D_left γ x).aestronglyMeasurable).mpr
    (integrable_sq_gaussianMollifier2D hγ x)

/-- Closed-form static planar Radon transform of `gaussianMollifier2D` for $\gamma > 0$. -/
theorem planarRadonTransform_gaussianMollifier2D {γ : ℝ} (hγ : 0 < γ) (x : ℝ × ℝ) (φ s : ℝ) :
    MeasureTheory.planarRadonTransform (fun y ↦ gaussianMollifier2D γ y x) φ s =
      (1 / Real.sqrt (2 * Real.pi * γ ^ 2)) *
        Real.exp (-((s - (x.1 * Real.cos φ + x.2 * Real.sin φ)) ^ 2 / (2 * γ ^ 2))) := by
  have hfun : (fun y : ℝ × ℝ ↦ gaussianMollifier2D γ y x) =
      fun y : ℝ × ℝ ↦ gaussianMollifierOrigin γ (y.1 - x.1, y.2 - x.2) :=
    funext fun y ↦ gaussianMollifier2D_eq_origin_sub γ y x
  rw [hfun, MeasureTheory.planarRadonTransform_translate,
    funext (gaussianMollifierOrigin_eq_planarGaussian γ),
    MeasureTheory.planarRadonTransform_const_mul,
    MeasureTheory.planarRadonTransform_planarGaussian]
  have hpi_eq : Real.pi / (1 / (2 * γ ^ 2)) = 2 * Real.pi * γ ^ 2 := by field_simp [hγ.ne']
  have hpos : 0 < 2 * Real.pi * γ ^ 2 := by positivity
  have hsqrt_ne : Real.sqrt (2 * Real.pi * γ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hcoef : (1 / (2 * Real.pi * γ ^ 2)) * Real.sqrt (2 * Real.pi * γ ^ 2) =
      1 / Real.sqrt (2 * Real.pi * γ ^ 2) := by
    calc
      (1 / (2 * Real.pi * γ ^ 2)) * Real.sqrt (2 * Real.pi * γ ^ 2) =
          (1 / (Real.sqrt (2 * Real.pi * γ ^ 2) * Real.sqrt (2 * Real.pi * γ ^ 2))) *
            Real.sqrt (2 * Real.pi * γ ^ 2) := by rw [Real.mul_self_sqrt hpos.le]
      _ = 1 / Real.sqrt (2 * Real.pi * γ ^ 2) := by field_simp [hsqrt_ne]
  rw [hpi_eq, ← mul_assoc, hcoef]; congr 2; ring

end MollifiersAndGaussian

/-! ### Auxiliary Problem, Approximate Inverse, and Intertwining Simplification -/

section ApproximateInverseOperator

/-- Approximate inverse evaluation $(\tilde{\mathcal{A}}_\gamma g)(x) =
\langle g, \Psi(x) \rangle_Y$ associated with reconstruction kernels $\Psi : \alpha \to Y$. -/
def approxInverse {Y α : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (Ψ : α → Y) (g : Y) (x : α) : ℝ := inner ℝ g (Ψ x)

lemma approxInverse_def {Y α : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (Ψ : α → Y) (g : Y) : approxInverse Ψ g = fun x : α ↦ inner ℝ g (Ψ x) := rfl

@[simp, grind =]
theorem approxInverse_apply {Y α : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (Ψ : α → Y) (g : Y) (x : α) : approxInverse Ψ g x = inner ℝ g (Ψ x) := rfl

/-- Bundled $\mathbb{R}$-linear approximate inverse operator
$\tilde{\mathcal{A}}_\gamma : Y \to_{\ell} (\alpha \to \mathbb{R})$. -/
def approxInverseLinear {Y α : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (Ψ : α → Y) : Y →ₗ[ℝ] (α → ℝ) where
  toFun := approxInverse Ψ
  map_add' g₁ g₂ := funext fun x ↦ inner_add_left g₁ g₂ (Ψ x)
  map_smul' c g := funext fun x ↦ by
    simp only [approxInverse_apply, inner_smul_left, RCLike.conj_to_real, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]

lemma approxInverseLinear_def {Y α : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (Ψ : α → Y) (g : Y) : approxInverseLinear Ψ g = approxInverse Ψ g := rfl

@[simp, grind =]
theorem approxInverseLinear_apply {Y α : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (Ψ : α → Y) (g : Y) (x : α) : approxInverseLinear Ψ g x = approxInverse Ψ g x := rfl

/-- Continuous $\mathbb{R}$-linear pointwise functional $g \mapsto \langle g, \Psi(x) \rangle_Y$. -/
noncomputable def approxInverseAtCLM {Y α : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (Ψ : α → Y) (x : α) : Y →L[ℝ] ℝ := innerSL ℝ (Ψ x)

lemma approxInverseAtCLM_def {Y α : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (Ψ : α → Y) (x : α) : approxInverseAtCLM Ψ x = innerSL ℝ (Ψ x) := rfl

@[simp, grind =]
theorem approxInverseAtCLM_apply {Y α : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (Ψ : α → Y) (x : α) (g : Y) : approxInverseAtCLM Ψ x g = approxInverse Ψ g x := by
  rw [approxInverseAtCLM_def, innerSL_apply_apply, real_inner_comm, approxInverse_apply]

/-- Data-perturbation bound $|(\tilde{\mathcal{A}}_\gamma g_1)(x) -
(\tilde{\mathcal{A}}_\gamma g_2)(x)| \le \|g_1 - g_2\|_Y \|\Psi(x)\|_Y$. -/
theorem abs_approxInverse_sub_le {Y α : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (Ψ : α → Y) (g₁ g₂ : Y) (x : α) :
    |approxInverse Ψ g₁ x - approxInverse Ψ g₂ x| ≤ ‖g₁ - g₂‖ * ‖Ψ x‖ := by
  rw [approxInverse_apply, approxInverse_apply, ← inner_sub_left]
  exact abs_real_inner_le_norm (g₁ - g₂) (Ψ x)

/-- Specialization of `approxInverse` on $Y = L^2(\mu_2)$:
$(\tilde{\mathcal{A}}_\gamma g)(x) = \int g(\omega)\,\Psi(x)(\omega)\,d\mu_2(\omega)$. -/
theorem approxInverse_lp_eq_integral {β α : Type*} [MeasurableSpace β] (μ₂ : Measure β)
    (Ψ : α → Lp ℝ 2 μ₂) (g : Lp ℝ 2 μ₂) (x : α) :
    approxInverse Ψ g x = ∫ ω, g ω * Ψ x ω ∂μ₂ :=
  mollifiedEval_lp_eq_integral μ₂ g Ψ x

end ApproximateInverseOperator

section AuxiliaryProblemAndIntertwining

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Auxiliary-problem predicate $\mathcal{A}^* \psi_x = \delta_x$ characterizing a reconstruction
kernel $\psi_x \in Y$ associated with $\mathcal{A} : X \to_L Y$ and $\delta_x \in X$. -/
def IsReconstructionKernelAt (A : X →L[ℝ] Y) (δ_x : X) (ψ_x : Y) : Prop :=
  A.adjoint ψ_x = δ_x

lemma isReconstructionKernelAt_def (A : X →L[ℝ] Y) (δ_x : X) (ψ_x : Y) :
    IsReconstructionKernelAt A δ_x ψ_x ↔ A.adjoint ψ_x = δ_x := Iff.rfl

@[simp, grind =]
theorem isReconstructionKernelAt_iff (A : X →L[ℝ] Y) (δ_x : X) (ψ_x : Y) :
    IsReconstructionKernelAt A δ_x ψ_x ↔ A.adjoint ψ_x = δ_x := Iff.rfl

/-- Variational characterization: $\mathcal{A}^* \psi_x = \delta_x \iff
\forall f \in X,\ \langle \mathcal{A} f, \psi_x \rangle_Y = \langle f, \delta_x \rangle_X$. -/
theorem isReconstructionKernelAt_iff_inner (A : X →L[ℝ] Y) (δ_x : X) (ψ_x : Y) :
    IsReconstructionKernelAt A δ_x ψ_x ↔ ∀ f : X, inner ℝ (A f) ψ_x = inner ℝ f δ_x := by
  rw [isReconstructionKernelAt_iff]
  refine ⟨fun h f ↦ by rw [← ContinuousLinearMap.adjoint_inner_right, h], fun h ↦ ?_⟩
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, h f]

/-- The zero vector in $Y$ is a reconstruction kernel for the zero mollifier in $X$. -/
theorem isReconstructionKernelAt_zero (A : X →L[ℝ] Y) : IsReconstructionKernelAt A 0 0 :=
  map_zero A.adjoint

theorem IsReconstructionKernelAt.add {A : X →L[ℝ] Y} {δ₁ δ₂ : X} {ψ₁ ψ₂ : Y}
    (h₁ : IsReconstructionKernelAt A δ₁ ψ₁) (h₂ : IsReconstructionKernelAt A δ₂ ψ₂) :
    IsReconstructionKernelAt A (δ₁ + δ₂) (ψ₁ + ψ₂) := by
  rw [isReconstructionKernelAt_iff, map_add, h₁, h₂]

theorem IsReconstructionKernelAt.smul {A : X →L[ℝ] Y} (c : ℝ) {δ_x : X} {ψ_x : Y}
    (h : IsReconstructionKernelAt A δ_x ψ_x) :
    IsReconstructionKernelAt A (c • δ_x) (c • ψ_x) := by
  rw [isReconstructionKernelAt_iff, map_smul, h]

theorem IsReconstructionKernelAt.sub {A : X →L[ℝ] Y} {δ₁ δ₂ : X} {ψ₁ ψ₂ : Y}
    (h₁ : IsReconstructionKernelAt A δ₁ ψ₁) (h₂ : IsReconstructionKernelAt A δ₂ ψ₂) :
    IsReconstructionKernelAt A (δ₁ - δ₂) (ψ₁ - ψ₂) := by
  rw [isReconstructionKernelAt_iff, map_sub, h₁, h₂]

/-- Duality evaluation identity: if $\mathcal{A}^* \psi_x = \delta_x$ and $\mathcal{A} f = g$, then
$\langle f, \delta_x \rangle_X = \langle g, \psi_x \rangle_Y$. -/
theorem inner_eq_inner_of_isReconstructionKernelAt {A : X →L[ℝ] Y} {f δ_x : X} {g ψ_x : Y}
    (hψ : IsReconstructionKernelAt A δ_x ψ_x) (hg : A f = g) :
    inner ℝ f δ_x = inner ℝ g ψ_x := by
  rw [← hg, ← ContinuousLinearMap.adjoint_inner_right, hψ]

/-- Duality evaluation identity for `mollifiedEval`: if $\psi_x$ solves the auxiliary problem for
$\delta_{\mathrm{fam}}(x)$ and $\mathcal{A} f = g$, then
$f^\gamma(x) = \langle g, \psi_x \rangle_Y$. -/
theorem mollifiedEval_eq_inner_reconstructionKernel {α : Type*} {A : X →L[ℝ] Y} {f : X}
    {δ_fam : α → X} {x : α} {g ψ_x : Y}
    (hψ : IsReconstructionKernelAt A (δ_fam x) ψ_x) (hg : A f = g) :
    mollifiedEval f δ_fam x = inner ℝ g ψ_x :=
  inner_eq_inner_of_isReconstructionKernelAt hψ hg

/-- Well-definedness on exact data $g = \mathcal{A} f$: any two solutions $\psi_1, \psi_2$ of
$\mathcal{A}^* \psi = \delta_x$ satisfy $\langle g, \psi_1 \rangle_Y = \langle g, \psi_2 \rangle_Y$.
-/
theorem inner_reconstructionKernel_eq_of_apply_eq {A : X →L[ℝ] Y} {f δ_x : X} {g ψ₁ ψ₂ : Y}
    (h₁ : IsReconstructionKernelAt A δ_x ψ₁) (h₂ : IsReconstructionKernelAt A δ_x ψ₂)
    (hg : A f = g) : inner ℝ g ψ₁ = inner ℝ g ψ₂ := by
  rw [← inner_eq_inner_of_isReconstructionKernelAt h₁ hg,
    inner_eq_inner_of_isReconstructionKernelAt h₂ hg]

/-- Range-membership form of reconstruction-kernel well-definedness on
$\mathrm{range}\,\mathcal{A}$. -/
theorem inner_reconstructionKernel_eq_of_mem_range {A : X →L[ℝ] Y} {δ_x : X} {g ψ₁ ψ₂ : Y}
    (h₁ : IsReconstructionKernelAt A δ_x ψ₁) (h₂ : IsReconstructionKernelAt A δ_x ψ₂)
    (hg : g ∈ Set.range A) : inner ℝ g ψ₁ = inner ℝ g ψ₂ := by
  rcases hg with ⟨f, rfl⟩
  exact inner_reconstructionKernel_eq_of_apply_eq h₁ h₂ rfl

/-- For boundedly invertible $\mathcal{A} : X \simeq_L Y$,
$\mathcal{A}^*((\mathcal{A}^{-1})^* \delta_x) = \delta_x$. -/
@[simp]
theorem adjoint_symm_adjoint_apply (A : X ≃L[ℝ] Y) (δ_x : X) :
    (A.toContinuousLinearMap).adjoint ((A.symm.toContinuousLinearMap).adjoint δ_x) = δ_x := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  simp

/-- Left-inverse identity $(\mathcal{A}^{-1})^*(\mathcal{A}^* \psi) = \psi$ for
$\mathcal{A} : X \simeq_L Y$. -/
@[simp]
theorem symm_adjoint_adjoint_apply (A : X ≃L[ℝ] Y) (ψ : Y) :
    (A.symm.toContinuousLinearMap).adjoint ((A.toContinuousLinearMap).adjoint ψ) = ψ :=
  adjoint_symm_adjoint_apply A.symm ψ

/-- Every $\delta_x \in X$ belongs to $\mathrm{range}\,\mathcal{A}^*$ when
$\mathcal{A} : X \simeq_L Y$ is boundedly invertible. -/
theorem mem_range_adjoint_of_equiv (A : X ≃L[ℝ] Y) (δ_x : X) :
    δ_x ∈ Set.range (A.toContinuousLinearMap).adjoint :=
  ⟨(A.symm.toContinuousLinearMap).adjoint δ_x, adjoint_symm_adjoint_apply A δ_x⟩

/-- Explicit reconstruction kernel $(\mathcal{A}^{-1})^* \delta_x$ solving
$\mathcal{A}^* \psi_x = \delta_x$ for $\mathcal{A} : X \simeq_L Y$. -/
theorem isReconstructionKernelAt_symm_adjoint (A : X ≃L[ℝ] Y) (δ_x : X) :
    IsReconstructionKernelAt A.toContinuousLinearMap δ_x
      ((A.symm.toContinuousLinearMap).adjoint δ_x) :=
  adjoint_symm_adjoint_apply A δ_x

/-- Unique solvability of the auxiliary problem $\mathcal{A}^* \psi_x = \delta_x$ for any bounded
invertible linear operator $\mathcal{A} : X \simeq_L Y$ and any $\delta_x \in X$. -/
theorem existsUnique_isReconstructionKernelAt (A : X ≃L[ℝ] Y) (δ_x : X) :
    ∃! ψ_x : Y, IsReconstructionKernelAt A.toContinuousLinearMap δ_x ψ_x := by
  refine ⟨(A.symm.toContinuousLinearMap).adjoint δ_x,
    isReconstructionKernelAt_symm_adjoint A δ_x, fun ψ hψ ↦ ?_⟩
  dsimp only at hψ
  rw [isReconstructionKernelAt_iff] at hψ
  calc
    ψ = (A.symm.toContinuousLinearMap).adjoint ((A.toContinuousLinearMap).adjoint ψ) :=
      (symm_adjoint_adjoint_apply A ψ).symm
    _ = (A.symm.toContinuousLinearMap).adjoint δ_x := by rw [hψ]

/-- Exact reconstruction of smoothed evaluation at $x$: when $\mathcal{A}^* \Psi(x) =
\delta_{\mathrm{fam}}(x)$, $(\tilde{\mathcal{A}}_\gamma (\mathcal{A} f))(x) = f^\gamma(x)$. -/
theorem approxInverse_apply_eq_mollifiedEval_at {α : Type*} (A : X →L[ℝ] Y) (δ_fam : α → X)
    (Ψ : α → Y) {x : α} (hΨ : IsReconstructionKernelAt A (δ_fam x) (Ψ x)) (f : X) :
    approxInverse Ψ (A f) x = mollifiedEval f δ_fam x :=
  (mollifiedEval_eq_inner_reconstructionKernel hΨ rfl).symm

/-- Global equality $(\tilde{\mathcal{A}}_\gamma (\mathcal{A} f))(x) = f^\gamma(x)$ whenever
$\forall x,\ \mathcal{A}^* \Psi(x) = \delta_{\mathrm{fam}}(x)$. -/
theorem approxInverse_apply_eq_mollifiedEval {α : Type*} (A : X →L[ℝ] Y) (δ_fam : α → X)
    (Ψ : α → Y) (hΨ : ∀ x, IsReconstructionKernelAt A (δ_fam x) (Ψ x)) (f : X) (x : α) :
    approxInverse Ψ (A f) x = mollifiedEval f δ_fam x :=
  approxInverse_apply_eq_mollifiedEval_at A δ_fam Ψ (hΨ x) f

/-- Data-equation form: if $\forall x,\ \mathcal{A}^* \Psi(x) = \delta_{\mathrm{fam}}(x)$ and
$\mathcal{A} f = g$, then $\tilde{\mathcal{A}}_\gamma g = f^\gamma$. -/
theorem approxInverse_eq_mollifiedEval_of_apply_eq {α : Type*} (A : X →L[ℝ] Y) (δ_fam : α → X)
    (Ψ : α → Y) (hΨ : ∀ x, IsReconstructionKernelAt A (δ_fam x) (Ψ x)) {f : X} {g : Y}
    (hg : A f = g) : approxInverse Ψ g = mollifiedEval f δ_fam := by
  subst hg; ext x; exact approxInverse_apply_eq_mollifiedEval A δ_fam Ψ hΨ f x

/-- Linear-operator intertwining simplification principle: if linear operators
$T_1^x : X \to_{\ell} X$ and $T_2^x : Y \to_{\ell} Y$ satisfy
$T_1^x \mathcal{A}^* = \mathcal{A}^* T_2^x$, $\delta_{\mathrm{fam}}(x) = T_1^x
\delta_{\mathrm{fam}}(x^*)$, and $\mathcal{A}^* \psi^* = \delta_{\mathrm{fam}}(x^*)$, then
$\mathcal{A}^*(T_2^x \psi^*) = \delta_{\mathrm{fam}}(x)$. -/
theorem isReconstructionKernelAt_of_intertwining {α : Type*} (A : X →L[ℝ] Y)
    (T₁ : α → X →ₗ[ℝ] X) (T₂ : α → Y →ₗ[ℝ] Y) (δ_fam : α → X) (x_star : α) (ψ_star : Y) (x : α)
    (h_intertwine : T₁ x ∘ₗ A.adjoint.toLinearMap = A.adjoint.toLinearMap ∘ₗ T₂ x)
    (h_gen : δ_fam x = T₁ x (δ_fam x_star))
    (h_star : IsReconstructionKernelAt A (δ_fam x_star) ψ_star) :
    IsReconstructionKernelAt A (δ_fam x) (T₂ x ψ_star) := by
  rw [isReconstructionKernelAt_iff] at h_star ⊢
  calc
    A.adjoint (T₂ x ψ_star) = (A.adjoint.toLinearMap ∘ₗ T₂ x) ψ_star := rfl
    _ = (T₁ x ∘ₗ A.adjoint.toLinearMap) ψ_star := by rw [← h_intertwine]
    _ = T₁ x (A.adjoint ψ_star) := rfl
    _ = T₁ x (δ_fam x_star) := by rw [h_star]
    _ = δ_fam x := h_gen.symm

/-- Domain-localized linear intertwining simplification over $\Omega_1 \subseteq \alpha$: if for
all $x \in \Omega_1$, $T_1^x \mathcal{A}^* = \mathcal{A}^* T_2^x$ and
$\delta_{\mathrm{fam}}(x) = T_1^x \delta_{\mathrm{fam}}(x^*)$, then any reference kernel $\psi^*$
at $x^*$ generates reconstruction kernels $T_2^x \psi^*$ for all $x \in \Omega_1$. -/
theorem isReconstructionKernelAt_of_intertwining_on {α : Type*} (Ω₁ : Set α) (A : X →L[ℝ] Y)
    (T₁ : α → X →ₗ[ℝ] X) (T₂ : α → Y →ₗ[ℝ] Y) (δ_fam : α → X) (x_star : α) (ψ_star : Y)
    (h_intertwine : ∀ x ∈ Ω₁, T₁ x ∘ₗ A.adjoint.toLinearMap = A.adjoint.toLinearMap ∘ₗ T₂ x)
    (h_gen : ∀ x ∈ Ω₁, δ_fam x = T₁ x (δ_fam x_star))
    (h_star : IsReconstructionKernelAt A (δ_fam x_star) ψ_star) :
    ∀ x ∈ Ω₁, IsReconstructionKernelAt A (δ_fam x) (T₂ x ψ_star) :=
  fun x hx ↦ isReconstructionKernelAt_of_intertwining A T₁ T₂ δ_fam x_star ψ_star x
    (h_intertwine x hx) (h_gen x hx) h_star

/-- Equivalence between adjoint intertwining $T_1 \mathcal{A}^* = \mathcal{A}^* T_2$ and forward
intertwining $\mathcal{A} T_1^* = T_2^* \mathcal{A}$ for bounded linear operators. -/
theorem intertwine_adjoint_iff_forward (A : X →L[ℝ] Y) (T₁ : X →L[ℝ] X) (T₂ : Y →L[ℝ] Y) :
    T₁.comp A.adjoint = A.adjoint.comp T₂ ↔ A.comp T₁.adjoint = T₂.adjoint.comp A := by
  constructor <;> intro h
  · simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using
      congrArg ContinuousLinearMap.adjoint h
  · simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using
      congrArg ContinuousLinearMap.adjoint h

/-- Continuous-linear-map intertwining simplification principle for reconstruction kernels. -/
theorem isReconstructionKernelAt_of_intertwining_clm {α : Type*} (A : X →L[ℝ] Y)
    (T₁ : α → X →L[ℝ] X) (T₂ : α → Y →L[ℝ] Y) (δ_fam : α → X) (x_star : α) (ψ_star : Y) (x : α)
    (h_intertwine : (T₁ x).comp A.adjoint = A.adjoint.comp (T₂ x))
    (h_gen : δ_fam x = T₁ x (δ_fam x_star))
    (h_star : IsReconstructionKernelAt A (δ_fam x_star) ψ_star) :
    IsReconstructionKernelAt A (δ_fam x) (T₂ x ψ_star) :=
  isReconstructionKernelAt_of_intertwining A (fun z ↦ (T₁ z).toLinearMap)
    (fun z ↦ (T₂ z).toLinearMap) δ_fam x_star ψ_star x
    (congrArg ContinuousLinearMap.toLinearMap h_intertwine) h_gen h_star

/-- Simplified single-kernel approximate inverse formula for linear intertwining operators:
$\tilde{\mathcal{A}}_\gamma g(x) = \langle g, T_2^x \psi^* \rangle_Y = f^\gamma(x)$ when
$\mathcal{A} f = g$. -/
theorem approxInverse_of_intertwining {α : Type*} (A : X →L[ℝ] Y) (T₁ : α → X →ₗ[ℝ] X)
    (T₂ : α → Y →ₗ[ℝ] Y) (δ_fam : α → X) (x_star : α) (ψ_star : Y) {f : X} {g : Y} (x : α)
    (h_intertwine : T₁ x ∘ₗ A.adjoint.toLinearMap = A.adjoint.toLinearMap ∘ₗ T₂ x)
    (h_gen : δ_fam x = T₁ x (δ_fam x_star))
    (h_star : IsReconstructionKernelAt A (δ_fam x_star) ψ_star) (hg : A f = g) :
    approxInverse (fun z ↦ T₂ z ψ_star) g x = mollifiedEval f δ_fam x :=
  (mollifiedEval_eq_inner_reconstructionKernel
    (isReconstructionKernelAt_of_intertwining A T₁ T₂ δ_fam x_star ψ_star x
      h_intertwine h_gen h_star) hg).symm

/-- Simplified single-kernel approximate inverse formula for continuous-linear intertwining
operators. -/
theorem approxInverse_of_intertwining_clm {α : Type*} (A : X →L[ℝ] Y) (T₁ : α → X →L[ℝ] X)
    (T₂ : α → Y →L[ℝ] Y) (δ_fam : α → X) (x_star : α) (ψ_star : Y) {f : X} {g : Y} (x : α)
    (h_intertwine : (T₁ x).comp A.adjoint = A.adjoint.comp (T₂ x))
    (h_gen : δ_fam x = T₁ x (δ_fam x_star))
    (h_star : IsReconstructionKernelAt A (δ_fam x_star) ψ_star) (hg : A f = g) :
    approxInverse (fun z ↦ T₂ z ψ_star) g x = mollifiedEval f δ_fam x :=
  approxInverse_of_intertwining A (fun z ↦ (T₁ z).toLinearMap) (fun z ↦ (T₂ z).toLinearMap)
    δ_fam x_star ψ_star x (congrArg ContinuousLinearMap.toLinearMap h_intertwine) h_gen h_star hg

/-- Concrete `MeasureTheory.Lp ℝ 2` benchmark verification on $L^2(\mathbb{R} \times \mathbb{R})$
with $\mathcal{A} = c \cdot \mathrm{id}$ ($c \neq 0$) and `gaussianMollifier2D` ($\gamma > 0$). -/
theorem lp_gaussian_approxInverse_scaling {c γ : ℝ} (hc : c ≠ 0) (hγ : 0 < γ)
    (f : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) (x : ℝ × ℝ) :
    let A : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) ≃L[ℝ] Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
    let δ_lp : (ℝ × ℝ) → Lp ℝ 2 (volume : Measure (ℝ × ℝ)) :=
      fun z ↦ (memLp_gaussianMollifier2D hγ z).toLp (fun y ↦ gaussianMollifier2D γ y z)
    let Ψ_lp : (ℝ × ℝ) → Lp ℝ 2 (volume : Measure (ℝ × ℝ)) := fun z ↦ c⁻¹ • δ_lp z
    IsReconstructionKernelAt A.toContinuousLinearMap (δ_lp x) (Ψ_lp x) ∧
      approxInverse Ψ_lp (A f) x = ∫ y : ℝ × ℝ, f y * gaussianMollifier2D γ y x := by
  intro A δ_lp Ψ_lp
  let H := Lp ℝ 2 (volume : Measure (ℝ × ℝ))
  have hA_apply : ∀ u : H, A.toContinuousLinearMap u = c • u := fun _ ↦ rfl
  have hadj : A.toContinuousLinearMap.adjoint = c • ContinuousLinearMap.id ℝ H := by
    symm
    refine (ContinuousLinearMap.eq_adjoint_iff
      (c • ContinuousLinearMap.id ℝ H) A.toContinuousLinearMap).mpr fun u v ↦ ?_
    simp [hA_apply, inner_smul_left, inner_smul_right]
  have hker : IsReconstructionKernelAt A.toContinuousLinearMap (δ_lp x) (Ψ_lp x) := by
    rw [isReconstructionKernelAt_iff, hadj]
    change c • (c⁻¹ • δ_lp x) = δ_lp x
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  refine ⟨hker, ?_⟩
  change approxInverse Ψ_lp (A.toContinuousLinearMap f) x = _
  rw [approxInverse_apply_eq_mollifiedEval_at A.toContinuousLinearMap δ_lp Ψ_lp hker f,
    mollifiedEval_lp_eq_integral]
  refine integral_congr_ae (((memLp_gaussianMollifier2D hγ x).coeFn_toLp).mono fun y hy ↦ ?_)
  dsimp only at hy ⊢; rw [hy]

end AuxiliaryProblemAndIntertwining

/-! ### Dynamic Planar Radon Backprojection, Adjoint Duality, and Shift Intertwining -/

section DynamicBackprojectionAndDuality

/-- Projected ray offset $(\Gamma_\varphi^{-1} y)^\top \theta(\varphi) =
(C^{-1}(y - b))_1 \cos\varphi + (C^{-1}(y - b))_2 \sin\varphi$ of the inverse planar affine motion.
-/
noncomputable def affineInvProj (C : Matrix (Fin 2) (Fin 2) ℝ) (b y : ℝ × ℝ) (φ : ℝ) : ℝ :=
  (planarAffineInv C b y).1 * Real.cos φ + (planarAffineInv C b y).2 * Real.sin φ

lemma affineInvProj_def (C : Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ × ℝ) :
    affineInvProj C b = fun (y : ℝ × ℝ) (φ : ℝ) ↦
      (planarAffineInv C b y).1 * Real.cos φ + (planarAffineInv C b y).2 * Real.sin φ := rfl

@[simp, grind =]
theorem affineInvProj_apply (C : Matrix (Fin 2) (Fin 2) ℝ) (b y : ℝ × ℝ) (φ : ℝ) :
    affineInvProj C b y φ =
      (planarAffineInv C b y).1 * Real.cos φ + (planarAffineInv C b y).2 * Real.sin φ := rfl

/-- Pure-linear projected ray offset $(C^{-1} x)^\top \theta(\varphi) =
(C^{-1} x)_1 \cos\varphi + (C^{-1} x)_2 \sin\varphi$. -/
noncomputable def linearInvProj (C : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) (φ : ℝ) : ℝ :=
  (planarAffineInv C (0, 0) x).1 * Real.cos φ + (planarAffineInv C (0, 0) x).2 * Real.sin φ

lemma linearInvProj_def (C : Matrix (Fin 2) (Fin 2) ℝ) :
    linearInvProj C = fun (x : ℝ × ℝ) (φ : ℝ) ↦
      (planarAffineInv C (0, 0) x).1 * Real.cos φ +
        (planarAffineInv C (0, 0) x).2 * Real.sin φ := rfl

@[simp, grind =]
theorem linearInvProj_apply (C : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) (φ : ℝ) :
    linearInvProj C x φ =
      (planarAffineInv C (0, 0) x).1 * Real.cos φ +
        (planarAffineInv C (0, 0) x).2 * Real.sin φ := rfl

theorem linearInvProj_eq_affineInvProj_zero (C : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) (φ : ℝ) :
    linearInvProj C x φ = affineInvProj C (0, 0) x φ := rfl

/-- At the origin $x = (0, 0)$, `linearInvProj` vanishes identically. -/
@[grind =]
theorem linearInvProj_zero_point (C : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    linearInvProj C (0, 0) φ = 0 := by simp [linearInvProj_apply]

/-- Euclidean inner-product representation of `affineInvProj`. -/
theorem affineInvProj_eq_inner_planarEuclideanEquiv (C : Matrix (Fin 2) (Fin 2) ℝ) (b y : ℝ × ℝ)
    (φ : ℝ) :
    affineInvProj C b y φ =
      inner ℝ (MeasureTheory.planarEuclideanEquiv (planarAffineInv C b y))
        (MeasureTheory.planarEuclideanEquiv (MeasureTheory.planarUnitNormal φ)) := by
  rw [MeasureTheory.inner_planarEuclideanEquiv_pair, MeasureTheory.planarUnitNormal_fst,
    MeasureTheory.planarUnitNormal_snd, affineInvProj_apply]

/-- Shift-difference identity $(\Gamma_\varphi^{-1}(y - x))^\top \theta(\varphi) =
(\Gamma_\varphi^{-1} y)^\top \theta(\varphi) - (C^{-1} x)^\top \theta(\varphi)$. -/
theorem affineInvProj_sub (C : Matrix (Fin 2) (Fin 2) ℝ) (b y x : ℝ × ℝ) (φ : ℝ) :
    affineInvProj C b (y.1 - x.1, y.2 - x.2) φ = affineInvProj C b y φ - linearInvProj C x φ := by
  simp only [affineInvProj_apply, linearInvProj_apply, planarAffineInv_fst, planarAffineInv_snd]
  ring

/-- Bundled-equivalence form of `affineInvProj_sub` when $\det C \neq 0$. -/
theorem affineInvProj_sub_of_det_ne_zero {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.det ≠ 0)
    (b y x : ℝ × ℝ) (φ : ℝ) :
    let hU : IsUnit C.det := isUnit_iff_ne_zero.mpr hC
    ((planarAffineEquiv C hU b).symm (y.1 - x.1, y.2 - x.2)).1 * Real.cos φ +
        ((planarAffineEquiv C hU b).symm (y.1 - x.1, y.2 - x.2)).2 * Real.sin φ =
      affineInvProj C b y φ -
        (((planarLinearEquiv C hU).symm x).1 * Real.cos φ +
          ((planarLinearEquiv C hU).symm x).2 * Real.sin φ) := by
  intro hU
  rw [planarAffineEquiv_symm_apply, planarLinearEquiv_symm_apply, ← affineInvProj_apply,
    ← linearInvProj_apply]
  exact affineInvProj_sub C b y x φ

/-- Forward-inverse cancellation along projected rays when $\det C \neq 0$:
$(\Gamma_\varphi^{-1}(C x + b))^\top \theta(\varphi) = x_1 \cos\varphi + x_2 \sin\varphi$. -/
theorem affineInvProj_planarAffineMap {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.det ≠ 0)
    (b x : ℝ × ℝ) (φ : ℝ) :
    affineInvProj C b (planarAffineMap C b x) φ = x.1 * Real.cos φ + x.2 * Real.sin φ := by
  rw [affineInvProj_apply, planarAffineInv_planarAffineMap hC b x]

/-- Dynamic planar Radon backprojection operator
$(R^\Gamma)^* g(y) = \int_0^{2\pi} |\det C(\varphi)|^{-1}\,
g(\varphi, (\Gamma_\varphi^{-1} y)^\top \theta(\varphi))\,d\varphi$. -/
noncomputable def affineDynamicBackproj (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ)
    (g : ℝ → ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), |(C φ).det|⁻¹ * g φ (affineInvProj (C φ) (b φ) y φ)

lemma affineDynamicBackproj_def (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ)
    (g : ℝ → ℝ → ℝ) :
    affineDynamicBackproj C b g = fun y : ℝ × ℝ ↦
      ∫ φ in (0 : ℝ)..(2 * Real.pi), |(C φ).det|⁻¹ * g φ (affineInvProj (C φ) (b φ) y φ) := rfl

@[simp low, grind =]
theorem affineDynamicBackproj_apply (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ)
    (g : ℝ → ℝ → ℝ) (y : ℝ × ℝ) :
    affineDynamicBackproj C b g y =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), |(C φ).det|⁻¹ * g φ (affineInvProj (C φ) (b φ) y φ) := rfl

@[simp, grind =]
theorem affineDynamicBackproj_zero (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ)
    (y : ℝ × ℝ) : affineDynamicBackproj C b (fun _ _ ↦ 0) y = 0 := by
  simp [affineDynamicBackproj_apply]

theorem affineDynamicBackproj_const_mul (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ)
    (c : ℝ) (g : ℝ → ℝ → ℝ) (y : ℝ × ℝ) :
    affineDynamicBackproj C b (fun φ s ↦ c * g φ s) y = c * affineDynamicBackproj C b g y := by
  simp only [affineDynamicBackproj_apply, ← intervalIntegral.integral_const_mul]
  congr 1 with φ; ring

/-- Spatial shift operator $(T^x f)(y) = f(y_1 - x_1, y_2 - x_2)$ on $\mathbb{R} \times \mathbb{R}$.
-/
def planarTranslate (x : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ := f (y.1 - x.1, y.2 - x.2)

lemma planarTranslate_def (x : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    planarTranslate x f = fun y : ℝ × ℝ ↦ f (y.1 - x.1, y.2 - x.2) := rfl

@[simp, grind =]
theorem planarTranslate_apply (x : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    planarTranslate x f y = f (y.1 - x.1, y.2 - x.2) := rfl

@[simp, grind =]
theorem planarTranslate_zero (f : ℝ × ℝ → ℝ) : planarTranslate (0, 0) f = f := by
  ext ⟨y₁, y₂⟩; simp [planarTranslate_apply]

/-- Bundled $\mathbb{R}$-linear spatial shift operator $T^x$. -/
def planarTranslateLinear (x : ℝ × ℝ) : (ℝ × ℝ → ℝ) →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun := planarTranslate x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem planarTranslateLinear_apply (x : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) :
    planarTranslateLinear x f y = planarTranslate x f y := rfl

/-- Generation of `gaussianMollifier2D` from `gaussianMollifierOrigin` via `planarTranslate`:
$\delta_G^\gamma(\cdot, x) = T^x \delta_G^\gamma(\cdot, 0)$. -/
theorem gaussianMollifier2D_eq_planarTranslate_origin (γ : ℝ) (x : ℝ × ℝ) :
    (fun y : ℝ × ℝ ↦ gaussianMollifier2D γ y x) =
      planarTranslate x (gaussianMollifierOrigin γ) :=
  funext fun y ↦ gaussianMollifier2D_eq_origin_sub γ y x

/-- Sinogram shift operator $(T^{(0, (C_\varphi^{-1} x)^\top \theta(\varphi))} g)(\varphi, s) =
g(\varphi, s - (C_\varphi^{-1} x)^\top \theta(\varphi))$. -/
noncomputable def sinogramShift (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ)
    (g : ℝ → ℝ → ℝ) (φ s : ℝ) : ℝ := g φ (s - linearInvProj (C φ) x φ)

lemma sinogramShift_def (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) (g : ℝ → ℝ → ℝ) :
    sinogramShift C x g = fun φ s : ℝ ↦ g φ (s - linearInvProj (C φ) x φ) := rfl

@[simp, grind =]
theorem sinogramShift_apply (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ)
    (g : ℝ → ℝ → ℝ) (φ s : ℝ) :
    sinogramShift C x g φ s = g φ (s - linearInvProj (C φ) x φ) := rfl

@[simp, grind =]
theorem sinogramShift_zero_point (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (g : ℝ → ℝ → ℝ) :
    sinogramShift C (0, 0) g = g := by ext φ s; simp [sinogramShift_apply]

/-- Bundled $\mathbb{R}$-linear sinogram shift operator $T^{(0, (C_\varphi^{-1} x)^\top \theta)}$.
-/
noncomputable def sinogramShiftLinear (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ) :
    (ℝ → ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ → ℝ) where
  toFun := sinogramShift C x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem sinogramShiftLinear_apply (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ × ℝ)
    (g : ℝ → ℝ → ℝ) (φ s : ℝ) :
    sinogramShiftLinear C x g φ s = sinogramShift C x g φ s := rfl

/-- Exact shift-invariance intertwining identity
$T^x ((R^\Gamma)^* g) = (R^\Gamma)^*(T^{(0, (C_\varphi^{-1} x)^\top \theta(\varphi))} g)$. -/
theorem planarTranslate_affineDynamicBackproj (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (b : ℝ → ℝ × ℝ) (x : ℝ × ℝ) (g : ℝ → ℝ → ℝ) :
    planarTranslate x (affineDynamicBackproj C b g) =
      affineDynamicBackproj C b (sinogramShift C x g) := by
  ext y
  simp only [planarTranslate_apply, affineDynamicBackproj_apply, sinogramShift_apply,
    affineInvProj_sub]

/-- Bundled `planarAffineEquiv` form of shift intertwining when $\forall \varphi,\ \det C(\varphi)
\neq 0$. -/
theorem planarTranslate_affineDynamicBackproj_of_det_ne_zero
    {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hC : ∀ φ, (C φ).det ≠ 0) (b : ℝ → ℝ × ℝ) (x : ℝ × ℝ)
    (g : ℝ → ℝ → ℝ) :
    planarTranslate x (fun y ↦
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          |(C φ).det|⁻¹ *
            g φ (((planarAffineEquiv (C φ) (isUnit_iff_ne_zero.mpr (hC φ)) (b φ)).symm y).1 *
                Real.cos φ +
              ((planarAffineEquiv (C φ) (isUnit_iff_ne_zero.mpr (hC φ)) (b φ)).symm y).2 *
                Real.sin φ)) =
      affineDynamicBackproj C b (sinogramShift C x g) := by
  simp only [planarAffineEquiv_symm_apply]
  exact planarTranslate_affineDynamicBackproj C b x g

private lemma map_toLin_volume_finTwo {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.det ≠ 0) :
    Measure.map (Matrix.toLin' C) (volume : Measure (Fin 2 → ℝ)) =
      ENNReal.ofReal |C.det|⁻¹ • (volume : Measure (Fin 2 → ℝ)) := by
  have hdet : LinearMap.det (Matrix.toLin' C) ≠ 0 := by rwa [LinearMap.det_toLin']
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, LinearMap.det_toLin', abs_inv]

private lemma measurePreserving_add_right_prod (b : ℝ × ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ ↦ z + b) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_right volume b.1).prod (measurePreserving_add_right volume b.2)

/-- Two-dimensional Lebesgue integrability invariance under nonsingular `planarAffineMap C b`
($\det C \neq 0$). -/
theorem integrable_comp_planarAffineMap_iff {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.det ≠ 0)
    (b : ℝ × ℝ) (G : ℝ × ℝ → ℝ) :
    Integrable (fun x : ℝ × ℝ ↦ G (planarAffineMap C b x)) volume ↔ Integrable G volume := by
  let eF : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let mC : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    ((Matrix.toLin' C).equivOfDetNeZero (by rwa [LinearMap.det_toLin'])).toContinuousLinearEquiv
      |>.toHomeomorph.toMeasurableEquiv
  have hmpF : MeasurePreserving eF volume volume := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hcomp : ((fun x : ℝ × ℝ ↦ G (planarAffineMap C b x)) ∘ eF) =
      ((fun z : ℝ × ℝ ↦ G (z + b)) ∘ eF) ∘ mC := by
    ext v
    change G (planarAffineMap C b (v 0, v 1)) =
      G (((Matrix.mulVec C v) 0, (Matrix.mulVec C v) 1) + b)
    congr 1; ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hc_ne_zero : ENNReal.ofReal |C.det|⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr hC))).ne'
  rw [← hmpF.integrable_comp_emb eF.measurableEmbedding, hcomp,
    ← mC.measurableEmbedding.integrable_map_iff]
  change Integrable ((fun z : ℝ × ℝ ↦ G (z + b)) ∘ eF)
      (Measure.map (Matrix.toLin' C) volume) ↔ Integrable G volume
  rw [map_toLin_volume_finTwo hC, integrable_smul_measure hc_ne_zero ENNReal.ofReal_ne_top,
    hmpF.integrable_comp_emb eF.measurableEmbedding]
  exact (measurePreserving_add_right_prod b).integrable_comp_emb
    (Homeomorph.addRight b).measurableEmbedding

/-- Two-dimensional Jacobian change-of-variables formula for `planarAffineMap C b` when
$\det C \neq 0$:
$\int_{\mathbb{R} \times \mathbb{R}} G(C x + b)\,dx =
|\det C|^{-1} \int_{\mathbb{R} \times \mathbb{R}} G(y)\,dy$. -/
theorem integral_comp_planarAffineMap {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.det ≠ 0)
    (b : ℝ × ℝ) (G : ℝ × ℝ → ℝ) :
    (∫ x : ℝ × ℝ, G (planarAffineMap C b x)) = |C.det|⁻¹ * ∫ y : ℝ × ℝ, G y := by
  let eF : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let mC : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    ((Matrix.toLin' C).equivOfDetNeZero (by rwa [LinearMap.det_toLin'])).toContinuousLinearEquiv
      |>.toHomeomorph.toMeasurableEquiv
  have hmpF : MeasurePreserving eF volume volume := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have hcomp : ∀ v : Fin 2 → ℝ,
      G (planarAffineMap C b (eF v)) = ((fun z : ℝ × ℝ ↦ G (z + b)) ∘ eF) (mC v) := by
    intro v
    change G (planarAffineMap C b (v 0, v 1)) =
      G (((Matrix.mulVec C v) 0, (Matrix.mulVec C v) 1) + b)
    congr 1; ext <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [← hmpF.integral_comp' (fun x : ℝ × ℝ ↦ G (planarAffineMap C b x))]
  simp_rw [hcomp]
  rw [← mC.measurableEmbedding.integral_map]
  change (∫ u : Fin 2 → ℝ, G (eF u + b) ∂Measure.map (Matrix.toLin' C) volume) = _
  rw [map_toLin_volume_finTwo hC, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)), smul_eq_mul,
    hmpF.integral_comp' (fun z : ℝ × ℝ ↦ G (z + b))]
  congr 1
  exact (measurePreserving_add_right_prod b).integral_comp
    (Homeomorph.addRight b).measurableEmbedding G

/-- Weighted static planar Radon slice identity on $\mathbb{R} \times \mathbb{R}$. -/
theorem integral_planarRadonTransform_mul (φ : ℝ) {h : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ}
    (hint : Integrable (fun x : ℝ × ℝ ↦ h x * ψ (x.1 * Real.cos φ + x.2 * Real.sin φ)) volume) :
    (∫ s : ℝ, MeasureTheory.planarRadonTransform h φ s * ψ s) =
      ∫ x : ℝ × ℝ, h x * ψ (x.1 * Real.cos φ + x.2 * Real.sin φ) := by
  let J := MeasureTheory.planarEuclideanEquiv
  let ω : EuclideanSpace ℝ (Fin 2) := J (MeasureTheory.planarUnitNormal φ)
  have hω : ‖ω‖ = 1 := MeasureTheory.norm_planarEuclideanEquiv_planarUnitNormal φ
  let HC : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ (h (J.symm v) : ℂ)
  let ΨC : ℝ → ℂ := fun s ↦ (ψ s : ℂ)
  have hinner : ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪v, ω⟫_ℝ = (J.symm v).1 * Real.cos φ + (J.symm v).2 * Real.sin φ := fun v ↦ by
    conv_lhs => rw [(J.apply_symm_apply v).symm]
    rw [MeasureTheory.inner_planarEuclideanEquiv_pair, MeasureTheory.planarUnitNormal_fst,
      MeasureTheory.planarUnitNormal_snd]
  have hint_real : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      h (J.symm v) * ψ ⟪v, ω⟫_ℝ) volume := by
    simp_rw [hinner]
    exact (MeasureTheory.measurePreserving_planarEuclideanEquiv_symm.integrable_comp_emb
      J.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hint
  have hintC : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ HC v * ΨC ⟪v, ω⟫_ℝ) volume :=
    (Complex.ofRealCLM.integrable_comp hint_real).congr (.of_forall fun v ↦ by simp [HC, ΨC])
  have hslice := MeasureTheory.integral_radonTransform_mul ω hω hintC
  have hlhs : (∫ s : ℝ, MeasureTheory.radonTransform HC ω s * ΨC s) =
      ((∫ s : ℝ, MeasureTheory.planarRadonTransform h φ s * ψ s : ℝ) : ℂ) := by
    have hrad : ∀ s : ℝ, MeasureTheory.radonTransform HC ω s * ΨC s =
        ((MeasureTheory.planarRadonTransform h φ s * ψ s : ℝ) : ℂ) := fun s ↦ by
      dsimp only [HC, ΨC]
      rw [MeasureTheory.radonTransform_comp_planarEuclideanEquiv_symm, ← Complex.ofReal_mul]
    simp_rw [hrad]
    exact integral_ofReal
  have hrhs : (∫ v : EuclideanSpace ℝ (Fin 2), HC v * ΨC ⟪v, ω⟫_ℝ) =
      ((∫ x : ℝ × ℝ, h x * ψ (x.1 * Real.cos φ + x.2 * Real.sin φ) : ℝ) : ℂ) := by
    let gR : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun v ↦ h (J.symm v) * ψ ((J.symm v).1 * Real.cos φ + (J.symm v).2 * Real.sin φ)
    have hpt : ∀ v : EuclideanSpace ℝ (Fin 2), HC v * ΨC ⟪v, ω⟫_ℝ = (gR v : ℂ) :=
      fun v ↦ by dsimp only [HC, ΨC, gR]; rw [hinner, ← Complex.ofReal_mul]
    simp_rw [hpt]
    refine (integral_ofReal (𝕜 := ℂ) (f := gR)).trans (congr_arg Complex.ofReal ?_)
    exact MeasureTheory.measurePreserving_planarEuclideanEquiv_symm.integral_comp
      J.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x : ℝ × ℝ ↦ h x * ψ (x.1 * Real.cos φ + x.2 * Real.sin φ))
  exact Complex.ofReal_injective (hlhs.symm.trans (hslice.trans hrhs))

/-- Single-angle dynamic Radon slice duality at angle $\varphi$ when $\det C(\varphi) \neq 0$. -/
theorem dynamicPlanarRadon_slice_duality (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ)
    (φ : ℝ) (hCφ : (C φ).det ≠ 0) {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hint : Integrable
      (fun y : ℝ × ℝ ↦ f y * g φ (affineInvProj (C φ) (b φ) y φ)) volume) :
    (∫ s : ℝ, dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ s * g φ s) =
      ∫ y : ℝ × ℝ, f y * (|(C φ).det|⁻¹ * g φ (affineInvProj (C φ) (b φ) y φ)) := by
  let G : ℝ × ℝ → ℝ := fun y ↦ f y * g φ (affineInvProj (C φ) (b φ) y φ)
  have hcomp_eq : (fun x : ℝ × ℝ ↦
      (f ∘ planarAffineMap (C φ) (b φ)) x * g φ (x.1 * Real.cos φ + x.2 * Real.sin φ)) =
      fun x : ℝ × ℝ ↦ G (planarAffineMap (C φ) (b φ) x) := by
    ext x; simp only [Function.comp_apply, G, affineInvProj_planarAffineMap hCφ (b φ) x φ]
  have hint_pull : Integrable (fun x : ℝ × ℝ ↦
      (f ∘ planarAffineMap (C φ) (b φ)) x * g φ (x.1 * Real.cos φ + x.2 * Real.sin φ)) volume := by
    rw [hcomp_eq]; exact (integrable_comp_planarAffineMap_iff hCφ (b φ) G).mpr hint
  rw [funext (dynamicPlanarRadon_def (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ),
    integral_planarRadonTransform_mul φ hint_pull, hcomp_eq,
    integral_comp_planarAffineMap hCφ (b φ) G, ← integral_const_mul]
  congr 1 with y; dsimp [G]; ring

/-- Exact $L^2$/Fubini adjoint duality between `dynamicPlanarRadon` and `affineDynamicBackproj`
under joint product integrability and $\forall \varphi,\ \det C(\varphi) \neq 0$. -/
theorem dynamicPlanarRadon_adjoint_duality (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ)
    (hC : ∀ φ, (C φ).det ≠ 0) {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hf_prod : Integrable
      (fun p : ℝ × (ℝ × ℝ) ↦
        f p.2 * (|(C p.1).det|⁻¹ * g p.1 (affineInvProj (C p.1) (b p.1) p.2 p.1)))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod volume)) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ s : ℝ, dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ s * g φ s) =
      ∫ y : ℝ × ℝ, f y * affineDynamicBackproj C b g y := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  let F : ℝ × (ℝ × ℝ) → ℝ :=
    fun p ↦ f p.2 * (|(C p.1).det|⁻¹ * g p.1 (affineInvProj (C p.1) (b p.1) p.2 p.1))
  have hslice_ae : ∀ᵐ φ : ℝ ∂ν,
      (∫ s : ℝ, dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ s * g φ s) =
        ∫ y : ℝ × ℝ, F (φ, y) := by
    refine hf_prod.prod_right_ae.mono fun φ hφ_int ↦ ?_
    have hdet_pos : |(C φ).det| ≠ 0 := abs_ne_zero.mpr (hC φ)
    have hφ_unscaled : Integrable
        (fun y : ℝ × ℝ ↦ f y * g φ (affineInvProj (C φ) (b φ) y φ)) volume := by
      refine (hφ_int.const_mul |(C φ).det|).congr (.of_forall fun y ↦ ?_)
      dsimp [F]
      calc
        |(C φ).det| * (f y * (|(C φ).det|⁻¹ * g φ (affineInvProj (C φ) (b φ) y φ))) =
            (|(C φ).det| * |(C φ).det|⁻¹) * (f y * g φ (affineInvProj (C φ) (b φ) y φ)) := by ring
        _ = f y * g φ (affineInvProj (C φ) (b φ) y φ) := by rw [mul_inv_cancel₀ hdet_pos, one_mul]
    exact dynamicPlanarRadon_slice_duality C b φ (hC φ) hφ_unscaled
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change (∫ φ, (∫ s : ℝ, dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ s * g φ s)
      ∂ν) = ∫ y : ℝ × ℝ, f y * affineDynamicBackproj C b g y
  rw [integral_congr_ae hslice_ae, ← integral_prod F hf_prod, integral_prod_symm F hf_prod]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp [F, ν]
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_const_mul (f y)]

private lemma continuous_inv_abs_det {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hC_cont : Continuous C)
    (hC : ∀ φ, (C φ).det ≠ 0) : Continuous (fun φ : ℝ ↦ |(C φ).det|⁻¹) :=
  (continuous_abs.comp hC_cont.matrix_det).inv₀ fun φ ↦ abs_ne_zero.mpr (hC φ)

private lemma continuous_affineInvProj_uncurry {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {b : ℝ → ℝ × ℝ} (hC_cont : Continuous C) (hb_cont : Continuous b)
    (hC : ∀ φ, (C φ).det ≠ 0) :
    Continuous (fun p : ℝ × (ℝ × ℝ) ↦ affineInvProj (C p.1) (b p.1) p.2 p.1) := by
  have hc00 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ (C p.1) 0 0) :=
    (continuous_apply_apply 0 0).comp (hC_cont.comp continuous_fst)
  have hc01 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ (C p.1) 0 1) :=
    (continuous_apply_apply 0 1).comp (hC_cont.comp continuous_fst)
  have hc10 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ (C p.1) 1 0) :=
    (continuous_apply_apply 1 0).comp (hC_cont.comp continuous_fst)
  have hc11 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ (C p.1) 1 1) :=
    (continuous_apply_apply 1 1).comp (hC_cont.comp continuous_fst)
  have hdet : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ (C p.1).det) :=
    (hC_cont.comp continuous_fst).matrix_det
  have hdy1 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1 - (b p.1).1) :=
    (continuous_fst.comp continuous_snd).sub (continuous_fst.comp (hb_cont.comp continuous_fst))
  have hdy2 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2 - (b p.1).2) :=
    (continuous_snd.comp continuous_snd).sub (continuous_snd.comp (hb_cont.comp continuous_fst))
  have h1 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦
      ((C p.1) 1 1 * (p.2.1 - (b p.1).1) - (C p.1) 0 1 * (p.2.2 - (b p.1).2)) / (C p.1).det) :=
    ((hc11.mul hdy1).sub (hc01.mul hdy2)).div hdet fun p ↦ hC p.1
  have h2 : Continuous (fun p : ℝ × (ℝ × ℝ) ↦
      (-(C p.1) 1 0 * (p.2.1 - (b p.1).1) + (C p.1) 0 0 * (p.2.2 - (b p.1).2)) / (C p.1).det) :=
    ((hc10.neg.mul hdy1).add (hc00.mul hdy2)).div hdet fun p ↦ hC p.1
  have htot : Continuous (fun p : ℝ × (ℝ × ℝ) ↦
      (((C p.1) 1 1 * (p.2.1 - (b p.1).1) - (C p.1) 0 1 * (p.2.2 - (b p.1).2)) / (C p.1).det) *
          Real.cos p.1 +
        ((-(C p.1) 1 0 * (p.2.1 - (b p.1).1) + (C p.1) 0 0 * (p.2.2 - (b p.1).2)) / (C p.1).det) *
          Real.sin p.1) :=
    (h1.mul (Real.continuous_cos.comp continuous_fst)).add
      (h2.mul (Real.continuous_sin.comp continuous_fst))
  refine htot.congr fun p ↦ ?_
  rw [affineInvProj_apply, planarAffineInv_eq_cramer]

private lemma continuous_linearInvProj {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hC_cont : Continuous C) (hC : ∀ φ, (C φ).det ≠ 0) (x : ℝ × ℝ) :
    Continuous (fun φ : ℝ ↦ linearInvProj (C φ) x φ) := by
  have hc0 : Continuous (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) := continuous_const
  have hcomp := (continuous_affineInvProj_uncurry hC_cont hc0 hC).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ x))
  exact hcomp.congr fun φ ↦ (linearInvProj_eq_affineInvProj_zero (C φ) x φ).symm

private lemma integrable_joint_of_integrable_and_bdd {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {b : ℝ → ℝ × ℝ} (hC_cont : Continuous C) (hb_cont : Continuous b)
    (hC : ∀ φ, (C φ).det ≠ 0) {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g)) {M : ℝ}
    (hg_bdd : ∀ φ s, |g φ s| ≤ M) :
    Integrable
      (fun p : ℝ × (ℝ × ℝ) ↦
        f p.2 * (|(C p.1).det|⁻¹ * g p.1 (affineInvProj (C p.1) (b p.1) p.2 p.1)))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod volume) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun φ : ℝ ↦ |(C φ).det|⁻¹) (continuous_inv_abs_det hC_cont hC).continuousOn
  have hK_nn : 0 ≤ K :=
    (norm_nonneg _).trans (hK 0 ⟨le_rfl, Real.two_pi_pos.le⟩)
  have hf_prod : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ f p.2) (ν.prod volume) := by
    simpa only [one_smul] using (integrable_const (1 : ℝ) (μ := ν)).smul_prod hf
  have hmeas_fac : Measurable
      (fun p : ℝ × (ℝ × ℝ) ↦
        |(C p.1).det|⁻¹ * g p.1 (affineInvProj (C p.1) (b p.1) p.2 p.1)) :=
    ((continuous_inv_abs_det hC_cont hC).measurable.comp measurable_fst).mul
      (hg_meas.comp (measurable_fst.prodMk
        (continuous_affineInvProj_uncurry hC_cont hb_cont hC).measurable))
  let B : ℝ × (ℝ × ℝ) → ℝ := fun p ↦
    (Set.Ioc (0 : ℝ) (2 * Real.pi)).indicator
      (fun φ ↦ |(C φ).det|⁻¹ * g φ (affineInvProj (C φ) (b φ) p.2 φ)) p.1
  have hB_meas : Measurable B := by
    have h_ind : B = fun p ↦
        ((Set.Ioc (0 : ℝ) (2 * Real.pi)).indicator (fun _ : ℝ ↦ (1 : ℝ)) p.1) *
          (|(C p.1).det|⁻¹ * g p.1 (affineInvProj (C p.1) (b p.1) p.2 p.1)) := by
      ext p; by_cases hp : p.1 ∈ Set.Ioc 0 (2 * Real.pi) <;> simp [B, hp]
    rw [h_ind]
    exact ((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).mul hmeas_fac
  have hB_bdd : ∀ p : ℝ × (ℝ × ℝ), ‖B p‖ ≤ K * max M 0 := fun p ↦ by
    by_cases hp : p.1 ∈ Set.Ioc 0 (2 * Real.pi)
    · simp only [B, Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
      have h1 : |(|(C p.1).det|⁻¹)| ≤ K :=
        by simpa [Real.norm_eq_abs] using hK p.1 ⟨hp.1.le, hp.2⟩
      exact mul_le_mul h1 ((hg_bdd p.1 _).trans (le_max_left M 0)) (abs_nonneg _) hK_nn
    · simp only [B, Set.indicator_of_notMem hp, norm_zero]
      exact mul_nonneg hK_nn (le_max_right M 0)
  refine (hf_prod.mul_bdd hB_meas.aestronglyMeasurable (.of_forall hB_bdd)).congr ?_
  have h_prod_ae : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂(ν.prod volume), p.1 ∈ Set.Ioc 0 (2 * Real.pi) :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h_prod_ae] with p hp
  simp [B, Set.indicator_of_mem hp]

/-- Exact $L^2$/Fubini adjoint duality for $f \in L^1(\mathbb{R} \times \mathbb{R})$, continuous
nonsingular affine motion $(C, b)$, and bounded jointly measurable sinogram $g$. -/
theorem dynamicPlanarRadon_adjoint_duality_of_bdd {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {b : ℝ → ℝ × ℝ} (hC_cont : Continuous C) (hb_cont : Continuous b)
    (hC : ∀ φ, (C φ).det ≠ 0) {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g)) {M : ℝ}
    (hg_bdd : ∀ φ s, |g φ s| ≤ M) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ s : ℝ, dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ s * g φ s) =
      ∫ y : ℝ × ℝ, f y * affineDynamicBackproj C b g y :=
  dynamicPlanarRadon_adjoint_duality C b hC
    (integrable_joint_of_integrable_and_bdd hC_cont hb_cont hC hf hg_meas hg_bdd)

private lemma integrable_joint_of_hasCompactSupport {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {b : ℝ → ℝ × ℝ} (hC_cont : Continuous C) (hb_cont : Continuous b)
    (hC : ∀ φ, (C φ).det ≠ 0) {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) {g : ℝ → ℝ → ℝ}
    (hg_cont : Continuous (Function.uncurry g)) :
    Integrable
      (fun p : ℝ × (ℝ × ℝ) ↦
        f p.2 * (|(C p.1).det|⁻¹ * g p.1 (affineInvProj (C p.1) (b p.1) p.2 p.1)))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod volume) := by
  let μP : Measure (ℝ × (ℝ × ℝ)) := (volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))
  let H : ℝ × (ℝ × ℝ) → ℝ :=
    fun p ↦ f p.2 * (|(C p.1).det|⁻¹ * g p.1 (affineInvProj (C p.1) (b p.1) p.2 p.1))
  have harg : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, affineInvProj (C p.1) (b p.1) p.2 p.1)) :=
    continuous_fst.prodMk (continuous_affineInvProj_uncurry hC_cont hb_cont hC)
  have hH_cont : Continuous H :=
    (hf_cont.comp continuous_snd).mul
      (((continuous_inv_abs_det hC_cont hC).comp continuous_fst).mul (hg_cont.comp harg))
  let K : Set (ℝ × (ℝ × ℝ)) := Set.Icc 0 (2 * Real.pi) ×ˢ tsupport f
  have hK_comp : IsCompact K := isCompact_Icc.prod hf_supp.isCompact
  let Hind : ℝ × (ℝ × ℝ) → ℝ := K.indicator H
  have hHind_int_vol : Integrable Hind μP :=
    (integrable_indicator_iff (hK_comp.isClosed.measurableSet)).mpr
      (hH_cont.continuousOn.integrableOn_compact hK_comp)
  have hle : ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod volume) ≤ μP :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  refine (hHind_int_vol.mono_measure hle).congr ?_
  have h_prod_ae : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod volume),
      p.1 ∈ Set.Ioc 0 (2 * Real.pi) :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h_prod_ae] with p hp
  by_cases hy : p.2 ∈ tsupport f
  · exact Set.indicator_of_mem (⟨⟨hp.1.le, hp.2⟩, hy⟩ : p ∈ K) H
  · have hfy : f p.2 = 0 := image_eq_zero_of_notMem_tsupport hy
    have hpK : p ∉ K := fun hmem ↦ hy hmem.2
    simp [Hind, H, Set.indicator_of_notMem hpK, hfy]

/-- Exact $L^2$/Fubini adjoint duality for compactly supported continuous $f$, continuous
nonsingular affine motion $(C, b)$, and jointly continuous sinogram $g$. -/
theorem dynamicPlanarRadon_adjoint_duality_of_hasCompactSupport
    {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ → ℝ × ℝ} (hC_cont : Continuous C)
    (hb_cont : Continuous b) (hC : ∀ φ, (C φ).det ≠ 0) {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) {g : ℝ → ℝ → ℝ}
    (hg_cont : Continuous (Function.uncurry g)) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ s : ℝ, dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f φ s * g φ s) =
      ∫ y : ℝ × ℝ, f y * affineDynamicBackproj C b g y :=
  dynamicPlanarRadon_adjoint_duality C b hC
    (integrable_joint_of_hasCompactSupport hC_cont hb_cont hC hf_cont hf_supp hg_cont)

/-- Dynamic filtered backprojection reconstruction operator
$f^\gamma(x) = \int_0^{2\pi} \int_{\mathbb{R}} g(\varphi, s)\,
\Psi_0(\varphi, s - (C_\varphi^{-1} x)^\top \theta(\varphi))\,ds\,d\varphi$. -/
noncomputable def dynamicFBPRec (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Ψ₀ : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s : ℝ, g φ s * Ψ₀ φ (s - linearInvProj (C φ) x φ)

lemma dynamicFBPRec_def (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Ψ₀ : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ) :
    dynamicFBPRec C Ψ₀ g = fun x : ℝ × ℝ ↦
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s : ℝ, g φ s * Ψ₀ φ (s - linearInvProj (C φ) x φ) := rfl

@[simp low, grind =]
theorem dynamicFBPRec_apply (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Ψ₀ : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (x : ℝ × ℝ) :
    dynamicFBPRec C Ψ₀ g x =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s : ℝ, g φ s * Ψ₀ φ (s - linearInvProj (C φ) x φ) := rfl

theorem dynamicFBPRec_eq_sinogramShift (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Ψ₀ : ℝ → ℝ → ℝ)
    (g : ℝ → ℝ → ℝ) (x : ℝ × ℝ) :
    dynamicFBPRec C Ψ₀ g x =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s : ℝ, g φ s * sinogramShift C x Ψ₀ φ s := rfl

@[simp, grind =]
theorem dynamicFBPRec_zero_data (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Ψ₀ : ℝ → ℝ → ℝ) (x : ℝ × ℝ) :
    dynamicFBPRec C Ψ₀ (fun _ _ ↦ 0) x = 0 := by simp [dynamicFBPRec_apply]

theorem dynamicFBPRec_const_mul (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Ψ₀ : ℝ → ℝ → ℝ)
    (c : ℝ) (g : ℝ → ℝ → ℝ) (x : ℝ × ℝ) :
    dynamicFBPRec C Ψ₀ (fun φ s ↦ c * g φ s) x = c * dynamicFBPRec C Ψ₀ g x := by
  simp only [dynamicFBPRec_apply, mul_assoc, integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Shift-generated reconstruction kernel identity: if $(R^\Gamma)^* \Psi_0 = \delta_0$, then
$(R^\Gamma)^*(T^{(0, (C_\varphi^{-1} x)^\top \theta(\varphi))} \Psi_0)(y) = (T^x \delta_0)(y)$. -/
theorem affineDynamicBackproj_sinogramShift_eq_planarTranslate
    (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℝ → ℝ × ℝ) {Ψ₀ : ℝ → ℝ → ℝ}
    {δ₀ : ℝ × ℝ → ℝ} (hΨ₀ : affineDynamicBackproj C b Ψ₀ = δ₀) (x y : ℝ × ℝ) :
    affineDynamicBackproj C b (sinogramShift C x Ψ₀) y = planarTranslate x δ₀ y := by
  rw [← planarTranslate_affineDynamicBackproj, hΨ₀]

/-- Dynamic filtered backprojection reconstruction theorem under joint product integrability: if
$(R^\Gamma)^* \Psi_0 = \delta_0$ and $\forall \varphi,\ \det C(\varphi) \neq 0$, then
`dynamicFBPRec C Ψ₀ (R^Γ f) x = ∫ y, f y * planarTranslate x δ₀ y`. -/
theorem dynamicFBPRec_dynamicPlanarRadon_eq_integral (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (b : ℝ → ℝ × ℝ) (hC : ∀ φ, (C φ).det ≠ 0) {Ψ₀ : ℝ → ℝ → ℝ} {δ₀ : ℝ × ℝ → ℝ}
    (hΨ₀ : affineDynamicBackproj C b Ψ₀ = δ₀) {f : ℝ × ℝ → ℝ} (x : ℝ × ℝ)
    (hf_prod : Integrable
      (fun p : ℝ × (ℝ × ℝ) ↦
        f p.2 * (|(C p.1).det|⁻¹ *
          sinogramShift C x Ψ₀ p.1 (affineInvProj (C p.1) (b p.1) p.2 p.1)))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod volume)) :
    dynamicFBPRec C Ψ₀ (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f) x =
      ∫ y : ℝ × ℝ, f y * planarTranslate x δ₀ y := by
  rw [dynamicFBPRec_eq_sinogramShift, dynamicPlanarRadon_adjoint_duality C b hC hf_prod]
  congr 1 with y
  rw [affineDynamicBackproj_sinogramShift_eq_planarTranslate C b hΨ₀ x y]

/-- Dynamic filtered backprojection reconstruction theorem for $f \in L^1(\mathbb{R} \times
\mathbb{R})$ and bounded jointly measurable origin kernel $\Psi_0$. -/
theorem dynamicFBPRec_dynamicPlanarRadon_eq_integral_of_bdd
    {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ → ℝ × ℝ} (hC_cont : Continuous C)
    (hb_cont : Continuous b) (hC : ∀ φ, (C φ).det ≠ 0) {Ψ₀ : ℝ → ℝ → ℝ} {δ₀ : ℝ × ℝ → ℝ}
    (hΨ₀ : affineDynamicBackproj C b Ψ₀ = δ₀) (hΨ_meas : Measurable (Function.uncurry Ψ₀))
    {M : ℝ} (hΨ_bdd : ∀ φ s, |Ψ₀ φ s| ≤ M) {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    (x : ℝ × ℝ) :
    dynamicFBPRec C Ψ₀ (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f) x =
      ∫ y : ℝ × ℝ, f y * planarTranslate x δ₀ y := by
  have hlin : Continuous (fun p : ℝ × ℝ ↦ linearInvProj (C p.1) x p.1) :=
    (continuous_linearInvProj hC_cont hC x).comp continuous_fst
  have hshift_meas : Measurable (Function.uncurry (sinogramShift C x Ψ₀)) :=
    hΨ_meas.comp (continuous_fst.prodMk (continuous_snd.sub hlin)).measurable
  exact dynamicFBPRec_dynamicPlanarRadon_eq_integral C b hC hΨ₀ x
    (integrable_joint_of_integrable_and_bdd hC_cont hb_cont hC hf hshift_meas fun φ _ ↦ hΨ_bdd φ _)

/-- Dynamic filtered backprojection reconstruction theorem for compactly supported continuous $f$
and jointly continuous origin kernel $\Psi_0$. -/
theorem dynamicFBPRec_dynamicPlanarRadon_eq_integral_of_hasCompactSupport
    {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ → ℝ × ℝ} (hC_cont : Continuous C)
    (hb_cont : Continuous b) (hC : ∀ φ, (C φ).det ≠ 0) {Ψ₀ : ℝ → ℝ → ℝ} {δ₀ : ℝ × ℝ → ℝ}
    (hΨ₀ : affineDynamicBackproj C b Ψ₀ = δ₀) (hΨ_cont : Continuous (Function.uncurry Ψ₀))
    {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (x : ℝ × ℝ) :
    dynamicFBPRec C Ψ₀ (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f) x =
      ∫ y : ℝ × ℝ, f y * planarTranslate x δ₀ y := by
  have hlin : Continuous (fun p : ℝ × ℝ ↦ linearInvProj (C p.1) x p.1) :=
    (continuous_linearInvProj hC_cont hC x).comp continuous_fst
  have hshift_cont : Continuous (Function.uncurry (sinogramShift C x Ψ₀)) :=
    hΨ_cont.comp (continuous_fst.prodMk (continuous_snd.sub hlin))
  exact dynamicFBPRec_dynamicPlanarRadon_eq_integral C b hC hΨ₀ x
    (integrable_joint_of_hasCompactSupport hC_cont hb_cont hC hf_cont hf_supp hshift_cont)

/-- Specialization of dynamic filtered backprojection to the planar 2D Gaussian mollifier: when
$(R^\Gamma)^* \Psi_0 = \delta_G^\gamma(\cdot, 0)$, `dynamicFBPRec C Ψ₀` applied to $R^\Gamma f$
recovers $\int_{\mathbb{R} \times \mathbb{R}} f(y)\,\delta_G^\gamma(y, x)\,dy$. -/
theorem dynamicFBPRec_dynamicPlanarRadon_gaussian_eq_integral
    {C : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {b : ℝ → ℝ × ℝ} (hC_cont : Continuous C)
    (hb_cont : Continuous b) (hC : ∀ φ, (C φ).det ≠ 0) {Ψ₀ : ℝ → ℝ → ℝ} {γ : ℝ}
    (hΨ₀ : affineDynamicBackproj C b Ψ₀ = gaussianMollifierOrigin γ)
    (hΨ_cont : Continuous (Function.uncurry Ψ₀)) {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (x : ℝ × ℝ) :
    dynamicFBPRec C Ψ₀ (dynamicPlanarRadon (fun θ ↦ planarAffineMap (C θ) (b θ)) f) x =
      ∫ y : ℝ × ℝ, f y * gaussianMollifier2D γ y x := by
  rw [dynamicFBPRec_dynamicPlanarRadon_eq_integral_of_hasCompactSupport hC_cont hb_cont hC hΨ₀
    hΨ_cont hf_cont hf_supp x]
  exact congr_arg (fun h ↦ ∫ y : ℝ × ℝ, f y * h y)
    (gaussianMollifier2D_eq_planarTranslate_origin γ x).symm

end DynamicBackprojectionAndDuality

end Papers.arxiv_2403_08714
