module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Kunal N. Chaudhury, "FISTA
   Iterates Converge Linearly for Denoiser-Driven Regularization", arXiv:2411.10808,
   https://arxiv.org/abs/2411.10808. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2411_10808.Algorithms
public import Papers.arxiv_2411_10808.Denoisers

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Concrete Kernel-Denoiser Convergence, Weighted Inner Products, and Scaled PnP-FISTA

This module formalizes under standard Lean axioms the concrete global linear convergence
corollaries for `PnP-FISTA` and `RED-APG` with the symmetric `DSG-NLM` kernel denoiser across
inpainting, deblurring, and superresolution, the extension of `PnP-FISTA` to the nonsymmetric `NLM`
kernel denoiser via the `D`-weighted Euclidean inner product and Hilbert-space `D`-gradient
(`scaled-PnP-FISTA`), the degree lower-bound step-size comparison `D_{ii} \ge 1`, and a joint
non-degenerate `2 × 2` (`n = 4`) intended-domain benchmark from Sinha and Chaudhury
(`arXiv:2411.10808v1`).

## Main declarations

* `Papers.arxiv_2411_10808.gramMaxEigenvalue_pos_of_isImagingForwardOp`,
  `Papers.arxiv_2411_10808.nonempty_Ioo_inv_gramMaxEigenvalue`,
  `Papers.arxiv_2411_10808.existsUnique_convergesLinearlyTo_pnpFista_dsgNlm`,
  `Papers.arxiv_2411_10808.existsUnique_convergesLinearlyTo_redApg_dsgNlm`: global linear
  convergence to a unique reconstruction for `PnP-FISTA` and `RED-APG` with `dsgNlmDenoiser K` and
  inpainting, deblurring, or superresolution forward operators.
* `Papers.arxiv_2411_10808.weightedInner`,
  `Papers.arxiv_2411_10808.toInnerProductSpace_inner_eq_weightedInner`,
  `Papers.arxiv_2411_10808.weightedInner_nlmDegreeMatrix_nlmDenoiser_selfAdjoint`,
  `Papers.arxiv_2411_10808.weightedGradient`,
  `Papers.arxiv_2411_10808.hasGradientAt_weighted_quadLoss`,
  `Papers.arxiv_2411_10808.weightedGradient_quadLoss`: the `D`-weighted inner product on `ℝ^n`,
  its identification with `Matrix.toInnerProductSpace`, self-adjointness of `nlmDenoiser K` under
  `\langle \cdot, \cdot \rangle_D`, and the closed-form Hilbert-space `D`-gradient
  `\nabla_D f(y) = D⁻¹ Aᵀ (A y - b)`.
* `Papers.arxiv_2411_10808.alphaScaledPnpFistaState`,
  `Papers.arxiv_2411_10808.alphaScaledPnpFistaX`,
  `Papers.arxiv_2411_10808.alphaScaledPnpFistaY`,
  `Papers.arxiv_2411_10808.scaledPnpFistaX`,
  `Papers.arxiv_2411_10808.scaledPnpFistaY`,
  `Papers.arxiv_2411_10808.scaledPnpOperator`,
  `Papers.arxiv_2411_10808.scaledGramMaxEigenvalue`: the `α`-`scaled-PnP-FISTA` and
  `scaled-PnP-FISTA` algorithms, scaled linear iteration operator, and scaled Gram spectral bound
  `\lambda_{\max}(D^{-1/2} Aᵀ A D^{-1/2})`.
* `Papers.arxiv_2411_10808.complexSpectrum_scaledPnpOperator_subset_Ico`,
  `Papers.arxiv_2411_10808.existsUnique_convergesLinearlyTo_alphaScaledPnpFista`,
  `Papers.arxiv_2411_10808.existsUnique_convergesLinearlyTo_scaledPnpFista`,
  `Papers.arxiv_2411_10808.scaledGramMaxEigenvalue_le_gramMaxEigenvalue`,
  `Papers.arxiv_2411_10808.existsUnique_convergesLinearlyTo_scaledPnpFista_of_one_le_degree`:
  spectral contraction in `[0, 1)`, global linear convergence of `scaled-PnP-FISTA`, and the
  `D`-independent step-size interval `(0, 1 / \lambda_{\max}(Aᵀ A))` when `D_{ii} \ge 1`.
* `Papers.arxiv_2411_10808.benchmarkPatches4`,
  `Papers.arxiv_2411_10808.benchmarkKernel4`,
  `Papers.arxiv_2411_10808.benchmarkInpainting4`,
  `Papers.arxiv_2411_10808.benchmarkDeblurring4`,
  `Papers.arxiv_2411_10808.benchmarkSuperres4`,
  `Papers.arxiv_2411_10808.intendedDomain_nonvacuity_benchmark4`: non-degenerate `4`-pixel
  (`2 × 2` image grid) Gaussian `NLM` kernel and imaging forward operators simultaneously
  witnessing all standing assumptions and convergence theorems.

## Source correspondence

* Corollary 3.6 (`\label{corr1}`, lines 597–605): `gramMaxEigenvalue_pos_of_isImagingForwardOp`,
  `nonempty_Ioo_inv_gramMaxEigenvalue`, `existsUnique_eq_and_convergesLinearlyTo_pnpFista_dsgNlm`,
  `existsUnique_convergesLinearlyTo_pnpFista_dsgNlm`,
  `existsUnique_eq_and_convergesLinearlyTo_redApg_dsgNlm`,
  `existsUnique_convergesLinearlyTo_redApg_dsgNlm`.
* Section 3.3 (`\label{subsection:nonsymm}`,
  lines 607–631 and footnote 2): `weightedInner`, `toInnerProductSpace_inner_eq_weightedInner`,
  `weightedInner_nlmDegreeMatrix_nlmDenoiser_selfAdjoint`, `weightedGradient`,
  `hasGradientAt_weighted_quadLoss`, `weightedGradient_quadLoss`, `alphaScaledPnpFistaState`,
  `alphaScaledPnpFistaX`, `alphaScaledPnpFistaY`, `scaledPnpFistaX`, `scaledPnpFistaY`,
  `scaledPnpOperator`, `scaledGramMaxEigenvalue`, `scaledGramMaxEigenvalue_eq_gramMaxEigenvalue`.
* Corollary 3.7 and step-size remark (`\label{corr2}`, lines 632–659):
  `scaledGramMaxEigenvalue_pos`, `nonempty_Ioo_inv_scaledGramMaxEigenvalue`,
  `nlmSqrtDegreeMatrix_mul_scaledPnpOperator_mul_invSqrt`,
  `isAdmissibleDenoiser_nlmSymNormalizedKernel`, `complexSpectrum_scaledPnpOperator_subset_Ico`,
  `existsUnique_convergesLinearlyTo_alphaScaledPnpFista`,
  `existsUnique_eq_and_convergesLinearlyTo_scaledPnpFista`,
  `existsUnique_convergesLinearlyTo_scaledPnpFista`,
  `scaledGramMaxEigenvalue_le_gramMaxEigenvalue`,
  `existsUnique_convergesLinearlyTo_scaledPnpFista_of_one_le_degree`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2411_10808

/-! ### Concrete Linear Convergence for DSG-NLM across Imaging Forward Operators -/

private theorem toEuclideanLin_mul_apply {k m n : ℕ} (X : Matrix (Fin k) (Fin m) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (X * Y) v =
      Matrix.toEuclideanLin X (Matrix.toEuclideanLin Y v) := by
  rw [Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2)]; rfl

/-- For any imaging forward operator `A` (inpainting, deblurring, or superresolution), the maximum
eigenvalue `\lambda_{\max}(A^\top A)` of its Gram matrix is strictly positive. -/
theorem gramMaxEigenvalue_pos_of_isImagingForwardOp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsImagingForwardOp A) : 0 < gramMaxEigenvalue A :=
  gramMaxEigenvalue_pos_of_ne_zero (ne_zero_of_isImagingForwardOp hA)

/-- For any imaging forward operator `A`, the admissible `PnP-FISTA` step-size interval
`(0, 1 / \lambda_{\max}(A^\top A))` is nonempty. -/
theorem nonempty_Ioo_inv_gramMaxEigenvalue {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsImagingForwardOp A) : (Set.Ioo 0 (1 / gramMaxEigenvalue A)).Nonempty :=
  Set.nonempty_Ioo.mpr (one_div_pos.mpr (gramMaxEigenvalue_pos_of_isImagingForwardOp hA))

/-- Explicit fixed-point characterization and global linear convergence of `PnP-FISTA` with the
symmetric `DSG-NLM` kernel denoiser for inpainting, deblurring, or superresolution. -/
theorem existsUnique_eq_and_convergesLinearlyTo_pnpFista_dsgNlm {m n : ℕ} [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hA : IsImagingForwardOp A) (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo 0 (1 / gramMaxEigenvalue A)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      (1 - Matrix.toEuclideanLin (pnpOperator (dsgNlmDenoiser K) A γ)) xStar =
          γ • Matrix.toEuclideanLin (dsgNlmDenoiser K * Aᵀ) b ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          ConvergesLinearlyTo (pnpFistaX (quadLoss A b) (dsgNlmDenoiser K) γ x₀) xStar := by
  have hL_pos : 0 < gramMaxEigenvalue A := gramMaxEigenvalue_pos_of_isImagingForwardOp hA
  have hγ₁ : γ * gramMaxEigenvalue A < 1 := (lt_div_iff₀ hL_pos).mp hγ.2
  simpa only [pnpFistaX_def] using
    existsUnique_eq_and_convergesLinearlyTo_alphaPnpFista b
      (isSymm_dsgNlmDenoiser hK_psd.isHermitian.isSymm)
      (isAdmissibleDenoiser_dsgNlmDenoiser hK_psd hK_irr hK_diag hA)
      tendsto_fistaAlpha_one hγ.1 hγ₁

/-- Global linear convergence of `PnP-FISTA` to a unique reconstruction when regularizing
inpainting, deblurring, or superresolution with the symmetric `DSG-NLM` kernel denoiser for any
step size `\gamma \in (0, 1 / \lambda_{\max}(A^\top A))`. -/
theorem existsUnique_convergesLinearlyTo_pnpFista_dsgNlm {m n : ℕ} [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hA : IsImagingForwardOp A) (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo 0 (1 / gramMaxEigenvalue A)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (pnpFistaX (quadLoss A b) (dsgNlmDenoiser K) γ x₀) xStar :=
  existsUnique_convergesLinearlyTo_pnpFista_of_mem_Ioo b
    (isSymm_dsgNlmDenoiser hK_psd.isHermitian.isSymm)
    (isAdmissibleDenoiser_dsgNlmDenoiser hK_psd hK_irr hK_diag hA)
    hγ

/-- Explicit fixed-point characterization and global linear convergence of `RED-APG` with the
symmetric `DSG-NLM` kernel denoiser for inpainting, deblurring, or superresolution. -/
theorem existsUnique_eq_and_convergesLinearlyTo_redApg_dsgNlm {m n : ℕ} [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hA : IsImagingForwardOp A) (b : EuclideanSpace ℝ (Fin m)) {lam L : ℝ}
    (hlam : 0 < lam) (hL : 1 ≤ L) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      (1 - Matrix.toEuclideanLin
            (redOperator (dsgNlmDenoiser K) A (lam * L)⁻¹ (1 / L))) xStar =
          (lam * L)⁻¹ • Matrix.toEuclideanLin ((1 + (lam * L)⁻¹ • (Aᵀ * A))⁻¹ * Aᵀ) b ∧
        ∀ v₀ : EuclideanSpace ℝ (Fin n),
          ConvergesLinearlyTo (redApgX (quadLoss A b) (dsgNlmDenoiser K) lam L v₀) xStar := by
  obtain ⟨xStar, ⟨hxStar, hconv⟩, huniq⟩ :=
    existsUnique_eq_and_convergesLinearlyTo_alphaRedApg b
      (isSymm_dsgNlmDenoiser hK_psd.isHermitian.isSymm)
      (isAdmissibleDenoiser_dsgNlmDenoiser hK_psd hK_irr hK_diag hA)
      tendsto_fistaAlpha_one hlam hL
  refine ⟨xStar, ⟨hxStar, fun v₀ ↦ hconv v₀ 0⟩, fun y hy ↦ ?_⟩
  refine huniq y ⟨hy.1, fun v₀ x₀ ↦ ?_⟩
  have hshift :
      (fun k ↦ alphaRedApgX (quadLoss A b) (dsgNlmDenoiser K) lam L fistaAlpha v₀ x₀ (k + 1)) =
        fun k ↦ redApgX (quadLoss A b) (dsgNlmDenoiser K) lam L v₀ (k + 1) := by
    funext k
    exact alphaRedApgX_fistaAlpha_eq_redApgX (quadLoss A b) (dsgNlmDenoiser K) lam L v₀ x₀
      (k + 1) (by omega)
  rw [← convergesLinearlyTo_shift_iff 1, hshift, convergesLinearlyTo_shift_iff 1]
  exact hy.2 v₀

/-- Global linear convergence of `RED-APG` to a unique reconstruction when regularizing inpainting,
deblurring, or superresolution with the symmetric `DSG-NLM` kernel denoiser for any `0 < lam` and
`1 ≤ L`. -/
theorem existsUnique_convergesLinearlyTo_redApg_dsgNlm {m n : ℕ} [NeZero n]
    {K : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hA : IsImagingForwardOp A) (b : EuclideanSpace ℝ (Fin m)) {lam L : ℝ}
    (hlam : 0 < lam) (hL : 1 ≤ L) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), ∀ v₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (redApgX (quadLoss A b) (dsgNlmDenoiser K) lam L v₀) xStar :=
  existsUnique_convergesLinearlyTo_redApg b
    (isSymm_dsgNlmDenoiser hK_psd.isHermitian.isSymm)
    (isAdmissibleDenoiser_dsgNlmDenoiser hK_psd hK_irr hK_diag hA)
    hlam hL

/-! ### Weighted Inner Product, Self-Adjointness of NLM, and Weighted Hilbert Gradient -/

/-- The `D`-weighted bilinear form `\langle x, y \rangle_D = x^\top D y` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def weightedInner {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x.ofLp ⬝ᵥ (D *ᵥ y.ofLp)

/-- Definitional characterization of `weightedInner`. -/
theorem weightedInner_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    weightedInner D x y = x.ofLp ⬝ᵥ (D *ᵥ y.ofLp) := rfl

/-- Symmetry of `weightedInner D` when `D` is symmetric. -/
theorem weightedInner_comm {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    weightedInner D x y = weightedInner D y x := by
  rw [weightedInner_def, weightedInner_def, ← hD.eq, Matrix.dotProduct_transpose_mulVec, hD.eq]

/-- Strict positivity `\langle x, x \rangle_D > 0` for nonzero `x` when `D` is positive definite. -/
theorem weightedInner_self_pos {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < weightedInner D x x := by
  rw [weightedInner_def]
  have hx_ofLp : x.ofLp ≠ 0 := fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)
  simpa only [star_trivial] using hD.dotProduct_mulVec_pos hx_ofLp

/-- Nonnegativity `\langle x, x \rangle_D \ge 0` when `D` is positive semidefinite. -/
theorem weightedInner_self_nonneg {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedInner D x x := by
  rw [weightedInner_def]
  simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg x.ofLp

/-- The inner product of `Matrix.toInnerProductSpace` on `Fin n → ℝ` coincides with
`weightedInner D` on `EuclideanSpace ℝ (Fin n)`. -/
theorem toInnerProductSpace_inner_eq_weightedInner {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosSemidef) (x y : EuclideanSpace ℝ (Fin n)) :
    @inner ℝ (Fin n → ℝ) (D.toInnerProductSpace hD).toInner x.ofLp y.ofLp =
      weightedInner D x y := by
  change (D *ᵥ y.ofLp) ⬝ᵥ star x.ofLp = x.ofLp ⬝ᵥ (D *ᵥ y.ofLp)
  rw [star_trivial, dotProduct_comm]

private theorem completeSpace_of_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

/-- Completeness of `(Fin n → ℝ)` equipped with the norm induced by a positive definite matrix `D`
via `Matrix.toNormedAddCommGroup`. -/
theorem weightedCompleteSpace {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    @CompleteSpace (Fin n → ℝ) (D.toNormedAddCommGroup hD).toUniformSpace :=
  @completeSpace_of_normedSpace (Fin n → ℝ) (D.toNormedAddCommGroup hD)
    (D.toInnerProductSpace hD.posSemidef).toNormedSpace inferInstance

private theorem nlmDegreeMatrix_mul_inv {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hd : ∀ i, 0 < nlmDegreeVec K i) :
    nlmDegreeMatrix K * (nlmDegreeMatrix K)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_nlmDegreeMatrix hd))

/-- Under positive row degrees, the `D`-weighted inner product against `W_NLM y` reduces to the
unnormalized kernel bilinear form `x^\top K y`. -/
theorem weightedInner_nlmDegreeMatrix_nlmDenoiser_right {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hd : ∀ i, 0 < nlmDegreeVec K i) (x y : EuclideanSpace ℝ (Fin n)) :
    weightedInner (nlmDegreeMatrix K) x (Matrix.toEuclideanLin (nlmDenoiser K) y) =
      x.ofLp ⬝ᵥ (K *ᵥ y.ofLp) := by
  rw [weightedInner_def]
  change x.ofLp ⬝ᵥ (nlmDegreeMatrix K *ᵥ (nlmDenoiser K *ᵥ y.ofLp)) = x.ofLp ⬝ᵥ (K *ᵥ y.ofLp)
  rw [Matrix.mulVec_mulVec, nlmDenoiser_def, ← Matrix.mul_assoc, nlmDegreeMatrix_mul_inv hd,
    Matrix.one_mul]

/-- The nonsymmetric `NLM` kernel denoiser `nlmDenoiser K` is self-adjoint with respect to the
degree-weighted inner product `weightedInner (nlmDegreeMatrix K)` whenever `K` is symmetric and all
degrees are positive. -/
theorem weightedInner_nlmDegreeMatrix_nlmDenoiser_selfAdjoint {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK_symm : K.IsSymm) (hd : ∀ i, 0 < nlmDegreeVec K i)
    (x y : EuclideanSpace ℝ (Fin n)) :
    weightedInner (nlmDegreeMatrix K) (Matrix.toEuclideanLin (nlmDenoiser K) x) y =
      weightedInner (nlmDegreeMatrix K) x (Matrix.toEuclideanLin (nlmDenoiser K) y) := by
  rw [weightedInner_comm (isSymm_nlmDegreeMatrix K),
    weightedInner_nlmDegreeMatrix_nlmDenoiser_right hd,
    weightedInner_nlmDegreeMatrix_nlmDenoiser_right hd]
  exact weightedInner_comm hK_symm y x

/-- Hilbert-space gradient `\nabla_D f(y)` of `f : EuclideanSpace ℝ (Fin n) → ℝ` at `y` with
respect to the `D`-weighted inner product induced by `Matrix.toNormedAddCommGroup` and
`Matrix.toInnerProductSpace` when `D` is positive definite (and `0` otherwise). -/
noncomputable def weightedGradient {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact
    if hD : D.PosDef then
      WithLp.toLp 2
        (@gradient ℝ (Fin n → ℝ) _
          (D.toNormedAddCommGroup hD)
          (D.toInnerProductSpace hD.posSemidef)
          (weightedCompleteSpace hD)
          (fun v ↦ f (WithLp.toLp 2 v)) y.ofLp)
    else 0

/-- Definitional characterization of `weightedGradient`. -/
theorem weightedGradient_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    weightedGradient D f y =
      @dite _ D.PosDef (Classical.propDecidable D.PosDef)
        (fun hD ↦
          WithLp.toLp 2
            (@gradient ℝ (Fin n → ℝ) _
              (D.toNormedAddCommGroup hD)
              (D.toInnerProductSpace hD.posSemidef)
              (weightedCompleteSpace hD)
              (fun v ↦ f (WithLp.toLp 2 v)) y.ofLp))
        (fun _ ↦ 0) := by
  classical
  unfold weightedGradient
  congr

/-- Characterization of `weightedGradient` for positive definite `D` in terms of Mathlib's
Hilbert-space `gradient` under `D.toNormedAddCommGroup` and `D.toInnerProductSpace`. -/
theorem weightedGradient_of_posDef {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    weightedGradient D f y =
      WithLp.toLp 2
        (@gradient ℝ (Fin n → ℝ) _
          (D.toNormedAddCommGroup hD)
          (D.toInnerProductSpace hD.posSemidef)
          (weightedCompleteSpace hD)
          (fun v ↦ f (WithLp.toLp 2 v)) y.ofLp) := by
  classical
  unfold weightedGradient
  exact dite_eq_left hD

/-- When `D` is not positive definite, `weightedGradient D f y` defaults to `0`. -/
theorem weightedGradient_of_not_posDef {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : ¬ D.PosDef)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    weightedGradient D f y = 0 := by
  classical
  unfold weightedGradient
  exact dite_eq_right hD

private theorem hasGradientAt_quadLoss_of_inner {m n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (e : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (y g : E)
    (hg : ∀ h : E,
      ⟪g, h⟫_ℝ = ⟪Matrix.toEuclideanLin A (e y) - b, Matrix.toEuclideanLin A (e h)⟫_ℝ) :
    HasGradientAt (fun v ↦ quadLoss A b (e v)) g y := by
  let L : E →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((Matrix.toEuclideanLin A).comp e).toContinuousLinearMap
  have hL : HasFDerivAt (fun v ↦ Matrix.toEuclideanLin A (e v) - b) L y := by
    change HasFDerivAt (fun v ↦ L v - b) L y
    exact L.hasFDerivAt.sub_const b
  have hsq : HasFDerivAt (fun v ↦ ‖Matrix.toEuclideanLin A (e v) - b‖ ^ 2)
      (2 • (innerSL ℝ (Matrix.toEuclideanLin A (e y) - b)).comp L) y := hL.norm_sq
  have hloss : HasFDerivAt (fun v ↦ quadLoss A b (e v))
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (Matrix.toEuclideanLin A (e y) - b)).comp L)) y :=
    hsq.const_mul (1 / 2 : ℝ)
  have hderiv : (1 / 2 : ℝ) • (2 • (innerSL ℝ (Matrix.toEuclideanLin A (e y) - b)).comp L) =
      InnerProductSpace.toDual ℝ E g := by
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, L,
      LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, ← hg h]
    ring
  rw [hderiv] at hloss
  exact hasGradientAt_iff_hasFDerivAt.mpr hloss

/-- Fréchet / Hilbert-space `HasGradientAt` of `quadLoss A b` on `(Fin n → ℝ)` equipped with
`D.toNormedAddCommGroup hD` and `D.toInnerProductSpace hD.posSemidef`. -/
theorem hasGradientAt_weighted_quadLoss {m n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    @HasGradientAt ℝ (Fin n → ℝ) _
      (D.toNormedAddCommGroup hD)
      (D.toInnerProductSpace hD.posSemidef)
      (weightedCompleteSpace hD)
      (fun v ↦ quadLoss A b (WithLp.toLp 2 v))
      ((D⁻¹ * Aᵀ) *ᵥ (Matrix.toEuclideanLin A y - b).ofLp)
      y.ofLp := by
  have hD_symm : Dᵀ = D := hD.isHermitian.isSymm.eq
  refine @hasGradientAt_quadLoss_of_inner m n (Fin n → ℝ)
    (D.toNormedAddCommGroup hD) (D.toInnerProductSpace hD.posSemidef)
    (weightedCompleteSpace hD) inferInstance
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
    A b y.ofLp ((D⁻¹ * Aᵀ) *ᵥ (Matrix.toEuclideanLin A y - b).ofLp) fun h ↦ ?_
  change (D *ᵥ h) ⬝ᵥ star ((D⁻¹ * Aᵀ) *ᵥ (Matrix.toEuclideanLin A y - b).ofLp) =
    ⟪Matrix.toEuclideanLin A y - b, Matrix.toEuclideanLin A (WithLp.toLp 2 h)⟫_ℝ
  have hD_inv_left : D⁻¹ * D = 1 :=
    Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit)
  have hD_inv_symm : (D⁻¹)ᵀ = D⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hD_symm]
  rw [star_trivial, ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_mul,
    Matrix.transpose_transpose, hD_inv_symm, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    hD_inv_left, Matrix.mul_one, dotProduct_comm, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rfl

/-- Closed-form `D`-weighted Hilbert-space gradient of `quadLoss A b`:
`\nabla_D f(y) = D⁻¹ Aᵀ (A y - b)` for any positive definite matrix `D`. -/
@[simp, grind =]
theorem weightedGradient_quadLoss {m n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) :
    weightedGradient D (quadLoss A b) y =
      Matrix.toEuclideanLin (D⁻¹ * Aᵀ) (Matrix.toEuclideanLin A y - b) := by
  rw [weightedGradient_of_posDef hD]
  have hgrad := @HasGradientAt.gradient ℝ (Fin n → ℝ) _
    (D.toNormedAddCommGroup hD) (D.toInnerProductSpace hD.posSemidef)
    (weightedCompleteSpace hD) _ _ _ (hasGradientAt_weighted_quadLoss hD A b y)
  rw [hgrad]
  rfl

/-! ### Scaled-PnP-FISTA, Scaled Iteration Operator, and Scaled Gram Spectral Bound -/

/-- State sequence `(x_k, y_{k+1})` of `α`-`scaled-PnP-FISTA` for loss `f`, kernel `K`, step size
`γ`, momentum sequence `α`, and initialization `x₀`. -/
noncomputable def alphaScaledPnpFistaState {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, x₀)
  | k + 1 =>
    let s := alphaScaledPnpFistaState f K γ α x₀ k
    let xNext := Matrix.toEuclideanLin (nlmDenoiser K)
      (s.2 - γ • weightedGradient (nlmDegreeMatrix K) f s.2)
    let yNext := xNext + α k • (xNext - s.1)
    (xNext, yNext)

/-- Characterization of `alphaScaledPnpFistaState` at every step `k`. -/
theorem alphaScaledPnpFistaState_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaScaledPnpFistaState f K γ α x₀ k =
      match k with
      | 0 => (x₀, x₀)
      | j + 1 =>
        let s := alphaScaledPnpFistaState f K γ α x₀ j
        let xNext := Matrix.toEuclideanLin (nlmDenoiser K)
          (s.2 - γ • weightedGradient (nlmDegreeMatrix K) f s.2)
        let yNext := xNext + α j • (xNext - s.1)
        (xNext, yNext) := by
  cases k <;> rfl

/-- Primary iterate sequence `x_k` of `α`-`scaled-PnP-FISTA`. -/
noncomputable def alphaScaledPnpFistaX {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (alphaScaledPnpFistaState f K γ α x₀ k).1

/-- Definitional characterization of `alphaScaledPnpFistaX`. -/
theorem alphaScaledPnpFistaX_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaScaledPnpFistaX f K γ α x₀ k = (alphaScaledPnpFistaState f K γ α x₀ k).1 := rfl

/-- Extrapolated iterate sequence `y_{k+1}` of `α`-`scaled-PnP-FISTA`. -/
noncomputable def alphaScaledPnpFistaY {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (alphaScaledPnpFistaState f K γ α x₀ k).2

/-- Definitional characterization of `alphaScaledPnpFistaY`. -/
theorem alphaScaledPnpFistaY_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaScaledPnpFistaY f K γ α x₀ k = (alphaScaledPnpFistaState f K γ α x₀ k).2 := rfl

/-- Initial primary iterate `alphaScaledPnpFistaX f K γ α x₀ 0 = x₀`. -/
@[simp, grind =]
theorem alphaScaledPnpFistaX_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    alphaScaledPnpFistaX f K γ α x₀ 0 = x₀ := rfl

/-- Initial extrapolated iterate `alphaScaledPnpFistaY f K γ α x₀ 0 = x₀` (`y_1 = x₀`). -/
@[simp, grind =]
theorem alphaScaledPnpFistaY_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    alphaScaledPnpFistaY f K γ α x₀ 0 = x₀ := rfl

/-- Denoiser-weighted-gradient update for `alphaScaledPnpFistaX` at step `k + 1`. -/
@[simp, grind =]
theorem alphaScaledPnpFistaX_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaScaledPnpFistaX f K γ α x₀ (k + 1) =
      Matrix.toEuclideanLin (nlmDenoiser K)
        (alphaScaledPnpFistaY f K γ α x₀ k -
          γ • weightedGradient (nlmDegreeMatrix K) f (alphaScaledPnpFistaY f K γ α x₀ k)) := rfl

/-- Momentum extrapolation update for `alphaScaledPnpFistaY` at step `k + 1`. -/
@[simp, grind =]
theorem alphaScaledPnpFistaY_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (α : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaScaledPnpFistaY f K γ α x₀ (k + 1) =
      alphaScaledPnpFistaX f K γ α x₀ (k + 1) +
        α k • (alphaScaledPnpFistaX f K γ α x₀ (k + 1) - alphaScaledPnpFistaX f K γ α x₀ k) := rfl

/-- Primary iterate sequence `x_k` of `scaled-PnP-FISTA` (`α = fistaAlpha`). -/
noncomputable def scaledPnpFistaX {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  alphaScaledPnpFistaX f K γ fistaAlpha x₀ k

/-- Definitional characterization of `scaledPnpFistaX`. -/
theorem scaledPnpFistaX_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    scaledPnpFistaX f K γ x₀ = alphaScaledPnpFistaX f K γ fistaAlpha x₀ := rfl

/-- Extrapolated iterate sequence `y_{k+1}` of `scaled-PnP-FISTA` (`α = fistaAlpha`). -/
noncomputable def scaledPnpFistaY {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  alphaScaledPnpFistaY f K γ fistaAlpha x₀ k

/-- Definitional characterization of `scaledPnpFistaY`. -/
theorem scaledPnpFistaY_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    scaledPnpFistaY f K γ x₀ = alphaScaledPnpFistaY f K γ fistaAlpha x₀ := rfl

/-- Initial primary iterate `scaledPnpFistaX f K γ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem scaledPnpFistaX_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    scaledPnpFistaX f K γ x₀ 0 = x₀ := rfl

/-- Initial extrapolated iterate `scaledPnpFistaY f K γ x₀ 0 = x₀`. -/
@[simp, grind =]
theorem scaledPnpFistaY_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    scaledPnpFistaY f K γ x₀ 0 = x₀ := rfl

/-- Denoiser-weighted-gradient update for `scaledPnpFistaX` at step `k + 1`. -/
@[simp, grind =]
theorem scaledPnpFistaX_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    scaledPnpFistaX f K γ x₀ (k + 1) =
      Matrix.toEuclideanLin (nlmDenoiser K)
        (scaledPnpFistaY f K γ x₀ k -
          γ • weightedGradient (nlmDegreeMatrix K) f (scaledPnpFistaY f K γ x₀ k)) := rfl

/-- Momentum extrapolation update for `scaledPnpFistaY` at step `k + 1`. -/
@[simp, grind =]
theorem scaledPnpFistaY_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    scaledPnpFistaY f K γ x₀ (k + 1) =
      scaledPnpFistaX f K γ x₀ (k + 1) +
        fistaAlpha k • (scaledPnpFistaX f K γ x₀ (k + 1) - scaledPnpFistaX f K γ x₀ k) := rfl

/-- Scaled Plug-and-Play linear iteration operator
`P_\gamma = W_{\mathrm{NLM}} (I_n - \gamma D⁻¹ Aᵀ A)`. -/
noncomputable def scaledPnpOperator {m n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  nlmDenoiser K * (1 - γ • ((nlmDegreeMatrix K)⁻¹ * (Aᵀ * A)))

/-- Definitional characterization of `scaledPnpOperator`. -/
theorem scaledPnpOperator_def {m n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) :
    scaledPnpOperator K A γ =
      nlmDenoiser K * (1 - γ • ((nlmDegreeMatrix K)⁻¹ * (Aᵀ * A))) := rfl

/-- Action of `scaledPnpOperator K A γ` on `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem toEuclideanLin_scaledPnpOperator {m n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (scaledPnpOperator K A γ) x =
      Matrix.toEuclideanLin (nlmDenoiser K)
        (x - γ • Matrix.toEuclideanLin ((nlmDegreeMatrix K)⁻¹ * (Aᵀ * A)) x) := by
  apply PiLp.ext
  intro i
  change ((nlmDenoiser K * (1 - γ • ((nlmDegreeMatrix K)⁻¹ * (Aᵀ * A)))) *ᵥ x.ofLp) i =
    (nlmDenoiser K *ᵥ (x.ofLp - γ • (((nlmDegreeMatrix K)⁻¹ * (Aᵀ * A)) *ᵥ x.ofLp))) i
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]

/-- Factorization `D^{-1/2} Aᵀ A D^{-1/2} = (A D^{-1/2})ᵀ (A D^{-1/2})`. -/
theorem nlmInvSqrtDegreeMatrix_mul_gram_eq {m n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    nlmInvSqrtDegreeMatrix K * (Aᵀ * A) * nlmInvSqrtDegreeMatrix K =
      (A * nlmInvSqrtDegreeMatrix K)ᵀ * (A * nlmInvSqrtDegreeMatrix K) := by
  rw [Matrix.transpose_mul, (isSymm_nlmInvSqrtDegreeMatrix K).eq]
  simp only [Matrix.mul_assoc]

/-- The scaled Gram matrix `D^{-1/2} Aᵀ A D^{-1/2}` is symmetric (`IsHermitian`). -/
theorem isHermitian_nlmInvSqrtDegreeMatrix_mul_gram {m n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (nlmInvSqrtDegreeMatrix K * (Aᵀ * A) * nlmInvSqrtDegreeMatrix K).IsHermitian := by
  rw [nlmInvSqrtDegreeMatrix_mul_gram_eq]
  exact isHermitian_transpose_mul_self (A * nlmInvSqrtDegreeMatrix K)

/-- Largest eigenvalue `\lambda_{\max}(D^{-1/2} Aᵀ A D^{-1/2})` of the degree-scaled Gram matrix. -/
noncomputable def scaledGramMaxEigenvalue {m n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  symmMaxEigenvalue (nlmInvSqrtDegreeMatrix K * (Aᵀ * A) * nlmInvSqrtDegreeMatrix K)
    (isHermitian_nlmInvSqrtDegreeMatrix_mul_gram K A)

/-- Definitional characterization of `scaledGramMaxEigenvalue`. -/
theorem scaledGramMaxEigenvalue_def {m n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    scaledGramMaxEigenvalue K A =
      symmMaxEigenvalue (nlmInvSqrtDegreeMatrix K * (Aᵀ * A) * nlmInvSqrtDegreeMatrix K)
        (isHermitian_nlmInvSqrtDegreeMatrix_mul_gram K A) := rfl

/-- Identification `scaledGramMaxEigenvalue K A = gramMaxEigenvalue (A * nlmInvSqrtDegreeMatrix K)`.
-/
theorem scaledGramMaxEigenvalue_eq_gramMaxEigenvalue {m n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    scaledGramMaxEigenvalue K A = gramMaxEigenvalue (A * nlmInvSqrtDegreeMatrix K) := by
  have hcongr : ∀ {X Y : Matrix (Fin n) (Fin n) ℝ} (hXY : X = Y) (hX : X.IsHermitian)
      (hY : Y.IsHermitian), symmMaxEigenvalue X hX = symmMaxEigenvalue Y hY := by
    rintro X _ rfl _ _
    rfl
  exact hcongr (nlmInvSqrtDegreeMatrix_mul_gram_eq K A) _ _

/-- The scaled Gram maximum eigenvalue `scaledGramMaxEigenvalue K A` is always nonnegative. -/
theorem scaledGramMaxEigenvalue_nonneg {m n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ scaledGramMaxEigenvalue K A := by
  rw [scaledGramMaxEigenvalue_eq_gramMaxEigenvalue]
  exact gramMaxEigenvalue_nonneg _

/-! ### Spectral Contraction and Global Linear Convergence of Scaled-PnP-FISTA -/

/-- Under irreducibility and positive diagonal entries of `K`, `scaledGramMaxEigenvalue K A` is
strictly positive for every imaging forward operator `A`. -/
theorem scaledGramMaxEigenvalue_pos {m n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) (hA : IsImagingForwardOp A) :
    0 < scaledGramMaxEigenvalue K A := by
  have hd : ∀ i, 0 < nlmDegreeVec K i := nlmDegreeVec_pos hK_irr hK_diag
  rw [scaledGramMaxEigenvalue_eq_gramMaxEigenvalue]
  refine gramMaxEigenvalue_pos_of_ne_zero fun h0 ↦ ne_zero_of_isImagingForwardOp hA ?_
  calc A = A * 1 := (Matrix.mul_one A).symm
    _ = A * (nlmInvSqrtDegreeMatrix K * nlmSqrtDegreeMatrix K) := by
        rw [nlmInvSqrtDegreeMatrix_mul_sqrt hd]
    _ = (A * nlmInvSqrtDegreeMatrix K) * nlmSqrtDegreeMatrix K := (Matrix.mul_assoc _ _ _).symm
    _ = 0 := by rw [h0, Matrix.zero_mul]

/-- The admissible `scaled-PnP-FISTA` step-size interval
`(0, 1 / \lambda_{\max}(D^{-1/2} Aᵀ A D^{-1/2}))` is nonempty for any irreducible kernel `K` with
positive diagonal entries and any imaging forward operator `A`. -/
theorem nonempty_Ioo_inv_scaledGramMaxEigenvalue {m n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i) (hA : IsImagingForwardOp A) :
    (Set.Ioo 0 (1 / scaledGramMaxEigenvalue K A)).Nonempty :=
  Set.nonempty_Ioo.mpr (one_div_pos.mpr (scaledGramMaxEigenvalue_pos hK_irr hK_diag hA))

/-- Similarity between the scaled PnP operator and the symmetric PnP operator built from
`W_s = nlmSymNormalizedKernel K` and `A_s = A * nlmInvSqrtDegreeMatrix K`:
`D^{1/2} P_\gamma D^{-1/2} = W_s (I_n - \gamma A_s^\top A_s)`. -/
theorem nlmSqrtDegreeMatrix_mul_scaledPnpOperator_mul_invSqrt {m n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, 0 < nlmDegreeVec K i)
    (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) :
    nlmSqrtDegreeMatrix K * scaledPnpOperator K A γ * nlmInvSqrtDegreeMatrix K =
      pnpOperator (nlmSymNormalizedKernel K) (A * nlmInvSqrtDegreeMatrix K) γ := by
  have h1 : nlmSqrtDegreeMatrix K * (1 - γ • ((nlmDegreeMatrix K)⁻¹ * (Aᵀ * A))) *
      nlmInvSqrtDegreeMatrix K =
      1 - γ • ((A * nlmInvSqrtDegreeMatrix K)ᵀ * (A * nlmInvSqrtDegreeMatrix K)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, nlmSqrtDegreeMatrix_mul_invSqrt hd,
      Matrix.mul_smul, Matrix.smul_mul, ← nlmInvSqrtDegreeMatrix_sq hd,
      ← nlmInvSqrtDegreeMatrix_mul_gram_eq]
    congr 2
    calc nlmSqrtDegreeMatrix K *
            (nlmInvSqrtDegreeMatrix K * nlmInvSqrtDegreeMatrix K * (Aᵀ * A)) *
            nlmInvSqrtDegreeMatrix K
        = (nlmSqrtDegreeMatrix K * nlmInvSqrtDegreeMatrix K) *
            (nlmInvSqrtDegreeMatrix K * (Aᵀ * A) * nlmInvSqrtDegreeMatrix K) := by
          simp only [Matrix.mul_assoc]
      _ = nlmInvSqrtDegreeMatrix K * (Aᵀ * A) * nlmInvSqrtDegreeMatrix K := by
          rw [nlmSqrtDegreeMatrix_mul_invSqrt hd, Matrix.one_mul]
  calc nlmSqrtDegreeMatrix K * scaledPnpOperator K A γ * nlmInvSqrtDegreeMatrix K
      = nlmSqrtDegreeMatrix K *
          (nlmDenoiser K * (1 * (1 - γ • ((nlmDegreeMatrix K)⁻¹ * (Aᵀ * A))))) *
          nlmInvSqrtDegreeMatrix K := by rw [scaledPnpOperator_def, Matrix.one_mul]
    _ = nlmSqrtDegreeMatrix K *
          (nlmDenoiser K *
            ((nlmInvSqrtDegreeMatrix K * nlmSqrtDegreeMatrix K) *
              (1 - γ • ((nlmDegreeMatrix K)⁻¹ * (Aᵀ * A))))) *
          nlmInvSqrtDegreeMatrix K := by rw [nlmInvSqrtDegreeMatrix_mul_sqrt hd]
    _ = (nlmSqrtDegreeMatrix K * nlmDenoiser K * nlmInvSqrtDegreeMatrix K) *
          (nlmSqrtDegreeMatrix K * (1 - γ • ((nlmDegreeMatrix K)⁻¹ * (Aᵀ * A))) *
            nlmInvSqrtDegreeMatrix K) := by simp only [Matrix.mul_assoc]
    _ = pnpOperator (nlmSymNormalizedKernel K) (A * nlmInvSqrtDegreeMatrix K) γ := by
        rw [nlmSqrtDegreeMatrix_mul_nlmDenoiser_mul_invSqrt hd, h1, pnpOperator_def]

/-- Admissibility of the symmetrically normalized kernel `nlmSymNormalizedKernel K` paired with the
degree-rescaled forward operator `A * nlmInvSqrtDegreeMatrix K`. -/
theorem isAdmissibleDenoiser_nlmSymNormalizedKernel {m n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hA : IsImagingForwardOp A) :
    IsAdmissibleDenoiser (nlmSymNormalizedKernel K) (A * nlmInvSqrtDegreeMatrix K) := by
  have hd : ∀ i, 0 < nlmDegreeVec K i := nlmDegreeVec_pos hK_irr hK_diag
  refine isAdmissibleDenoiser_of_forall
    (complexSpectrum_nlmSymNormalizedKernel_subset_Icc hK_psd hK_irr hK_diag)
    fun x hAx hWx ↦ ?_
  have hx_mem : x ∈ fixedPointSubspace (nlmSymNormalizedKernel K) :=
    mem_fixedPointSubspace_iff.mpr hWx
  rw [fixedPointSubspace_nlmSymNormalizedKernel hK_irr hK_diag,
    ← toEuclideanLin_nlmSqrtDegreeMatrix_allOnesVec K, Submodule.mem_span_singleton] at hx_mem
  obtain ⟨c, rfl⟩ := hx_mem
  rw [map_smul, ← toEuclideanLin_mul_apply, Matrix.mul_assoc,
    nlmInvSqrtDegreeMatrix_mul_sqrt hd, Matrix.mul_one] at hAx
  rcases smul_eq_zero.mp hAx with rfl | hA1
  · exact zero_smul ℝ _
  · exact absurd (congrArg WithLp.ofLp hA1) (mulVec_one_ne_zero_of_isImagingForwardOp hA)

/-- Spectral inclusion `\sigma(P_\gamma) \subseteq [0, 1)` for `scaledPnpOperator K A γ` whenever
`0 < γ < 1 / scaledGramMaxEigenvalue K A`. -/
theorem complexSpectrum_scaledPnpOperator_subset_Ico {m n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ} {γ : ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hA : IsImagingForwardOp A)
    (hγ : γ ∈ Set.Ioo 0 (1 / scaledGramMaxEigenvalue K A)) :
    complexSpectrum (scaledPnpOperator K A γ) ⊆ Complex.ofReal '' Set.Ico 0 1 := by
  have hd : ∀ i, 0 < nlmDegreeVec K i := nlmDegreeVec_pos hK_irr hK_diag
  have hsim :
      nlmSqrtDegreeMatrix K * scaledPnpOperator K A γ * (nlmSqrtDegreeMatrix K)⁻¹ =
        pnpOperator (nlmSymNormalizedKernel K) (A * nlmInvSqrtDegreeMatrix K) γ := by
    rw [inv_nlmSqrtDegreeMatrix_eq hd, nlmSqrtDegreeMatrix_mul_scaledPnpOperator_mul_invSqrt hd]
  have hγ' : γ ∈ Set.Ioo 0 (1 / gramMaxEigenvalue (A * nlmInvSqrtDegreeMatrix K)) := by
    rwa [← scaledGramMaxEigenvalue_eq_gramMaxEigenvalue]
  rw [← complexSpectrum_conj_isUnit (isUnit_nlmSqrtDegreeMatrix hd) (scaledPnpOperator K A γ),
    hsim]
  exact complexSpectrum_pnpOperator_subset_Ico_of_mem_Ioo
    (isSymm_nlmSymNormalizedKernel hK_psd.isHermitian.isSymm)
    (isAdmissibleDenoiser_nlmSymNormalizedKernel hK_psd hK_irr hK_diag hA)
    hγ'

/-- One-step affine representation of `alphaScaledPnpFistaX` for quadratic loss under positive
row degrees: `x_{k+1} = P_\gamma y_k + \gamma W_{\mathrm{NLM}} D⁻¹ Aᵀ b`. -/
theorem alphaScaledPnpFistaX_succ_quadLoss {m n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hd : ∀ i, 0 < nlmDegreeVec K i) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ) (α : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ (k + 1) =
      Matrix.toEuclideanLin (scaledPnpOperator K A γ)
          (alphaScaledPnpFistaY (quadLoss A b) K γ α x₀ k) +
        γ • Matrix.toEuclideanLin (nlmDenoiser K * (nlmDegreeMatrix K)⁻¹ * Aᵀ) b := by
  rw [alphaScaledPnpFistaX_succ, weightedGradient_quadLoss (posDef_nlmDegreeMatrix hd),
    toEuclideanLin_scaledPnpOperator]
  simp only [map_sub, map_smul, toEuclideanLin_mul_apply]
  module

/-- Two-step affine recurrence for `alphaScaledPnpFistaX` on quadratic loss under positive row
degrees. -/
theorem alphaScaledPnpFistaX_succ_succ_quadLoss {m n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hd : ∀ i, 0 < nlmDegreeVec K i) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ) (α : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ (k + 2) =
      (1 + α k) • Matrix.toEuclideanLin (scaledPnpOperator K A γ)
          (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ (k + 1)) -
        α k • Matrix.toEuclideanLin (scaledPnpOperator K A γ)
          (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ k) +
        γ • Matrix.toEuclideanLin (nlmDenoiser K * (nlmDegreeMatrix K)⁻¹ * Aᵀ) b := by
  rw [alphaScaledPnpFistaX_succ_quadLoss hd, alphaScaledPnpFistaY_succ, map_add, map_smul, map_sub]
  have hlin :
      Matrix.toEuclideanLin (scaledPnpOperator K A γ)
          (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ (k + 1)) +
        α k • (Matrix.toEuclideanLin (scaledPnpOperator K A γ)
            (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ (k + 1)) -
          Matrix.toEuclideanLin (scaledPnpOperator K A γ)
            (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ k)) =
      (1 + α k) • Matrix.toEuclideanLin (scaledPnpOperator K A γ)
          (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ (k + 1)) -
        α k • Matrix.toEuclideanLin (scaledPnpOperator K A γ)
          (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ k) := by
    module
  rw [hlin]

/-- Exact `2n`-dimensional affine companion-orbit representation for `α`-`scaled-PnP-FISTA` on
quadratic loss under positive row degrees. -/
theorem pairBlockVec_alphaScaledPnpFistaX_eq_affineOrbit {m n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hd : ∀ i, 0 < nlmDegreeVec K i) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ) (α : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pairBlockVec (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ (k + 1))
        (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ k) =
      affineOrbit (fun j ↦ alphaCompanionMatrix (α j) (scaledPnpOperator K A γ))
        (pairBlockVec
          (γ • Matrix.toEuclideanLin (nlmDenoiser K * (nlmDegreeMatrix K)⁻¹ * Aᵀ) b) 0)
        (pairBlockVec (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ 1) x₀) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [affineOrbit_succ, ← ih, toEuclideanLin_alphaCompanionMatrix_pairBlockVec,
      ← pairBlockVec_add, add_zero, alphaScaledPnpFistaX_succ_succ_quadLoss hd]

private theorem existsUnique_fixed_of_complexSpectrum_subset_Ico {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : complexSpectrum P ⊆ Complex.ofReal '' Set.Ico 0 1)
    (q : EuclideanSpace ℝ (Fin n)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), (1 - Matrix.toEuclideanLin P) xStar = q := by
  have hρ : realSpectralRadius P < 1 := realSpectralRadius_lt_one_of_complexSpectrum_subset_Ico hP
  obtain ⟨u, hu⟩ := isUnit_one_sub_toEuclideanLin_of_realSpectralRadius_lt_one hρ
  let xStar : EuclideanSpace ℝ (Fin n) := (↑u⁻¹ : Module.End ℝ (EuclideanSpace ℝ (Fin n))) q
  have hxStar : (1 - Matrix.toEuclideanLin P) xStar = q := by
    rw [← hu]
    change (↑(u * u⁻¹) : Module.End ℝ (EuclideanSpace ℝ (Fin n))) q = q
    rw [mul_inv_cancel u]
    rfl
  refine ⟨xStar, hxStar, fun y hy ↦ ?_⟩
  rw [← hu] at hy
  calc y = (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n))) y := rfl
    _ = (↑(u⁻¹ * u) : Module.End ℝ (EuclideanSpace ℝ (Fin n))) y := by rw [inv_mul_cancel u]; rfl
    _ = (↑u⁻¹ : Module.End ℝ (EuclideanSpace ℝ (Fin n))) ((↑u : Module.End ℝ _) y) := rfl
    _ = xStar := by rw [hy]

private theorem common_fixed_pairBlockVec {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {q xStar : EuclideanSpace ℝ (Fin n)} (α : ℕ → ℝ)
    (hx : (1 - Matrix.toEuclideanLin P) xStar = q) (k : ℕ) :
    Matrix.toEuclideanLin (alphaCompanionMatrix (α k) P) (pairBlockVec xStar xStar) +
        pairBlockVec q 0 =
      pairBlockVec xStar xStar := by
  have hPx : Matrix.toEuclideanLin P xStar + q = xStar := by
    have h1 : (1 : Module.End ℝ (EuclideanSpace ℝ (Fin n))) xStar = xStar := rfl
    rw [← hx, LinearMap.sub_apply, h1]
    abel
  rw [toEuclideanLin_alphaCompanionMatrix_pairBlockVec, ← pairBlockVec_add, add_zero]
  have hfst : ((1 + α k) • Matrix.toEuclideanLin P xStar -
      α k • Matrix.toEuclideanLin P xStar) + q = xStar := by
    calc ((1 + α k) • Matrix.toEuclideanLin P xStar -
          α k • Matrix.toEuclideanLin P xStar) + q
        = Matrix.toEuclideanLin P xStar + q := by module
      _ = xStar := hPx
  rw [hfst]

/-- Explicit fixed-point characterization and global linear convergence of `α`-`scaled-PnP-FISTA`
on quadratic loss when `α k → 1` and `γ ∈ (0, 1 / scaledGramMaxEigenvalue K A)`. -/
theorem convergesLinearlyTo_alphaScaledPnpFista {m n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ} {α : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hA : IsImagingForwardOp A)
    (hα : Filter.Tendsto α Filter.atTop (𝓝 1))
    (hγ : γ ∈ Set.Ioo 0 (1 / scaledGramMaxEigenvalue K A))
    (hxStar : (1 - Matrix.toEuclideanLin (scaledPnpOperator K A γ)) xStar =
      γ • Matrix.toEuclideanLin (nlmDenoiser K * (nlmDegreeMatrix K)⁻¹ * Aᵀ) b) :
    ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀) xStar := by
  have hd : ∀ i, 0 < nlmDegreeVec K i := nlmDegreeVec_pos hK_irr hK_diag
  have hP := complexSpectrum_scaledPnpOperator_subset_Ico hK_psd hK_irr hK_diag hA hγ
  have hρ : realSpectralRadius (fistaCompanionMatrix (scaledPnpOperator K A γ)) < 1 :=
    realSpectralRadius_fistaCompanionMatrix_lt_one hP
  have hlim := tendsto_alphaCompanionMatrix (scaledPnpOperator K A γ) hα
  have hconv_orbit := (convergesLinearlyTo_affineOrbit_of_forall_fixed hρ hlim
    (common_fixed_pairBlockVec α hxStar)).2
  intro x₀
  let z₀ := pairBlockVec (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ 1) x₀
  have hfst := (hconv_orbit z₀).fstBlockVec
  have hshift : (fun k ↦ alphaScaledPnpFistaX (quadLoss A b) K γ α x₀ (k + 1)) =
      fun k ↦ fstBlockVec
        (affineOrbit (fun j ↦ alphaCompanionMatrix (α j) (scaledPnpOperator K A γ))
          (pairBlockVec
            (γ • Matrix.toEuclideanLin (nlmDenoiser K * (nlmDegreeMatrix K)⁻¹ * Aᵀ) b) 0)
          z₀ k) := by
    funext k
    rw [← pairBlockVec_alphaScaledPnpFistaX_eq_affineOrbit hd A b γ α x₀ k,
      fstBlockVec_pairBlockVec]
  rw [← hshift] at hfst
  exact (convergesLinearlyTo_shift_iff 1).mp hfst

/-- Combined existence, fixed-point equation, and global linear convergence for
`α`-`scaled-PnP-FISTA` when `α k → 1` and `γ ∈ (0, 1 / scaledGramMaxEigenvalue K A)`. -/
theorem existsUnique_eq_and_convergesLinearlyTo_alphaScaledPnpFista {m n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hA : IsImagingForwardOp A) (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ} {α : ℕ → ℝ}
    (hα : Filter.Tendsto α Filter.atTop (𝓝 1))
    (hγ : γ ∈ Set.Ioo 0 (1 / scaledGramMaxEigenvalue K A)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      (1 - Matrix.toEuclideanLin (scaledPnpOperator K A γ)) xStar =
          γ • Matrix.toEuclideanLin (nlmDenoiser K * (nlmDegreeMatrix K)⁻¹ * Aᵀ) b ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          ConvergesLinearlyTo (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀) xStar := by
  have hP := complexSpectrum_scaledPnpOperator_subset_Ico hK_psd hK_irr hK_diag hA hγ
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_fixed_of_complexSpectrum_subset_Ico hP
    (γ • Matrix.toEuclideanLin (nlmDenoiser K * (nlmDegreeMatrix K)⁻¹ * Aᵀ) b)
  have hconv := convergesLinearlyTo_alphaScaledPnpFista b hK_psd hK_irr hK_diag hA hα hγ hxStar
  exact ⟨xStar, ⟨hxStar, hconv⟩, fun _ hy ↦ (hy.2 0).unique (hconv 0)⟩

/-- Global linear convergence of `α`-`scaled-PnP-FISTA` to a unique limit for any momentum schedule
`α k → 1` and step size `γ ∈ (0, 1 / scaledGramMaxEigenvalue K A)`. -/
theorem existsUnique_convergesLinearlyTo_alphaScaledPnpFista {m n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hA : IsImagingForwardOp A) (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ} {α : ℕ → ℝ}
    (hα : Filter.Tendsto α Filter.atTop (𝓝 1))
    (hγ : γ ∈ Set.Ioo 0 (1 / scaledGramMaxEigenvalue K A)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (alphaScaledPnpFistaX (quadLoss A b) K γ α x₀) xStar := by
  obtain ⟨xStar, ⟨_, hconv⟩, _⟩ :=
    existsUnique_eq_and_convergesLinearlyTo_alphaScaledPnpFista hK_psd hK_irr hK_diag hA b hα hγ
  exact ⟨xStar, hconv, fun _ hy ↦ (hy 0).unique (hconv 0)⟩

/-- Explicit fixed-point equation `(I - P_\gamma) x^* = \gamma W_{\mathrm{NLM}} D⁻¹ Aᵀ b` and
global linear convergence of `scaled-PnP-FISTA` for inpainting, deblurring, or superresolution with
the nonsymmetric `NLM` kernel denoiser. -/
theorem existsUnique_eq_and_convergesLinearlyTo_scaledPnpFista {m n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hA : IsImagingForwardOp A) (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo 0 (1 / scaledGramMaxEigenvalue K A)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      (1 - Matrix.toEuclideanLin (scaledPnpOperator K A γ)) xStar =
          γ • Matrix.toEuclideanLin (nlmDenoiser K * (nlmDegreeMatrix K)⁻¹ * Aᵀ) b ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          ConvergesLinearlyTo (scaledPnpFistaX (quadLoss A b) K γ x₀) xStar := by
  simpa only [scaledPnpFistaX_def] using
    existsUnique_eq_and_convergesLinearlyTo_alphaScaledPnpFista
      hK_psd hK_irr hK_diag hA b tendsto_fistaAlpha_one hγ

/-- Global linear convergence of `scaled-PnP-FISTA` to a unique reconstruction when regularizing
inpainting, deblurring, or superresolution with the nonsymmetric `NLM` kernel denoiser for any step
size `\gamma \in (0, 1 / \lambda_{\max}(D^{-1/2} A^\top A D^{-1/2}))`. -/
theorem existsUnique_convergesLinearlyTo_scaledPnpFista {m n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hA : IsImagingForwardOp A) (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo 0 (1 / scaledGramMaxEigenvalue K A)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (scaledPnpFistaX (quadLoss A b) K γ x₀) xStar := by
  simpa only [scaledPnpFistaX_def] using
    existsUnique_convergesLinearlyTo_alphaScaledPnpFista
      hK_psd hK_irr hK_diag hA b tendsto_fistaAlpha_one hγ

/-! ### Degree Lower-Bound Step-Size Comparison (D_{ii} ≥ 1) -/

/-- When every row degree satisfies `1 ≤ nlmDegreeVec K i`, the scaled Gram spectral bound is at
most the unscaled Gram spectral bound:
`\lambda_{\max}(D^{-1/2} A^\top A D^{-1/2}) \le \lambda_{\max}(A^\top A)`. -/
theorem scaledGramMaxEigenvalue_le_gramMaxEigenvalue {m n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hd1 : ∀ i, 1 ≤ nlmDegreeVec K i) (A : Matrix (Fin m) (Fin n) ℝ) :
    scaledGramMaxEigenvalue K A ≤ gramMaxEigenvalue A := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [scaledGramMaxEigenvalue_def, gramMaxEigenvalue_def, symmMaxEigenvalue_def]
  · have : NeZero n := ⟨hn⟩
    rw [scaledGramMaxEigenvalue_eq_gramMaxEigenvalue]
    let B : Matrix (Fin m) (Fin n) ℝ := A * nlmInvSqrtDegreeMatrix K
    have hBH : (Bᵀ * B).IsHermitian := isHermitian_transpose_mul_self B
    obtain ⟨i, hi⟩ := symmMaxEigenvalue_mem_range_eigenvalues (Bᵀ * B) hBH
    rw [gramMaxEigenvalue_def, ← hi]
    let u : EuclideanSpace ℝ (Fin n) := hBH.eigenvectorBasis i
    have hu_norm : ‖u‖ = 1 := hBH.eigenvectorBasis.orthonormal.1 i
    have heig : hBH.eigenvalues i = ‖Matrix.toEuclideanLin B u‖ ^ 2 := by
      rw [hBH.eigenvalues_eq i, norm_toEuclideanLin_sq_eq_inner_gram, PiLp.inner_apply]
      change RCLike.re (star u.ofLp ⬝ᵥ ((Bᵀ * B) *ᵥ u.ofLp)) =
        ((Bᵀ * B) *ᵥ u.ofLp) ⬝ᵥ u.ofLp
      rw [star_trivial, RCLike.re_to_real, dotProduct_comm]
    let w : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin (nlmInvSqrtDegreeMatrix K) u
    have hBu : Matrix.toEuclideanLin B u = Matrix.toEuclideanLin A w :=
      toEuclideanLin_mul_apply A (nlmInvSqrtDegreeMatrix K) u
    have hw_le : ‖w‖ ^ 2 ≤ 1 := by
      have hu_sq : ∑ j : Fin n, ‖u.ofLp j‖ ^ 2 = 1 := by
        rw [← PiLp.norm_sq_eq_of_L2, hu_norm, one_pow]
      rw [PiLp.norm_sq_eq_of_L2, ← hu_sq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcoord : w.ofLp j = (Real.sqrt (nlmDegreeVec K j))⁻¹ * u.ofLp j := by
        change (nlmInvSqrtDegreeMatrix K *ᵥ u.ofLp) j = _
        rw [nlmInvSqrtDegreeMatrix_def, Matrix.mulVec_diagonal]
      have hinv_nn : 0 ≤ (Real.sqrt (nlmDegreeVec K j))⁻¹ :=
        inv_nonneg.mpr (Real.sqrt_nonneg _)
      have hinv_le : (Real.sqrt (nlmDegreeVec K j))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (hd1 j))
      have hsq_le : ((Real.sqrt (nlmDegreeVec K j))⁻¹) ^ 2 ≤ 1 := by
        nlinarith
      rw [hcoord, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ‖u.ofLp j‖]
    calc hBH.eigenvalues i = ‖Matrix.toEuclideanLin A w‖ ^ 2 := by rw [heig, hBu]
      _ ≤ gramMaxEigenvalue A * ‖w‖ ^ 2 := norm_toEuclideanLin_sq_le_gramMaxEigenvalue A w
      _ ≤ gramMaxEigenvalue A * 1 :=
          mul_le_mul_of_nonneg_left hw_le (gramMaxEigenvalue_nonneg A)
      _ = symmMaxEigenvalue (Aᵀ * A) (isHermitian_transpose_mul_self A) := by
          rw [mul_one, gramMaxEigenvalue_def]

/-- When `1 ≤ nlmDegreeVec K i` for all `i`, the `D`-independent step-size interval
`(0, 1 / \lambda_{\max}(A^\top A))` is contained in
`(0, 1 / \lambda_{\max}(D^{-1/2} A^\top A D^{-1/2}))`. -/
theorem Ioo_inv_gramMaxEigenvalue_subset_scaled {m n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hd1 : ∀ i, 1 ≤ nlmDegreeVec K i) (hA : IsImagingForwardOp A) :
    Set.Ioo 0 (1 / gramMaxEigenvalue A) ⊆ Set.Ioo 0 (1 / scaledGramMaxEigenvalue K A) := by
  have hpos := scaledGramMaxEigenvalue_pos hK_irr hK_diag hA
  have hle := scaledGramMaxEigenvalue_le_gramMaxEigenvalue hd1 A
  exact Set.Ioo_subset_Ioo_right (one_div_le_one_div_of_le hpos hle)

/-- When `1 ≤ nlmDegreeVec K i` for all `i`, `scaled-PnP-FISTA` converges globally and linearly to
a unique reconstruction for every `D`-independent step size
`\gamma \in (0, 1 / \lambda_{\max}(A^\top A))`. -/
theorem existsUnique_convergesLinearlyTo_scaledPnpFista_of_one_le_degree {m n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hK_psd : K.PosSemidef) (hK_irr : K.IsIrreducible) (hK_diag : ∀ i, 0 < K i i)
    (hd1 : ∀ i, 1 ≤ nlmDegreeVec K i)
    (hA : IsImagingForwardOp A) (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo 0 (1 / gramMaxEigenvalue A)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), ∀ x₀ : EuclideanSpace ℝ (Fin n),
      ConvergesLinearlyTo (scaledPnpFistaX (quadLoss A b) K γ x₀) xStar :=
  existsUnique_convergesLinearlyTo_scaledPnpFista hK_psd hK_irr hK_diag hA b
    (Ioo_inv_gramMaxEigenvalue_subset_scaled hK_irr hK_diag hd1 hA hγ)

/-! ### Joint Intended-Domain Non-Vacuity Benchmark on a 4-Pixel (2 × 2) Image Grid -/

/-- Four distinct, non-constant `2`-dimensional guide patches `(0, 0)`, `(1, 0)`, `(0, 2)`, and
`(5, 5)` on a `2 × 2` (`n = 4`) pixel grid with asymmetric pairwise distances. -/
noncomputable def benchmarkPatches4 : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then 1 else 0)
  | ⟨2, _⟩ => WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then 0 else 2)
  | ⟨3, _⟩ => WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then 5 else 5)

/-- Characterization of `benchmarkPatches4` on each of the four pixels. -/
theorem benchmarkPatches4_def (i : Fin 4) :
    benchmarkPatches4 i =
      match i with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then 1 else 0)
      | ⟨2, _⟩ => WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then 0 else 2)
      | ⟨3, _⟩ => WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then 5 else 5) := by
  fin_cases i <;> rfl

/-- Concrete `4 × 4` Gaussian `NLM` kernel matrix on `benchmarkPatches4` with unit bandwidth
`\sigma = 1` and all-ones spatial window `Matrix.of fun _ _ ↦ 1`. -/
noncomputable def benchmarkKernel4 : Matrix (Fin 4) (Fin 4) ℝ :=
  gaussianNlmKernel benchmarkPatches4 1 (Matrix.of fun _ _ ↦ 1)

/-- Definitional characterization of `benchmarkKernel4`. -/
theorem benchmarkKernel4_def :
    benchmarkKernel4 = gaussianNlmKernel benchmarkPatches4 1 (Matrix.of fun _ _ ↦ 1) := rfl

/-- Concrete `2 × 4` pixel-sampling inpainting operator observing pixels `0` and `3` of the
`4`-pixel image. -/
def benchmarkInpainting4 : Matrix (Fin 2) (Fin 4) ℝ :=
  pixelSamplingMatrix (fun r : Fin 2 ↦ if r = 0 then 0 else 3)

/-- Definitional characterization of `benchmarkInpainting4`. -/
theorem benchmarkInpainting4_def :
    benchmarkInpainting4 = pixelSamplingMatrix (fun r : Fin 2 ↦ if r = 0 then 0 else 3) := rfl

/-- Nonnegative `2 × 2` circular-convolution lowpass blur kernel on `Fin 2 × Fin 2` with center
weight `1 / 2` and neighbor weights `1 / 6`. -/
noncomputable def benchmarkBlurKernel2x2 (g : Fin 2 × Fin 2) : ℝ :=
  if g = (0, 0) then 1 / 2 else 1 / 6

/-- Definitional characterization of `benchmarkBlurKernel2x2`. -/
theorem benchmarkBlurKernel2x2_def (g : Fin 2 × Fin 2) :
    benchmarkBlurKernel2x2 g = if g = (0, 0) then 1 / 2 else 1 / 6 := rfl

/-- Concrete `4 × 4` group-convolution deblurring operator on the `2 × 2` image grid
`Fin 4 ≃ Fin 2 × Fin 2`. -/
noncomputable def benchmarkDeblurring4 : Matrix (Fin 4) (Fin 4) ℝ :=
  convBlurMatrix (finProdFinEquiv (m := 2) (n := 2)).symm benchmarkBlurKernel2x2

/-- Definitional characterization of `benchmarkDeblurring4`. -/
theorem benchmarkDeblurring4_def :
    benchmarkDeblurring4 =
      convBlurMatrix (finProdFinEquiv (m := 2) (n := 2)).symm benchmarkBlurKernel2x2 := rfl

/-- Concrete `2 × 4` `2×`-superresolution operator composing `2×` pixel downsampling with the
`2 × 2` convolutional lowpass blur `benchmarkDeblurring4`. -/
noncomputable def benchmarkSuperres4 : Matrix (Fin 2) (Fin 4) ℝ :=
  pixelSamplingMatrix (fun r : Fin 2 ↦ if r = 0 then 0 else 2) *
    convBlurMatrix (finProdFinEquiv (m := 2) (n := 2)).symm benchmarkBlurKernel2x2

/-- Definitional characterization of `benchmarkSuperres4`. -/
theorem benchmarkSuperres4_def :
    benchmarkSuperres4 =
      pixelSamplingMatrix (fun r : Fin 2 ↦ if r = 0 then 0 else 2) *
        convBlurMatrix (finProdFinEquiv (m := 2) (n := 2)).symm benchmarkBlurKernel2x2 := rfl

private theorem allOnesWindow4_properties :
    (Matrix.of fun (_ _ : Fin 4) ↦ (1 : ℝ)).PosSemidef ∧
      (Matrix.of fun (_ _ : Fin 4) ↦ (1 : ℝ)).IsIrreducible ∧
      ∀ i : Fin 4, 0 < (Matrix.of fun (_ _ : Fin 4) ↦ (1 : ℝ)) i i := by
  let v : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ _ ↦ 1
  have hv : vᴴ * v = Matrix.of fun (_ _ : Fin 4) ↦ (1 : ℝ) := by
    ext i j
    simp [v, Matrix.mul_apply]
  refine ⟨hv ▸ Matrix.posSemidef_conjTranspose_mul_self v, ⟨fun _ _ ↦ zero_le_one, fun i j ↦ ?_⟩,
    fun _ ↦ zero_lt_one⟩
  exact ⟨@Quiver.Path.cons _ (Matrix.toQuiver (Matrix.of fun (_ _ : Fin 4) ↦ (1 : ℝ))) i i j
    (@Quiver.Path.nil _ (Matrix.toQuiver (Matrix.of fun (_ _ : Fin 4) ↦ (1 : ℝ))) i)
    (PLift.up zero_lt_one), Nat.zero_lt_one⟩

private theorem norm_sq_benchmarkPatches4_sub (i j : Fin 4) :
    ‖benchmarkPatches4 i - benchmarkPatches4 j‖ ^ 2 =
      ((benchmarkPatches4 i).ofLp 0 - (benchmarkPatches4 j).ofLp 0) ^ 2 +
        ((benchmarkPatches4 i).ofLp 1 - (benchmarkPatches4 j).ofLp 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem benchmarkKernel4_nondegenerate :
    benchmarkKernel4.PosSemidef ∧
      benchmarkKernel4.IsIrreducible ∧
      (∀ i : Fin 4, 0 < benchmarkKernel4 i i) ∧
      (∀ i : Fin 4, 1 ≤ nlmDegreeVec benchmarkKernel4 i) ∧
      benchmarkKernel4 0 1 ≠ 0 ∧
      benchmarkKernel4 0 1 ≠ benchmarkKernel4 0 2 ∧
      ¬ (nlmDenoiser benchmarkKernel4).IsSymm := by
  obtain ⟨hH_psd, hH_irr, hH_diag⟩ := allOnesWindow4_properties
  obtain ⟨hK_psd, hK_irr, hK_diag⟩ :=
    gaussianNlmKernel_properties benchmarkPatches4 zero_lt_one hH_psd hH_irr hH_diag
  have hd1 : ∀ i : Fin 4, 1 ≤ nlmDegreeVec benchmarkKernel4 i := fun i ↦ by
    rw [nlmDegreeVec_apply]
    have hii : benchmarkKernel4 i i = 1 := by
      simp [benchmarkKernel4]
    exact hii ▸ Finset.single_le_sum (fun j _ ↦ hK_irr.nonneg i j) (Finset.mem_univ i)
  have h01_val : benchmarkKernel4 0 1 = Real.exp (- 1 / 2) := by
    simp only [benchmarkKernel4, gaussianNlmKernel_apply, Matrix.of_apply, mul_one]
    congr 1
    rw [norm_sq_benchmarkPatches4_sub]
    norm_num [benchmarkPatches4]
  have h02_val : benchmarkKernel4 0 2 = Real.exp (- 2) := by
    simp only [benchmarkKernel4, gaussianNlmKernel_apply, Matrix.of_apply, mul_one]
    congr 1
    rw [norm_sq_benchmarkPatches4_sub]
    norm_num [benchmarkPatches4]
  have h01_ne_zero : benchmarkKernel4 0 1 ≠ 0 := by
    rw [h01_val]
    exact (Real.exp_pos _).ne'
  have h01_ne_02 : benchmarkKernel4 0 1 ≠ benchmarkKernel4 0 2 := by
    rw [h01_val, h02_val]
    exact (Real.exp_lt_exp.mpr (by norm_num)).ne'
  have hnot_symm : ¬ (nlmDenoiser benchmarkKernel4).IsSymm := by
    intro hsymm
    have hd : ∀ i : Fin 4, 0 < nlmDegreeVec benchmarkKernel4 i :=
      nlmDegreeVec_pos hK_irr hK_diag
    have heq := (hsymm.apply 0 3).symm
    rw [nlmDenoiser_apply hd, nlmDenoiser_apply hd, benchmarkKernel4.isHermitian_iff_isSymm.mp
      hK_psd.isHermitian |>.apply 0 3] at heq
    have h03_pos : 0 < benchmarkKernel4 0 3 := by
      simp only [benchmarkKernel4, gaussianNlmKernel_apply, Matrix.of_apply, mul_one]
      exact Real.exp_pos _
    have hd_eq : nlmDegreeVec benchmarkKernel4 0 = nlmDegreeVec benchmarkKernel4 3 := by
      have hmul := (div_eq_div_iff (hd 0).ne' (hd 3).ne').mp heq
      exact mul_left_cancel₀ h03_pos.ne' (by linarith)
    have hd0_expand : nlmDegreeVec benchmarkKernel4 0 =
        1 + Real.exp (- 1 / 2) + Real.exp (- 2) + Real.exp (- 25) := by
      rw [nlmDegreeVec_apply, Fin.sum_univ_four]
      simp only [benchmarkKernel4, gaussianNlmKernel_apply, Matrix.of_apply, mul_one,
        norm_sq_benchmarkPatches4_sub]
      norm_num [benchmarkPatches4]
    have hd3_expand : nlmDegreeVec benchmarkKernel4 3 =
        Real.exp (- 25) + Real.exp (- 41 / 2) + Real.exp (- 17) + 1 := by
      rw [nlmDegreeVec_apply, Fin.sum_univ_four]
      simp only [benchmarkKernel4, gaussianNlmKernel_apply, Matrix.of_apply, mul_one,
        norm_sq_benchmarkPatches4_sub]
      norm_num [benchmarkPatches4]
    have hlt1 : Real.exp (- 41 / 2) < Real.exp (- 1 / 2) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hlt2 : Real.exp (- 17) < Real.exp (- 2) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith
  exact ⟨hK_psd, hK_irr, hK_diag, hd1, h01_ne_zero, h01_ne_02, hnot_symm⟩

private theorem benchmarkForwardOps4_valid :
    IsInpaintingOp benchmarkInpainting4 ∧
      IsDeblurringOp benchmarkDeblurring4 ∧
      IsSuperresolutionOp benchmarkSuperres4 ∧
      IsImagingForwardOp benchmarkInpainting4 ∧
      IsImagingForwardOp benchmarkDeblurring4 ∧
      IsImagingForwardOp benchmarkSuperres4 := by
  have hinp : IsInpaintingOp benchmarkInpainting4 :=
    isInpaintingOp_pixelSamplingMatrix (by omega) _
  have hh_nn : ∀ g : Fin 2 × Fin 2, 0 ≤ benchmarkBlurKernel2x2 g := fun g ↦ by
    unfold benchmarkBlurKernel2x2
    split_ifs <;> norm_num
  have hh_ne : benchmarkBlurKernel2x2 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 (0, 0)
    simp [benchmarkBlurKernel2x2] at h00
  have hdeb : IsDeblurringOp benchmarkDeblurring4 :=
    isDeblurringOp_convBlurMatrix (finProdFinEquiv (m := 2) (n := 2)).symm hh_nn hh_ne
  have hsr : IsSuperresolutionOp benchmarkSuperres4 :=
    ⟨Fin 2 × Fin 2, inferInstance, inferInstance,
      (finProdFinEquiv (m := 2) (n := 2)).symm,
      benchmarkBlurKernel2x2, fun r ↦ if r = 0 then 0 else 2, by omega, hh_nn, hh_ne, rfl⟩
  exact ⟨hinp, hdeb, hsr, Or.inl hinp, Or.inr (Or.inl ⟨rfl, hdeb⟩), Or.inr (Or.inr hsr)⟩

private theorem half_inv_mem_Ioo {L : ℝ} (hL : 0 < L) :
    1 / (2 * L) ∈ Set.Ioo 0 (1 / L) := by
  refine ⟨by positivity, ?_⟩
  exact one_div_lt_one_div_of_lt hL (by linarith)

/-- Joint intended-domain non-vacuity theorem on the `4`-pixel (`2 × 2` image grid) benchmark:
`benchmarkKernel4` (a non-diagonal, non-constant Gaussian `NLM` kernel whose `nlmDenoiser` is
genuinely nonsymmetric and whose row degrees satisfy `D_{ii} \ge 1`) and the three concrete imaging
forward operators `benchmarkInpainting4`, `benchmarkDeblurring4`, and `benchmarkSuperres4`
simultaneously satisfy all standing hypotheses and conclusions of the kernel denoiser,
admissibility, `PnP-FISTA`, `RED-APG`, and `scaled-PnP-FISTA` convergence results with explicit
positive step sizes. -/
theorem intendedDomain_nonvacuity_benchmark4
    (b₂ : EuclideanSpace ℝ (Fin 2)) (b₄ : EuclideanSpace ℝ (Fin 4)) :
    benchmarkKernel4.PosSemidef ∧
      benchmarkKernel4.IsIrreducible ∧
      (∀ i : Fin 4, 0 < benchmarkKernel4 i i) ∧
      (∀ i : Fin 4, 1 ≤ nlmDegreeVec benchmarkKernel4 i) ∧
      benchmarkKernel4 0 1 ≠ 0 ∧
      benchmarkKernel4 0 1 ≠ benchmarkKernel4 0 2 ∧
      ¬ (nlmDenoiser benchmarkKernel4).IsSymm ∧
      (dsgNlmDenoiser benchmarkKernel4).IsSymm ∧
      nlmDenoiser benchmarkKernel4 ∈ Matrix.rowStochastic ℝ (Fin 4) ∧
      dsgNlmDenoiser benchmarkKernel4 ∈ Matrix.rowStochastic ℝ (Fin 4) ∧
      IsInpaintingOp benchmarkInpainting4 ∧
      IsDeblurringOp benchmarkDeblurring4 ∧
      IsSuperresolutionOp benchmarkSuperres4 ∧
      IsAdmissibleDenoiser (nlmDenoiser benchmarkKernel4) benchmarkInpainting4 ∧
      IsAdmissibleDenoiser (dsgNlmDenoiser benchmarkKernel4) benchmarkInpainting4 ∧
      IsAdmissibleDenoiser (nlmDenoiser benchmarkKernel4) benchmarkDeblurring4 ∧
      IsAdmissibleDenoiser (dsgNlmDenoiser benchmarkKernel4) benchmarkDeblurring4 ∧
      IsAdmissibleDenoiser (nlmDenoiser benchmarkKernel4) benchmarkSuperres4 ∧
      IsAdmissibleDenoiser (dsgNlmDenoiser benchmarkKernel4) benchmarkSuperres4 ∧
      1 / (2 * gramMaxEigenvalue benchmarkInpainting4) ∈
        Set.Ioo 0 (1 / gramMaxEigenvalue benchmarkInpainting4) ∧
      1 / (2 * scaledGramMaxEigenvalue benchmarkKernel4 benchmarkInpainting4) ∈
        Set.Ioo 0 (1 / scaledGramMaxEigenvalue benchmarkKernel4 benchmarkInpainting4) ∧
      1 / (2 * gramMaxEigenvalue benchmarkDeblurring4) ∈
        Set.Ioo 0 (1 / gramMaxEigenvalue benchmarkDeblurring4) ∧
      1 / (2 * scaledGramMaxEigenvalue benchmarkKernel4 benchmarkDeblurring4) ∈
        Set.Ioo 0 (1 / scaledGramMaxEigenvalue benchmarkKernel4 benchmarkDeblurring4) ∧
      1 / (2 * gramMaxEigenvalue benchmarkSuperres4) ∈
        Set.Ioo 0 (1 / gramMaxEigenvalue benchmarkSuperres4) ∧
      1 / (2 * scaledGramMaxEigenvalue benchmarkKernel4 benchmarkSuperres4) ∈
        Set.Ioo 0 (1 / scaledGramMaxEigenvalue benchmarkKernel4 benchmarkSuperres4) ∧
      (∃! xStar, ∀ x₀, ConvergesLinearlyTo
        (pnpFistaX (quadLoss benchmarkInpainting4 b₂) (dsgNlmDenoiser benchmarkKernel4)
          (1 / (2 * gramMaxEigenvalue benchmarkInpainting4)) x₀) xStar) ∧
      (∃! xStar, ∀ v₀, ConvergesLinearlyTo
        (redApgX (quadLoss benchmarkInpainting4 b₂) (dsgNlmDenoiser benchmarkKernel4) 1 2 v₀)
        xStar) ∧
      (∃! xStar, ∀ x₀, ConvergesLinearlyTo
        (scaledPnpFistaX (quadLoss benchmarkInpainting4 b₂) benchmarkKernel4
          (1 / (2 * scaledGramMaxEigenvalue benchmarkKernel4 benchmarkInpainting4)) x₀) xStar) ∧
      (∃! xStar, ∀ x₀, ConvergesLinearlyTo
        (scaledPnpFistaX (quadLoss benchmarkInpainting4 b₂) benchmarkKernel4
          (1 / (2 * gramMaxEigenvalue benchmarkInpainting4)) x₀) xStar) ∧
      (∃! xStar, ∀ x₀, ConvergesLinearlyTo
        (pnpFistaX (quadLoss benchmarkDeblurring4 b₄) (dsgNlmDenoiser benchmarkKernel4)
          (1 / (2 * gramMaxEigenvalue benchmarkDeblurring4)) x₀) xStar) ∧
      (∃! xStar, ∀ v₀, ConvergesLinearlyTo
        (redApgX (quadLoss benchmarkDeblurring4 b₄) (dsgNlmDenoiser benchmarkKernel4) 1 2 v₀)
        xStar) ∧
      (∃! xStar, ∀ x₀, ConvergesLinearlyTo
        (scaledPnpFistaX (quadLoss benchmarkDeblurring4 b₄) benchmarkKernel4
          (1 / (2 * scaledGramMaxEigenvalue benchmarkKernel4 benchmarkDeblurring4)) x₀) xStar) ∧
      (∃! xStar, ∀ x₀, ConvergesLinearlyTo
        (scaledPnpFistaX (quadLoss benchmarkDeblurring4 b₄) benchmarkKernel4
          (1 / (2 * gramMaxEigenvalue benchmarkDeblurring4)) x₀) xStar) ∧
      (∃! xStar, ∀ x₀, ConvergesLinearlyTo
        (pnpFistaX (quadLoss benchmarkSuperres4 b₂) (dsgNlmDenoiser benchmarkKernel4)
          (1 / (2 * gramMaxEigenvalue benchmarkSuperres4)) x₀) xStar) ∧
      (∃! xStar, ∀ v₀, ConvergesLinearlyTo
        (redApgX (quadLoss benchmarkSuperres4 b₂) (dsgNlmDenoiser benchmarkKernel4) 1 2 v₀)
        xStar) ∧
      (∃! xStar, ∀ x₀, ConvergesLinearlyTo
        (scaledPnpFistaX (quadLoss benchmarkSuperres4 b₂) benchmarkKernel4
          (1 / (2 * scaledGramMaxEigenvalue benchmarkKernel4 benchmarkSuperres4)) x₀) xStar) ∧
      (∃! xStar, ∀ x₀, ConvergesLinearlyTo
        (scaledPnpFistaX (quadLoss benchmarkSuperres4 b₂) benchmarkKernel4
          (1 / (2 * gramMaxEigenvalue benchmarkSuperres4)) x₀) xStar) := by
  obtain ⟨hK_psd, hK_irr, hK_diag, hd1, h01_ne, h01_02, hnot_symm⟩ :=
    benchmarkKernel4_nondegenerate
  obtain ⟨hinp, hdeb, hsr, hA_inp, hA_deb, hA_sr⟩ := benchmarkForwardOps4_valid
  obtain ⟨_, _, hW_stoch, hWs_stoch, _, _, _, _⟩ :=
    kernelDenoiser_properties hK_psd hK_irr hK_diag
  have hdsg_symm : (dsgNlmDenoiser benchmarkKernel4).IsSymm :=
    isSymm_dsgNlmDenoiser hK_psd.isHermitian.isSymm
  have hγ_inp := half_inv_mem_Ioo (gramMaxEigenvalue_pos_of_isImagingForwardOp hA_inp)
  have hγ_inp_sc := half_inv_mem_Ioo (scaledGramMaxEigenvalue_pos hK_irr hK_diag hA_inp)
  have hγ_deb := half_inv_mem_Ioo (gramMaxEigenvalue_pos_of_isImagingForwardOp hA_deb)
  have hγ_deb_sc := half_inv_mem_Ioo (scaledGramMaxEigenvalue_pos hK_irr hK_diag hA_deb)
  have hγ_sr := half_inv_mem_Ioo (gramMaxEigenvalue_pos_of_isImagingForwardOp hA_sr)
  have hγ_sr_sc := half_inv_mem_Ioo (scaledGramMaxEigenvalue_pos hK_irr hK_diag hA_sr)
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h2 : (1 : ℝ) ≤ 2 := by norm_num
  exact ⟨hK_psd, hK_irr, hK_diag, hd1, h01_ne, h01_02, hnot_symm, hdsg_symm,
    hW_stoch, hWs_stoch, hinp, hdeb, hsr,
    isAdmissibleDenoiser_nlmDenoiser hK_psd hK_irr hK_diag hA_inp,
    isAdmissibleDenoiser_dsgNlmDenoiser hK_psd hK_irr hK_diag hA_inp,
    isAdmissibleDenoiser_nlmDenoiser hK_psd hK_irr hK_diag hA_deb,
    isAdmissibleDenoiser_dsgNlmDenoiser hK_psd hK_irr hK_diag hA_deb,
    isAdmissibleDenoiser_nlmDenoiser hK_psd hK_irr hK_diag hA_sr,
    isAdmissibleDenoiser_dsgNlmDenoiser hK_psd hK_irr hK_diag hA_sr,
    hγ_inp, hγ_inp_sc, hγ_deb, hγ_deb_sc, hγ_sr, hγ_sr_sc,
    existsUnique_convergesLinearlyTo_pnpFista_dsgNlm hK_psd hK_irr hK_diag hA_inp b₂ hγ_inp,
    existsUnique_convergesLinearlyTo_redApg_dsgNlm hK_psd hK_irr hK_diag hA_inp b₂ h1 h2,
    existsUnique_convergesLinearlyTo_scaledPnpFista hK_psd hK_irr hK_diag hA_inp b₂ hγ_inp_sc,
    existsUnique_convergesLinearlyTo_scaledPnpFista_of_one_le_degree
      hK_psd hK_irr hK_diag hd1 hA_inp b₂ hγ_inp,
    existsUnique_convergesLinearlyTo_pnpFista_dsgNlm hK_psd hK_irr hK_diag hA_deb b₄ hγ_deb,
    existsUnique_convergesLinearlyTo_redApg_dsgNlm hK_psd hK_irr hK_diag hA_deb b₄ h1 h2,
    existsUnique_convergesLinearlyTo_scaledPnpFista hK_psd hK_irr hK_diag hA_deb b₄ hγ_deb_sc,
    existsUnique_convergesLinearlyTo_scaledPnpFista_of_one_le_degree
      hK_psd hK_irr hK_diag hd1 hA_deb b₄ hγ_deb,
    existsUnique_convergesLinearlyTo_pnpFista_dsgNlm hK_psd hK_irr hK_diag hA_sr b₂ hγ_sr,
    existsUnique_convergesLinearlyTo_redApg_dsgNlm hK_psd hK_irr hK_diag hA_sr b₂ h1 h2,
    existsUnique_convergesLinearlyTo_scaledPnpFista hK_psd hK_irr hK_diag hA_sr b₂ hγ_sr_sc,
    existsUnique_convergesLinearlyTo_scaledPnpFista_of_one_le_degree
      hK_psd hK_irr hK_diag hd1 hA_sr b₂ hγ_sr⟩

end Papers.arxiv_2411_10808
