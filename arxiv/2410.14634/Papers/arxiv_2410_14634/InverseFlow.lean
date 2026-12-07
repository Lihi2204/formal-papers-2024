module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Nagar, Girish Varma, "Parallel
   Backpropagation for Inverse of a Convolution with Application to Normalizing Flows",
   arXiv:2410.14634 (v3), https://arxiv.org/abs/2410.14634. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.InvertibleMap.NormalizingFlow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2410_14634.ConvOperator
public import Papers.arxiv_2410_14634.ParallelBackprop

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Inverse-Flow Normalizing Flow Layers and Exact Log-Likelihood

Formalizes Section 4 (Eqs. (5)–(6), unit-Jacobian `inv-conv` layers, and Sections 4.1–4.3 layer
building blocks) of Nagar and Varma (`arXiv:2410.14634v3`) on
`PaperLib.Analysis.Calculus.InvertibleMap.NormalizingFlow`, `Papers.arxiv_2410_14634.ConvOperator`,
and `Papers.arxiv_2410_14634.ParallelBackprop`.

## Main declarations

* `Papers.arxiv_2410_14634.inverseFlow_pushforward_density`,
  `Papers.arxiv_2410_14634.inverseFlow_abs_det_inv`,
  `Papers.arxiv_2410_14634.inverseFlow_logLikelihood`,
  `Papers.arxiv_2410_14634.inverseFlow_logLikelihood_stdGaussian`: normalizing flow
  change-of-variables density, inverse-Jacobian relation, and exact log-likelihood.
* `Papers.arxiv_2410_14634.invConvHomeomorph`,
  `Papers.arxiv_2410_14634.invConvHomeomorph_logLikelihood`,
  `Papers.arxiv_2410_14634.convMCFlatCLE`,
  `Papers.arxiv_2410_14634.invConvMCFlatCLE`,
  `Papers.arxiv_2410_14634.invConvMCHomeomorph`,
  `Papers.arxiv_2410_14634.invConvMCHomeomorph_logLikelihood`,
  `Papers.arxiv_2410_14634.measurePreserving_invConvHomeomorph`: single-channel and full
  `(C, C, k, k)` multi-channel unit-Jacobian inverse-convolution flow layers whose sampling pass
  evaluates `conv2D` / `conv2DMC`.
* `Papers.arxiv_2410_14634.splineScalar`, `Papers.arxiv_2410_14634.splineHomeomorph`,
  `Papers.arxiv_2410_14634.actNormHomeomorph`,
  `Papers.arxiv_2410_14634.conv1x1Homeomorph`,
  `Papers.arxiv_2410_14634.squeezeEquiv`, `Papers.arxiv_2410_14634.splitEquiv`:
  invertible activation, channel-normalization, `1 × 1` convolution, `Squeeze`, and `Split`
  building blocks of the multi-scale `Inverse-Flow` model.

## Source correspondence

* `sections/4_inverse_flow.tex` (Section 4, Eqs. (5)–(6), Sections 4.1–4.3, Fig. 3),
  in `arXiv:2410.14634v3`.

## Formalization Notes

Line 17 prints `y = f_θ(z)` while Eq. (6) and Section 4.2 use `z = f_θ(y)`; lines 38–40 and
Fig. 3 place `SplineActivation` directly after `Inv_Conv` (see `README.md#formalization-notes`).
-/

public section

open MeasureTheory Set PaperLib
open scoped BigOperators ENNReal

namespace Papers.arxiv_2410_14634

/-! ### 1. Change-of-Variables Density, Inverse Jacobian, and Log-Likelihood -/

/-- Change-of-variables pushforward density for a forward inference homeomorphism `f : y ↦ z`
whose sampling pass `f.symm : z ↦ y` pushes forward `stdGaussianPiMeasure N` to
`Analysis.pushforwardDensity (Analysis.stdGaussianPiPDFReal N) f Df`. -/
theorem inverseFlow_pushforward_density {N : ℕ} (f : (Fin N → ℝ) ≃ₜ (Fin N → ℝ))
    (Df : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
    (hf : ∀ y, HasFDerivAt f (Df y) y) :
    (Analysis.stdGaussianPiMeasure N).map f.symm =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (Analysis.pushforwardDensity (Analysis.stdGaussianPiPDFReal N) f Df y)) := by
  have hderiv : ∀ y, HasFDerivAt f.symm.symm (Df y) y := fun y ↦ by
    rw [Homeomorph.symm_symm]; exact hf y
  simpa only [Homeomorph.symm_symm] using
    Analysis.map_stdGaussianPiMeasure_eq_withDensity f.symm Df hderiv

/-- When `f` and `f.symm` are Fréchet differentiable at `y` and `f y`, their Jacobian
determinants are nonzero and satisfy `|(Df y).det| = |(Dg (f y)).det|⁻¹`. -/
theorem inverseFlow_abs_det_inv {N : ℕ} (f : (Fin N → ℝ) ≃ₜ (Fin N → ℝ))
    (Df Dg : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) {y : Fin N → ℝ}
    (hf : HasFDerivAt f (Df y) y) (hg : HasFDerivAt f.symm (Dg (f y)) (f y)) :
    (Df y).det ≠ 0 ∧ (Dg (f y)).det ≠ 0 ∧ |(Df y).det| = |(Dg (f y)).det|⁻¹ := by
  have hcomp : HasFDerivAt (fun x ↦ f.symm (f x)) ((Dg (f y)).comp (Df y)) y := hg.comp y hf
  rw [show (fun x ↦ f.symm (f x)) = id from funext fun x ↦ f.symm_apply_apply x] at hcomp
  have hmul : |(Dg (f y)).det| * |(Df y).det| = 1 := by
    rw [← Analysis.abs_det_comp, hcomp.unique (hasFDerivAt_id (𝕜 := ℝ) y)]
    simp [ContinuousLinearMap.det]
  exact ⟨abs_ne_zero.mp (right_ne_zero_of_mul_eq_one hmul),
    abs_ne_zero.mp (left_ne_zero_of_mul_eq_one hmul), eq_inv_of_mul_eq_one_right hmul⟩

/-- Exact log-likelihood identity for a forward normalizing flow map `f` when `(Df y).det ≠ 0`. -/
theorem inverseFlow_logLikelihood {N : ℕ} (f : (Fin N → ℝ) ≃ₜ (Fin N → ℝ))
    (Df : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
    {y : Fin N → ℝ} (hdet : (Df y).det ≠ 0) :
    Real.log (Analysis.pushforwardDensity (Analysis.stdGaussianPiPDFReal N) f Df y) =
      Real.log (Analysis.stdGaussianPiPDFReal N (f y)) + Real.log |(Df y).det| :=
  Analysis.log_pushforwardDensity (Analysis.stdGaussianPiPDFReal_pos N (f y)).ne' hdet

/-- Explicit standard-Gaussian quadratic log-likelihood for `inverseFlow_logLikelihood`. -/
theorem inverseFlow_logLikelihood_stdGaussian {N : ℕ} (f : (Fin N → ℝ) ≃ₜ (Fin N → ℝ))
    (Df : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))
    {y : Fin N → ℝ} (hdet : (Df y).det ≠ 0) :
    Real.log (Analysis.pushforwardDensity (Analysis.stdGaussianPiPDFReal N) f Df y) =
      -(N : ℝ) / 2 * Real.log (2 * Real.pi) - (∑ i : Fin N, (f y i) ^ 2) / 2 +
        Real.log |(Df y).det| :=
  Analysis.log_pushforwardDensity_stdGaussianPi f Df hdet

private noncomputable def diagCLM {N : ℕ} (d : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ d i • ContinuousLinearMap.proj (R := ℝ) i

private lemma det_diagCLM {N : ℕ} (d : Fin N → ℝ) : (diagCLM d).det = ∏ i : Fin N, d i := by
  have hmat : LinearMap.toMatrix' (diagCLM d : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) =
      Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change diagCLM d (Pi.single j (1 : ℝ)) i = Matrix.diagonal d i j
    by_cases hij : i = j <;> simp [diagCLM, hij]
  change LinearMap.det (diagCLM d : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) = _
  rw [← LinearMap.det_toMatrix', hmat, Matrix.det_diagonal]

private noncomputable def reindexCLE {M N : ℕ} (e : Fin M ≃ Fin N) :
    (Fin M → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x j ↦ x (e.symm j)
      invFun := fun y i ↦ y (e i)
      left_inv := fun x ↦ funext fun i ↦ by simp
      right_inv := fun y ↦ funext fun j ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma abs_det_reindex_comp {M N : ℕ} (e₁ : Fin M ≃ Fin N) (e₂ : Fin N ≃ Fin M)
    (D : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) :
    |((reindexCLE e₂ : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)).comp
      (D.comp (reindexCLE e₁ : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ)))).det| = |D.det| := by
  let L₁ := reindexCLE e₁
  let L₂ := reindexCLE e₂
  have hP : (L₂ : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)).comp (L₁ : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ)) =
      Analysis.permLayerCLM (e₂.symm.trans e₁.symm) := by
    ext x i; rfl
  have hfac : (L₂ : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)).comp
      (D.comp (L₁ : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ))) =
      ((L₂ : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)).comp (L₁ : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ))).comp
        ((L₁.symm : (Fin N → ℝ) →L[ℝ] (Fin M → ℝ)).comp
          (D.comp (L₁ : (Fin M → ℝ) →L[ℝ] (Fin N → ℝ)))) := by
    ext x i; simp [L₁, L₂, reindexCLE]
  rw [hfac, Analysis.abs_det_comp, hP, Analysis.abs_det_permLayerCLM, one_mul]
  change |LinearMap.det ((L₁.symm.toLinearEquiv : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) ∘ₗ
    (D : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) ∘ₗ
    ((L₁.symm.toLinearEquiv).symm : (Fin M → ℝ) →ₗ[ℝ] (Fin N → ℝ)))| = _
  rw [LinearMap.det_conj]

private noncomputable def blockCLM {A B N : ℕ} (e : Fin A × Fin B ≃ Fin N)
    (F : Fin B → (Fin A → ℝ) →L[ℝ] (Fin A → ℝ)) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (e.symm i).1).comp ((F (e.symm i).2).comp
      (ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.proj (R := ℝ) (e (a, (e.symm i).2))))

private lemma blockCLM_apply {A B N : ℕ} (e : Fin A × Fin B ≃ Fin N)
    (F : Fin B → (Fin A → ℝ) →L[ℝ] (Fin A → ℝ)) (v : Fin N → ℝ) (a : Fin A) (b : Fin B) :
    blockCLM e F v (e (a, b)) = F b (fun r ↦ v (e (r, b))) a := by
  simp [blockCLM]

private noncomputable def blockCLE {A B N : ℕ} (e : Fin A × Fin B ≃ Fin N)
    (G : Fin B → (Fin A → ℝ) ≃L[ℝ] (Fin A → ℝ)) : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (blockCLM e fun b ↦ (G b : (Fin A → ℝ) →L[ℝ] (Fin A → ℝ)))
    (blockCLM e fun b ↦ ((G b).symm : (Fin A → ℝ) →L[ℝ] (Fin A → ℝ)))
    (fun v ↦ funext fun i ↦ by
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective i; rw [blockCLM_apply]
      rw [show (fun r ↦ blockCLM e (fun b ↦ (G b : _ →L[ℝ] _)) v (e (r, b))) =
        fun r ↦ G b (fun s ↦ v (e (s, b))) r from funext fun r ↦ blockCLM_apply e _ v r b]
      exact congrFun ((G b).symm_apply_apply _) a)
    (fun v ↦ funext fun i ↦ by
      obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective i; rw [blockCLM_apply]
      rw [show (fun r ↦ blockCLM e (fun b ↦ ((G b).symm : _ →L[ℝ] _)) v (e (r, b))) =
        fun r ↦ (G b).symm (fun s ↦ v (e (s, b))) r from funext fun r ↦ blockCLM_apply e _ v r b]
      exact congrFun ((G b).apply_symm_apply _) a)

private lemma blockCLE_apply {A B N : ℕ} (e : Fin A × Fin B ≃ Fin N)
    (G : Fin B → (Fin A → ℝ) ≃L[ℝ] (Fin A → ℝ)) (v : Fin N → ℝ) (a : Fin A) (b : Fin B) :
    blockCLE e G v (e (a, b)) = G b (fun r ↦ v (e (r, b))) a := by
  unfold blockCLE
  change blockCLM e (fun b ↦ (G b : (Fin A → ℝ) →L[ℝ] (Fin A → ℝ))) v (e (a, b)) = _
  rw [blockCLM_apply]; rfl

private lemma blockCLE_symm_apply {A B N : ℕ} (e : Fin A × Fin B ≃ Fin N)
    (G : Fin B → (Fin A → ℝ) ≃L[ℝ] (Fin A → ℝ)) (v : Fin N → ℝ) (a : Fin A) (b : Fin B) :
    (blockCLE e G).symm v (e (a, b)) = (G b).symm (fun r ↦ v (e (r, b))) a := by
  unfold blockCLE
  change blockCLM e (fun b ↦ ((G b).symm : (Fin A → ℝ) →L[ℝ] (Fin A → ℝ))) v (e (a, b)) = _
  rw [blockCLM_apply]; rfl

private lemma det_blockCLM {A B N : ℕ} (e : Fin A × Fin B ≃ Fin N)
    (F : Fin B → (Fin A → ℝ) →L[ℝ] (Fin A → ℝ)) :
    (blockCLM e F).det = ∏ b : Fin B, (F b).det := by
  let M : Fin B → Matrix (Fin A) (Fin A) ℝ :=
    fun b ↦ LinearMap.toMatrix' ((F b : (Fin A → ℝ) →ₗ[ℝ] (Fin A → ℝ)))
  have hmat : LinearMap.toMatrix' (blockCLM e F : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) =
      Matrix.reindex e e (Matrix.blockDiagonal M) := by
    ext i j
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := e.surjective j
    rw [LinearMap.toMatrix'_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change blockCLM e F (Pi.single (e (a₂, b₂)) (1 : ℝ)) (e (a₁, b₁)) =
      Matrix.blockDiagonal M (a₁, b₁) (a₂, b₂)
    rw [blockCLM_apply, Matrix.blockDiagonal_apply]
    dsimp only
    by_cases hb : b₁ = b₂
    · subst hb
      have hv : (fun r ↦ (Pi.single (e (a₂, b₁)) (1 : ℝ) : Fin N → ℝ) (e (r, b₁))) =
          (Pi.single a₂ (1 : ℝ) : Fin A → ℝ) := by
        ext r; by_cases hr : r = a₂
        · subst hr; simp
        · have hne : e (r, b₁) ≠ e (a₂, b₁) := fun h ↦ hr (congrArg Prod.fst (e.injective h))
          simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hr]
      rw [hv]; simp [M, LinearMap.toMatrix'_apply]
    · have hv : (fun r ↦ (Pi.single (e (a₂, b₂)) (1 : ℝ) : Fin N → ℝ) (e (r, b₁))) = 0 := by
        ext r
        have hne : e (r, b₁) ≠ e (a₂, b₂) := fun h ↦ hb (congrArg Prod.snd (e.injective h))
        simp [Pi.single_eq_of_ne hne]
      rw [hv]; simp [hb]
  change LinearMap.det (blockCLM e F : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) = _
  rw [← LinearMap.det_toMatrix', hmat, Matrix.det_reindex_self, Matrix.det_blockDiagonal]
  exact Finset.prod_congr rfl fun b _ ↦ LinearMap.det_toMatrix' _

private lemma measurePreserving_of_cle_abs_det_one {N : ℕ}
    (L : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ))
    (hdet : |(L.symm : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)).det| = 1) :
    MeasurePreserving L.toHomeomorph volume volume := by
  refine ⟨L.toHomeomorph.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply L.toHomeomorph.continuous.measurable hs]
  change volume (L ⁻¹' s) = volume s
  rw [Measure.addHaar_preimage_continuousLinearEquiv volume L s]
  change ENNReal.ofReal |(L.symm : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)).det| * volume s = volume s
  rw [hdet, ENNReal.ofReal_one, one_mul]

/-! ### 2. Invertible Convolution & Inverse-Convolution Flow Layers -/

/-- Forward inverse-convolution homeomorphism on flattened `m × m` images (`invConv2D` forward,
`conv2D` on `.symm`). -/
noncomputable def invConvHomeomorph (m : ℕ) {k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) : (Fin (m * m) → ℝ) ≃ₜ (Fin (m * m) → ℝ) :=
  (convFlatCLE m W).symm.toHomeomorph

theorem invConvHomeomorph_def (m : ℕ) {k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ) :
    invConvHomeomorph m W = (convFlatCLE m W).symm.toHomeomorph := by
  unfold invConvHomeomorph; rfl

@[simp]
theorem invConvHomeomorph_apply (m : ℕ) {k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin (m * m) → ℝ) (p : Fin m × Fin m) :
    invConvHomeomorph m W v (finProdFinEquiv p) =
      invConv2D W (fun q ↦ v (finProdFinEquiv q)) p := by
  rw [invConvHomeomorph_def, ContinuousLinearEquiv.coe_toHomeomorph, convFlatCLE_symm_apply]

@[simp]
theorem invConvHomeomorph_symm_apply (m : ℕ) {k : ℕ} [NeZero k] (W : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin (m * m) → ℝ) (p : Fin m × Fin m) :
    (invConvHomeomorph m W).symm v (finProdFinEquiv p) =
      conv2D W (fun q ↦ v (finProdFinEquiv q)) p := by
  rw [invConvHomeomorph_def, ContinuousLinearEquiv.coe_symm_toHomeomorph,
    ContinuousLinearEquiv.symm_symm, convFlatCLE_apply]

/-- `invConvHomeomorph m W` has constant Fréchet derivative `(convFlatCLE m W).symm`. -/
theorem hasFDerivAt_invConvHomeomorph (m : ℕ) {k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : Fin (m * m) → ℝ) :
    HasFDerivAt (invConvHomeomorph m W)
      ((convFlatCLE m W).symm : (Fin (m * m) → ℝ) →L[ℝ] (Fin (m * m) → ℝ)) y := by
  rw [show (invConvHomeomorph m W : (Fin (m * m) → ℝ) → (Fin (m * m) → ℝ)) =
      ((convFlatCLE m W).symm : (Fin (m * m) → ℝ) →L[ℝ] (Fin (m * m) → ℝ)) from
      funext fun _ ↦ by rw [invConvHomeomorph_def]; rfl]
  exact ((convFlatCLE m W).symm : (Fin (m * m) → ℝ) →L[ℝ] (Fin (m * m) → ℝ)).hasFDerivAt

/-- The Jacobian determinant of `invConvHomeomorph m W` equals `1`. -/
theorem det_invConvHomeomorph_eq_one (m : ℕ) {k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) :
    (((convFlatCLE m W).symm : (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ)) :
      (Fin (m * m) → ℝ) →L[ℝ] (Fin (m * m) → ℝ)).det = 1 :=
  det_invConvFlatCLE_eq_one m W

/-- The log-absolute-determinant of `invConvHomeomorph m W` equals `0`. -/
theorem log_abs_det_invConvHomeomorph_eq_zero (m : ℕ) {k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) :
    Real.log |(((convFlatCLE m W).symm : (Fin (m * m) → ℝ) ≃L[ℝ] (Fin (m * m) → ℝ)) :
      (Fin (m * m) → ℝ) →L[ℝ] (Fin (m * m) → ℝ)).det| = 0 :=
  log_abs_det_invConvFlatCLE_eq_zero m W

/-- `invConvHomeomorph m W` preserves Lebesgue measure on `Fin (m * m) → ℝ`. -/
theorem measurePreserving_invConvHomeomorph (m : ℕ) {k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) :
    MeasurePreserving (invConvHomeomorph m W) volume volume := by
  rw [invConvHomeomorph_def]
  refine measurePreserving_of_cle_abs_det_one (convFlatCLE m W).symm ?_
  rw [ContinuousLinearEquiv.symm_symm, det_convFlatCLE_eq_one, abs_one]

/-- Sampling pass `(invConvHomeomorph m W).symm` (`conv2D W`) also preserves Lebesgue measure. -/
theorem measurePreserving_invConvHomeomorph_symm (m : ℕ) {k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) :
    MeasurePreserving (invConvHomeomorph m W).symm volume volume := by
  rw [invConvHomeomorph_def, ← ContinuousLinearEquiv.toHomeomorph_symm,
    ContinuousLinearEquiv.symm_symm]
  refine measurePreserving_of_cle_abs_det_one (convFlatCLE m W) ?_
  rw [det_invConvFlatCLE_eq_one, abs_one]

/-- Single-layer `inv-conv` log-likelihood identity: because `invConvHomeomorph m W` has unit
Jacobian determinant (`log |det| = 0`), its pushforward log-density equals
`Real.log (stdGaussianPiPDFReal (m * m) (invConvHomeomorph m W y))`. -/
theorem invConvHomeomorph_logLikelihood (m : ℕ) {k : ℕ} [NeZero k]
    (W : Matrix (Fin k) (Fin k) ℝ) (y : Fin (m * m) → ℝ) :
    Real.log (Analysis.pushforwardDensity (Analysis.stdGaussianPiPDFReal (m * m))
      (invConvHomeomorph m W)
      (fun _ ↦ ((convFlatCLE m W).symm : (Fin (m * m) → ℝ) →L[ℝ] (Fin (m * m) → ℝ))) y) =
      Real.log (Analysis.stdGaussianPiPDFReal (m * m) (invConvHomeomorph m W y)) := by
  have hdet : (((convFlatCLE m W).symm : (Fin (m * m) → ℝ) ≃L[ℝ] _) :
      (Fin (m * m) → ℝ) →L[ℝ] (Fin (m * m) → ℝ)).det ≠ 0 := by
    rw [det_invConvFlatCLE_eq_one]; exact one_ne_zero
  rw [inverseFlow_logLikelihood (invConvHomeomorph m W) _ hdet,
    log_abs_det_invConvHomeomorph_eq_zero, add_zero]

private def pixelMajorEquiv (C m : ℕ) : Fin C × Fin m × Fin m ≃ Fin ((m * m) * C) :=
  ((Equiv.prodComm (Fin C) (Fin m × Fin m)).trans
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin C)))).trans finProdFinEquiv

private def convMCMatrix (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin ((m * m) * C)) (Fin ((m * m) * C)) ℝ :=
  Matrix.of fun i j ↦
    let cp := (pixelMajorEquiv C m).symm i
    let cq := (pixelMajorEquiv C m).symm j
    if cp = cq then 1
    else if cq.2 ∈ causalWindow m k cp.2 then
      K cp.1 cq.1 (kernelCoord k cp.2 cq.2).1 (kernelCoord k cp.2 cq.2).2
    else 0

private lemma pixelMajorEquiv_lt_of_mem_causalWindow {C m k : ℕ} {c c' : Fin C}
    {p q : Fin m × Fin m} (hq : q ∈ causalWindow m k p) :
    pixelMajorEquiv C m (c', q) < pixelMajorEquiv C m (c, p) := by
  have hlt : (finProdFinEquiv q).val + 1 ≤ (finProdFinEquiv p).val :=
    finProdFinEquiv_lt_of_mem_causalWindow hq
  rw [Fin.lt_def]
  simp only [pixelMajorEquiv, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, finProdFinEquiv, Equiv.coe_fn_mk]
  calc
    c'.val + C * (q.2.val + m * q.1.val)
      < C + C * (q.2.val + m * q.1.val) := Nat.add_lt_add_right c'.isLt _
    _ = C * ((finProdFinEquiv q).val + 1) := by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk]; ring
    _ ≤ C * (finProdFinEquiv p).val := Nat.mul_le_mul_left C hlt
    _ ≤ c.val + C * (p.2.val + m * p.1.val) := by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk]; exact Nat.le_add_left _ _

private lemma convMCMatrix_isUnitLowerTriangular (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ) :
    (convMCMatrix C m K).IsUnitLowerTriangular := by
  rw [Matrix.isUnitLowerTriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hlt_ij : i < j := hij
    have hne : (pixelMajorEquiv C m).symm i ≠ (pixelMajorEquiv C m).symm j :=
      fun h ↦ (ne_of_lt hlt_ij) ((pixelMajorEquiv C m).symm.injective h)
    have hnot :
        ((pixelMajorEquiv C m).symm j).2 ∉ causalWindow m k ((pixelMajorEquiv C m).symm i).2 := by
      intro hmem
      have hlt := pixelMajorEquiv_lt_of_mem_causalWindow
        (c := ((pixelMajorEquiv C m).symm i).1)
        (c' := ((pixelMajorEquiv C m).symm j).1) hmem
      have hi : (((pixelMajorEquiv C m).symm i).1, ((pixelMajorEquiv C m).symm i).2) =
          (pixelMajorEquiv C m).symm i := Prod.mk.eta
      have hj : (((pixelMajorEquiv C m).symm j).1, ((pixelMajorEquiv C m).symm j).2) =
          (pixelMajorEquiv C m).symm j := Prod.mk.eta
      rw [hi, hj, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hlt
      exact absurd hlt (not_lt_of_ge (le_of_lt hlt_ij))
    unfold convMCMatrix
    simp only [Matrix.of_apply]
    split_ifs <;> simp_all
  · unfold convMCMatrix
    simp only [Matrix.of_apply, ↓reduceIte]

private lemma convMCMatrix_mulVec (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ)
    (x : (Fin C × Fin m × Fin m) → ℝ) (cp : Fin C × Fin m × Fin m) :
    (convMCMatrix C m K).mulVec (x ∘ (pixelMajorEquiv C m).symm)
      (pixelMajorEquiv C m cp) = conv2DMC K x cp := by
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (pixelMajorEquiv C m)]
  unfold convMCMatrix
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, Function.comp_apply]
  have hsplit :
      (∑ cq : Fin C × Fin m × Fin m,
        (if cp = cq then (1 : ℝ)
          else if cq.2 ∈ causalWindow m k cp.2 then
            K cp.1 cq.1 (kernelCoord k cp.2 cq.2).1 (kernelCoord k cp.2 cq.2).2
          else 0) * x cq) =
      (∑ cq : Fin C × Fin m × Fin m, if cq = cp then x cq else 0) +
      (∑ cq : Fin C × Fin m × Fin m,
        if cq.2 ∈ causalWindow m k cp.2 then
          K cp.1 cq.1 (kernelCoord k cp.2 cq.2).1 (kernelCoord k cp.2 cq.2).2 * x cq
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun cq _ ↦ ?_
    by_cases heq : cp = cq
    · subst heq
      simp
    · have hne : cq ≠ cp := Ne.symm heq
      by_cases hm : cq.2 ∈ causalWindow m k cp.2 <;> simp [heq, hne, hm]
  rw [hsplit]
  have hdiag : (∑ cq : Fin C × Fin m × Fin m, if cq = cp then x cq else 0) = x cp := by simp
  rw [hdiag, conv2DMC_def, causalWindowMC_square]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (by ext q; simp) fun q _ ↦ ?_
  simp only [kernelCoordMC_square]

/-- Row-major flattening equivalence `Fin C × Fin H × Fin W_dim ≃ Fin (C * (H * W_dim))`. -/
def tensorFlatEquiv (C H W_dim : ℕ) :
    Fin C × Fin H × Fin W_dim ≃ Fin (C * (H * W_dim)) :=
  (Equiv.prodCongr (Equiv.refl (Fin C)) finProdFinEquiv).trans finProdFinEquiv

private noncomputable def tensorFlatCLE (C m : ℕ) :
    ((Fin C × Fin m × Fin m) → ℝ) ≃L[ℝ] (Fin (C * (m * m)) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x idx ↦ x ((tensorFlatEquiv C m m).symm idx)
      invFun := fun v cp ↦ v (tensorFlatEquiv C m m cp)
      left_inv := fun x ↦ funext fun cp ↦ by simp
      right_inv := fun v ↦ funext fun idx ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma tensorFlatCLE_apply (C m : ℕ) (x : (Fin C × Fin m × Fin m) → ℝ)
    (idx : Fin (C * (m * m))) :
    tensorFlatCLE C m x idx = x ((tensorFlatEquiv C m m).symm idx) := rfl

private lemma tensorFlatCLE_symm_apply (C m : ℕ) (v : Fin (C * (m * m)) → ℝ) :
    (tensorFlatCLE C m).symm v = fun cp ↦ v (tensorFlatEquiv C m m cp) := rfl

/-- Full `(C, C, k, k)` multi-channel causal convolution continuous linear equivalence on
flattened `Fin (C * (m * m)) → ℝ` tensors. -/
noncomputable def convMCFlatCLE (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ) :
    (Fin (C * (m * m)) → ℝ) ≃L[ℝ] (Fin (C * (m * m)) → ℝ) :=
  (tensorFlatCLE C m).symm.trans ((convMCCLE K).trans (tensorFlatCLE C m))

/-- Full `(C, C, k, k)` multi-channel inverse-convolution continuous linear equivalence on
flattened `Fin (C * (m * m)) → ℝ` tensors. -/
noncomputable def invConvMCFlatCLE (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ) :
    (Fin (C * (m * m)) → ℝ) ≃L[ℝ] (Fin (C * (m * m)) → ℝ) :=
  (convMCFlatCLE C m K).symm

/-- Pointwise evaluation of `convMCFlatCLE` at channel `c` and pixel `p`. -/
@[simp]
theorem convMCFlatCLE_apply (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ)
    (v : Fin (C * (m * m)) → ℝ) (c : Fin C) (p : Fin m × Fin m) :
    convMCFlatCLE C m K v (finProdFinEquiv (c, finProdFinEquiv p)) =
      conv2DMC K (fun cq ↦ v (finProdFinEquiv (cq.1, finProdFinEquiv cq.2))) (c, p) := by
  have heq : finProdFinEquiv (c, finProdFinEquiv p) = tensorFlatEquiv C m m (c, p) := rfl
  rw [heq]
  unfold convMCFlatCLE
  simp only [ContinuousLinearEquiv.trans_apply, tensorFlatCLE_apply, tensorFlatCLE_symm_apply,
    Equiv.symm_apply_apply, convMCCLE_apply]
  rfl

/-- Pointwise evaluation of `invConvMCFlatCLE` at channel `c` and pixel `p`. -/
@[simp]
theorem invConvMCFlatCLE_apply (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ)
    (v : Fin (C * (m * m)) → ℝ) (c : Fin C) (p : Fin m × Fin m) :
    invConvMCFlatCLE C m K v (finProdFinEquiv (c, finProdFinEquiv p)) =
      invConv2DMC K (fun cq ↦ v (finProdFinEquiv (cq.1, finProdFinEquiv cq.2))) (c, p) := by
  have heq : finProdFinEquiv (c, finProdFinEquiv p) = tensorFlatEquiv C m m (c, p) := rfl
  rw [heq]
  unfold invConvMCFlatCLE convMCFlatCLE
  simp only [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
    tensorFlatCLE_apply, tensorFlatCLE_symm_apply, Equiv.symm_apply_apply, convMCCLE_symm_apply]
  rfl

/-- The Jacobian determinant of `convMCFlatCLE C m K` equals `1` for every `(C, C, k, k)` kernel
`K`. -/
theorem det_convMCFlatCLE_eq_one (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ) :
    ((convMCFlatCLE C m K : (Fin (C * (m * m)) → ℝ) ≃L[ℝ] _) :
      (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ)).det = 1 := by
  let eFlat : Fin C × Fin m × Fin m ≃ Fin (C * (m * m)) :=
    (Equiv.prodCongr (Equiv.refl (Fin C)) finProdFinEquiv).trans finProdFinEquiv
  let σ : Fin (C * (m * m)) ≃ Fin ((m * m) * C) := eFlat.symm.trans (pixelMajorEquiv C m)
  let Lσ := reindexCLE σ
  let P : (Fin ((m * m) * C) → ℝ) →ₗ[ℝ] (Fin ((m * m) * C) → ℝ) :=
    Lσ.toLinearEquiv ∘ₗ
      ((convMCFlatCLE C m K : (Fin (C * (m * m)) → ℝ) ≃L[ℝ] _) :
        (Fin (C * (m * m)) → ℝ) →ₗ[ℝ] (Fin (C * (m * m)) → ℝ)) ∘ₗ
      Lσ.toLinearEquiv.symm
  have hconj : LinearMap.det P =
      ((convMCFlatCLE C m K : (Fin (C * (m * m)) → ℝ) ≃L[ℝ] _) :
        (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ)).det := by
    exact LinearMap.det_conj _ Lσ.toLinearEquiv
  have hP : P = Matrix.toLin' (convMCMatrix C m K) := by
    refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
    obtain ⟨cp, rfl⟩ := (pixelMajorEquiv C m).surjective i
    rcases cp with ⟨c, p⟩
    have hlhs : P w (pixelMajorEquiv C m (c, p)) =
        conv2DMC K (w ∘ pixelMajorEquiv C m) (c, p) := by
      change Lσ (convMCFlatCLE C m K (Lσ.symm w)) (pixelMajorEquiv C m (c, p)) = _
      have hidx : σ.symm (pixelMajorEquiv C m (c, p)) =
          finProdFinEquiv (c, finProdFinEquiv p) := by
        simp [σ, eFlat]
      change convMCFlatCLE C m K (Lσ.symm w) (σ.symm (pixelMajorEquiv C m (c, p))) = _
      rw [hidx, convMCFlatCLE_apply]
      congr 1
      funext ⟨c', q⟩
      change w (σ (finProdFinEquiv (c', finProdFinEquiv q))) = w (pixelMajorEquiv C m (c', q))
      simp [σ, eFlat]
    have hrhs : Matrix.toLin' (convMCMatrix C m K) w (pixelMajorEquiv C m (c, p)) =
        conv2DMC K (w ∘ pixelMajorEquiv C m) (c, p) := by
      rw [Matrix.toLin'_apply]
      have hcomp : (w ∘ pixelMajorEquiv C m) ∘ (pixelMajorEquiv C m).symm = w := by
        funext j; simp
      simpa [hcomp] using convMCMatrix_mulVec C m K (w ∘ pixelMajorEquiv C m) (c, p)
    exact hlhs.trans hrhs.symm
  rw [← hconj, hP, LinearMap.det_toLin', (convMCMatrix_isUnitLowerTriangular C m K).det_eq_one]

/-- The Jacobian determinant of `invConvMCFlatCLE C m K` equals `1` for every `(C, C, k, k)`
kernel `K`. -/
theorem det_invConvMCFlatCLE_eq_one (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ) :
    ((invConvMCFlatCLE C m K : (Fin (C * (m * m)) → ℝ) ≃L[ℝ] _) :
      (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ)).det = 1 := by
  have hmul :
      (((convMCFlatCLE C m K : (Fin (C * (m * m)) → ℝ) ≃L[ℝ] _) :
        (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ)).det) *
      (((invConvMCFlatCLE C m K : (Fin (C * (m * m)) → ℝ) ≃L[ℝ] _) :
        (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ)).det) = 1 := by
    change LinearMap.det ((convMCFlatCLE C m K : (Fin (C * (m * m)) → ℝ) ≃L[ℝ] _) :
      (Fin (C * (m * m)) → ℝ) →ₗ[ℝ] (Fin (C * (m * m)) → ℝ)) *
      LinearMap.det ((invConvMCFlatCLE C m K : (Fin (C * (m * m)) → ℝ) ≃L[ℝ] _) :
      (Fin (C * (m * m)) → ℝ) →ₗ[ℝ] (Fin (C * (m * m)) → ℝ)) = 1
    rw [← LinearMap.det_comp]
    have hid :
        ((convMCFlatCLE C m K : (Fin (C * (m * m)) → ℝ) ≃L[ℝ] _) :
          (Fin (C * (m * m)) → ℝ) →ₗ[ℝ] (Fin (C * (m * m)) → ℝ)).comp
          ((invConvMCFlatCLE C m K : (Fin (C * (m * m)) → ℝ) ≃L[ℝ] _) :
          (Fin (C * (m * m)) → ℝ) →ₗ[ℝ] (Fin (C * (m * m)) → ℝ)) = LinearMap.id := by
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      unfold invConvMCFlatCLE
      simp
    rw [hid, LinearMap.det_id]
  rw [det_convMCFlatCLE_eq_one, one_mul] at hmul
  exact hmul

/-- Full `(C, C, k, k)` multi-channel inverse-convolution homeomorphism (`invConv2DMC` forward,
`conv2DMC` on `.symm`). -/
noncomputable def invConvMCHomeomorph (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ) :
    (Fin (C * (m * m)) → ℝ) ≃ₜ (Fin (C * (m * m)) → ℝ) :=
  (invConvMCFlatCLE C m K).toHomeomorph

@[simp]
theorem invConvMCHomeomorph_apply (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ) (v : Fin (C * (m * m)) → ℝ)
    (c : Fin C) (p : Fin m × Fin m) :
    invConvMCHomeomorph C m K v (finProdFinEquiv (c, finProdFinEquiv p)) =
      invConv2DMC K (fun cq ↦ v (finProdFinEquiv (cq.1, finProdFinEquiv cq.2))) (c, p) := by
  unfold invConvMCHomeomorph
  rw [ContinuousLinearEquiv.coe_toHomeomorph, invConvMCFlatCLE_apply]

@[simp]
theorem invConvMCHomeomorph_symm_apply (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ) (v : Fin (C * (m * m)) → ℝ)
    (c : Fin C) (p : Fin m × Fin m) :
    (invConvMCHomeomorph C m K).symm v (finProdFinEquiv (c, finProdFinEquiv p)) =
      conv2DMC K (fun cq ↦ v (finProdFinEquiv (cq.1, finProdFinEquiv cq.2))) (c, p) := by
  unfold invConvMCHomeomorph invConvMCFlatCLE
  rw [ContinuousLinearEquiv.coe_symm_toHomeomorph, ContinuousLinearEquiv.symm_symm,
    convMCFlatCLE_apply]

/-- `invConvMCHomeomorph C m K` has constant Fréchet derivative `invConvMCFlatCLE C m K`. -/
theorem hasFDerivAt_invConvMCHomeomorph (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ) (y : Fin (C * (m * m)) → ℝ) :
    HasFDerivAt (invConvMCHomeomorph C m K)
      (invConvMCFlatCLE C m K : (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ)) y := by
  rw [show (invConvMCHomeomorph C m K : (Fin (C * (m * m)) → ℝ) → _) =
      (invConvMCFlatCLE C m K : (Fin (C * (m * m)) → ℝ) →L[ℝ] _) from
      funext fun _ ↦ by unfold invConvMCHomeomorph; rfl]
  exact (invConvMCFlatCLE C m K :
    (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ)).hasFDerivAt

/-- `invConvMCHomeomorph C m K` preserves Lebesgue measure on `Fin (C * (m * m)) → ℝ`. -/
theorem measurePreserving_invConvMCHomeomorph (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ) :
    MeasurePreserving (invConvMCHomeomorph C m K) volume volume := by
  unfold invConvMCHomeomorph
  refine measurePreserving_of_cle_abs_det_one (invConvMCFlatCLE C m K) ?_
  unfold invConvMCFlatCLE
  rw [ContinuousLinearEquiv.symm_symm, det_convMCFlatCLE_eq_one, abs_one]

/-- Single-layer multi-channel `inv-conv` log-likelihood identity: because
`invConvMCHomeomorph C m K` has unit Jacobian determinant (`log |det| = 0`), its pushforward
log-density equals `Real.log (stdGaussianPiPDFReal (C * (m * m)) (invConvMCHomeomorph C m K y))`. -/
theorem invConvMCHomeomorph_logLikelihood (C m : ℕ) {k : ℕ} [NeZero k]
    (K : Fin C → Fin C → Matrix (Fin k) (Fin k) ℝ) (y : Fin (C * (m * m)) → ℝ) :
    Real.log (Analysis.pushforwardDensity (Analysis.stdGaussianPiPDFReal (C * (m * m)))
      (invConvMCHomeomorph C m K)
      (fun _ ↦ (invConvMCFlatCLE C m K :
        (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ))) y) =
      Real.log (Analysis.stdGaussianPiPDFReal (C * (m * m)) (invConvMCHomeomorph C m K y)) := by
  have hd : (invConvMCFlatCLE C m K :
      (Fin (C * (m * m)) → ℝ) →L[ℝ] (Fin (C * (m * m)) → ℝ)).det = 1 :=
    det_invConvMCFlatCLE_eq_one C m K
  rw [inverseFlow_logLikelihood (invConvMCHomeomorph C m K) _ (by rw [hd]; exact one_ne_zero),
    hd, abs_one, Real.log_one, add_zero]

/-! ### 3. Architecture Components: SplineActivation, ActNorm, Conv1x1, Coupling, Squeeze,
Split -/

/-- Smooth monotone spline activation on `ℝ` with slope `α` and `B` smoothed ReLU knots. -/
noncomputable def splineScalar (α : ℝ) {B : ℕ} (w c : Fin B → ℝ) (ε t : ℝ) : ℝ :=
  α * t + ∑ j : Fin B, w j * ((t - c j + Real.sqrt ((t - c j) ^ 2 + ε ^ 2)) / 2)

/-- Exact derivative of `splineScalar α w c ε` at `t`. -/
noncomputable def splineScalarDeriv (α : ℝ) {B : ℕ} (w c : Fin B → ℝ) (ε t : ℝ) : ℝ :=
  α + ∑ j : Fin B, w j * ((1 + (t - c j) / Real.sqrt ((t - c j) ^ 2 + ε ^ 2)) / 2)

theorem splineScalar_def (α : ℝ) {B : ℕ} (w c : Fin B → ℝ) (ε t : ℝ) :
    splineScalar α w c ε t =
      α * t + ∑ j : Fin B, w j * ((t - c j + Real.sqrt ((t - c j) ^ 2 + ε ^ 2)) / 2) := by
  unfold splineScalar; rfl

theorem splineScalarDeriv_def (α : ℝ) {B : ℕ} (w c : Fin B → ℝ) (ε t : ℝ) :
    splineScalarDeriv α w c ε t =
      α + ∑ j : Fin B,
        w j * ((1 + (t - c j) / Real.sqrt ((t - c j) ^ 2 + ε ^ 2)) / 2) := by
  unfold splineScalarDeriv; rfl

/-- `splineScalar` is everywhere differentiable on `ℝ` with derivative `splineScalarDeriv`. -/
theorem hasDerivAt_splineScalar (α : ℝ) {B : ℕ} (w c : Fin B → ℝ)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (splineScalar α w c ε) (splineScalarDeriv α w c ε t) t := by
  have hfn : splineScalar α w c ε = fun x ↦ α * x +
      ∑ j : Fin B, w j * ((x - c j + Real.sqrt ((x - c j) ^ 2 + ε ^ 2)) / 2) :=
    funext (splineScalar_def α w c ε)
  rw [hfn, splineScalarDeriv_def]
  refine ((hasDerivAt_id t).const_mul α |>.congr_deriv (by simp)).add
    (HasDerivAt.fun_sum fun j _ ↦ ?_)
  have hrad : 0 < (t - c j) ^ 2 + ε ^ 2 := by positivity
  have hne : Real.sqrt ((t - c j) ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  have hsub : HasDerivAt (fun x : ℝ ↦ x - c j) 1 t := (hasDerivAt_id t).sub_const (c j)
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt ((x - c j) ^ 2 + ε ^ 2))
      ((t - c j) / Real.sqrt ((t - c j) ^ 2 + ε ^ 2)) t := by
    refine (((by simpa using (hsub.pow 2).add_const (ε ^ 2)) :
      HasDerivAt (fun x ↦ (x - c j) ^ 2 + ε ^ 2) (2 * (t - c j)) t).sqrt hrad.ne').congr_deriv ?_
    field_simp
  exact ((hsub.add hsqrt).div_const 2).const_mul (w j)

/-- `splineScalarDeriv` is bounded below by `α` when weights are nonnegative. -/
theorem splineScalarDeriv_ge (α : ℝ) {B : ℕ} {w : Fin B → ℝ} (hw : ∀ j, 0 ≤ w j)
    (c : Fin B → ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    α ≤ splineScalarDeriv α w c ε t := by
  rw [splineScalarDeriv_def, le_add_iff_nonneg_right]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) ?_
  have hsqrt : 0 < Real.sqrt ((t - c j) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hle : (t - c j) ^ 2 ≤ (t - c j) ^ 2 + ε ^ 2 := by linarith [sq_nonneg ε]
  have habs : -(t - c j) ≤ Real.sqrt ((t - c j) ^ 2 + ε ^ 2) :=
    (neg_le_abs _).trans ((Real.sqrt_sq_eq_abs _).symm ▸ Real.sqrt_le_sqrt hle)
  have hnum : 0 ≤ 1 + (t - c j) / Real.sqrt ((t - c j) ^ 2 + ε ^ 2) := by
    rw [← div_self hsqrt.ne', ← add_div]
    exact div_nonneg (by linarith) hsqrt.le
  linarith

/-- `splineScalarDeriv` is strictly positive everywhere when `0 < α` and `0 ≤ w j`. -/
theorem splineScalarDeriv_pos {α : ℝ} (hα : 0 < α) {B : ℕ} {w : Fin B → ℝ} (hw : ∀ j, 0 ≤ w j)
    (c : Fin B → ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 < splineScalarDeriv α w c ε t :=
  lt_of_lt_of_le hα (splineScalarDeriv_ge α hw c hε t)

/-- `splineScalar` is strictly increasing on `ℝ`. -/
theorem strictMono_splineScalar {α : ℝ} (hα : 0 < α) {B : ℕ} {w : Fin B → ℝ}
    (hw : ∀ j, 0 ≤ w j) (c : Fin B → ℝ) {ε : ℝ} (hε : 0 < ε) :
    StrictMono (splineScalar α w c ε) :=
  strictMono_of_deriv_pos fun t ↦
    (hasDerivAt_splineScalar α w c hε t).deriv ▸ splineScalarDeriv_pos hα hw c hε t

/-- `splineScalar` is surjective onto `ℝ` when `0 < α` and weights are nonnegative. -/
theorem surjective_splineScalar {α : ℝ} (hα : 0 < α) {B : ℕ} {w : Fin B → ℝ}
    (hw : ∀ j, 0 ≤ w j) (c : Fin B → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Function.Surjective (splineScalar α w c ε) := by
  intro y
  let g := splineScalar α w c ε
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_splineScalar α w c hε t).continuousAt
  have hg_diff : Differentiable ℝ g := fun x ↦
    (hasDerivAt_splineScalar α w c hε x).differentiableAt
  have hg_deriv : ∀ x, α ≤ deriv g x := fun x ↦
    (hasDerivAt_splineScalar α w c hε x).deriv ▸ splineScalarDeriv_ge α hw c hε x
  let M : ℝ := |y - g 0| / α + 1
  have hM_pos : 0 < M := by positivity
  have hM : |y - g 0| ≤ α * M := by
    dsimp [M]; rw [mul_add, mul_div_cancel₀ _ hα.ne', mul_one]; linarith
  have hlo : g (-M) ≤ y := by
    have h1 := mul_sub_le_image_sub_of_le_deriv hg_diff hg_deriv (by linarith : -M ≤ 0)
    linarith [neg_le_abs (y - g 0)]
  have hhi : y ≤ g M := by
    have h1 := mul_sub_le_image_sub_of_le_deriv hg_diff hg_deriv (by linarith : (0 : ℝ) ≤ M)
    linarith [le_abs_self (y - g 0)]
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc (by linarith) hg_cont.continuousOn ⟨hlo, hhi⟩
  exact ⟨a, ha⟩

/-- Order isomorphism `ℝ ≃o ℝ` and scalar homeomorphism `ℝ ≃ₜ ℝ` induced by `splineScalar`. -/
noncomputable def splineOrderIso {α : ℝ} (hα : 0 < α) {B : ℕ} {w : Fin B → ℝ}
    (hw : ∀ j, 0 ≤ w j) (c : Fin B → ℝ) {ε : ℝ} (hε : 0 < ε) : ℝ ≃o ℝ :=
  (strictMono_splineScalar hα hw c hε).orderIsoOfSurjective _ (surjective_splineScalar hα hw c hε)

/-- Coordinatewise spline activation homeomorphism `(Fin N → ℝ) ≃ₜ (Fin N → ℝ)`. -/
noncomputable def splineHomeomorph (N : ℕ) {α : ℝ} (hα : 0 < α) {B : ℕ} {w : Fin B → ℝ}
    (hw : ∀ j, 0 ≤ w j) (c : Fin B → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Fin N → ℝ) ≃ₜ (Fin N → ℝ) :=
  Homeomorph.piCongrRight fun _ : Fin N ↦ (splineOrderIso hα hw c hε).toHomeomorph

@[simp]
theorem splineHomeomorph_apply (N : ℕ) {α : ℝ} (hα : 0 < α) {B : ℕ} {w : Fin B → ℝ}
    (hw : ∀ j, 0 ≤ w j) (c : Fin B → ℝ) {ε : ℝ} (hε : 0 < ε)
    (y : Fin N → ℝ) (i : Fin N) :
    splineHomeomorph N hα hw c hε y i = splineScalar α w c ε (y i) := by
  unfold splineHomeomorph splineOrderIso; rfl

/-- Exact Fréchet derivative of `splineHomeomorph` at `y`. -/
noncomputable def splineDeriv (N : ℕ) (α : ℝ) {B : ℕ} (w c : Fin B → ℝ) (ε : ℝ)
    (y : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  diagCLM (fun i ↦ splineScalarDeriv α w c ε (y i))

/-- `splineHomeomorph` is everywhere Fréchet differentiable with derivative `splineDeriv`. -/
theorem hasFDerivAt_splineHomeomorph (N : ℕ) {α : ℝ} (hα : 0 < α) {B : ℕ} {w : Fin B → ℝ}
    (hw : ∀ j, 0 ≤ w j) (c : Fin B → ℝ) {ε : ℝ} (hε : 0 < ε) (y : Fin N → ℝ) :
    HasFDerivAt (splineHomeomorph N hα hw c hε) (splineDeriv N α w c ε y) y := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hfun : (fun x : Fin N → ℝ ↦ splineHomeomorph N hα hw c hε x i) =
      splineScalar α w c ε ∘ fun x : Fin N → ℝ ↦ x i :=
    funext fun x ↦ splineHomeomorph_apply ..
  have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp (splineDeriv N α w c ε y) =
      splineScalarDeriv α w c ε (y i) • ContinuousLinearMap.proj (R := ℝ) i := by
    ext v; unfold splineDeriv diagCLM; simp
  rw [hfun, hlin]
  exact (hasDerivAt_splineScalar α w c hε (y i)).comp_hasFDerivAt y
    (hasFDerivAt_apply (𝕜 := ℝ) i y)

/-- The Jacobian determinant of `splineDeriv` is strictly positive everywhere. -/
theorem det_splineDeriv_pos (N : ℕ) {α : ℝ} (hα : 0 < α) {B : ℕ} {w : Fin B → ℝ}
    (hw : ∀ j, 0 ≤ w j) (c : Fin B → ℝ) {ε : ℝ} (hε : 0 < ε) (y : Fin N → ℝ) :
    0 < (splineDeriv N α w c ε y).det := by
  unfold splineDeriv; rw [det_diagCLM]
  exact Finset.prod_pos fun i _ ↦ splineScalarDeriv_pos hα hw c hε (y i)

/-- Exact log-det of `splineDeriv`: `∑ i, Real.log (splineScalarDeriv ... (y i))`. -/
theorem log_abs_det_splineDeriv (N : ℕ) {α : ℝ} (hα : 0 < α) {B : ℕ} {w : Fin B → ℝ}
    (hw : ∀ j, 0 ≤ w j) (c : Fin B → ℝ) {ε : ℝ} (hε : 0 < ε) (y : Fin N → ℝ) :
    Real.log |(splineDeriv N α w c ε y).det| =
      ∑ i : Fin N, Real.log (splineScalarDeriv α w c ε (y i)) := by
  rw [abs_of_pos (det_splineDeriv_pos N hα hw c hε y)]
  unfold splineDeriv
  rw [det_diagCLM, Real.log_prod]
  exact fun i _ ↦ (splineScalarDeriv_pos hα hw c hε (y i)).ne'

/-- Per-channel `ActNorm` homeomorphism on `Fin (C * (H * W_dim)) → ℝ`. -/
noncomputable def actNormHomeomorph (C H W_dim : ℕ) (s b : Fin C → ℝ) (hs : ∀ c, s c ≠ 0) :
    (Fin (C * (H * W_dim)) → ℝ) ≃ₜ (Fin (C * (H * W_dim)) → ℝ) where
  toFun y idx := s (finProdFinEquiv.symm idx).1 * y idx + b (finProdFinEquiv.symm idx).1
  invFun z idx := (z idx - b (finProdFinEquiv.symm idx).1) / s (finProdFinEquiv.symm idx).1
  left_inv y := funext fun idx ↦ by
    dsimp only; rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (hs _)]
  right_inv z := funext fun idx ↦ by
    dsimp only; rw [mul_div_cancel₀ _ (hs _), sub_add_cancel]
  continuous_toFun := continuous_pi fun idx ↦
    (continuous_const.mul (continuous_apply idx)).add continuous_const
  continuous_invFun := continuous_pi fun idx ↦
    ((continuous_apply idx).sub continuous_const).div_const _

@[simp]
theorem actNormHomeomorph_apply (C H W_dim : ℕ) (s b : Fin C → ℝ) (hs : ∀ c, s c ≠ 0)
    (y : Fin (C * (H * W_dim)) → ℝ) (idx : Fin (C * (H * W_dim))) :
    actNormHomeomorph C H W_dim s b hs y idx =
      s (finProdFinEquiv.symm idx).1 * y idx + b (finProdFinEquiv.symm idx).1 := by
  unfold actNormHomeomorph; rfl

@[simp]
theorem actNormHomeomorph_symm_apply (C H W_dim : ℕ) (s b : Fin C → ℝ) (hs : ∀ c, s c ≠ 0)
    (z : Fin (C * (H * W_dim)) → ℝ) (idx : Fin (C * (H * W_dim))) :
    (actNormHomeomorph C H W_dim s b hs).symm z idx =
      (z idx - b (finProdFinEquiv.symm idx).1) / s (finProdFinEquiv.symm idx).1 := by
  unfold actNormHomeomorph; rfl

/-- Constant Fréchet derivative of `actNormHomeomorph`. -/
noncomputable def actNormDeriv (C H W_dim : ℕ) (s : Fin C → ℝ) :
    (Fin (C * (H * W_dim)) → ℝ) →L[ℝ] (Fin (C * (H * W_dim)) → ℝ) :=
  diagCLM (fun idx : Fin (C * (H * W_dim)) ↦ s (finProdFinEquiv.symm idx).1)

/-- `actNormHomeomorph` is everywhere Fréchet differentiable with derivative `actNormDeriv`. -/
theorem hasFDerivAt_actNormHomeomorph (C H W_dim : ℕ) (s b : Fin C → ℝ) (hs : ∀ c, s c ≠ 0)
    (y : Fin (C * (H * W_dim)) → ℝ) :
    HasFDerivAt (actNormHomeomorph C H W_dim s b hs) (actNormDeriv C H W_dim s) y := by
  have hfun : (actNormHomeomorph C H W_dim s b hs :
      (Fin (C * (H * W_dim)) → ℝ) → (Fin (C * (H * W_dim)) → ℝ)) =
      fun x ↦ actNormDeriv C H W_dim s x + fun idx ↦ b (finProdFinEquiv.symm idx).1 :=
    funext fun x ↦ funext fun idx ↦ by
      rw [actNormHomeomorph_apply]; unfold actNormDeriv diagCLM; rfl
  rw [hfun]
  exact (actNormDeriv C H W_dim s).hasFDerivAt.add_const _

/-- Exact Jacobian determinant of `actNormDeriv`: `(∏ c, s c) ^ (H * W_dim)`. -/
theorem det_actNormDeriv (C H W_dim : ℕ) (s : Fin C → ℝ) :
    (actNormDeriv C H W_dim s).det = (∏ c : Fin C, s c) ^ (H * W_dim) := by
  unfold actNormDeriv; rw [det_diagCLM]
  rw [← Equiv.prod_comp (finProdFinEquiv : Fin C × Fin (H * W_dim) ≃ Fin (C * (H * W_dim)))]
  simp [Fintype.prod_prod_type, Finset.prod_pow]

/-- Exact log-absolute-determinant of `actNormDeriv`: `(H * W_dim : ℝ) * ∑ c, Real.log |s c|`. -/
theorem log_abs_det_actNormDeriv (C H W_dim : ℕ) {s : Fin C → ℝ} (hs : ∀ c, s c ≠ 0) :
    Real.log |(actNormDeriv C H W_dim s).det| =
      (H * W_dim : ℝ) * ∑ c : Fin C, Real.log |s c| := by
  rw [det_actNormDeriv, abs_pow, Real.log_pow, Finset.abs_prod, Real.log_prod, Nat.cast_mul]
  exact fun c _ ↦ abs_ne_zero.mpr (hs c)

/-- Continuous linear map applying per-pixel `1 × 1` channel mixing `M`. -/
noncomputable def conv1x1CLM (C H W_dim : ℕ) (M : Matrix (Fin C) (Fin C) ℝ) :
    (Fin (C * (H * W_dim)) → ℝ) →L[ℝ] (Fin (C * (H * W_dim)) → ℝ) :=
  blockCLM finProdFinEquiv fun _ : Fin (H * W_dim) ↦
    LinearMap.toContinuousLinearMap (Matrix.toLin' M)

@[simp]
theorem conv1x1CLM_apply (C H W_dim : ℕ) (M : Matrix (Fin C) (Fin C) ℝ)
    (v : Fin (C * (H * W_dim)) → ℝ) (c : Fin C) (p : Fin (H * W_dim)) :
    conv1x1CLM C H W_dim M v (finProdFinEquiv (c, p)) =
      ∑ c' : Fin C, M c c' * v (finProdFinEquiv (c', p)) := by
  unfold conv1x1CLM
  rw [blockCLM_apply]
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- Invertible `1 × 1` convolution layer homeomorphism from `GL (Fin C) ℝ`. -/
noncomputable def conv1x1Homeomorph (C H W_dim : ℕ) (A : Matrix.GeneralLinearGroup (Fin C) ℝ) :
    (Fin (C * (H * W_dim)) → ℝ) ≃ₜ (Fin (C * (H * W_dim)) → ℝ) :=
  (blockCLE finProdFinEquiv fun _ : Fin (H * W_dim) ↦
    LinearEquiv.toContinuousLinearEquiv
      (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv).toHomeomorph

@[simp]
theorem conv1x1Homeomorph_apply (C H W_dim : ℕ) (A : Matrix.GeneralLinearGroup (Fin C) ℝ)
    (v : Fin (C * (H * W_dim)) → ℝ) (c : Fin C) (p : Fin (H * W_dim)) :
    conv1x1Homeomorph C H W_dim A v (finProdFinEquiv (c, p)) =
      ∑ c' : Fin C, (A : Matrix (Fin C) (Fin C) ℝ) c c' * v (finProdFinEquiv (c', p)) := by
  unfold conv1x1Homeomorph
  rw [ContinuousLinearEquiv.coe_toHomeomorph]
  refine (blockCLE_apply finProdFinEquiv _ v c p).trans ?_
  simp [Matrix.mulVec, dotProduct]

@[simp]
theorem conv1x1Homeomorph_symm_apply (C H W_dim : ℕ) (A : Matrix.GeneralLinearGroup (Fin C) ℝ)
    (v : Fin (C * (H * W_dim)) → ℝ) (c : Fin C) (p : Fin (H * W_dim)) :
    (conv1x1Homeomorph C H W_dim A).symm v (finProdFinEquiv (c, p)) =
      ∑ c' : Fin C,
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin C) ℝ) : Matrix (Fin C) (Fin C) ℝ) c c' *
          v (finProdFinEquiv (c', p)) := by
  unfold conv1x1Homeomorph
  rw [ContinuousLinearEquiv.coe_symm_toHomeomorph]
  refine (blockCLE_symm_apply finProdFinEquiv _ v c p).trans ?_
  have hmat : (((Matrix.GeneralLinearGroup.toLin A)⁻¹ :
      ((Fin C → ℝ) →ₗ[ℝ] (Fin C → ℝ))ˣ) : (Fin C → ℝ) →ₗ[ℝ] (Fin C → ℝ)) =
      Matrix.toLin' ((A⁻¹ : Matrix.GeneralLinearGroup (Fin C) ℝ) : Matrix (Fin C) (Fin C) ℝ) := by
    rw [← map_inv]; rfl
  change (((Matrix.GeneralLinearGroup.toLin A)⁻¹ :
      ((Fin C → ℝ) →ₗ[ℝ] (Fin C → ℝ))ˣ) : (Fin C → ℝ) →ₗ[ℝ] (Fin C → ℝ))
      (fun r ↦ v (finProdFinEquiv (r, p))) c = _
  rw [hmat, Matrix.toLin'_apply, Matrix.mulVec]; rfl

/-- `conv1x1Homeomorph` has constant Fréchet derivative `conv1x1CLM C H W_dim A`. -/
theorem hasFDerivAt_conv1x1Homeomorph (C H W_dim : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin C) ℝ) (y : Fin (C * (H * W_dim)) → ℝ) :
    HasFDerivAt (conv1x1Homeomorph C H W_dim A)
      (conv1x1CLM C H W_dim (A : Matrix (Fin C) (Fin C) ℝ)) y := by
  have hfun : (conv1x1Homeomorph C H W_dim A :
      (Fin (C * (H * W_dim)) → ℝ) → (Fin (C * (H * W_dim)) → ℝ)) =
      conv1x1CLM C H W_dim (A : Matrix (Fin C) (Fin C) ℝ) := by
    funext v; ext idx
    obtain ⟨⟨c, p⟩, rfl⟩ := finProdFinEquiv.surjective idx
    rw [conv1x1CLM_apply, conv1x1Homeomorph_apply]
  rw [hfun]
  exact (conv1x1CLM C H W_dim (A : Matrix (Fin C) (Fin C) ℝ)).hasFDerivAt

/-- Exact Jacobian determinant of `conv1x1CLM`: `M.det ^ (H * W_dim)`. -/
theorem det_conv1x1CLM (C H W_dim : ℕ) (M : Matrix (Fin C) (Fin C) ℝ) :
    (conv1x1CLM C H W_dim M).det = M.det ^ (H * W_dim) := by
  unfold conv1x1CLM
  rw [det_blockCLM]
  have hdet : ((LinearMap.toContinuousLinearMap (Matrix.toLin' M) :
      (Fin C → ℝ) →L[ℝ] (Fin C → ℝ))).det = M.det := by
    change LinearMap.det (Matrix.toLin' M) = M.det
    exact LinearMap.det_toLin' M
  simp [hdet]

/-- Exact log-absolute-determinant of `conv1x1CLM` for `A : GL (Fin C) ℝ`. -/
theorem log_abs_det_conv1x1CLM (C H W_dim : ℕ) (A : Matrix.GeneralLinearGroup (Fin C) ℝ) :
    Real.log |(conv1x1CLM C H W_dim (A : Matrix (Fin C) (Fin C) ℝ)).det| =
      (H * W_dim : ℝ) * Real.log |(A : Matrix (Fin C) (Fin C) ℝ).det| := by
  rw [det_conv1x1CLM, abs_pow, Real.log_pow, Nat.cast_mul]

/-- Explicit `Squeeze` coordinate equivalence reducing `2 × 2` spatial patches into `4`
channels. -/
def squeezeEquiv (C H W_dim : ℕ) :
    Fin C × Fin (2 * H) × Fin (2 * W_dim) ≃ Fin (4 * C) × Fin H × Fin W_dim :=
  let eH := (finProdFinEquiv.trans (finCongr (Nat.mul_comm H 2))).symm
  let eW := (finProdFinEquiv.trans (finCongr (Nat.mul_comm W_dim 2))).symm
  let eC := (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin C))).trans finProdFinEquiv
  let eMid : Fin C × (Fin H × Fin 2) × (Fin W_dim × Fin 2) ≃
      ((Fin 2 × Fin 2) × Fin C) × Fin H × Fin W_dim :=
    { toFun := fun ⟨c, ⟨h, bh⟩, ⟨w, bw⟩⟩ ↦ ⟨⟨⟨bh, bw⟩, c⟩, ⟨h, w⟩⟩
      invFun := fun ⟨⟨⟨bh, bw⟩, c⟩, ⟨h, w⟩⟩ ↦ ⟨c, ⟨h, bh⟩, ⟨w, bw⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  ((Equiv.prodCongr (Equiv.refl (Fin C)) (Equiv.prodCongr eH eW)).trans eMid).trans
    (Equiv.prodCongr eC (Equiv.refl (Fin H × Fin W_dim)))

private def finTwoProdEquiv (α : Type*) : Fin 2 × α ≃ α ⊕ α where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun | Sum.inl a => (0, a) | Sum.inr a => (1, a)
  left_inv | ⟨i, a⟩ => by fin_cases i <;> rfl
  right_inv | Sum.inl _ => rfl | Sum.inr _ => rfl

/-- Explicit `Split` coordinate equivalence partitioning `2 * C` channels into two `C`-channel
halves. -/
def splitEquiv (C H W_dim : ℕ) :
    Fin (2 * C) × Fin H × Fin W_dim ≃
      (Fin C × Fin H × Fin W_dim) ⊕ (Fin C × Fin H × Fin W_dim) :=
  ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin H × Fin W_dim))).trans
    (Equiv.prodAssoc (Fin 2) (Fin C) (Fin H × Fin W_dim))).trans
    (finTwoProdEquiv (Fin C × Fin H × Fin W_dim))

/-- Function-space `Split` equivalence separating a `2 * C`-channel tensor into two `C`-channel
halves. -/
def splitTensorEquiv (C H W_dim : ℕ) :
    (Fin (2 * C) × Fin H × Fin W_dim → ℝ) ≃
      (Fin C × Fin H × Fin W_dim → ℝ) × (Fin C × Fin H × Fin W_dim → ℝ) :=
  (Equiv.arrowCongr (splitEquiv C H W_dim) (Equiv.refl ℝ)).trans
    (Equiv.sumArrowEquivProdArrow _ _ ℝ)

/-- Flattened `Squeeze` index equivalence. -/
def squeezeFlatEquiv (C H W_dim : ℕ) :
    Fin (C * ((2 * H) * (2 * W_dim))) ≃ Fin ((4 * C) * (H * W_dim)) :=
  ((tensorFlatEquiv C (2 * H) (2 * W_dim)).symm.trans (squeezeEquiv C H W_dim)).trans
    (tensorFlatEquiv (4 * C) H W_dim)

/-- Flattened `Split` index equivalence. -/
def splitFlatEquiv (C H W_dim : ℕ) :
    Fin ((2 * C) * (H * W_dim)) ≃ Fin (C * (H * W_dim)) ⊕ Fin (C * (H * W_dim)) :=
  ((tensorFlatEquiv (2 * C) H W_dim).symm.trans (splitEquiv C H W_dim)).trans
    (Equiv.sumCongr (tensorFlatEquiv C H W_dim) (tensorFlatEquiv C H W_dim))

/-- `Squeeze` permutation on `Fin ((4 * C) * (H * W_dim))`. -/
def squeezePerm (C H W_dim : ℕ) : Equiv.Perm (Fin ((4 * C) * (H * W_dim))) :=
  (squeezeFlatEquiv C H W_dim).symm.trans (finCongr (by ring))

/-- `Split` permutation on `Fin ((2 * C) * (H * W_dim))`. -/
def splitPerm (C H W_dim : ℕ) : Equiv.Perm (Fin ((2 * C) * (H * W_dim))) :=
  (splitFlatEquiv C H W_dim).trans (finSumFinEquiv.trans (finCongr (by ring)))

/-- `Squeeze` permutation layer homeomorphism via `Analysis.permLayerHomeomorph`. -/
def squeezePermHomeomorph (C H W_dim : ℕ) :
    (Fin ((4 * C) * (H * W_dim)) → ℝ) ≃ₜ (Fin ((4 * C) * (H * W_dim)) → ℝ) :=
  Analysis.permLayerHomeomorph (squeezePerm C H W_dim)

/-- `Split` permutation layer homeomorphism via `Analysis.permLayerHomeomorph`. -/
def splitPermHomeomorph (C H W_dim : ℕ) :
    (Fin ((2 * C) * (H * W_dim)) → ℝ) ≃ₜ (Fin ((2 * C) * (H * W_dim)) → ℝ) :=
  Analysis.permLayerHomeomorph (splitPerm C H W_dim)

/-- `Squeeze` and `Split` permutation layers have unit absolute Jacobian determinant and zero
log-determinant. -/
theorem log_abs_det_squeeze_and_split (C H W_dim : ℕ) :
    (|(Analysis.permLayerCLM (squeezePerm C H W_dim)).det| = 1 ∧
      Real.log |(Analysis.permLayerCLM (squeezePerm C H W_dim)).det| = 0) ∧
    (|(Analysis.permLayerCLM (splitPerm C H W_dim)).det| = 1 ∧
      Real.log |(Analysis.permLayerCLM (splitPerm C H W_dim)).det| = 0) := by
  have hs := Analysis.abs_det_permLayerCLM (squeezePerm C H W_dim)
  have hp := Analysis.abs_det_permLayerCLM (splitPerm C H W_dim)
  exact ⟨⟨hs, by rw [hs, Real.log_one]⟩, ⟨hp, by rw [hp, Real.log_one]⟩⟩

end Papers.arxiv_2410_14634
