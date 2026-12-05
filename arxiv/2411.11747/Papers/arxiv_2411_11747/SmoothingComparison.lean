module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Starnes, Guannan Zhang, Viktor
   Reshniak, Clayton Webster, "Anisotropic Gaussian Smoothing for Gradient-based Optimization",
   arXiv:2411.11747, https://arxiv.org/abs/2411.11747. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2411_11747.GaussianDifferentiation
public import Papers.arxiv_2411_11747.GaussianMoments
public import Papers.arxiv_2411_11747.SmoothingProperties
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Semigroup Composition and Matrix Comparison Bounds for Gaussian Smoothing

Iterated smoothing semigroup composition identity (`(f_S)_T = f_{√(S^2 + T^2)}`) and matrix
comparison bounds bounding `|f_S(x) - f_T(x)|` under Loewner order, simultaneous orthogonal
diagonalization (commuting matrices), and general symmetric smoothing matrices.

## Main declarations

* `Papers.arxiv_2411_11747.posSemidef_sq_of_isSymm`: square of a real symmetric matrix is
  positive semidefinite.
* `Papers.arxiv_2411_11747.gaussianSmooth_gaussianSmooth_eq_of_bound`,
  `Papers.arxiv_2411_11747.gaussianSmooth_gaussianSmooth_eq`: iterated smoothing semigroup
  identity (`\label{lem:different_smoothing_values}` part (a)).
* `Papers.arxiv_2411_11747.abs_gaussianSmooth_sub_le_of_posSemidef`: Loewner-order comparison
  bound (`\label{lem:different_smoothing_values}` part (c)).
* `Papers.arxiv_2411_11747.exists_unitary_diagonal_sq_of_commute`,
  `Papers.arxiv_2411_11747.abs_gaussianSmooth_sub_le_of_diagonal_sq`,
  `Papers.arxiv_2411_11747.exists_eigenvalues_abs_gaussianSmooth_sub_le_of_commute`,
  `Papers.arxiv_2411_11747.abs_gaussianSmooth_sub_le_of_commute`,
  `Papers.arxiv_2411_11747.abs_gaussianSmooth_sub_le_general`: commuting and general symmetric
  matrix-comparison bounds (`\label{lem:different_smoothing_values}` part (b)).
* `Papers.arxiv_2411_11747.different_smoothing_commute_sq_counterexample`: explicit `d = 1`
  counterexample refuting the outer-squared commuting bound in
  `\label{lem:different_smoothing_values}` part (b).

## Source correspondence

From `main.tex` (`arXiv:2411.11747v1`), Section 2 and Appendix A:

* `\label{lem:different_smoothing_values}`: `gaussianSmooth_gaussianSmooth_eq`,
  `abs_gaussianSmooth_sub_le_of_commute`, `exists_eigenvalues_abs_gaussianSmooth_sub_le_of_commute`,
  `abs_gaussianSmooth_sub_le_general`, `abs_gaussianSmooth_sub_le_of_posSemidef`,
  `different_smoothing_commute_sq_counterexample`.

## Formalization Notes

In `lem:different_smoothing_values` part (b), the outer-squared commuting bound is refuted on
`d = 1` (`different_smoothing_commute_sq_counterexample`) and formalized without the outer squares
(`exists_eigenvalues_abs_gaussianSmooth_sub_le_of_commute`, `abs_gaussianSmooth_sub_le_of_commute`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_11747

section ComparisonBounds

variable {d : ℕ}

private lemma quadratic_growth_of_hasLipschitzGrad_comp {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (v : EuclideanSpace ℝ (Fin d)) :
    |f v| ≤ |f 0| + ‖gradf 0‖ * ‖v‖ + (L / 2) * ‖v‖ ^ 2 := by
  have hsand := hf.abs_sub_sub_inner_le 0 v; rw [sub_zero] at hsand
  linarith [abs_sub_abs_le_abs_sub (f v) (f 0),
    abs_sub_abs_le_abs_sub (f v - f 0) ⟪gradf 0, v⟫, abs_real_inner_le_norm (gradf 0) v]

/-- The square of a real symmetric matrix is positive semidefinite. -/
theorem posSemidef_sq_of_isSymm {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) :
    (S ^ 2).PosSemidef := by
  rw [sq]; nth_rewrite 1 [← hS.eq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self S

private lemma isSymm_cfc_sqrt (A : Matrix (Fin d) (Fin d) ℝ) : (CFC.sqrt A).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq

private lemma gaussianSmooth_sqrt_sq {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmooth (CFC.sqrt (S ^ 2)) f x = gaussianSmooth S f x := by
  rw [gaussianSmooth_eq_integral_multivariateGaussian (CFC.sqrt (S ^ 2)) hf x,
    gaussianSmooth_eq_integral_multivariateGaussian S hf x,
    (posSemidef_sq_of_isSymm hS).sqrt_mul_transpose_sqrt, hS.eq, ← sq]

/-- Semigroup composition identity for iterated Gaussian smoothing of measurable functions with
quadratic growth: for symmetric `S` and `T`,
`gaussianSmooth T (gaussianSmooth S f) x = gaussianSmooth (CFC.sqrt (S ^ 2 + T ^ 2)) f x`. -/
theorem gaussianSmooth_gaussianSmooth_eq_of_bound
    {S T : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hTsymm : T.IsSymm)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) {C₀ C₁ C₂ : ℝ}
    (hbound : ∀ v, |f v| ≤ C₀ + C₁ * ‖v‖ + C₂ * ‖v‖ ^ 2) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmooth T (gaussianSmooth S f) x =
      gaussianSmooth (CFC.sqrt (S ^ 2 + T ^ 2)) f x := by
  have hSmeas : Measurable (gaussianSmooth S f) := by
    rw [show gaussianSmooth S f = fun y : EuclideanSpace ℝ (Fin d) ↦
        ∫ u : EuclideanSpace ℝ (Fin d), f (y + S.toEuclideanLin u) ∂(gaussianWeightMeasure d)
      from funext (gaussianSmooth_eq_integral_gaussianWeightMeasure S f)]
    have hunc : StronglyMeasurable (Function.uncurry fun y u : EuclideanSpace ℝ (Fin d) ↦
        f (y + S.toEuclideanLin u)) :=
      (hf.comp (continuous_fst.add
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous.comp
          continuous_snd)).measurable).stronglyMeasurable
    exact hunc.integral_prod_right.measurable
  have hS2_psd := posSemidef_sq_of_isSymm hSsymm; have hT2_psd := posSemidef_sq_of_isSymm hTsymm
  have hST_psd := hS2_psd.add hT2_psd
  let H : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt (S ^ 2 + T ^ 2)
  let μS : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 ((1 / 2 : ℝ) • S ^ 2)
  let μT : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 ((1 / 2 : ℝ) • T ^ 2)
  let μST : Measure (EuclideanSpace ℝ (Fin d)) :=
    multivariateGaussian 0 ((1 / 2 : ℝ) • (S ^ 2 + T ^ 2))
  have hconv : μT ∗ μS = μST := by
    rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0
      (hT2_psd.smul (by norm_num)) (hS2_psd.smul (by norm_num))]
    simp [μST, add_comm, smul_add]
  have hLHS : gaussianSmooth T (gaussianSmooth S f) x =
      ∫ w : EuclideanSpace ℝ (Fin d), ∫ z : EuclideanSpace ℝ (Fin d),
        f (x + (w + z)) ∂μS ∂μT := by
    rw [gaussianSmooth_eq_integral_multivariateGaussian T hSmeas x,
      show T * T.transpose = T ^ 2 by rw [hTsymm.eq, sq]]
    refine integral_congr_ae (.of_forall fun w ↦ ?_); dsimp only
    rw [gaussianSmooth_eq_integral_multivariateGaussian S hf (x + w),
      show S * S.transpose = S ^ 2 by rw [hSsymm.eq, sq]]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [add_assoc])
  have hRHS : gaussianSmooth H f x = ∫ y : EuclideanSpace ℝ (Fin d), f (x + y) ∂μST := by
    rw [gaussianSmooth_eq_integral_multivariateGaussian H hf x, hST_psd.sqrt_mul_transpose_sqrt]
  have hint_μST : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ f (x + y)) μST := by
    have hmap : μST = (gaussianWeightMeasure d).map
        (fun u : EuclideanSpace ℝ (Fin d) ↦ H.toEuclideanLin u) := by
      let Lmat : Matrix (Fin d) (Fin d) ℝ := (Real.sqrt 2)⁻¹ • H
      have h1 : (stdGaussian (EuclideanSpace ℝ (Fin d))).map
          (fun z ↦ Lmat.toEuclideanLin z + 0) = μST := by
        rw [stdGaussian_eq_multivariateGaussian_one d,
          TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one Lmat 0]
        simp only [map_zero, add_zero, mul_one]; congr 1
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
          Real.mul_self_sqrt zero_le_two, one_div, hST_psd.sqrt_mul_transpose_sqrt]
      rw [← h1, gaussianWeightMeasure_def, ← map_invSqrtTwo_stdGaussian d,
        Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1; ext z i; simp [Lmat, Matrix.toLpLin_apply, Matrix.mulVec_smul]
    rw [hmap]
    exact (integrable_map_measure ((hf.comp (by fun_prop)).aestronglyMeasurable) (by fun_prop)).2
      (integrable_gaussianWeight_of_mul_exp_neg_norm_sq
        (integrable_gaussianSmooth_of_bound hf hbound H x))
  rw [hLHS, hRHS, ← hconv, MeasureTheory.integral_conv (hconv ▸ hint_μST)]

/-- Semigroup composition identity for iterated Gaussian smoothing of `L`-smooth functions:
for symmetric `S` and `T`,
`gaussianSmooth T (gaussianSmooth S f) x = gaussianSmooth (CFC.sqrt (S ^ 2 + T ^ 2)) f x`. -/
theorem gaussianSmooth_gaussianSmooth_eq
    {S T : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hTsymm : T.IsSymm)
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSmooth T (gaussianSmooth S f) x = gaussianSmooth (CFC.sqrt (S ^ 2 + T ^ 2)) f x :=
  gaussianSmooth_gaussianSmooth_eq_of_bound hSsymm hTsymm hf.continuous.measurable
    (quadratic_growth_of_hasLipschitzGrad_comp hf) x

private lemma abs_gaussianSmooth_sub_le_of_sub_posSemidef
    {S T : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hTsymm : T.IsSymm)
    (hTS : (T ^ 2 - S ^ 2).PosSemidef) {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (x : EuclideanSpace ℝ (Fin d)) :
    |gaussianSmooth T f x - gaussianSmooth S f x| ≤ (L * d / 4) * ‖T ^ 2 - S ^ 2‖ := by
  let H : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt (T ^ 2 - S ^ 2)
  have hH_symm : H.IsSymm := isSymm_cfc_sqrt (T ^ 2 - S ^ 2)
  have hH_sq : H ^ 2 = T ^ 2 - S ^ 2 := by
    rw [sq]; exact CFC.sqrt_mul_sqrt_self (T ^ 2 - S ^ 2) hTS.nonneg
  have hT_eq : gaussianSmooth T f x = gaussianSmooth H (gaussianSmooth S f) x := by
    rw [gaussianSmooth_gaussianSmooth_eq hSsymm hH_symm hf x,
      show S ^ 2 + H ^ 2 = T ^ 2 by rw [hH_sq, add_sub_cancel],
      gaussianSmooth_sqrt_sq hTsymm hf.continuous.measurable x]
  have hH_norm_sq : ‖H‖ ^ 2 = ‖T ^ 2 - S ^ 2‖ := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self H,
      Matrix.conjTranspose_eq_transpose_of_trivial, hH_symm.eq, ← sq, hH_sq]
  rw [hT_eq, ← hH_norm_sq]
  exact abs_gaussianSmooth_sub_le (gaussianSmooth_hasLipschitzGrad hf S) H x

/-- Loewner-order comparison bound for Gaussian smoothing: when `T ^ 2 - S ^ 2` or
`S ^ 2 - T ^ 2` is positive semidefinite,
`|gaussianSmooth S f x - gaussianSmooth T f x| ≤ (L * d / 4) * ‖T ^ 2 - S ^ 2‖`. -/
theorem abs_gaussianSmooth_sub_le_of_posSemidef
    {S T : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hTsymm : T.IsSymm)
    (hpsd : (T ^ 2 - S ^ 2).PosSemidef ∨ (S ^ 2 - T ^ 2).PosSemidef)
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (x : EuclideanSpace ℝ (Fin d)) :
    |gaussianSmooth S f x - gaussianSmooth T f x| ≤ (L * d / 4) * ‖T ^ 2 - S ^ 2‖ := by
  rcases hpsd with hTS | hST
  · rw [abs_sub_comm]; exact abs_gaussianSmooth_sub_le_of_sub_posSemidef hSsymm hTsymm hTS hf x
  · rw [norm_sub_rev]; exact abs_gaussianSmooth_sub_le_of_sub_posSemidef hTsymm hSsymm hST hf x

private lemma unitary_mul_diagonal_mul_star_eq_of_eigenvectors
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (M : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ)
    (hw : ∀ j, M.toEuclideanLin (b j) = w j • b j) :
    let U : Matrix.unitaryGroup (Fin d) ℝ :=
      ⟨(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.toMatrix b.toBasis,
        (EuclideanSpace.basisFun (Fin d) ℝ).toMatrix_orthonormalBasis_mem_unitary b⟩
    M = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal w *
      star (U : Matrix (Fin d) (Fin d) ℝ) := by
  intro U; apply Matrix.toEuclideanLin.injective; apply b.toBasis.ext; intro j
  rw [OrthonormalBasis.coe_toBasis, hw j]
  have hstar : (star (U : Matrix (Fin d) (Fin d) ℝ)) * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hU_col : (U : Matrix (Fin d) (Fin d) ℝ) *ᵥ Pi.single j 1 = (b j).ofLp := by
    ext i; rw [Matrix.mulVec_single_one]; simp [U, Module.Basis.toMatrix_apply]
  apply WithLp.ofLp_injective 2
  rw [Matrix.toLpLin_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp]
  have hdiag_j : Matrix.diagonal w *ᵥ Pi.single j (1 : ℝ) = w j • Pi.single j 1 := by
    ext i; by_cases hi : i = j <;> simp [hi]
  have h1 : ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal w *
      star (U : Matrix (Fin d) (Fin d) ℝ)) *ᵥ (b j).ofLp =
      (U : Matrix (Fin d) (Fin d) ℝ) *ᵥ (Matrix.diagonal w *ᵥ
        ((star (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
          Pi.single j 1)) := by
    rw [← hU_col]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, hstar, Matrix.one_mulVec, hdiag_j, Matrix.mulVec_smul, hU_col]

private lemma eigen_nonneg_of_isSymm
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm)
    {w : Fin d → ℝ} (hw : ∀ j, (S ^ 2).toEuclideanLin (b j) = w j • b j) (j : Fin d) :
    0 ≤ w j := by
  have h1 : ⟪b j, (S ^ 2).toEuclideanLin (b j)⟫ = w j := by
    rw [hw j, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
  have h2 : ⟪b j, (S ^ 2).toEuclideanLin (b j)⟫ = ‖S.toEuclideanLin (b j)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hSsymm.eq, sq] using
      (Matrix.inner_toEuclideanLin_toEuclideanLin S 1 (b j)).symm
  linarith [sq_nonneg ‖S.toEuclideanLin (b j)‖]

/-- Simultaneous orthogonal diagonalization of `S ^ 2` and `T ^ 2` for commuting real
symmetric matrices `S` and `T`. -/
theorem exists_unitary_diagonal_sq_of_commute
    {S T : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hTsymm : T.IsSymm)
    (hcomm : S * T = T * S) : ∃ (U : Matrix.unitaryGroup (Fin d) ℝ) (σ τ : Fin d → ℝ),
      (∀ i, 0 ≤ σ i) ∧ (∀ i, 0 ≤ τ i) ∧
        S ^ 2 = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ *
          star (U : Matrix (Fin d) (Fin d) ℝ) ∧
        T ^ 2 = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal τ *
          star (U : Matrix (Fin d) (Fin d) ℝ) := by
  classical
  have hS2_herm : (S ^ 2).IsHermitian := (posSemidef_sq_of_isSymm hSsymm).isHermitian
  have hT2_herm : (T ^ 2).IsHermitian := (posSemidef_sq_of_isSymm hTsymm).isHermitian
  let A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := (S ^ 2).toEuclideanLin
  let B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := (T ^ 2).toEuclideanLin
  have hAsymm : A.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS2_herm
  have hBsymm : B.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hT2_herm
  have hST2 : S ^ 2 * T ^ 2 = T ^ 2 * S ^ 2 := by
    calc S ^ 2 * T ^ 2 = S * (S * T) * T := by simp only [sq, Matrix.mul_assoc]
      _ = S * (T * S) * T := by rw [hcomm]
      _ = (S * T) * (S * T) := by simp only [Matrix.mul_assoc]
      _ = (T * S) * (T * S) := by rw [hcomm]
      _ = T * (S * T) * S := by simp only [Matrix.mul_assoc]
      _ = T * (T * S) * S := by rw [hcomm]
      _ = T ^ 2 * S ^ 2 := by simp only [sq, Matrix.mul_assoc]
  have hAB : Commute A B := by
    rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    change (S ^ 2).toEuclideanLin.comp (T ^ 2).toEuclideanLin =
      (T ^ 2).toEuclideanLin.comp (S ^ 2).toEuclideanLin
    rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, hST2]
  let V : ℝ × ℝ → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun p ↦
    Module.End.eigenspace A p.2 ⊓ Module.End.eigenspace B p.1
  have hV : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_commute hAsymm hBsymm hAB
  have hO := LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hAsymm hBsymm
  let J := {p : ℝ × ℝ // V p ≠ ⊥}
  let _ : Fintype J := hV.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hVJ : DirectSum.IsInternal fun p : J ↦ V p := DirectSum.isInternal_ne_bot_iff.mpr hV
  have hOJ := hO.comp (Subtype.val_injective (p := fun p ↦ V p ≠ ⊥))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let b := hVJ.subordinateOrthonormalBasis hdim hOJ
  let χ : Fin d → J := fun j ↦ hVJ.subordinateOrthonormalBasisIndex hdim j hOJ
  let σ : Fin d → ℝ := fun j ↦ (χ j).1.2; let τ : Fin d → ℝ := fun j ↦ (χ j).1.1
  have hAb : ∀ j : Fin d, A (b j) = σ j • b j := fun j ↦
    Module.End.mem_eigenspace_iff.mp (hVJ.subordinateOrthonormalBasis_subordinate hdim j hOJ).1
  have hBb : ∀ j : Fin d, B (b j) = τ j • b j := fun j ↦
    Module.End.mem_eigenspace_iff.mp (hVJ.subordinateOrthonormalBasis_subordinate hdim j hOJ).2
  let U : Matrix.unitaryGroup (Fin d) ℝ :=
    ⟨(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin d) ℝ).toMatrix_orthonormalBasis_mem_unitary b⟩
  exact ⟨U, σ, τ, eigen_nonneg_of_isSymm b hSsymm hAb, eigen_nonneg_of_isSymm b hTsymm hBb,
    unitary_mul_diagonal_mul_star_eq_of_eigenvectors b (S ^ 2) σ hAb,
    unitary_mul_diagonal_mul_star_eq_of_eigenvectors b (T ^ 2) τ hBb⟩

private lemma isSymm_conj_unitary_diagonal
    (U : Matrix.unitaryGroup (Fin d) ℝ) (w : Fin d → ℝ) :
    ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal w *
      star (U : Matrix (Fin d) (Fin d) ℝ)).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
    star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose,
    (Matrix.isHermitian_diagonal w).eq, Matrix.mul_assoc]

private lemma conj_diagonal_sub (U : Matrix.unitaryGroup (Fin d) ℝ) (u v : Fin d → ℝ) :
    (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal u * star (U : Matrix (Fin d) (Fin d) ℝ) -
      (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal v * star (U : Matrix (Fin d) (Fin d) ℝ) =
      (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ u i - v i) *
        star (U : Matrix (Fin d) (Fin d) ℝ) := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]

private lemma conj_unitary_diagonal_sq
    (U : Matrix.unitaryGroup (Fin d) ℝ) (w : Fin d → ℝ) :
    ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal w *
      star (U : Matrix (Fin d) (Fin d) ℝ)) ^ 2 =
      (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ w i * w i) *
        star (U : Matrix (Fin d) (Fin d) ℝ) := by
  have hstar : (star (U : Matrix (Fin d) (Fin d) ℝ)) * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  rw [sq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star (U : Matrix (Fin d) (Fin d) ℝ)) (U : Matrix (Fin d) (Fin d) ℝ),
    hstar, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal w) (Matrix.diagonal w),
    Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]

private lemma norm_conj_unitary_diagonal
    (U : Matrix.unitaryGroup (Fin d) ℝ) (w : Fin d → ℝ) :
    ‖(U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal w *
      star (U : Matrix (Fin d) (Fin d) ℝ)‖ = ‖w‖ := by
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]

private lemma diagonal_nonneg_of_sq_eq_conj
    {S : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm)
    (U : Matrix.unitaryGroup (Fin d) ℝ) {w : Fin d → ℝ}
    (hS : S ^ 2 = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal w *
      star (U : Matrix (Fin d) (Fin d) ℝ)) (i : Fin d) : 0 ≤ w i := by
  have hstar : (star (U : Matrix (Fin d) (Fin d) ℝ)) * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have h1 : Matrix.diagonal w = star (U : Matrix (Fin d) (Fin d) ℝ) * (S ^ 2) *
        (star (U : Matrix (Fin d) (Fin d) ℝ))ᴴ := by
    rw [← Matrix.star_eq_conjTranspose, star_star, hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hstar, Matrix.one_mul, Matrix.mul_assoc (Matrix.diagonal w), hstar, Matrix.mul_one]
  exact (Matrix.posSemidef_diagonal_iff.mp
    (h1 ▸ (posSemidef_sq_of_isSymm hSsymm).mul_mul_conjTranspose_same _)) i

/-- Eigenvalue-difference comparison bound for Gaussian smoothing when `S ^ 2` and `T ^ 2`
are simultaneously diagonalized by an orthogonal matrix `U` with eigenvalues `σ` and `τ`:
`|gaussianSmooth S f x - gaussianSmooth T f x| ≤
(L * d / 4) * (‖fun i ↦ max (σ i - τ i) 0‖ + ‖fun i ↦ max (τ i - σ i) 0‖)`. -/
theorem abs_gaussianSmooth_sub_le_of_diagonal_sq
    {S T : Matrix (Fin d) (Fin d) ℝ} (U : Matrix.unitaryGroup (Fin d) ℝ) {σ τ : Fin d → ℝ}
    (hS : S ^ 2 = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ *
      star (U : Matrix (Fin d) (Fin d) ℝ))
    (hT : T ^ 2 = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal τ *
      star (U : Matrix (Fin d) (Fin d) ℝ)) (hSsymm : S.IsSymm) (hTsymm : T.IsSymm)
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (x : EuclideanSpace ℝ (Fin d)) :
    |gaussianSmooth S f x - gaussianSmooth T f x| ≤ (L * d / 4) *
        (‖fun i : Fin d ↦ max (σ i - τ i) 0‖ + ‖fun i : Fin d ↦ max (τ i - σ i) 0‖) := by
  let D : Matrix (Fin d) (Fin d) ℝ :=
    (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ Real.sqrt (min (σ i) (τ i))) *
      star (U : Matrix (Fin d) (Fin d) ℝ)
  have hD_symm : D.IsSymm := isSymm_conj_unitary_diagonal U _
  have hD_sq : D ^ 2 = (U : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.diagonal (fun i ↦ min (σ i) (τ i)) * star (U : Matrix (Fin d) (Fin d) ℝ) := by
    rw [conj_unitary_diagonal_sq]
    exact congrArg
      (fun M ↦ (U : Matrix (Fin d) (Fin d) ℝ) * M * star (U : Matrix (Fin d) (Fin d) ℝ))
      (congrArg Matrix.diagonal (funext fun i ↦ Real.mul_self_sqrt
        (le_min (diagonal_nonneg_of_sq_eq_conj hSsymm U hS i)
          (diagonal_nonneg_of_sq_eq_conj hTsymm U hT i))))
  have hD_sq' : D ^ 2 = (U : Matrix (Fin d) (Fin d) ℝ) *
      Matrix.diagonal (fun i ↦ min (τ i) (σ i)) * star (U : Matrix (Fin d) (Fin d) ℝ) := by
    simpa [min_comm] using hD_sq
  have hsub_min_psd : ∀ a b : Fin d → ℝ,
      ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal a * star (U : Matrix (Fin d) (Fin d) ℝ) -
        (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ min (a i) (b i)) *
          star (U : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := fun a b ↦ by
    rw [conj_diagonal_sub]
    exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      by linarith [min_le_left (a i) (b i)]).mul_mul_conjTranspose_same _
  have hsub_min_norm : ∀ a b : Fin d → ℝ,
      ‖(U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal a * star (U : Matrix (Fin d) (Fin d) ℝ) -
        (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ min (a i) (b i)) *
          star (U : Matrix (Fin d) (Fin d) ℝ)‖ = ‖fun i : Fin d ↦ max (a i - b i) 0‖ := fun a b ↦ by
    rw [conj_diagonal_sub, norm_conj_unitary_diagonal]
    refine congrArg norm (funext fun i ↦ ?_)
    rcases le_total (a i) (b i) with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (by linarith)]
    · rw [min_eq_right h, max_eq_left (by linarith)]
  have hSD_bd := abs_gaussianSmooth_sub_le_of_posSemidef hD_symm hSsymm
    (.inl (hS ▸ hD_sq ▸ hsub_min_psd σ τ)) hf x
  have hTD_bd := abs_gaussianSmooth_sub_le_of_posSemidef hD_symm hTsymm
    (.inl (hT ▸ hD_sq' ▸ hsub_min_psd τ σ)) hf x
  have hSD_norm := hsub_min_norm σ τ; rw [← hS, ← hD_sq] at hSD_norm; rw [hSD_norm] at hSD_bd
  have hTD_norm := hsub_min_norm τ σ; rw [← hT, ← hD_sq'] at hTD_norm; rw [hTD_norm] at hTD_bd
  have htri : |gaussianSmooth S f x - gaussianSmooth T f x| ≤
      |gaussianSmooth D f x - gaussianSmooth S f x| +
        |gaussianSmooth D f x - gaussianSmooth T f x| := by
    rw [abs_sub_comm (gaussianSmooth D f x) (gaussianSmooth S f x)]
    exact abs_sub_le (gaussianSmooth S f x) (gaussianSmooth D f x) (gaussianSmooth T f x)
  linarith

/-- Existential simultaneous-eigenvalue comparison bound for commuting symmetric smoothing
matrices `S` and `T` (without the spurious outer squares). -/
theorem exists_eigenvalues_abs_gaussianSmooth_sub_le_of_commute
    {S T : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hTsymm : T.IsSymm)
    (hcomm : S * T = T * S) {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ (U : Matrix.unitaryGroup (Fin d) ℝ) (σ τ : Fin d → ℝ),
      S ^ 2 = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal σ *
        star (U : Matrix (Fin d) (Fin d) ℝ) ∧
      T ^ 2 = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal τ *
        star (U : Matrix (Fin d) (Fin d) ℝ) ∧
      |gaussianSmooth S f x - gaussianSmooth T f x| ≤ (L * d / 4) *
          (‖fun i : Fin d ↦ max (σ i - τ i) 0‖ + ‖fun i : Fin d ↦ max (τ i - σ i) 0‖) := by
  obtain ⟨U, σ, τ, _, _, hS, hT⟩ := exists_unitary_diagonal_sq_of_commute hSsymm hTsymm hcomm
  exact ⟨U, σ, τ, hS, hT, abs_gaussianSmooth_sub_le_of_diagonal_sq U hS hT hSsymm hTsymm hf x⟩

private lemma cfc_diagonal_eq {n : Type*} [Fintype n] [DecidableEq n]
    (v : n → ℝ) (g : ℝ → ℝ) : cfc g (Matrix.diagonal v) = Matrix.diagonal (g ∘ v) := by
  classical
  let s : Finset ℝ := Finset.univ.image v
  let q : Polynomial ℝ := Lagrange.interpolate s id g
  have hq : ∀ t ∈ s, q.eval t = g t := fun t ht ↦
    Lagrange.eval_interpolate_at_node g (Set.injOn_id _) ht
  have hspec : ∀ t ∈ spectrum ℝ (Matrix.diagonal v), t ∈ s := by
    intro t ht; by_contra hts
    have hne : ∀ i : n, t - v i ≠ 0 := fun i hi ↦
      hts (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (sub_eq_zero.mp hi).symm⟩)
    let invM : Matrix n n ℝ := Matrix.diagonal fun i ↦ (t - v i)⁻¹
    have hsub_diag : algebraMap ℝ (Matrix n n ℝ) t - Matrix.diagonal v =
        Matrix.diagonal (fun i ↦ t - v i) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Algebra.algebraMap_eq_smul_one]
    have hmul1 : (algebraMap ℝ (Matrix n n ℝ) t - Matrix.diagonal v) * invM = 1 := by
      rw [hsub_diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hne i))
    have hmul2 : invM * (algebraMap ℝ (Matrix n n ℝ) t - Matrix.diagonal v) = 1 := by
      rw [hsub_diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (hne i))
    exact ht ⟨⟨algebraMap ℝ (Matrix n n ℝ) t - Matrix.diagonal v, invM, hmul1, hmul2⟩, rfl⟩
  have hcongr : cfc g (Matrix.diagonal v) = cfc (fun t ↦ q.eval t) (Matrix.diagonal v) :=
    cfc_congr fun t ht ↦ (hq t (hspec t ht)).symm
  have hpoly : cfc (fun t ↦ q.eval t) (Matrix.diagonal v) =
      Polynomial.aeval (Matrix.diagonal v) q :=
    cfc_polynomial q (Matrix.diagonal v) (Matrix.isHermitian_diagonal v).isSelfAdjoint
  have haeval : Polynomial.aeval (Matrix.diagonal v) q =
      Matrix.diagonal (fun i ↦ q.eval (v i)) := by
    induction q using Polynomial.induction_on' with
    | add p r hp hr =>
        simp only [map_add, Polynomial.eval_add, hp, hr, ← Matrix.diagonal_add]
    | monomial k a =>
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, ← Matrix.diagonal_one,
          ← Matrix.diagonal_smul, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hcongr, hpoly, haeval]
  exact congrArg Matrix.diagonal (funext fun i ↦
    hq (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i)))

private lemma cfc_conj_unitary_diagonal
    (U : Matrix.unitaryGroup (Fin d) ℝ) (v : Fin d → ℝ) (g : ℝ → ℝ) :
    cfc g ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal v *
      star (U : Matrix (Fin d) (Fin d) ℝ)) =
      (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (g ∘ v) *
        star (U : Matrix (Fin d) (Fin d) ℝ) := by
  let A : Matrix (Fin d) (Fin d) ℝ :=
    (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal v * star (U : Matrix (Fin d) (Fin d) ℝ)
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_conj_unitary_diagonal U v
  have hAU : A * (U : Matrix (Fin d) (Fin d) ℝ) =
      (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal v := by simp [A, Matrix.mul_assoc]
  have hcfc := hA.cfc_mul_eq_mul_cfc (Matrix.isHermitian_diagonal v) hAU g
  rw [cfc_diagonal_eq] at hcfc
  rw [← Matrix.mul_one (cfc g A), ← Unitary.coe_mul_star_self U, Unitary.coe_star,
    ← Matrix.mul_assoc, hcfc]

/-- Commuting-matrix comparison bound for Gaussian smoothing (expressed in terms of the positive
parts `(S ^ 2 - T ^ 2)^+` and `(T ^ 2 - S ^ 2)^+` via continuous functional calculus, without the
spurious outer squares):
`|gaussianSmooth S f x - gaussianSmooth T f x| ≤
(L * d / 4) * (‖(S^2 - T^2)^+‖ + ‖(T^2 - S^2)^+‖)`. -/
theorem abs_gaussianSmooth_sub_le_of_commute
    {S T : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hTsymm : T.IsSymm)
    (hcomm : S * T = T * S) {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (x : EuclideanSpace ℝ (Fin d)) :
    |gaussianSmooth S f x - gaussianSmooth T f x| ≤ (L * d / 4) *
        (‖cfc (fun t : ℝ ↦ max t 0) (S ^ 2 - T ^ 2)‖ +
          ‖cfc (fun t : ℝ ↦ max t 0) (T ^ 2 - S ^ 2)‖) := by
  obtain ⟨U, σ, τ, _, _, hS, hT⟩ := exists_unitary_diagonal_sq_of_commute hSsymm hTsymm hcomm
  have hbd := abs_gaussianSmooth_sub_le_of_diagonal_sq U hS hT hSsymm hTsymm hf x
  have hST_cfc : ‖cfc (fun t : ℝ ↦ max t 0) (S ^ 2 - T ^ 2)‖ =
      ‖fun i : Fin d ↦ max (σ i - τ i) 0‖ := by
    rw [hS, hT, conj_diagonal_sub, cfc_conj_unitary_diagonal, norm_conj_unitary_diagonal]; rfl
  have hTS_cfc : ‖cfc (fun t : ℝ ↦ max t 0) (T ^ 2 - S ^ 2)‖ =
      ‖fun i : Fin d ↦ max (τ i - σ i) 0‖ := by
    rw [hT, hS, conj_diagonal_sub, cfc_conj_unitary_diagonal, norm_conj_unitary_diagonal]; rfl
  rwa [hST_cfc, hTS_cfc]

private lemma sq_sub_smul_one_eq_conj {S : Matrix (Fin d) (Fin d) ℝ}
    (hS2 : (S ^ 2).IsHermitian) (α : ℝ) : S ^ 2 - α • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (hS2.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (fun i ↦ hS2.eigenvalues i - α) *
        star (hS2.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) := by
  have hdiag : (Matrix.diagonal fun _ : Fin d ↦ α) = α • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hU1 : α • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (hS2.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun _ ↦ α) *
        star (hS2.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Unitary.coe_star,
      Unitary.coe_mul_star_self]
  conv_lhs => rw [hS2.spectral_theorem, Unitary.conjStarAlgAut_apply, hU1]
  exact conj_diagonal_sub hS2.eigenvectorUnitary hS2.eigenvalues (fun _ ↦ α)

private lemma posSemidef_sq_sub_smul_one
    {S : Matrix (Fin d) (Fin d) ℝ} (hS2 : (S ^ 2).IsHermitian)
    {α : ℝ} (hα_S : ∀ i : Fin d, α ≤ hS2.eigenvalues i) :
    (S ^ 2 - α • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  rw [sq_sub_smul_one_eq_conj hS2 α]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    sub_nonneg.2 (hα_S i)).mul_mul_conjTranspose_same _

private lemma norm_sq_sub_smul_one_le (hd : 0 < d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS2_psd : (S ^ 2).PosSemidef)
    (hS2 : (S ^ 2).IsHermitian) {α : ℝ} (hα_S : ∀ i : Fin d, α ≤ hS2.eigenvalues i) :
    ‖S ^ 2 - α • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ ‖S ^ 2‖ - α := by
  rw [sq_sub_smul_one_eq_conj hS2 α, norm_conj_unitary_diagonal,
    hS2.l2_opNorm_eq_norm_eigenvalues]
  have h0_nn : 0 ≤ ‖hS2.eigenvalues‖ - α := by
    have h0 := hα_S ⟨0, hd⟩; have hle := norm_le_pi_norm hS2.eigenvalues ⟨0, hd⟩
    rw [Real.norm_of_nonneg (hS2_psd.eigenvalues_nonneg ⟨0, hd⟩)] at hle; linarith
  refine (pi_norm_le_iff_of_nonneg h0_nn).2 fun i ↦ ?_
  rw [Real.norm_of_nonneg (sub_nonneg.2 (hα_S i))]
  have hle := norm_le_pi_norm hS2.eigenvalues i
  rw [Real.norm_of_nonneg (hS2_psd.eigenvalues_nonneg i)] at hle; linarith

/-- General comparison bound for Gaussian smoothing of `L`-smooth functions under arbitrary
symmetric smoothing matrices `S` and `T`: letting `α` be the minimum of the eigenvalues of
`S ^ 2` and `T ^ 2`,
`|gaussianSmooth S f x - gaussianSmooth T f x| ≤ (L * d / 4) * (‖S ^ 2‖ + ‖T ^ 2‖ - 2 * α)`. -/
theorem abs_gaussianSmooth_sub_le_general
    {S T : Matrix (Fin d) (Fin d) ℝ} (hSsymm : S.IsSymm) (hTsymm : T.IsSymm)
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (x : EuclideanSpace ℝ (Fin d)) :
    let hS2 : (S ^ 2).IsHermitian := (posSemidef_sq_of_isSymm hSsymm).isHermitian
    let hT2 : (T ^ 2).IsHermitian := (posSemidef_sq_of_isSymm hTsymm).isHermitian
    let α : ℝ := ⨅ i : Fin d, min (hS2.eigenvalues i) (hT2.eigenvalues i)
    |gaussianSmooth S f x - gaussianSmooth T f x| ≤
      (L * d / 4) * (‖S ^ 2‖ + ‖T ^ 2‖ - 2 * α) := by
  intro hS2 hT2 α
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hST : gaussianSmooth S f x = gaussianSmooth T f x := by
      simp only [gaussianSmooth_def]; congr 2
    rw [hST, sub_self, abs_zero, Nat.cast_zero, mul_zero, zero_div, zero_mul]
  have hS2_psd := posSemidef_sq_of_isSymm hSsymm
  have hT2_psd := posSemidef_sq_of_isSymm hTsymm
  have hα_nn : 0 ≤ α := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact le_ciInf fun i ↦ le_min (hS2_psd.eigenvalues_nonneg i) (hT2_psd.eigenvalues_nonneg i)
  have hα_S : ∀ i : Fin d, α ≤ hS2.eigenvalues i := fun i ↦
    (ciInf_le (Finite.bddBelow_range _) i).trans (min_le_left _ _)
  have hα_T : ∀ i : Fin d, α ≤ hT2.eigenvalues i := fun i ↦
    (ciInf_le (Finite.bddBelow_range _) i).trans (min_le_right _ _)
  let H : Matrix (Fin d) (Fin d) ℝ := Real.sqrt α • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hH_symm : H.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  have hH_sq : H ^ 2 = α • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Real.mul_self_sqrt hα_nn]
  have hSH_psd := posSemidef_sq_sub_smul_one hS2 hα_S
  have hTH_psd := posSemidef_sq_sub_smul_one hT2 hα_T
  have hSH_norm := norm_sq_sub_smul_one_le hd hS2_psd hS2 hα_S
  have hTH_norm := norm_sq_sub_smul_one_le hd hT2_psd hT2 hα_T
  rw [← hH_sq] at hSH_psd hSH_norm hTH_psd hTH_norm
  have hSH_bd := abs_gaussianSmooth_sub_le_of_posSemidef hH_symm hSsymm (.inl hSH_psd) hf x
  have hTH_bd := abs_gaussianSmooth_sub_le_of_posSemidef hH_symm hTsymm (.inl hTH_psd) hf x
  have htri : |gaussianSmooth S f x - gaussianSmooth T f x| ≤
      |gaussianSmooth H f x - gaussianSmooth S f x| +
        |gaussianSmooth H f x - gaussianSmooth T f x| := by
    rw [abs_sub_comm (gaussianSmooth H f x) (gaussianSmooth S f x)]
    exact abs_sub_le (gaussianSmooth S f x) (gaussianSmooth H f x) (gaussianSmooth T f x)
  have hcoeff : 0 ≤ L * d / 4 := by have hL : 0 ≤ L := hf.nonneg; positivity
  calc |gaussianSmooth S f x - gaussianSmooth T f x|
      ≤ (L * d / 4) * ‖S ^ 2 - H ^ 2‖ + (L * d / 4) * ‖T ^ 2 - H ^ 2‖ := by linarith
    _ ≤ (L * d / 4) * (‖S ^ 2‖ - α) + (L * d / 4) * (‖T ^ 2‖ - α) :=
        add_le_add (mul_le_mul_of_nonneg_left hSH_norm hcoeff)
          (mul_le_mul_of_nonneg_left hTH_norm hcoeff)
    _ = (L * d / 4) * (‖S ^ 2‖ + ‖T ^ 2‖ - 2 * α) := by ring

/-- Concrete counterexample on `d = 1` with `f x = x 0 ^ 2`, `S = diag (1 / 2)`, and
`T = diag (1 / 4)` showing that all standing assumptions of the commuting comparison bound hold
(`2`-smooth objective and symmetric invertible commuting smoothing matrices), whereas the
outer-squared eigenvalue-difference bound fails at `x = 0` both in simultaneous-diagonalization
form and in continuous-functional-calculus form. -/
theorem different_smoothing_commute_sq_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 ^ 2
    let gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0]
    let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1 / 2]
    let T : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1 / 4]
    TauCeti.HasLipschitzGrad 2 f gradf ∧
      S.IsSymm ∧ T.IsSymm ∧ S.det ≠ 0 ∧ T.det ≠ 0 ∧ S * T = T * S ∧
      (∀ (U : Matrix.unitaryGroup (Fin 1) ℝ) (σ τ : Fin 1 → ℝ),
        S ^ 2 = (U : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.diagonal σ *
          star (U : Matrix (Fin 1) (Fin 1) ℝ) →
        T ^ 2 = (U : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.diagonal τ *
          star (U : Matrix (Fin 1) (Fin 1) ℝ) →
        ¬ (|gaussianSmooth S f 0 - gaussianSmooth T f 0| ≤ (2 * (1 : ℝ) / 4) *
            (‖fun i : Fin 1 ↦ (max (σ i - τ i) 0) ^ 2‖ +
              ‖fun i : Fin 1 ↦ (max (τ i - σ i) 0) ^ 2‖))) ∧
      ¬ (|gaussianSmooth S f 0 - gaussianSmooth T f 0| ≤ (2 * (1 : ℝ) / 4) *
          (‖cfc (fun t : ℝ ↦ (max t 0) ^ 2) (S ^ 2 - T ^ 2)‖ +
            ‖cfc (fun t : ℝ ↦ (max t 0) ^ 2) (T ^ 2 - S ^ 2)‖)) := by
  intro f gradf S T
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ^ 2 = v 0 ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hf_lip : TauCeti.HasLipschitzGrad 2 f gradf := by
    refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
      have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ p z * p z)
          (p x • p + p x • p) x := (p.hasFDerivAt (x := x)).mul (p.hasFDerivAt (x := x))
      have hfeq : f = fun z : EuclideanSpace ℝ (Fin 1) ↦ p z * p z := by
        ext z; simp [f, p, sq]
      rw [hfeq]
      refine hmul.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_one, gradf, p, PiLp.proj_apply,
        Matrix.cons_val_zero]
      ring
    · have hsq : ‖gradf x - gradf y‖ ^ 2 = (2 * ‖x - y‖) ^ 2 := by
        rw [hnorm_sq, mul_pow, hnorm_sq]
        simp only [gradf, PiLp.sub_apply, Matrix.cons_val_zero]
        ring
      exact (abs_le_of_sq_le_sq' hsq.le (by positivity)).2
  have hSsymm : S.IsSymm := Matrix.isSymm_diagonal _
  have hTsymm : T.IsSymm := Matrix.isSymm_diagonal _
  have hSdet : S.det ≠ 0 := by rw [Matrix.det_diagonal, Fin.prod_univ_one]; norm_num
  have hTdet : T.det ≠ 0 := by rw [Matrix.det_diagonal, Fin.prod_univ_one]; norm_num
  have hcomm : S * T = T * S := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i; norm_num
  have hsmooth_diag : ∀ c : ℝ,
      gaussianSmooth (Matrix.diagonal ![c]) f 0 = c ^ 2 / 2 := fun c ↦ by
    rw [gaussianSmooth_def]
    have hfun : (fun u : EuclideanSpace ℝ (Fin 1) ↦
        f (0 + (Matrix.diagonal ![c]).toEuclideanLin u) * Real.exp (-‖u‖ ^ 2)) =
        fun u ↦ c ^ 2 * (‖u‖ ^ 2 * Real.exp (-‖u‖ ^ 2)) := by
      ext u
      have hu : ((Matrix.diagonal ![c]).toEuclideanLin u) 0 = c * u 0 := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      rw [zero_add, show f ((Matrix.diagonal ![c]).toEuclideanLin u) =
        (((Matrix.diagonal ![c]).toEuclideanLin u) 0) ^ 2 from rfl, hu, mul_pow, ← hnorm_sq u,
        mul_assoc]
    rw [hfun, integral_const_mul, ← mul_assoc, mul_comm _ (c ^ 2), mul_assoc,
      gaussianWeight_integral_norm_sq 1]
    norm_num; ring
  have hdiff : |gaussianSmooth S f 0 - gaussianSmooth T f 0| = 3 / 32 := by
    rw [show S = Matrix.diagonal ![1 / 2] from rfl, show T = Matrix.diagonal ![1 / 4] from rfl,
      hsmooth_diag (1 / 2), hsmooth_diag (1 / 4)]
    norm_num
  have hconj_entry : ∀ (U : Matrix.unitaryGroup (Fin 1) ℝ) (w : Fin 1 → ℝ),
      ((U : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.diagonal w *
        star (U : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = w 0 := fun U w ↦ by
    have hU1 := congrFun (congrFun (Unitary.coe_mul_star_self U) 0) 0
    simp only [Unitary.coe_star, Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply,
      star_trivial, Matrix.one_apply_eq] at hU1 ⊢
    rw [Matrix.diagonal_apply_eq]
    calc (U : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * w 0 * (U : Matrix (Fin 1) (Fin 1) ℝ) 0 0
        = ((U : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (U : Matrix (Fin 1) (Fin 1) ℝ) 0 0) * w 0 := by
            ring
      _ = w 0 := by rw [hU1, one_mul]
  have hnot_diag : ∀ (U : Matrix.unitaryGroup (Fin 1) ℝ) (σ τ : Fin 1 → ℝ),
      S ^ 2 = (U : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.diagonal σ *
        star (U : Matrix (Fin 1) (Fin 1) ℝ) →
      T ^ 2 = (U : Matrix (Fin 1) (Fin 1) ℝ) * Matrix.diagonal τ *
        star (U : Matrix (Fin 1) (Fin 1) ℝ) →
      ¬ (|gaussianSmooth S f 0 - gaussianSmooth T f 0| ≤ (2 * (1 : ℝ) / 4) *
          (‖fun i : Fin 1 ↦ (max (σ i - τ i) 0) ^ 2‖ +
            ‖fun i : Fin 1 ↦ (max (τ i - σ i) 0) ^ 2‖)) := by
    intro U σ τ hS hT hle
    have hσ0 : σ 0 = 1 / 4 := by
      have h00 := congrFun (congrFun hS 0) 0
      rw [hconj_entry] at h00
      simp only [S, sq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.cons_val_zero] at h00
      linarith
    have hτ0 : τ 0 = 1 / 16 := by
      have h00 := congrFun (congrFun hT 0) 0
      rw [hconj_entry] at h00
      simp only [T, sq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        Matrix.cons_val_zero] at h00
      linarith
    have hn1 : ‖fun i : Fin 1 ↦ (max (σ i - τ i) 0) ^ 2‖ ≤ 9 / 256 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
      rw [Subsingleton.elim i 0, hσ0, hτ0]; norm_num
    have hn2 : ‖fun i : Fin 1 ↦ (max (τ i - σ i) 0) ^ 2‖ ≤ 0 := by
      refine (pi_norm_le_iff_of_nonneg le_rfl).2 fun i ↦ ?_
      rw [Subsingleton.elim i 0, hσ0, hτ0]; norm_num
    rw [hdiff] at hle
    linarith
  have hnot_cfc : ¬ (|gaussianSmooth S f 0 - gaussianSmooth T f 0| ≤ (2 * (1 : ℝ) / 4) *
      (‖cfc (fun t : ℝ ↦ (max t 0) ^ 2) (S ^ 2 - T ^ 2)‖ +
        ‖cfc (fun t : ℝ ↦ (max t 0) ^ 2) (T ^ 2 - S ^ 2)‖)) := by
    obtain ⟨U, σ, τ, _, _, hS, hT⟩ := exists_unitary_diagonal_sq_of_commute hSsymm hTsymm hcomm
    have h1 : ‖cfc (fun t : ℝ ↦ (max t 0) ^ 2) (S ^ 2 - T ^ 2)‖ =
        ‖fun i : Fin 1 ↦ (max (σ i - τ i) 0) ^ 2‖ := by
      rw [hS, hT, conj_diagonal_sub, cfc_conj_unitary_diagonal, norm_conj_unitary_diagonal]; rfl
    have h2 : ‖cfc (fun t : ℝ ↦ (max t 0) ^ 2) (T ^ 2 - S ^ 2)‖ =
        ‖fun i : Fin 1 ↦ (max (τ i - σ i) 0) ^ 2‖ := by
      rw [hT, hS, conj_diagonal_sub, cfc_conj_unitary_diagonal, norm_conj_unitary_diagonal]; rfl
    rw [h1, h2]
    exact hnot_diag U σ τ hS hT
  exact ⟨hf_lip, hSsymm, hTsymm, hSdet, hTdet, hcomm, hnot_diag, hnot_cfc⟩

end ComparisonBounds

end Papers.arxiv_2411_11747

end
