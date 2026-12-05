module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Cebra, Alexander Strang, "The
   Almost Sure Evolution of Hierarchy Among Similar Competitors", arXiv:2402.06005 (v1),
   https://arxiv.org/abs/2402.06005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2402_06005.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.Matrix.CurveDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian Invariance and Continuous Replicator Diffusion PDE

This module formalizes the quadratic performance model and Lemma 3 from Section 1.3 of Cebra and
Strang (`arXiv:2402.06005v1`, `main.tex:314-339`):

- **Euclidean & Matrix Helpers**: inner-product adjoints (`inner_toEuclideanLin_symm`,
  `inner_toEuclideanLin_skew`, `inner_toEuclideanLin_skew_self`), Hermitian/symmetric bridges
  (`isSymm_of_isHermitian`, `isHermitian_of_isSymm`), inverse cancellations, Frobenius trace and
  spectral-norm inequalities, and Gaussian moment lemmas (`memLp_coord_multivariateGaussian`).
- **Quadratic Performance & Expected Advantage**: `quadraticPerformance`, its skew-symmetry, and
  `integral_quadraticPerformance_multivariateGaussian` computing `E_Y[f(x, Y)]` under `N(μ, S)`.
- **Lemma 3 (Gaussian Invariance & Moment ODEs)**: `divergenceEuclid`,
  `SatisfiesReplicatorDiffusionPDE`, `SatisfiesReplicatorDiffusionLogPDE`, spatial diffusion
  Laplacian, exact time derivative of the Gaussian log-density, `lemma3_gaussian_invariance_pde`,
  converse `lemma3_gaussian_invariance_iff`, and `lemma3_literal_eq7_factor_two_counterexample`.
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### Euclidean, Matrix & Gaussian Helpers -/

section Helpers

lemma inner_toEuclideanLin_left {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (x y : EuclideanSpace ℝ (Fin T)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

lemma inner_toEuclideanLin_symm {T : ℕ} {A : Matrix (Fin T) (Fin T) ℝ}
    (hA : A.IsSymm) (x y : EuclideanSpace ℝ (Fin T)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  rw [inner_toEuclideanLin_left, hA.eq]

lemma inner_toEuclideanLin_skew {T : ℕ} {A : Matrix (Fin T) (Fin T) ℝ}
    (hA : Aᵀ = -A) (x y : EuclideanSpace ℝ (Fin T)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = -⟪y, A.toEuclideanLin x⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_left, hA, map_neg, LinearMap.neg_apply, inner_neg_right]

lemma inner_toEuclideanLin_skew_self {T : ℕ} {A : Matrix (Fin T) (Fin T) ℝ}
    (hA : Aᵀ = -A) (x : EuclideanSpace ℝ (Fin T)) : ⟪x, A.toEuclideanLin x⟫_ℝ = 0 := by
  linarith [inner_toEuclideanLin_skew hA x x]

lemma mul_toEuclideanLin {T : ℕ} (A B : Matrix (Fin T) (Fin T) ℝ)
    (x : EuclideanSpace ℝ (Fin T)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

lemma inv_toEuclideanLin_cancel {T : ℕ} {S : Matrix (Fin T) (Fin T) ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin T)) :
    S⁻¹.toEuclideanLin (S.toEuclideanLin x) = x := by
  rw [← mul_toEuclideanLin, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

lemma toEuclideanLin_inv_cancel {T : ℕ} {S : Matrix (Fin T) (Fin T) ℝ}
    (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin T)) :
    S.toEuclideanLin (S⁻¹.toEuclideanLin x) = x := by
  rw [← mul_toEuclideanLin, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

lemma isSymm_of_isHermitian {T : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} (hA : A.IsHermitian) :
    A.IsSymm := by
  simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA

lemma isHermitian_of_isSymm {T : ℕ} {A : Matrix (Fin T) (Fin T) ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  simpa [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA

lemma continuousAt_matrix_of_hasDerivAt {T : ℕ}
    {S : ℝ → Matrix (Fin T) (Fin T) ℝ} {S' : Matrix (Fin T) (Fin T) ℝ} {t : ℝ}
    (hS : HasDerivAt S S' t) : ContinuousAt S t :=
  continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    ((Matrix.hasDerivAt_iff_forall_entry.mp hS) i j).continuousAt

lemma matrix_inv_neg {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · exact Matrix.inv_eq_right_inv
      (by rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_nonsing_inv A h])
  · have hn : ¬ IsUnit (-A).det := fun hneg ↦ by
      rw [Matrix.det_neg, isUnit_iff_ne_zero] at hneg
      exact h (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hneg))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hn, Matrix.nonsing_inv_apply_not_isUnit _ h, neg_zero]

open scoped Matrix.Norms.Frobenius in
lemma frobenius_norm_le_card_mul_spectralNorm {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ) :
    ‖A‖ ≤ (T : ℝ) * Matrix.spectralNorm A := by
  have h1 : ‖(1 : Matrix (Fin T) (Fin T) ℝ)‖ ≤ T := by
    refine (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg T)).mp ?_
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · nlinarith [show (1 : ℝ) ≤ T by exact_mod_cast hT]
  calc ‖A‖ = ‖(1 : Matrix (Fin T) (Fin T) ℝ) * A‖ := by rw [Matrix.one_mul]
    _ ≤ ‖(1 : Matrix (Fin T) (Fin T) ℝ)‖ * Matrix.spectralNorm A :=
        Matrix.frobenius_norm_mul_le_mul_spectralNorm 1 A
    _ ≤ (T : ℝ) * Matrix.spectralNorm A :=
        mul_le_mul_of_nonneg_right h1 (Matrix.spectralNorm_nonneg A)

open scoped Matrix.Norms.Frobenius in
lemma frobenius_inner_symm_mul {T : ℕ} {A B : Matrix (Fin T) (Fin T) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) : ⟪A * B, B * A⟫_ℝ = (A * B * A * B).trace := by
  have heq : ⟪A * B, B * A⟫_ℝ = ((A * B)ᵀ * (B * A)).trace := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul (A * B) (B * A)
  rw [heq, Matrix.transpose_mul, hA.eq, hB.eq, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_cycle, Matrix.trace_mul_comm B]
  simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
lemma frobenius_inner_skew_mul {T : ℕ} {A B : Matrix (Fin T) (Fin T) ℝ}
    (hA : Aᵀ = -A) (hB : B.IsSymm) : ⟪A * B, B * A⟫_ℝ = -(A * B * A * B).trace := by
  have heq : ⟪A * B, B * A⟫_ℝ = ((A * B)ᵀ * (B * A)).trace := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul (A * B) (B * A)
  rw [heq, Matrix.transpose_mul, hB.eq, hA, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.trace_mul_comm B]
  simp only [Matrix.mul_assoc]

private lemma trace_eq_sum_single_inner {T : ℕ} (M : Matrix (Fin T) (Fin T) ℝ) :
    M.trace = ∑ i : Fin T,
      ⟪EuclideanSpace.single i (1 : ℝ), M.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := by
  simp only [Matrix.trace, Matrix.diag_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.ofLp_single]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ (h (Finset.mem_univ i)).elim),
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
  simp

private lemma sum_inner_single_mul_inner_single {T : ℕ} (a b : EuclideanSpace ℝ (Fin T)) :
    ∑ i : Fin T, ⟪a, EuclideanSpace.single i (1 : ℝ)⟫_ℝ * ⟪EuclideanSpace.single i (1 : ℝ), b⟫_ℝ =
      ⟪a, b⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.ofLp_single]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ (h (Finset.mem_univ i)).elim),
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
  simp [mul_comm]

lemma multivariateGaussian_eq_map_add {T : ℕ} (μ : EuclideanSpace ℝ (Fin T))
    (S : Matrix (Fin T) (Fin T) ℝ) :
    multivariateGaussian μ S = (multivariateGaussian 0 S).map (fun u ↦ μ + u) := by
  rw [multivariateGaussian, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; simp

end Helpers

/-! ### 1. Quadratic Performance & Expected Advantage -/

section QuadraticPerformance

/-- Quadratic zero-sum performance function around the origin (`main.tex:321-323`):
`f(x, y) = ⟪g, x - y⟫ + (1 / 2) * ⟪x, Hxx x⟫ - (1 / 2) * ⟪y, Hxx y⟫ + ⟪x, Hxy y⟫`. -/
noncomputable def quadraticPerformance {T : ℕ} (g : EuclideanSpace ℝ (Fin T))
    (Hxx Hxy : Matrix (Fin T) (Fin T) ℝ) (x y : EuclideanSpace ℝ (Fin T)) : ℝ :=
  localQuadraticModel 0 g Hxx Hxy x y

lemma quadraticPerformance_def {T : ℕ} (g : EuclideanSpace ℝ (Fin T))
    (Hxx Hxy : Matrix (Fin T) (Fin T) ℝ) :
    quadraticPerformance g Hxx Hxy = localQuadraticModel 0 g Hxx Hxy := by
  unfold quadraticPerformance; rfl

@[simp]
theorem quadraticPerformance_apply {T : ℕ} (g : EuclideanSpace ℝ (Fin T))
    (Hxx Hxy : Matrix (Fin T) (Fin T) ℝ) (x y : EuclideanSpace ℝ (Fin T)) :
    quadraticPerformance g Hxx Hxy x y =
      ⟪g, x - y⟫_ℝ + (1 / 2 : ℝ) * ⟪x, Hxx.toEuclideanLin x⟫_ℝ -
        (1 / 2 : ℝ) * ⟪y, Hxx.toEuclideanLin y⟫_ℝ + ⟪x, Hxy.toEuclideanLin y⟫_ℝ := by
  rw [quadraticPerformance_def, localQuadraticModel_def]; simp only [sub_zero]

/-- Skew-symmetry of `quadraticPerformance` when `Hxy` is skew-symmetric. -/
theorem quadraticPerformance_isSkewSymmetric {T : ℕ} (g : EuclideanSpace ℝ (Fin T))
    (Hxx : Matrix (Fin T) (Fin T) ℝ) {Hxy : Matrix (Fin T) (Fin T) ℝ} (hHxy : Hxyᵀ = -Hxy) :
    IsSkewSymmetric (quadraticPerformance g Hxx Hxy) := by
  rw [isSkewSymmetric_iff]; intro x y; simp only [quadraticPerformance_apply]
  rw [show ⟪g, x - y⟫_ℝ = -⟪g, y - x⟫_ℝ by rw [← inner_neg_right, neg_sub],
    inner_toEuclideanLin_skew hHxy x y]
  ring

lemma memLp_coord_multivariateGaussian {T : ℕ} (μ : EuclideanSpace ℝ (Fin T))
    (S : Matrix (Fin T) (Fin T) ℝ) (i : Fin T) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun y : EuclideanSpace ℝ (Fin T) ↦ y i) p (multivariateGaussian μ S) := by
  simpa using IsGaussian.memLp_dual (multivariateGaussian μ S) (EuclideanSpace.proj i) p hp

lemma memLp_inner_self_multivariateGaussian {T : ℕ} (μ : EuclideanSpace ℝ (Fin T))
    (S B : Matrix (Fin T) (Fin T) ℝ) :
    MemLp (fun y : EuclideanSpace ℝ (Fin T) ↦ ⟪y, B.toEuclideanLin y⟫_ℝ) 2
      (multivariateGaussian μ S) := by
  have hpt : (fun y : EuclideanSpace ℝ (Fin T) ↦ ⟪y, B.toEuclideanLin y⟫_ℝ) =
      fun y ↦ ∑ i : Fin T, ∑ j : Fin T, B i j * (y j * y i) := funext fun y ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  rw [hpt]
  exact memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦
    ((memLp_coord_multivariateGaussian μ S j 4 (by norm_num)).fun_mul
      (memLp_coord_multivariateGaussian μ S i 4 (by norm_num))).const_mul _

/-- Integrability of `y ↦ quadraticPerformance g Hxx Hxy x y` under any multivariate Gaussian. -/
theorem integrable_quadraticPerformance_multivariateGaussian {T : ℕ}
    (g : EuclideanSpace ℝ (Fin T)) (Hxx Hxy : Matrix (Fin T) (Fin T) ℝ)
    (μ : EuclideanSpace ℝ (Fin T)) (S : Matrix (Fin T) (Fin T) ℝ)
    (x : EuclideanSpace ℝ (Fin T)) :
    Integrable (fun y ↦ quadraticPerformance g Hxx Hxy x y) (multivariateGaussian μ S) := by
  simp_rw [quadraticPerformance_apply]
  have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin T) ↦ ⟪g, x - y⟫_ℝ)
      (multivariateGaussian μ S) :=
    ((integrable_const (⟪g, x⟫_ℝ)).sub ((innerSL ℝ g).integrable_comp IsGaussian.integrable_id))
      |>.congr (Eventually.of_forall fun y ↦ (inner_sub_right g x y).symm)
  have h3 := ((memLp_inner_self_multivariateGaussian μ S Hxx).integrable one_le_two).const_mul
    (1 / 2 : ℝ)
  have h4 := (LinearMap.toContinuousLinearMap
    ((innerSL ℝ x).toLinearMap.comp Hxy.toEuclideanLin)).integrable_comp
    (μ := multivariateGaussian μ S) IsGaussian.integrable_id
  exact ((h1.add (integrable_const _)).sub h3).add h4

lemma integral_inner_toEuclideanLin_self_multivariateGaussian {T : ℕ}
    (μ : EuclideanSpace ℝ (Fin T)) {S B : Matrix (Fin T) (Fin T) ℝ}
    (hS : S.PosSemidef) (hB : B.IsSymm) :
    ∫ y, ⟪y, B.toEuclideanLin y⟫_ℝ ∂(multivariateGaussian μ S) =
      (B * S).trace + ⟪μ, B.toEuclideanLin μ⟫_ℝ := by
  let π := multivariateGaussian μ S
  have hmean : ∫ y, y ∂π = μ := integral_id_multivariateGaussian
  have hquad : ∫ y, ⟪B.toEuclideanLin (y - μ), y - μ⟫_ℝ ∂π = (B * S).trace := by
    have h1 := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
      π IsGaussian.memLp_two_id B
    rwa [hmean, TauCeti.Probability.covMatrix_multivariateGaussian μ hS] at h1
  have hpt : (fun y : EuclideanSpace ℝ (Fin T) ↦ ⟪y, B.toEuclideanLin y⟫_ℝ) =
      fun y ↦ ⟪B.toEuclideanLin (y - μ), y - μ⟫_ℝ + 2 * ⟪B.toEuclideanLin μ, y⟫_ℝ -
        ⟪μ, B.toEuclideanLin μ⟫_ℝ := funext fun y ↦ by
    have h1 : ⟪B.toEuclideanLin y, μ⟫_ℝ = ⟪B.toEuclideanLin μ, y⟫_ℝ := by
      rw [inner_toEuclideanLin_symm hB, real_inner_comm]
    simp only [map_sub, inner_sub_left, inner_sub_right]
    rw [real_inner_comm y (B.toEuclideanLin y), h1, real_inner_comm μ (B.toEuclideanLin μ)]; ring
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin T) ↦ 2 * ⟪B.toEuclideanLin μ, y⟫_ℝ) π :=
    ((innerSL ℝ (B.toEuclideanLin μ)).integrable_comp IsGaussian.integrable_id).const_mul 2
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin T) ↦
      ⟪B.toEuclideanLin (y - μ), y - μ⟫_ℝ) π := by
    have heq : (fun y ↦ ⟪B.toEuclideanLin (y - μ), y - μ⟫_ℝ) = fun y ↦
        ⟪y, B.toEuclideanLin y⟫_ℝ - 2 * ⟪B.toEuclideanLin μ, y⟫_ℝ + ⟪μ, B.toEuclideanLin μ⟫_ℝ :=
      funext fun y ↦ by linarith [congrFun hpt y]
    rw [heq]
    exact (((memLp_inner_self_multivariateGaussian μ S B).integrable one_le_two).sub hint2).add
      (integrable_const _)
  have hint12 : Integrable (fun y : EuclideanSpace ℝ (Fin T) ↦
      ⟪B.toEuclideanLin (y - μ), y - μ⟫_ℝ + 2 * ⟪B.toEuclideanLin μ, y⟫_ℝ) π := hint1.add hint2
  have hlin : ∫ y, 2 * ⟪B.toEuclideanLin μ, y⟫_ℝ ∂π = 2 * ⟪μ, B.toEuclideanLin μ⟫_ℝ := by
    rw [integral_const_mul, show (fun y ↦ ⟪B.toEuclideanLin μ, y⟫_ℝ) =
        ⇑(innerSL ℝ (B.toEuclideanLin μ)) from rfl,
      (innerSL ℝ (B.toEuclideanLin μ)).integral_comp_id_comm IsGaussian.integrable_id, hmean,
      innerSL_apply_apply, real_inner_comm]
  rw [hpt, integral_sub hint12 (integrable_const _), integral_add hint1 hint2,
    hquad, hlin, integral_const, probReal_univ, one_smul]; ring

/-- Expected advantage `E_{Y ~ N(μ, S)}[f(x, Y)]` for quadratic `f` (`main.tex:321-326`):
`E[f(x, Y)] = ⟪x - μ, g + J μ⟫ + (1 / 2) * ⟪x - μ, Hxx (x - μ)⟫ - (1 / 2) * tr(Hxx * S)`
where `J = Hxx + Hxy`. -/
theorem integral_quadraticPerformance_multivariateGaussian {T : ℕ}
    (g : EuclideanSpace ℝ (Fin T)) {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (hHxx : Hxx.IsSymm) (hHxy : Hxyᵀ = -Hxy) (μ : EuclideanSpace ℝ (Fin T))
    {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ (Fin T)) :
    ∫ y, quadraticPerformance g Hxx Hxy x y ∂(multivariateGaussian μ S) =
      ⟪x - μ, g + (Hxx + Hxy).toEuclideanLin μ⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - μ, Hxx.toEuclideanLin (x - μ)⟫_ℝ -
        (1 / 2 : ℝ) * (Hxx * S).trace := by
  let π := multivariateGaussian μ S
  have hmean : ∫ y, y ∂π = μ := integral_id_multivariateGaussian
  have h1 : Integrable (fun y ↦ ⟪g, x - y⟫_ℝ) π :=
    ((integrable_const (⟪g, x⟫_ℝ)).sub ((innerSL ℝ g).integrable_comp IsGaussian.integrable_id))
      |>.congr (Eventually.of_forall fun y ↦ (inner_sub_right g x y).symm)
  have h3 : Integrable (fun y : EuclideanSpace ℝ (Fin T) ↦
      (1 / 2 : ℝ) * ⟪y, Hxx.toEuclideanLin y⟫_ℝ) π :=
    ((memLp_inner_self_multivariateGaussian μ S Hxx).integrable one_le_two).const_mul (1 / 2 : ℝ)
  have h4 : Integrable (fun y : EuclideanSpace ℝ (Fin T) ↦ ⟪x, Hxy.toEuclideanLin y⟫_ℝ) π :=
    (LinearMap.toContinuousLinearMap
      ((innerSL ℝ x).toLinearMap.comp Hxy.toEuclideanLin)).integrable_comp
      (μ := π) IsGaussian.integrable_id
  have h12 : Integrable (fun y ↦ ⟪g, x - y⟫_ℝ + (1 / 2 : ℝ) * ⟪x, Hxx.toEuclideanLin x⟫_ℝ) π :=
    h1.add (integrable_const _)
  have h123 : Integrable (fun y ↦ ⟪g, x - y⟫_ℝ + (1 / 2 : ℝ) * ⟪x, Hxx.toEuclideanLin x⟫_ℝ -
      (1 / 2 : ℝ) * ⟪y, Hxx.toEuclideanLin y⟫_ℝ) π := h12.sub h3
  have hi1 : ∫ y, ⟪g, x - y⟫_ℝ ∂π = ⟪x - μ, g⟫_ℝ := by
    simp_rw [inner_sub_right]
    have hgy : Integrable (fun y : EuclideanSpace ℝ (Fin T) ↦ ⟪g, y⟫_ℝ) π :=
      (innerSL ℝ g).integrable_comp IsGaussian.integrable_id
    rw [integral_sub (integrable_const _) hgy, integral_const, probReal_univ, one_smul,
      show (fun y ↦ ⟪g, y⟫_ℝ) = ⇑(innerSL ℝ g) from rfl,
      (innerSL ℝ g).integral_comp_id_comm IsGaussian.integrable_id, innerSL_apply_apply, hmean,
      ← inner_sub_right, real_inner_comm]
  have hi3 : ∫ y, (1 / 2 : ℝ) * ⟪y, Hxx.toEuclideanLin y⟫_ℝ ∂π =
      (1 / 2 : ℝ) * ((Hxx * S).trace + ⟪μ, Hxx.toEuclideanLin μ⟫_ℝ) := by
    rw [integral_const_mul, integral_inner_toEuclideanLin_self_multivariateGaussian μ hS hHxx]
  have hi4 : ∫ y, ⟪x, Hxy.toEuclideanLin y⟫_ℝ ∂π = ⟪x, Hxy.toEuclideanLin μ⟫_ℝ := by
    let L := LinearMap.toContinuousLinearMap ((innerSL ℝ x).toLinearMap.comp Hxy.toEuclideanLin)
    change ∫ y, L y ∂π = L μ; rw [L.integral_comp_id_comm IsGaussian.integrable_id, hmean]
  simp_rw [quadraticPerformance_apply]
  rw [integral_add h123 h4, integral_sub h12 h3, integral_add h1 (integrable_const _),
    hi1, integral_const, probReal_univ, one_smul, hi3, hi4]
  simp only [map_add, map_sub, LinearMap.add_apply, inner_add_right, inner_sub_left,
    inner_sub_right]
  rw [real_inner_comm (Hxx.toEuclideanLin x) μ, inner_toEuclideanLin_symm hHxx x μ,
    inner_toEuclideanLin_skew_self hHxy μ]; ring

@[simp]
theorem hhdMarginalRating_quadraticPerformance_multivariateGaussian {T : ℕ}
    (g : EuclideanSpace ℝ (Fin T)) {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (hHxx : Hxx.IsSymm) (hHxy : Hxyᵀ = -Hxy) (μ : EuclideanSpace ℝ (Fin T))
    {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ (Fin T)) :
    hhdMarginalRating (multivariateGaussian μ S) (quadraticPerformance g Hxx Hxy) x =
      ⟪x - μ, g + (Hxx + Hxy).toEuclideanLin μ⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - μ, Hxx.toEuclideanLin (x - μ)⟫_ℝ -
        (1 / 2 : ℝ) * (Hxx * S).trace := by
  rw [hhdMarginalRating_def]
  exact integral_quadraticPerformance_multivariateGaussian g hHxx hHxy μ hS x

end QuadraticPerformance

/-! ### 2. Lemma 3: Gaussian Invariance and Moment ODEs -/

section GaussianInvariancePDE

/-- Euclidean divergence `∑ i, ⟪e_i, Df(x)(e_i)⟫` of a vector field on
`EuclideanSpace ℝ (Fin T)`. -/
noncomputable def divergenceEuclid {T : ℕ}
    (V : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T))
    (x : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ∑ i : Fin T,
    ⟪EuclideanSpace.single i (1 : ℝ), fderiv ℝ V x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ

lemma divergenceEuclid_def {T : ℕ}
    (V : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T)) (x : EuclideanSpace ℝ (Fin T)) :
    divergenceEuclid V x = ∑ i : Fin T,
      ⟪EuclideanSpace.single i (1 : ℝ), fderiv ℝ V x (EuclideanSpace.single i (1 : ℝ))⟫_ℝ := by
  unfold divergenceEuclid; rfl

/-- Continuous replicator PDE with spatially constant diffusivity `D`,
`∂_t π = E_Y[f(x, Y)] π + c_diff * div (D ∇π)` (`main.tex:311-314`, specialized to constant `D`
for Lemma 3; `c_diff = 1 / 2` matches Eq. (9) and `c_diff = 1` matches literal Eq. (7)), coupled
to the density `π t` with `C^2` spatial regularity and `law t`-integrability. -/
def SatisfiesReplicatorDiffusionPDE {T : ℕ}
    (π : ℝ → EuclideanSpace ℝ (Fin T) → ℝ) (law : ℝ → Measure (EuclideanSpace ℝ (Fin T)))
    (f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ)
    (D : Matrix (Fin T) (Fin T) ℝ) (c_diff t : ℝ) (x : EuclideanSpace ℝ (Fin T)) : Prop :=
  IsProbabilityMeasure (law t) ∧
    (∀ y, 0 ≤ π t y) ∧
    Measurable (π t) ∧
    law t = volume.withDensity (fun y ↦ ENNReal.ofReal (π t y)) ∧
    ContDiffAt ℝ 2 (π t) x ∧
    Integrable (fun y ↦ f x y) (law t) ∧
    HasDerivAt (fun s ↦ π s x)
      ((∫ y, f x y ∂(law t)) * π t x +
        c_diff * divergenceEuclid (fun y ↦ D.toEuclideanLin (gradient (π t) y)) x) t

lemma satisfiesReplicatorDiffusionPDE_def {T : ℕ}
    (π : ℝ → EuclideanSpace ℝ (Fin T) → ℝ) (law : ℝ → Measure (EuclideanSpace ℝ (Fin T)))
    (f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ)
    (D : Matrix (Fin T) (Fin T) ℝ) (c_diff t : ℝ) (x : EuclideanSpace ℝ (Fin T)) :
    SatisfiesReplicatorDiffusionPDE π law f D c_diff t x =
      (IsProbabilityMeasure (law t) ∧
        (∀ y, 0 ≤ π t y) ∧
        Measurable (π t) ∧
        law t = volume.withDensity (fun y ↦ ENNReal.ofReal (π t y)) ∧
        ContDiffAt ℝ 2 (π t) x ∧
        Integrable (fun y ↦ f x y) (law t) ∧
        HasDerivAt (fun s ↦ π s x)
          ((∫ y, f x y ∂(law t)) * π t x +
            c_diff * divergenceEuclid (fun y ↦ D.toEuclideanLin (gradient (π t) y)) x) t) := by
  unfold SatisfiesReplicatorDiffusionPDE; rfl

/-- Logarithmic form `∂_t log π = E_Y[f(x, Y)] + c_diff * (div (D ∇π) / π)` of the continuous
replicator PDE with diffusion, including local positivity around `(t, x)` for `Real.log` and
division by `π t x`. -/
def SatisfiesReplicatorDiffusionLogPDE {T : ℕ}
    (π : ℝ → EuclideanSpace ℝ (Fin T) → ℝ) (law : ℝ → Measure (EuclideanSpace ℝ (Fin T)))
    (f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ)
    (D : Matrix (Fin T) (Fin T) ℝ) (c_diff t : ℝ) (x : EuclideanSpace ℝ (Fin T)) : Prop :=
  IsProbabilityMeasure (law t) ∧
    (∀ y, 0 ≤ π t y) ∧
    0 < π t x ∧
    (∀ᶠ s in 𝓝 t, 0 < π s x) ∧
    Measurable (π t) ∧
    law t = volume.withDensity (fun y ↦ ENNReal.ofReal (π t y)) ∧
    ContDiffAt ℝ 2 (π t) x ∧
    Integrable (fun y ↦ f x y) (law t) ∧
    HasDerivAt (fun s ↦ Real.log (π s x)) ((∫ y, f x y ∂(law t)) +
      c_diff * (divergenceEuclid (fun y ↦ D.toEuclideanLin (gradient (π t) y)) x / π t x)) t

lemma satisfiesReplicatorDiffusionLogPDE_def {T : ℕ}
    (π : ℝ → EuclideanSpace ℝ (Fin T) → ℝ) (law : ℝ → Measure (EuclideanSpace ℝ (Fin T)))
    (f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ)
    (D : Matrix (Fin T) (Fin T) ℝ) (c_diff t : ℝ) (x : EuclideanSpace ℝ (Fin T)) :
    SatisfiesReplicatorDiffusionLogPDE π law f D c_diff t x =
      (IsProbabilityMeasure (law t) ∧
        (∀ y, 0 ≤ π t y) ∧
        0 < π t x ∧
        (∀ᶠ s in 𝓝 t, 0 < π s x) ∧
        Measurable (π t) ∧
        law t = volume.withDensity (fun y ↦ ENNReal.ofReal (π t y)) ∧
        ContDiffAt ℝ 2 (π t) x ∧
        Integrable (fun y ↦ f x y) (law t) ∧
        HasDerivAt (fun s ↦ Real.log (π s x)) ((∫ y, f x y ∂(law t)) +
          c_diff * (divergenceEuclid (fun y ↦ D.toEuclideanLin (gradient (π t) y)) x / π t x))
          t) := by
  unfold SatisfiesReplicatorDiffusionLogPDE; rfl

/-- Equivalence between direct and logarithmic forms of the replicator diffusion PDE when
`0 < π`. -/
theorem satisfiesReplicatorDiffusionLogPDE_iff {T : ℕ}
    (π : ℝ → EuclideanSpace ℝ (Fin T) → ℝ)
    (law : ℝ → Measure (EuclideanSpace ℝ (Fin T)))
    (f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ)
    (D : Matrix (Fin T) (Fin T) ℝ) (c_diff t : ℝ) (x : EuclideanSpace ℝ (Fin T))
    (hpos : 0 < π t x) (hpos_ev : ∀ᶠ s in 𝓝 t, 0 < π s x) :
    SatisfiesReplicatorDiffusionLogPDE π law f D c_diff t x ↔
      SatisfiesReplicatorDiffusionPDE π law f D c_diff t x := by
  rw [satisfiesReplicatorDiffusionLogPDE_def, satisfiesReplicatorDiffusionPDE_def]
  have hne : π t x ≠ 0 := hpos.ne'
  refine ⟨?_, ?_⟩
  · rintro ⟨hprob, hnn, -, -, hmeas, hlaw, hcd, hint, hlog⟩
    refine ⟨hprob, hnn, hmeas, hlaw, hcd, hint, ?_⟩
    have hexp := hlog.exp.congr_of_eventuallyEq (hpos_ev.mono fun s hs ↦ (Real.exp_log hs).symm)
    refine hexp.congr_deriv ?_
    rw [Real.exp_log hpos]; field_simp [hne]
  · rintro ⟨hprob, hnn, hmeas, hlaw, hcd, hint, hpde⟩
    refine ⟨hprob, hnn, hpos, hpos_ev, hmeas, hlaw, hcd, hint, ?_⟩
    exact (hpde.log hne).congr_deriv (by field_simp [hne])

/-- Smoothness of `TauCeti.Probability.multivariateGaussianPDFReal m S` at any order `n`. -/
theorem contDiff_multivariateGaussianPDFReal {T : ℕ} (m : EuclideanSpace ℝ (Fin T))
    (S : Matrix (Fin T) (Fin T) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (TauCeti.Probability.multivariateGaussianPDFReal m S) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hlin : ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin T) ↦ S⁻¹.toEuclideanLin (x - m)) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin T) ↦ S⁻¹.toEuclideanLin (x - m)) =
        fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (x - m) :=
      funext fun x ↦ by simp only [Matrix.toEuclideanCLM_apply]
    rw [hfun]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).contDiff.comp (contDiff_id.sub contDiff_const)
  have hquad : ContDiff ℝ n
      (fun x : EuclideanSpace ℝ (Fin T) ↦ -⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫_ℝ / 2) :=
    (((contDiff_id.sub contDiff_const).inner ℝ hlin).neg).div_const 2
  exact contDiff_const.mul hquad.exp

lemma hasGradientAt_gaussianPDFReal {T : ℕ} (m : EuclideanSpace ℝ (Fin T))
    {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin T)) :
    HasGradientAt (TauCeti.Probability.multivariateGaussianPDFReal m S)
      (-(TauCeti.Probability.multivariateGaussianPDFReal m S x •
        S⁻¹.toEuclideanLin (x - m))) x := by
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin T) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) ↦
      ⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T))
        ((2 : ℝ) • S⁻¹.toEuclideanLin (x - m))) x := by
    have hg := Matrix.hasGradientAt_inner_toEuclideanLin_of_isHermitian hS.inv.isHermitian (x - m)
    rw [hasGradientAt_iff_hasFDerivAt] at hg
    simpa [Function.comp_def] using hg.comp x ((hasFDerivAt_id x).sub_const m)
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) ↦
      -⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫_ℝ / 2)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T)) (-S⁻¹.toEuclideanLin (x - m))) x := by
    have hmul := hquad.const_mul (-(1 / 2 : ℝ))
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)).congr_fderiv ?_
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      smul_eq_mul, inner_neg_left]
    ring
  have hpdf := ((Real.hasDerivAt_exp _).comp_hasFDerivAt x harg).const_mul c
  have hfun : (fun y : EuclideanSpace ℝ (Fin T) ↦
      c * (Real.exp ∘ fun z ↦ -⟪z - m, S⁻¹.toEuclideanLin (z - m)⟫_ℝ / 2) y) =
      TauCeti.Probability.multivariateGaussianPDFReal m S := funext fun y ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; rfl
  rw [hfun] at hpdf
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hpdf.congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, inner_neg_left,
    real_inner_smul_left, smul_eq_mul, TauCeti.Probability.multivariateGaussianPDFReal_def, c]
  ring

/-- Spatial gradient of `TauCeti.Probability.multivariateGaussianPDFReal m S` for `S.PosDef`. -/
theorem gradient_multivariateGaussianPDFReal {T : ℕ} (m : EuclideanSpace ℝ (Fin T))
    {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin T)) :
    gradient (TauCeti.Probability.multivariateGaussianPDFReal m S) x =
      -(TauCeti.Probability.multivariateGaussianPDFReal m S x •
        S⁻¹.toEuclideanLin (x - m)) :=
  (hasGradientAt_gaussianPDFReal m hS x).gradient

lemma divergenceEuclid_smul_affine {T : ℕ}
    {π : EuclideanSpace ℝ (Fin T) → ℝ} {gradπ x : EuclideanSpace ℝ (Fin T)}
    (hπ : HasFDerivAt π (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T)) gradπ) x)
    (A : Matrix (Fin T) (Fin T) ℝ) (m : EuclideanSpace ℝ (Fin T)) :
    divergenceEuclid (fun y ↦ π y • A.toEuclideanLin (y - m)) x =
      π x * A.trace + ⟪gradπ, A.toEuclideanLin (x - m)⟫_ℝ := by
  let u : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) := fun y ↦ A.toEuclideanLin (y - m)
  have hu : HasFDerivAt u (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const m)).congr_fderiv (by simp)
      |>.congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [u, Matrix.toEuclideanCLM_apply])
  have hV : HasFDerivAt (fun y ↦ π y • A.toEuclideanLin (y - m))
      (π x • Matrix.toEuclideanCLM (𝕜 := ℝ) A +
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T)) gradπ).smulRight (u x)) x :=
    hπ.smul hu
  rw [divergenceEuclid_def, hV.fderiv]
  have hterm : ∀ i : Fin T,
      ⟪EuclideanSpace.single i (1 : ℝ),
        (π x • Matrix.toEuclideanCLM (𝕜 := ℝ) A +
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin T)) gradπ).smulRight (u x))
          (EuclideanSpace.single i (1 : ℝ))⟫_ℝ =
        π x * ⟪EuclideanSpace.single i (1 : ℝ),
            A.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))⟫_ℝ +
          ⟪gradπ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ *
            ⟪EuclideanSpace.single i (1 : ℝ), u x⟫_ℝ := fun i ↦ by
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      InnerProductSpace.toDual_apply_apply, Matrix.toEuclideanCLM_apply, inner_add_right,
      real_inner_smul_right]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← trace_eq_sum_single_inner, sum_inner_single_mul_inner_single]

/-- Spatial diffusion Laplacian `div (D ∇π) = π * (⟪x - m, S⁻¹ D S⁻¹ (x - m)⟫ - tr(D S⁻¹))`. -/
theorem divergenceEuclid_mul_gradient_multivariateGaussianPDFReal {T : ℕ}
    (m : EuclideanSpace ℝ (Fin T)) {S : Matrix (Fin T) (Fin T) ℝ} (hS : S.PosDef)
    (D : Matrix (Fin T) (Fin T) ℝ) (x : EuclideanSpace ℝ (Fin T)) :
    divergenceEuclid (fun y ↦ D.toEuclideanLin
        (gradient (TauCeti.Probability.multivariateGaussianPDFReal m S) y)) x =
      TauCeti.Probability.multivariateGaussianPDFReal m S x *
        (⟪x - m, (S⁻¹ * D * S⁻¹).toEuclideanLin (x - m)⟫_ℝ - (D * S⁻¹).trace) := by
  let π := TauCeti.Probability.multivariateGaussianPDFReal m S
  have hVeq : (fun y ↦ D.toEuclideanLin (gradient π y)) =
      fun y ↦ π y • (-(D * S⁻¹)).toEuclideanLin (y - m) := funext fun y ↦ by
    rw [gradient_multivariateGaussianPDFReal m hS y, map_neg, map_smul, ← smul_neg,
      ← mul_toEuclideanLin, map_neg, LinearMap.neg_apply]
  rw [hVeq, divergenceEuclid_smul_affine (hasGradientAt_gaussianPDFReal m hS x).hasFDerivAt
      (-(D * S⁻¹)) m,
    Matrix.trace_neg, map_neg, LinearMap.neg_apply, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_smul_left]
  have hadj : ⟪S⁻¹.toEuclideanLin (x - m), (D * S⁻¹).toEuclideanLin (x - m)⟫_ℝ =
      ⟪x - m, (S⁻¹ * D * S⁻¹).toEuclideanLin (x - m)⟫_ℝ := by
    rw [inner_toEuclideanLin_left, isSymm_of_isHermitian hS.inv.isHermitian,
      ← mul_toEuclideanLin, Matrix.mul_assoc]
  rw [hadj]; ring

/-- Time derivative of `s ↦ Real.log (multivariateGaussianPDFReal (μ s) (S s) x)` along
differentiable moment curves `(μ, S)` with `(S t).PosDef`. -/
theorem hasDerivAt_log_multivariateGaussianPDFReal {T : ℕ}
    {μ : ℝ → EuclideanSpace ℝ (Fin T)} {μ' : EuclideanSpace ℝ (Fin T)}
    {S : ℝ → Matrix (Fin T) (Fin T) ℝ} {S' : Matrix (Fin T) (Fin T) ℝ} {t : ℝ}
    (hμ : HasDerivAt μ μ' t) (hS : HasDerivAt S S' t) (hSpd : (S t).PosDef)
    (x : EuclideanSpace ℝ (Fin T)) :
    HasDerivAt (fun s ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal (μ s) (S s) x))
      (-(1 / 2 : ℝ) * ((S t)⁻¹ * S').trace +
        ⟪x - μ t, (S t)⁻¹.toEuclideanLin μ'⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - μ t, ((S t)⁻¹ * S' * (S t)⁻¹).toEuclideanLin (x - μ t)⟫_ℝ) t := by
  have hdet_pos : ∀ᶠ s in 𝓝 t, 0 < (S s).det :=
    ((Continuous.matrix_det continuous_id).continuousAt.comp
      (continuousAt_matrix_of_hasDerivAt hS)).eventually (lt_mem_nhds hSpd.det_pos)
  let c0 : ℝ := Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin T) : ℝ) / 2))
  have hlog_det := (Matrix.hasDerivAt_log_det_of_posDef hS hSpd).const_mul (-(1 / 2 : ℝ))
  have hquad : HasDerivAt (fun s ↦ ⟪x - μ s, (S s)⁻¹.toEuclideanLin (x - μ s)⟫_ℝ)
      (-2 * ⟪x - μ t, (S t)⁻¹.toEuclideanLin μ'⟫_ℝ -
        ⟪x - μ t, ((S t)⁻¹ * S' * (S t)⁻¹).toEuclideanLin (x - μ t)⟫_ℝ) t := by
    have hcoord_u : ∀ i : Fin T, HasDerivAt (fun s ↦ x i - μ s i) (-μ' i) t := fun i ↦
      ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hμ).const_sub (x i)
    have hinv_entry : ∀ i j : Fin T,
        HasDerivAt (fun s ↦ (S s)⁻¹ i j) (-((S t)⁻¹ * S' * (S t)⁻¹) i j) t := fun i j ↦
      Matrix.hasDerivAt_inv_entry_of_posDef (Matrix.hasDerivAt_iff_forall_entry.mp hS) hSpd i j
    have hsum : HasDerivAt
        (fun s ↦ ∑ i : Fin T, ∑ j : Fin T, (x i - μ s i) * ((S s)⁻¹ i j * (x j - μ s j)))
        (∑ i : Fin T, ∑ j : Fin T,
          ((-μ' i) * ((S t)⁻¹ i j * (x j - μ t j)) +
            (x i - μ t i) * ((-((S t)⁻¹ * S' * (S t)⁻¹) i j) * (x j - μ t j) +
              (S t)⁻¹ i j * (-μ' j)))) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (hcoord_u i).mul ((hinv_entry i j).mul (hcoord_u j))
    have hfun : (fun s ↦ ∑ i : Fin T, ∑ j : Fin T,
        (x i - μ s i) * ((S s)⁻¹ i j * (x j - μ s j))) =
        fun s ↦ ⟪x - μ s, (S s)⁻¹.toEuclideanLin (x - μ s)⟫_ℝ := funext fun s ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul, PiLp.sub_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun] at hsum
    refine hsum.congr_deriv ?_
    have hsym := inner_toEuclideanLin_symm (isSymm_of_isHermitian hSpd.inv.isHermitian)
      μ' (x - μ t)
    have hsplit : ∑ i : Fin T, ∑ j : Fin T,
        ((-μ' i) * ((S t)⁻¹ i j * (x j - μ t j)) +
          (x i - μ t i) * ((-((S t)⁻¹ * S' * (S t)⁻¹) i j) * (x j - μ t j) +
            (S t)⁻¹ i j * (-μ' j))) =
        -⟪μ', (S t)⁻¹.toEuclideanLin (x - μ t)⟫_ℝ -
          ⟪x - μ t, ((S t)⁻¹ * S' * (S t)⁻¹).toEuclideanLin (x - μ t)⟫_ℝ -
          ⟪x - μ t, (S t)⁻¹.toEuclideanLin μ'⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul, PiLp.sub_apply, ← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, real_inner_comm ((S t)⁻¹.toEuclideanLin μ'), hsym]; ring
  have hcomb := ((hasDerivAt_const t c0).add hlog_det).add (hquad.const_mul (-(1 / 2 : ℝ)))
  have hev : (fun s ↦ c0 + -(1 / 2 : ℝ) * Real.log (S s).det +
      -(1 / 2 : ℝ) * ⟪x - μ s, (S s)⁻¹.toEuclideanLin (x - μ s)⟫_ℝ) =ᶠ[𝓝 t]
      fun s ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal (μ s) (S s) x) := by
    filter_upwards [hdet_pos] with s hs
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    have hpi : (0 : ℝ) < (2 * Real.pi) ^ (-(Fintype.card (Fin T) : ℝ) / 2) := by positivity
    have hdetr : (0 : ℝ) < (S s).det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hs _
    rw [Real.log_mul (mul_pos hpi hdetr).ne' (Real.exp_pos _).ne',
      Real.log_mul hpi.ne' hdetr.ne', Real.log_rpow hs, Real.log_exp]
    simp only [c0]; ring
  exact (hcomb.congr_of_eventuallyEq hev.symm).congr_deriv (by ring)

/-- **Lemma 3 (Gaussian Invariance under Continuous Replicator PDE with Diffusion)**
(`main.tex:330-339`): for quadratic `f`, if `(μ, S)` satisfy `μ' = S (g + (Hxx + Hxy) μ)` and
`S' = (2 * c_diff) • D + Sᵀ Hxx S`, then `π(t, x)` satisfies the continuous replicator PDE with
diffusion `c_diff` at all `x`. -/
theorem lemma3_gaussian_invariance_pde {T : ℕ}
    (g : EuclideanSpace ℝ (Fin T)) {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (D : Matrix (Fin T) (Fin T) ℝ) (hHxx : Hxx.IsSymm) (hHxy : Hxyᵀ = -Hxy)
    {μ : ℝ → EuclideanSpace ℝ (Fin T)} {μ' : EuclideanSpace ℝ (Fin T)}
    {S : ℝ → Matrix (Fin T) (Fin T) ℝ} {S' : Matrix (Fin T) (Fin T) ℝ}
    {c_diff t : ℝ} (hμ : HasDerivAt μ μ' t) (hS : HasDerivAt S S' t) (hSpd : (S t).PosDef)
    (hμ_ode : μ' = (S t).toEuclideanLin (g + (Hxx + Hxy).toEuclideanLin (μ t)))
    (hS_ode : S' = (2 * c_diff) • D + (S t)ᵀ * Hxx * (S t))
    (x : EuclideanSpace ℝ (Fin T)) :
    SatisfiesReplicatorDiffusionPDE
      (fun s y ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ s) (S s) y)
      (fun s ↦ multivariateGaussian (μ s) (S s))
      (quadraticPerformance g Hxx Hxy) D c_diff t x := by
  let π := fun s y ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ s) (S s) y
  have hpos_ev : ∀ᶠ s in 𝓝 t, 0 < π s x :=
    (((Continuous.matrix_det continuous_id).continuousAt.comp
      (continuousAt_matrix_of_hasDerivAt hS)).eventually (lt_mem_nhds hSpd.det_pos)).mono
      fun s hs ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos hs (μ s) x
  have hpos := TauCeti.Probability.multivariateGaussianPDFReal_pos hSpd.det_pos (μ t) x
  refine (satisfiesReplicatorDiffusionLogPDE_iff π _ _ D c_diff t x hpos hpos_ev).mp ?_
  rw [satisfiesReplicatorDiffusionLogPDE_def]
  refine ⟨inferInstance, TauCeti.Probability.multivariateGaussianPDFReal_nonneg (μ t) (S t),
    hpos, hpos_ev, TauCeti.Probability.measurable_multivariateGaussianPDFReal (μ t) (S t),
    (TauCeti.Probability.multivariateGaussian_eq_withDensity hSpd (μ t)).trans
      (congrArg volume.withDensity (TauCeti.Probability.multivariateGaussianPDF_def (μ t) (S t))),
    (contDiff_multivariateGaussianPDFReal (μ t) (S t)).contDiffAt,
    integrable_quadraticPerformance_multivariateGaussian g Hxx Hxy (μ t) (S t) x, ?_⟩
  have hlog := hasDerivAt_log_multivariateGaussianPDFReal hμ hS hSpd x
  have hdiv := divergenceEuclid_mul_gradient_multivariateGaussianPDFReal (μ t) hSpd D x
  have hexp := integral_quadraticPerformance_multivariateGaussian
    g hHxx hHxy (μ t) hSpd.posSemidef x
  have hSsym : (S t)ᵀ = S t := isSymm_of_isHermitian hSpd.isHermitian
  have hinv_mul := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSpd.det_pos.ne')
  have hmul_inv := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSpd.det_pos.ne')
  have htr : ((S t)⁻¹ * S').trace = 2 * c_diff * (D * (S t)⁻¹).trace + (Hxx * S t).trace := by
    rw [hS_ode, hSsym, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm (S t)⁻¹ D, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hinv_mul, Matrix.one_mul]
  have hlin : ⟪x - μ t, (S t)⁻¹.toEuclideanLin μ'⟫_ℝ =
      ⟪x - μ t, g + (Hxx + Hxy).toEuclideanLin (μ t)⟫_ℝ := by
    rw [hμ_ode, inv_toEuclideanLin_cancel hSpd]
  have hquad : ⟪x - μ t, ((S t)⁻¹ * S' * (S t)⁻¹).toEuclideanLin (x - μ t)⟫_ℝ =
      2 * c_diff * ⟪x - μ t, ((S t)⁻¹ * D * (S t)⁻¹).toEuclideanLin (x - μ t)⟫_ℝ +
        ⟪x - μ t, Hxx.toEuclideanLin (x - μ t)⟫_ℝ := by
    have hm : (S t)⁻¹ * S' * (S t)⁻¹ = (2 * c_diff) • ((S t)⁻¹ * D * (S t)⁻¹) + Hxx := by
      rw [hS_ode, hSsym, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      calc (2 * c_diff) • ((S t)⁻¹ * D * (S t)⁻¹) + (S t)⁻¹ * (S t * Hxx * S t) * (S t)⁻¹
          = (2 * c_diff) • ((S t)⁻¹ * D * (S t)⁻¹) +
              ((S t)⁻¹ * S t) * Hxx * (S t * (S t)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (2 * c_diff) • ((S t)⁻¹ * D * (S t)⁻¹) + Hxx := by
            rw [hinv_mul, hmul_inv, Matrix.one_mul, Matrix.mul_one]
    rw [hm, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      real_inner_smul_right]
  refine hlog.congr_deriv ?_
  dsimp only [π]
  rw [hexp, hdiv, htr, hlin, hquad]
  have hne : TauCeti.Probability.multivariateGaussianPDFReal (μ t) (S t) x ≠ 0 := hpos.ne'
  field_simp [hne]; ring

/-- **Converse and equivalence for Lemma 3** (`main.tex:330-339`): for `(S t).PosDef`,
`S'.IsSymm`, `D.IsSymm`, `Hxx.IsSymm`, and `Hxyᵀ = -Hxy`, the Gaussian density `N(μ(t), S(t))`
satisfies the continuous replicator diffusion PDE at all `x` iff `(μ, S)` satisfy the coupled
moment ODEs `μ' = S (g + (Hxx + Hxy) μ)` and `S' = (2 * c_diff) • D + Sᵀ Hxx S`. -/
theorem lemma3_gaussian_invariance_iff {T : ℕ}
    (g : EuclideanSpace ℝ (Fin T)) {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (D : Matrix (Fin T) (Fin T) ℝ) (hHxx : Hxx.IsSymm) (hHxy : Hxyᵀ = -Hxy) (hD : D.IsSymm)
    {μ : ℝ → EuclideanSpace ℝ (Fin T)} {μ' : EuclideanSpace ℝ (Fin T)}
    {S : ℝ → Matrix (Fin T) (Fin T) ℝ} {S' : Matrix (Fin T) (Fin T) ℝ}
    {c_diff t : ℝ} (hμ : HasDerivAt μ μ' t) (hS : HasDerivAt S S' t)
    (hSpd : (S t).PosDef) (hS' : S'.IsSymm) :
    (∀ x : EuclideanSpace ℝ (Fin T),
      SatisfiesReplicatorDiffusionPDE
        (fun s y ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ s) (S s) y)
        (fun s ↦ multivariateGaussian (μ s) (S s))
        (quadraticPerformance g Hxx Hxy) D c_diff t x) ↔
      (μ' = (S t).toEuclideanLin (g + (Hxx + Hxy).toEuclideanLin (μ t)) ∧
        S' = (2 * c_diff) • D + (S t)ᵀ * Hxx * (S t)) := by
  refine ⟨fun hpde ↦ ?_, fun ⟨hμ_ode, hS_ode⟩ x ↦
    lemma3_gaussian_invariance_pde g D hHxx hHxy hμ hS hSpd hμ_ode hS_ode x⟩
  let π := fun s y ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ s) (S s) y
  have hdet_ev : ∀ᶠ s in 𝓝 t, 0 < (S s).det :=
    ((Continuous.matrix_det continuous_id).continuousAt.comp
      (continuousAt_matrix_of_hasDerivAt hS)).eventually (lt_mem_nhds hSpd.det_pos)
  have hSsym : (S t)ᵀ = S t := isSymm_of_isHermitian hSpd.isHermitian
  have hSinv_sym : (S t)⁻¹ᵀ = (S t)⁻¹ := isSymm_of_isHermitian hSpd.inv.isHermitian
  have hinv_mul := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSpd.det_pos.ne')
  have hmul_inv := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hSpd.det_pos.ne')
  let dμ := (S t)⁻¹.toEuclideanLin μ' - (g + (Hxx + Hxy).toEuclideanLin (μ t))
  let M := (S t)⁻¹ * S' * (S t)⁻¹ - Hxx - (2 * c_diff) • ((S t)⁻¹ * D * (S t)⁻¹)
  let c₀ : ℝ := -(1 / 2 : ℝ) * ((S t)⁻¹ * S').trace -
    (-(1 / 2 : ℝ) * (Hxx * S t).trace - c_diff * (D * (S t)⁻¹).trace)
  have hdiff : ∀ u : EuclideanSpace ℝ (Fin T),
      c₀ + ⟪u, dμ⟫_ℝ + (1 / 2 : ℝ) * ⟪u, M.toEuclideanLin u⟫_ℝ = 0 := fun u ↦ by
    let x := μ t + u
    have hpos := TauCeti.Probability.multivariateGaussianPDFReal_pos hSpd.det_pos (μ t) x
    have hpos_ev : ∀ᶠ s in 𝓝 t, 0 < π s x :=
      hdet_ev.mono fun s hs ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos hs (μ s) x
    have hlog := (satisfiesReplicatorDiffusionLogPDE_iff π _ _ D c_diff t x hpos hpos_ev).mpr
      (hpde x)
    rw [satisfiesReplicatorDiffusionLogPDE_def] at hlog
    have heq := hlog.2.2.2.2.2.2.2.2.unique
      (hasDerivAt_log_multivariateGaussianPDFReal hμ hS hSpd x)
    have hdiv := divergenceEuclid_mul_gradient_multivariateGaussianPDFReal (μ t) hSpd D x
    have hexp := integral_quadraticPerformance_multivariateGaussian
      g hHxx hHxy (μ t) hSpd.posSemidef x
    dsimp only [π] at heq
    rw [hexp, hdiv, mul_div_cancel_left₀ _ hpos.ne',
      show x - μ t = u from add_sub_cancel_left (μ t) u] at heq
    simp only [dμ, M, inner_sub_right, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, real_inner_smul_right, c₀]
    linarith
  have hc0 : c₀ = 0 := by simpa using hdiff 0
  have hlin : ∀ u : EuclideanSpace ℝ (Fin T), ⟪u, dμ⟫_ℝ = 0 := fun u ↦ by
    have hp := hdiff u; have hm := hdiff (-u)
    rw [hc0, zero_add] at hp hm
    simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg] at hm; linarith
  have hquad : ∀ u : EuclideanSpace ℝ (Fin T), ⟪u, M.toEuclideanLin u⟫_ℝ = 0 := fun u ↦ by
    have hp := hdiff u; rw [hc0, zero_add, hlin u, zero_add] at hp; linarith
  have hμ_ode : μ' = (S t).toEuclideanLin (g + (Hxx + Hxy).toEuclideanLin (μ t)) := by
    have h1 := congrArg (S t).toEuclideanLin
      (sub_eq_zero.mp (ext_inner_left ℝ fun u ↦ by rw [hlin u, inner_zero_right] : dμ = 0))
    rwa [toEuclideanLin_inv_cancel hSpd] at h1
  have hMsym : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      hSinv_sym, hS'.eq, hHxx.eq, hD.eq]
    simp only [M, Matrix.mul_assoc]
  have hM0 : M = 0 := Matrix.toEuclideanLin.injective <| LinearMap.ext fun v ↦
    ext_inner_left ℝ fun u ↦ by
      have huv := hquad (u + v)
      simp only [map_add, inner_add_left, inner_add_right, hquad u, hquad v] at huv
      rw [real_inner_comm (M.toEuclideanLin u) v, inner_toEuclideanLin_symm hMsym u v] at huv
      rw [map_zero, LinearMap.zero_apply, inner_zero_right]; linarith
  have hS_eq : (S t)⁻¹ * S' * (S t)⁻¹ =
      Hxx + (2 * c_diff) • ((S t)⁻¹ * D * (S t)⁻¹) :=
    sub_eq_zero.mp (by simpa only [M, sub_sub] using hM0)
  refine ⟨hμ_ode, ?_⟩
  calc S' = ((S t) * (S t)⁻¹) * S' * ((S t)⁻¹ * (S t)) := by
        rw [hmul_inv, hinv_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (S t) * ((S t)⁻¹ * S' * (S t)⁻¹) * (S t) := by simp only [Matrix.mul_assoc]
    _ = (S t) * (Hxx + (2 * c_diff) • ((S t)⁻¹ * D * (S t)⁻¹)) * (S t) := by rw [hS_eq]
    _ = (2 * c_diff) • D + (S t)ᵀ * Hxx * (S t) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (S t) (S t)⁻¹, hmul_inv, Matrix.one_mul, hinv_mul,
          Matrix.mul_one, hSsym, add_comm]

/-- **Eq. (7) vs. Eq. (9) factor-of-2 counterexample** (`main.tex:314, 335`): when `c_diff = 1`
(literal Eq. (7) without `1/2`), `D = 1`, `g = 0`, `Hxx = 0`, `Hxy = 0`, `μ(t) = 0`,
`S₁(t) = (1 + 2t) • 1` satisfies the Eq. (7) PDE for all `t ≥ 0` and all `x`, whereas
`S₂(t) = (1 + t) • 1` (Eq. (9) literal `dS/dt = D`) fails it at `t = 0`. -/
theorem lemma3_literal_eq7_factor_two_counterexample {T : ℕ} (hT : 1 ≤ T) :
    let S₁ : ℝ → Matrix (Fin T) (Fin T) ℝ := fun t ↦ (1 + 2 * t) • (1 : Matrix (Fin T) (Fin T) ℝ)
    let S₂ : ℝ → Matrix (Fin T) (Fin T) ℝ := fun t ↦ (1 + t) • (1 : Matrix (Fin T) (Fin T) ℝ)
    let μ : ℝ → EuclideanSpace ℝ (Fin T) := fun _ ↦ 0
    let f := quadraticPerformance (0 : EuclideanSpace ℝ (Fin T)) 0 0
    (∀ t ≥ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin T),
      SatisfiesReplicatorDiffusionPDE
        (fun s y ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ s) (S₁ s) y)
        (fun s ↦ multivariateGaussian (μ s) (S₁ s)) f 1 1 t x) ∧
    (¬ SatisfiesReplicatorDiffusionPDE
        (fun s y ↦ TauCeti.Probability.multivariateGaussianPDFReal (μ s) (S₂ s) y)
        (fun s ↦ multivariateGaussian (μ s) (S₂ s)) f 1 1 0 0) := by
  intro S₁ S₂ μ f
  refine ⟨fun t ht x ↦ ?_, fun hpde ↦ ?_⟩
  · have hS₁ : HasDerivAt S₁ ((2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) t :=
      Matrix.hasDerivAt_iff_forall_entry.mpr fun i j ↦ by
        simpa [S₁] using (((hasDerivAt_id t).const_mul 2).const_add 1).mul_const
          ((1 : Matrix (Fin T) (Fin T) ℝ) i j)
    exact lemma3_gaussian_invariance_pde 0 1 Matrix.isSymm_zero (by simp) (hasDerivAt_const t 0)
      hS₁ (Matrix.PosDef.one.smul (by linarith)) (by simp) (by simp) x
  · have hpd0 : (S₂ 0).PosDef := by simpa [S₂] using Matrix.PosDef.one
    have hpos := TauCeti.Probability.multivariateGaussianPDFReal_pos hpd0.det_pos (μ 0) 0
    have hS₂ : HasDerivAt S₂ (1 : Matrix (Fin T) (Fin T) ℝ) 0 :=
      Matrix.hasDerivAt_iff_forall_entry.mpr fun i j ↦ by
        simpa [S₂] using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const
          ((1 : Matrix (Fin T) (Fin T) ℝ) i j)
    have hdet_pos : ∀ᶠ s in 𝓝 (0 : ℝ),
        0 < TauCeti.Probability.multivariateGaussianPDFReal (μ s) (S₂ s) 0 :=
      (((Continuous.matrix_det continuous_id).continuousAt.comp
        (continuousAt_matrix_of_hasDerivAt hS₂)).eventually
        (lt_mem_nhds (by simp [S₂]))).mono fun s hs ↦
          TauCeti.Probability.multivariateGaussianPDFReal_pos hs (μ s) 0
    have hlog := (satisfiesReplicatorDiffusionLogPDE_iff _ _ _ _ _ _ _ hpos hdet_pos).mpr hpde
    rw [satisfiesReplicatorDiffusionLogPDE_def] at hlog
    have heq := hlog.2.2.2.2.2.2.2.2.unique (hasDerivAt_log_multivariateGaussianPDFReal
      (hasDerivAt_const 0 (0 : EuclideanSpace ℝ (Fin T))) hS₂ hpd0 0)
    have hdiv := divergenceEuclid_mul_gradient_multivariateGaussianPDFReal (μ 0) hpd0
      (1 : Matrix (Fin T) (Fin T) ℝ) 0
    have hexp := integral_quadraticPerformance_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin T)) Matrix.isSymm_zero
      (by rw [Matrix.transpose_zero, neg_zero]) (μ 0) hpd0.posSemidef 0
    have hS₂0 : S₂ 0 = 1 := by simp [S₂]
    have hne : TauCeti.Probability.multivariateGaussianPDFReal
        (0 : EuclideanSpace ℝ (Fin T)) (1 : Matrix (Fin T) (Fin T) ℝ) 0 ≠ 0 := by
      simpa [μ, hS₂0] using hpos.ne'
    rw [hexp, hdiv] at heq
    dsimp only [f, μ] at heq
    simp only [hS₂0, inv_one, Matrix.mul_one, Matrix.trace_one, Matrix.trace_zero,
      Fintype.card_fin, sub_zero, map_zero, add_zero, inner_zero_right, mul_zero, zero_sub,
      one_mul, mul_div_cancel_left₀ _ hne] at heq
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    linarith

end GaussianInvariancePDE

end Papers.arxiv_2402_06005
