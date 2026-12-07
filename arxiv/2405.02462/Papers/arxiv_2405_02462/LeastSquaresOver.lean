module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Finite Sample Analysis
   and Bounds of Generalization Error of Gradient Descent in In-Context Linear Regression",
   arXiv:2405.02462, https://arxiv.org/abs/2405.02462. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2405_02462.GaussianHigherMoments

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.MatrixNormal.Basic

/-!
# Section 4: Over-Parametrized Least-Squares Generalization Error

Formalizes the deterministic conditional loss decomposition, Gaussian full-rank and
Inverse-Wishart bridges, and over-parametrized (`n + 1 < N`, `n + 3 < N`, noiseless `n ≤ N`)
results of Section 4 (`\label{thm:LSQ}`, `ex_article.tex:337–338, 371–398`) of Karthik Duraisamy
(`arXiv:2405.02462v2`) under standard Lean axioms. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_02462

open MeasureTheory ProbabilityTheory
open TauCeti.Probability (matrixNormalMeasure)
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal ENNReal

private noncomputable abbrev μG (n : ℕ) := stdGaussian (EuclideanSpace ℝ (Fin n))
private noncomputable abbrev μMN (n N : ℕ) :=
  matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1
private noncomputable abbrev μST (n N : ℕ) := (μG N).prod ((μG n).prod (gaussianReal 0 1))
private noncomputable abbrev μMT (m n N : ℕ) := (μMN m N).prod ((μG n).prod (μG m))

variable {m n N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma prod_integral_bridge {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f : Ω → α × β}
    (hf : HasLaw f (μ.prod ν) P) (F : α × β → ℝ) (hFm : Measurable F) (hF_nn : ∀ p, 0 ≤ F p)
    (hinner : ∀ a, Integrable (fun b ↦ F (a, b)) ν) {G : α → ℝ} (hG_int : Integrable G μ)
    (hG_ae : ∀ᵐ a ∂μ, (∫ b, F (a, b) ∂ν) = G a) :
    Integrable (fun ω ↦ F (f ω)) P ∧ (∫ ω, F (f ω) ∂P) = ∫ a, G a ∂μ := by
  have hF : Integrable F (μ.prod ν) := (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall hinner, hG_int.congr
      (hG_ae.mono fun a ha ↦ by simpa only [Real.norm_of_nonneg (hF_nn _)] using ha.symm)⟩
  refine ⟨(integrable_map_measure hFm.aestronglyMeasurable hf.aemeasurable).mp (hf.map_eq ▸ hF),
    ?_⟩
  change (∫ ω, (F ∘ f) ω ∂P) = _
  rw [hf.integral_comp hFm.aestronglyMeasurable, integral_prod _ hF]; exact integral_congr_ae hG_ae

private lemma prod_integral_id {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] (F : α × β → ℝ) (hFm : Measurable F)
    (hF_nn : ∀ p, 0 ≤ F p) (hinner : ∀ a, Integrable (fun b ↦ F (a, b)) ν) {G : α → ℝ}
    (hG_int : Integrable G μ) (hG_eq : ∀ a, (∫ b, F (a, b) ∂ν) = G a) :
    Integrable F (μ.prod ν) ∧ (∫ p, F p ∂(μ.prod ν)) = ∫ a, G a ∂μ := by
  simpa only [id_eq] using prod_integral_bridge (HasLaw.id (μ := μ.prod ν)) F hFm hF_nn hinner
    hG_int (Filter.Eventually.of_forall hG_eq)

/-! ### 1. Deterministic conditional reduction and test-distribution moments -/

private lemma mul_pinv_transpose_eq (X : Matrix (Fin n) (Fin N) ℝ) :
    (X * X.pinv)ᵀ = X * X.pinv := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv X).eq

private lemma pinv_toEuclideanLin_one_sub_mul_pinv (X : Matrix (Fin n) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    X.pinv.toEuclideanLin ((1 - X * X.pinv).toEuclideanLin b) = 0 := by
  have hm : X.pinv * (1 - X * X.pinv) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv, sub_self]
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hm, map_zero, LinearMap.zero_apply]

/-- Exact deterministic decomposition of `lsqScalarPointwiseLoss` for every `X`. -/
theorem lsqScalarPointwiseLoss_eq_sq_inner_sub (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) (z : EuclideanSpace ℝ (Fin N))
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : ℝ) :
    lsqScalarPointwiseLoss w₀ w₁ σ X z xHat zHat =
      (⟪(1 - X * X.pinv).toEuclideanLin (w₁ - w₀) - σ • X.pinvᵀ.toEuclideanLin z,
          xHat⟫_ℝ + σ * zHat) ^ 2 := by
  rw [lsqScalarPointwiseLoss_def, add_sub_right_comm, ← inner_sub_left]; congr 3
  apply WithLp.ofLp_injective 2; funext i
  have hproj : ((X.pinvᵀ * Xᵀ) *ᵥ (w₁.ofLp - w₀.ofLp)) i =
      ((X * X.pinv) *ᵥ (w₁.ofLp - w₀.ofLp)) i := by
    rw [← Matrix.transpose_mul, mul_pinv_transpose_eq]
  have hlin : Xᵀ *ᵥ w₁.ofLp + σ • z.ofLp - Xᵀ *ᵥ w₀.ofLp =
      Xᵀ *ᵥ (w₁.ofLp - w₀.ofLp) + σ • z.ofLp := by rw [Matrix.mulVec_sub]; abel
  simp only [WithLp.ofLp_sub, lsqScalarWeights_def, scalarLinearResponse_def, hlin,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.toLpLin_apply,
    Matrix.sub_mulVec, Matrix.one_mulVec, WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]; rw [hproj]; ring

private lemma poly4_gaussianReal_aux (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    Integrable (fun t : ℝ ↦ c₀ + c₁ * t ^ 1 + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4)
      (gaussianReal 0 1) ∧ (∫ t : ℝ, c₀ + c₁ * t ^ 1 + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4
        ∂gaussianReal 0 1) = c₀ + c₂ + 3 * c₄ := by
  have hi (d : ℕ) (c : ℝ) : Integrable (fun t : ℝ ↦ c * t ^ d) (gaussianReal 0 1) := by
    refine Integrable.const_mul ?_ c; rcases eq_zero_or_pos d with rfl | hd; · simp
    exact ((memLp_id_gaussianReal (μ := 0) (v := 1) (d : ℝ≥0)).integrable_norm_pow
      (by positivity)).mono' (continuous_pow d).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by simp [norm_pow])
  have h1 := (integrable_const c₀).fun_add (hi 1 c₁)
  have h2 := h1.fun_add (hi 2 c₂); have h3 := h2.fun_add (hi 3 c₃)
  refine ⟨h3.fun_add (hi 4 c₄), ?_⟩
  rw [integral_add h3 (hi 4 c₄), integral_add h2 (hi 3 c₃), integral_add h1 (hi 2 c₂),
    integral_add (integrable_const c₀) (hi 1 c₁), integral_const, integral_const_mul c₁,
    (by simp : ∫ t : ℝ, t ^ 1 ∂gaussianReal 0 1 = 0), integral_const_mul c₂, integral_const_mul c₃,
    integral_const_mul c₄, integral_pow_two_gaussianReal_zero_one,
    integral_pow_three_gaussianReal_zero_one, integral_pow_four_gaussianReal_zero_one]; simp; ring

private lemma inner_moments_stdGaussian_local (v : EuclideanSpace ℝ (Fin n)) :
    (∀ k : ℕ, Integrable (fun x ↦ ⟪v, x⟫_ℝ ^ k) (μG n)) ∧
      (∫ x, ⟪v, x⟫_ℝ ^ 2 ∂μG n = ‖v‖ ^ 2) ∧ (∫ x, ⟪v, x⟫_ℝ ^ 4 ∂μG n = 3 * ‖v‖ ^ 4) := by
  have htr : (outerProd v).trace = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Matrix.trace, outerProd_apply, Real.norm_eq_abs, ← sq]
  have hq (x) : ⟪x, (outerProd v).toEuclideanLin x⟫_ℝ = ⟪v, x⟫_ℝ ^ 2 := by
    rw [outerProd_toEuclideanLin, real_inner_smul_right, real_inner_comm x v, sq]
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · rcases eq_zero_or_pos k with rfl | hk; · simp
    exact (((IsGaussian.memLp_id (μG n) (k : ℝ≥0) ENNReal.coe_ne_top).integrable_norm_pow
      (by positivity)).const_mul (‖v‖ ^ k)).mono' ((continuous_const.inner continuous_id).pow
        k).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) k)
  · have h := integral_quadForm_stdGaussian (HasLaw.id (μ := μG n)) (outerProd v)
    simp only [id_eq, hq] at h; rw [h, htr]
  · have h := integral_sq_quadForm_stdGaussian_of_isSymm (HasLaw.id (μ := μG n))
      (by rw [Matrix.IsSymm, outerProd_transpose] : (outerProd v).IsSymm)
    simp only [id_eq, hq, ← pow_mul] at h
    rw [h, outerProd_mul_self, Matrix.trace_smul, smul_eq_mul, htr]; ring

private lemma inner_xz_moments_aux (v : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    (Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (⟪v, p.1⟫_ℝ + σ * p.2) ^ 2)
      ((μG n).prod (gaussianReal 0 1)) ∧ (∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
        (⟪v, p.1⟫_ℝ + σ * p.2) ^ 2 ∂((μG n).prod (gaussianReal 0 1))) = ‖v‖ ^ 2 + σ ^ 2) ∧
    (Integrable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (⟪v, p.1⟫_ℝ + σ * p.2) ^ 4)
      ((μG n).prod (gaussianReal 0 1)) ∧ (∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
        (⟪v, p.1⟫_ℝ + σ * p.2) ^ 4 ∂((μG n).prod (gaussianReal 0 1))) =
      3 * ‖v‖ ^ 4 + 6 * σ ^ 2 * ‖v‖ ^ 2 + 3 * σ ^ 4) := by
  have hm := inner_moments_stdGaussian_local v; have i2 := (hm.1 2).const_mul (6 * σ ^ 2)
  have h2 (x t : ℝ) : (x + σ * t) ^ 2 = x ^ 2 + 2 * x * σ * t ^ 1 + σ ^ 2 * t ^ 2 + 0 * t ^ 3 +
      0 * t ^ 4 := by ring
  have h4 (x t : ℝ) : (x + σ * t) ^ 4 = x ^ 4 + 4 * x ^ 3 * σ * t ^ 1 +
      6 * x ^ 2 * σ ^ 2 * t ^ 2 + 4 * x * σ ^ 3 * t ^ 3 + σ ^ 4 * t ^ 4 := by ring
  have p2 := prod_integral_id (μ := μG n) (ν := gaussianReal 0 1)
    (fun p ↦ (⟪v, p.1⟫_ℝ + σ * p.2) ^ 2) (by fun_prop) (fun _ ↦ sq_nonneg _)
    (fun x ↦ by simp_rw [h2]; exact (poly4_gaussianReal_aux _ _ _ 0 0).1)
    ((hm.1 2).fun_add (integrable_const (σ ^ 2)))
    (fun x ↦ by simp_rw [h2, (poly4_gaussianReal_aux _ _ _ 0 0).2]; ring)
  have p4 := prod_integral_id (μ := μG n) (ν := gaussianReal 0 1)
    (fun p ↦ (⟪v, p.1⟫_ℝ + σ * p.2) ^ 4) (by fun_prop) (fun _ ↦ by positivity)
    (fun x ↦ by simp_rw [h4]; exact (poly4_gaussianReal_aux _ _ _ _ _).1)
    (((hm.1 4).fun_add i2).fun_add (integrable_const (3 * σ ^ 4)))
    (fun x ↦ by simp_rw [h4, (poly4_gaussianReal_aux _ _ _ _ _).2]; ring)
  refine ⟨⟨p2.1, p2.2.trans ?_⟩, ⟨p4.1, p4.2.trans ?_⟩⟩
  · rw [integral_add (hm.1 2) (integrable_const (σ ^ 2)), hm.2.1, integral_const]; simp
  · rw [integral_add ((hm.1 4).fun_add i2) (integrable_const (3 * σ ^ 4)),
      integral_add (hm.1 4) i2, integral_const_mul, integral_const, hm.2.2, hm.2.1]; simp

private lemma norm_sq_linear_stdGaussian_aux (B : Matrix (Fin n) (Fin N) ℝ) :
    Integrable (fun z ↦ ‖B.toEuclideanLin z‖ ^ 2) (μG N) ∧
      (∫ z, ‖B.toEuclideanLin z‖ ^ 2 ∂μG N) = (B * Bᵀ).trace := by
  refine ⟨by simpa [Function.comp_def] using (B.toEuclideanLin.toContinuousLinearMap.comp_memLp'
    (IsGaussian.memLp_id (μG N) 2 ENNReal.ofNat_ne_top)).integrable_norm_pow (by norm_num), ?_⟩
  simp_rw [show ∀ z, ‖B.toEuclideanLin z‖ ^ 2 = ⟪z, (Bᵀ * B).toEuclideanLin z⟫_ℝ from fun z ↦ by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin B (1 : Matrix (Fin n) (Fin n) ℝ) z
    rwa [show (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (B.toEuclideanLin z) =
        B.toEuclideanLin z from by ext i; simp, real_inner_self_eq_norm_sq,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] at h]
  have hq := integral_quadForm_stdGaussian (HasLaw.id (μ := μG N)) (Bᵀ * B)
  dsimp only [id_eq] at hq; rw [hq, Matrix.trace_mul_comm]

section TestMoments
variable (w₀ w₁ : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (X : Matrix (Fin n) (Fin N) ℝ)
include w₀ w₁ σ X

private lemma lsqScalar_norm_sq_split (z : EuclideanSpace ℝ (Fin N)) :
    ‖(1 - X * X.pinv).toEuclideanLin (w₁ - w₀) - σ • X.pinvᵀ.toEuclideanLin z‖ ^ 2 =
      ‖(1 - X * X.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 2 + σ ^ 2 * ‖X.pinvᵀ.toEuclideanLin z‖ ^ 2 := by
  have hadj : ⟪(1 - X * X.pinv).toEuclideanLin (w₁ - w₀), X.pinvᵀ.toEuclideanLin z⟫_ℝ =
      ⟪X.pinv.toEuclideanLin ((1 - X * X.pinv).toEuclideanLin (w₁ - w₀)), z⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  rw [norm_sub_sq_real, inner_smul_right, hadj, pinv_toEuclideanLin_one_sub_mul_pinv,
    inner_zero_left, mul_zero, mul_zero, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma lsqScalarPointwiseLoss_test_aux :
    Integrable (fun q ↦ lsqScalarPointwiseLoss w₀ w₁ σ X q.1 q.2.1 q.2.2) (μST n N) ∧
      (∫ q, lsqScalarPointwiseLoss w₀ w₁ σ X q.1 q.2.1 q.2.2 ∂μST n N) =
        ‖(1 - X * X.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 2 +
          σ ^ 2 * (1 + (X.pinvᵀ * X.pinv).trace) := by
  have i1 := integrable_const (μ := μG N) (‖(1 - X * X.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 2)
  have i2 := (norm_sq_linear_stdGaussian_aux X.pinvᵀ).1.const_mul (σ ^ 2)
  have h := prod_integral_id (μ := μG N) (ν := (μG n).prod (gaussianReal 0 1))
    (fun q ↦ lsqScalarPointwiseLoss w₀ w₁ σ X q.1 q.2.1 q.2.2) (by fun_prop)
    (fun _ ↦ lsqScalarPointwiseLoss_nonneg _ _ _ _ _ _ _) (fun z ↦ by
      simp_rw [lsqScalarPointwiseLoss_eq_sq_inner_sub]; exact (inner_xz_moments_aux _ σ).1.1)
    ((i1.fun_add i2).fun_add (integrable_const (σ ^ 2))) (fun z ↦ by
      simp_rw [lsqScalarPointwiseLoss_eq_sq_inner_sub, (inner_xz_moments_aux _ σ).1.2,
        lsqScalar_norm_sq_split])
  refine ⟨h.1, h.2.trans ?_⟩
  rw [integral_add (i1.fun_add i2) (integrable_const (σ ^ 2)), integral_add i1 i2, integral_const,
    integral_const, integral_const_mul, (norm_sq_linear_stdGaussian_aux X.pinvᵀ).2]
  simp only [probReal_univ, one_smul, Matrix.transpose_transpose]; ring

/-- Integrability of `lsqScalarPointwiseLoss` over test `(z, x̂, ẑ)` for any `X`. -/
theorem integrable_lsqScalarPointwiseLoss_test :
    Integrable (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        lsqScalarPointwiseLoss w₀ w₁ σ X q.1 q.2.1 q.2.2)
      ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1))) :=
  (lsqScalarPointwiseLoss_test_aux w₀ w₁ σ X).1

/-- Conditional first moment of `lsqScalarPointwiseLoss` over `(z, x̂, ẑ)` for any `X`. -/
theorem integral_lsqScalarPointwiseLoss_test :
    ∫ q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ,
        lsqScalarPointwiseLoss w₀ w₁ σ X q.1 q.2.1 q.2.2
      ∂((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1))) =
      ‖(1 - X * X.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 2 +
        σ ^ 2 * (1 + (X.pinvᵀ * X.pinv).trace) := (lsqScalarPointwiseLoss_test_aux w₀ w₁ σ X).2

private lemma sq_lsqScalarPointwiseLoss_test_aux :
    Integrable (fun q ↦ lsqScalarPointwiseLoss w₀ w₁ σ X q.1 q.2.1 q.2.2 ^ 2) (μST n N) ∧
      (∫ q, lsqScalarPointwiseLoss w₀ w₁ σ X q.1 q.2.1 q.2.2 ^ 2 ∂μST n N) =
        6 * σ ^ 4 * ((X.pinvᵀ * X.pinv) * (X.pinvᵀ * X.pinv)).trace +
        3 * σ ^ 4 * ((X.pinvᵀ * X.pinv).trace) ^ 2 +
        3 * ‖(1 - X * X.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 4 +
        6 * σ ^ 2 * (X.pinvᵀ * X.pinv).trace * ‖(1 - X * X.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 2 +
        6 * σ ^ 4 * (X.pinvᵀ * X.pinv).trace +
        6 * σ ^ 2 * ‖(1 - X * X.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 2 + 3 * σ ^ 4 := by
  let c := (1 - X * X.pinv).toEuclideanLin (w₁ - w₀); let B := -(σ • X.pinvᵀ)
  have hB (z) : B.toEuclideanLin z + c = c - σ • X.pinvᵀ.toEuclideanLin z := by
    simp only [B, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply]; abel
  have i1 : Integrable (fun z ↦ 3 * ‖B.toEuclideanLin z + c‖ ^ 4) (μG N) :=
    (((B.toEuclideanLin.toContinuousLinearMap.comp_memLp' (IsGaussian.memLp_id _ 4
      ENNReal.ofNat_ne_top)).add (memLp_const c)).integrable_norm_pow (by norm_num)).const_mul 3
  have i2 := integrable_const (μ := μG N) (6 * σ ^ 2 * ‖c‖ ^ 2 + 3 * σ ^ 4)
  have i3 := (norm_sq_linear_stdGaussian_aux X.pinvᵀ).1.const_mul (6 * σ ^ 4)
  have h4 (z) (p : EuclideanSpace ℝ (Fin n) × ℝ) : lsqScalarPointwiseLoss w₀ w₁ σ X z p.1 p.2 ^ 2
      = (⟪B.toEuclideanLin z + c, p.1⟫_ℝ + σ * p.2) ^ 4 := by
    rw [lsqScalarPointwiseLoss_eq_sq_inner_sub, hB]; ring
  have h := prod_integral_id (μ := μG N) (ν := (μG n).prod (gaussianReal 0 1))
    (fun q ↦ lsqScalarPointwiseLoss w₀ w₁ σ X q.1 q.2.1 q.2.2 ^ 2) (by fun_prop)
    (fun _ ↦ sq_nonneg _) (fun z ↦ by simp_rw [h4 z]; exact (inner_xz_moments_aux _ σ).2.1)
    ((i1.fun_add i2).fun_add i3) (fun z ↦ by
      simp_rw [h4 z, (inner_xz_moments_aux _ σ).2.2, hB]
      dsimp only [c]; rw [lsqScalar_norm_sq_split]; ring)
  have haff := integral_norm_pow_four_affine_stdGaussian (HasLaw.id (μ := μG N)) B c
  have hBtc : Bᵀ.toEuclideanLin c = 0 := by
    rw [show Bᵀ = -(σ • X.pinv) by ext; simp [B], map_neg, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply, pinv_toEuclideanLin_one_sub_mul_pinv, smul_zero, neg_zero]
  dsimp only [id_eq] at haff; refine ⟨h.1, h.2.trans ?_⟩
  rw [integral_add (i1.fun_add i2) i3, integral_add i1 i2, integral_const_mul, integral_const,
    integral_const_mul, (norm_sq_linear_stdGaussian_aux X.pinvᵀ).2, haff, show B * Bᵀ =
      σ ^ 2 • (X.pinvᵀ * X.pinv) by simp [B, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq],
    hBtc]
  simp only [Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, smul_eq_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, probReal_univ]; dsimp only [c]; ring

/-- Integrability of `lsqScalarPointwiseLoss ^ 2` over `(z, x̂, ẑ)` for any `X`. -/
theorem integrable_sq_lsqScalarPointwiseLoss_test :
    Integrable (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        lsqScalarPointwiseLoss w₀ w₁ σ X q.1 q.2.1 q.2.2 ^ 2)
      ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1))) :=
  (sq_lsqScalarPointwiseLoss_test_aux w₀ w₁ σ X).1

/-- Exact conditional second moment of `lsqScalarPointwiseLoss` over `(z, x̂, ẑ)` for any `X`. -/
theorem integral_sq_lsqScalarPointwiseLoss_test :
    ∫ q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ,
        lsqScalarPointwiseLoss w₀ w₁ σ X q.1 q.2.1 q.2.2 ^ 2
      ∂((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1))) =
      6 * σ ^ 4 * ((X.pinvᵀ * X.pinv) * (X.pinvᵀ * X.pinv)).trace +
      3 * σ ^ 4 * ((X.pinvᵀ * X.pinv).trace) ^ 2 +
      3 * ‖(1 - X * X.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 4 +
      6 * σ ^ 2 * (X.pinvᵀ * X.pinv).trace * ‖(1 - X * X.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 2 +
      6 * σ ^ 4 * (X.pinvᵀ * X.pinv).trace +
      6 * σ ^ 2 * ‖(1 - X * X.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 2 + 3 * σ ^ 4 :=
  (sq_lsqScalarPointwiseLoss_test_aux w₀ w₁ σ X).2
end TestMoments

/-! ### 2. Multi-output `rowVec` decomposition -/

private def rowVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ M i j

/-- Frobenius squared norm of `A * (1 - X * X.pinv)` as the sum of projected row norms squared. -/
theorem norm_sq_mul_one_sub_mul_pinv_eq_sum (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin N) ℝ) :
    ‖A * (1 - X * X.pinv)‖ ^ 2 =
      ∑ i : Fin m, ‖(1 - X * X.pinv).toEuclideanLin (WithLp.toLp 2 (A i))‖ ^ 2 := by
  have hsym (j k : Fin n) : ((1 : Matrix (Fin n) (Fin n) ℝ) - X * X.pinv) j k =
      ((1 : Matrix (Fin n) (Fin n) ℝ) - X * X.pinv) k j := by
    have h := congrFun (congrFun (Matrix.transpose_sub 1 (X * X.pinv)) k) j
    rw [Matrix.transpose_one, mul_pinv_transpose_eq] at h; simpa only [Matrix.transpose_apply]
  rw [frobenius_norm_sq_eq_sum_sq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; congr 1
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hsym j k, mul_comm]

private lemma measurePreserving_row_test (i : Fin m) :
    MeasurePreserving (fun p : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) ↦ (rowVec p.1 i, p.2.1, p.2.2 i)) (μMT m n N) (μST n N) := by
  have hZ := hasLaw_matrixNormalMeasure_zero_one_iff_iIndepFun.mp (HasLaw.id (μ := μMN m N))
  dsimp only [id_eq] at hZ
  have hrow : HasLaw (fun Z : Matrix (Fin m) (Fin N) ℝ ↦ rowVec Z i) (μG N) (μMN m N) :=
    hasLaw_stdGaussian_iff_iIndepFun.mpr
      ⟨by simpa only [rowVec, WithLp.ofLp_toLp] using
          hZ.1.precomp (g := fun r : Fin N ↦ (i, r)) (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
       fun r ↦ by simpa only [rowVec, WithLp.ofLp_toLp] using hZ.2 i r⟩
  exact MeasurePreserving.prod ⟨(WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun _ ↦
      Matrix.measurable_apply), hrow.map_eq⟩ ((MeasurePreserving.id _).prod
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable,
      ((hasLaw_stdGaussian_iff_iIndepFun.mp (HasLaw.id (μ := μG m))).2 i).map_eq⟩)

section MultiTest
variable (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (X : Matrix (Fin n) (Fin N) ℝ)
include W₀ W₁ σ X

private lemma lsqPointwiseLoss_eq_sum_lsqScalarPointwiseLoss (Z : Matrix (Fin m) (Fin N) ℝ)
    (xHat : EuclideanSpace ℝ (Fin n)) (zHat : EuclideanSpace ℝ (Fin m)) :
    lsqPointwiseLoss W₀ W₁ σ X Z xHat zHat = ∑ i : Fin m,
      lsqScalarPointwiseLoss (rowVec W₀ i) (rowVec W₁ i) σ X (rowVec Z i) xHat (zHat i) := by
  rw [lsqPointwiseLoss_eq_norm_sub, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, lsqScalarPointwiseLoss_eq_sq_inner_sub]; congr 1
  have hdot {r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin n) ℝ) :
      ((A * B).toEuclideanLin xHat).ofLp i =
        (Bᵀ.toEuclideanLin (rowVec A i)).ofLp ⬝ᵥ xHat.ofLp := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, rowVec,
      WithLp.ofLp_toLp, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 := hdot (W₁ - W₀) (1 - X * X.pinv)
  rw [Matrix.transpose_sub, Matrix.transpose_one, mul_pinv_transpose_eq] at h2
  rw [map_sub, map_smul]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
    WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inner_sub_left,
    inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, conj_trivial]
  rw [show rowVec W₁ i - rowVec W₀ i = rowVec (W₁ - W₀) i by ext k; simp [rowVec], h2,
    hdot Z X.pinv, dotProduct_comm _ xHat.ofLp, dotProduct_comm _ xHat.ofLp]

private lemma lsqPointwiseLoss_test_aux :
    Integrable (fun q ↦ lsqPointwiseLoss W₀ W₁ σ X q.1 q.2.1 q.2.2) (μMT m n N) ∧
      (∫ q, lsqPointwiseLoss W₀ W₁ σ X q.1 q.2.1 q.2.2 ∂μMT m n N) =
        ‖(W₁ - W₀) * (1 - X * X.pinv)‖ ^ 2 +
          (m : ℝ) * σ ^ 2 * (1 + (X.pinvᵀ * X.pinv).trace) := by
  have hint (i : Fin m) : Integrable (fun q : Matrix (Fin m) (Fin N) ℝ ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      lsqScalarPointwiseLoss (rowVec W₀ i) (rowVec W₁ i) σ X (rowVec q.1 i) q.2.1 (q.2.2 i))
      (μMT m n N) :=
    (measurePreserving_row_test (m := m) (n := n) (N := N) i).integrable_comp_of_integrable
      (integrable_lsqScalarPointwiseLoss_test (rowVec W₀ i) (rowVec W₁ i) σ X)
  simp_rw [lsqPointwiseLoss_eq_sum_lsqScalarPointwiseLoss]
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ hint i, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hterm (i : Fin m) : (∫ q, lsqScalarPointwiseLoss (rowVec W₀ i) (rowVec W₁ i) σ X
      (rowVec q.1 i) q.2.1 (q.2.2 i) ∂μMT m n N) = ‖(1 - X * X.pinv).toEuclideanLin
        (WithLp.toLp 2 ((W₁ - W₀) i))‖ ^ 2 + σ ^ 2 * (1 + (X.pinvᵀ * X.pinv).trace) := by
    have hcomp := (measurePreserving_row_test i).hasLaw.integral_comp
      (by fun_prop : Measurable fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        lsqScalarPointwiseLoss (rowVec W₀ i) (rowVec W₁ i) σ X q.1 q.2.1
          q.2.2).aestronglyMeasurable
    dsimp only [Function.comp_def] at hcomp; rw [hcomp, integral_lsqScalarPointwiseLoss_test,
      show rowVec W₁ i - rowVec W₀ i = WithLp.toLp 2 ((W₁ - W₀) i) by ext k; simp [rowVec]]
  simp_rw [hterm, Finset.sum_add_distrib, ← norm_sq_mul_one_sub_mul_pinv_eq_sum]
  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Integrability of multi-output `lsqPointwiseLoss` over `(Z, x̂, ẑ)` for any `X`. -/
theorem integrable_lsqPointwiseLoss_test :
    Integrable (fun q : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin m) ↦ lsqPointwiseLoss W₀ W₁ σ X q.1 q.2.1 q.2.2)
      ((matrixNormalMeasure (0 : Matrix (Fin m) (Fin N) ℝ) 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin m))))) := (lsqPointwiseLoss_test_aux W₀ W₁ σ X).1

/-- Conditional first moment of multi-output `lsqPointwiseLoss` over `(Z, x̂, ẑ)`. -/
theorem integral_lsqPointwiseLoss_test :
    ∫ q : Matrix (Fin m) (Fin N) ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        lsqPointwiseLoss W₀ W₁ σ X q.1 q.2.1 q.2.2
      ∂((matrixNormalMeasure (0 : Matrix (Fin m) (Fin N) ℝ) 1 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
          (stdGaussian (EuclideanSpace ℝ (Fin m))))) =
      ‖(W₁ - W₀) * (1 - X * X.pinv)‖ ^ 2 + (m : ℝ) * σ ^ 2 * (1 + (X.pinvᵀ * X.pinv).trace) :=
  (lsqPointwiseLoss_test_aux W₀ W₁ σ X).2
end MultiTest

/-! ### 3. Gaussian matrix measure, full-rank bridges, and Inverse-Wishart integrability -/

/-- `MeasureTheory.stdGaussianMatrixMeasure n N` equals `matrixNormalMeasure 0 1 1`. -/
theorem stdGaussianMatrixMeasure_eq_matrixNormalMeasure (n N : ℕ) :
    stdGaussianMatrixMeasure n N = matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1 := by
  have hE (ij) := (measurePreserving_eval (fun _ : Fin n × Fin N ↦ gaussianReal 0 1) ij).hasLaw
  have hLaw : HasLaw (fun f : Fin n × Fin N → ℝ ↦ Matrix.of fun i j ↦ f (i, j)) (μMN n N)
      (Measure.pi fun _ : Fin n × Fin N ↦ gaussianReal 0 1) :=
    hasLaw_matrixNormalMeasure_zero_one_iff_iIndepFun.mpr
      ⟨(iIndepFun_iff_hasLaw_pi_pi hE).mpr HasLaw.id, fun i j ↦ hE (i, j)⟩
  rw [stdGaussianMatrixMeasure_def, hLaw.map_eq]

/-- Under full row rank, `X.pinvᵀ * X.pinv = (X * Xᵀ)⁻¹`. -/
theorem pinv_transpose_mul_pinv_eq_inv_mul_transpose {X : Matrix (Fin n) (Fin N) ℝ}
    (hX : Function.Injective X.vecMul) : X.pinvᵀ * X.pinv = (X * Xᵀ)⁻¹ := by
  have hUnit : IsUnit (X * Xᵀ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective X).mpr hX
  rw [Matrix.pinv_eq_of_vecMul_injective hX, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    show (X * Xᵀ)ᵀ = X * Xᵀ by rw [Matrix.transpose_mul, Matrix.transpose_transpose],
    Matrix.mul_assoc, ← Matrix.mul_assoc X Xᵀ,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.mul_one]

/-- Under full column rank, `X.pinv * X.pinvᵀ = (Xᵀ * X)⁻¹`. -/
theorem pinv_mul_pinv_transpose_eq_inv_transpose_mul {X : Matrix (Fin n) (Fin N) ℝ}
    (hX : Function.Injective X.mulVec) : X.pinv * X.pinvᵀ = (Xᵀ * X)⁻¹ := by
  have hp : Xᵀ.pinv = X.pinvᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose X
  have hinj : Function.Injective Xᵀ.vecMul := fun u v huv ↦ hX (by
    change u ᵥ* Xᵀ = v ᵥ* Xᵀ at huv
    rwa [Matrix.vecMul_transpose, Matrix.vecMul_transpose] at huv)
  simpa only [hp, Matrix.transpose_transpose] using
    pinv_transpose_mul_pinv_eq_inv_mul_transpose hinj

private lemma starProjection_range_mulVecLin (G : Matrix (Fin n) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (G * G.pinv).toEuclideanLin x = (LinearMap.range
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)).starProjection x := by
  have hmem : (G * G.pinv).toEuclideanLin x ∈ LinearMap.range
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin) :=
    ⟨G.pinv *ᵥ x.ofLp, WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])⟩
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_).symm; rintro _ ⟨v, rfl⟩
  have hmul0 : Gᵀ * (1 - G * G.pinv) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← mul_pinv_transpose_eq, ← Matrix.transpose_mul,
      Matrix.mul_pinv_mul_self, sub_self]
  rw [show x - (G * G.pinv).toEuclideanLin x = (1 - G * G.pinv).toEuclideanLin x by
    ext i; simp [Matrix.toLpLin_apply], real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  change ((1 - G * G.pinv) *ᵥ x.ofLp) ⬝ᵥ (G *ᵥ v) = 0
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hmul0,
    Matrix.zero_mulVec, zero_dotProduct]

/-- On every full-column-rank `G`, `(1 - G * G.pinv).toEuclideanLin` equals
`orthComplProjEquiv n N hk (rangeProjOrStd n N hk G)`. -/
theorem one_sub_mul_pinv_toEuclideanLin_eq_orthComplProj (hk : N ≤ n)
    {G : Matrix (Fin n) (Fin N) ℝ} (hG : Module.finrank ℝ (LinearMap.range
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)) = N) :
    (1 - G * G.pinv).toEuclideanLin =
      (orthComplProjEquiv n N hk (rangeProjOrStd n N hk G)).1.toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  rw [ContinuousLinearMap.coe_coe, coe_orthComplProjEquiv, ContinuousLinearMap.orthCompl_apply,
    coe_rangeProjOrStd_of_finrank_eq hk hG, ← starProjection_range_mulVecLin]
  ext i; simp [Matrix.toLpLin_apply]

/-- For every `G`, `‖(1 - G * G.pinv).toEuclideanLin b‖ ^ 2 ≤ ‖b‖ ^ 2`. -/
theorem one_sub_mul_pinv_norm_sq_le (G : Matrix (Fin n) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : ‖(1 - G * G.pinv).toEuclideanLin b‖ ^ 2 ≤ ‖b‖ ^ 2 := by
  let W := LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)
  have hproj : (1 - G * G.pinv).toEuclideanLin b = Wᗮ.starProjection b := by
    rw [Submodule.starProjection_orthogonal]; change _ = b - W.starProjection b
    rw [← starProjection_range_mulVecLin]; ext i; simp [Matrix.toLpLin_apply]
  rw [hproj]
  linarith [Submodule.norm_sq_eq_add_norm_sq_starProjection b W, sq_nonneg ‖W.starProjection b‖]

private lemma integrable_inv_tr_aux (n : ℕ) {f : Ω → ℝ}
    (hf0 : n = 0 → f = 0) (hfne : 0 < n → (∫ ω, f ω ∂P) ≠ 0) : Integrable f P := by
  rcases eq_zero_or_pos n with rfl | hn; · simp [hf0 rfl]
  exact Classical.byContradiction fun h ↦ hfne hn (integral_undef h)

private lemma iw_den3_pos (hN : n + 3 < N) :
    0 < ((N : ℝ) - n - 3) * ((N : ℝ) - n - 1) * ((N : ℝ) - n) := by
  have : (n : ℝ) + 3 < N := by exact_mod_cast hN
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

section MatrixNormalBridges
variable {X : Ω → Matrix (Fin n) (Fin N) ℝ} (hX : HasLaw X (matrixNormalMeasure 0 1 1) P)
include hX

/-- For `N ≤ n`, `matrixNormalMeasure 0 1 1`-distributed `X` has injective `mulVec` a.e. -/
theorem ae_mulVec_injective_matrixNormal (hNn : N ≤ n) :
    ∀ᵐ ω ∂P, Function.Injective (X ω).mulVec := by
  have hdet := ae_det_leadingMinor_ne_zero_stdGaussianMatrixMeasure n N hNn
  rw [stdGaussianMatrixMeasure_eq_matrixNormalMeasure, ← hX.map_eq] at hdet
  have hm : MeasurableSet {G : Matrix (Fin n) (Fin N) ℝ |
      (G.submatrix (Fin.castLE hNn) id).det ≠ 0} := (isClosed_singleton.preimage
    ((continuous_id.matrix_submatrix (Fin.castLE hNn) id).matrix_det)).measurableSet.compl
  filter_upwards [(ae_map_iff hX.aemeasurable hm).mp hdet] with ω hω u v huv
  exact Matrix.mulVec_injective_of_det_ne_zero hω
    (funext fun r ↦ congr_fun huv (Fin.castLE hNn r))

private lemma hasLaw_transpose_mn :
    HasLaw (fun ω ↦ (X ω)ᵀ) (matrixNormalMeasure (0 : Matrix (Fin N) (Fin n) ℝ) 1 1) P :=
  HasLaw.fun_comp ⟨continuous_id.matrix_transpose.measurable.aemeasurable, by
    simp [TauCeti.Probability.map_transpose_matrixNormalMeasure]⟩ hX

/-- For `n ≤ N`, `matrixNormalMeasure 0 1 1`-distributed `X` has injective `vecMul` a.e. -/
theorem ae_vecMul_injective_matrixNormal (hnN : n ≤ N) :
    ∀ᵐ ω ∂P, Function.Injective (X ω).vecMul := by
  filter_upwards [ae_mulVec_injective_matrixNormal (hasLaw_transpose_mn hX) hnN] with ω hω u v h
  exact hω (by simpa only [Matrix.mulVec_transpose] using h)

/-- Integrability of `((X * Xᵀ)⁻¹).trace` for `X ~ matrixNormalMeasure 0 1 1` (`n + 1 < N`). -/
theorem integrable_trace_inv_mul_transpose_matrixNormal (hN : n + 1 < N) :
    Integrable (fun ω ↦ ((X ω * (X ω)ᵀ)⁻¹).trace) P :=
  integrable_inv_tr_aux n (fun h ↦ by subst h; ext; simp [Matrix.trace]) fun hn ↦ by
    have : (n : ℝ) + 1 < N := by exact_mod_cast hN
    rw [integral_trace_inv_mul_transpose_matrixNormal hX hN]
    exact ne_of_gt (div_pos (Nat.cast_pos.mpr hn) (by linarith))

/-- Integrability of `(((X * Xᵀ)⁻¹)²).trace` for `X ~ matrixNormalMeasure 0 1 1` (`n + 3 < N`). -/
theorem integrable_trace_sq_inv_mul_transpose_matrixNormal (hN : n + 3 < N) :
    Integrable (fun ω ↦ (((X ω * (X ω)ᵀ)⁻¹) * ((X ω * (X ω)ᵀ)⁻¹)).trace) P :=
  integrable_inv_tr_aux n (fun h ↦ by subst h; ext; simp [Matrix.trace]) fun hn ↦ by
    have : (n : ℝ) + 3 < N := by exact_mod_cast hN
    rw [integral_trace_sq_inv_mul_transpose_matrixNormal hX hN]
    exact ne_of_gt (div_pos (mul_pos (by linarith) (Nat.cast_pos.mpr hn)) (iw_den3_pos hN))

/-- Integrability of `(((X * Xᵀ)⁻¹).trace)²` for `X ~ matrixNormalMeasure 0 1 1` (`n + 3 < N`). -/
theorem integrable_sq_trace_inv_mul_transpose_matrixNormal (hN : n + 3 < N) :
    Integrable (fun ω ↦ (((X ω * (X ω)ᵀ)⁻¹).trace) ^ 2) P :=
  integrable_inv_tr_aux n (fun h ↦ by subst h; ext; simp [Matrix.trace]) fun hn ↦ by
    have : (n : ℝ) + 3 < N := by exact_mod_cast hN
    rw [integral_sq_trace_inv_mul_transpose_matrixNormal hX hN]
    exact ne_of_gt (div_pos (mul_pos (Nat.cast_pos.mpr hn) (by nlinarith)) (iw_den3_pos hN))

/-- Integrability of `((Xᵀ * X)⁻¹).trace` for `X ~ matrixNormalMeasure 0 1 1` (`N + 1 < n`). -/
theorem integrable_trace_inv_transpose_mul_matrixNormal (hn : N + 1 < n) :
    Integrable (fun ω ↦ (((X ω)ᵀ * X ω)⁻¹).trace) P := by
  simpa only [Matrix.transpose_transpose] using
    integrable_trace_inv_mul_transpose_matrixNormal (hasLaw_transpose_mn hX) hn

/-- Integrability of `(((Xᵀ * X)⁻¹)²).trace` for `X ~ matrixNormalMeasure 0 1 1` (`N + 3 < n`). -/
theorem integrable_trace_sq_inv_transpose_mul_matrixNormal (hn : N + 3 < n) :
    Integrable (fun ω ↦ ((((X ω)ᵀ * X ω)⁻¹) * (((X ω)ᵀ * X ω)⁻¹)).trace) P := by
  simpa only [Matrix.transpose_transpose] using
    integrable_trace_sq_inv_mul_transpose_matrixNormal (hasLaw_transpose_mn hX) hn

/-- Integrability of `(((Xᵀ * X)⁻¹).trace)²` for `X ~ matrixNormalMeasure 0 1 1` (`N + 3 < n`). -/
theorem integrable_sq_trace_inv_transpose_mul_matrixNormal (hn : N + 3 < n) :
    Integrable (fun ω ↦ ((((X ω)ᵀ * X ω)⁻¹).trace) ^ 2) P := by
  simpa only [Matrix.transpose_transpose] using
    integrable_sq_trace_inv_mul_transpose_matrixNormal (hasLaw_transpose_mn hX) hn
end MatrixNormalBridges

/-! ### 4. Chebyshev helpers, product bridges, and over-parametrized theorems -/

/-- Real-valued Chebyshev tail bound for an `L²` random variable on a probability space. -/
theorem chebyshev_real_of_memLp [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P)
    {ε : ℝ} (hε : 0 < ε) : P.real {ω | ε ≤ |f ω - P[f]|} ≤ variance f P / ε ^ 2 :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hf hε)).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg f P) (sq_nonneg ε)))

/-- One-sided Chebyshev bound with probability at least `1 - δ` for an `L²` random variable. -/
theorem chebyshev_one_sub_delta_of_memLp [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P)
    {δ : ℝ} (hδ : 0 < δ) : 1 - δ ≤ P.real {ω | f ω ≤ P[f] + Real.sqrt (variance f P / δ)} := by
  by_cases hV : variance f P = 0
  · have hae : f =ᵐ[P] fun _ ↦ P[f] :=
      (evariance_eq_zero_iff hf.aemeasurable).mp (by simpa [hV] using hf.ofReal_variance_eq.symm)
    have hnull : P {ω | f ω ≤ P[f] + Real.sqrt (variance f P / δ)}ᶜ = 0 := by
      change P {ω | ¬ f ω ≤ _} = 0; rw [← ae_iff]; filter_upwards [hae] with ω hω; simp [hω, hV]
    have hc := measureReal_compl₀ (nullMeasurableSet_le hf.aemeasurable aemeasurable_const :
      NullMeasurableSet {ω | f ω ≤ P[f] + Real.sqrt (variance f P / δ)} P)
    rw [measureReal_def, hnull, ENNReal.toReal_zero, probReal_univ] at hc; linarith
  · have hVpos : 0 < variance f P := lt_of_le_of_ne (variance_nonneg f P) (Ne.symm hV)
    let ε := Real.sqrt (variance f P / δ); have hε : 0 < ε := by positivity
    have hmono := measureReal_mono (show {ω | ε ≤ |f ω - P[f]|}ᶜ ⊆ {ω | f ω ≤ P[f] + ε} from
      fun ω hω ↦ by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
                    linarith [(abs_lt.mp hω).2]) (measure_ne_top P _)
    have hnm : NullMeasurableSet {ω | ε ≤ |f ω - P[f]|} P := by
      simpa only [Function.comp_def] using nullMeasurableSet_le aemeasurable_const
        (continuous_abs.measurable.comp_aemeasurable (hf.aemeasurable.sub_const P[f]))
    rw [measureReal_compl₀ hnm, probReal_univ] at hmono
    have hsq : variance f P / ε ^ 2 = δ := by
      dsimp [ε]; rw [Real.sq_sqrt (by positivity)]; field_simp
    change 1 - δ ≤ P.real {ω | f ω ≤ P[f] + ε}; linarith [chebyshev_real_of_memLp hf hε]

private lemma hasLaw_mn_id (n N : ℕ) :
    HasLaw (fun X : Matrix (Fin n) (Fin N) ℝ ↦ X) (μMN n N) (μMN n N) := HasLaw.id

section ScalarOver
variable (w₀ w₁ : EuclideanSpace ℝ (Fin n))
  {X : Ω → Matrix (Fin n) (Fin N) ℝ} {z : Ω → EuclideanSpace ℝ (Fin N)}
  {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → ℝ}
  (hLaw : HasLaw (fun ω ↦ (X ω, z ω, xHat ω, zHat ω))
    ((matrixNormalMeasure 0 1 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin N))).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (gaussianReal 0 1)))) P)
include hLaw

/-- Shared Fubini bridge for `lsqScalarPointwiseLoss`. -/
theorem lsqScalarPointwiseLoss_prod_integral_eq (σ : ℝ) {G : Matrix (Fin n) (Fin N) ℝ → ℝ}
    (hG_int : Integrable G (matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1))
    (hG_ae : ∀ᵐ X' ∂matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1,
      ‖(1 - X' * X'.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 2 +
        σ ^ 2 * (1 + (X'.pinvᵀ * X'.pinv).trace) = G X') :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω)) P ∧
      (∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ∂P) =
        ∫ X', G X' ∂matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1 :=
  prod_integral_bridge hLaw (fun p ↦ lsqScalarPointwiseLoss w₀ w₁ σ p.1 p.2.1 p.2.2.1 p.2.2.2)
    (by fun_prop) (fun _ ↦ lsqScalarPointwiseLoss_nonneg _ _ _ _ _ _ _)
    (fun _ ↦ integrable_lsqScalarPointwiseLoss_test _ _ _ _) hG_int
    (hG_ae.mono fun X' hX' ↦ (integral_lsqScalarPointwiseLoss_test w₀ w₁ σ X').trans hX')

/-- Shared Fubini bridge for `lsqScalarPointwiseLoss ^ 2`. -/
theorem sq_lsqScalarPointwiseLoss_prod_integral_eq (σ : ℝ) {G : Matrix (Fin n) (Fin N) ℝ → ℝ}
    (hG_int : Integrable G (matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1))
    (hG_ae : ∀ᵐ X' ∂matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1,
      6 * σ ^ 4 * ((X'.pinvᵀ * X'.pinv) * (X'.pinvᵀ * X'.pinv)).trace +
        3 * σ ^ 4 * ((X'.pinvᵀ * X'.pinv).trace) ^ 2 +
        3 * ‖(1 - X' * X'.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 4 +
        6 * σ ^ 2 * (X'.pinvᵀ * X'.pinv).trace *
          ‖(1 - X' * X'.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 2 +
        6 * σ ^ 4 * (X'.pinvᵀ * X'.pinv).trace +
        6 * σ ^ 2 * ‖(1 - X' * X'.pinv).toEuclideanLin (w₁ - w₀)‖ ^ 2 + 3 * σ ^ 4 = G X') :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ^ 2) P ∧
      (∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P) =
        ∫ X', G X' ∂matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1 :=
  prod_integral_bridge hLaw (fun p ↦ lsqScalarPointwiseLoss w₀ w₁ σ p.1 p.2.1 p.2.2.1 p.2.2.2 ^ 2)
    (by fun_prop) (fun _ ↦ sq_nonneg _)
    (fun _ ↦ integrable_sq_lsqScalarPointwiseLoss_test _ _ _ _) hG_int
    (hG_ae.mono fun X' hX' ↦ (integral_sq_lsqScalarPointwiseLoss_test w₀ w₁ σ X').trans hX')

/-- Noiseless (`σ = 0`) over-parametrized (`n ≤ N`) exact interpolation: `ℓ = 0` a.e. -/
theorem ae_eq_zero_lsqScalarPointwiseLoss_zero_noise (hnN : n ≤ N) :
    ∀ᵐ ω ∂P, lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) = 0 := by
  filter_upwards [ae_vecMul_injective_matrixNormal (measurePreserving_fst.fun_comp_hasLaw hLaw)
    hnN] with ω hω
  rw [lsqScalarPointwiseLoss_eq_sq_inner_sub, mul_pinv_eq_one_of_vecMul_injective hω, sub_self]
  simp

/-- Integrability of noiseless over-parametrized (`n ≤ N`) scalar least-squares loss. -/
theorem integrable_lsqScalarPointwiseLoss_zero_noise (hnN : n ≤ N) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω)) P :=
  (integrable_zero _ _ P).congr
    ((ae_eq_zero_lsqScalarPointwiseLoss_zero_noise w₀ w₁ hLaw hnN).mono fun _ h ↦ h.symm)

/-- Expected noiseless over-parametrized (`n ≤ N`) scalar least-squares loss is `0`. -/
theorem expected_lsqScalarPointwiseLoss_zero_noise (hnN : n ≤ N) :
    ∫ ω, lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) ∂P = 0 :=
  integral_eq_zero_of_ae (ae_eq_zero_lsqScalarPointwiseLoss_zero_noise w₀ w₁ hLaw hnN)

/-- Integrability of squared noiseless over-parametrized (`n ≤ N`) scalar least-squares loss. -/
theorem integrable_sq_lsqScalarPointwiseLoss_zero_noise (hnN : n ≤ N) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) ^ 2) P :=
  (integrable_zero _ _ P).congr
    ((ae_eq_zero_lsqScalarPointwiseLoss_zero_noise w₀ w₁ hLaw hnN).mono fun _ h ↦ by simp [h])

/-- Expected squared noiseless over-parametrized (`n ≤ N`) scalar least-squares loss is `0`. -/
theorem expected_sq_lsqScalarPointwiseLoss_zero_noise (hnN : n ≤ N) :
    ∫ ω, lsqScalarPointwiseLoss w₀ w₁ 0 (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P = 0 :=
  integral_eq_zero_of_ae
    ((ae_eq_zero_lsqScalarPointwiseLoss_zero_noise w₀ w₁ hLaw hnN).mono fun _ h ↦ by simp [h])

private lemma over_first_moment_bridge (hN : n + 1 < N) (σ : ℝ) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω)) P ∧
      (∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ∂P) =
        σ ^ 2 * (1 + (n : ℝ) / ((N : ℝ) - (n : ℝ) - 1)) := by
  have hi := integrable_trace_inv_mul_transpose_matrixNormal (hasLaw_mn_id n N) hN
  have hbr := lsqScalarPointwiseLoss_prod_integral_eq w₀ w₁ hLaw σ
    (((integrable_const (1 : ℝ)).fun_add hi).const_mul (σ ^ 2)) (by
      filter_upwards [ae_vecMul_injective_matrixNormal (hasLaw_mn_id n N) (by omega)] with X' hX'
      rw [mul_pinv_eq_one_of_vecMul_injective hX', sub_self, map_zero, LinearMap.zero_apply,
        norm_zero, sq, zero_mul, zero_add, pinv_transpose_mul_pinv_eq_inv_mul_transpose hX'])
  refine ⟨hbr.1, hbr.2.trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hi, integral_const,
    integral_trace_inv_mul_transpose_matrixNormal (hasLaw_mn_id n N) hN]; simp

/-- Integrability of over-parametrized (`n + 1 < N`) scalar least-squares test loss. -/
theorem integrable_lsqScalarPointwiseLoss_over (hN : n + 1 < N) (σ : ℝ) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω)) P :=
  (over_first_moment_bridge w₀ w₁ hLaw hN σ).1

/-- Expected generalization error of over-parametrized (`n + 1 < N`) scalar least squares
(`\label{thm:LSQ}`, `ex_article.tex:337`). -/
theorem expected_lsqScalarPointwiseLoss_over (hN : n + 1 < N) (σ : ℝ) :
    ∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ∂P =
      σ ^ 2 * (1 + (n : ℝ) / ((N : ℝ) - (n : ℝ) - 1)) :=
  (over_first_moment_bridge w₀ w₁ hLaw hN σ).2

private lemma over_second_moment_bridge (hN : n + 3 < N) (σ : ℝ) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ^ 2) P ∧
      (∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P) =
        σ ^ 4 * (3 * ((N : ℝ) - 1) * ((N : ℝ) - 3) /
          (((N : ℝ) - (n : ℝ) - 1) * ((N : ℝ) - (n : ℝ) - 3))) := by
  have hId := hasLaw_mn_id n N
  have i1 := (integrable_trace_sq_inv_mul_transpose_matrixNormal hId hN).const_mul (6 * σ ^ 4)
  have i2 := (integrable_sq_trace_inv_mul_transpose_matrixNormal hId hN).const_mul (3 * σ ^ 4)
  have i3 :=
    (integrable_trace_inv_mul_transpose_matrixNormal hId (by omega)).const_mul (6 * σ ^ 4)
  have hbr := sq_lsqScalarPointwiseLoss_prod_integral_eq w₀ w₁ hLaw σ
    (((i1.fun_add i2).fun_add i3).fun_add (integrable_const (3 * σ ^ 4))) (by
      filter_upwards [ae_vecMul_injective_matrixNormal hId (by omega)] with X' hX'
      rw [mul_pinv_eq_one_of_vecMul_injective hX', sub_self, map_zero, LinearMap.zero_apply,
        norm_zero, pinv_transpose_mul_pinv_eq_inv_mul_transpose hX']; ring)
  refine ⟨hbr.1, hbr.2.trans ?_⟩
  rw [integral_add ((i1.fun_add i2).fun_add i3) (integrable_const (3 * σ ^ 4)),
    integral_add (i1.fun_add i2) i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, integral_trace_sq_inv_mul_transpose_matrixNormal hId hN,
    integral_sq_trace_inv_mul_transpose_matrixNormal hId hN,
    integral_trace_inv_mul_transpose_matrixNormal hId (by omega)]
  have : (n : ℝ) + 3 < N := by exact_mod_cast hN
  simp only [probReal_univ, one_smul]
  field_simp [(by linarith : (N : ℝ) - n - 1 ≠ 0), (by linarith : (N : ℝ) - n - 3 ≠ 0),
    (by linarith : (N : ℝ) - n ≠ 0)]; ring

/-- Integrability of squared over-parametrized (`n + 3 < N`) scalar least-squares loss. -/
theorem integrable_sq_lsqScalarPointwiseLoss_over (hN : n + 3 < N) (σ : ℝ) :
    Integrable (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ^ 2) P :=
  (over_second_moment_bridge w₀ w₁ hLaw hN σ).1

/-- Exact second moment of over-parametrized (`n + 3 < N`) scalar least-squares test loss
(`\label{thm:LSQ}`, `ex_article.tex:338`). -/
theorem expected_sq_lsqScalarPointwiseLoss_over (hN : n + 3 < N) (σ : ℝ) :
    ∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P =
      σ ^ 4 * (3 * ((N : ℝ) - 1) * ((N : ℝ) - 3) /
        (((N : ℝ) - (n : ℝ) - 1) * ((N : ℝ) - (n : ℝ) - 3))) :=
  (over_second_moment_bridge w₀ w₁ hLaw hN σ).2

/-- `MemLp ... 2 P` for over-parametrized (`n + 3 < N`) scalar least-squares loss. -/
theorem memLp_two_lsqScalarPointwiseLoss_over (hN : n + 3 < N) (σ : ℝ) :
    MemLp (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω)) 2 P :=
  (memLp_two_iff_integrable_sq ((by fun_prop : Measurable fun p : Matrix (Fin n) (Fin N) ℝ ×
      EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin n) × ℝ ↦ lsqScalarPointwiseLoss w₀ w₁
      σ p.1 p.2.1 p.2.2.1 p.2.2.2).aestronglyMeasurable.comp_aemeasurable
    hLaw.aemeasurable)).mpr (integrable_sq_lsqScalarPointwiseLoss_over w₀ w₁ hLaw hN σ)

/-- Exact variance of over-parametrized (`n + 3 < N`) scalar least-squares test loss. -/
theorem variance_lsqScalarPointwiseLoss_over [IsProbabilityMeasure P] (hN : n + 3 < N) (σ : ℝ) :
    variance (fun ω ↦ lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω)) P =
      2 * σ ^ 4 * ((N : ℝ) - 1) * (((N : ℝ) - (n : ℝ)) * ((N : ℝ) - 4) + 3) /
        (((N : ℝ) - (n : ℝ) - 1) ^ 2 * ((N : ℝ) - (n : ℝ) - 3)) := by
  rw [variance_eq_sub (memLp_two_lsqScalarPointwiseLoss_over w₀ w₁ hLaw hN σ)]
  change (∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ^ 2 ∂P) -
      (∫ ω, lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ∂P) ^ 2 = _
  rw [expected_sq_lsqScalarPointwiseLoss_over w₀ w₁ hLaw hN σ,
    expected_lsqScalarPointwiseLoss_over w₀ w₁ hLaw (by omega) σ]
  have : (n : ℝ) + 3 < N := by exact_mod_cast hN
  field_simp [(by linarith : (N : ℝ) - n - 1 ≠ 0), (by linarith : (N : ℝ) - n - 3 ≠ 0)]; ring

/-- Chebyshev tail bound for over-parametrized (`n + 3 < N`) scalar least-squares test loss. -/
theorem chebyshev_lsqScalarPointwiseLoss_over [IsProbabilityMeasure P] (hN : n + 3 < N) (σ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) -
        σ ^ 2 * (1 + (n : ℝ) / ((N : ℝ) - (n : ℝ) - 1))|} ≤
      (2 * σ ^ 4 * ((N : ℝ) - 1) * (((N : ℝ) - (n : ℝ)) * ((N : ℝ) - 4) + 3) /
        (((N : ℝ) - (n : ℝ) - 1) ^ 2 * ((N : ℝ) - (n : ℝ) - 3))) / ε ^ 2 := by
  have h := chebyshev_real_of_memLp (memLp_two_lsqScalarPointwiseLoss_over w₀ w₁ hLaw hN σ) hε
  rwa [expected_lsqScalarPointwiseLoss_over w₀ w₁ hLaw (by omega) σ,
    variance_lsqScalarPointwiseLoss_over w₀ w₁ hLaw hN σ] at h

/-- High-probability (`1 - δ`) Chebyshev bound for over-parametrized (`n + 3 < N`) least
squares. -/
theorem chebyshev_one_sub_delta_lsqScalarPointwiseLoss_over [IsProbabilityMeasure P]
    (hN : n + 3 < N) (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | lsqScalarPointwiseLoss w₀ w₁ σ (X ω) (z ω) (xHat ω) (zHat ω) ≤
      σ ^ 2 * (1 + (n : ℝ) / ((N : ℝ) - (n : ℝ) - 1)) +
        Real.sqrt ((2 * σ ^ 4 * ((N : ℝ) - 1) * (((N : ℝ) - (n : ℝ)) * ((N : ℝ) - 4) + 3) /
          (((N : ℝ) - (n : ℝ) - 1) ^ 2 * ((N : ℝ) - (n : ℝ) - 3))) / δ)} := by
  have h := chebyshev_one_sub_delta_of_memLp
    (memLp_two_lsqScalarPointwiseLoss_over w₀ w₁ hLaw hN σ) hδ
  rwa [expected_lsqScalarPointwiseLoss_over w₀ w₁ hLaw (by omega) σ,
    variance_lsqScalarPointwiseLoss_over w₀ w₁ hLaw hN σ] at h
end ScalarOver

section MultiOver
variable (W₀ W₁ : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
  {X : Ω → Matrix (Fin n) (Fin N) ℝ} {Z : Ω → Matrix (Fin m) (Fin N) ℝ}
  {xHat : Ω → EuclideanSpace ℝ (Fin n)} {zHat : Ω → EuclideanSpace ℝ (Fin m)}
  (hLaw : HasLaw (fun ω ↦ (X ω, Z ω, xHat ω, zHat ω))
    ((matrixNormalMeasure 0 1 1).prod ((matrixNormalMeasure 0 1 1).prod
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin m)))))) P)
include hLaw

/-- Shared Fubini bridge for multi-output `lsqPointwiseLoss`. -/
theorem lsqPointwiseLoss_prod_integral_eq {G : Matrix (Fin n) (Fin N) ℝ → ℝ}
    (hG_int : Integrable G (matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1))
    (hG_ae : ∀ᵐ X' ∂matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1,
      ‖(W₁ - W₀) * (1 - X' * X'.pinv)‖ ^ 2 +
        (m : ℝ) * σ ^ 2 * (1 + (X'.pinvᵀ * X'.pinv).trace) = G X') :
    Integrable (fun ω ↦ lsqPointwiseLoss W₀ W₁ σ (X ω) (Z ω) (xHat ω) (zHat ω)) P ∧
      (∫ ω, lsqPointwiseLoss W₀ W₁ σ (X ω) (Z ω) (xHat ω) (zHat ω) ∂P) =
        ∫ X', G X' ∂matrixNormalMeasure (0 : Matrix (Fin n) (Fin N) ℝ) 1 1 :=
  prod_integral_bridge hLaw (fun p ↦ lsqPointwiseLoss W₀ W₁ σ p.1 p.2.1 p.2.2.1 p.2.2.2)
    (by fun_prop) (fun _ ↦ lsqPointwiseLoss_nonneg _ _ _ _ _ _ _)
    (fun _ ↦ integrable_lsqPointwiseLoss_test _ _ _ _) hG_int
    (hG_ae.mono fun X' hX' ↦ (integral_lsqPointwiseLoss_test W₀ W₁ σ X').trans hX')

private lemma over_multi_moment_bridge (hN : n + 1 < N) :
    Integrable (fun ω ↦ lsqPointwiseLoss W₀ W₁ σ (X ω) (Z ω) (xHat ω) (zHat ω)) P ∧
      (∫ ω, lsqPointwiseLoss W₀ W₁ σ (X ω) (Z ω) (xHat ω) (zHat ω) ∂P) =
        (m : ℝ) * σ ^ 2 * (1 + (n : ℝ) / ((N : ℝ) - (n : ℝ) - 1)) := by
  have hi := integrable_trace_inv_mul_transpose_matrixNormal (hasLaw_mn_id n N) hN
  have hbr := lsqPointwiseLoss_prod_integral_eq W₀ W₁ σ hLaw
    (((integrable_const (1 : ℝ)).fun_add hi).const_mul ((m : ℝ) * σ ^ 2)) (by
      filter_upwards [ae_vecMul_injective_matrixNormal (hasLaw_mn_id n N) (by omega)] with X' hX'
      rw [mul_pinv_eq_one_of_vecMul_injective hX', sub_self, Matrix.mul_zero, norm_zero, sq,
        zero_mul, zero_add, pinv_transpose_mul_pinv_eq_inv_mul_transpose hX'])
  refine ⟨hbr.1, hbr.2.trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hi, integral_const,
    integral_trace_inv_mul_transpose_matrixNormal (hasLaw_mn_id n N) hN]; simp

/-- Integrability of over-parametrized (`n + 1 < N`) multi-output least-squares loss. -/
theorem integrable_lsqPointwiseLoss_over (hN : n + 1 < N) :
    Integrable (fun ω ↦ lsqPointwiseLoss W₀ W₁ σ (X ω) (Z ω) (xHat ω) (zHat ω)) P :=
  (over_multi_moment_bridge W₀ W₁ σ hLaw hN).1

/-- Expected generalization error of over-parametrized (`n + 1 < N`) multi-output least
squares. -/
theorem expected_lsqPointwiseLoss_over (hN : n + 1 < N) :
    ∫ ω, lsqPointwiseLoss W₀ W₁ σ (X ω) (Z ω) (xHat ω) (zHat ω) ∂P =
      (m : ℝ) * σ ^ 2 * (1 + (n : ℝ) / ((N : ℝ) - (n : ℝ) - 1)) :=
  (over_multi_moment_bridge W₀ W₁ σ hLaw hN).2
end MultiOver
end Papers.arxiv_2405_02462
